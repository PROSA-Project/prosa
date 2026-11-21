#!/usr/bin/env python3
"""Check section usage by recompiling temporary copies with Rocq queries.

Run after the normal build, with its Rocq environment active:
    python3 scripts/check-section-usage.py --jobs 4 --json /tmp/section-usage.json
    python3 scripts/check-section-usage.py model/processor/ideal.v

The existing .glob files supply source locations and declaration names only.
Before each section closes, Print Section inventories its actual assumptions
and About reports each declaration's section dependencies. No argument-name,
lambda-counting, or anonymous-typeclass naming heuristics are used.

Temporary copies keep their original logical library names, load dependencies
from the normal build, and compile in separate directories. Project sources
and build artifacts are not modified. --output keeps the copies and raw query
logs for inspection; it must point outside the project.

Definitions, instances, and inductives count as clients. Section-local Let
bindings are not clients themselves; Rocq accounts for their dependencies
when an exported declaration uses them. Explicit Proof using annotations can
retain assumptions that are mathematically unnecessary: this checks retained
section dependencies, not mathematical redundancy.

Exit codes: 0 = clean, 1 = unused parameters, 2 = failed/incomplete audit.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

IDENT = r"[\w']+"
NON_GLOBAL = {"sec", "var", "binder", "not", "abbrev", "lib", "mod", "modtype"}


class AuditError(Exception):
    pass


@dataclass
class Section:
    path: str
    start: int
    parent: object
    end: int = 0
    declarations: list = field(default_factory=list)
    parameters: dict = field(default_factory=dict)


@dataclass
class Project:
    root: Path
    flags: list
    mappings: list
    files: list


def read_project(path):
    tokens = shlex.split(path.read_text(), comments=True)
    flags, mappings, files = [], [], []
    i = 0
    while i < len(tokens):
        token = tokens[i]
        if token in {"-R", "-Q"} and i + 2 < len(tokens):
            directory = (path.parent / tokens[i + 1]).resolve()
            mappings.append((token, directory, tokens[i + 2]))
            flags.extend([token, str(directory), tokens[i + 2]])
            i += 3
        elif token == "-I" and i + 1 < len(tokens):
            flags.extend([token, str((path.parent / tokens[i + 1]).resolve())])
            i += 2
        elif token == "-arg" and i + 1 < len(tokens):
            extra = shlex.split(tokens[i + 1])
            if any(
                t in {"-l", "-load-vernac-source", "-load-vernac-object"} for t in extra
            ):
                raise AuditError("source-loading -arg is not supported")
            flags.extend(extra)
            i += 2
        elif token.endswith(".v"):
            files.append((path.parent / token).resolve())
            i += 1
        else:
            raise AuditError(f"unsupported project option: {token}")
    return Project(path.parent.resolve(), flags, mappings, list(dict.fromkeys(files)))


def mask_comments_strings(source):
    """Keep byte locations while masking nested comments and Rocq strings."""
    masked = bytearray(source)

    def string_end(i):
        i += 1
        while i < len(source):
            if source[i : i + 1] == b'"':
                i += 1
                if source[i : i + 1] != b'"':
                    return i
                i += 1
            else:
                i += 1
        raise AuditError("unterminated string")

    i = 0
    while i < len(source):
        start = i
        if source[i : i + 2] == b"(*":
            depth, i = 1, i + 2
            while i < len(source) and depth:
                if source[i : i + 1] == b'"':
                    i = string_end(i)
                elif source[i : i + 2] == b"(*":
                    depth, i = depth + 1, i + 2
                elif source[i : i + 2] == b"*)":
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise AuditError("unterminated comment")
        elif source[i : i + 1] == b'"':
            i = string_end(i)
        else:
            i += 1
            continue
        for j in range(start, i):
            if masked[j] not in (10, 13):
                masked[j] = 32
    return bytes(masked)


def inventory(source, glob):
    if not glob.startswith(f"DIGEST {hashlib.md5(source).hexdigest()}\nF"):
        raise AuditError(
            "missing, stale, or unsupported .glob; run the normal build first"
        )
    logical = glob.splitlines()[1][1:]
    rows = []
    for line in glob.splitlines()[2:]:
        match = re.fullmatch(r"(\w+)\s+(\d+):(\d+) (\S+) (\S+)", line)
        if match:
            kind, a, b, scope, name = match.groups()
            rows.append((kind, int(a), int(b) + 1, scope, name))
    events = []
    masked = mask_comments_strings(source)
    for kind, a, b, scope, name in rows:
        # HB's synthetic sections span an entire command, not a Section name.
        if kind == "sec" and source[a:b].decode() == name:
            events.append((a, "open", ".".join(x for x in (scope, name) if x != "<>")))
    for a, b, lib, scope, name in re.findall(
        r"^R(\d+):(\d+) (\S+) (\S+) (\S+) sec$", glob, re.MULTILINE
    ):
        a, b = int(a), int(b) + 1
        if lib == logical and source[a:b].decode() == scope.split(".")[-1]:
            ending = re.search(rb"\bEnd\s+$", masked[:a])
            if ending is None:
                raise AuditError(f"cannot locate section End at byte {a}")
            events.append((ending.start(), "close", scope))
    sections, stack = [], []
    for pos, event, path in sorted(events):
        if event == "open":
            section = Section(path, pos, stack[-1] if stack else None)
            sections.append(section)
            stack.append(section)
        elif stack and stack[-1].path == path:
            stack.pop().end = pos
        else:
            raise AuditError(f"section boundaries disagree near byte {pos}: {path}")
    if stack:
        raise AuditError("unclosed section in .glob inventory")
    globals_ = [row for row in rows if row[0] not in NON_GLOBAL]
    for kind, a, b, scope, name in globals_:
        containing = [s for s in sections if s.start < a < s.end]
        if not containing:
            continue
        section = max(containing, key=lambda s: s.start)
        # Aborted proofs leave a .glob declaration but no kernel object.
        next_global = min((r[1] for r in globals_ if r[1] > b), default=section.end)
        terminals = re.findall(
            rb"\b(Qed|Defined|Admitted|Abort)\s*\.(?=\s|$)", masked[b:next_global]
        )
        if kind in {"prf", "thm", "ex"} and terminals and terminals[0] == b"Abort":
            continue
        root = section
        while root.parent:
            root = root.parent
        module_scope = root.path.rpartition(".")[0]
        relative_scope = "" if scope == "<>" else scope
        if module_scope:
            if relative_scope == module_scope:
                relative_scope = ""
            elif relative_scope.startswith(module_scope + "."):
                relative_scope = relative_scope[len(module_scope) + 1 :]
            else:
                raise AuditError(
                    f"cannot locate declaration {scope}.{name} inside {section.path}"
                )
        qualified = ".".join(
            x for x in (logical, section.path, relative_scope, name) if x
        )
        if qualified not in [d[0] for d in section.declarations]:
            section.declarations.append((qualified, name))
    return logical, sections, rows


def parse_context(text):
    parameters = {}
    for name, type_ in re.findall(
        rf"^\*\*\* \[({IDENT})\s*:(?!=)(.*)$", text, re.MULTILINE
    ):
        type_ = type_.strip().removesuffix("]")
        # Print Section can revisit a variable's library entry after an inner
        # section closes. Every occurrence looks up the same current context ID.
        if name in parameters and parameters[name]["type"] != type_:
            raise AuditError(
                f"conflicting section parameter in compiler output: {name}"
            )
        parameters[name] = {"type": type_, "used_by": []}
    return parameters


def parse_dependencies(text):
    if not re.search(
        r"^Expands to: (Constant|Inductive|Constructor) \S+", text, re.MULTILINE
    ):
        raise AuditError("About did not resolve the declaration:\n" + text)
    matches = re.findall(r"^\S+ uses section variables? ([^.]+)\.$", text, re.MULTILINE)
    if len(matches) > 1:
        raise AuditError("multiple dependency lists in About output")
    return matches[0].split() if matches else []


def check_file(path, project, rocq, output, timeout):
    started = time.perf_counter()
    source = path.read_bytes()
    glob = path.with_suffix(".glob").read_text()
    logical, sections, rows = inventory(source, glob)
    result = {
        "file": str(path),
        "module": logical,
        "sections": [],
        "declarations": [],
        "errors": [],
    }
    if not sections:
        return result
    mappings = [m for m in project.mappings if path.is_relative_to(m[1])]
    if not mappings:
        raise AuditError(f"no project load-path mapping for {path}")
    flag, directory, prefix = max(mappings, key=lambda m: len(m[1].parts))
    relative = path.relative_to(directory)
    expected = ".".join([prefix, *relative.with_suffix("").parts]).strip(".")
    if expected != logical:
        raise AuditError(
            f".glob module {logical} disagrees with project mapping {expected}"
        )
    output.mkdir(parents=True, exist_ok=True)
    result["work_directory"] = str(output)
    mirror = output / "source"
    target = mirror / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    inserts = []
    for i, section in enumerate(sections):
        commands = ["Set Printing Width 1000000."]
        frame, depth = section, 0
        while frame:
            commands.append(
                f'Redirect "{output}/{i}-context-{depth}" Print Section {logical}.{frame.path}.'
            )
            frame, depth = frame.parent, depth + 1
        commands.extend(
            f'Redirect "{output}/{i}-{j}" About {qualified}.'
            for j, (qualified, _) in enumerate(section.declarations)
        )
        inserts.append((section.end, ("\n" + "\n".join(commands) + "\n").encode()))
    instrumented = source
    for pos, text in sorted(inserts, reverse=True):
        instrumented = instrumented[:pos] + text + instrumented[pos:]
    target.write_bytes(instrumented)
    command = [
        rocq,
        "compile",
        "-q",
        *project.flags,
        flag,
        str(mirror),
        prefix,
        str(target),
    ]
    compiled = subprocess.run(
        command,
        check=False,
        cwd=project.root,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    log = compiled.stdout + compiled.stderr
    (output / "compile.log").write_text(log)
    if compiled.returncode:
        raise AuditError(
            f"instrumented compilation failed; see {output}/compile.log\n{log[-3000:]}"
        )
    for i, section in enumerate(sections):
        section.parameters = parse_context((output / f"{i}-context-0.out").read_text())
    for i, section in enumerate(sections):
        # An ancestor's final context may contain assumptions introduced after
        # this inner section closed. Query all ancestors at this exact point.
        # Print Section for an ancestor includes currently open descendants;
        # remove those IDs to recover each section's own active assumptions.
        frames, descendant_ids = [], set()
        frame, depth = section, 0
        while frame:
            cumulative = parse_context(
                (output / f"{i}-context-{depth}.out").read_text()
            )
            frames.append((frame, set(cumulative) - descendant_ids))
            descendant_ids.update(cumulative)
            frame, depth = frame.parent, depth + 1
        for j, (qualified, name) in enumerate(section.declarations):
            dependencies = parse_dependencies((output / f"{i}-{j}.out").read_text())
            for dependency in dependencies:
                owners = [s for s, ids in frames if dependency in ids]
                if len(owners) != 1:
                    raise AuditError(
                        f"{qualified}: section dependency {dependency} has {len(owners)} owners"
                    )
                if dependency not in owners[0].parameters:
                    raise AuditError(
                        f"{qualified}: dependency {dependency} disappeared before its section closed"
                    )
                owners[0].parameters[dependency]["used_by"].append(qualified)
            result["declarations"].append(
                {"name": qualified, "dependencies": dependencies}
            )
    for section in sections:
        parameters = []
        for name, info in section.parameters.items():
            positions = [
                a
                for kind, a, b, scope, ident in rows
                if kind == "var"
                and scope == section.path
                and ident == name
                and source[a:b].decode() == name
            ]
            position = positions[0] if len(positions) == 1 else section.start
            parameters.append(
                dict(
                    name=name,
                    **info,
                    status="used" if info["used_by"] else "unused",
                    line=source.count(b"\n", 0, position) + 1,
                    location="declaration" if len(positions) == 1 else "section",
                )
            )
        result["sections"].append({"name": section.path, "parameters": parameters})
    if path.read_bytes() != source or path.with_suffix(".glob").read_text() != glob:
        raise AuditError("project input changed during audit")
    result["seconds"] = round(time.perf_counter() - started, 3)
    return result


def run(args, output):
    started = time.perf_counter()
    project = read_project(args.project.resolve())
    if output.is_relative_to(project.root):
        raise AuditError(
            "--output must be outside the project to keep generated .v files out of its build"
        )
    files = (
        list(dict.fromkeys(p.resolve() for p in args.files))
        if args.files
        else project.files
    )
    if not files:
        raise AuditError("no source files listed in the project")
    rocq = shutil.which(args.rocq)
    if rocq is None:
        raise AuditError(
            f"cannot find {args.rocq}; activate the project's Rocq environment"
        )
    # Fresh directories also make repeated runs safe when input order changes:
    # an old instrumented .vo must never become another trial's dependency.
    output = Path(tempfile.mkdtemp(prefix="run-", dir=output))
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = {
            pool.submit(
                check_file, path, project, rocq, output / f"{i:04d}", args.timeout
            ): path
            for i, path in enumerate(files)
        }
        for done, future in enumerate(concurrent.futures.as_completed(tasks), 1):
            path = tasks[future]
            try:
                result = future.result()
            except (
                AuditError,
                OSError,
                UnicodeError,
                subprocess.TimeoutExpired,
            ) as error:
                result = {
                    "file": str(path),
                    "sections": [],
                    "declarations": [],
                    "errors": [str(error)],
                }
            results[path] = result
            if args.verbose:
                print(
                    f"[{done}/{len(files)}] {path.relative_to(project.root) if path.is_relative_to(project.root) else path}",
                    file=sys.stderr,
                    flush=True,
                )
            for error in result["errors"]:
                print(f"{path}: error: {error}", file=sys.stderr, flush=True)
            for section in result["sections"]:
                for parameter in section["parameters"]:
                    if parameter["status"] == "unused":
                        print(
                            f"{path}:{parameter['line']}: section {section['name']}: "
                            f"unused {parameter['name']} : {parameter['type']}",
                            flush=True,
                        )
    ordered = [results[path] for path in files]
    parameters = [p for f in ordered for s in f["sections"] for p in s["parameters"]]
    summary = {
        "files": len(files),
        "checked": sum(not f["errors"] for f in ordered),
        "sections": sum(len(f["sections"]) for f in ordered),
        "declarations": sum(len(f["declarations"]) for f in ordered),
        "used": sum(p["status"] == "used" for p in parameters),
        "unused": sum(p["status"] == "unused" for p in parameters),
        "errors": sum(bool(f["errors"]) for f in ordered),
    }
    report = {
        "summary": summary,
        "elapsed_seconds": round(time.perf_counter() - started, 3),
        "work_directory": str(output),
        "files": ordered,
    }
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(
        "Section usage: "
        + ", ".join(f"{value} {key}" for key, value in summary.items())
    )
    return 2 if summary["errors"] else 1 if summary["unused"] else 0


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "files", nargs="*", type=Path, help="default: all _CoqProject sources"
    )
    parser.add_argument("--project", type=Path, default=Path("_CoqProject"))
    parser.add_argument("--rocq", default=os.environ.get("ROCQ", "rocq"))
    parser.add_argument(
        "--output",
        type=Path,
        help="keep instrumented copies and raw outputs outside the project",
    )
    parser.add_argument("--json", type=Path, help="write the audit report")
    parser.add_argument("--jobs", "-j", type=int, default=1)
    parser.add_argument(
        "--timeout",
        type=int,
        default=180,
        help="compilation timeout per file, in seconds",
    )
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error("jobs and timeout must be positive")
    try:
        if args.output:
            output = args.output.resolve()
            output.mkdir(parents=True, exist_ok=True)
            return run(args, output)
        with tempfile.TemporaryDirectory(prefix="prosa-section-usage-") as directory:
            return run(args, Path(directory).resolve())
    except (AuditError, OSError) as error:
        print(f"section-usage: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
