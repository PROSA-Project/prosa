#!/bin/bash

function check_one_file {
    FILE="$1"
    MOD="${FILE//\//.}"
    MOD="prosa.${MOD%.v}"

    THEOREMS=$(grep -E '^ *Theorem [^ ]+ *:' "$FILE" | sed -e 's/^ *Theorem//' -e 's/ *:.*$//')
    for THM in $THEOREMS
    do
        OUTPUT=$(mktemp)
        (
            echo "Require ${MOD}."
            echo "Print Assumptions ${MOD}.${THM}."
        ) \
        | coqtop -nois -R . prosa > "$OUTPUT" 2>&1 || exit 2
        if grep -q "Closed under the global context" "$OUTPUT"
        then
            echo "OK ${MOD}.${THM}"
        else
            echo "FAIL ${MOD}.${THM}"
            cat "$OUTPUT"
            exit 1
        fi
        rm "$OUTPUT"
    done
}


# Let xargs use all available workers when MAXPAR is unset.
MAXPAR=${MAXPAR-0}
if ! [[ $MAXPAR =~ ^(0|[1-9][0-9]*)$ ]]; then
    echo "MAXPAR must be a non-negative integer" >&2
    exit 1
fi

export -f check_one_file
set -o pipefail

# Process all found .v files in parallel, including those in any
# subdirectories.
for path in "$@"
do
    if [ -d "$path" ]
    then
        find "$path" -iname '*.v' -print0 || exit 1
    else
        printf '%s\0' "$path"
    fi
done | xargs -0 -r -n 1 -P "$MAXPAR" /bin/bash -c '
    # Tell xargs to stop starting new checks after a failure.
    (check_one_file "$1") || exit 255
' _ || exit 1
