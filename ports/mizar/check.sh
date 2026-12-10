#!/bin/sh
set -eu

# Check one article for itpeval (target.check "./check.sh {rel}").
# An article can be checked only after every earlier article is verified
# and exported, so this runs verify.sh and succeeds only if verify.sh
# succeeds and reports the empty error file of the given article.
cd "$(dirname "$0")"
if test "$#" -ne 1; then
    echo "usage: check.sh text/<article>.miz" >&2
    exit 2
fi
case "$1" in
    text/*/*) stem= ;;
    text/?*.miz) stem=${1#text/}; stem=${stem%.miz} ;;
    *) stem= ;;
esac
if test -z "$stem"; then
    echo "check.sh: expected text/<article>.miz, not $1" >&2
    exit 2
fi
status=0
output=$(./verify.sh 2>&1) || status=$?
printf '%s\n' "$output"
if test "$status" -ne 0; then
    echo "check.sh: verify.sh failed with exit status $status" >&2
    exit 1
fi
if ! printf '%s\n' "$output" | grep -Fqx "text/$stem.err is empty"; then
    echo "check.sh: verify.sh did not check text/$stem.miz" >&2
    exit 1
fi
echo "check.sh: text/$stem.miz is checked"
