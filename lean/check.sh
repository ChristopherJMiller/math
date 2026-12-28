#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
if [ "$#" -eq 0 ]; then
  set -- ./*.lean
fi
for source in "$@"; do
  printf '\nChecking %s\n' "$source"
  lake env lean "$source"
done
