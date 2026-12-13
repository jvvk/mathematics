#!/bin/sh
# Run a PARI/GP script non-interactively. Exit nonzero unless all of the following hold:
# the file is readable, gp exits 0, gp prints no error line ("***"), and the script reaches its
# last line, which prints GP_SCRIPT_COMPLETE. (gp -f exits 0 even after error(), and a missing
# input file is only a warning, so the exit status alone certifies nothing.)
[ -r "$1" ] || { echo "GP ERROR: cannot read $1" >&2; exit 1; }
out=$(gp -fq "$1" < /dev/null 2>&1)
status=$?
printf '%s\n' "$out"
if [ "$status" -ne 0 ]; then echo "GP ERROR in $1: gp exit $status" >&2; exit "$status"; fi
# Any "***" line is an error, except the notice that a script raised its own stack size.
if printf '%s\n' "$out" | grep '\*\*\*' | grep -vq '^  \*\*\*   Warning: new stack size'; then echo "GP ERROR in $1" >&2; exit 1; fi
if [ "$(printf '%s\n' "$out" | tail -n 1)" != "GP_SCRIPT_COMPLETE" ]; then
  echo "GP ERROR in $1: script did not reach its last line" >&2; exit 1
fi
exit 0
