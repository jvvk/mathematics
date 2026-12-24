#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec sh runcheck.sh 2632780 "$@"
