#!/bin/sh
# Decompress the certificates into mutants/work/ so the mutation suites can edit them as text.
set -eu
cd "$(dirname "$0")"
mkdir -p work
gzip -dc ../data/p3-8/families.jsonl.gz > work/families38.jsonl
gzip -dc ../data/p9-12/families.jsonl.gz > work/families912.jsonl
gzip -dc ../data/p9-12/extra.txt.gz > work/extra912.txt
cp ../data/p3-8/finite.txt work/finite38.txt
cp ../data/p9-12/finite.txt work/finite912.txt
