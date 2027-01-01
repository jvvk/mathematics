#!/bin/sh
set -eu
for x in verify complete switch farther family finite extra_boxes more deep nextband eighth ninth tenth eleventh
do
    python3 -B "$x.py" > "$x.txt"
    printf 'Passed %s\n' "$x.py"
done
awk '{r++;l+=$2;b+=$3;c+=$4} END {print r, "files,", l, "local boxes,", b, "interpolation boxes,", c, "corner records"}' finite.txt extra_boxes.txt more.txt deep.txt nextband.txt eighth.txt ninth.txt tenth.txt eleventh.txt
