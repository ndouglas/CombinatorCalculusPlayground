#!/bin/bash
# sequential chunked runs (one python process at a time)
cd "$(dirname "$0")"
MG=../memguard.sh
run() { f=$1; n=$(grep -cv '^#' "$f.txt"); step=$2; for ((lo=0; lo<n; lo+=step)); do
  bash $MG 3000 timeout 890 python3 drive.py "$f.txt" "$f.jsonl" $lo $((lo+step)) 5 $JOINMODE >> runall.log 2>&1; echo "$f $lo done" >> runall.log; done; }
for f in "$@"; do rm -f "$f.jsonl"; run "$f" ${STEP:-10}; done
echo ALLDONE >> runall.log
