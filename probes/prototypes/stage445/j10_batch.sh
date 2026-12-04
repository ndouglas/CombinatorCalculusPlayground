#!/bin/bash
# sequential chunks of 200 runs (one process at a time), each under memguard + timeout
cd /private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/j10 || exit 1
for s in $(seq "$1" 200 "$2"); do
  bash ../memguard.sh 3000 timeout 900 python3 j10_run.py j10_cap.tsv "$s" 200 j10_cap40.jsonl 40 2>&1 | tr '\n' ' '; echo
done
