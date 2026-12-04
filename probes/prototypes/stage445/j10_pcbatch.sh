#!/bin/bash
cd /private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/j10 || exit 1
kind=$1; f=$2
for s in $(seq "$3" 200 "$4"); do
  bash ../memguard.sh 3000 timeout 900 python3 j10_percopy.py "$kind" "$f" "$s" 200 j10_pc.jsonl 2>&1 | tr '\n' ' '; echo
done
