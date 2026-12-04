#!/bin/bash
# sequential chunks of <= 200 terms, one Python process at a time
S=/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad
cd $S
N=$1; TSV=$2; OUT=$3; TOTAL=$(wc -l < $TSV)
for ((lo=0; lo<TOTAL; lo+=200)); do
  hi=$((lo+200))
  echo "chunk $lo-$hi $(date +%T)"
  H8_TLIM=200 bash memguard.sh 2500 timeout 900 python3 h8_run2.py $N $TSV $lo $hi $OUT
done
echo DONE
