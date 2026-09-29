#!/bin/sh
# Stage 407b: the census chain as run on lefford (29 workers, leaving room for side probes).
# As actually run: gen 6 (32 workers) and gen 7 (its timeout wrapper removed mid-run so it could finish; 6440 s),
# tmpl 4 (interrupted after ~85 min, ≈ 74k of 148k families); spine 6 was NOT run.
export WORKERS=29
[ -s probes/stage407_census_gen6.out ] || nice -n 10 timeout 3000 python3 probes/stage407_census.py gen 6 24 > probes/stage407_census_gen6.out 2>&1
nice -n 10 timeout 6000 python3 probes/stage407_census.py gen 7 24 > probes/stage407_census_gen7.out 2>&1
nice -n 10 timeout 6000 python3 probes/stage407_census.py tmpl 4 24 > probes/stage407_census_tmpl4.out 2>&1
nice -n 10 timeout 9000 python3 probes/stage407_census.py spine 6 24 > probes/stage407_census_spine6.out 2>&1
