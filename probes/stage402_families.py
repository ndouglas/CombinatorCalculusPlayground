# Stage 402g: THE ATTRACTOR ZOO. Reads the certificate lines of stage402_certify*.out and counts the
# distinct (marker, stride) labels — a proxy for "attractor family" (one label can hide several
# grammars) — and how many first appear by k ≤ x. A uniform proof by enumerating families would
# need this count to saturate; it keeps growing.
# Usage: python3 probes/stage402_families.py [files…] (default: stage402_certify.out, stage402_certify_2001_6000.out)
import sys, os, re
here = os.path.dirname(os.path.abspath(__file__))
files = sys.argv[1:] or [os.path.join(here, f) for f in ("stage402_certify.out", "stage402_certify_2001_6000.out")]
fam = {}
for f in files:
    for line in open(f):
        m = re.match(r'k=\s*(\d+) .* CERT  marker (.*?) …  stride (\d+)', line)
        if m: fam.setdefault((m.group(2), int(m.group(3))), []).append(int(m.group(1)))
firsts = sorted(min(v) for v in fam.values())
print(f"== {sum(len(v) for v in fam.values())} certificates, {len(fam)} distinct (marker, stride) labels; "
      f"labels used once: {sum(1 for v in fam.values() if len(v) == 1)}")
print("   labels first seen by k ≤ x:", [(x, sum(1 for y in firsts if y <= x)) for x in (50, 100, 250, 500, 1000, 2000, 3000, 4000, 5000, 6000)])
print("   the 10 largest families (count, smallest k):")
for key, ks in sorted(fam.items(), key=lambda kv: -len(kv[1]))[:10]:
    print(f"     {len(ks):5d}  from k = {min(ks):5d}   marker {key[0]} …  stride {key[1]}")
