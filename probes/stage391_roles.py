# Stage 391: alternating roles — after a pop `a r E1 J`, swap the rest behind, push twice with own f's:
#   a = C (S (C (S p q)) g):   a r E1 J ->4 p (g E1) (q (g E1)) E1 r J
# two pushes in one read, but the rest r is buried at position 4 behind the stale copies and the new word.
exec(open('probes/stage386_design_checks.py').read().split("D=app(app('C','C'),'T')")[0])
a=app('C',app(app('S',app('C',app(app('S','p'),'q'))),'g'))
for s in run(build(a,['r','E1','J']),8): print("   ",s)
