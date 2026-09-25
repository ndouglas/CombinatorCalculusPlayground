# Stage 389: THE P/K CYCLE. Words of two-level cells C (C a) ·. Formats: F1 = W B J..., F2 = W X B J...
#   P(g) = C S g        in F1:  P B' B      ->3  B' B (g B)        push g onto B; stale B becomes scratch (F2)
#   K    = C (C S)      in F2:  K B' X B    ->3  B' B (X B)        back word copied to the front, scratch killed (F1)
#   INSERT(h) = C (C W') h  (own-rest, front word only): ->2 W' h B  (F2 with a cell body as scratch)
# So (P, K) or (INSERT, K, K) = one push, junk dead; but pushed words consist of P/K cells only and
# every push must be followed by a K: at most one push per two cells read — THE HALVING LAW.
exec(open('probes/stage386_design_checks.py').read().split("D=app(app('C','C'),'T')")[0])
def cell(a,rest): return app(app('C',app('C',a)),rest)
P=lambda g: app(app('C','S'),g)
K=app('C',app('C','S'))
g1=app('C',app('C','p1')); g2=app('C',app('C','p2'))
B0='B0'
print("== P then K, front word of two cells over core x, back word B0 ==")
W=cell(P(g1),cell(K,'x'))
for s in run(build(W,[B0,'J']),12): print("   ",s)
print("== INSERT(h), K, K ==")
W=app(app('C',app('C',cell(K,cell(K,'x')))),g2)
for s in run(build(W,[B0,'J']),12): print("   ",s)
print("== reading a PUSHED word: cells P(g1), K, P(g2), K over core C, back word y (F1) ==")
Wp=cell(P(g1),cell(K,cell(P(g2),cell(K,'C'))))
for s in run(build(Wp,['y','J']),20): print("   ",s)
print("== a P cell read in F2 pushes onto the scratch (why K is forced) ==")
for s in run(build(cell(P(g1),'x'),['X','B','J']),6): print("   ",s)
