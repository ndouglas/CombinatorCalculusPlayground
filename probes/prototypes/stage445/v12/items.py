from sk2 import *
Anm = parse('S (S (S Y))'); Bnm = parse('S (S S)'); X = A(A('S', Anm), Bnm)
names = {X: 'X', Anm: 'A', Bnm: 'B'}
def sh(t, d=0):
    if t in names: return names[t]
    if isinstance(t, str): return t
    if size(t) > 60: return '<%d|u%d a%d>' % ((size(t),) + ycount(t))
    f, a = t
    sa = sh(a)
    if not (isinstance(a, str) or a in names): sa = '(' + sa + ')'
    return sh(f) + ' ' + sa
t = CY
for i in range(120):
    h, args = spine(t)
    if i % 10 == 0 or i < 12:
        print(i, len(args), 'head', h, '| bottom items:', ' ; '.join(sh(a) for a in args[::-1][:6]))
    t = head_stepD(t)
