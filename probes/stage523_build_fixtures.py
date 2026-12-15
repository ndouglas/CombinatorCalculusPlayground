# Stage 523: the builder of the committed fixtures probes/stage523_mhcerts_fixture.json and
# probes/stage523_theta_fixture.json (review n6).
#
# NOTE: this script reads UNTRACKED research data (probes/prototypes/stage522/ and the Stage 522 prototype module
# t2wide.py via probes/prototypes/stage522/common.py); it is run once by hand and is NOT used by the emitter
# probes/stage523_mhcerts.py or by its test, which read only the committed fixtures. Inputs:
#   side0   cert292.jsonl                       (R63's 292 open instances, side 0; pair indices of t2wide.pairs())
#   side1   cert292_side1.jsonl + f12s1b.jsonl  (side 1)
#   widened fpar_all.jsonl + fretry.jsonl + f14.jsonl, res ok (pair indices of inst_all.jsonl.pairs.json)
#   cmap    review_r64/cmap_out.lean            (the Stage 522 reviewer's 1,704 C-level certificates)
#   theta   famX.jsonl, famSSv.jsonl, famC1-5.jsonl (Θ₁ side, σ_i ∈ {23,24,25}, the hard placement dropped)
# Placements / base (C or its R0 normal form) come from the tracked probes/stage521_headhole_fixture.json.
# CLI: [S522=DIR] python3 probes/stage523_build_fixtures.py [OUTDIR]   (default: probes/; writes both fixtures;
#      S522 = the stage522 prototype directory, default probes/prototypes/stage522 of this checkout)
import collections, json, os, re, sys

import stage517_routecert as R5
import stage521_headhole as H

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
PR = os.environ.get('S522', os.path.join(HERE, 'prototypes', 'stage522'))
HARD = {'S (S S) S (S y0 (y1 S)) S', 'S (S S) S (S y1 (y0 S)) S'}

MH_PROV = (
    'Stage 523 fixture, built by probes/stage523_build_fixtures.py from the untracked Stage 522 research data '
    '(probes/prototypes/stage522/: cert292.jsonl, cert292_side1.jsonl + f12s1b.jsonl, fpar_all.jsonl + fretry.jsonl + '
    'f14.jsonl, review_r64/cmap_out.lean; the fixture-to-raw mapping was re-verified by the Stage 523 review). The '
    'D-level one-Y certificates were found by R64\'s filler-aware Python search (fsearch.py / fpar.py / fretry.py; '
    'Stage 522, R64 §1.3, §1.5). The placements (R62\'s 184 derived two-hole head-hole placements, their applied hole j '
    'and base C or R0 normal form) are R62\'s Python enumeration and H verdict, taken from '
    'probes/stage521_headhole_fixture.json; the twin pairs are the R63 / R64 census arity-1 twin pairs (twin law '
    '[checked in Python] except Θ(X, S) and κ). The C-level certificates are the reviewer\'s hetcert.find run (R64 '
    '§1.5 / review m1) for the certified maps outside {23,24,25}^2 (R62\'s Python verdict that they are certified; '
    'that they cover the 39,924 Lemma 2E instances is the reviewer\'s Python enumeration). Paths are binary numerals '
    '(leading 1 bit, then the path, 0 = function / 1 = argument). Each MH entry: head-hole state si, a '
    'representative placement (t, applied hole j), the twin pair (index into pairs) and side whose term is inserted '
    'at j, the one-Y certificate (ps, beta) on D, and members = every (t, j) of the population giving the same (si, D) '
    '(both hole labellings; a Python fixture fact).')

TH_PROV = (
    'Stage 523 Θ(X, S) family fixture, built by probes/stage523_build_fixtures.py from the untracked Stage 522 family '
    'runs (probes/prototypes/stage522/famX.jsonl, famSSv.jsonl, famC1-5.jsonl; famrun.py, R64 §1.4): the Θ₁-side '
    'two-constant certificates (c0 = the head hole y, c1 = the X-constant) found by R64\'s filler-aware Python search, '
    'at σ_i in {23,24,25} on the 148 derived placements with 24 not in A other than the hard placement '
    'S (S S) S (S y_i (y_j S)) S (both labellings; its 342 certified rows, 171 distinct, are NOT included). xg: the '
    'X-shape (x = c1): x (X symbolic, s = st X), S S x (state 13, s = st v), or a concrete singleton X (s = 0, dummy). '
    'Placements / base (C or R0 NF) from probes/stage521_headhole_fixture.json (R62, Python); that the 148 placements '
    'are exactly those with 24 not in A, and that every normal X falls under one row, are R62 / R64 Python facts. '
    'Paths are binary numerals (leading 1 bit). members: every (t, j) with the same (xg, σ_i, s, D).')


def enc(p):
    n = 1
    for x in p: n = 2 * n + x
    return n


def btok(beta):
    return [k[0] if k[0] != 'node' else 'node%d' % k[1] for k in beta]


def Dof(t, i, w, y='y'):
    if t == 'S': return 'S'
    if t in ('y0', 'y1'): return y if t == i else w
    return (Dof(t[0], i, w, y), Dof(t[1], i, w, y))


def placements():
    P521, _ = H.load_fixture()
    return {(r['ts'], 'y%d' % r['j']): dict(t=r['t'], src=r['src'], j=r['j'], i=r['i'], bps=row['ps'])
            for r, row in zip(P521, H.elim_rows(P521))}


def rd(f):
    return [json.loads(l) for l in open(os.path.join(PR, f))]


def recs(rows, plist):
    return [dict(t=r['t'], j=r['j'], a=plist[r['pair']][0], b=plist[r['pair']][1], side=r['side'], si=r['si'],
                 sj=r.get('sj'), steps=r['cert']['steps'], beta=btok(r['cert']['beta']))
            for r in rows if r.get('res') == 'ok']


def build_mh(place):
    sys.path.insert(0, PR)
    import common  # noqa: F401  (untracked: puts the Stage 522 prototype modules on the path)
    import t2wide as W
    pairsO = W.pairs()
    pairsW = json.load(open(os.path.join(PR, 'inst_all.jsonl.pairs.json')))
    pops = [('side0', recs(rd('cert292.jsonl'), pairsO)),
            ('side1', recs(rd('cert292_side1.jsonl') + rd('f12s1b.jsonl'), pairsO)),
            ('widened', recs(rd('fpar_all.jsonl') + rd('fretry.jsonl') + rd('f14.jsonl'), pairsW))]
    out = dict(provenance=MH_PROV)
    pairs, idx = [], {}
    for nm, L in pops:
        groups = collections.OrderedDict()
        for r in L:
            pl = place[(r['t'], r['j'])]
            tau = r['a'] if r['side'] == 0 else r['b']
            D = Dof(R5.replay(pl['t'], pl['bps']), 'y%d' % pl['i'], R5.parse(tau))
            assert R5.check(D, r['si'], r['steps'], [H._tok(k) for k in r['beta']]) == 'ok'
            groups.setdefault((r['si'], R5.show(D)), []).append(r)
        certs = []
        for (si, _), rs in groups.items():
            r0 = rs[0]
            key = (r0['a'], r0['b'])
            if key not in idx: idx[key] = len(pairs); pairs.append([r0['a'], r0['b']])
            certs.append(dict(si=si, t=r0['t'], j=r0['j'], side=r0['side'], ps=[enc(p) for p in r0['steps']],
                              beta=','.join(r0['beta']),
                              members=[[t, j] for t, j, _ in sorted({(r['t'], r['j'], r['sj']) for r in rs})],
                              pair=idx[key]))
        out[nm] = certs
        print(nm, len(L), 'records ->', len(certs), 'entries')
    out['cmap'] = cmap()
    out['pairs'] = pairs
    return out


def _ptm(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]

    def go():
        tk = toks[pos[0]]; pos[0] += 1
        if tk == '(':
            if toks[pos[0]] == '.app':
                pos[0] += 1; f = go(); x = go(); pos[0] += 1; return (f, x)
            if toks[pos[0]] == '.c':
                pos[0] += 1; n = toks[pos[0]]; pos[0] += 2; return 'y' + n
        if tk == '.S': return 'S'
        raise ValueError(tk)
    return go()


def cmap():
    pat = re.compile(r'certOKH \(TwinElim\.mp (\d+) (\d+)\) (\d) \((.*) : C45\.GT Nat\) (\[.*\]) (\[.*\]) = true')
    out = []
    for l in open(os.path.join(PR, 'review_r64', 'cmap_out.lean')).read().splitlines():
        m = pat.search(l)
        if not m: continue
        a, b, fin, ts, ps, beta = m.groups()
        steps = json.loads(ps.replace('true', '1').replace('false', '0'))
        tk = [x.strip().lstrip('(').rstrip(')').strip() for x in beta[1:-1].split(',')] if beta != '[]' else []
        tk = ['node' + x.split()[1] if x.startswith('.node') else x[1:] for x in tk]
        out.append(dict(t=R5.show(_ptm(ts)), map=[int(a), int(b)], fin=int(fin), ps=[enc(p) for p in steps],
                        beta=','.join(tk)))
    print('cmap', len(out))
    return out


def th1(X): return (('S', (('S', ('S', 'S')), 'S')), (('S', X), 'S'))


def build_theta(place):
    src = [('famX.jsonl', 'x'), ('famSSv.jsonl', 'S S x')] + [('famC%d.jsonl' % n, X) for n, X in
                                                             enumerate(['S', 'S S', 'S (S S)', 'S S S', 'S S (S S)'], 1)]
    groups = collections.OrderedDict(); cnt = collections.Counter()
    for fn, thx in src:
        xg = R5.parse(thx.replace('x', 'y1'))
        for r in rd(fn):
            if r['si'] not in (23, 24, 25): continue
            if r['t'] in HARD:
                cnt[(fn, 'hard', r.get('Th1') == 'ok' or r.get('Th2') == 'ok')] += 1; continue
            if r.get('Th1') != 'ok': cnt[(fn, 'noTh1')] += 1; continue
            pl = place[(r['t'], r['j'])]
            assert pl['src'] == r['src']
            D = Dof(R5.replay(pl['t'], pl['bps']), 'y%d' % pl['i'], th1(xg), 'y0')
            s = r['sx'] if r['sx'] >= 0 else 0
            c = r['Th1_cert']
            g = groups.setdefault((fn, r['si'], s, R5.show(D)), dict(
                fn=fn, xg=thx, si=r['si'], s=s, t=r['t'], j=r['j'], ps=[enc(p) for p in c['steps']],
                beta=','.join(btok(c['beta'])), members=[]))
            g['members'].append([r['t'], r['j']])
    print('theta', dict(cnt), 'distinct', len(groups))
    return dict(provenance=TH_PROV, certs=list(groups.values()))


def dump(obj, path):
    s = json.dumps(obj, separators=(',', ':')).replace('},{', '},\n{')
    open(path, 'w').write(s + '\n')
    print('wrote', path, len(s) + 1)


def main(argv):
    outdir = argv[1] if len(argv) > 1 else HERE
    place = placements()
    dump(build_mh(place), os.path.join(outdir, 'stage523_mhcerts_fixture.json'))
    dump(build_theta(place), os.path.join(outdir, 'stage523_theta_fixture.json'))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
