# Stage 443 tests: the twin-separation peel chain (round data, the depth law, the concrete check, the Lean literals).
import pytest
import stage443_twinsep as X
import stage442_twins as T

Y1, Y2 = X.Y1, X.Y2

def test_round_property_both_twins():
    # both twins have the round property, with the same q and sW (recorded: q = 3, sW = 2, sH = 0; ry = 5 / 3)
    d1, d2 = X.round_data(Y1), X.round_data(Y2)
    for d in (d1, d2):
        assert d['q'] >= 2 and d['ry'] > 0
        assert d['lsym'][d['sW']] == 'v1'
    assert (d1['q'], d1['sW'], d1['sH'], d1['ry'], d1['rH']) == (3, 2, 0, 5, 0)
    assert (d2['q'], d2['sW'], d2['sH'], d2['ry'], d2['rH']) == (3, 2, 0, 3, 3)

def test_chain_length_law():
    # PINNED convention: depth = number of peel / expose entries = b + 3 + [j = 0] (the G7 INF separation depth);
    # the entry count is 2 b + 6 + 3 [j = 0]
    for j in range(4):
        for b in range(7):
            for y in (Y1, Y2):
                ch = X.chain(j, b, y)
                assert X.depth(ch) == b + 3 + (j == 0)
                assert len(ch) == 2 * b + 6 + 3 * (j == 0)

def test_chain_shape():
    assert X.chain(0, 1, Y1) == [('reset',), ('round', 2), ('peel', 2), ('wsucc', 2), ('peel', 2), ('wsucc', 1),
                                 ('peel', 2), ('wzero',), ('peel', 0), ('expose', 5), ('nf', X.exposure_nf(Y1))]

def test_expose_index_discovered():
    # the item normalising to S (S S y) (S (S S y)) is the 5th from the end of the template-headed spine, on both sides
    for y, n0, n in ((Y1, 54, 22), (Y2, 34, 13)):
        e = X.expose_data(y)
        assert X.EXPOSE_K in e['k_found']
        assert (e['n0'], len(e['items'])) == (n0, n)

def test_chain_checks_concretely():
    want = (T.show(X.exposure_nf(Y1)), T.show(X.exposure_nf(Y2)))
    assert want == ('S (S S (S (S (S S) S) (S S S))) (S (S S (S (S (S S) S) (S S S))))',
                    'S (S S (S (S S (S S S)) (S (S S S) S))) (S (S S (S (S S (S S S)) (S (S S S) S))))')
    for j in range(3):
        for b in range(5):
            assert X.check_chain(j, b) == want

def test_check_chain_rejects_wrong_slot():
    ch = X.chain(1, 1, Y1)
    bad = [('peel', 1) if s == ('peel', 2) else s for s in ch]
    with pytest.raises(X.ChainError):
        X._follow(Y1, 1, 1, bad)

def test_lean_round_decls_render():
    s = X.lean_round_decls()
    assert s.count('Layer2Round.ofSym') == 2
    assert 'def twinR₁ : Layer2Round twin₁ (lOf twinL₁) 3 := Layer2Round.ofSym twin₁ twin₁sym twinL₁ twinG₁ 5 0 3 2 0 ' in s
    assert 'def twinR₂ : Layer2Round twin₂ (lOf twinL₂) 3 := Layer2Round.ofSym twin₂ twin₂sym twinL₂ twinG₂ 3 3 3 2 0 ' in s
    tail = ('(by decide) rfl (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) '
            '(by decide)')
    assert s.count(tail) == 2
    # the twin literals (STerm renderings of twin₁ / twin₂)
    assert 'def twin₁sym : STerm := (.app (.app .S (.app (.app .S (.app .S .S)) .S)) (.app (.app .S .S) .S))' in s
    assert 'def twin₂sym : STerm := ' in s and 'Term :=' not in s.replace('STerm :=', '')

def test_lean_plan_mentions_indices():
    p = X.lean_plan(1, 1)
    assert 'saw2F_round twinR₁ 0 1' in p and 'saw2W_succ twinR₁ 0' in p and 'saw2W_zero' in p
    assert 'joinable_aligned hEng₁ hEng₂ h (i := 7)' in p and 'from-end 5' in p

def _list_elems(lit):
    """split a rendered Lean list [a, b, ...] of STerm literals at top-level commas"""
    body, out, depth, cur = lit.strip()[1:-1], [], 0, ''
    for ch in body:
        if ch == ',' and depth == 0:
            out.append(cur.strip()); cur = ''
            continue
        depth += (ch == '(') - (ch == ')')
        cur += ch
    out.append(cur.strip())
    return out

def test_lean_expose_literals():
    s = X.lean_expose_literals()
    defs = {l.split(' : ')[0][4:]: l.split(' := ', 1)[1] for l in s.splitlines() if l.startswith('def ')}
    for sub, n, pos in (('₁', 22, 16), ('₂', 13, 7)):
        el = _list_elems(defs[f'twinX{sub}as'])
        assert len(el) == n
        assert defs[f'twinX{sub}item'] == el[pos]
        assert '.var' not in defs[f'twinX{sub}item']
        assert f'position {pos}; joinable_aligned index 7' in s
    assert X.expose_positions()[1] == 7

def test_mentions_walks_tree():
    assert X.mentions(('app', 'S', ('app', 'v0', 'S')), 'v0')
    assert not X.mentions(('app', 'S', ('app', 'v01', 'S')), 'v0')
