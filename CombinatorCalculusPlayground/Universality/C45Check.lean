--! # Stage 494 (part 3): R48's symbolic certifier as a kernel-checkable proof checker, with one soundness lemma per rule
-- A symbolic term (`Sym`) stands for its instances (`Inst`): `S` for `S`; a metavariable `X r k` for any pure term in
-- state `r` (kind `k`: 0 plain, 1 top = the obligation's own pure argument `a`, 2 desc = an unfold descendant of the
-- top in the same state, whose measure `mu r` is below the bound `B = mu r a`); `T q s` for any term with profile `P q`
-- and ω-state `s`. Distinct occurrences are instantiated independently (R48 review I1: a generalisation).
--
-- A proof is a token list (`Tok`) read in prefix order against a goal stack (`runChk`); each token checks its rule
-- and replaces the first goal by its premises. Rules (`applySp`, R48 §3.4): `pure` (no `T`), `word` (`T` applied to
-- pure arguments whose states drive `q` to 4), `step` (one head S-step), `ctx` (pure head and pure arguments around
-- the one argument carrying `T`), `lem` (Profile lemma of an allowed pure prefix, or the induction hypothesis on a
-- desc metavariable of state `SELF`, collapsing `f u` to a fresh `T`), `split` (several copies of `T`: one premise
-- per copy, the other copies replaced by pure placeholders of their ω-state — the inert-constant ω-split), `unfold`
-- (case split by Q_r for `r ∈ {6, 7, 8, 9}`).
--
-- **`runChk_sound`** [kernel]: if the checker accepts, every goal is valid (every instance is certified), given the
-- Profile lemma for the states in `L` and the induction hypothesis for desc metavariables of state `SELF`.
import CombinatorCalculusPlayground.Universality.C45Sem

namespace C45

open GT
open CertAut (hd)

-- ## Profiles

/-- H's run from `q` along a word of states. -/
def run (q : Nat) : List Nat → Nat
  | [] => q
  | r :: rs => run (hd q r) rs

/-- **R48's profile P_q**: `t` applied to pure arguments whose states drive H from `q` to 4 is certified. -/
def P (q : Nat) (t : Tm) : Prop :=
  ∀ xs : List Tm, (∀ x ∈ xs, Pure x) → run q (xs.map h) = 4 → Cert (apps t xs)

theorem P_app {q : Nat} {t x : Tm} (hP : P q t) (hx : Pure x) : P (hd q (h x)) (.app t x) := by
  intro xs hxs hr
  refine hP (x :: xs) ?_ (by simpa [run] using hr)
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem cert_of_P4 {t : Tm} (hP : P 4 t) : Cert t := hP [] (by simp) rfl

/-- the 34 reachable pairs (H state, ω-state) of one-`Y` terms (R47's ω-product). -/
def PAIRS : List (Nat × Nat) := [
  (1, 10), (3, 8), (4, 8), (4, 10), (11, 8), (11, 10), (12, 10), (13, 8), (14, 10), (15, 8), (16, 8), (17, 10),
  (18, 10), (19, 10), (20, 8), (21, 10), (22, 8), (23, 10), (24, 10), (25, 8), (26, 8), (26, 10), (27, 10), (28, 8),
  (29, 8), (30, 10), (31, 10), (32, 8), (33, 10), (34, 10), (35, 10), (36, 8), (37, 10), (38, 10)]

/-- **R48's Profile lemma at `a`**: `P_q(t) ⇒ P_{d(h a, q)}(a t)` for every reachable pair. -/
def ProfileAt (a : Tm) : Prop :=
  ∀ q s t, (q, s) ∈ PAIRS → P q t → srun t = s → P (hd (h a) q) (.app a t)

/-- the Profile lemma for every pure term in state `r`. -/
def Profile (r : Nat) : Prop := ∀ a, Pure a → h a = r → ProfileAt a

/-- the number of leaves. -/
def size : Tm → Nat
  | .app f x => size f + size x
  | _ => 1

theorem size_pos : ∀ t : Tm, 0 < size t
  | .S => Nat.one_pos
  | .c _ => Nat.one_pos
  | .app f _ => by have := size_pos f; simp only [size]; omega

/-- the induction measure of R48's strata B (`m`, state 7) and C (`size`, state 8). -/
def mu (r : Nat) (x : Tm) : Nat := if r = 8 then size x else m x

-- ## Symbolic terms

inductive Sym where
  | S : Sym
  | X (r k : Nat) : Sym
  | T (q s : Nat) : Sym
  | app (f x : Sym) : Sym
deriving DecidableEq, Repr

namespace Sym

/-- the number of `T` occurrences. -/
def nT : Sym → Nat
  | .T _ _ => 1
  | .app f x => nT f + nT x
  | _ => 0

/-- the H state of a `T`-free symbolic term. -/
def st : Sym → Nat
  | .S => 0
  | .X r _ => r
  | .T _ _ => 1
  | .app f x => hd (st f) (st x)

def apps (e : Sym) : List Sym → Sym
  | [] => e
  | x :: xs => apps (.app e x) xs

def spineAux : Sym → List Sym → Sym × List Sym
  | .app f x, acc => spineAux f (x :: acc)
  | e, acc => (e, acc)

/-- head and arguments. -/
def spine (e : Sym) : Sym × List Sym := spineAux e []

theorem spineAux_spec : ∀ (e : Sym) (acc : List Sym), apps (spineAux e acc).1 (spineAux e acc).2 = apps e acc
  | .app f x, acc => spineAux_spec f (x :: acc)
  | .S, _ => rfl
  | .X _ _, _ => rfl
  | .T _ _, _ => rfl

theorem spine_spec (e : Sym) : apps e.spine.1 e.spine.2 = e := spineAux_spec e []

theorem apps_append (e : Sym) (xs ys : List Sym) : apps e (xs ++ ys) = apps (apps e xs) ys := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih => exact ih _

end Sym

/-- the symbolic term for a pure term of state `r` and kind `k`: literal for the literal states 0, 2, 5. -/
def lit (r k : Nat) : Sym :=
  if r = 0 then .S else if r = 2 then .app .S .S else if r = 5 then .app .S (.app .S .S) else .X r k

/-- **The instances of a symbolic term** (bound `B` for top/desc metavariables). -/
def Inst (B : Nat) : Sym → Tm → Prop
  | .S, x => x = .S
  | .X r k, x => Pure x ∧ h x = r ∧ (k = 1 → mu r x ≤ B) ∧ (k = 2 → mu r x < B)
  | .T q s, x => P q x ∧ srun x = s
  | .app f y, x => ∃ x₁ x₂, x = .app x₁ x₂ ∧ Inst B f x₁ ∧ Inst B y x₂

/-- argument lists, pointwise. -/
def IArgs (B : Nat) : List Sym → List Tm → Prop
  | [], [] => True
  | a :: as, x :: xs => Inst B a x ∧ IArgs B as xs
  | _, _ => False

/-- a symbolic term is valid if every instance is certified. -/
def Valid (B : Nat) (e : Sym) : Prop := ∀ x, Inst B e x → Cert x

variable {B : Nat}

theorem inst_apps : ∀ {e : Sym} {args : List Sym} {x : Tm}, Inst B (Sym.apps e args) x →
    ∃ xe xs, x = apps xe xs ∧ Inst B e xe ∧ IArgs B args xs
  | _, [], x, hx => ⟨x, [], rfl, hx, trivial⟩
  | e, a :: as, _, hx => by
    obtain ⟨xe', xs, rfl, he', has⟩ := inst_apps (e := .app e a) (args := as) hx
    obtain ⟨xe, xa, rfl, he, ha⟩ := he'
    exact ⟨xe, xa :: xs, rfl, he, ha, has⟩

theorem inst_apps_mk : ∀ {e : Sym} {args : List Sym} {xe : Tm} {xs : List Tm}, Inst B e xe → IArgs B args xs →
    Inst B (Sym.apps e args) (apps xe xs)
  | _, [], _, [], he, _ => he
  | e, a :: _, xe, x :: _, he, ⟨ha, has⟩ => inst_apps_mk (e := .app e a) (xe := .app xe x) ⟨xe, x, rfl, he, ha⟩ has
  | _, [], _, _ :: _, _, h => h.elim
  | _, _ :: _, _, [], _, h => h.elim

theorem iargs_append : ∀ {p q : List Sym} {xs : List Tm}, IArgs B (p ++ q) xs →
    ∃ xp xq, xs = xp ++ xq ∧ IArgs B p xp ∧ IArgs B q xq
  | [], _, xs, h => ⟨[], xs, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: p, q, x :: xs, ⟨ha, h⟩ => by
    obtain ⟨xp, xq, rfl, hp, hq⟩ := iargs_append (p := p) (q := q) h
    exact ⟨x :: xp, xq, rfl, ⟨ha, hp⟩, hq⟩

theorem iargs_append_mk : ∀ {p q : List Sym} {xp xq : List Tm}, IArgs B p xp → IArgs B q xq →
    IArgs B (p ++ q) (xp ++ xq)
  | [], _, [], _, _, hq => hq
  | _ :: _, _, _ :: _, _, ⟨ha, hp⟩, hq => ⟨ha, iargs_append_mk hp hq⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem inst_pure : ∀ {e : Sym} {x : Tm}, e.nT = 0 → Inst B e x → Pure x ∧ h x = e.st
  | .S, x, _, hx => by subst hx; exact ⟨rfl, rfl⟩
  | .X _ _, _, _, hx => ⟨hx.1, hx.2.1⟩
  | .T _ _, _, hn, _ => by simp [Sym.nT] at hn
  | .app f y, _, hn, hx => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT, Nat.add_eq_zero_iff] at hn
    have ⟨p₁, e₁⟩ := inst_pure hn.1 h₁
    have ⟨p₂, e₂⟩ := inst_pure hn.2 h₂
    exact ⟨pure_app.mpr ⟨p₁, p₂⟩, by simp only [h, Sym.st, e₁, e₂]⟩

theorem iargs_pure : ∀ {as : List Sym} {xs : List Tm}, as.all (fun a => a.nT == 0) = true → IArgs B as xs →
    (∀ x ∈ xs, Pure x) ∧ xs.map h = as.map Sym.st
  | [], [], _, _ => ⟨by simp, rfl⟩
  | a :: as, x :: xs, hall, ⟨ha, has⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    have ⟨px, ex⟩ := inst_pure hall.1 ha
    have ⟨pxs, exs⟩ := iargs_pure hall.2 has
    refine ⟨?_, by simp only [List.map_cons, ex, exs]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact px
    · exact pxs y hy
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem inst_lit {r k : Nat} {x : Tm} (hp : Pure x) (hr : h x = r) (h1 : k = 1 → mu r x ≤ B)
    (h2 : k = 2 → mu r x < B) : Inst B (lit r k) x := by
  unfold lit
  split
  · subst hr; rw [q0 hp ‹_›]; rfl
  split
  · subst hr; rw [q2 hp ‹_›]; exact ⟨_, _, rfl, rfl, rfl⟩
  split
  · subst hr; rw [q5 hp ‹_›]; exact ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
  exact ⟨hp, hr, h1, h2⟩

theorem inst_lit0 {r : Nat} {x : Tm} (hp : Pure x) (hr : h x = r) : Inst B (lit r 0) x :=
  inst_lit hp hr (by intro h; cases h) (by intro h; cases h)

-- ## The rules

/-- may the Profile lemma be applied to the pure prefix `f`? (a proved state, or the IH on a desc metavariable) -/
def allowed (L : List Nat) (SELF : Nat) (f : Sym) : Bool := f.nT == 0 && (L.contains f.st || f == .X SELF 2)

/-- the abstract state `(q, s)` of a one-`T` term built from `T` by pure arguments and allowed prefixes. -/
def absT (L : List Nat) (SELF : Nat) : Sym → Option (Nat × Nat)
  | .T q s => some (q, s)
  | .app f x =>
    if f.nT != 0 && x.nT == 0 then
      match absT L SELF f with
      | some p => some (hd p.1 x.st, hd p.2 x.st)
      | none => none
    else if allowed L SELF f && x.nT != 0 then
      match absT L SELF x with
      | some p => if PAIRS.contains p then some (hd f.st p.1, hd f.st p.2) else none
      | none => none
    else none
  | _ => none

/-- the hypotheses of a stratum: the Profile lemma for the states in `L`, the IH below the bound `B` for `SELF`. -/
structure Hyp (L : List Nat) (SELF B : Nat) : Prop where
  lem : ∀ r ∈ L, Profile r
  ih : ∀ a, Pure a → h a = SELF → mu SELF a < B → ProfileAt a

variable {L : List Nat} {SELF : Nat}

theorem profileAt_of_allowed (H : Hyp L SELF B) {f : Sym} {x : Tm} (hal : allowed L SELF f = true)
    (hx : Inst B f x) : ProfileAt x ∧ Pure x ∧ h x = f.st := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at hal
  have ⟨px, ex⟩ := inst_pure hal.1 hx
  refine ⟨?_, px, ex⟩
  rcases hal.2 with hL | hX
  · exact H.lem _ hL x px ex
  · obtain rfl := hX
    exact H.ih x px hx.2.1 (hx.2.2.2 rfl)

theorem absT_sound (H : Hyp L SELF B) : ∀ {u : Sym} {x : Tm} {p : Nat × Nat}, absT L SELF u = some p →
    Inst B u x → P p.1 x ∧ srun x = p.2
  | .T q s, x, p, ha, hx => by
    simp only [absT, Option.some.injEq] at ha
    subst ha; exact hx
  | .app f y, x, p, ha, hx => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [absT] at ha
    split at ha
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      split at ha
      · rename_i p' hp'
        simp only [Option.some.injEq] at ha
        subst ha
        have ⟨hP, hs⟩ := absT_sound H hp' h₁
        have ⟨px, ex⟩ := inst_pure hc.2 h₂
        refine ⟨?_, ?_⟩
        · rw [← ex]; exact P_app hP px
        · simp only [srun, hs, srun_pure px, ex]
      · cases ha
    · split at ha
      · rename_i hc'
        simp only [Bool.and_eq_true] at hc'
        split at ha
        · rename_i p' hp'
          split at ha
          · rename_i hmem
            simp only [Option.some.injEq] at ha
            subst ha
            have ⟨hP, hs⟩ := absT_sound H hp' h₂
            have ⟨hpro, px, ex⟩ := profileAt_of_allowed H hc'.1 h₁
            have hmem' : (p'.1, p'.2) ∈ PAIRS := List.contains_iff_mem.mp hmem
            refine ⟨?_, ?_⟩
            · rw [← ex]; exact hpro _ _ _ hmem' hP hs
            · simp only [srun, hs, srun_pure px, ex]
          · cases ha
        · cases ha
      · cases ha
  | .S, _, _, ha, _ => by simp [absT] at ha
  | .X _ _, _, _, ha, _ => by simp [absT] at ha

/-- the proof tokens. -/
inductive Tok where
  | pure | word | step
  | ctx (i : Nat)
  | lem (i : Nat)
  | split | unfold
deriving DecidableEq, Repr

/-- `l = pre ++ m :: post` with `|pre| = n`. -/
def splitAt3 {α : Type} : Nat → List α → Option (List α × α × List α)
  | 0, a :: l => some ([], a, l)
  | n + 1, a :: l =>
    match splitAt3 n l with
    | some r => some (a :: r.1, r.2.1, r.2.2)
    | none => none
  | _, [] => none

theorem splitAt3_spec {α : Type} : ∀ {n : Nat} {l : List α} {r : List α × α × List α}, splitAt3 n l = some r →
    l = r.1 ++ r.2.1 :: r.2.2
  | 0, a :: l, r, hs => by simp only [splitAt3, Option.some.injEq] at hs; subst hs; rfl
  | n + 1, a :: l, r, hs => by
    simp only [splitAt3] at hs
    split at hs
    · rename_i r' hr'
      simp only [Option.some.injEq] at hs; subst hs
      simp only [List.cons_append, splitAt3_spec hr']
    · cases hs
  | _ + 1, [], _, hs => by simp [splitAt3] at hs
  | 0, [], _, hs => by simp [splitAt3] at hs

/-- the placeholder for a split-off copy of `T` with ω-state `s`. -/
def ph (s : Nat) : Sym := lit s 0

/-- replace every `T` by its placeholder. -/
def zap : Sym → Sym
  | .T _ s => ph s
  | .app f x => .app (zap f) (zap x)
  | e => e

/-- keep the `i`-th `T` (preorder), replace the others by placeholders. -/
def track : Sym → Nat → Sym
  | .T q s, i => if i = 0 then .T q s else ph s
  | .app f x, i => if i < f.nT then .app (track f i) (zap x) else .app (zap f) (track x (i - f.nT))
  | e, _ => e

/-- the kind of an unfold child of state `r'` of a metavariable of state `r` and kind `k`. -/
def ckind (r k r' : Nat) : Nat := if (k == 1 || k == 2) && r' == r then 2 else 0

/-- the unfolding cases Q_r (R48 §2.1). -/
def ucases (r k : Nat) : List Sym :=
  let ch := fun r' => lit r' (ckind r k r')
  let ss : Sym := .app .S .S
  if r = 6 then [.app ss (ch 0), .app ss (ch 6)]
  else if r = 7 then [.app ss (ch 2), .app ss (ch 7)]
  else if r = 9 then [.app .S (ch 6)]
  else if r = 8 then [.app .S (ch 5), .app .S (ch 7), .app .S (ch 8), .app .S (ch 9), .app .S (ch 10),
    .app ss (ch 5), .app ss (ch 8), .app ss (ch 9)]
  else []

/-- the rules that read the spine (head, arguments). -/
def applySp (L : List Nat) (SELF : Nat) : Tok → Sym → List Sym → Option (List Sym)
  | .word, .T q _, args => if args.all (fun a => a.nT == 0) && run q (args.map Sym.st) == 4 then some [] else none
  | .step, .S, a :: b :: d :: rest => some [Sym.apps (.app (.app a d) (.app b d)) rest]
  | .ctx i, hd, args =>
    match splitAt3 i args with
    | some r => if hd.nT == 0 && r.1.all (fun a => a.nT == 0) && r.2.2.all (fun a => a.nT == 0)
        then some [r.2.1] else none
    | none => none
  | .lem i, hd, args =>
    match splitAt3 i args with
    | some r =>
      if allowed L SELF (Sym.apps hd r.1) && r.2.1.nT != 0 then
        match absT L SELF (.app (Sym.apps hd r.1) r.2.1) with
        | some p => some [Sym.apps (.T p.1 p.2) r.2.2]
        | none => none
      else none
    | none => none
  | .unfold, .X r k, args =>
    if r == 6 || r == 7 || r == 8 || r == 9 then some ((ucases r k).map (fun e => Sym.apps e args)) else none
  | _, _, _ => none

/-- one rule: the premises replacing the goal `e`, if the rule applies. -/
def apply (L : List Nat) (SELF : Nat) (t : Tok) (e : Sym) : Option (List Sym) :=
  match t with
  | .pure => if e.nT == 0 then some [] else none
  | .split => if 2 ≤ e.nT then some ((List.range e.nT).map (track e)) else none
  | t => applySp L SELF t e.spine.1 e.spine.2

/-- **the checker**: tokens in prefix order against a goal stack. -/
def runChk (L : List Nat) (SELF : Nat) : List Tok → List Sym → Bool
  | [], gs => gs.isEmpty
  | _ :: _, [] => false
  | t :: ts, g :: gs =>
    match apply L SELF t g with
    | some cs => runChk L SELF ts (cs ++ gs)
    | none => false

-- ## Soundness of `unfold`

theorem inst_child {r k r' : Nat} {x u : Tm} (hk1 : k = 1 → mu r x ≤ B) (hk2 : k = 2 → mu r x < B) (pu : Pure u)
    (hu : h u = r') (hm : r' = r → mu r u < mu r x) : Inst B (lit r' (ckind r k r')) u := by
  apply inst_lit pu hu
  · intro h1; simp only [ckind] at h1; split at h1 <;> cases h1
  · intro h2
    simp only [ckind] at h2
    split at h2
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨hk, rfl⟩ := hc
      have := hm rfl
      rcases hk with rfl | rfl
      · exact Nat.lt_of_lt_of_le this (hk1 rfl)
      · exact Nat.lt_trans this (hk2 rfl)
    · cases h2

theorem inst_SS_app {e : Sym} {u : Tm} (he : Inst B e u) : Inst B (.app (.app .S .S) e) (.app SS u) :=
  ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, he⟩

theorem inst_S_app {e : Sym} {u : Tm} (he : Inst B e u) : Inst B (.app .S e) (.app .S u) :=
  ⟨_, _, rfl, rfl, he⟩

/-- **unfold is sound**: an instance of `X r k` reduces to an instance of one of the cases Q_r. -/
theorem unfold_sound {r k : Nat} {x : Tm} (hx : Inst B (.X r k) x)
    (hr : (r == 6 || r == 7 || r == 8 || r == 9) = true) : ∃ e ∈ ucases r k, ∃ y, Steps x y ∧ Inst B e y := by
  obtain ⟨px, hxr, hk1, hk2⟩ := hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with ((rfl | rfl) | rfl) | rfl
  · obtain ⟨u, hs, pu, hu, hm⟩ := (q67 x px).1 hxr
    rcases hu with hu | hu
    · exact ⟨_, by simp [ucases], _, hs, inst_SS_app (inst_child hk1 hk2 pu hu (by intro e; cases e))⟩
    · exact ⟨_, by simp [ucases], _, hs, inst_SS_app (inst_child hk1 hk2 pu hu (by intro; simpa [mu] using hm))⟩
  · obtain ⟨u, hs, pu, hu, hm⟩ := (q67 x px).2 hxr
    rcases hu with hu | hu
    · exact ⟨_, by simp [ucases], _, hs, inst_SS_app (inst_child hk1 hk2 pu hu (by intro e; cases e))⟩
    · exact ⟨_, by simp [ucases], _, hs, inst_SS_app (inst_child hk1 hk2 pu hu (by intro; simpa [mu] using hm))⟩
  · have hsz : ∀ f u : Tm, mu 8 u < mu 8 (.app f u) := by
      intro f u; have := size_pos f; simp only [mu, if_true, size]; omega
    rcases q8 px hxr with ⟨u, rfl, pu, hu⟩ | ⟨u, rfl, pu, hu⟩
    · rcases hu with hu | hu | hu | hu | hu
      · exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
    · rcases hu with hu | hu | hu
      · exact ⟨_, by simp [ucases], _, .refl _, inst_SS_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_SS_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
      · exact ⟨_, by simp [ucases], _, .refl _, inst_SS_app (inst_child hk1 hk2 pu hu (fun _ => hsz _ _))⟩
  · obtain ⟨u, rfl, pu, hu⟩ := q9 px hxr
    exact ⟨_, by simp [ucases], _, .refl _, inst_S_app (inst_child hk1 hk2 pu hu (by intro e; cases e))⟩

-- ## Soundness of `split`: label the copies of `T`, certify each label, combine by confluence

abbrev Lab := GT (Option Nat)

def labT (o : Nat) (b : Bool) : Option Nat := if b then some o else none

def keepAt (j : Nat) : Option Nat → Bool
  | some i => decide (i = j)
  | none => false

def below (n : Nat) : Option Nat → Bool
  | some i => decide (i < n)
  | none => false

/-- label the `Y`s of the instance of the `i`-th copy of `T` by `o + i`. -/
def labI : Sym → Tm → Nat → Lab
  | .T _ _, x, o => x.map (labT o)
  | .app f y, .app x₁ x₂, o => .app (labI f x₁ o) (labI y x₂ (o + f.nT))
  | _, x, _ => x.map (labT 0)

/-- every `Y` replaced by `Z`. -/
def zY (x : Tm) : Tm := x.map (fun _ => false)

theorem zY_pure : ∀ x : Tm, Pure (zY x)
  | .S => rfl
  | .c _ => rfl
  | .app f x => pure_app.mpr ⟨zY_pure f, zY_pure x⟩

theorem h_zY : ∀ x : Tm, h (zY x) = srun x
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [zY, GT.map] at *; simp only [h, srun, ← h_zY f, ← h_zY x, zY]

theorem pure_map {φ : Bool → Bool} (hφ : φ false = false) : ∀ {x : Tm}, Pure x → x.map φ = x
  | .S, _ => rfl
  | .c b, hx => by cases b <;> simp_all [Pure, hasY, GT.map]
  | .app f x, hx => by
    have ⟨hf, hx⟩ := pure_app.mp hx
    simp only [GT.map, pure_map hφ hf, pure_map hφ hx]

theorem allC_pure : ∀ {x : Tm}, Pure x → AllC (fun b => b = false) x
  | .S, _ => trivial
  | .c b, hx => by cases b <;> simp_all [Pure, hasY, AllC]
  | .app f x, hx => by
    have ⟨hf, hx⟩ := pure_app.mp hx
    exact ⟨allC_pure hf, allC_pure hx⟩

theorem allC_map {α β : Type} {pr : α → Prop} {pr' : β → Prop} {φ : α → β} (hφ : ∀ a, pr a → pr' (φ a)) :
    ∀ {t : GT α}, AllC pr t → AllC pr' (t.map φ)
  | .S, _ => trivial
  | .c a, h => hφ a h
  | .app _ _, h => ⟨allC_map hφ h.1, allC_map hφ h.2⟩

theorem allC_mono {α : Type} {pr pr' : α → Prop} (hφ : ∀ a, pr a → pr' a) : ∀ {t : GT α}, AllC pr t → AllC pr' t
  | .S, _ => trivial
  | .c a, h => hφ a h
  | .app _ _, h => ⟨allC_mono hφ h.1, allC_mono hφ h.2⟩

theorem labI_erase : ∀ (e : Sym) (x : Tm) (o : Nat), (labI e x o).map Option.isSome = x
  | .T _ _, x, o => by
    simp only [labI, map_map]; exact map_id' (fun b => by cases b <;> rfl) x
  | .app f y, .app x₁ x₂, o => by simp only [labI, GT.map, labI_erase f x₁, labI_erase y x₂]
  | .app _ _, .S, _ => rfl
  | .app _ _, .c b, _ => by cases b <;> rfl
  | .S, x, _ => by simp only [labI, map_map]; exact map_id' (fun b => by cases b <;> rfl) x
  | .X _ _, x, _ => by simp only [labI, map_map]; exact map_id' (fun b => by cases b <;> rfl) x

theorem keep_pure {x : Tm} (hx : Pure x) (o j : Nat) : (x.map (labT o)).map (keepAt j) = x := by
  rw [map_map]; exact pure_map (by simp [labT, keepAt]) hx

theorem keep_T (x : Tm) (o j : Nat) : (x.map (labT o)).map (keepAt j) = if j = o then x else zY x := by
  rw [map_map]
  split
  · subst j; exact map_id' (fun b => by cases b <;> simp [labT, keepAt]) x
  · rename_i hj
    have hne : decide (o = j) = false := decide_eq_false (Ne.symm hj)
    exact map_congr (fun b => by cases b <;> simp only [Function.comp, labT, keepAt, hne, if_true, if_false] <;> rfl) x

theorem inst_ph {s : Nat} {x : Tm} (hs : srun x = s) : Inst B (ph s) (zY x) :=
  inst_lit0 (zY_pure x) (by rw [h_zY, hs])

theorem labI_zap : ∀ {e : Sym} {x : Tm} {o j : Nat}, Inst B e x → (j < o ∨ o + e.nT ≤ j) →
    Inst B (zap e) ((labI e x o).map (keepAt j))
  | .T q s, x, o, j, hx, hj => by
    simp only [labI, zap, keep_T]
    have : j ≠ o := by simp only [Sym.nT] at hj; omega
    simp only [this, if_false]
    exact inst_ph hx.2
  | .app f y, x, o, j, hx, hj => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT] at hj
    exact ⟨_, _, rfl, labI_zap h₁ (by omega), labI_zap h₂ (by omega)⟩
  | .S, x, o, j, hx, _ => by
    simp only [labI, zap]; rw [keep_pure (inst_pure rfl hx).1]; exact hx
  | .X _ _, x, o, j, hx, _ => by
    simp only [labI, zap]; rw [keep_pure (inst_pure rfl hx).1]; exact hx

theorem labI_track : ∀ {e : Sym} {x : Tm} {o i : Nat}, Inst B e x → i < e.nT →
    Inst B (track e i) ((labI e x o).map (keepAt (o + i)))
  | .T q s, x, o, i, hx, hi => by
    simp only [Sym.nT] at hi
    obtain rfl : i = 0 := by omega
    simp only [labI, track, keep_T, Nat.add_zero, if_true]
    exact hx
  | .app f y, x, o, i, hx, hi => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT] at hi
    simp only [track, labI, GT.map]
    split
    · exact ⟨_, _, rfl, labI_track h₁ ‹_›, labI_zap h₂ (by omega)⟩
    · refine ⟨_, _, rfl, labI_zap h₁ (by omega), ?_⟩
      have e : o + i = o + f.nT + (i - f.nT) := by omega
      rw [e]; exact labI_track h₂ (by omega)
  | .S, _, _, _, _, hi => by simp [Sym.nT] at hi
  | .X _ _, _, _, _, _, hi => by simp [Sym.nT] at hi

theorem allC_true : ∀ t : Tm, AllC (fun _ => True) t
  | .S => trivial
  | .c _ => trivial
  | .app f x => ⟨allC_true f, allC_true x⟩

theorem labI_labels : ∀ {e : Sym} {x : Tm} {o : Nat}, Inst B e x →
    AllC (fun a => ∀ i, a = some i → o ≤ i ∧ i < o + e.nT) (labI e x o)
  | .T _ _, x, o, _ => by
    simp only [labI, Sym.nT]
    refine allC_map (pr := fun _ => True) (fun b _ i hb => ?_) (allC_true x)
    cases b
    · simp [labT] at hb
    · simp only [labT, if_true, Option.some.injEq] at hb
      subst hb; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | .app f y, x, o, hx => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [labI, Sym.nT]
    exact ⟨allC_mono (fun a ha i hi => by have := ha i hi; exact ⟨by omega, by omega⟩) (labI_labels h₁),
      allC_mono (fun a ha i hi => by have := ha i hi; exact ⟨by omega, by omega⟩) (labI_labels h₂)⟩
  | .S, x, _, hx => by
    simp only [labI]
    exact allC_map (fun b hb i hi => by subst hb; simp [labT] at hi) (allC_pure (inst_pure rfl hx).1)
  | .X _ _, x, _, hx => by
    simp only [labI]
    exact allC_map (fun b hb i hi => by subst hb; simp [labT] at hi) (allC_pure (inst_pure rfl hx).1)

/-- **combining labels** (R48 §3.3 (ii) with review I2): if a labelled term is certified for each label `i < n`
separately and carries no other label, then it is certified for all labels at once (confluence). -/
theorem certP_isSome_of_each {n : Nat} {u : Lab} (hi : ∀ i < n, CertP (keepAt i) u)
    (hlab : AllC (fun a => ∀ i, a = some i → i < n) u) : CertP Option.isSome u := by
  have hall : ∀ k ≤ n, CertP (below k) u := by
    intro k hk
    induction k with
    | zero =>
      refine (show CertP (fun _ => false) u from ⟨u, .refl u, AppliedP.none u⟩).mono ?_
      intro a ha; cases a <;> simp [below] at ha
    | succ k ih =>
      refine (CertP.combine (ih (by omega)) (hi k (by omega))).mono ?_
      intro a ha
      cases a with
      | none => simp [below] at ha
      | some i =>
        simp only [below, decide_eq_true_eq] at ha
        simp only [below, keepAt, Bool.or_eq_true, decide_eq_true_eq]
        omega
  obtain ⟨D, hD, haD⟩ := hall n (Nat.le_refl _)
  have hl : AllC (fun a => Option.isSome a = true → below n a = true) D := by
    refine AllC.steps hD (allC_mono ?_ hlab)
    intro a ha hs
    cases a with
    | none => simp at hs
    | some i => have := ha i rfl; simp [below]; omega
  exact ⟨D, hD, AppliedP.mono_on hl haD⟩

/-- erase the labels of a certified labelled term. -/
theorem cert_of_isSome {u : Lab} (h : CertP Option.isSome u) : Cert (u.map Option.isSome) :=
  CertP.map (φ := Option.isSome) (p := id) h

/-- **split is sound** (the inert-constant ω-split, R48 §3.3 with review I2): if each copy of `T`, kept alone with the
other copies replaced by placeholders, is valid, then the term is valid. -/
theorem split_sound {e : Sym} {x : Tm} (hx : Inst B e x) (hv : ∀ i < e.nT, Valid B (track e i)) : Cert x := by
  have hi : ∀ i < e.nT, CertP (keepAt i) (labI e x 0) := by
    intro i hi
    have hc := hv i hi _ (by simpa using labI_track (o := 0) hx hi)
    exact (CertP.of_map hc).mono (fun a ha => ha)
  have hc := cert_of_isSome (certP_isSome_of_each hi
    (allC_mono (fun a ha i hi => by have := ha i hi; omega) (labI_labels (o := 0) hx)))
  rwa [labI_erase] at hc

-- ## Soundness of the checker

theorem cert_of_mem_append {xs ys : List Tm} {m : Tm} (hx : ∀ x ∈ xs, Cert x) (hm : Cert m) (hy : ∀ y ∈ ys, Cert y) :
    ∀ z ∈ xs ++ m :: ys, Cert z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hx z hz
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact hm
    · exact hy z hz

theorem applySp_sound (H : Hyp L SELF B) {t : Tok} {e : Sym} {args cs : List Sym}
    (ha : applySp L SELF t e args = some cs) (hc : ∀ c ∈ cs, Valid B c) : Valid B (Sym.apps e args) := by
  intro x hx
  obtain ⟨xh, xs, rfl, hh, hargs⟩ := inst_apps hx
  unfold applySp at ha
  split at ha
  · -- word
    rename_i q s args
    split at ha
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      have ⟨pxs, exs⟩ := iargs_pure hw.1 hargs
      exact hh.1 xs pxs (by rw [exs]; exact hw.2)
    · cases ha
  · -- step
    rename_i a b d rest
    simp only [Option.some.injEq] at ha
    subst ha
    obtain rfl : xh = .S := hh
    obtain ⟨xa, xs₁, rfl, ha', hb'⟩ : ∃ xa xs₁, xs = xa :: xs₁ ∧ Inst B a xa ∧ IArgs B (b :: d :: rest) xs₁ := by
      cases xs with
      | nil => exact hargs.elim
      | cons xa xs₁ => exact ⟨xa, xs₁, rfl, hargs.1, hargs.2⟩
    obtain ⟨xb, xs₂, rfl, hb₁, hd'⟩ : ∃ xb xs₂, xs₁ = xb :: xs₂ ∧ Inst B b xb ∧ IArgs B (d :: rest) xs₂ := by
      cases xs₁ with
      | nil => exact hb'.elim
      | cons xb xs₂ => exact ⟨xb, xs₂, rfl, hb'.1, hb'.2⟩
    obtain ⟨xd, xr, rfl, hd₁, hr⟩ : ∃ xd xr, xs₂ = xd :: xr ∧ Inst B d xd ∧ IArgs B rest xr := by
      cases xs₂ with
      | nil => exact hd'.elim
      | cons xd xr => exact ⟨xd, xr, rfl, hd'.1, hd'.2⟩
    have hv := hc _ (List.mem_singleton_self _) _
      (inst_apps_mk (xe := .app (.app xa xd) (.app xb xd)) ⟨_, _, rfl, ⟨_, _, rfl, ha', hd₁⟩, ⟨_, _, rfl, hb₁, hd₁⟩⟩ hr)
    exact CertP.of_steps (steps_apps (.single (.S_red xa xb xd)) xr) hv
  · -- ctx
    split at ha
    · rename_i r hr
      split at ha
      · rename_i hcond
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [splitAt3_spec hr] at hargs
        obtain ⟨xp, xq', rfl, hp, hq'⟩ := iargs_append hargs
        obtain ⟨xm, xq, rfl, hm, hq⟩ : ∃ xm xq, xq' = xm :: xq ∧ Inst B r.2.1 xm ∧ IArgs B r.2.2 xq := by
          cases xq' with
          | nil => exact hq'.elim
          | cons xm xq => exact ⟨xm, xq, rfl, hq'.1, hq'.2⟩
        have pxh := (inst_pure hcond.1.1 hh).1
        have pxp := (iargs_pure hcond.1.2 hp).1
        have pxq := (iargs_pure hcond.2 hq).1
        exact cert_apps (cert_pure pxh) (cert_of_mem_append (fun z hz => cert_pure (pxp z hz))
          (hc _ (List.mem_singleton_self _) _ hm) (fun z hz => cert_pure (pxq z hz)))
      · cases ha
    · cases ha
  · -- lem
    split at ha
    · rename_i r hr
      split at ha
      · rename_i hcond
        split at ha
        · rename_i p hp
          simp only [Option.some.injEq] at ha
          subst ha
          rw [splitAt3_spec hr] at hargs
          obtain ⟨xp, xq', rfl, hpre, hq'⟩ := iargs_append hargs
          obtain ⟨xm, xq, rfl, hm, hq⟩ : ∃ xm xq, xq' = xm :: xq ∧ Inst B r.2.1 xm ∧ IArgs B r.2.2 xq := by
            cases xq' with
            | nil => exact hq'.elim
            | cons xm xq => exact ⟨xm, xq, rfl, hq'.1, hq'.2⟩
          have hf : Inst B (Sym.apps e r.1) (apps xh xp) := inst_apps_mk hh hpre
          have hT := absT_sound H hp (x := .app (apps xh xp) xm) ⟨_, _, rfl, hf, hm⟩
          have hv := hc _ (List.mem_singleton_self _) _ (inst_apps_mk (e := .T p.1 p.2) hT hq)
          rwa [apps_append]
        · cases ha
      · cases ha
    · cases ha
  · -- unfold
    rename_i r k args'
    split at ha
    · rename_i hr
      simp only [Option.some.injEq] at ha
      subst ha
      obtain ⟨c, hcmem, y, hs, hy⟩ := unfold_sound hh hr
      have hv := hc _ (List.mem_map.mpr ⟨c, hcmem, rfl⟩) _ (inst_apps_mk hy hargs)
      exact CertP.of_steps (steps_apps hs xs) hv
    · cases ha
  · cases ha

theorem apply_sound (H : Hyp L SELF B) {t : Tok} {e : Sym} {cs : List Sym} (ha : apply L SELF t e = some cs)
    (hc : ∀ c ∈ cs, Valid B c) : Valid B e := by
  unfold apply at ha
  split at ha
  · split at ha
    · rename_i hn
      intro x hx
      exact cert_pure (inst_pure (by simpa using hn) hx).1
    · cases ha
  · split at ha
    · simp only [Option.some.injEq] at ha
      subst ha
      intro x hx
      exact split_sound hx (fun i hi => hc _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    · cases ha
  · have := applySp_sound H ha hc
    rwa [Sym.spine_spec] at this

/-- **The checker is sound** [kernel]: if it accepts, every goal on the stack is valid. -/
theorem runChk_sound (H : Hyp L SELF B) : ∀ {ts : List Tok} {gs : List Sym}, runChk L SELF ts gs = true →
    ∀ g ∈ gs, Valid B g
  | [], gs, hr => by
    simp only [runChk, List.isEmpty_iff] at hr
    subst hr; intro g hg; cases hg
  | _ :: _, [], hr => by simp [runChk] at hr
  | t :: ts, g :: gs, hr => by
    simp only [runChk] at hr
    split at hr
    · rename_i cs hcs
      have ih := runChk_sound H hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact apply_sound H hcs (fun c hc => ih c (List.mem_append_left _ hc))
      · exact ih g' (List.mem_append_right _ hg')
    · cases hr

-- ## Obligations: from checked proof lists to the Profile lemma

/-- decode a proof token (0 pure, 1 word, 2 step, 3 split, 4 unfold, 5 + 2i ctx i, 6 + 2i lem i). -/
def Tok.ofNat (n : Nat) : Tok :=
  if n = 0 then .pure else if n = 1 then .word else if n = 2 then .step else if n = 3 then .split
  else if n = 4 then .unfold else if n % 2 = 1 then .ctx ((n - 5) / 2) else .lem ((n - 6) / 2)

/-- R48's obligation `(r, q, s, w)`: `a T x̄` with `a` the top metavariable of state `r`. -/
def root (r q s : Nat) (w : List Nat) : Sym := Sym.apps (lit r 1) (.T q s :: w.map (fun x => lit x 0))

/-- every listed obligation `(q, s, w, tokens)` of state `r` is accepted by the checker. -/
def checkObl (L : List Nat) (SELF r : Nat) (obl : List (Nat × Nat × List Nat × List Nat)) : Bool :=
  obl.all fun o => runChk L SELF (o.2.2.2.map Tok.ofNat) [root r o.1 o.2.1 o.2.2.1]

theorem checkObl_append {L : List Nat} {SELF r : Nat} {a b : List (Nat × Nat × List Nat × List Nat)} :
    checkObl L SELF r (a ++ b) = (checkObl L SELF r a && checkObl L SELF r b) := by
  simp only [checkObl, List.all_append]

def hasObl (obl : List (Nat × Nat × List Nat × List Nat)) (q s : Nat) (w : List Nat) : Bool :=
  obl.any fun o => o.1 == q && o.2.1 == s && o.2.2.1 == w

/-- **coverage** (R48's obligation list, with (T1) and (T2)): for every reachable pair, `d(r, q) = 4` only for
`q = 4`, and every word of states from `d(r, q)` reaches 4 or 11 within two letters, each minimal accepting word
having a listed obligation. -/
def covers (r : Nat) (obl : List (Nat × Nat × List Nat × List Nat)) : Bool :=
  PAIRS.all fun p =>
    (hd r p.1 == 4 && p.1 == 4) || hd r p.1 == 11 ||
    (hd r p.1 != 4 && S0.all fun r1 =>
      hd (hd r p.1) r1 == 11 || (hd (hd r p.1) r1 == 4 && hasObl obl p.1 p.2 [r1]) ||
      (hd (hd r p.1) r1 != 4 && S0.all fun r2 =>
        hd (hd (hd r p.1) r1) r2 == 11 || (hd (hd (hd r p.1) r1) r2 == 4 && hasObl obl p.1 p.2 [r1, r2])))

theorem dead_absorbing : (S0.all fun r => hd 11 r == 11) = true := by decide

theorem run_dead : ∀ {xs : List Tm}, (∀ x ∈ xs, Pure x) → run 11 (xs.map h) = 11
  | [], _ => rfl
  | x :: xs, hx => by
    have := dead_absorbing
    simp only [List.all_eq_true, beq_iff_eq] at this
    simp only [List.map_cons, run, this _ (h_mem_S0 (hx x (.head _)))]
    exact run_dead (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem iargs_lit : ∀ {ys : List Tm}, (∀ y ∈ ys, Pure y) → IArgs B ((ys.map h).map (fun x => lit x 0)) ys
  | [], _ => trivial
  | y :: _, hy => ⟨inst_lit0 (hy y (.head _)) rfl, iargs_lit (fun z hz => hy z (List.mem_cons_of_mem _ hz))⟩

theorem root_valid {L : List Nat} {SELF r B : Nat} {obl : List (Nat × Nat × List Nat × List Nat)} (H : Hyp L SELF B)
    (hc : checkObl L SELF r obl = true) {q s : Nat} {w : List Nat} (ho : hasObl obl q s w = true) :
    Valid B (root r q s w) := by
  simp only [hasObl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨o, hmem, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := ho
  simp only [checkObl, List.all_eq_true] at hc
  exact runChk_sound H (hc o hmem) _ (List.mem_singleton_self _)

/-- **From a checked, covering obligation list to the Profile lemma at `a`** [kernel] (given the induction
hypothesis below `mu r a`). -/
theorem profileAt_of_check {L : List Nat} {SELF r : Nat} {obl : List (Nat × Nat × List Nat × List Nat)}
    (hc : checkObl L SELF r obl = true) (hcov : covers r obl = true) (hlem : ∀ r' ∈ L, Profile r')
    {a : Tm} (pa : Pure a) (ha : h a = r)
    (hih : ∀ a', Pure a' → h a' = SELF → mu SELF a' < mu r a → ProfileAt a') : ProfileAt a := by
  intro q s t hqs hP hs xs pxs hrun
  have H : Hyp L SELF (mu r a) := ⟨hlem, hih⟩
  -- an instance of the obligation `(q, s, map h ys)`
  have hinst : ∀ ys : List Tm, (∀ y ∈ ys, Pure y) → hasObl obl q s (ys.map h) = true →
      Cert (apps (.app a t) ys) := by
    intro ys pys ho
    have hv := root_valid H hc ho
    have hi : IArgs (mu r a) (.T q s :: (ys.map h).map (fun x => lit x 0)) (t :: ys) :=
      ⟨⟨hP, hs⟩, iargs_lit pys⟩
    exact hv _ (inst_apps_mk (xe := a) (xs := t :: ys)
      (inst_lit pa ha (fun _ => Nat.le_refl _) (fun e => by cases e)) hi)
  have hrest : ∀ ys zs : List Tm, (∀ y ∈ ys ++ zs, Pure y) → Cert (apps (.app a t) ys) →
      Cert (apps (.app a t) (ys ++ zs)) := by
    intro ys zs hp hcy
    rw [apps_append]
    exact cert_apps_pure hcy (fun z hz => hp z (List.mem_append_right _ hz))
  rw [ha] at hrun
  have hcov' := hcov
  simp only [covers, List.all_eq_true] at hcov'
  have hq := hcov' (q, s) hqs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hq
  rcases hq with (⟨h4, rfl⟩ | h11) | ⟨hne, hall⟩
  · -- d(r, q) = 4 with q = 4: `t` is certified
    exact cert_apps_pure (CertP.app (cert_pure pa) (cert_of_P4 hP)) pxs
  · rw [h11, run_dead pxs] at hrun; cases hrun
  · cases xs with
    | nil => exact absurd hrun hne
    | cons x₁ xs =>
      have px₁ := pxs x₁ (.head _)
      have pxs' : ∀ y ∈ xs, Pure y := fun y hy => pxs y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, run] at hrun
      rcases hall _ (h_mem_S0 px₁) with (h11 | ⟨h4, ho⟩) | ⟨hne₁, hall₂⟩
      · rw [h11, run_dead pxs'] at hrun; cases hrun
      · exact hrest [x₁] xs pxs (hinst [x₁] (fun y hy => by simp at hy; subst hy; exact px₁) ho)
      · cases xs with
        | nil => exact absurd hrun hne₁
        | cons x₂ xs =>
          have px₂ := pxs' x₂ (.head _)
          have pxs'' : ∀ y ∈ xs, Pure y := fun y hy => pxs' y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, run] at hrun
          rcases hall₂ _ (h_mem_S0 px₂) with h11 | ⟨h4, ho⟩
          · rw [h11, run_dead pxs''] at hrun; cases hrun
          · have := hrest [x₁, x₂] xs pxs
              (hinst [x₁, x₂] (fun y hy => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · exact px₁
                · exact px₂) ho)
            simpa using this

/-- **From a checked, covering obligation list to the Profile lemma for state `r`** [kernel]. -/
theorem profile_of_check {L : List Nat} {SELF r : Nat} {obl : List (Nat × Nat × List Nat × List Nat)}
    (hc : checkObl L SELF r obl = true) (hcov : covers r obl = true) (hlem : ∀ r' ∈ L, Profile r')
    (hih : ∀ a, Pure a → h a = r → ∀ a', Pure a' → h a' = SELF → mu SELF a' < mu r a → ProfileAt a') :
    Profile r :=
  fun a pa ha => profileAt_of_check hc hcov hlem pa ha (hih a pa ha)

end C45
