import CombinatorCalculusPlayground.Universality.C92
import CombinatorCalculusPlayground.Universality.HnfAut

/-!
# Stage 559: A∞-depth certificates — the shared definitions (`CertItem`, `DepthLE`), checkers, lifting, permanence

Promoted from the Stage 557 (R86) and Stage 558 (R87) Lean prototypes (untracked; described in the reports
`docs/rta97-r86-depth-2026-12-19.md` §3.4, §6 and `docs/rta97-r87-residual-2026-12-20.md` §2.3, §7; the R86 one
reviewed, in the reviewer's choice-free variant; the R87 one repaired after R87 review B1). Both prototypes defined `CertItem`
and `DepthLE` separately (identically); this module is the ONE library definition, used by `DepthTower.lean`
(R86: Theorem U, the period, Theorem L's glue) and `PrefixRed.lean` (R87: the Prefix Reduction Lemma, Theorem U′).

Everything is stated over the kernel's terms (`Term`), head steps (`HeadStep`, `HeadSteps`), K-freeness (`KFree`),
the no-hnf predicate `NoHnf` (`InfSpine.lean`) and the BEKW automaton `HnfAut.st` (`HnfAut.noHnf_of_st`: a K-free
term in state 34 has no hnf). Kernel evaluation of head steps is `C92.hstepT` / `C92.hstepT_sound`.

**Scope: K-free terms** (Stage 559 review n5). `HeadStep` has no K rule (it is S-only), while `NoHnf` uses full
reduction. So `CertItem`, `DepthLE` and `certItem_perm`'s "every later head reduct" are meaningful only for K-free
terms; on a term with K they refer to the S-only relation, not to real head reduction (e.g. `K S S S` has hnf `S S`
but no certificate, `PrefixRed.kSSS_noCert`). Every use in the library is on K-free terms (`PrefixRed.BoundBelow`
quantifies over K-free terms only).

* `CertItem t c` — `t ⟶h* (E c) r⃗` with `NoHnf E`: a certified item. `certItem_perm`: `c` then stays in place in
  every later head reduct, i.e. it is a permanent item of `t` (R86 §1.1, IC) [kernel].
* `DepthLE t n` — a certified item path of length `n` from `t` to a term with a head reduct of spine length ≤ 2.
  Reading: `DepthLE t n` gives adepth(t) ≤ n (R86 §1.1, [paper] reading of a permanent item as an A∞ item; the
  predicate itself is what is checked; Theorems U, U′ and L are therefore [kernel, certificate form]). `DepthLE` is
  an inductive predicate, not a hypothesis structure; its inhabitants are `depthLE_S`, the tower instances
  `DepthTower.t1_le3` … `t4_le6`, `DepthTower.theoremU`, `PrefixRed.theoremU'`, and the 2,056 K-free terms of ≤ 9
  leaves behind `PrefixRed.boundBelow_ten` (the 151 state-34 terms by the 151-row certificate table `tab`, the other
  1,905 by `hnfWithin`); `PrefixRed.kSSS_noCert` shows it is not trivially true.
* Checkers (kernel-evaluated by `decide +kernel`): `pathB` / `pathB_sound` (R86: explicit item paths), `checkC` /
  `checkC_sound` (R87: certificate trees `Cert`), with `iter`, `certItemB`, `hnfB`, `hnfWithin`. Negative controls
  (bad certificates rejected): `DepthTower.control_pathB`, `PrefixRed.control_checkC`.
* Lifting (R87 §2): `certItem_head`, `depthLE_head` (certificates are invariant under head reduction),
  `certItem_prefix` (an item of a prefix of a head reduct is an item of the term), `depthLE_noHnf` (a certificate of
  a no-hnf term starts with an item), `prefix_lift`.

All results [kernel]; axioms ⊆ [propext, Quot.sound] (pinned in `Audit.lean`).
-/

set_option autoImplicit false

namespace ADepth
open Term

/-- Certified permanent item (the 34-prefix rule of R86 §2.1, with `NoHnf` in place of state 34). -/
def CertItem (t c : Term) : Prop := ∃ E r, HeadSteps t (apps (app E c) r) ∧ NoHnf E

/-- A certified item path of length `n` to a term with a head normal form. -/
inductive DepthLE : Term → Nat → Prop
  | hnf {t w : Term} : HeadSteps t w → spineLength w ≤ 2 → DepthLE t 0
  | item {t c : Term} {n : Nat} : CertItem t c → DepthLE c n → DepthLE t (n + 1)

theorem depthLE_S : DepthLE S 0 := .hnf (.refl _) (by simp [spineLength])

-- ## Spines

def ap2 (f a b : Term) : Term := app (app f a) b

/-- head and arguments (first argument first). -/
def unapps : Term → Term × List Term
  | .app f x => ((unapps f).1, (unapps f).2 ++ [x])
  | t => (t, [])

/-- `apps` over a concatenation (a local copy of the root `apps_append` of `Sawtooth.lean`, which this module does
not import). -/
theorem apps_append : ∀ (h : Term) (l₁ l₂ : List Term), apps h (l₁ ++ l₂) = apps (apps h l₁) l₂
  | h, [], l₂ => rfl
  | h, a :: l₁, l₂ => by simp [apps_append (app h a) l₁ l₂]

theorem unapps_spec : ∀ t : Term, apps (unapps t).1 (unapps t).2 = t
  | .S => rfl
  | .K => rfl
  | .app f x => by simp [unapps, apps_append, unapps_spec f]

theorem unapps_apps : ∀ (l : List Term) (h : Term), unapps (apps h l) = ((unapps h).1, (unapps h).2 ++ l)
  | [], h => by simp [apps]
  | a :: l, h => by rw [apps_cons, unapps_apps l (app h a)]; simp [unapps]

theorem rootS (x y z : Term) (r : List Term) :
    HeadSteps (apps S (x :: y :: z :: r)) (apps x (z :: app y z :: r)) :=
  HeadSteps.congApps (.tail (.root x y z) (.refl _)) r

-- ## Kernel-evaluated checkers

/-- `n` head steps, as a function. -/
def iter : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => match C92.hstepT t with
    | some u => iter n u
    | none => none

theorem iter_sound : ∀ n t u, iter n t = some u → HeadSteps t u := by
  intro n
  induction n with
  | zero => intro t u h; simp [iter] at h; subst h; exact .refl _
  | succ n ih =>
      intro t u h
      simp only [iter] at h
      split at h
      · rename_i v hv; exact .tail (C92.hstepT_sound t v hv) (ih v u h)
      · simp at h

/-- check: after `n` head steps, argument number `i` (0 = first) is `c`, and the prefix above it has state 34. -/
def certItemB (n i : Nat) (t c : Term) : Bool :=
  match iter n t with
  | none => false
  | some u =>
    match ((unapps u).2.drop i) with
    | [] => false
    | c' :: _ => decide (c' = c) && C92.kfb (apps (unapps u).1 ((unapps u).2.take i)) &&
                 (HnfAut.st (apps (unapps u).1 ((unapps u).2.take i)) == 34)

theorem certItemB_sound (n i : Nat) (t c : Term) (h : certItemB n i t c = true) : CertItem t c := by
  unfold certItemB at h
  split at h
  · simp at h
  · rename_i u hu
    split at h
    · simp at h
    · rename_i c' rest hdrop
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hc, hk⟩, hs⟩ := h
      subst hc
      refine ⟨apps (unapps u).1 ((unapps u).2.take i), rest, ?_, ?_⟩
      · have hsplit : (unapps u).2 = (unapps u).2.take i ++ c' :: rest := by
          rw [← hdrop, List.take_append_drop]
        have : apps (app (apps (unapps u).1 ((unapps u).2.take i)) c') rest = u := by
          conv => rhs; rw [← unapps_spec u, hsplit]
          rw [apps_append]; rfl
        rw [this]; exact iter_sound n t u hu
      · exact HnfAut.noHnf_of_st (C92.kfb_sound _ hk) hs

def hnfB (n : Nat) (t : Term) : Bool :=
  match iter n t with
  | none => false
  | some w => decide (spineLength w ≤ 2)

theorem hnfB_sound (n : Nat) (t : Term) (h : hnfB n t = true) : DepthLE t 0 := by
  unfold hnfB at h
  split at h
  · simp at h
  · rename_i w hw; exact .hnf (iter_sound n t w hw) (by simpa using h)

/-- path checker: entries (steps, argument index, next node), then `m` steps to an hnf. -/
def pathB : Term → List (Nat × Nat × Term) → Nat → Bool
  | t, [], m => hnfB m t
  | t, (n, i, c) :: ps, m => certItemB n i t c && pathB c ps m

theorem pathB_sound : ∀ (ps : List (Nat × Nat × Term)) (t : Term) (m : Nat),
    pathB t ps m = true → DepthLE t ps.length
  | [], t, m, h => hnfB_sound m t h
  | (n, i, c) :: ps, t, m, h => by
      simp only [pathB, Bool.and_eq_true] at h
      exact .item (certItemB_sound n i t c h.1) (pathB_sound ps c m h.2)

/-- head-reduce for at most `n` steps, looking for a term of spine length ≤ 2 -/
def hnfWithin : Nat → Term → Bool
  | 0, t => decide (spineLength t ≤ 2)
  | n + 1, t => decide (spineLength t ≤ 2) ||
      (match C92.hstepT t with
       | some u => hnfWithin n u
       | none => false)

theorem hnfWithin_sound : ∀ n t, hnfWithin n t = true → ∃ w, HeadSteps t w ∧ spineLength w ≤ 2 := by
  intro n
  induction n with
  | zero => intro t h; exact ⟨t, .refl t, by simpa [hnfWithin] using h⟩
  | succ n ih =>
      intro t h
      simp only [hnfWithin, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨t, .refl t, h⟩
      · split at h
        · rename_i u hu
          obtain ⟨w, hw, hs⟩ := ih u h
          exact ⟨w, .tail (C92.hstepT_sound t u hu) hw, hs⟩
        · simp at h

/-- certificate data: `item n i c` = after `n` head steps the prefix keeping the first `i` arguments is K-free and
in BEKW state 34 (so it has no hnf, `HnfAut.noHnf_of_st`) and argument `i` (0-based) is the item, certified by `c`;
`hnf n` = within `n` head steps a term of spine length ≤ 2 -/
inductive Cert
  | hnf (n : Nat)
  | item (n i : Nat) (c : Cert)

def Cert.len : Cert → Nat
  | .hnf _ => 0
  | .item _ _ c => c.len + 1

def checkC : Cert → Term → Bool
  | .hnf n, t => hnfWithin n t
  | .item n i c, t =>
      match iter n t with
      | none => false
      | some u =>
        match (unapps u).2.drop i with
        | [] => false
        | a :: _ =>
          C92.kfb (apps (unapps u).1 ((unapps u).2.take i)) &&
          (HnfAut.st (apps (unapps u).1 ((unapps u).2.take i)) == 34) && checkC c a

theorem checkC_sound : ∀ (c : Cert) (t : Term), checkC c t = true → DepthLE t c.len
  | .hnf n, t, h => by
      obtain ⟨w, hw, hs⟩ := hnfWithin_sound n t h
      exact .hnf hw hs
  | .item n i c, t, h => by
      simp only [checkC] at h
      split at h
      · simp at h
      · rename_i u hu
        split at h
        · simp at h
        · rename_i a r hr
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨hk, hs⟩, hc⟩ := h
          have hl : (unapps u).2 = (unapps u).2.take i ++ a :: r := by
            rw [← hr, List.take_append_drop]
          have e : u = apps (app (apps (unapps u).1 ((unapps u).2.take i)) a) r :=
            (unapps_spec u).symm.trans ((congrArg (apps (unapps u).1) hl).trans (apps_append _ _ _))
          refine .item ⟨apps (unapps u).1 ((unapps u).2.take i), r, ?_,
            HnfAut.noHnf_of_st (C92.kfb_sound _ hk) hs⟩ (checkC_sound c a hc)
          rw [← e]
          exact iter_sound n t u hu

-- ## Lifting lemmas (R87 §2)

theorem certItem_head {t u c : Term} (h : HeadSteps t u) (hc : CertItem u c) : CertItem t c := by
  obtain ⟨E, r, hu, hn⟩ := hc
  exact ⟨E, r, h.trans hu, hn⟩

theorem depthLE_head {t u : Term} {d : Nat} (h : HeadSteps t u) (hd : DepthLE u d) : DepthLE t d := by
  cases hd with
  | hnf hw hs => exact .hnf (h.trans hw) hs
  | item hc hd' => exact .item (certItem_head h hc) hd'

theorem certItem_prefix {t E c : Term} {r : List Term} (h : HeadSteps t (apps E r)) (hc : CertItem E c) :
    CertItem t c := by
  obtain ⟨E', r', hE, hn⟩ := hc
  refine ⟨E', r' ++ r, ?_, hn⟩
  rw [apps_append]
  exact h.trans (hE.congApps r)

theorem depthLE_noHnf {E : Term} {d : Nat} (hn : NoHnf E) (hd : DepthLE E d) :
    ∃ c d', d = d' + 1 ∧ CertItem E c ∧ DepthLE c d' := by
  cases hd with
  | hnf hw hs => exact absurd (Nat.le_trans (hn _ hw.steps) hs) (by decide)
  | item hc hd' => exact ⟨_, _, rfl, hc, hd'⟩

theorem prefix_lift {t E : Term} {r : List Term} {d : Nat} (h : HeadSteps t (apps E r)) (hn : NoHnf E)
    (hd : DepthLE E d) : DepthLE t d := by
  obtain ⟨c, d', rfl, hc, hd'⟩ := depthLE_noHnf hn hd
  exact .item (certItem_prefix h hc) hd'

-- ## A certified item is permanent (R86, the reading of IC1)

theorem headStep_app_of_spine {t a w : Term} (h : HeadStep (app t a) w) (hs : 3 ≤ spineLength t) :
    ∃ t', HeadStep t t' ∧ w = app t' a := by
  cases h with
  | root f g x => simp [spineLength] at hs
  | arg _ h' => exact ⟨_, h', rfl⟩

theorem headStep_apps : ∀ (r : List Term) {E w : Term}, HeadStep (apps E r) w → 3 ≤ spineLength E →
    ∃ E', HeadStep E E' ∧ w = apps E' r
  | [], E, w, h, _ => ⟨w, h, rfl⟩
  | a :: r, E, w, h, hs => by
      obtain ⟨E₁, h₁, rfl⟩ := headStep_apps r (E := app E a) h (by simp [spineLength]; omega)
      obtain ⟨E', h', rfl⟩ := headStep_app_of_spine h₁ hs
      exact ⟨E', h', rfl⟩

theorem perm_aux (c : Term) (r : List Term) : ∀ {u w : Term}, HeadSteps u w → ∀ E, u = apps (app E c) r →
    NoHnf E → ∃ E', w = apps (app E' c) r ∧ NoHnf E' := by
  intro u w h
  induction h with
  | refl t => intro E hE hn; exact ⟨E, hE, hn⟩
  | tail s _ ih =>
      intro E hE hn
      subst hE
      obtain ⟨E₁, h₁, rfl⟩ := headStep_apps (c :: r) (E := E) s hn.self
      exact ih E₁ rfl (hn.of_steps (HeadSteps.tail h₁ (.refl _)).steps)

/-- **Permanence.** If `CertItem t c`, then from some head reduct of `t` on, `c` stays in place as the argument above
`r⃗` in every later head reduct (so it is a permanent item of `t`, R86 §1.1). -/
theorem certItem_perm {t c : Term} (h : CertItem t c) : ∃ E r, HeadSteps t (apps (app E c) r) ∧
    ∀ w, HeadSteps (apps (app E c) r) w → ∃ E', w = apps (app E' c) r ∧ NoHnf E' := by
  obtain ⟨E, r, ht, hn⟩ := h
  exact ⟨E, r, ht, fun w hw => perm_aux c r hw E rfl hn⟩

end ADepth
