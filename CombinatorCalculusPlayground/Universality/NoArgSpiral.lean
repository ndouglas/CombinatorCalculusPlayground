import CombinatorCalculusPlayground.Universality.Q10
import CombinatorCalculusPlayground.Universality.C91

/-!
# Stage 566 (R93): `h14` discharged — no K-free term is an argument spiral [kernel]

`h14 : ∀ t, KFree t → ¬ ArgSpiral t` (ItemGrowth.lean, `ArgSpiral t := ∃ a as, t ⟶* apps t (a :: as)`) is the
left-spine special case of BEKW 2017 Theorem 14 (Waldmann 2000: no closed S-term `t ⟶⁺ C[t]`). Waldmann's proof
labels every application node `M N` with the right-spine length `ρ(N)` of its argument and orients the labelled
S-rule by a recursive path order in which a *larger* label is a *smaller* function symbol. For a spiral through a
left context `□ a₁ ⋯ aₙ` the hole is on the left spine, so the context's labels `ρ(aᵢ)` never change and no
label-lifting rule is needed: the iterated reduction `t ⟶⁺ t a⃗ ⟶⁺ t a⃗ a⃗ ⟶⁺ ⋯` uses only the (finitely many)
labels of the first round. So it suffices that:

* `rho_step`: an S-step never shortens the right spine (this is where K-freeness enters: a K-step can);
* `gt_step`: every K-free step `t ⟶ u` is a decrease `Gt M t u` of the labelled order `Gt M`, a sub-relation of a
  lexicographic path order (signature: `S`, `K`, and a binary symbol `·c` for every label `c`, precedence `·c > ·d`
  iff `c < d ≤ M`; no precedence between `S` and `K`, atoms dominate nothing), provided every label of `u` is at
  most `M` (`Bnd M u`);
* `gt_wf`: `Gt M` is well-founded (Buchholz-style accessibility proof: induction on the label, then on the two
  arguments' accessibility, then on the structure of the smaller term; no transitivity needed);
* `Gt M` is closed under left application contexts with no label condition (`gt_appL`, lifted to chains by
  `plus_apps`).

Consequences: `bounded_sn` (no infinite K-free reduction whose terms all have labels ≤ M) and `h14`, with no
hypotheses. Non-vacuity: `spiralK` — `ArgSpiral` holds for the K-term `W W`, `W = S (S I I) (K S)`
(`W W ⟶* W W S`), which is not K-free (`spiralK_notKFree`).

**`h14`-free corollaries.** Every library theorem that takes `h14` keeps its signature (its pin stays valid) and gets
a corollary with the suffix `_nh` and `h14` discharged by `R93Spiral.h14`: `IsStream.items_unbounded_nh`,
`IsStream.recurrence_needs_divergent_item_nh`, `IsStream.not_literally_periodic_nh`, `items_unbounded_of_noHnf_nh`,
`Q10.st_eng_eq_34_nh`, `Q10.q10_terms_nh`, `Q10.q10_head_nh`, `Q10.q10_iff_nh`, `C91.c91_nh`. The Q10 / Theorem B
line then rests on `HnfOracle` and `TopTerm` only.

Promoted from the reviewed prototype `probes/prototypes/stage566/lean/NoArgSpiral.lean` (R93, Stage 566 review:
0 B, 0 m; review n3 and nits 1–2 applied). No `sorry`, no `native_decide`, no `Classical`; axioms pinned in
`Audit.lean`.
-/

set_option autoImplicit false

open Term

namespace R93Spiral

/-- Right-spine length: `ρ(M N) = ρ(N) + 1`, atoms `0`. The label of a node `M N` is `ρ(N)`. -/
def rho : Term → Nat
  | .app _ n => rho n + 1
  | _ => 0

/-- Every node label of the term is at most `M`. -/
inductive Bnd (M : Nat) : Term → Prop
  | S : Bnd M .S
  | K : Bnd M .K
  | app {a b : Term} : rho b ≤ M → Bnd M a → Bnd M b → Bnd M (.app a b)

theorem Bnd.mono {M M' : Nat} (h : M ≤ M') : ∀ {t : Term}, Bnd M t → Bnd M' t
  | _, .S => .S
  | _, .K => .K
  | _, .app h1 h2 h3 => .app (Nat.le_trans h1 h) (h2.mono h) (h3.mono h)

/-- The largest node label. -/
def maxLab : Term → Nat
  | .app a b => max (rho b) (max (maxLab a) (maxLab b))
  | _ => 0

theorem bnd_maxLab : ∀ t : Term, Bnd (maxLab t) t
  | .S => .S
  | .K => .K
  | .app a b => .app (by simp only [maxLab]; omega)
      ((bnd_maxLab a).mono (by simp only [maxLab]; omega))
      ((bnd_maxLab b).mono (by simp only [maxLab]; omega))

/-- The labelled order (a sub-relation of a lexicographic path order) with node labels (`Gt M s t`: `s > t`). Node `a b` carries symbol `·ρ(b)`;
`·c > ·d` iff `c < d ≤ M`; the arguments are compared left to right. Atoms are never above anything (we only
need a sub-relation of the full LPO that contains every K-free step). -/
inductive Gt (M : Nat) : Term → Term → Prop
  | subLe {a b : Term} : Gt M (.app a b) a
  | subRe {a b : Term} : Gt M (.app a b) b
  | subL {a b t : Term} : Gt M a t → Gt M (.app a b) t
  | subR {a b t : Term} : Gt M b t → Gt M (.app a b) t
  | prec {a b c d : Term} : rho b < rho d → rho d ≤ M → Gt M (.app a b) c → Gt M (.app a b) d →
      Gt M (.app a b) (.app c d)
  | lex1 {a b c d : Term} : rho b = rho d → Gt M a c → Gt M (.app a b) d → Gt M (.app a b) (.app c d)
  | lex2 {a b d : Term} : rho b = rho d → Gt M b d → Gt M (.app a b) (.app a d)

/-- "below" for accessibility: `Below M y x` iff `x > y`. -/
def Below (M : Nat) (y x : Term) : Prop := Gt M x y

/-- Label precedence, as "below": `LabBelow M d c` iff `·c > ·d`, i.e. `c < d ≤ M`. -/
def LabBelow (M : Nat) (d c : Nat) : Prop := c < d ∧ d ≤ M

theorem labAcc (M : Nat) : ∀ k c : Nat, M - c ≤ k → Acc (LabBelow M) c := by
  intro k
  induction k with
  | zero => intro c hc; exact Acc.intro c (fun d hd => absurd hd.2 (by have := hd.1; omega))
  | succ k ih => intro c hc; exact Acc.intro c (fun d hd => ih d (by have := hd.1; have := hd.2; omega))

theorem acc_S (M : Nat) : Acc (Below M) .S := Acc.intro _ (fun _ h => by cases h)
theorem acc_K (M : Nat) : Acc (Below M) .K := Acc.intro _ (fun _ h => by cases h)

/-- **The accessibility core** [kernel]: a node over accessible arguments is accessible. -/
theorem acc_app (M : Nat) : ∀ c, Acc (LabBelow M) c → ∀ a, Acc (Below M) a → ∀ b, Acc (Below M) b →
    rho b = c → Acc (Below M) (.app a b) := by
  intro c hc
  induction hc with
  | intro c _ ihc =>
  intro a ha
  induction ha with
  | intro a ha' iha =>
  intro b hb
  induction hb with
  | intro b hb' ihb =>
  intro hbc
  have key : ∀ t, Gt M (.app a b) t → Acc (Below M) t := by
    intro t
    induction t with
    | S => intro _; exact acc_S M
    | K => intro _; exact acc_K M
    | app c' d' ihc' ihd' =>
      intro h
      cases h with
      | subLe => exact Acc.intro _ ha'
      | subRe => exact Acc.intro _ hb'
      | subL h1 => exact ha' _ h1
      | subR h1 => exact hb' _ h1
      | prec hlt hle h1 h2 =>
        exact ihc (rho d') ⟨by omega, hle⟩ c' (ihc' h1) d' (ihd' h2) rfl
      | lex1 heq h1 h2 =>
        exact iha c' h1 d' (ihd' h2) (by omega)
      | lex2 heq h1 =>
        exact ihb d' h1 (by omega)
  exact Acc.intro _ (fun t h => key t h)

/-- **`Gt M` is well-founded** [kernel]. -/
theorem gt_wf (M : Nat) : ∀ t, Acc (Below M) t
  | .S => acc_S M
  | .K => acc_K M
  | .app a b => acc_app M (rho b) (labAcc M _ _ (Nat.le_refl _)) a (gt_wf M a) b (gt_wf M b) rfl

theorem Gt.mono {M M' : Nat} (hM : M ≤ M') {s t : Term} (h : Gt M s t) : Gt M' s t := by
  induction h with
  | subLe => exact .subLe
  | subRe => exact .subRe
  | subL _ ih => exact .subL ih
  | subR _ ih => exact .subR ih
  | prec hlt hle _ _ ih1 ih2 => exact .prec hlt (Nat.le_trans hle hM) ih1 ih2
  | lex1 heq _ _ ih1 ih2 => exact .lex1 heq ih1 ih2
  | lex2 heq _ ih => exact .lex2 heq ih

/-- **An S-step never shortens the right spine** [kernel]; false for K (`K x y ⟶ x`). -/
theorem rho_step {t u : Term} (hk : KFree t) (h : t ⟶ u) : rho t ≤ rho u := by
  induction h with
  | K_red x y =>
    simp only [app2] at hk
    cases hk with | app h1 _ => cases h1 with | app h2 _ => cases h2
  | S_red f g x => simp only [app3, rho]; omega
  | appL _ _ => simp only [rho]; omega
  | appR _ ih =>
    cases hk with | app _ h2 => simp only [rho]; have := ih h2; omega

/-- **Every K-free step decreases the labelled path order** [kernel], once `M` bounds the reduct's labels. -/
theorem gt_step {M : Nat} {t u : Term} (hk : KFree t) (h : t ⟶ u) (hb : Bnd M u) : Gt M t u := by
  induction h with
  | K_red x y => exact .subL .subRe
  | S_red f g x =>
    simp only [app3]
    cases hb with
    | app hr _ _ =>
      refine .prec (by simp only [rho]; omega) hr ?_ ?_
      · exact .lex1 rfl (.subL .subRe) .subRe
      · exact .lex1 rfl .subRe .subRe
  | appL _ ih =>
    cases hk with
    | app hk1 _ => cases hb with
      | app _ hb1 _ => exact .lex1 rfl (ih hk1 hb1) .subRe
  | @appR t' u' u'' hs ih =>
    cases hk with
    | app _ hk2 => cases hb with
      | app hr _ hb2 =>
        have h1 := ih hk2 hb2
        rcases Nat.lt_or_eq_of_le (rho_step hk2 hs) with hlt | heq
        · exact .prec hlt hr .subLe (.subR h1)
        · exact .lex2 heq h1

/-- `Gt M` is closed under a left application context, with no label condition (the context's labels are fixed). -/
theorem gt_appL {M : Nat} {s u : Term} (h : Gt M s u) (a : Term) : Gt M (.app s a) (.app u a) :=
  .lex1 rfl (by exact h) .subRe

/-- Non-empty finite chains, built head first. -/
inductive Plus (R : Term → Term → Prop) : Term → Term → Prop
  | single {t u : Term} : R t u → Plus R t u
  | cons {t u v : Term} : R t u → Plus R u v → Plus R t v

/-- Possibly empty finite chains, built head first. -/
inductive Star (R : Term → Term → Prop) : Term → Term → Prop
  | refl (t : Term) : Star R t t
  | cons {t u v : Term} : R t u → Star R u v → Star R t v

theorem Star.mono {R R' : Term → Term → Prop} (hR : ∀ {x y}, R x y → R' x y) {t u : Term} (h : Star R t u) :
    Star R' t u := by
  induction h with
  | refl t => exact .refl t
  | cons h1 _ ih => exact .cons (hR h1) ih

theorem plus_of_cons {R : Term → Term → Prop} {t u v : Term} (h : R t u) (hs : Star R u v) : Plus R t v := by
  induction hs generalizing t with
  | refl => exact .single h
  | cons h1 _ ih => exact .cons h (ih h1)

theorem plus_of_star {R : Term → Term → Prop} {t v : Term} (hs : Star R t v) (hne : t ≠ v) : Plus R t v := by
  cases hs with
  | refl => exact absurd rfl hne
  | cons h1 h2 => exact plus_of_cons h1 h2

theorem plus_apps {M : Nat} {s u : Term} (h : Plus (Gt M) s u) : ∀ l, Plus (Gt M) (apps s l) (apps u l) := by
  intro l
  induction l generalizing s u with
  | nil => exact h
  | cons a l ih =>
    apply ih
    induction h with
    | single h1 => exact .single (gt_appL h1 a)
    | cons h1 _ ih2 => exact .cons (gt_appL h1 a) ih2

/-- A K-free reduction is a `Gt M`-chain for one `M` (the largest label of its terms). -/
theorem star_of_steps {t v : Term} (hk : KFree t) (h : t ⟶* v) : ∃ M, Star (Gt M) t v := by
  induction h with
  | refl t => exact ⟨0, .refl t⟩
  | @tail t u v s _ ih =>
    obtain ⟨M1, h1⟩ := ih (hk.of_step s)
    refine ⟨max M1 (maxLab u), .cons (gt_step hk s ((bnd_maxLab u).mono (Nat.le_max_right _ _))) ?_⟩
    exact h1.mono (fun hx => hx.mono (Nat.le_max_left _ _))

/-- Accessibility for `Gt M` gives accessibility for its non-empty chains. -/
theorem acc_plus {M : Nat} {x : Term} (h : Acc (Below M) x) : Acc (fun y x => Plus (Gt M) x y) x := by
  induction h with
  | intro x _ ih =>
    refine Acc.intro x (fun y hp => ?_)
    cases hp with
    | single h1 => exact ih y h1
    | cons h1 h2 => exact (ih _ h1).inv h2

theorem leafCount_apps_le : ∀ (l : List Term) (t : Term), leafCount t ≤ leafCount (apps t l)
  | [], _ => Nat.le_refl _
  | a :: l, t => Nat.le_trans (by simp only [leafCount]; have := leafCount_pos a; omega) (leafCount_apps_le l (.app t a))

theorem apps_cons_ne (t a : Term) (as : List Term) : t ≠ apps t (a :: as) := by
  intro h
  have h1 := leafCount_apps_le as (.app t a)
  have h2 := leafCount_pos a
  have h3 : apps (.app t a) as = t := h.symm
  rw [h3] at h1
  simp only [leafCount] at h1
  omega

theorem no_plus_apps {M : Nat} (l : List Term) :
    ∀ u, Acc (fun y x => Plus (Gt M) x y) u → ¬ Plus (Gt M) u (apps u l) := by
  intro u hu
  induction hu with
  | intro u _ ih => intro hp; exact ih _ hp (plus_apps hp l)

/-- **`h14` discharged** [kernel, no hypotheses]: no K-free term reduces to itself applied to further
arguments. This is exactly the hypothesis `h14` of `items_unbounded_of_noHnf`, `Q10.q10_iff` and
`IsStream.items_unbounded`. -/
theorem h14 : ∀ t, KFree t → ¬ ArgSpiral t := by
  rintro t hk ⟨a, as, h⟩
  obtain ⟨M, hs⟩ := star_of_steps hk h
  exact no_plus_apps (a :: as) t (acc_plus (gt_wf M t)) (plus_of_star hs (apps_cons_ne t a as))

/-- **Bounded-label strong normalisation** [kernel]: K-free reduction restricted to terms whose labels are
all `≤ M` is well-founded (Waldmann's key lemma, for canonical labels). The relation carries `KFree v` itself, so no
hypothesis on `t` is needed (the prototype's unused `KFree t` is dropped, review nit 2). -/
theorem bounded_sn (M : Nat) : ∀ t, Acc (fun u v => KFree v ∧ (v ⟶ u) ∧ Bnd M u) t := by
  intro t
  have := gt_wf M t
  induction this with
  | intro x _ ih => exact Acc.intro x (fun y ⟨hk, hs, hb⟩ => ih y (gt_step hk hs hb))


/-! ## Controls -/

/-- K-freeness is needed in `rho_step`: `K S (S S) ⟶ S` shortens the right spine from 2 to 0. -/
theorem ctl_K_shortens : rho (.app (.app .K .S) (.app .S .S)) = 2 ∧ rho .S = 0 := ⟨rfl, rfl⟩

/-- `Gt` is not vacuous: the S-rule instance `S S S S ⟶ S S (S S)` is a decrease at `M = 1`. -/
theorem ctl_gt : Gt 1 (.app (.app (.app .S .S) .S) .S) (.app (.app .S .S) (.app .S .S)) :=
  gt_step (by repeat constructor) (Step.S_red .S .S .S) (by repeat constructor)

/-- The K-spiral control term `W = S (S I I) (K S)` (Stage 566 review n3). -/
def spiralKW : Term := app2 S (app2 S I I) (app K S)

/-- **`ArgSpiral` is satisfiable** [kernel; review n3, the reviewer's control]: `W W ⟶ S I I W (K S W) ⟶* W W S`.
So `h14` is a genuine restriction to K-free terms; the spiral uses K exactly where the proof needs K-freeness
(`K S W ⟶ S` in argument position lowers that node's label from 2 to 0). -/
theorem spiralK : ArgSpiral (app spiralKW spiralKW) := by
  refine ⟨S, [], ?_⟩
  show app spiralKW spiralKW ⟶* app (app spiralKW spiralKW) S
  have h1 : app spiralKW spiralKW ⟶ app (app (app2 S I I) spiralKW) (app (app K S) spiralKW) := Step.S_red _ _ _
  have h2 : app (app2 S I I) spiralKW ⟶* app spiralKW spiralKW := by
    refine Steps.tail (Step.S_red I I spiralKW) ?_
    exact Steps.congApp (I_reduces spiralKW) (I_reduces spiralKW)
  have h3 : app (app K S) spiralKW ⟶* S := Steps.single (Step.K_red S spiralKW)
  exact Steps.tail h1 (Steps.congApp h2 h3)

/-- The control spiral is not K-free, as `h14` requires. -/
theorem spiralK_notKFree : ¬ KFree (app spiralKW spiralKW) := by
  intro h; cases h with | app h1 _ => cases h1 with | app _ h2 => cases h2 with | app h3 _ => cases h3

end R93Spiral

/-! ## `h14`-free corollaries: every library consumer of `h14`, with that hypothesis discharged -/

/-- Theorem B for streams [kernel, no `h14`]. -/
theorem IsStream.items_unbounded_nh {G b c : Nat → Term} (h : IsStream G b c) (hk : KFree (eng G b 0)) :
    ¬ ∃ N, ∀ k, leafCount (c k) ≤ N :=
  h.items_unbounded hk R93Spiral.h14

/-- A recurrent descent has a non-normalizing item in every period [kernel, no `h14`]. -/
theorem IsStream.recurrence_needs_divergent_item_nh {G b c : Nat → Term} (h : IsStream G b c)
    (hk : KFree (eng G b 0)) (hno : ∀ k, NoHnf (eng G b k)) {m : Nat} (hm : 0 < m)
    (hrec : Joinable (eng G b 0) (eng G b m)) (nf : Nat → Term)
    (hnf : ∀ i, i < m → (c (i + 1) ⟶* nf i) ∧ NormalForm (nf i)) : False :=
  h.recurrence_needs_divergent_item hk hno R93Spiral.h14 hm hrec nf hnf

/-- No literally periodic K-free stream [kernel, no `h14`]. -/
theorem IsStream.not_literally_periodic_nh {G b c : Nat → Term} (h : IsStream G b c)
    (hk : KFree (eng G b 0)) {p : Nat} (hp : 0 < p) (hper : ∀ k, c (k + 1 + p) = c (k + 1)) : False :=
  h.not_literally_periodic hk R93Spiral.h14 hp hper

/-- Theorem B for terms [kernel, modulo `HnfOracle` and `TopTerm` only]. -/
theorem items_unbounded_of_noHnf_nh (O : HnfOracle) (htop : TopTerm) {E : Term} (hK : KFree E) (hE : NoHnf E) :
    ∃ G b c, IsStream G b c ∧ eng G b 0 = E ∧ ¬ ∃ N, ∀ k, leafCount (c k) ≤ N :=
  items_unbounded_of_noHnf O htop R93Spiral.h14 hK hE

/-- Q10 for stream engines [kernel, no `h14`]: the engine of a K-free permanent stream is in state 34. -/
theorem Q10.st_eng_eq_34_nh {G b c : Nat → Term} (h : IsStream G b c) (hk : KFree (eng G b 0)) :
    HnfAut.st (eng G b 0) = 34 :=
  Q10.st_eng_eq_34 h hk R93Spiral.h14

/-- A K-free term without hnf is in state 34 [kernel, modulo `HnfOracle` and `TopTerm` only]. -/
theorem Q10.q10_terms_nh (O : HnfOracle) (htop : TopTerm) {t : Term} (hk : KFree t) (hn : NoHnf t) :
    HnfAut.st t = 34 :=
  Q10.q10_terms O htop R93Spiral.h14 hk hn

/-- BEKW Question 10 [kernel, modulo `HnfOracle` and `TopTerm` only]: a K-free term not in state 34 head-reduces to
a head normal form. -/
theorem Q10.q10_head_nh (O : HnfOracle) (htop : TopTerm) {t : Term} (hk : KFree t) (hst : HnfAut.st t ≠ 34) :
    ∃ w, HeadSteps t w ∧ spineLength w ≤ 2 :=
  Q10.q10_head O htop R93Spiral.h14 hk hst

/-- BEKW Question 10 as an iff [kernel, modulo `HnfOracle` and `TopTerm` only]. -/
theorem Q10.q10_iff_nh (O : HnfOracle) (htop : TopTerm) {t : Term} (hk : KFree t) : HnfAut.st t = 34 ↔ NoHnf t :=
  Q10.q10_iff O htop R93Spiral.h14 hk

/-- C91 [kernel, modulo `HnfOracle` and `TopTerm` only]: hnf-bisimilar K-free terms have the same BEKW state. -/
theorem C91.c91_nh (O : HnfOracle) (htop : TopTerm) {R : Term → Term → Prop} (hR : C91.HnfBisim R) {t u : Term}
    (h : R t u) : HnfAut.st t = HnfAut.st u :=
  C91.c91 O htop R93Spiral.h14 hR h
