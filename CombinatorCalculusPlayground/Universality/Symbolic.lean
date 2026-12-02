--! # Stage 434: symbolic terms with holes and the substitution lemma
-- A symbolic term (`STerm`) is a pure-S term with numbered holes (`var n`). A valuation
-- `σ : Nat → Term` fills the holes (`subst σ`), and `subst` is a homomorphism. The symbolic head
-- step (`sHeadStep?`) mirrors `headStep?` of `Sawtooth.lean` exactly, so a symbolic head step is
-- a head step of EVERY instance (`sHeadStep?_sound`, `sHeadStepsN_sound`): a hole never fires,
-- because the head redex `S f g x` is matched on the symbolic skeleton, and the filled holes only
-- ever sit inside `f`, `g`, `x` or the further arguments. This turns the round properties of the
-- Stage 433 instances (`headStepsN_sound rfl` with free variables) into one computation per
-- symbolic term, the base of the certificate checker of Stage 434.
import CombinatorCalculusPlayground.Universality.Sawtooth2

/-- A pure-S term with numbered holes: `S`, a hole `var n`, or an application. -/
inductive STerm
  | S
  | var (n : Nat)
  | app (f x : STerm)
  deriving DecidableEq, Repr

/-- Fill the holes of a symbolic term by the valuation `σ`; a homomorphism onto `Term`. -/
def subst (σ : Nat → Term) : STerm → Term
  | .S => Term.S
  | .var n => σ n
  | .app f x => Term.app (subst σ f) (subst σ x)

/-- `sapps t [a₁, …, aₙ] = t a₁ ⋯ aₙ`, the symbolic twin of `apps`. -/
def sapps : STerm → List STerm → STerm
  | t, [] => t
  | t, a :: as => sapps (.app t a) as

/-- Rename the holes of a symbolic term by `f`. -/
def srename (f : Nat → Nat) : STerm → STerm
  | .S => .S
  | .var n => .var (f n)
  | .app t u => .app (srename f t) (srename f u)

/-- `0` for a term without holes, otherwise `1 +` the largest hole index. -/
def STerm.maxVar : STerm → Nat
  | .S => 0
  | .var n => n + 1
  | .app f x => max f.maxVar x.maxVar

/-- The unique symbolic head step, if any: fire the head redex `S f g x` at the bottom of the
spine; mirrors `headStep?`. A hole at the head blocks (`none`). -/
def sHeadStep? : STerm → Option STerm
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app t a => (sHeadStep? t).map (fun u => .app u a)
  | .S => none
  | .var _ => none

/-- `n` symbolic head steps (`none` if the symbolic head sequence stops earlier). -/
def sHeadStepsN : Nat → STerm → Option STerm
  | 0, t => some t
  | n + 1, t => (sHeadStep? t).bind (sHeadStepsN n)

/-- The spine of `t` with the arguments `acc` already peeled off: the head (never an `app`) and
all arguments in application order. -/
def sspineAux : STerm → List STerm → STerm × List STerm
  | .app f x, acc => sspineAux f (x :: acc)
  | t, acc => (t, acc)

/-- The spine of `t`: its head (`S` or a hole, never an `app`) and its arguments in application
order, innermost first and outermost last, so that `sapps (sspine t).1 (sspine t).2 = t`. -/
def sspine (t : STerm) : STerm × List STerm := sspineAux t []

/-- `subst` commutes with `sapps`/`apps`. -/
theorem subst_sapps (σ : Nat → Term) (t : STerm) (l : List STerm) :
    subst σ (sapps t l) = apps (subst σ t) (l.map (subst σ)) := by
  induction l generalizing t with
  | nil => rfl
  | cons a as ih => simp only [sapps, ih, subst, List.map_cons, apps_cons]

/-- Renaming then filling is filling by the composite valuation. -/
theorem subst_srename (σ : Nat → Term) (f : Nat → Nat) (t : STerm) :
    subst σ (srename f t) = subst (σ ∘ f) t := by
  induction t with
  | S => rfl
  | var n => rfl
  | app t u iht ihu => simp only [srename, subst, iht, ihu]

/-- Two valuations agreeing below `t.maxVar` give the same instance of `t`. -/
theorem subst_eq_of_agree {t : STerm} {σ τ : Nat → Term} (h : ∀ n, n < t.maxVar → σ n = τ n) :
    subst σ t = subst τ t := by
  induction t with
  | S => rfl
  | var n => exact h n (by simp [STerm.maxVar])
  | app f x ihf ihx =>
    simp only [subst]
    rw [ihf (fun n hn => h n (by simp only [STerm.maxVar]; have := Nat.le_max_left f.maxVar x.maxVar; omega)),
      ihx (fun n hn => h n (by simp only [STerm.maxVar]; have := Nat.le_max_right f.maxVar x.maxVar; omega))]

/-- A term without holes has one instance. -/
theorem subst_closed {t : STerm} (h : t.maxVar = 0) (σ τ : Nat → Term) :
    subst σ t = subst τ t := by
  exact subst_eq_of_agree (fun n hn => by omega)

/-- Filling by K-free terms gives a K-free term. -/
theorem subst_kfree {σ : Nat → Term} (hσ : ∀ n, KFree (σ n)) (t : STerm) :
    KFree (subst σ t) := by
  induction t with
  | S => exact KFree.S
  | var n => exact hσ n
  | app f x ihf ihx => exact KFree.app ihf ihx

/-- A symbolic head step is a head step of every instance. -/
theorem sHeadStep?_sound {σ : Nat → Term} {t u : STerm} (h : sHeadStep? t = some u) :
    HeadStep (subst σ t) (subst σ u) := by
  fun_induction sHeadStep? t generalizing u with
  | case1 f g x =>
    simp only [Option.some.injEq] at h
    subst h
    exact HeadStep.root (subst σ f) (subst σ g) (subst σ x)
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact HeadStep.arg (subst σ a) (ih hv)
  | case3 => simp at h
  | case4 => simp at h

/-- `n` symbolic head steps are a head reduction of every instance (the substitution lemma). -/
theorem sHeadStepsN_sound {σ : Nat → Term} {n : Nat} {t u : STerm}
    (h : sHeadStepsN n t = some u) : HeadSteps (subst σ t) (subst σ u) := by
  induction n generalizing t with
  | zero =>
    simp only [sHeadStepsN, Option.some.injEq] at h
    subst h
    exact HeadSteps.refl _
  | succ n ih =>
    simp only [sHeadStepsN, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hn⟩ := h
    exact HeadSteps.tail (sHeadStep?_sound hv) (ih hn)

/-- The spine reassembles to the term. -/
theorem sspine_sapps (t : STerm) : sapps (sspine t).1 (sspine t).2 = t := by
  suffices h : ∀ acc, sapps (sspineAux t acc).1 (sspineAux t acc).2 = sapps t acc from h []
  induction t with
  | S => intro acc; rfl
  | var n => intro acc; rfl
  | app f x ihf _ => intro acc; simp only [sspineAux, ihf, sapps]

/-- An instance is the instance of the spine head applied to the instances of the arguments. -/
theorem subst_sspine (σ : Nat → Term) (t : STerm) :
    subst σ t = apps (subst σ (sspine t).1) ((sspine t).2.map (subst σ)) := by
  conv => lhs; rw [← sspine_sapps t]
  exact subst_sapps σ _ _

/-- The two-hole valuation: hole `0` is `Z`, hole `1` is `W`, every other hole is `S`. -/
def σ₂ (Z W : Term) : Nat → Term
  | 0 => Z
  | 1 => W
  | _ => Term.S
