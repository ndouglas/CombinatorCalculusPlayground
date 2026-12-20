import CombinatorCalculusPlayground.Universality.ARBase
import CombinatorCalculusPlayground.Recurrence

/-!
# Stage 564: conservation for CL(S) with inert atoms — term-wise WN ⇒ SN, proved

`Conservation` is the statement the arity-collapse chain uses (R91 §2, (C)): **in CL(S) with inert constants, every
term that has a normal form is strongly normalising** — term-wise, over `C45.GT Nat`, with SN as accessibility of the
converse step relation (so a normal form can be computed from it, `wn_of_sn`). Literature: orthogonal non-erasing
term rewriting systems satisfy WN(t) ⇒ SN(t) for every term t (Terese, *Term Rewriting Systems*, CUP 2003, §4.8,
crediting Church 1941 for the λI-calculus, O'Donnell 1977 for orthogonal non-erasing TRSs, Klop 1980 for CRSs); CL(S)
is left-linear without critical pairs and non-erasing (`S x y z ⟶ x z (y z)` keeps every argument), and inert
constants keep all three properties.

**Proved here** (`conservation`), by the argument of the library's pure-S conservation theorem (Stage 31,
`Conservation.lean`), extended to atoms and made constructive (accessibility, not just "no infinite reduction"):
* every reduct of a term with normal form `n` reaches `n` (confluence, `GT.Steps.confluence`), so its size is at most
  `sz n` (S-steps never shrink a term, `Steps.sz_le`), and its atoms are among those of the start term (`AtLt`);
* all such terms lie in one finite list (`enum`, complete: `mem_enum`);
* a reduction sequence longer than that list repeats a term (pigeonhole, `lt_length_of_inj_on`), i.e. contains a
  cycle, and CL(S) with atoms has none: sending every atom to `S` maps a cycle to a pure-S cycle (`no_cycle`, from
  `no_pure_S_cycle`);
* a uniform bound on the length of reduction sequences gives accessibility (`sn_of_noChain`).
Witnesses: `sn_S` (an SN term), `not_SN_ez` (the Endrullis–Zantema term `S S S (S S S) (S S S (S S S))` is not SN:
SN is not trivially true), `not_WN_ez` (hence it has no normal form; the Prop holds there vacuously).
-/

namespace ARConserv
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Normal)

local infixl:100 " ⬝ " => C45.GT.app

/-- strongly normalising: accessible for the converse of one S-step. -/
def SN (t : GT Nat) : Prop := Acc (fun u v => GT.Step v u) t

/-- weakly normalising. -/
def WN (t : GT Nat) : Prop := ∃ n, Normal n ∧ GT.Steps t n

/-- **Conservation, term-wise** (R91 §2 (C); Terese 2003 §4.8): over S-terms with inert atoms, every weakly
normalising term is strongly normalising. -/
def Conservation : Prop := ∀ t : GT Nat, WN t → SN t

/-! ## Size and atoms along reductions -/

theorem Step.sz_le {t u : GT Nat} (h : GT.Step t u) : sz t ≤ sz u := by
  induction h with
  | S_red a b x => have := sz_pos x; simp only [sz]; omega
  | appL _ ih => simp only [sz]; omega
  | appR _ ih => simp only [sz]; omega

theorem Steps.sz_le {t u : GT Nat} (h : GT.Steps t u) : sz t ≤ sz u := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans (Step.sz_le s) ih

/-- every atom is below `A`. -/
def AtLt (A : Nat) : GT Nat → Prop
  | .S => True
  | .c a => a < A
  | .app f x => AtLt A f ∧ AtLt A x

theorem Step.atLt {A : Nat} {t u : GT Nat} (h : GT.Step t u) (ht : AtLt A t) : AtLt A u := by
  induction h with
  | S_red a b x => exact ⟨⟨ht.1.1.2, ht.2⟩, ⟨ht.1.2, ht.2⟩⟩
  | appL _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ ih => exact ⟨ht.1, ih ht.2⟩

theorem Steps.atLt {A : Nat} {t u : GT Nat} (h : GT.Steps t u) (ht : AtLt A t) : AtLt A u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.atLt s ht)

/-- an atom bound of a term. -/
def abound : GT Nat → Nat
  | .S => 0
  | .c a => a + 1
  | .app f x => abound f + abound x

theorem atLt_abound : ∀ t : GT Nat, AtLt (abound t) t
  | .S => trivial
  | .c a => Nat.lt_succ_self a
  | .app f x => ⟨mono (atLt_abound f) (Nat.le_add_right _ _), mono (atLt_abound x) (Nat.le_add_left _ _)⟩
where
  mono {A B : Nat} : ∀ {t : GT Nat}, AtLt A t → A ≤ B → AtLt B t
    | .S, _, _ => trivial
    | .c _, h, hAB => Nat.lt_of_lt_of_le h hAB
    | .app _ _, h, hAB => ⟨mono h.1 hAB, mono h.2 hAB⟩

/-! ## The finite list of small terms -/

/-- all terms with at most `s` leaves and atoms below `A` (and possibly more). -/
def enum (A : Nat) : Nat → List (GT Nat)
  | 0 => []
  | s + 1 => GT.S :: ((List.range A).map GT.c ++
      (enum A s).flatMap fun f => (enum A s).map fun x => f ⬝ x)

theorem mem_enum {A : Nat} : ∀ (s : Nat) (t : GT Nat), sz t ≤ s → AtLt A t → t ∈ enum A s
  | 0, t, h, _ => absurd h (Nat.not_le_of_lt (sz_pos t))
  | s + 1, .S, _, _ => List.mem_cons_self
  | s + 1, .c a, _, ha => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩))
  | s + 1, .app f x, h, ha => by
    have pf := sz_pos f
    have px := sz_pos x
    simp only [sz] at h
    have hf := mem_enum s f (by omega) ha.1
    have hx := mem_enum s x (by omega) ha.2
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨x, hx, rfl⟩⟩))

/-! ## No cycles -/

/-- atoms sent to `S`, read as a `Term`. -/
def toTerm (t : GT Nat) : Term := TwinKappa.ev (t.map fun _ => Term.S)

theorem kfree_toTerm : ∀ t : GT Nat, KFree (toTerm t)
  | .S => KFree.S
  | .c _ => KFree.S
  | .app f x => KFree.app (kfree_toTerm f) (kfree_toTerm x)

theorem toTerm_step {t u : GT Nat} (h : GT.Step t u) : toTerm t ⟶ toTerm u :=
  TwinKappa.ev_step (GT.Step.map _ h)

theorem toTerm_steps {t u : GT Nat} (h : GT.Steps t u) : toTerm t ⟶* toTerm u :=
  TwinKappa.ev_steps (GT.Steps.map _ h)

/-- **S-reduction with atoms never cycles.** -/
theorem no_cycle {t u : GT Nat} (h : GT.Step t u) (hb : GT.Steps u t) : False :=
  no_pure_S_cycle (kfree_toTerm t) ⟨_, toTerm_step h, toTerm_steps hb⟩

/-! ## Bounded chains give accessibility -/

/-- a reduction sequence of length `k` from `t`. -/
def Chain (t : GT Nat) (k : Nat) : Prop :=
  ∃ f : Nat → GT Nat, f 0 = t ∧ ∀ i, i < k → GT.Step (f i) (f (i + 1))

theorem sn_of_noChain : ∀ (k : Nat) (t : GT Nat), ¬ Chain t k → SN t
  | 0, t, h => absurd ⟨fun _ => t, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩ h
  | k + 1, t, h => Acc.intro t fun u (hu : GT.Step t u) => sn_of_noChain k u fun ⟨f, f0, hf⟩ => h
      ⟨fun i => match i with | 0 => t | j + 1 => f j, rfl, fun i hi => by
        match i with
        | 0 => show GT.Step t (f 0); rw [f0]; exact hu
        | j + 1 => exact hf j (by omega)⟩

theorem chain_steps {f : Nat → GT Nat} {k : Nat} (hf : ∀ i, i < k → GT.Step (f i) (f (i + 1))) :
    ∀ i j, i ≤ j → j ≤ k → GT.Steps (f i) (f j)
  | i, 0, hij, _ => by
    have : i = 0 := Nat.le_zero.mp hij
    subst this; exact .refl _
  | i, j + 1, hij, hjk => by
    rcases Nat.lt_or_ge j i with h | h
    · have : i = j + 1 := by omega
      subst this; exact .refl _
    · exact (chain_steps hf i j h (by omega)).trans (.single (hf j (by omega)))

/-- a reduct of a term with a normal form reaches it. -/
theorem steps_to_normal {t u n : GT Nat} (hn : Normal n) (htn : GT.Steps t n) (htu : GT.Steps t u) :
    GT.Steps u n := by
  obtain ⟨w, h₁, h₂⟩ := GT.Steps.confluence htu htn
  rw [hn.steps_eq h₂]; exact h₁

/-- **Conservation for CL(S) with inert atoms** [kernel]: every weakly normalising term is strongly normalising. -/
theorem conservation : Conservation := by
  intro t ⟨n, hn, htn⟩
  let L := enum (abound t) (sz n)
  refine sn_of_noChain L.length t fun ⟨f, f0, hf⟩ => ?_
  have hreach : ∀ i, i ≤ L.length → GT.Steps t (f i) := fun i hi => f0 ▸ chain_steps hf 0 i (Nat.zero_le _) hi
  have hmem : ∀ i, i ≤ L.length → f i ∈ L := fun i hi =>
    mem_enum _ _ (Steps.sz_le (steps_to_normal hn htn (hreach i hi))) (Steps.atLt (hreach i hi) (atLt_abound t))
  have hcyc : ∀ i j, i < j → j ≤ L.length → f i ≠ f j := fun i j hij hj e =>
    no_cycle (hf i (by omega)) (e ▸ chain_steps hf (i + 1) j hij hj)
  have hinj : ∀ i j, i ≤ L.length → j ≤ L.length → f i = f j → i = j := fun i j hi hj e => by
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (hcyc i j h hj)
    · exact h
    · exact absurd e.symm (hcyc j i h hi)
  exact Nat.lt_irrefl _ (lt_length_of_inj_on f L.length L hmem hinj)

/-! ## Normal forms from SN -/

theorem redex_or_not : ∀ f : GT Nat, (∃ a b, f = S ⬝ a ⬝ b) ∨ ∀ a b, f ≠ S ⬝ a ⬝ b
  | .app (.app .S a) b => .inl ⟨a, b, rfl⟩
  | .S => .inr fun _ _ h => by cases h
  | .c _ => .inr fun _ _ h => by cases h
  | .app .S _ => .inr fun _ _ h => by cases h
  | .app (.c _) _ => .inr fun _ _ h => by cases h
  | .app (.app (.c _) _) _ => .inr fun _ _ h => by cases h
  | .app (.app (.app _ _) _) _ => .inr fun _ _ h => by cases h

theorem nf_app_of {f x : GT Nat} (hf : Normal f) (hx : Normal x) (hr : ∀ a b, f ≠ S ⬝ a ⬝ b) :
    Normal (f ⬝ x) := by
  intro u h
  cases h with
  | S_red a b _ => exact hr a b rfl
  | appL h' => exact hf _ h'
  | appR h' => exact hx _ h'

/-- every term is normal or has a step (constructive). -/
theorem normal_or_step : ∀ t : GT Nat, Normal t ∨ ∃ u, GT.Step t u
  | .S => .inl TwinKappa.Free.nf_S
  | .c a => .inl (TwinKappa.Free.nf_c a)
  | .app f x => by
    rcases redex_or_not f with ⟨a, b, rfl⟩ | hr
    · exact .inr ⟨_, .S_red a b x⟩
    rcases normal_or_step f with hf | ⟨f', h⟩
    · rcases normal_or_step x with hx | ⟨x', h⟩
      · exact .inl (nf_app_of hf hx hr)
      · exact .inr ⟨_, .appR h⟩
    · exact .inr ⟨_, .appL h⟩

/-- an SN term has a normal form (constructive). -/
theorem wn_of_sn {t : GT Nat} (h : SN t) : WN t := by
  induction h with
  | intro t _ ih =>
    rcases normal_or_step t with hn | ⟨u, hu⟩
    · exact ⟨t, hn, .refl _⟩
    · obtain ⟨n, hn, hun⟩ := ih u hu
      exact ⟨n, hn, .tail hu hun⟩

theorem sn_appL {f x : GT Nat} (h : SN (f ⬝ x)) : SN f := by
  suffices ∀ t, SN t → ∀ f, t = f ⬝ x → SN f from this _ h f rfl
  intro t ht
  induction ht with
  | intro t _ ih =>
    intro f e
    subst e
    exact Acc.intro f fun f' (h : GT.Step f f') => ih _ (.appL h) f' rfl

theorem sn_of_steps {t u : GT Nat} (h : SN t) (hs : GT.Steps t u) : SN u := by
  induction hs with
  | refl => exact h
  | tail s _ ih => exact ih (h.inv s)

/-! ## Witnesses -/

theorem sn_S : SN (S : GT Nat) := Acc.intro _ fun _ (h : GT.Step S _) => nomatch h

theorem not_sn_of_chain {t : GT Nat} (g : Nat → GT Nat) (g0 : g 0 = t) (hg : ∀ i, GT.Step (g i) (g (i + 1))) :
    ¬ SN t := by
  intro h
  suffices ∀ u, SN u → ∀ k, g k = u → False from this t h 0 g0
  intro u hu
  induction hu with
  | intro u _ ih => intro k e; exact ih _ (e ▸ hg k) (k + 1) rfl

/-- **SN is not trivially true**: the Endrullis–Zantema term (`ezWitness`, 12 leaves) is not SN. -/
theorem not_SN_ez : ¬ SN (toGT ezWitness : GT Nat) := by
  obtain ⟨f, f0, hf⟩ := ezWitness_infiniteRed
  have hk : ∀ i, KFree (f i) := fun i => by
    induction i with
    | zero => rw [f0]; exact kFree_iff.mp (by decide)
    | succ i ih => exact ih.of_step (hf i)
  exact not_sn_of_chain (fun i => toGT (f i)) (by show toGT (f 0) = _; rw [f0]) fun i => toGT_step (hk i) (hf i)

/-- …so by conservation it has no normal form: `Conservation` holds there vacuously. -/
theorem not_WN_ez : ¬ WN (toGT ezWitness : GT Nat) := fun h => not_SN_ez (conservation _ h)

end ARConserv
