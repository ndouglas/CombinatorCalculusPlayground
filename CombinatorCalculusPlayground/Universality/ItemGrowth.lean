--! # Stage 417: the operator bound of one descent round (Theorem B's kernel)
-- RTA #97, the C30 line (`docs/rta97-notes.md` §11). Between two permanent items the engine
-- `E = G b` (operator `G`, bottom item `b`) makes `r ≥ 0` root steps: at each one the operator
-- head-reduces to a two-argument hnf `S p q` and `(G, b)` becomes `(p b, q b)`; the round ends
-- when the operator is head-divergent, and the bottom then in place is the next permanent item.
-- Theorem B (notes §11, paper-level modulo Waldmann's no-spiral theorem) says the permanent
-- items of a no-hnf S-term are UNBOUNDED in size. Its kernel is the size bookkeeping of one
-- round, machine-checked here:
--
--   * `RootChain G b G' b'` — the round as a relation between the engine before and after.
--   * `RootChain.subterm` — the starting bottom survives inside the final bottom.
--   * `RootChain.shape` — the invariant: after at least one root step the new engine is `p β`
--     with `β` a proper subterm of the item `b'` just made, and either `|p| + 2 ≤ |b'|` or the
--     operators were literal hnfs all the way down (`G = S p₀ q₀`, `|p| ≤ |p₀|`).
--   * `RootChain.operator_bound` — hence `|p| + 2 ≤ max |b'| |G|`: the new operator is bounded by
--     the item just made or is smaller than the old operator. With zero root steps the new engine
--     is `G` itself, a proper subterm of `G b`.
--
-- So bounded items force bounded engines; a bounded engine sequence repeats, `E_k = E_j`, and
-- `E_k ⟶⁺ E_k c_j ⋯ c_{k+1}` is a literal spiral, impossible by BEKW Theorem 14 (notes §11).
-- Nothing here needs K-freeness, top termination or confluence; the lemmas hold for all `Term`s.
import CombinatorCalculusPlayground.Universality.SelfPrefix
import CombinatorCalculusPlayground.Decidability

open Term

/-- One descent round: `RootChain G b G' b'` holds when the engine `G b` becomes `G' b'` through
`r ≥ 0` root steps, each preceded by the operator's head reduction to a two-argument hnf. -/
inductive RootChain : Term → Term → Term → Term → Prop
  | refl (G b : Term) : RootChain G b G b
  | step {G b p q G' b' : Term} : HeadSteps G (app (app S p) q) →
      RootChain (app p b) (app q b) G' b' → RootChain G b G' b'

/-- Nothing is erased: the bottom at the start of a round is a subterm of the bottom at its end. -/
theorem RootChain.subterm {G b G' b' : Term} (h : RootChain G b G' b') : Subterm b b' := by
  induction h with
  | refl G b => exact Subterm.refl b
  | step _ _ ih => exact Subterm.trans (Subterm.appR _ _) ih

/-- The invariant of a round (notes §11, the chain `p₀, …, p_{r-1}`): either no root step was
made, or the new engine is `p β` with `β` a proper subterm of the new bottom `b'` and `p` bounded
by `b'` — unless every operator in the chain was literally its own hnf, in which case the chain
`p₀ = S p₁, p₁ = S p₂, …` shrinks from the first argument `p₀` of `G = S p₀ q₀`. -/
theorem RootChain.shape {G b G' b' : Term} (h : RootChain G b G' b') :
    (G' = G ∧ b' = b) ∨
    ∃ p β, G' = app p β ∧ Subterm β b' ∧ leafCount β < leafCount b' ∧
      (leafCount p + 2 ≤ leafCount b' ∨
        ∃ p₀ q₀, G = app (app S p₀) q₀ ∧ leafCount p ≤ leafCount p₀) := by
  induction h with
  | refl G b => exact Or.inl ⟨rfl, rfl⟩
  | @step G b p q G' b' hs hc ih =>
    have hbb' : Subterm (app q b) b' := hc.subterm
    have hqb : leafCount q + leafCount b ≤ leafCount b' := by
      have := hbb'.leafCount_le; simp only [leafCount] at this; omega
    have hb := leafCount_pos b
    have hq := leafCount_pos q
    rcases HeadSteps.hnf_shape hs rfl with hG | ⟨y, hy⟩
    · -- the operator was literally the hnf `S p q`
      rcases ih with ⟨h1, h2⟩ | ⟨p', β', h1, h2, h3, h4⟩
      · subst h1 h2
        refine Or.inr ⟨p, b, rfl, Subterm.appR q b, ?_, Or.inr ⟨p, q, hG, Nat.le_refl _⟩⟩
        simp only [leafCount]; omega
      · refine Or.inr ⟨p', β', h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
        · exact Or.inl h4
        · have hp : p = app S p₀ := (Term.app.inj h5).1
          refine Or.inr ⟨p, q, hG, ?_⟩
          subst hp; simp only [leafCount] at h6 ⊢; omega
    · -- the hnf was reached by a head step, so `q = y p` and `|p| < |q|`
      have hpq : leafCount p < leafCount q := by
        subst hy; simp only [leafCount]; have := leafCount_pos y; omega
      rcases ih with ⟨h1, h2⟩ | ⟨p', β', h1, h2, h3, h4⟩
      · subst h1 h2
        refine Or.inr ⟨p, b, rfl, Subterm.appR q b, ?_, Or.inl ?_⟩
        · simp only [leafCount]; omega
        · simp only [leafCount]; omega
      · refine Or.inr ⟨p', β', h1, h2, h3, Or.inl ?_⟩
        rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
        · exact h4
        · have hp : p = app S p₀ := (Term.app.inj h5).1
          subst hp; simp only [leafCount] at h6 hpq; omega

/-- **Operator bound** (Theorem B's kernel). After at least one root step the new engine is
`p β` with `β` inside the item `b'` just made and `|p| + 2 ≤ max |b'| |G|`. -/
theorem RootChain.operator_bound {G b G' b' : Term} (h : RootChain G b G' b')
    (hne : ¬ (G' = G ∧ b' = b)) :
    ∃ p β, G' = app p β ∧ Subterm β b' ∧ leafCount p + 2 ≤ max (leafCount b') (leafCount G) := by
  rcases h.shape with h0 | ⟨p, β, h1, h2, _, h4⟩
  · exact absurd h0 hne
  · refine ⟨p, β, h1, h2, ?_⟩
    rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
    · exact Nat.le_trans h4 (Nat.le_max_left _ _)
    · subst h5
      have := leafCount_pos q₀
      exact Nat.le_trans (by simp only [leafCount]; omega) (Nat.le_max_right _ _)

/-- With zero root steps the engine `G b` becomes `G`: the new operator-plus-bottom is the old
operator, strictly smaller than the old engine. -/
theorem RootChain.refl_shrinks (G b : Term) : leafCount G < leafCount (app G b) := by
  simp only [leafCount]; have := leafCount_pos b; omega

-- ## Stage 418: bounded items force bounded engines — the sequence statement
--
-- A full round between consecutive permanent items takes the engine `G b` to the engine `G' b'`
-- and makes the item `c`: either zero root steps (the operator `G` is head-divergent, so `b`
-- itself is the item and `G = G' b'` is the new engine) or at least one (`RootChain`, ending at
-- `G' b'` with the chain's final bottom as the item). `IsStream` strings rounds together. Then
-- `IsStream.engine_bound`: if every item has at most `N` leaves, every engine has at most
-- `max N |G₀| + N`. The rest of Theorem B is pigeonhole (`E_k = E_j`), the head reduction
-- `E_k ⟶* E_j c_j ⋯ c_{k+1}`, and Waldmann's Theorem 14 (notes §11).

/-- One full round from engine `G b` to engine `G' b'`, producing the permanent item `c`. -/
inductive Round : Term → Term → Term → Term → Term → Prop
  | zero (G' b' b : Term) : Round (app G' b') b G' b' b
  | pos {G b G' b' c : Term} : RootChain G b (app G' b') c → ¬ (app G' b' = G ∧ c = b) →
      Round G b G' b' c

/-- The bottom of the old engine is inside the item the round makes (nothing is erased). -/
theorem Round.bottom_subterm {G b G' b' c : Term} (h : Round G b G' b' c) : Subterm b c := by
  cases h with
  | zero => exact Subterm.refl _
  | pos hc _ => exact hc.subterm

/-- The new operator is smaller than the old one or bounded by the item just made. -/
theorem Round.operator_bound {G b G' b' c : Term} (h : Round G b G' b' c) :
    leafCount G' + 1 ≤ max (leafCount c) (leafCount G) := by
  cases h with
  | zero G' b' b =>
    have := leafCount_pos b'
    exact Nat.le_trans (by simp only [leafCount]; omega) (Nat.le_max_right _ _)
  | pos hc hne =>
    obtain ⟨p, β, h1, _, h3⟩ := hc.operator_bound hne
    have hp : G' = p := (Term.app.inj h1).1
    subst hp
    exact Nat.le_trans (by omega) h3

/-- A permanent stream, round by round: engines `G k b k`, items `c (k+1)`. -/
def IsStream (G b c : Nat → Term) : Prop :=
  ∀ k, Round (G k) (b k) (G (k + 1)) (b (k + 1)) (c (k + 1))

theorem IsStream.operator_bound {G b c : Nat → Term} (h : IsStream G b c) {N : Nat}
    (hN : ∀ k, leafCount (c k) ≤ N) : ∀ k, leafCount (G k) ≤ max N (leafCount (G 0)) := by
  intro k
  induction k with
  | zero => exact Nat.le_max_right _ _
  | succ k ih =>
    have h1 := (h k).operator_bound
    have h2 : max (leafCount (c (k + 1))) (leafCount (G k)) ≤ max N (leafCount (G 0)) :=
      Nat.max_le.mpr ⟨Nat.le_trans (hN (k + 1)) (Nat.le_max_left _ _), ih⟩
    exact Nat.le_of_succ_le (Nat.le_trans h1 h2)

theorem IsStream.bottom_bound {G b c : Nat → Term} (h : IsStream G b c) {N : Nat}
    (hN : ∀ k, leafCount (c k) ≤ N) : ∀ k, leafCount (b k) ≤ N :=
  fun k => Nat.le_trans (h k).bottom_subterm.leafCount_le (hN (k + 1))

/-- **Bounded items force bounded engines** (Theorem B's inductive heart, machine-checked):
if every permanent item has at most `N` leaves, every engine has at most `max N |G₀| + N`. -/
theorem IsStream.engine_bound {G b c : Nat → Term} (h : IsStream G b c) {N : Nat}
    (hN : ∀ k, leafCount (c k) ≤ N) :
    ∀ k, leafCount (app (G k) (b k)) ≤ max N (leafCount (G 0)) + N := by
  intro k
  have h1 := h.operator_bound hN k
  have h2 := h.bottom_bound hN k
  simp only [leafCount]
  omega

-- ## Stage 419: Theorem B modulo Waldmann, machine-checked
--
-- Head steps are steps; a round is a head reduction `G b ⟶h* G' b' c`; so the engine of
-- round `j` head-reduces to the engine of round `j + n` applied to the block of items made in
-- between (`IsStream.headSteps`). Two equal engines then give a literal spiral
-- `E_j ⟶* E_j c_k ⋯ c_{j+1}` (`ArgSpiral`). With bounded items the engines are bounded
-- (`IsStream.engine_bound`), live in the finite list `smallTerms`, and repeat by the
-- pigeonhole of `Conservation`. So, given Waldmann's theorem as a hypothesis (no K-free term
-- is an argument-spiral), no K-free permanent stream has bounded items
-- (`IsStream.items_unbounded`). The only paper steps left in Theorem B are Theorem 14 itself
-- and the fact that every no-hnf term's descent is an `IsStream` (notes §5, top termination).

theorem HeadStep.step {t u : Term} (h : HeadStep t u) : t ⟶ u := by
  induction h with
  | root f g x => exact Step.S_red f g x
  | arg a _ ih => exact Step.appL ih

theorem HeadSteps.steps {t u : Term} (h : HeadSteps t u) : t ⟶* u := by
  induction h with
  | refl t => exact Steps.refl t
  | tail s _ ih => exact Steps.tail s.step ih

theorem HeadSteps.trans {t u : Term} (h1 : HeadSteps t u) :
    ∀ {v : Term}, HeadSteps u v → HeadSteps t v := by
  induction h1 with
  | refl _ => intro v h2; exact h2
  | tail s _ ih => intro v h2; exact HeadSteps.tail s (ih h2)

theorem HeadSteps.congArg {t u : Term} (a : Term) (h : HeadSteps t u) :
    HeadSteps (app t a) (app u a) := by
  induction h with
  | refl t => exact HeadSteps.refl _
  | tail s _ ih => exact HeadSteps.tail (HeadStep.arg a s) ih

theorem HeadSteps.congApps {t u : Term} (h : HeadSteps t u) :
    ∀ as : List Term, HeadSteps (apps t as) (apps u as) := by
  intro as
  induction as generalizing t u with
  | nil => exact h
  | cons a as ih => exact ih (h.congArg a)

/-- A round is a head reduction of the engine. -/
theorem RootChain.headSteps {G b G' b' : Term} (h : RootChain G b G' b') :
    HeadSteps (app G b) (app G' b') := by
  induction h with
  | refl G b => exact HeadSteps.refl _
  | @step G b p q G' b' hs _ ih =>
    exact HeadSteps.trans (hs.congArg b) (HeadSteps.tail (HeadStep.root p q b) ih)

theorem Round.headSteps {G b G' b' c : Term} (h : Round G b G' b' c) :
    HeadSteps (app G b) (app (app G' b') c) := by
  cases h with
  | zero => exact HeadSteps.refl _
  | pos hc _ => exact hc.headSteps

/-- The engine of round `k`. -/
def eng (G b : Nat → Term) (k : Nat) : Term := app (G k) (b k)

/-- `blk c j n = [c (j+n), …, c (j+1)]`: the items made in rounds `j+1 … j+n`, in application order. -/
def blk (c : Nat → Term) (j : Nat) : Nat → List Term
  | 0 => []
  | n + 1 => c (j + n + 1) :: blk c j n

/-- **The later engine sits above the items made in between**: `E_j ⟶h* E_{j+n} c_{j+n} ⋯ c_{j+1}`. -/
theorem IsStream.headSteps {G b c : Nat → Term} (h : IsStream G b c) (j : Nat) :
    ∀ n, HeadSteps (eng G b j) (apps (eng G b (j + n)) (blk c j n)) := by
  intro n
  induction n with
  | zero => exact HeadSteps.refl _
  | succ n ih =>
    have h1 : HeadSteps (eng G b (j + n)) (app (eng G b (j + n + 1)) (c (j + n + 1))) :=
      (h (j + n)).headSteps
    exact HeadSteps.trans ih (h1.congApps (blk c j n))

/-- A literal spiral through an argument context: `t ⟶* t a₁ ⋯ aₙ`, `n ≥ 1`. (BEKW Theorem 14,
Waldmann 2000: no K-free term does this — the hypothesis `h14` below.) -/
def ArgSpiral (t : Term) : Prop := ∃ a as, t ⟶* apps t (a :: as)

/-- Two equal engines make the earlier one an argument-spiral. -/
theorem IsStream.argSpiral_of_eq {G b c : Nat → Term} (h : IsStream G b c) {j k : Nat}
    (hjk : j < k) (heq : eng G b j = eng G b k) : ArgSpiral (eng G b j) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = j + (n + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨c (j + n + 1), blk c j n, ?_⟩
  have hs := (h.headSteps j (n + 1)).steps
  rw [← heq] at hs
  exact hs

/-- **Theorem B modulo Waldmann** (machine-checked): a K-free permanent stream has no bound on
its items, provided no K-free term is an argument-spiral (BEKW Theorem 14). -/
theorem IsStream.items_unbounded {G b c : Nat → Term} (h : IsStream G b c)
    (hk : KFree (eng G b 0)) (h14 : ∀ t, KFree t → ¬ ArgSpiral t) :
    ¬ ∃ N, ∀ k, leafCount (c k) ≤ N := by
  rintro ⟨N, hN⟩
  have hkE : ∀ k, KFree (eng G b k) := by
    intro k
    have hs := (h.headSteps 0 k).steps
    rw [Nat.zero_add] at hs
    exact KFree.of_subterm (Subterm.apps _ _) (hk.of_steps hs)
  have hM := h.engine_bound hN
  have hmem : ∀ k, eng G b k ∈ smallTerms (max N (leafCount (G 0)) + N) :=
    fun k => mem_smallTerms (hkE k) (hM k)
  exact not_injective_into_list _ (eng G b) hmem
    (fun i j hij heq => h14 _ (hkE i) (h.argSpiral_of_eq hij heq))

-- ## Stage 420: engine recurrence makes the stream periodic up to convertibility
--
-- If an engine recurs, `E_j ~ E_{j+m}`, then `E_{j+m} c_{j+m} ⋯ c_{j+1}` (a head reduct of `E_j`)
-- is joinable with `E_{j+2m} c_{j+2m} ⋯ c_{j+m+1}` (a head reduct of `E_{j+m}`), and PEELING the
-- two blocks (`joinable_app_iff_of_noHnf`, Stage 413) gives `E_{j+m} ~ E_{j+2m}` and
-- `c_{j+i} ~ c_{j+m+i}` for every `i ≤ m`. So the recurrence propagates block by block and the
-- permanent stream is periodic up to CONVERTIBILITY — not merely up to INF (notes §9, claim 5),
-- and with no appeal to C30. Together with Theorem B this forces a recurrent stream to contain
-- non-normalizing items (notes §14).

theorem Joinable.of_steps {t u : Term} (h : t ⟶* u) : Joinable t u := ⟨u, h, Steps.refl u⟩

theorem Joinable.symm {t u : Term} (h : Joinable t u) : Joinable u t :=
  let ⟨w, h1, h2⟩ := h; ⟨w, h2, h1⟩

theorem Joinable.trans {t u v : Term} (h1 : Joinable t u) (h2 : Joinable u v) : Joinable t v := by
  obtain ⟨w1, ht, hu1⟩ := h1
  obtain ⟨w2, hu2, hv⟩ := h2
  obtain ⟨z, hz1, hz2⟩ := confluence hu1 hu2
  exact ⟨z, Steps.trans ht hz1, Steps.trans hv hz2⟩

/-- Pairwise joinability of two lists. -/
inductive JoinList : List Term → List Term → Prop
  | nil : JoinList [] []
  | cons {a b : Term} {as bs : List Term} : Joinable a b → JoinList as bs → JoinList (a :: as) (b :: bs)

/-- **Block peeling.** Under head-divergent operators, joinable blocks of equal length are
joinable operator-wise and item-wise. -/
theorem joinable_apps_of_noHnf {E F : Term} (hE : NoHnf E) (hF : NoHnf F) :
    ∀ {as bs : List Term}, as.length = bs.length → Joinable (apps E as) (apps F bs) →
      Joinable E F ∧ JoinList as bs := by
  intro as
  induction as generalizing E F with
  | nil =>
    intro bs hl h
    cases bs with
    | nil => exact ⟨h, JoinList.nil⟩
    | cons b bs => exact absurd hl (Nat.succ_ne_zero bs.length).symm
  | cons a as ih =>
    intro bs hl h
    cases bs with
    | nil => exact absurd hl (Nat.succ_ne_zero as.length)
    | cons b bs =>
      have hl' : as.length = bs.length := Nat.succ.inj hl
      obtain ⟨h1, h2⟩ := ih (hE.app a) (hF.app b) hl' h
      obtain ⟨hEF, hab⟩ := (joinable_app_iff_of_noHnf hE hF).mp h1
      exact ⟨hEF, JoinList.cons hab h2⟩

theorem blk_length (c : Nat → Term) (j : Nat) : ∀ n, (blk c j n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [blk, ih]

theorem JoinList.blk {c : Nat → Term} {j j' : Nat} :
    ∀ {n : Nat}, JoinList (blk c j n) (blk c j' n) →
      ∀ i, i < n → Joinable (c (j + i + 1)) (c (j' + i + 1)) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    cases h with
    | cons hab hrest =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih hrest i hlt
      · exact hab

/-- **One block of the recurrence.** If `E_j ~ E_{j+m}` (all engines head-divergent) then the next
engine recurs too, `E_{j+m} ~ E_{j+2m}`, and each item is joinable with the item one period later. -/
theorem IsStream.block_shift {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {j m : Nat}
    (hrec : Joinable (eng G b j) (eng G b (j + m))) :
    Joinable (eng G b (j + m)) (eng G b (j + m + m)) ∧
      ∀ i, i < m → Joinable (c (j + i + 1)) (c (j + m + i + 1)) := by
  have hA : eng G b j ⟶* apps (eng G b (j + m)) (blk c j m) := (h.headSteps j m).steps
  have hB : eng G b (j + m) ⟶* apps (eng G b (j + m + m)) (blk c (j + m) m) :=
    (h.headSteps (j + m) m).steps
  have hAB : Joinable (apps (eng G b (j + m)) (blk c j m))
      (apps (eng G b (j + m + m)) (blk c (j + m) m)) :=
    (Joinable.of_steps hA).symm.trans (hrec.trans (Joinable.of_steps hB))
  have hl : (blk c j m).length = (blk c (j + m) m).length := by rw [blk_length, blk_length]
  obtain ⟨hE, hitems⟩ := joinable_apps_of_noHnf (hno (j + m)) (hno (j + m + m)) hl hAB
  exact ⟨hE, JoinList.blk hitems⟩

/-- **Theorem C (machine-checked): engine recurrence makes the stream periodic up to
convertibility.** From `E_0 ~ E_m`, every engine `E_{n·m}` recurs and every item `c_i` (`i ≥ 1`)
is joinable with `c_{i+m}`. -/
theorem IsStream.periodic_of_recurrence {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {m : Nat} (hrec : Joinable (eng G b 0) (eng G b m)) :
    ∀ n, Joinable (eng G b (n * m)) (eng G b (n * m + m)) ∧
      ∀ i, i < m → Joinable (c (n * m + i + 1)) (c (n * m + m + i + 1)) := by
  intro n
  induction n with
  | zero =>
    have h0 : Joinable (eng G b (0 * m)) (eng G b (0 * m + m)) := by
      simpa [Nat.zero_mul, Nat.zero_add] using hrec
    exact ⟨h0, (h.block_shift hno h0).2⟩
  | succ n ih =>
    have e : (n + 1) * m = n * m + m := Nat.succ_mul n m
    rw [e]
    have r := h.block_shift hno ih.1
    exact ⟨r.1, (h.block_shift hno r.1).2⟩

-- ## Stage 421: a recurrent descent has a non-normalizing item in every period (Theorems B + C)

theorem Joinable.steps_nf {t u n : Term} (h : Joinable t u) (ht : t ⟶* n) (hn : NormalForm n) :
    u ⟶* n := by
  obtain ⟨w, hw1, hw2⟩ := h
  obtain ⟨v, hv1, hv2⟩ := confluence hw1 ht
  have hvn : v = n := hn.steps_eq hv2
  subst hvn
  exact Steps.trans hw2 hv1

/-- Every item is joinable with the item at the same phase of the first period. -/
theorem IsStream.joinable_first_period {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {m : Nat} (hrec : Joinable (eng G b 0) (eng G b m)) :
    ∀ n i, i < m → Joinable (c (i + 1)) (c (n * m + i + 1)) := by
  intro n i hi
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, Steps.refl _, Steps.refl _⟩
  | succ n ih =>
    have e : (n + 1) * m = n * m + m := Nat.succ_mul n m
    rw [e]
    exact ih.trans ((h.periodic_of_recurrence hno hrec n).2 i hi)

/-- Items of a K-free stream are K-free (each sits inside a head reduct of the first engine). -/
theorem IsStream.kfree_item {G b c : Nat → Term} (h : IsStream G b c) (hk : KFree (eng G b 0))
    (k : Nat) : KFree (c (k + 1)) := by
  have hk2 := hk.of_steps (h.headSteps 0 (k + 1)).steps
  have hsub : Subterm (c (0 + k + 1)) (apps (eng G b (0 + (k + 1))) (blk c 0 (k + 1))) :=
    Subterm.trans (Subterm.appR _ _) (Subterm.apps _ _)
  simp only [Nat.zero_add] at hsub hk2
  exact KFree.of_subterm hsub hk2

/-- `maxBelow f n = max (f 0) … (f (n-1))`. -/
def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxBelow f n) (f n)

theorem le_maxBelow (f : Nat → Nat) : ∀ n i, i < n → f i ≤ maxBelow f n := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Nat.le_trans (ih i hlt) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

/-- **A recurrent descent has a non-normalizing item in every period** (machine-checked modulo
Waldmann): if the engines of a K-free stream recur with period `m ≥ 1` and the first-period items
`c 1, …, c m` all had normal forms, every later item would reduce to one of them (Theorem C and
confluence), so the stream would be bounded, contradicting Theorem B. -/
theorem IsStream.recurrence_needs_divergent_item {G b c : Nat → Term} (h : IsStream G b c)
    (hk : KFree (eng G b 0)) (hno : ∀ k, NoHnf (eng G b k)) (h14 : ∀ t, KFree t → ¬ ArgSpiral t)
    {m : Nat} (hm : 0 < m) (hrec : Joinable (eng G b 0) (eng G b m)) (nf : Nat → Term)
    (hnf : ∀ i, i < m → (c (i + 1) ⟶* nf i) ∧ NormalForm (nf i)) : False := by
  apply h.items_unbounded hk h14
  refine ⟨max (leafCount (c 0)) (maxBelow (fun i => leafCount (nf i)) m), ?_⟩
  intro k
  cases k with
  | zero => exact Nat.le_max_left _ _
  | succ k =>
    have hdiv := Nat.div_add_mod k m
    have hi : k % m < m := Nat.mod_lt k hm
    have hj := h.joinable_first_period hno hrec (k / m) (k % m) hi
    have e : k / m * m + k % m + 1 = k + 1 := by rw [Nat.mul_comm]; omega
    rw [e] at hj
    obtain ⟨hs, hn⟩ := hnf (k % m) hi
    have hle := leafCount_le_of_steps (h.kfree_item hk k) (hj.steps_nf hs hn)
    exact Nat.le_trans hle
      (Nat.le_trans (le_maxBelow (fun i => leafCount (nf i)) m (k % m) hi) (Nat.le_max_right _ _))

/-- **No literally periodic stream** (corollary of Theorem B): a K-free stream cannot satisfy
`c (k + p) = c k` for all `k ≥ 1` with `p ≥ 1`, since its items would then be bounded by the
first period. -/
theorem IsStream.not_literally_periodic {G b c : Nat → Term} (h : IsStream G b c)
    (hk : KFree (eng G b 0)) (h14 : ∀ t, KFree t → ¬ ArgSpiral t) {p : Nat} (hp : 0 < p)
    (hper : ∀ k, c (k + 1 + p) = c (k + 1)) : False := by
  apply h.items_unbounded hk h14
  refine ⟨max (leafCount (c 0)) (maxBelow (fun i => leafCount (c (i + 1))) p), ?_⟩
  have hshift : ∀ n k, c (n * p + k + 1) = c (k + 1) := by
    intro n k
    induction n with
    | zero => rw [Nat.zero_mul, Nat.zero_add]
    | succ n ih =>
      have e : (n + 1) * p + k + 1 = n * p + k + 1 + p := by rw [Nat.succ_mul]; omega
      rw [e, hper, ih]
  intro k
  cases k with
  | zero => exact Nat.le_max_left _ _
  | succ k =>
    have hdiv := Nat.div_add_mod k p
    have hi : k % p < p := Nat.mod_lt k hp
    have e : k + 1 = k / p * p + k % p + 1 := by rw [Nat.mul_comm]; omega
    rw [e, hshift]
    exact Nat.le_trans (le_maxBelow (fun i => leafCount (c (i + 1))) p (k % p) hi)
      (Nat.le_max_right _ _)


-- ## Stage 424: the census certificates (Theorem C's contrapositive)
--
-- The lazy-periodic censuses refute an engine recurrence `E_j ~ E_{j+p}` by exhibiting ONE later pair
-- `c_i`, `c_{i+p}` (`i > j`) that is not convertible: two normalizing items with different normal
-- forms (the over-budget family, `joinable_iff_nf_eq`), or two items separated by the lazy INF
-- comparison (not joinable, via the paper-level necessity theorem `t ~ u ⟹ INF t = INF u`). Both
-- are Theorem C read backwards, for the stream that starts at engine `j`.

/-- The stream seen from engine `j`: rounds `j, j+1, …`. -/
theorem IsStream.shift {G b c : Nat → Term} (h : IsStream G b c) (j : Nat) :
    IsStream (fun k => G (j + k)) (fun k => b (j + k)) (fun k => c (j + k)) := by
  intro k
  have := h (j + k)
  simpa [Nat.add_assoc] using this

/-- Theorem C from engine `j`: `E_j ~ E_{j+p}` makes every later item joinable with the item one
period on. -/
theorem IsStream.item_periodic_from {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {j p : Nat} (hrec : Joinable (eng G b j) (eng G b (j + p)))
    (hp : 0 < p) : ∀ i, j < i → Joinable (c i) (c (i + p)) := by
  intro i hji
  have hs := h.shift j
  have hno' : ∀ k, NoHnf (eng (fun k => G (j + k)) (fun k => b (j + k)) k) := fun k => hno (j + k)
  have hrec' : Joinable (eng (fun k => G (j + k)) (fun k => b (j + k)) 0)
      (eng (fun k => G (j + k)) (fun k => b (j + k)) p) := by
    simpa [eng] using hrec
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
  have hi : d % p < p := Nat.mod_lt d hp
  have hdiv := Nat.div_add_mod d p
  have hper := (hs.periodic_of_recurrence hno' hrec' (d / p)).2 (d % p) hi
  -- hper : Joinable (c (j + (d/p*p + d%p + 1))) (c (j + (d/p*p + p + d%p + 1)))
  have e1 : j + (d / p * p + d % p + 1) = j + d + 1 := by rw [Nat.mul_comm]; omega
  have e2 : j + (d / p * p + p + d % p + 1) = j + d + 1 + p := by rw [Nat.mul_comm]; omega
  simpa [e1, e2] using hper

/-- **Census certificate 1.** A later pair at distance `p` that is not joinable refutes the
recurrence `E_j ~ E_{j+p}`. -/
theorem IsStream.no_recurrence_of_not_joinable {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {j p i : Nat} (hp : 0 < p) (hji : j < i)
    (hsep : ¬ Joinable (c i) (c (i + p))) : ¬ Joinable (eng G b j) (eng G b (j + p)) :=
  fun hrec => hsep (h.item_periodic_from hno hrec hp i hji)

/-- **Census certificate 2.** Two normalizing later items at distance `p` with different normal
forms refute the recurrence. -/
theorem IsStream.no_recurrence_of_nf_ne {G b c : Nat → Term} (h : IsStream G b c)
    (hno : ∀ k, NoHnf (eng G b k)) {j p i : Nat} (hp : 0 < p) (hji : j < i) {n n' : Term}
    (h1 : c i ⟶* n) (hn : NormalForm n) (h2 : c (i + p) ⟶* n') (hn' : NormalForm n')
    (hne : n ≠ n') : ¬ Joinable (eng G b j) (eng G b (j + p)) :=
  h.no_recurrence_of_not_joinable hno hp hji
    (fun hj => hne ((joinable_iff_nf_eq h1 hn h2 hn').mp hj))
