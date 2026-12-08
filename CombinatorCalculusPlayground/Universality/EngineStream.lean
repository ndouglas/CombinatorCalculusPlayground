import CombinatorCalculusPlayground.Universality.Phase
/-!
# Stage 466: the abstract Phase Theorems for engine streams

An *engine stream* is a sequence of head-divergent operators `E k`, each head-reducing to the next
under a block of items, `E k ⟶h* E (k+1) · B k`. Write `A k = Σ_{i<k} |B i|` for the number of
items emitted before engine `k`. Two abstract theorems give the *phase law*
`Joinable (E k · as) (E k' · as') → |as| + A k' = |as'| + A k`:

* **Theorem A** (`EngineStream.phase`, `EngineStream.conv_iff`): from distinctness of the engines
  (`Distinct`) and alignability of a bare shifted conversion (`Aligned`). The 2-leaf-layer Phase
  Theorem `saw2_phase` (Phase.lean) is an instance (`saw2_phase_via_stream`).
* **Theorem B** (`ItemStream.phase`, `ItemStream.distinct`): from an item word (the items read
  outermost first, `Reads`) that is not eventually periodic under some joinability invariant `κ`
  (`Aperiodic`). No recurrence, AP law or shift theory is needed, and distinctness is a corollary.

The kind used here is `Hnf2Kind t` ("`t` reduces to some `S a b`"), a joinability invariant by
`hnf2_of_joinable` (no K-freeness needed). The **marker lemma** (`ItemStream.aperiodic_of_marker`
and its block forms) turns "one kind value at a fixed offset of every block, nowhere else, block
lengths frequently unbounded" into `Aperiodic`.
-/
open Term

/-! ## `JoinList` helpers -/

theorem JoinList.append {as bs cs ds : List Term} (h1 : JoinList as bs) (h2 : JoinList cs ds) :
    JoinList (as ++ cs) (bs ++ ds) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact JoinList.cons hab ih

theorem JoinList.reverse {as bs : List Term} (h : JoinList as bs) : JoinList as.reverse bs.reverse := by
  induction h with
  | nil => exact JoinList.nil
  | cons hab _ ih =>
    simp only [List.reverse_cons]
    exact JoinList.append ih (JoinList.cons hab JoinList.nil)

theorem JoinList.getElem? {as bs : List Term} (h : JoinList as bs) :
    ∀ {i : Nat} {a b : Term}, as[i]? = some a → bs[i]? = some b → Joinable a b := by
  induction h with
  | nil => intro i a b ha; simp at ha
  | cons hab _ ih =>
    intro i a b ha hb
    cases i with
    | zero => simp at ha hb; subst ha; subst hb; exact hab
    | succ i => simp at ha hb; exact ih ha hb

/-! ## Theorem A: distinct, alignable engine streams -/

/-- An engine stream: head-divergent operators, each running to the next under a block. -/
structure EngineStream where
  E : Nat → Term
  B : Nat → List Term
  noHnf : ∀ k, NoHnf (E k)
  step : ∀ k, HeadSteps (E k) (apps (E (k+1)) (B k))

namespace EngineStream
variable (S : EngineStream)

/-- Cumulative item count `A k = Σ_{i<k} |B i|`. -/
def A : Nat → Nat
  | 0 => 0
  | k + 1 => A k + (S.B k).length

/-- Items of rounds `k+m-1, …, k`, latest (innermost) round first. -/
def flat (k : Nat) : Nat → List Term
  | 0 => []
  | m + 1 => S.B (k + m) ++ flat k m

theorem flat_length (k : Nat) : ∀ m, (S.flat k m).length + S.A k = S.A (k + m)
  | 0 => by simp [flat]
  | m + 1 => by
    have ih := flat_length k m
    show (S.B (k + m) ++ S.flat k m).length + S.A k = S.A (k + m) + (S.B (k + m)).length
    rw [List.length_append]
    omega

/-- `m` rounds from engine `k`. -/
theorem chain (k : Nat) : ∀ m, HeadSteps (S.E k) (apps (S.E (k + m)) (S.flat k m))
  | 0 => HeadSteps.refl _
  | m + 1 => by
    have hr := (S.step (k + m)).congApps (S.flat k m)
    rw [← apps_append] at hr
    exact (chain k m).trans hr

/-- (D) distinctness of the engines. -/
def Distinct : Prop := ∀ k k', Joinable (S.E k) (S.E k') → k = k'

/-- (Sh) in its exact form: a bare shifted conversion `E k ~ E k' · ds` is *alignable* — some
forward runs of the two sides carry equally many items. -/
def Aligned : Prop := ∀ k k' (ds : List Term), Joinable (S.E k) (apps (S.E k') ds) →
  ∃ m m', S.A (k + m) + S.A k' = S.A (k' + m') + S.A k + ds.length

/-- The bare phase law. -/
theorem bare (hD : S.Distinct) (hA : S.Aligned) {k k' : Nat} {ds : List Term}
    (h : Joinable (S.E k) (apps (S.E k') ds)) : S.A k' = ds.length + S.A k := by
  obtain ⟨m, m', hm⟩ := hA k k' ds h
  have hL := Joinable.of_steps (S.chain k m).steps
  have hR := Joinable.of_steps ((S.chain k' m').congApps ds).steps
  rw [← apps_append] at hR
  have hJ := (hL.symm.trans h).trans hR
  have h1 := S.flat_length k m
  have h2 := S.flat_length k' m'
  have hP := joinable_apps_of_noHnf (S.noHnf _) (S.noHnf _)
    (by rw [List.length_append]; omega) hJ
  have he := hD _ _ hP.1
  rw [he] at hm
  omega

/-- **The abstract Phase Theorem (A).** -/
theorem phase (hD : S.Distinct) (hA : S.Aligned) (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (S.E k) as) (apps (S.E k') as')) :
    as.length + S.A k' = as'.length + S.A k := by
  rcases Nat.le_total as.length as'.length with hle | hle
  · rw [← List.take_append_drop (as'.length - as.length) as', apps_append] at h
    have hP := joinable_apps_of_noHnf (S.noHnf k) ((S.noHnf k').apps _)
      (by simp only [List.length_drop]; omega) h
    have := S.bare hD hA hP.1
    simp only [List.length_take] at this
    omega
  · rw [← List.take_append_drop (as.length - as'.length) as, apps_append] at h
    have hP := joinable_apps_of_noHnf (S.noHnf k') ((S.noHnf k).apps _)
      (by simp only [List.length_drop]; omega) h.symm
    have := S.bare hD hA hP.1
    simp only [List.length_take] at this
    omega

/-- **Conversion characterisation** (`k ≤ k'`): phase equality plus item-wise convertibility
after running the earlier engine forward. -/
theorem conv_iff (hD : S.Distinct) (hA : S.Aligned) {k k' : Nat} (hkk : k ≤ k')
    (as as' : List Term) :
    Joinable (apps (S.E k) as) (apps (S.E k') as') ↔
      as'.length + S.A k = as.length + S.A k' ∧ JoinList (S.flat k (k' - k) ++ as) as' := by
  have hC := (S.chain k (k' - k)).congApps as
  rw [← apps_append, show k + (k' - k) = k' by omega] at hC
  have hl := S.flat_length k (k' - k)
  rw [show k + (k' - k) = k' by omega] at hl
  constructor
  · intro h
    have hph := S.phase hD hA k k' as as' h
    have hP := joinable_apps_of_noHnf (S.noHnf _) (S.noHnf _)
      (by rw [List.length_append]; omega) ((Joinable.of_steps hC.steps).symm.trans h)
    exact ⟨by omega, hP.2⟩
  · rintro ⟨-, hJ⟩
    exact (Joinable.of_steps hC.steps).trans
      (Joinable.congApps ⟨_, Steps.refl _, Steps.refl _⟩ hJ)

end EngineStream

/-! ## `saw2` is an instance of Theorem A -/

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat}

/-- The 2-leaf-layer engine stream from `s₀`. -/
def saw2Stream (hR : Layer2Round y l q) (s₀ : Nat × Nat) : EngineStream where
  E n := saw2E y (saw2St s₀ n)
  B n := saw2Block y l (saw2St s₀ n)
  noHnf _ := saw2E_noHnf hR _
  step _ := saw2E_round hR _

theorem saw2Stream_A (hR : Layer2Round y l q) (s₀ : Nat × Nat) :
    ∀ n, (saw2Stream hR s₀).A n = q * n
  | 0 => rfl
  | n + 1 => by
    simp only [EngineStream.A, saw2Stream_A hR s₀ n]
    show q * n + (saw2Block y l (saw2St s₀ n)).length = q * (n + 1)
    rw [saw2Block_length hR, Nat.mul_succ]

/-- (D) for `saw2` is Theorem S′ (`saw2_no_recurrence`). -/
theorem saw2Stream_distinct (hR : Layer2Round y l q) (hS : Layer2Slots y l q) (s₀ : Nat × Nat) :
    (saw2Stream hR s₀).Distinct := by
  intro n n' h
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · obtain ⟨p, rfl⟩ : ∃ p, n' = n + (p + 1) := ⟨n' - n - 1, by omega⟩
    exact absurd h (saw2_no_recurrence hR hS s₀ n (p + 1) (by omega))
  · exact heq
  · obtain ⟨p, rfl⟩ : ∃ p, n = n' + (p + 1) := ⟨n - n' - 1, by omega⟩
    exact absurd h.symm (saw2_no_recurrence hR hS s₀ n' (p + 1) (by omega))

/-- `ShiftAll` gives alignability: a nonzero residue is refuted, a zero residue aligns after
`|ds| / q` rounds of the left side. -/
theorem saw2Stream_aligned (hR : Layer2Round y l q) (hSh : ShiftAll y q)
    {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) : (saw2Stream hR s₀).Aligned := by
  intro n n' ds h
  have hq : 0 < q := Nat.lt_of_lt_of_le (by decide) hR.q2
  have hA := saw2Stream_A hR s₀
  rcases Nat.eq_zero_or_pos (ds.length % q) with h0 | h0
  · refine ⟨ds.length / q, 0, ?_⟩
    simp only [hA, Nat.add_zero, Nat.mul_add]
    have := Nat.div_add_mod ds.length q
    omega
  · exfalso
    have hb := saw2St_snd_pos h₀ n
    have hb' := saw2St_snd_pos h₀ n'
    revert h
    show ¬ Joinable (saw2E y (saw2St s₀ n)) (apps (saw2E y (saw2St s₀ n')) ds)
    generalize saw2St s₀ n = s at hb
    generalize saw2St s₀ n' = s' at hb'
    rcases s with ⟨j, b⟩; rcases s' with ⟨j', b'⟩
    exact not_joinable_engines (j := j+1) (j' := j'+1) hR (hSh _ h0 (Nat.mod_lt _ hq)) hb hb' [] ds
      (by simp)

/-- `saw2_phase` recovered as an instance of Theorem A: it has literally the same statement as `saw2_phase`
(checked by `rfl` in `saw2_phase_via_stream_eq`), and its proof is independent (it does not call `saw2_phase`). -/
theorem saw2_phase_via_stream (hR : Layer2Round y l q) (hS : Layer2Slots y l q)
    (hSh : ShiftAll y q) {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) (n n' : Nat) (as as' : List Term)
    (h : Joinable (apps (saw2E y (saw2St s₀ n)) as) (apps (saw2E y (saw2St s₀ n')) as')) :
    as.length + q * n' = as'.length + q * n := by
  have := (saw2Stream hR s₀).phase (saw2Stream_distinct hR hS s₀) (saw2Stream_aligned hR hSh h₀)
    n n' as as' h
  rwa [saw2Stream_A, saw2Stream_A] at this

/-- The two routes prove the same statement (proof irrelevance makes the proofs equal). -/
theorem saw2_phase_via_stream_eq (hR : Layer2Round y l q) (hS : Layer2Slots y l q)
    (hSh : ShiftAll y q) {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) :
    @saw2_phase_via_stream y l q hR hS hSh s₀ h₀ = @saw2_phase y l q hR hS hSh s₀ h₀ := rfl
end

/-! ## Theorem B: an aperiodic item word -/

/-- An engine stream with its global item word (outermost item first) and nonempty blocks. -/
structure ItemStream extends EngineStream where
  item : Nat → Term
  nonempty : ∀ k, 0 < (B k).length

namespace ItemStream
variable (S : ItemStream)

/-- The blocks read the item word: the outermost item of block `k` is item `A k`. -/
def Reads : Prop :=
  ∀ k x, x < (S.B k).length → (S.B k).reverse[x]? = some (S.item (S.A k + x))

theorem A_ge (k : Nat) : ∀ m, S.A k + m ≤ S.A (k + m)
  | 0 => by simp
  | m + 1 => by
    have := A_ge k m
    have := S.nonempty (k + m)
    show S.A k + (m + 1) ≤ S.A (k + m) + (S.B (k + m)).length
    omega

theorem A_strictMono {k k' : Nat} (h : k < k') : S.A k < S.A k' := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = k + (m + 1) := ⟨k' - k - 1, by omega⟩
  have := S.A_ge k (m + 1); omega

/-- Every position of the item word lies in exactly one block (existence). -/
theorem block_of (g : Nat) : ∃ k x, x < (S.B k).length ∧ g = S.A k + x := by
  induction g with
  | zero => exact ⟨0, 0, S.nonempty 0, rfl⟩
  | succ g ih =>
    obtain ⟨k, x, hx, rfl⟩ := ih
    by_cases h : x + 1 < (S.B k).length
    · exact ⟨k, x + 1, h, by omega⟩
    · refine ⟨k + 1, 0, S.nonempty (k + 1), ?_⟩
      show S.A k + x + 1 = S.A k + (S.B k).length + 0
      omega

theorem flat_rev (hR : S.Reads) (k : Nat) : ∀ m x, x < (S.flat k m).length →
    (S.flat k m).reverse[x]? = some (S.item (S.A k + x))
  | 0, x, hx => by simp [EngineStream.flat] at hx
  | m + 1, x, hx => by
    have hl := S.flat_length k m
    show (S.B (k + m) ++ S.flat k m).reverse[x]? = _
    rw [List.reverse_append]
    by_cases h : x < (S.flat k m).length
    · rw [List.getElem?_append_left (by simpa using h)]
      exact flat_rev hR k m x h
    · rw [List.getElem?_append_right (by simp; omega)]
      have hx' : x < (S.B (k + m) ++ S.flat k m).length := hx
      rw [List.length_append] at hx'
      simp only [List.length_reverse]
      rw [hR (k + m) _ (by omega)]
      congr 2; omega

/-- **The pairing**: a bare shifted conversion `E k ~ E k' · ds` pairs item `A k + x` with item
`A k' + x − |ds|` for every `x ≥ |ds|`. -/
theorem pair (hR : S.Reads) {k k' : Nat} {ds : List Term} (h : Joinable (S.E k) (apps (S.E k') ds))
    (x : Nat) (hx : ds.length ≤ x) :
    Joinable (S.item (S.A k + x)) (S.item (S.A k' + (x - ds.length))) := by
  -- run the left side `x + 1` rounds and the right side far enough to be at least as long
  have h1 := S.flat_length k (x + 1)
  have h1' := S.A_ge k (x + 1)
  have h2 := S.flat_length k' (S.A (k + (x + 1)))
  have h2' := S.A_ge k' (S.A (k + (x + 1)))
  have hL := Joinable.of_steps (S.chain k (x + 1)).steps
  have hRr := Joinable.of_steps ((S.chain k' (S.A (k + (x + 1)))).congApps ds).steps
  rw [← apps_append] at hRr
  have hJ := (hL.symm.trans h).trans hRr
  have ea := S.flat_rev hR k (x + 1) x (by omega)
  have eF := S.flat_rev hR k' (S.A (k + (x + 1))) (x - ds.length) (by omega)
  generalize S.flat k (x + 1) = L at hJ h1 ea
  generalize S.flat k' (S.A (k + (x + 1))) = F at hJ h2 eF
  have hlen : L.length ≤ (F ++ ds).length := by rw [List.length_append]; omega
  rw [← List.take_append_drop ((F ++ ds).length - L.length) (F ++ ds), apps_append] at hJ
  have hP := joinable_apps_of_noHnf (S.noHnf _) ((S.noHnf _).apps _)
    (by simp only [List.length_drop]; omega) hJ
  have hrev := JoinList.reverse hP.2
  have eb : ((F ++ ds).drop ((F ++ ds).length - L.length)).reverse[x]? =
      some (S.item (S.A k' + (x - ds.length))) := by
    rw [List.reverse_drop, List.getElem?_take_of_lt (by omega), List.reverse_append,
      List.getElem?_append_right (by simp; omega)]
    simpa using eF
  exact JoinList.getElem? hrev ea eb

/-- (K) the kind word `κ ∘ item` is not eventually periodic. -/
def Aperiodic {α : Type} (κ : Term → α) : Prop :=
  ∀ c, 0 < c → ∀ g₀, ∃ g, g₀ ≤ g ∧ κ (S.item g) ≠ κ (S.item (g + c))

/-- The bare phase law from aperiodicity. -/
theorem bare {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u) (hR : S.Reads)
    (hK : S.Aperiodic κ) {k k' : Nat} {ds : List Term} (h : Joinable (S.E k) (apps (S.E k') ds)) :
    S.A k' = ds.length + S.A k := by
  rcases Nat.lt_trichotomy (S.A k') (ds.length + S.A k) with hlt | heq | hgt
  · -- c = |ds| + A k − A k' > 0: item g + c (left) pairs with item g (right), g ≥ A k'
    exfalso
    obtain ⟨g, hg, hne⟩ := hK (ds.length + S.A k - S.A k') (by omega) (S.A k')
    have hp := S.pair hR h (g - S.A k' + ds.length) (by omega)
    apply hne
    have e1 : S.A k + (g - S.A k' + ds.length) = g + (ds.length + S.A k - S.A k') := by omega
    have e2 : S.A k' + (g - S.A k' + ds.length - ds.length) = g := by omega
    rw [e1, e2] at hp
    exact (hκ _ _ hp).symm
  · exact heq
  · -- c = A k' − |ds| − A k > 0: item g (left) pairs with item g + c (right), g ≥ A k + |ds|
    exfalso
    obtain ⟨g, hg, hne⟩ := hK (S.A k' - ds.length - S.A k) (by omega) (S.A k + ds.length)
    have hp := S.pair hR h (g - S.A k) (by omega)
    apply hne
    have e1 : S.A k + (g - S.A k) = g := by omega
    have e2 : S.A k' + (g - S.A k - ds.length) = g + (S.A k' - ds.length - S.A k) := by omega
    rw [e1, e2] at hp
    exact hκ _ _ hp

/-- **The Phase Theorem from aperiodicity (B).** -/
theorem phase {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u) (hR : S.Reads)
    (hK : S.Aperiodic κ) (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (S.E k) as) (apps (S.E k') as')) :
    as.length + S.A k' = as'.length + S.A k := by
  rcases Nat.le_total as.length as'.length with hle | hle
  · rw [← List.take_append_drop (as'.length - as.length) as', apps_append] at h
    have hP := joinable_apps_of_noHnf (S.noHnf k) ((S.noHnf k').apps _)
      (by simp only [List.length_drop]; omega) h
    have := S.bare κ hκ hR hK hP.1
    simp only [List.length_take] at this
    omega
  · rw [← List.take_append_drop (as.length - as'.length) as, apps_append] at h
    have hP := joinable_apps_of_noHnf (S.noHnf k') ((S.noHnf k).apps _)
      (by simp only [List.length_drop]; omega) h.symm
    have := S.bare κ hκ hR hK hP.1
    simp only [List.length_take] at this
    omega

/-- **The Phase Theorem, joinability form**: it suffices that the item word is not eventually
periodic up to convertibility. -/
theorem phase_of_join (hR : S.Reads)
    (hK : ∀ c, 0 < c → ∀ g₀, ∃ g, g₀ ≤ g ∧ ¬ Joinable (S.item g) (S.item (g + c)))
    (k k' : Nat) (as as' : List Term) (h : Joinable (apps (S.E k) as) (apps (S.E k') as')) :
    as.length + S.A k' = as'.length + S.A k := by
  refine S.phase (fun t => fun u => Joinable t u) ?_ hR ?_ k k' as as' h
  · intro t u htu
    funext v
    exact propext ⟨fun h => htu.symm.trans h, fun h => htu.trans h⟩
  · intro c hc g₀
    obtain ⟨g, hg, hn⟩ := hK c hc g₀
    refine ⟨g, hg, fun he => hn ?_⟩
    have := congrFun he (S.item (g + c))
    simp only at this
    rw [this]
    exact ⟨_, Steps.refl _, Steps.refl _⟩

/-- **Distinctness (D) is a corollary**: no engine of the stream recurs. -/
theorem distinct {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u) (hR : S.Reads)
    (hK : S.Aperiodic κ) {k k' : Nat} (h : Joinable (S.E k) (S.E k')) : k = k' := by
  have := S.phase κ hκ hR hK k k' [] [] h
  simp at this
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := S.A_strictMono hlt; omega
  · exact heq
  · have := S.A_strictMono hgt; omega

/-! ### The marker lemma -/

/-- **The marker lemma.** If the kind value `v` occurs exactly at the positions `p 0 < p 1 < …`
of the item word, and the gaps `p (k+1) − p k` are frequently unbounded, the kind word is
aperiodic: a tail period `c` would carry the marker at `p k` to a marker at `p k + c`, which falls
strictly inside the gap after `p k` as soon as that gap exceeds `c`. -/
theorem aperiodic_of_marker {α : Type} (κ : Term → α) (v : α) (p : Nat → Nat)
    (hp : ∀ k, p k < p (k + 1)) (hon : ∀ k, κ (S.item (p k)) = v)
    (hoff : ∀ g, κ (S.item g) = v → ∃ k, g = p k)
    (hgap : ∀ N k₀, ∃ k, k₀ ≤ k ∧ p k + N < p (k + 1)) : S.Aperiodic κ := by
  have mono : ∀ k m, p k + m ≤ p (k + m) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hp (k + m)
      rw [show k + (m + 1) = k + m + 1 by omega]
      omega
  intro c hc g₀
  obtain ⟨k, hk, hgk⟩ := hgap c g₀
  have hpk : g₀ ≤ p k := by have := mono 0 k; simp at this; omega
  refine ⟨p k, hpk, fun he => ?_⟩
  rw [hon] at he
  obtain ⟨k', hk'⟩ := hoff _ he.symm
  rcases Nat.lt_or_ge k k' with hlt | hge
  · have := mono (k + 1) (k' - (k + 1))
    rw [show k + 1 + (k' - (k + 1)) = k' by omega] at this
    omega
  · have := mono k' (k - k')
    rw [show k' + (k - k') = k by omega] at this
    omega

/-- Block lengths are frequently unbounded: every length is exceeded beyond every round. -/
def Unbounded : Prop := ∀ N k₀, ∃ k, k₀ ≤ k ∧ N < (S.B k).length

/-- Nondecreasing and unbounded block lengths are frequently unbounded. -/
theorem unbounded_of_mono (hmono : ∀ k, (S.B k).length ≤ (S.B (k + 1)).length)
    (hub : ∀ N, ∃ k, N < (S.B k).length) : S.Unbounded := by
  have mono : ∀ k m, (S.B k).length ≤ (S.B (k + m)).length := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih => exact Nat.le_trans ih (hmono (k + m))
  intro N k₀
  obtain ⟨k, hk⟩ := hub N
  refine ⟨k₀ + k, by omega, ?_⟩
  have := mono k k₀
  rw [Nat.add_comm k k₀] at this
  omega

/-- **Marker lemma, offset from the block start** (item `A k + o` is the outermost-but-`o` item
of block `k`): `v` occurs at offset `o` of every block and at no other position of any block. -/
theorem aperiodic_of_marker_start {α : Type} (κ : Term → α) (v : α) (o : Nat)
    (hon : ∀ k, κ (S.item (S.A k + o)) = v)
    (hoff : ∀ k x, x < (S.B k).length → x ≠ o → κ (S.item (S.A k + x)) ≠ v)
    (hU : S.Unbounded) : S.Aperiodic κ := by
  refine S.aperiodic_of_marker κ v (fun k => S.A k + o) (fun k => ?_) hon (fun g hg => ?_)
    (fun N k₀ => ?_)
  · show S.A k + o < S.A k + (S.B k).length + o
    have := S.nonempty k; omega
  · obtain ⟨k, x, hx, rfl⟩ := S.block_of g
    by_cases hxo : x = o
    · exact ⟨k, by rw [hxo]⟩
    · exact absurd hg (hoff k x hx hxo)
  · obtain ⟨k, hk, hN⟩ := hU N k₀
    refine ⟨k, hk, ?_⟩
    show S.A k + o + N < S.A k + (S.B k).length + o
    omega

/-- **Marker lemma, offset from the block end** (item `A (k+1) − 1 − o`, i.e. list index `o` of
`B k`, the `o`-th item next to the engine): `v` occurs there in every block and nowhere else. -/
theorem aperiodic_of_marker_end {α : Type} (κ : Term → α) (v : α) (o : Nat)
    (ho : ∀ k, o < (S.B k).length)
    (hon : ∀ k, κ (S.item (S.A k + ((S.B k).length - 1 - o))) = v)
    (hoff : ∀ k x, x < (S.B k).length → x ≠ (S.B k).length - 1 - o → κ (S.item (S.A k + x)) ≠ v)
    (hU : S.Unbounded) : S.Aperiodic κ := by
  refine S.aperiodic_of_marker κ v (fun k => S.A k + ((S.B k).length - 1 - o)) (fun k => ?_) hon
    (fun g hg => ?_) (fun N k₀ => ?_)
  · show S.A k + ((S.B k).length - 1 - o) <
      S.A k + (S.B k).length + ((S.B (k + 1)).length - 1 - o)
    have := ho k; have := ho (k + 1); omega
  · obtain ⟨k, x, hx, rfl⟩ := S.block_of g
    by_cases hxo : x = (S.B k).length - 1 - o
    · exact ⟨k, by rw [hxo]⟩
    · exact absurd hg (hoff k x hx hxo)
  · obtain ⟨k, hk, hN⟩ := hU N (k₀ + 1)
    refine ⟨k - 1, by omega, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    show S.A j + ((S.B j).length - 1 - o) + N <
      S.A j + (S.B j).length + ((S.B (j + 1 - 1 + 1)).length - 1 - o)
    simp only [Nat.add_sub_cancel] at hN ⊢
    have := ho j
    omega

end ItemStream

/-! ## The hnf-arity-2 kind -/

/-- The kind "reduces to some `S a b`" (hnf arity 2). Its complement contains every head-divergent
term (`NoHnf.not_hnf2Kind`) and every term of hnf arity 0 or 1. -/
def Hnf2Kind (t : Term) : Prop := ∃ a b, t ⟶* app (app S a) b

theorem Hnf2Kind.of_joinable {t u : Term} (h : Joinable t u) : Hnf2Kind t → Hnf2Kind u := by
  rintro ⟨a, b, ht⟩
  obtain ⟨a', b', hu, -, -⟩ := hnf2_of_joinable h ht
  exact ⟨a', b', hu⟩

/-- **`Hnf2Kind` is a joinability invariant** (no K-freeness needed). -/
theorem hnf2Kind_invariant (t u : Term) (h : Joinable t u) : Hnf2Kind t = Hnf2Kind u :=
  propext ⟨Hnf2Kind.of_joinable h, Hnf2Kind.of_joinable h.symm⟩

theorem Hnf2Kind.of_steps {t a b : Term} (h : t ⟶* app (app S a) b) : Hnf2Kind t := ⟨a, b, h⟩

/-- A head-divergent term does not have hnf arity 2. -/
theorem NoHnf.not_hnf2Kind {t : Term} (h : NoHnf t) : ¬ Hnf2Kind t := by
  rintro ⟨a, b, ht⟩
  have := h _ ht
  simp [spineLength] at this

namespace ItemStream
variable (S : ItemStream)

/-- **The hnf-2 marker theorem.** If list index `o` of every block (the `o`-th item next to the
engine) reduces to an `S a b`, every other item of every block does not, and block lengths are
frequently unbounded, then the stream obeys the phase law. -/
theorem phase_of_hnf2Marker (hR : S.Reads) (o : Nat) (ho : ∀ k, o < (S.B k).length)
    (hon : ∀ k, Hnf2Kind (S.item (S.A k + ((S.B k).length - 1 - o))))
    (hoff : ∀ k x, x < (S.B k).length → x ≠ (S.B k).length - 1 - o →
      ¬ Hnf2Kind (S.item (S.A k + x)))
    (hU : S.Unbounded) (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (S.E k) as) (apps (S.E k') as')) :
    as.length + S.A k' = as'.length + S.A k :=
  S.phase Hnf2Kind hnf2Kind_invariant hR
    (S.aperiodic_of_marker_end Hnf2Kind True o ho (fun k => eq_true (hon k))
      (fun k x hx hxo he => hoff k x hx hxo (of_eq_true he)) hU) k k' as as' h

/-- Non-recurrence under the same hypotheses. -/
theorem distinct_of_hnf2Marker (hR : S.Reads) (o : Nat) (ho : ∀ k, o < (S.B k).length)
    (hon : ∀ k, Hnf2Kind (S.item (S.A k + ((S.B k).length - 1 - o))))
    (hoff : ∀ k x, x < (S.B k).length → x ≠ (S.B k).length - 1 - o →
      ¬ Hnf2Kind (S.item (S.A k + x)))
    (hU : S.Unbounded) {k k' : Nat} (h : Joinable (S.E k) (S.E k')) : k = k' :=
  S.distinct Hnf2Kind hnf2Kind_invariant hR
    (S.aperiodic_of_marker_end Hnf2Kind True o ho (fun k => eq_true (hon k))
      (fun k x hx hxo he => hoff k x hx hxo (of_eq_true he)) hU) h

end ItemStream

/-! ## The item word of an engine stream, and the marker theorem in block-index form -/

namespace EngineStream
variable (S : EngineStream)

/-- Position `g` of the item word as (block, index from the outermost item of the block). -/
def locate : Nat → Nat × Nat
  | 0 => (0, 0)
  | g + 1 =>
    if (locate g).2 + 1 < (S.B (locate g).1).length then ((locate g).1, (locate g).2 + 1)
    else ((locate g).1 + 1, 0)

/-- The item word read off the blocks, outermost item first. -/
def itemWord (g : Nat) : Term := ((S.B (S.locate g).1).reverse[(S.locate g).2]?).getD Term.S

theorem locate_A (hne : ∀ k, 0 < (S.B k).length) :
    ∀ k x, x < (S.B k).length → S.locate (S.A k + x) = (k, x) := by
  have inner : ∀ k, S.locate (S.A k) = (k, 0) →
      ∀ x, x < (S.B k).length → S.locate (S.A k + x) = (k, x) := by
    intro k h0 x
    induction x with
    | zero => intro _; exact h0
    | succ x ih =>
      intro hx
      show S.locate (S.A k + x + 1) = _
      simp only [locate, ih (by omega), if_pos hx]
  intro k
  apply inner
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb := hne k
    have hl := inner k ih ((S.B k).length - 1) (by omega)
    show S.locate (S.A k + (S.B k).length) = _
    rw [show S.A k + (S.B k).length = S.A k + ((S.B k).length - 1) + 1 by omega]
    simp only [locate, hl, if_neg (show ¬ ((S.B k).length - 1 + 1 < (S.B k).length) by omega)]

/-- The engine stream with its item word (nonempty blocks). -/
def toItemStream (hne : ∀ k, 0 < (S.B k).length) : ItemStream :=
  { S with item := S.itemWord, nonempty := hne }

theorem toItemStream_reads (hne : ∀ k, 0 < (S.B k).length) : (S.toItemStream hne).Reads := by
  intro k x hx
  show (S.B k).reverse[x]? = some (S.itemWord (S.A k + x))
  simp only [itemWord, S.locate_A hne k x hx]
  rw [List.getElem?_eq_getElem (by simpa using hx)]
  rfl

/-- Block lengths are frequently unbounded. -/
def Unbounded : Prop := ∀ N k₀, ∃ k, k₀ ≤ k ∧ N < (S.B k).length

/-- The marker hypotheses in block-index form: list index `o` of every block (the `o`-th item next
to the engine) has hnf arity 2, and no other item of any block does. -/
structure Hnf2Marker (o : Nat) : Prop where
  on : ∀ k, ∃ t, (S.B k)[o]? = some t ∧ Hnf2Kind t
  off : ∀ k i t, (S.B k)[i]? = some t → i ≠ o → ¬ Hnf2Kind t

theorem Hnf2Marker.aperiodic {o : Nat} (hM : S.Hnf2Marker o) (hne : ∀ k, 0 < (S.B k).length)
    (hU : S.Unbounded) : (S.toItemStream hne).Aperiodic Hnf2Kind := by
  have ho : ∀ k, o < (S.B k).length := fun k => by
    obtain ⟨t, ht, -⟩ := hM.on k
    exact (List.getElem?_eq_some_iff.mp ht).1
  have hitem : ∀ k x, x < (S.B k).length →
      (S.B k)[(S.B k).length - 1 - x]? = some ((S.toItemStream hne).item ((S.toItemStream hne).A k + x)) := by
    intro k x hx
    rw [← List.getElem?_reverse hx]
    exact S.toItemStream_reads hne k x hx
  refine (S.toItemStream hne).aperiodic_of_marker_end Hnf2Kind True o ho (fun k => ?_)
    (fun k x hx hxo he => ?_) hU
  · obtain ⟨t, ht, hk⟩ := hM.on k
    have := hitem k ((S.B k).length - 1 - o) (by have := ho k; omega)
    rw [show (S.B k).length - 1 - ((S.B k).length - 1 - o) = o by have := ho k; omega, ht] at this
    cases this
    exact eq_true hk
  · change x < (S.B k).length at hx
    change x ≠ (S.B k).length - 1 - o at hxo
    have := hitem k x hx
    exact hM.off k _ _ this (by omega) (of_eq_true he)

/-- **The hnf-2 marker theorem (block-index form).** An engine stream whose blocks carry an
hnf-arity-2 item at a fixed list index and no other, with block lengths frequently unbounded,
obeys the phase law. -/
theorem phase_of_hnf2Marker {o : Nat} (hM : S.Hnf2Marker o) (hne : ∀ k, 0 < (S.B k).length)
    (hU : S.Unbounded) (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (S.E k) as) (apps (S.E k') as')) :
    as.length + S.A k' = as'.length + S.A k :=
  (S.toItemStream hne).phase Hnf2Kind hnf2Kind_invariant (S.toItemStream_reads hne)
    (hM.aperiodic S hne hU) k k' as as' h

/-- … and its engines never recur. -/
theorem distinct_of_hnf2Marker {o : Nat} (hM : S.Hnf2Marker o) (hne : ∀ k, 0 < (S.B k).length)
    (hU : S.Unbounded) : S.Distinct := fun _ _ h =>
  (S.toItemStream hne).distinct Hnf2Kind hnf2Kind_invariant (S.toItemStream_reads hne)
    (hM.aperiodic S hne hU) h

end EngineStream
