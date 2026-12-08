import CombinatorCalculusPlayground.Universality.EngineStream
/-!
# Stage 466: the first phase theorem beyond Layer2 — the tower stream of `S (S (S (S S))) (S S) S (S S)`

With `X = S (S (S S S)) (S S)` and `T h = (S S)ʰ X` (`tower2 h X`), the term
`S (S (S (S S))) (S S) S (S S)` head-reduces (10 head steps) to the engine `E 1 = X (T 1)` (R30 §Q3,
d₂ = 3). Each engine `E h = X (T h)` runs to `E (h+1)` under a block of `3h + 2` items
(`twE_round`, generic in `h`; `6 + 7h` head steps):

    E h ⟶h* E (h+1) · M · G₀ · G₁ ⋯ G_{h-1} · L

(innermost first), where, with `H = T (h+1)`, `Q = T h H`, `M = S H Q`, `W k = T k H M`:
`G k = [Q (W k), T h (W k) (Q (W k)), T h M (W k)]` and `L = T h Q M`. The round is the 6-step
prefix `E h ⟶h* W h · L` followed by `h` descents `W (k+1) · R ⟶h⁷ W k · G k · R`, and
`W 0 · R = E (h+1) · M · R`.

The **marker** is `M = S H Q` (hnf arity 2, list index 0); every other item head-reduces to an
engine `E (h+1)` under arguments, hence is head-divergent (for `h ≥ 1`). So the stream from `E 1`
satisfies the hnf-2 marker theorem (`EngineStream.phase_of_hnf2Marker`) with blocks of length
`3k + 5` at stream index k = h − 1 — the first kernel phase theorem in this repo for a stream with
growing rounds (`towerStream_phase`),
and its engines never recur (`towerStream_distinct`).
-/
open Term

/-- `X = S (S (S S S)) (S S)`. -/
def twX : Term := app (app S (app S (app (app S S) S))) (app S S)

/-- The tower `T h = (S S)ʰ X`. -/
def twT (h : Nat) : Term := tower2 h twX

/-- The engine `E h = X (T h)`. -/
def twE (h : Nat) : Term := app twX (twT h)

/-- `Q = T h (T (h+1))`. -/
def twQ (h : Nat) : Term := app (twT h) (twT (h + 1))

/-- The marker `M = S (T (h+1)) Q`. -/
def twM (h : Nat) : Term := app (app S (twT (h + 1))) (twQ h)

/-- `W k = T k (T (h+1)) M`; `W 0 = E (h+1) M` and `W h = Q M`. -/
def twW (h k : Nat) : Term := app (app (twT k) (twT (h + 1))) (twM h)

/-- The three items emitted by the descent from `W (k+1)` to `W k`. -/
def twGroup (h k : Nat) : List Term :=
  [app (twQ h) (twW h k), app (app (twT h) (twW h k)) (app (twQ h) (twW h k)),
    app (app (twT h) (twM h)) (twW h k)]

/-- The groups `G 0, …, G (k-1)`, innermost first. -/
def twG (h : Nat) : Nat → List Term
  | 0 => []
  | k + 1 => twG h k ++ twGroup h k

/-- The outermost item `L = T h Q M`. -/
def twL (h : Nat) : Term := app (app (twT h) (twQ h)) (twM h)

/-- The block of round `h` (innermost first). -/
def twBlock (h : Nat) : List Term := twM h :: (twG h h ++ [twL h])

/-- The original term `S (S (S (S S))) (S S) S (S S)`. -/
def twTerm : Term :=
  app (app (app (app S (app S (app S (app S S)))) (app S S)) S) (app S S)

/-! ## Head steps -/

/-- Every head step fires `S f g x` at the bottom of the spine. -/
theorem tw_hs_root (f g x : Term) (R : List Term) {v : Term}
    (h : HeadSteps (apps (app (app f x) (app g x)) R) v) :
    HeadSteps (apps (app (app (app S f) g) x) R) v :=
  HeadSteps.tail ((HeadStep.root f g x).apps R) h

/-- A head reduction to an engine under arguments survives further arguments. -/
theorem HeadSteps.apps_engine {c E : Term} {as : List Term} (h : HeadSteps c (apps E as))
    (R : List Term) : HeadSteps (apps c R) (apps E (as ++ R)) := by
  rw [apps_append]; exact h.congApps R

/-- **The descent** (7 head steps): `W (k+1) · R ⟶h* W k · G k · R`. -/
theorem twW_descent (h k : Nat) (R : List Term) :
    HeadSteps (apps (twW h (k + 1)) R) (apps (twW h k) (twGroup h k ++ R)) := by
  refine tw_hs_root S (twT k) (twT (h + 1)) (twM h :: R) ?_
  refine tw_hs_root (twT (h + 1)) (app (twT k) (twT (h + 1))) (twM h) R ?_
  refine tw_hs_root S (twT h) (twM h) (twW h k :: R) ?_
  refine tw_hs_root (twM h) (app (twT h) (twM h)) (twW h k) R ?_
  refine tw_hs_root (twT (h + 1)) (twQ h) (twW h k) (app (app (twT h) (twM h)) (twW h k) :: R) ?_
  refine tw_hs_root S (twT h) (twW h k)
    (app (twQ h) (twW h k) :: app (app (twT h) (twM h)) (twW h k) :: R) ?_
  refine tw_hs_root (twW h k) (app (twT h) (twW h k)) (app (twQ h) (twW h k))
    (app (app (twT h) (twM h)) (twW h k) :: R) ?_
  exact HeadSteps.refl _

/-- `h` descents: `W k · R ⟶h* E (h+1) · M · G 0 ⋯ G (k-1) · R`. -/
theorem twW_engine (h : Nat) : ∀ k (R : List Term),
    HeadSteps (apps (twW h k) R) (apps (twE (h + 1)) (twM h :: (twG h k ++ R)))
  | 0, R => HeadSteps.refl _
  | k + 1, R => by
    refine (twW_descent h k R).trans ?_
    have := twW_engine h k (twGroup h k ++ R)
    simpa [twG, List.append_assoc] using this

/-- The round after its first head step. -/
theorem twE_round_tail (h : Nat) (R : List Term) :
    HeadSteps (apps (app (app (app S (app (app S S) S)) (twT h)) (twT (h + 1))) R)
      (apps (twE (h + 1)) (twBlock h ++ R)) := by
  refine tw_hs_root (app (app S S) S) (twT h) (twT (h + 1)) R ?_
  refine tw_hs_root S S (twT (h + 1)) (twQ h :: R) ?_
  refine tw_hs_root (twT (h + 1)) (app S (twT (h + 1))) (twQ h) R ?_
  refine tw_hs_root S (twT h) (twQ h) (twM h :: R) ?_
  refine tw_hs_root (twQ h) (app (twT h) (twQ h)) (twM h) R ?_
  have := twW_engine h h (twL h :: R)
  simpa [twBlock, List.append_assoc] using this

/-- The first head step of an engine. -/
theorem twE_step (h : Nat) (R : List Term) :
    HeadStep (apps (twE h) R)
      (apps (app (app (app S (app (app S S) S)) (twT h)) (twT (h + 1))) R) :=
  (HeadStep.root (app S (app (app S S) S)) (app S S) (twT h)).apps R

/-- **The round**, generic in `h`: `E h ⟶h* E (h+1) · block h`. -/
theorem twE_round (h : Nat) : HeadSteps (twE h) (apps (twE (h + 1)) (twBlock h)) := by
  have := HeadSteps.tail (twE_step h []) (twE_round_tail h [])
  simpa using this

/-- The original term reaches the first engine `E 1` in 10 head steps, under two items. -/
theorem twTerm_to_engine :
    HeadSteps twTerm (apps (twE 1)
      [(app (app S (app (app S (app S (app (app S S) S))) (app S S))) (app (app S S) (app (app S (app S (app (app S S) S))) (app S S)))),
       (app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))]) := by
  unfold twTerm
  refine tw_hs_root (app S (app S (app S S))) (app S S) S [(app S S)] ?_
  refine tw_hs_root (app S (app S S)) S (app (app S S) S) [(app S S)] ?_
  refine tw_hs_root (app S S) (app (app S S) S) (app S (app (app S S) S)) [(app S S)] ?_
  refine tw_hs_root S (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S))) [(app S S)] ?_
  refine tw_hs_root (app (app (app S S) S) (app S (app (app S S) S))) (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S) [] ?_
  refine tw_hs_root S S (app S (app (app S S) S)) [(app S S), (app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))] ?_
  refine tw_hs_root (app S (app (app S S) S)) (app S (app S (app (app S S) S))) (app S S) [(app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))] ?_
  refine tw_hs_root (app (app S S) S) (app S S) (app (app S (app S (app (app S S) S))) (app S S)) [(app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))] ?_
  refine tw_hs_root S S (app (app S (app S (app (app S S) S))) (app S S)) [(app (app S S) (app (app S (app S (app (app S S) S))) (app S S))), (app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))] ?_
  refine tw_hs_root (app (app S (app S (app (app S S) S))) (app S S)) (app S (app (app S (app S (app (app S S) S))) (app S S))) (app (app S S) (app (app S (app S (app (app S S) S))) (app S S))) [(app (app (app S (app (app S S) S)) (app (app (app S S) S) (app S (app (app S S) S)))) (app S S))] ?_
  exact HeadSteps.refl _

/-! ## Kinds -/

theorem twX_kfree : KFree twX := by
  unfold twX; repeat constructor

theorem twT_kfree (h : Nat) : KFree (twT h) := tower2_kfree twX_kfree h

theorem twE_kfree (h : Nat) : KFree (twE h) := KFree.app twX_kfree (twT_kfree h)

theorem twQ_kfree (h : Nat) : KFree (twQ h) := KFree.app (twT_kfree h) (twT_kfree _)

theorem twM_kfree (h : Nat) : KFree (twM h) :=
  KFree.app (KFree.app KFree.S (twT_kfree _)) (twQ_kfree h)

theorem twW_kfree (h k : Nat) : KFree (twW h k) :=
  KFree.app (KFree.app (twT_kfree k) (twT_kfree _)) (twM_kfree h)

/-- **Every engine is head-divergent** (a head cycle through the engine states). -/
theorem twE_noHnf (h : Nat) : NoHnf (twE h) := by
  refine NoHnf.of_headCycle (twE_kfree h) (fun t => ∃ h as, t = apps (twE h) as) ?_ ⟨h, [], rfl⟩
  rintro _ ⟨h, as, rfl⟩
  exact ⟨_, _, twE_step h as, twE_round_tail h as, h + 1, _, rfl⟩

/-- A K-free term head-reducing to an engine under arguments is head-divergent. -/
theorem tw_noHnf_of_to_engine {c : Term} (hK : KFree c) {h : Nat} {as : List Term}
    (hc : HeadSteps c (apps (twE h) as)) : NoHnf c :=
  NoHnf.of_headSteps_to hK hc ((twE_noHnf h).apps as)

/-- `c` head-reduces to the engine `E (h+1)` under some arguments. -/
def TwToEngine (h : Nat) (c : Term) : Prop := ∃ as, HeadSteps c (apps (twE (h + 1)) as)

theorem twW_toEngine (h k : Nat) : TwToEngine h (twW h k) := by
  have := twW_engine h k []
  rw [List.append_nil] at this
  exact ⟨_, this⟩

theorem TwToEngine.apps {h : Nat} {c : Term} (hc : TwToEngine h c) (R : List Term) :
    TwToEngine h (apps c R) :=
  let ⟨as, hs⟩ := hc; ⟨as ++ R, hs.apps_engine R⟩

/-- `Q (W k)` reaches `W k` under arguments (`h = j + 1`). -/
theorem twQW_toEngine (j k : Nat) : TwToEngine (j + 1) (app (twQ (j + 1)) (twW (j + 1) k)) := by
  obtain ⟨as, hs⟩ := (twW_toEngine (j + 1) k).apps
    [app (app (twT j) (twT (j + 2))) (twW (j + 1) k),
      app (app (twT (j + 1)) (twW (j + 1) k)) (app (app (twT j) (twT (j + 2))) (twW (j + 1) k))]
  refine ⟨as, ?_⟩
  refine tw_hs_root S (twT j) (twT (j + 2)) [twW (j + 1) k] ?_
  refine tw_hs_root (twT (j + 2)) (app (twT j) (twT (j + 2))) (twW (j + 1) k) [] ?_
  refine tw_hs_root S (twT (j + 1)) (twW (j + 1) k) [app (app (twT j) (twT (j + 2))) (twW (j + 1) k)] ?_
  refine tw_hs_root (twW (j + 1) k) (app (twT (j + 1)) (twW (j + 1) k))
    (app (app (twT j) (twT (j + 2))) (twW (j + 1) k)) [] ?_
  exact hs

/-- `T h (W k) (Q (W k))` reaches `W k` under arguments (`h = j + 1`). -/
theorem twTWQW_toEngine (j k : Nat) :
    TwToEngine (j + 1) (app (app (twT (j + 1)) (twW (j + 1) k)) (app (twQ (j + 1)) (twW (j + 1) k))) := by
  obtain ⟨as, hs⟩ := (twW_toEngine (j + 1) k).apps
    [app (twQ (j + 1)) (twW (j + 1) k),
      app (app (twT j) (twW (j + 1) k)) (app (twQ (j + 1)) (twW (j + 1) k))]
  refine ⟨as, ?_⟩
  refine tw_hs_root S (twT j) (twW (j + 1) k) [app (twQ (j + 1)) (twW (j + 1) k)] ?_
  refine tw_hs_root (twW (j + 1) k) (app (twT j) (twW (j + 1) k)) (app (twQ (j + 1)) (twW (j + 1) k)) [] ?_
  exact hs

/-- `T h M (W k)` reaches `W k` under arguments (`h = j + 1`). -/
theorem twTMW_toEngine (j k : Nat) :
    TwToEngine (j + 1) (app (app (twT (j + 1)) (twM (j + 1))) (twW (j + 1) k)) := by
  obtain ⟨as, hs⟩ := (twW_toEngine (j + 1) k).apps
    [app (twQ (j + 1)) (twW (j + 1) k),
      app (app (twT (j + 1)) (twW (j + 1) k)) (app (twQ (j + 1)) (twW (j + 1) k)),
      app (app (twT j) (twM (j + 1))) (twW (j + 1) k)]
  refine ⟨as, ?_⟩
  refine tw_hs_root S (twT j) (twM (j + 1)) [twW (j + 1) k] ?_
  refine tw_hs_root (twM (j + 1)) (app (twT j) (twM (j + 1))) (twW (j + 1) k) [] ?_
  refine tw_hs_root (twT (j + 2)) (twQ (j + 1)) (twW (j + 1) k)
    [app (app (twT j) (twM (j + 1))) (twW (j + 1) k)] ?_
  refine tw_hs_root S (twT (j + 1)) (twW (j + 1) k)
    [app (twQ (j + 1)) (twW (j + 1) k), app (app (twT j) (twM (j + 1))) (twW (j + 1) k)] ?_
  refine tw_hs_root (twW (j + 1) k) (app (twT (j + 1)) (twW (j + 1) k)) (app (twQ (j + 1)) (twW (j + 1) k))
    [app (app (twT j) (twM (j + 1))) (twW (j + 1) k)] ?_
  exact hs

/-- `L = T h Q M` reaches `W h` under arguments (`h = j + 1`). -/
theorem twL_toEngine (j : Nat) : TwToEngine (j + 1) (twL (j + 1)) := by
  obtain ⟨as, hs⟩ := (twW_toEngine (j + 1) (j + 1)).apps [app (app (twT j) (twQ (j + 1))) (twM (j + 1))]
  refine ⟨as, ?_⟩
  refine tw_hs_root S (twT j) (twQ (j + 1)) [twM (j + 1)] ?_
  refine tw_hs_root (twQ (j + 1)) (app (twT j) (twQ (j + 1))) (twM (j + 1)) [] ?_
  exact hs

/-- Every group item is K-free and reaches an engine (`h = j + 1`). -/
theorem twG_items (j : Nat) : ∀ k, ∀ t ∈ twG (j + 1) k, KFree t ∧ TwToEngine (j + 1) t
  | 0 => by simp [twG]
  | k + 1 => by
    intro t ht
    simp only [twG, List.mem_append] at ht
    rcases ht with ht | ht
    · exact twG_items j k t ht
    · have hW := twW_kfree (j + 1) k
      have hQ := twQ_kfree (j + 1)
      have hT := twT_kfree (j + 1)
      have hM := twM_kfree (j + 1)
      simp only [twGroup, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨KFree.app hQ hW, twQW_toEngine j k⟩
      · exact ⟨KFree.app (KFree.app hT hW) (KFree.app hQ hW), twTWQW_toEngine j k⟩
      · exact ⟨KFree.app (KFree.app hT hM) hW, twTMW_toEngine j k⟩

theorem twL_kfree (h : Nat) : KFree (twL h) :=
  KFree.app (KFree.app (twT_kfree h) (twQ_kfree h)) (twM_kfree h)

/-- Every non-marker item of a block (`h ≥ 1`) is head-divergent. -/
theorem twBlock_tail_noHnf (j : Nat) : ∀ t ∈ twG (j + 1) (j + 1) ++ [twL (j + 1)], NoHnf t := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨hK, as, hs⟩ := twG_items j (j + 1) t ht
    exact tw_noHnf_of_to_engine hK hs
  · simp only [List.mem_singleton] at ht
    subst ht
    obtain ⟨as, hs⟩ := twL_toEngine j
    exact tw_noHnf_of_to_engine (twL_kfree _) hs

theorem twG_length (h : Nat) : ∀ k, (twG h k).length = 3 * k
  | 0 => rfl
  | k + 1 => by simp [twG, twGroup, twG_length h k]; omega

theorem twBlock_length (h : Nat) : (twBlock h).length = 3 * h + 2 := by
  simp [twBlock, twG_length]

/-! ## The stream and its phase law -/

/-- The tower stream from `E 1`: engine `k` is `E (k+1)`, block `k` has `3k + 5` items. -/
def towerStream : EngineStream where
  E k := twE (k + 1)
  B k := twBlock (k + 1)
  noHnf k := twE_noHnf (k + 1)
  step k := twE_round (k + 1)

theorem towerStream_marker : towerStream.Hnf2Marker 0 where
  on k := ⟨twM (k + 1), rfl, ⟨_, _, Steps.refl _⟩⟩
  off k i t hi hio := by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hmem : t ∈ twG (k + 1) (k + 1) ++ [twL (k + 1)] := List.mem_of_getElem? hi
    exact (twBlock_tail_noHnf k t hmem).not_hnf2Kind

theorem towerStream_nonempty (k : Nat) : 0 < (towerStream.B k).length := by
  show 0 < (twBlock (k + 1)).length
  rw [twBlock_length]; omega

theorem towerStream_unbounded : towerStream.Unbounded := by
  intro N k₀
  refine ⟨k₀ + N, by omega, ?_⟩
  show N < (twBlock (k₀ + N + 1)).length
  rw [twBlock_length]; omega

/-- **The phase law for the tower stream**: convertible engine spines `E (k+1) · as` and
`E (k'+1) · as'` carry equal phase `|as| − A k`, where `A k` counts the items of the first `k`
rounds. -/
theorem towerStream_phase (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (twE (k + 1)) as) (apps (twE (k' + 1)) as')) :
    as.length + towerStream.A k' = as'.length + towerStream.A k :=
  towerStream.phase_of_hnf2Marker towerStream_marker towerStream_nonempty towerStream_unbounded
    k k' as as' h

/-- **Non-recurrence**: no two engines of the tower stream are convertible. -/
theorem towerStream_distinct : towerStream.Distinct :=
  towerStream.distinct_of_hnf2Marker towerStream_marker towerStream_nonempty towerStream_unbounded

/-- The item count before engine `k`: `A k = Σ_{i<k} (3i + 5)`, i.e. `2 A k = 3k² + 7k`. -/
theorem towerStream_A : ∀ k, 2 * towerStream.A k = 3 * k * k + 7 * k
  | 0 => rfl
  | k + 1 => by
    have ih := towerStream_A k
    show 2 * (towerStream.A k + (twBlock (k + 1)).length) = _
    rw [twBlock_length, Nat.mul_add, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega

/-- **The phase law, closed form**: `E (k+1) · as ~ E (k'+1) · as'` forces
`2|as| + 3k'² + 7k' = 2|as'| + 3k² + 7k`. -/
theorem towerStream_phase' (k k' : Nat) (as as' : List Term)
    (h : Joinable (apps (twE (k + 1)) as) (apps (twE (k' + 1)) as')) :
    2 * as.length + (3 * k' * k' + 7 * k') = 2 * as'.length + (3 * k * k + 7 * k) := by
  have := towerStream_phase k k' as as' h
  rw [← towerStream_A, ← towerStream_A]
  omega

/-- The engines `X (T h)`, `h ≥ 1`, are pairwise non-convertible. -/
theorem twE_not_joinable {h h' : Nat} (h1 : 1 ≤ h) (h1' : 1 ≤ h') (hne : h ≠ h') :
    ¬ Joinable (twE h) (twE h') := by
  intro hj
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', h' = k' + 1 := ⟨h' - 1, by omega⟩
  exact hne (congrArg (· + 1) (towerStream_distinct k k' hj))
