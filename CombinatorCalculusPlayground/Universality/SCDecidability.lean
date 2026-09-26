--! # Bounded reachability for {S,C} is decidable (Stage 121)
-- The decidability program's first executable brick: a VERIFIED one-step successor function,
-- its soundness and completeness against `SCStep`, and the bounded-reachability closure with a
-- full correctness iff — so `∃ k ≤ n, StepsN k t u` is `Decidable`. The full-reachability
-- question remains exactly the bounded-intermediate question: these tools decide any region a
-- future intermediate bound pins down.
import CombinatorCalculusPlayground.Universality.SCConfluence

/-- Root-redex successors (zero or one). -/
def scSuccRoot : SCTerm → List SCTerm
  | .app (.app (.app .S f) g) x => [.app (.app f x) (.app g x)]
  | .app (.app (.app .C x) y) z => [.app (.app x z) y]
  | _ => []

/-- All one-step successors. -/
def scSucc : SCTerm → List SCTerm
  | .S => []
  | .C => []
  | .app f x =>
      scSuccRoot (.app f x)
        ++ (scSucc f).map (fun f' => .app f' x)
        ++ (scSucc x).map (fun x' => .app f x')

theorem scSuccRoot_sound : ∀ {t u : SCTerm}, u ∈ scSuccRoot t → SCStep t u := by
  intro t u h
  match t, h with
  | .app (.app (.app .S f) g) x, h =>
      cases h with
      | head => exact SCStep.S_red f g x
      | tail _ h' => cases h'
  | .app (.app (.app .C x) y) z, h =>
      cases h with
      | head => exact SCStep.C_red x y z
      | tail _ h' => cases h'

theorem scSucc_sound : ∀ {t u : SCTerm}, u ∈ scSucc t → SCStep t u := by
  intro t
  induction t with
  | S => intro u h; exact absurd h (by simp [scSucc])
  | C => intro u h; exact absurd h (by simp [scSucc])
  | app f x ihf ihx =>
      intro u h
      simp only [scSucc, List.mem_append, List.mem_map] at h
      rcases h with (h | ⟨f', hf', rfl⟩) | ⟨x', hx', rfl⟩
      · exact scSuccRoot_sound h
      · exact SCStep.appL (ihf hf')
      · exact SCStep.appR (ihx hx')

theorem scSucc_complete : ∀ {t u : SCTerm}, SCStep t u → u ∈ scSucc t := by
  intro t u h
  induction h with
  | S_red f g x =>
      simp [scSucc, scSuccRoot]
  | C_red x y z =>
      simp [scSucc, scSuccRoot]
  | @appL a a' b h ih =>
      simp only [scSucc, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨a', ih, rfl⟩)
  | @appR a b b' h ih =>
      simp only [scSucc, List.mem_append, List.mem_map]
      exact Or.inr ⟨b', ih, rfl⟩

/-- Peel the LAST step off a length-indexed path, generically. -/
theorem RS.stepsN_last {A : RS} : ∀ {k : Nat} {t u : A.Carrier},
    A.StepsN (k + 1) t u → ∃ v, A.StepsN k t v ∧ A.step v u := by
  intro k
  induction k with
  | zero =>
      intro t u h
      cases h with
      | tail s rest =>
          have := RS.stepsN_zero_eq rest
          exact ⟨t, RS.StepsN.refl t, this ▸ s⟩
  | succ k ih =>
      intro t u h
      cases h with
      | tail s rest =>
          obtain ⟨v, hv, hs⟩ := ih rest
          exact ⟨v, RS.StepsN.tail s hv, hs⟩

/-- Everything reachable within `n` steps. -/
def scReachFrom (t : SCTerm) : Nat → List SCTerm
  | 0 => [t]
  | n + 1 => scReachFrom t n ++ (scReachFrom t n).flatMap scSucc

theorem scReachFrom_start (t : SCTerm) : ∀ n, t ∈ scReachFrom t n
  | 0 => by simp [scReachFrom]
  | n + 1 => by
      simp only [scReachFrom, List.mem_append]
      exact Or.inl (scReachFrom_start t n)

theorem scReachFrom_sound : ∀ (n : Nat) {t u : SCTerm}, u ∈ scReachFrom t n →
    ∃ k, k ≤ n ∧ RS.SC.StepsN k t u := by
  intro n
  induction n with
  | zero =>
      intro t u h
      simp only [scReachFrom, List.mem_singleton] at h
      exact ⟨0, Nat.le_refl _, h ▸ @RS.StepsN.refl RS.SC t⟩
  | succ n ih =>
      intro t u h
      simp only [scReachFrom, List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨v, hv, hu⟩
      · obtain ⟨k, hk, hs⟩ := ih h
        exact ⟨k, Nat.le_succ_of_le hk, hs⟩
      · obtain ⟨k, hk, hs⟩ := ih hv
        exact ⟨k + 1, Nat.succ_le_succ hk,
          RS.StepsN.trans hs (RS.StepsN.tail (scSucc_sound hu) (@RS.StepsN.refl RS.SC u))⟩

theorem scReachFrom_complete : ∀ (n : Nat) {t u : SCTerm} (k : Nat),
    k ≤ n → RS.SC.StepsN k t u → u ∈ scReachFrom t n := by
  intro n
  induction n with
  | zero =>
      intro t u k hk hs
      have h0 : k = 0 := Nat.le_zero.mp hk
      subst h0
      have := RS.stepsN_zero_eq hs
      subst this
      exact scReachFrom_start t 0
  | succ n ih =>
      intro t u k hk hs
      cases k with
      | zero =>
          have := RS.stepsN_zero_eq hs
          subst this
          exact scReachFrom_start t (n + 1)
      | succ k =>
          obtain ⟨v, hv, hstep⟩ := RS.stepsN_last hs
          have hvmem := ih k (Nat.le_of_succ_le_succ hk) hv
          simp only [scReachFrom, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨v, hvmem, scSucc_complete hstep⟩

/-- The correctness iff, packaged. -/
theorem scReachFrom_iff (n : Nat) (t u : SCTerm) :
    u ∈ scReachFrom t n ↔ ∃ k, k ≤ n ∧ RS.SC.StepsN k t u :=
  ⟨scReachFrom_sound n, fun ⟨k, hk, hs⟩ => scReachFrom_complete n k hk hs⟩

/-- **Bounded reachability in `{S,C}` is decidable.** -/
def scReachWithin_decidable (n : Nat) (t u : SCTerm) :
    Decidable (∃ k, k ≤ n ∧ RS.SC.StepsN k t u) :=
  decidable_of_iff _ (scReachFrom_iff n t u)

-- ## Stage 122: S-count conservation, and the pairing deadlock
-- Two yields. FORMAL: C-fires preserve the S-count exactly (they kill only their own C), so in
-- the C-fragment (S-count, leaf-count) evolve as (constant, −1 per step) — sharpening Stage
-- 117's conservation to a two-component invariant. ON PAPER (ledger): the member calculus now
-- PROVES the arrival-order pairing impossibility by deadlock — for `s` to head the final term,
-- both `a` and `b` must cross behind `s`, but a crossing's configuration `[C, machine, Y, s]`
-- forces the other variable to already be behind `s` (it cannot hide in the machine slot: vars
-- in argument position are bare, and var-headed members freeze wrong on unpacking) — so no
-- crossing can be first. Formalizing the deadlock needs the member-position calculus as a Lean
-- structure; the supporting laws land now.

/-- Count the `S` leaves. -/
def SCTerm.countS : SCTerm → Nat
  | .S => 1
  | .C => 0
  | .app f x => f.countS + x.countS

/-- C-fires preserve the S-count exactly. -/
theorem scStepC_countS {t u : SCTerm} (h : SCStepC t u) :
    u.countS = t.countS := by
  induction h with
  | C_red x y z =>
      show (x.countS + z.countS) + y.countS = ((0 + x.countS) + y.countS) + z.countS
      omega
  | appL h ih =>
      show _ + _ = _ + _
      omega
  | appR h ih =>
      show _ + _ = _ + _
      omega

/-- The C-fragment's two-component invariant: S-count constant, leaf count down one per step. -/
theorem scStepsC_invariant : ∀ {n : Nat} {t u : SCTerm}, RS.SCC.StepsN n t u →
    u.countS = t.countS ∧ n + u.leafCount = t.leafCount := by
  intro n t u h
  exact ⟨by
    refine h.rec (motive := fun n t u _ =>
        SCTerm.countS u = SCTerm.countS t) ?_ ?_
    · intro a
      rfl
    · intro m a b c s rest ih
      rw [ih, scStepC_countS s],
    scStepsC_conservation h⟩

-- ## Stage 132: the mountain — bounded intermediates has a floor
-- The frontier question for full `{S,C}` decidability is whether every reachability fact has a
-- path whose intermediates are bounded by some computable function of the endpoint sizes.
-- Probing computationally (minimax-bottleneck search over all starts to 8 leaves): mountains
-- EXIST, and they grow fast — at 6 leaves the forced excess is one leaf, at 8 leaves every
-- path to some 3-to-8-leaf targets passes through THIRTY-ONE. Machine-checked below: the
-- minimal mountain. `S (C S) S (S S) ⟶* S (S (S S)) (S S)` (six leaves each), yet the source's
-- ONLY step goes to seven leaves — so the identity bound (max of the endpoints) is refuted,
-- and any bounding function `f` for the frontier must satisfy `f(6,6) ≥ 7` and (bounded
-- evidence) `f(8,8) ≥ 31`. The generic `StepsLe` predicate states the question precisely.

/-- Paths whose every term (endpoints included) stays within a size bound. -/
inductive RS.StepsLe (A : RS) (size : A.Carrier → Nat) (c : Nat) :
    A.Carrier → A.Carrier → Prop
  | refl (a : A.Carrier) : size a ≤ c → RS.StepsLe A size c a a
  | tail {a b d : A.Carrier} : A.step a b → size a ≤ c →
      RS.StepsLe A size c b d → RS.StepsLe A size c a d

theorem RS.StepsLe.head_le {A : RS} {size : A.Carrier → Nat} {c : Nat}
    {a b : A.Carrier} (h : RS.StepsLe A size c a b) : size a ≤ c := by
  cases h with
  | refl _ h => exact h
  | tail _ h _ => exact h

theorem RS.StepsLe.toSteps {A : RS} {size : A.Carrier → Nat} {c : Nat}
    {a b : A.Carrier} (h : RS.StepsLe A size c a b) : A.Steps a b := by
  induction h with
  | refl _ _ => exact RS.Steps.refl _
  | tail s _ _ ih => exact RS.Steps.tail s ih

theorem RS.StepsLe.weaken {A : RS} {size : A.Carrier → Nat} {c c' : Nat}
    {a b : A.Carrier} (hcc : c ≤ c') (h : RS.StepsLe A size c a b) :
    RS.StepsLe A size c' a b := by
  induction h with
  | refl a ha => exact RS.StepsLe.refl a (Nat.le_trans ha hcc)
  | tail s ha _ ih => exact RS.StepsLe.tail s (Nat.le_trans ha hcc) ih

/-- Every path is bounded by SOMETHING — the frontier question is whether that something can
be a function of the endpoint sizes alone. -/
theorem RS.Steps.exists_le {A : RS} (size : A.Carrier → Nat) {a b : A.Carrier}
    (h : A.Steps a b) : ∃ c, RS.StepsLe A size c a b := by
  induction h with
  | refl a => exact ⟨size a, RS.StepsLe.refl a (Nat.le_refl _)⟩
  | tail s _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨max (size _) c,
        RS.StepsLe.tail s (Nat.le_max_left _ _) (hc.weaken (Nat.le_max_right _ _))⟩

/-- Generic first-step inversion for bounded paths between distinct endpoints. -/
theorem RS.StepsLe.first {A : RS} {size : A.Carrier → Nat} {c : Nat}
    {a b : A.Carrier} (h : RS.StepsLe A size c a b) (hne : a ≠ b) :
    ∃ v, A.step a v ∧ size v ≤ c := by
  cases h with
  | refl _ _ => exact absurd rfl hne
  | tail s _ rest => exact ⟨_, s, rest.head_le⟩

/-- The minimal mountain's base camp: `S (C S) S (S S)`, six leaves. -/
def scMtT : SCTerm := .app (.app (.app .S (.app .C .S)) .S) (.app .S .S)

/-- The forced peak: seven leaves. -/
def scMtV : SCTerm := .app (.app (.app .C .S) (.app .S .S)) (.app .S (.app .S .S))

/-- The far side: `S (S (S S)) (S S)`, six leaves. -/
def scMtU : SCTerm := .app (.app .S (.app .S (.app .S .S))) (.app .S .S)

#guard scMtT.leafCount = 6
#guard scMtV.leafCount = 7
#guard scMtU.leafCount = 6
#guard scSucc scMtT = [scMtV]

/-- The crossing: two fires, over the peak. -/
theorem scMt_steps : RS.SC.Steps scMtT scMtU :=
  RS.Steps.tail (SCStep.S_red (.app .C .S) .S (.app .S .S))
    (RS.Steps.tail (SCStep.C_red .S (.app .S .S) (.app .S (.app .S .S)))
      (RS.Steps.refl _))

theorem scMt_ne : scMtT ≠ scMtU := by
  intro h
  injection h with h1 _
  injection h1 with h2 _
  exact SCTerm.noConfusion h2

/-- The base camp has exactly one exit, and it climbs. -/
theorem scMt_forced {v : SCTerm} (h : SCStep scMtT v) : v.leafCount = 7 := by
  have hm := scSucc_complete h
  rw [show scSucc scMtT = [scMtV] from rfl] at hm
  simp at hm
  rw [hm]
  rfl

/-- **The identity bound fails**: there is no path from `scMtT` to `scMtU` staying within the
maximum of the endpoint sizes — every path must exceed it. Any bounding function for the
`{S,C}` decidability frontier must allow intermediates strictly above both endpoints. -/
theorem sc_no_max_bound :
    ¬ (∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (max t.leafCount u.leafCount) t u) := by
  intro hall
  have h := hall scMtT scMtU scMt_steps
  have h6 : RS.StepsLe RS.SC SCTerm.leafCount 6 scMtT scMtU := h
  obtain ⟨v, hs, hle⟩ := RS.StepsLe.first h6 scMt_ne
  have h7 := scMt_forced hs
  omega

-- ## Stage 133: the pigeonhole and the capped engine
-- Toward the frontier's backbone theorem — "a computable intermediate bound implies
-- decidability". Two bricks: the constructive list pigeonhole (a duplicate-free list of
-- elements drawn from `L` is no longer than `L`), and the capped reachability engine
-- (saturate the successor relation inside a leaf-count cap, duplicate-free by construction).
-- Deep probe data behind the ranking (recorded in the ledger): the 8-leaf champion's
-- bottleneck-optimal crossing is 71 steps long with a 31-leaf peak — real computation happens
-- between small endpoints, so if a bound `f` exists it is not gentle, and the backbone theorem
-- is what makes "f exists" equivalent to decidability rather than a heuristic.

-- (Core's `List.erase` lemmas ride `Classical.choice` — the TENTH leak, and the first found
-- inside the core library rather than in a tactic. Hand-rolled removal keeps the budget.)
/-- Remove the first occurrence. Choice-free twin of `List.erase`. -/
def listRemove {α : Type} [DecidableEq α] : List α → α → List α
  | [], _ => []
  | b :: l, a => if b = a then l else b :: listRemove l a

theorem listRemove_length {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → (listRemove l a).length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons b l ih =>
      intro a ha
      by_cases h : b = a
      · show (if b = a then l else b :: listRemove l a).length + 1 = _
        rw [if_pos h]
        rfl
      · show (if b = a then l else b :: listRemove l a).length + 1 = _
        rw [if_neg h]
        have hal : a ∈ l := by
          rcases List.mem_cons.mp ha with he | hm
          · exact absurd he.symm h
          · exact hm
        have := ih a hal
        show ((listRemove l a).length + 1) + 1 = l.length + 1
        omega

theorem listRemove_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a x : α), x ∈ l → x ≠ a → x ∈ listRemove l a := by
  intro l
  induction l with
  | nil => intro a x hx _; exact absurd hx List.not_mem_nil
  | cons b l ih =>
      intro a x hx hne
      by_cases h : b = a
      · show x ∈ if b = a then l else b :: listRemove l a
        rw [if_pos h]
        rcases List.mem_cons.mp hx with he | hm
        · exact absurd (he.trans h) hne
        · exact hm
      · show x ∈ if b = a then l else b :: listRemove l a
        rw [if_neg h]
        rcases List.mem_cons.mp hx with he | hm
        · rw [he]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (ih a x hm hne)

/-- Constructive pigeonhole: a duplicate-free list drawn from `L` is no longer than `L`. -/
theorem List.nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a, a ∈ xs → a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons x xs ih =>
      intro ys hnd hsub
      have hx : x ∈ ys := hsub x (List.mem_cons_self)
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hsub' : ∀ a, a ∈ xs → a ∈ listRemove ys x := by
        intro a ha
        have hne : a ≠ x := fun he => hxnot (he ▸ ha)
        exact listRemove_mem ys x a (hsub a (List.mem_cons_of_mem x ha)) hne
      have hlen := ih (listRemove ys x) hnd' hsub'
      have hrem := listRemove_length ys x hx
      show xs.length + 1 ≤ ys.length
      omega

/-- Insert without duplicating. -/
def scInsert (ts : List SCTerm) (u : SCTerm) : List SCTerm :=
  if u ∈ ts then ts else u :: ts

theorem scInsert_mem {ts : List SCTerm} {u v : SCTerm} :
    v ∈ scInsert ts u ↔ v = u ∨ v ∈ ts := by
  unfold scInsert
  by_cases h : u ∈ ts
  · rw [if_pos h]
    constructor
    · intro hv; exact Or.inr hv
    · rintro (rfl | hv)
      · exact h
      · exact hv
  · rw [if_neg h]
    exact List.mem_cons

theorem scInsert_nodup {ts : List SCTerm} {u : SCTerm} (h : ts.Nodup) :
    (scInsert ts u).Nodup := by
  unfold scInsert
  by_cases hm : u ∈ ts
  · rw [if_pos hm]; exact h
  · rw [if_neg hm]; exact List.nodup_cons.mpr ⟨hm, h⟩

theorem scInsert_sub {ts : List SCTerm} {u : SCTerm} : ∀ v ∈ ts, v ∈ scInsert ts u := by
  intro v hv
  exact scInsert_mem.mpr (Or.inr hv)

/-- One saturation round: fold all capped successors in. -/
def scRoundCapped (c : Nat) (ts : List SCTerm) : List SCTerm :=
  ((ts.flatMap scSucc).filter (fun u => u.leafCount ≤ c)).foldl scInsert ts

theorem scFoldInsert_base : ∀ (ns ts : List SCTerm) (v : SCTerm), v ∈ ts →
    v ∈ ns.foldl scInsert ts := by
  intro ns
  induction ns with
  | nil => intro ts v hv; exact hv
  | cons n ns ih =>
      intro ts v hv
      exact ih _ v (scInsert_sub v hv)

theorem scFoldInsert_mem : ∀ (ns ts : List SCTerm) (v : SCTerm),
    v ∈ ns.foldl scInsert ts ↔ v ∈ ts ∨ v ∈ ns := by
  intro ns
  induction ns with
  | nil =>
      intro ts v
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd h (List.not_mem_nil)
  | cons n ns ih =>
      intro ts v
      show v ∈ ns.foldl scInsert (scInsert ts n) ↔ _
      rw [ih]
      rw [scInsert_mem]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem n h)
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h

theorem scFoldInsert_nodup : ∀ (ns ts : List SCTerm), ts.Nodup →
    (ns.foldl scInsert ts).Nodup := by
  intro ns
  induction ns with
  | nil => intro ts h; exact h
  | cons n ns ih => intro ts h; exact ih _ (scInsert_nodup h)

/-- Membership in a saturation round: the old states plus every capped successor. -/
theorem scRoundCapped_mem {c : Nat} {ts : List SCTerm} {v : SCTerm} :
    v ∈ scRoundCapped c ts
      ↔ v ∈ ts ∨ (∃ w ∈ ts, SCStep w v ∧ v.leafCount ≤ c) := by
  unfold scRoundCapped
  rw [scFoldInsert_mem]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have h' := List.mem_filter.mp h
      obtain ⟨w, hw, hsucc⟩ := List.mem_flatMap.mp h'.1
      exact ⟨w, hw, scSucc_sound hsucc, by simpa using h'.2⟩
  · rintro (h | ⟨w, hw, hstep, hcap⟩)
    · exact Or.inl h
    · right
      refine List.mem_filter.mpr ⟨?_, by simpa⟩
      exact List.mem_flatMap.mpr ⟨w, hw, scSucc_complete hstep⟩

theorem scRoundCapped_nodup {c : Nat} {ts : List SCTerm} (h : ts.Nodup) :
    (scRoundCapped c ts).Nodup :=
  scFoldInsert_nodup _ _ h

theorem scRoundCapped_sub {c : Nat} {ts : List SCTerm} : ∀ v ∈ ts, v ∈ scRoundCapped c ts :=
  fun _ hv => scRoundCapped_mem.mpr (Or.inl hv)

/-- The capped reachability engine: `n` saturation rounds from `t`. -/
def scReachCapped (c : Nat) (t : SCTerm) : Nat → List SCTerm
  | 0 => [t]
  | n + 1 => scRoundCapped c (scReachCapped c t n)

theorem scReachCapped_nodup (c : Nat) (t : SCTerm) : ∀ n, (scReachCapped c t n).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n + 1 => scRoundCapped_nodup (scReachCapped_nodup c t n)

theorem scReachCapped_mono {c : Nat} {t : SCTerm} {n : Nat} :
    ∀ v ∈ scReachCapped c t n, v ∈ scReachCapped c t (n + 1) :=
  fun v hv => scRoundCapped_sub v hv

/-- Soundness: everything the engine finds is genuinely reachable. -/
theorem scReachCapped_sound {c : Nat} {t : SCTerm} :
    ∀ {n : Nat} {v : SCTerm}, v ∈ scReachCapped c t n → RS.SC.Steps t v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have : v = t := by
        rcases List.mem_cons.mp hv with h | h
        · exact h
        · exact absurd h (List.not_mem_nil)
      rw [this]
      exact @RS.Steps.refl RS.SC t
  | succ n ih =>
      intro v hv
      rcases scRoundCapped_mem.mp hv with h | ⟨w, hw, hstep, _⟩
      · exact ih h
      · exact RS.Steps.trans (ih hw) (RS.Steps.tail hstep (@RS.Steps.refl RS.SC v))

/-- Completeness: a capped path from anything the engine has found lands in the engine's
cone at some fuel. -/
theorem scReachCapped_complete {c : Nat} {t : SCTerm} :
    ∀ {v u : SCTerm}, RS.StepsLe RS.SC SCTerm.leafCount c v u →
    ∀ n, v ∈ scReachCapped c t n → ∃ m, u ∈ scReachCapped c t m := by
  intro v u h
  refine h.rec (motive := fun (v u : SCTerm) _ =>
      ∀ n, v ∈ scReachCapped c t n → ∃ m, u ∈ scReachCapped c t m) ?_ ?_
  · intro a _ n hn
    exact ⟨n, hn⟩
  · intro a b d s _ rest ih n hn
    refine ih (n + 1) ?_
    exact scRoundCapped_mem.mpr
      (Or.inr ⟨a, hn, s, RS.StepsLe.head_le rest⟩)

/-- Every capped path from `t` is seen by the engine at some fuel. -/
theorem scReachCapped_complete_start {c : Nat} {t u : SCTerm}
    (h : RS.StepsLe RS.SC SCTerm.leafCount c t u) :
    ∃ m, u ∈ scReachCapped c t m :=
  scReachCapped_complete h 0 List.mem_cons_self

-- ## Stage 134: the backbone — a computable intermediate bound implies decidability
-- The frontier question becomes a THEOREM about itself: if some function of the endpoint
-- sizes bounds the intermediates of witnessing paths, then `{S,C}` reachability is decidable
-- outright. Enumerate the capped universe (mirroring the Census enumerator's budget pattern),
-- saturate the capped engine inside it by pigeonhole, and decide by list membership.

/-- All `{S,C}` terms with exactly `n` leaves, given budget `d ≥ n` (the budget makes the
recursion structural, exactly as in the Census `enum`). -/
def scEnum : Nat → Nat → List SCTerm
  | _, 0 => []
  | _, 1 => [.S, .C]
  | 0, _ => []
  | d + 1, n + 2 =>
    (List.range (n + 1)).flatMap fun i =>
      (scEnum d (i + 1)).flatMap fun l =>
        (scEnum d (n + 1 - i)).map fun r => SCTerm.app l r

theorem scEnum_succ (d n : Nat) :
    scEnum (d + 1) (n + 2) =
      (List.range (n + 1)).flatMap fun i =>
        (scEnum d (i + 1)).flatMap fun l =>
          (scEnum d (n + 1 - i)).map fun r => SCTerm.app l r := rfl

theorem scEnum_complete : ∀ (t : SCTerm) (d : Nat), t.leafCount ≤ d →
    t ∈ scEnum d t.leafCount := by
  intro t
  induction t with
  | S =>
      intro d hd
      have hd1 : 1 ≤ d := hd
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      show SCTerm.S ∈ [SCTerm.S, SCTerm.C]
      exact List.mem_cons_self
  | C =>
      intro d hd
      have hd1 : 1 ≤ d := hd
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      show SCTerm.C ∈ [SCTerm.S, SCTerm.C]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  | app l r ihl ihr =>
      intro d hd
      have hl1 := scLeaf_pos l
      have hr1 := scLeaf_pos r
      have hsum : (SCTerm.app l r).leafCount = l.leafCount + r.leafCount := rfl
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 :=
        ⟨d - 1, (Nat.succ_pred_eq_of_pos (by rw [hsum] at hd; omega)).symm⟩
      obtain ⟨m, hm⟩ : ∃ m, l.leafCount + r.leafCount = m + 2 :=
        ⟨l.leafCount + r.leafCount - 2, by omega⟩
      rw [hsum, hm, scEnum_succ]
      refine List.mem_flatMap.mpr ⟨l.leafCount - 1, List.mem_range.mpr ?_, ?_⟩
      · omega
      refine List.mem_flatMap.mpr ⟨l, ?_, ?_⟩
      · have h1 : l.leafCount - 1 + 1 = l.leafCount := by omega
        rw [h1]
        exact ihl d' (by rw [hsum] at hd; omega)
      refine List.mem_map.mpr ⟨r, ?_, rfl⟩
      · have h2 : m + 1 - (l.leafCount - 1) = r.leafCount := by omega
        rw [h2]
        exact ihr d' (by rw [hsum] at hd; omega)

/-- The capped universe: every term with at most `c` leaves. -/
def scEnumLe (c : Nat) : List SCTerm :=
  (List.range c).flatMap fun n => scEnum c (n + 1)

theorem scEnumLe_complete {c : Nat} {t : SCTerm} (h : t.leafCount ≤ c) :
    t ∈ scEnumLe c := by
  have h1 := scLeaf_pos t
  refine List.mem_flatMap.mpr ⟨t.leafCount - 1, List.mem_range.mpr (by omega), ?_⟩
  have h2 : t.leafCount - 1 + 1 = t.leafCount := by omega
  rw [h2]
  exact scEnum_complete t c h

/-- Everything the engine holds is capped (given a capped start). -/
theorem scReachCapped_capped {c : Nat} {t : SCTerm} (ht : t.leafCount ≤ c) :
    ∀ {n : Nat} {v : SCTerm}, v ∈ scReachCapped c t n → v.leafCount ≤ c := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have hvt : v = t := by
        rcases List.mem_cons.mp hv with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      rw [hvt]
      exact ht
  | succ n ih =>
      intro v hv
      rcases scRoundCapped_mem.mp hv with h | ⟨_, _, _, hcap⟩
      · exact ih h
      · exact hcap

/-- Append a step at the end of a bounded path. -/
theorem RS.StepsLe.snoc {A : RS} {size : A.Carrier → Nat} {c : Nat} {a b d : A.Carrier}
    (h : RS.StepsLe A size c a b) (s : A.step b d) (hd : size d ≤ c) :
    RS.StepsLe A size c a d := by
  induction h with
  | refl _ ha => exact RS.StepsLe.tail s ha (RS.StepsLe.refl _ hd)
  | tail s' ha _ ih => exact RS.StepsLe.tail s' ha (ih s)

/-- Bounded soundness: the engine's members are reached by capped paths. -/
theorem scReachCapped_soundLe {c : Nat} {t : SCTerm} (ht : t.leafCount ≤ c) :
    ∀ {n : Nat} {v : SCTerm}, v ∈ scReachCapped c t n →
    RS.StepsLe RS.SC SCTerm.leafCount c t v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have hvt : v = t := by
        rcases List.mem_cons.mp hv with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      rw [hvt]
      exact RS.StepsLe.refl (A := RS.SC) (size := SCTerm.leafCount) (c := c) t ht
  | succ n ih =>
      intro v hv
      rcases scRoundCapped_mem.mp hv with h | ⟨w, hw, hstep, hcap⟩
      · exact ih h
      · exact RS.StepsLe.snoc (ih hw) hstep hcap

theorem scReachCapped_mono_add {c : Nat} {t : SCTerm} (a m : Nat) :
    ∀ v ∈ scReachCapped c t a, v ∈ scReachCapped c t (a + m) := by
  induction m with
  | zero => intro v hv; exact hv
  | succ m ih => intro v hv; exact scReachCapped_mono v (ih v hv)

theorem scReachCapped_mono_le {c : Nat} {t : SCTerm} {a b : Nat} (hab : a ≤ b) :
    ∀ v ∈ scReachCapped c t a, v ∈ scReachCapped c t b := by
  intro v hv
  have h := scReachCapped_mono_add (c := c) (t := t) a (b - a) v hv
  rw [Nat.add_sub_cancel' hab] at h
  exact h

/-- If a round adds nothing by count, it added nothing by membership. -/
theorem scReachCapped_stable_step {c : Nat} {t : SCTerm} {n : Nat}
    (h : (scReachCapped c t (n + 1)).length ≤ (scReachCapped c t n).length) :
    ∀ v ∈ scReachCapped c t (n + 1), v ∈ scReachCapped c t n := by
  intro v hv
  by_cases hin : v ∈ scReachCapped c t n
  · exact hin
  · exfalso
    have hnd : (v :: scReachCapped c t n).Nodup :=
      List.nodup_cons.mpr ⟨hin, scReachCapped_nodup c t n⟩
    have hsub : ∀ a, a ∈ v :: scReachCapped c t n → a ∈ scReachCapped c t (n + 1) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact hv
      · exact scReachCapped_mono a h'
    have hle := List.nodup_length_le _ _ hnd hsub
    have hlen : (v :: scReachCapped c t n).length = (scReachCapped c t n).length + 1 := rfl
    omega

/-- Stability propagates: once a round is stable, every later fuel stays inside it. -/
theorem scReachCapped_stable_forever {c : Nat} {t : SCTerm} {n : Nat}
    (h : ∀ v ∈ scReachCapped c t (n + 1), v ∈ scReachCapped c t n) :
    ∀ m v, v ∈ scReachCapped c t (n + m) → v ∈ scReachCapped c t n := by
  intro m
  induction m with
  | zero => intro v hv; exact hv
  | succ m ih =>
      intro v hv
      rcases scRoundCapped_mem.mp hv with h' | ⟨w, hw, hstep, hcap⟩
      · exact ih v h'
      · have hw' := ih w hw
        exact h v (scRoundCapped_mem.mpr (Or.inr ⟨w, hw', hstep, hcap⟩))

/-- A stable round exists within the pigeonhole budget. -/
theorem scReachCapped_exists_stable {c : Nat} {t : SCTerm} (ht : t.leafCount ≤ c) :
    ∃ k, k ≤ (scEnumLe c).length ∧
      ∀ v ∈ scReachCapped c t (k + 1), v ∈ scReachCapped c t k := by
  have hbound : ∀ n, (scReachCapped c t n).length ≤ (scEnumLe c).length := by
    intro n
    exact List.nodup_length_le _ _ (scReachCapped_nodup c t n)
      (fun a ha => scEnumLe_complete (scReachCapped_capped ht ha))
  have key : ∀ (b j : Nat), (scEnumLe c).length ≤ (scReachCapped c t j).length + b →
      ∃ k, j ≤ k ∧ k ≤ j + b ∧
        (scReachCapped c t (k + 1)).length ≤ (scReachCapped c t k).length := by
    intro b
    induction b with
    | zero =>
        intro j hj
        refine ⟨j, Nat.le_refl _, by omega, ?_⟩
        have := hbound (j + 1)
        omega
    | succ b ih =>
        intro j hj
        by_cases hstep : (scReachCapped c t (j + 1)).length ≤ (scReachCapped c t j).length
        · exact ⟨j, Nat.le_refl _, by omega, hstep⟩
        · obtain ⟨k, hk1, hk2, hk3⟩ := ih (j + 1) (by omega)
          exact ⟨k, by omega, by omega, hk3⟩
  obtain ⟨k, _, hk2, hk3⟩ := key (scEnumLe c).length 0 (by omega)
  exact ⟨k, by omega, scReachCapped_stable_step hk3⟩

/-- **Saturation**: fuel `|scEnumLe c|` sees everything any fuel ever sees. -/
theorem scReachCapped_saturates {c : Nat} {t : SCTerm} (ht : t.leafCount ≤ c) :
    ∀ n v, v ∈ scReachCapped c t n → v ∈ scReachCapped c t (scEnumLe c).length := by
  obtain ⟨k, hkle, hstable⟩ := scReachCapped_exists_stable ht
  intro n v hv
  by_cases hn : n ≤ k
  · exact scReachCapped_mono_le (Nat.le_trans hn hkle) v hv
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    exact scReachCapped_mono_le hkle v (scReachCapped_stable_forever hstable m v hv)

/-- Capped reachability is decidable outright. -/
def scStepsLe_decidable (c : Nat) (t u : SCTerm) (ht : t.leafCount ≤ c) :
    Decidable (RS.StepsLe RS.SC SCTerm.leafCount c t u) :=
  decidable_of_iff (u ∈ scReachCapped c t (scEnumLe c).length) (by
    constructor
    · intro h
      exact scReachCapped_soundLe ht h
    · intro h
      obtain ⟨m, hm⟩ := scReachCapped_complete_start h
      exact scReachCapped_saturates ht m u hm)

/-- **THE BACKBONE**: a computable intermediate bound implies `{S,C}` reachability is
decidable. The frontier question — does such an `f` exist? — is now exactly the distance
between this theorem and undecidability. -/
def sc_decidable_of_bound (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    ∀ t u : SCTerm, Decidable (RS.SC.Steps t u) := fun t u =>
  have ht : t.leafCount ≤ max (f t.leafCount u.leafCount) t.leafCount :=
    Nat.le_max_right _ _
  decidable_of_iff
    (u ∈ scReachCapped (max (f t.leafCount u.leafCount) t.leafCount) t
      (scEnumLe (max (f t.leafCount u.leafCount) t.leafCount)).length) (by
    constructor
    · intro h
      exact RS.StepsLe.toSteps (scReachCapped_soundLe ht h)
    · intro h
      have h1 : RS.StepsLe RS.SC SCTerm.leafCount
          (max (f t.leafCount u.leafCount) t.leafCount) t u :=
        RS.StepsLe.weaken (Nat.le_max_left _ _) (hf t u h)
      obtain ⟨m, hm⟩ := scReachCapped_complete_start h1
      exact scReachCapped_saturates ht m u hm)

-- ## Stage 135: the glider — deterministic unbounded growth from eight leaves
-- Probing the convergence of the two threads (hosting ↔ decidability): forced-march depth —
-- the longest run of unique successors — EXPLODES with size (0, 1, 2, 4, 12, 60+ for sizes
-- 3–8), and the size-8 champion `S (S S S) S (C (S S))` marches deterministically without end
-- (1500 steps traced, no branch ever, linear growth ≈ +5 leaves per 3 steps). The mechanism
-- is a three-fire self-similar loop: with `p = S (C (S S))`, the core `p p p` fires
-- S-C-S back into `S p (p p p)` — itself under a wrapper. Formalized: the glider family and
-- UNBOUNDED GROWTH from a fixed eight-leaf term. The reachable set of an 8-leaf `{S,C}` term
-- can be infinite — the capped engine (Stage 133) is not an optimization but a necessity.

/-- The glider's pump: `S (C (S S))`. -/
def scP : SCTerm := .app .S (.app .C (.app .S .S))

/-- The self-reproducing core: `p p p`. -/
def scCore : SCTerm := .app (.app scP scP) scP

/-- The eight-leaf seed: `S (S S S) S (C (S S))`. -/
def scGliderSeed : SCTerm :=
  .app (.app (.app .S (.app (.app .S .S) .S)) .S) (.app .C (.app .S .S))

/-- The glider at time `k`: the core under `k` wrappers. -/
def scGlide : Nat → SCTerm
  | 0 => scCore
  | k + 1 => .app (.app .S scP) (scGlide k)

#guard scGliderSeed.leafCount = 8
#guard scP.leafCount = 4
#guard scCore.leafCount = 12

/-- The three-fire loop: the core reproduces itself under a wrapper. -/
theorem scCore_pump : RS.SC.Steps scCore (.app (.app .S scP) scCore) :=
  RS.Steps.tail (SCStep.S_red (.app .C (.app .S .S)) scP scP)
    (RS.Steps.tail (SCStep.C_red (.app .S .S) scP (.app scP scP))
      (RS.Steps.tail (SCStep.S_red .S (.app scP scP) scP)
        (RS.Steps.refl _)))

/-- The seed reaches the core in two fires. -/
theorem scGliderSeed_core : RS.SC.Steps scGliderSeed scCore :=
  RS.Steps.tail (SCStep.S_red (.app (.app .S .S) .S) .S (.app .C (.app .S .S)))
    (RS.Steps.tail (SCStep.appL (SCStep.S_red .S .S (.app .C (.app .S .S))))
      (RS.Steps.refl _))

theorem scGlide_step : ∀ k, RS.SC.Steps (scGlide k) (scGlide (k + 1))
  | 0 => scCore_pump
  | k + 1 => scSteps_appR (.app .S scP) (scGlide_step k)

theorem scGlide_reach : ∀ k, RS.SC.Steps scCore (scGlide k)
  | 0 => RS.Steps.refl _
  | k + 1 => RS.Steps.trans (scGlide_reach k) (scGlide_step k)

theorem scGlide_leafCount : ∀ k, (scGlide k).leafCount = 12 + 5 * k
  | 0 => rfl
  | k + 1 => by
      show (1 + scP.leafCount) + (scGlide k).leafCount = 12 + 5 * (k + 1)
      rw [scGlide_leafCount k]
      show (1 + 4) + (12 + 5 * k) = 12 + 5 * (k + 1)
      omega

/-- **The glider**: a fixed eight-leaf `{S,C}` term reaches terms of every size — its
reachable set is infinite, deterministically pumped, and never returns. Non-cyclic
divergence at eight leaves. -/
theorem sc_glider : ∀ n, ∃ u, RS.SC.Steps scGliderSeed u ∧ n ≤ u.leafCount := by
  intro n
  refine ⟨scGlide n, RS.Steps.trans scGliderSeed_core (scGlide_reach n), ?_⟩
  rw [scGlide_leafCount n]
  omega

-- ## Stage 136: glider determinism — the seed has no normal form
-- The 1500-step trace becomes a theorem. The glider's trajectory is exactly five shapes —
-- the seed, one intermediate, and the three phases under any number of wrappers — and each
-- has EXACTLY ONE successor (`scSucc` computes to a singleton, parametrically in the wrapper
-- count). So reduction from the seed is deterministic, the trajectory never ends, and the
-- seed has NO NORMAL FORM — the first machine-checked normal-form-free `{S,C}` term (cycles
-- alone never certify this: a cyclic term may still normalize down another path).

/-- `k` wrappers around a payload. -/
def scWrapN : Nat → SCTerm → SCTerm
  | 0, X => X
  | k + 1, X => .app (.app .S scP) (scWrapN k X)

/-- Phase two: `C (S S) p (p p)`. -/
def scC1 : SCTerm := .app (.app (.app .C (.app .S .S)) scP) (.app scP scP)

/-- Phase three: `S S (p p) p`. -/
def scC2 : SCTerm := .app (.app (.app .S .S) (.app scP scP)) scP

/-- The seed's first reduct: `S S S (C (S S)) (S (C (S S)))`. -/
def scT1 : SCTerm :=
  .app (.app (.app (.app .S .S) .S) (.app .C (.app .S .S))) (.app .S (.app .C (.app .S .S)))

#guard scSucc scGliderSeed = [scT1]
#guard scSucc scT1 = [scCore]
#guard scSucc scCore = [scC1]
#guard scSucc scC1 = [scC2]
#guard scSucc scC2 = [scWrapN 1 scCore]

/-- A wrapper is inert: successors of a wrapped term are the wrapped successors. -/
theorem scSucc_wrap (X : SCTerm) :
    scSucc (.app (.app .S scP) X) = (scSucc X).map (fun x' => .app (.app .S scP) x') := by
  show scSuccRoot (.app (.app .S scP) X)
      ++ ((scSucc (.app .S scP)).map (fun f' => .app f' X)
      ++ (scSucc X).map (fun x' => .app (.app .S scP) x')) = _
  rw [show scSuccRoot (.app (.app .S scP) X) = [] from rfl,
      show scSucc (.app .S scP) = [] from rfl]
  simp

/-- Singleton successors survive wrapping. -/
theorem scSucc_wrapN {X Y : SCTerm} (h : scSucc X = [Y]) :
    ∀ k, scSucc (scWrapN k X) = [scWrapN k Y]
  | 0 => h
  | k + 1 => by
      show scSucc (.app (.app .S scP) (scWrapN k X)) = _
      rw [scSucc_wrap, scSucc_wrapN h k]
      rfl

/-- The glider's complete trajectory. -/
def GliderTraj (u : SCTerm) : Prop :=
  u = scGliderSeed ∨ u = scT1
  ∨ ∃ k, u = scWrapN k scCore ∨ u = scWrapN k scC1 ∨ u = scWrapN k scC2

/-- Every trajectory member has exactly the successor list `[next]` for its known next. -/
theorem gliderTraj_succ {u : SCTerm} (h : GliderTraj u) :
    ∃ v, scSucc u = [v] ∧ GliderTraj v := by
  rcases h with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
  · exact ⟨scT1, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨scCore, rfl, Or.inr (Or.inr ⟨0, Or.inl rfl⟩)⟩
  · exact ⟨scWrapN k scC1, scSucc_wrapN rfl k, Or.inr (Or.inr ⟨k, Or.inr (Or.inl rfl)⟩)⟩
  · exact ⟨scWrapN k scC2, scSucc_wrapN rfl k, Or.inr (Or.inr ⟨k, Or.inr (Or.inr rfl)⟩)⟩
  · refine ⟨scWrapN (k + 1) scCore, ?_, Or.inr (Or.inr ⟨k + 1, Or.inl rfl⟩)⟩
    have h1 : scSucc scC2 = [scWrapN 1 scCore] := rfl
    have h2 := scSucc_wrapN h1 k
    rw [h2]
    show [scWrapN k (.app (.app .S scP) scCore)] = _
    have : ∀ j, scWrapN j (.app (.app .S scP) scCore) = scWrapN (j + 1) scCore := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
          show SCTerm.app (.app .S scP) (scWrapN j (.app (.app .S scP) scCore))
            = SCTerm.app (.app .S scP) (scWrapN (j + 1) scCore)
          rw [ih]
    rw [this k]

/-- Reachability stays on the trajectory. -/
theorem gliderTraj_reach : ∀ {u : SCTerm}, RS.SC.Steps scGliderSeed u → GliderTraj u := by
  intro u h
  refine h.rec (motive := fun (a b : SCTerm) _ => GliderTraj a → GliderTraj b) ?_ ?_ (Or.inl rfl)
  · intro a ha
    exact ha
  · intro a b c s _ ih ha
    obtain ⟨v, hv, htv⟩ := gliderTraj_succ ha
    have hb := scSucc_complete s
    rw [hv] at hb
    have : b = v := by
      rcases List.mem_cons.mp hb with h' | h'
      · exact h'
      · exact absurd h' List.not_mem_nil
    exact ih (this ▸ htv)

/-- **Determinism**: every reduct of the glider seed has exactly one successor. -/
theorem scGlider_deterministic {u v w : SCTerm} (h : RS.SC.Steps scGliderSeed u)
    (h1 : SCStep u v) (h2 : SCStep u w) : v = w := by
  obtain ⟨n, hn, _⟩ := gliderTraj_succ (gliderTraj_reach h)
  have hv := scSucc_complete h1
  have hw := scSucc_complete h2
  rw [hn] at hv hw
  have ev : v = n := by
    rcases List.mem_cons.mp hv with h' | h'
    · exact h'
    · exact absurd h' List.not_mem_nil
  have ew : w = n := by
    rcases List.mem_cons.mp hw with h' | h'
    · exact h'
    · exact absurd h' List.not_mem_nil
  rw [ev, ew]

/-- **The glider seed has NO NORMAL FORM** — the march never ends, and determinism leaves no
side exit. First machine-checked normal-form-free term in `{S,C}`. -/
theorem scGlider_no_normal_form : ¬ RS.SC.Normalizes scGliderSeed := by
  rintro ⟨b, hsteps, hnf⟩
  obtain ⟨v, hv, _⟩ := gliderTraj_succ (gliderTraj_reach hsteps)
  exact hnf ⟨v, scSucc_sound (by rw [hv]; exact List.mem_cons_self)⟩

-- ## Stage 137: fixpoint detection — unreachability certificates by computation
-- The control probe found FUELED mountains (verified by exhaustive BFS with the unique-NF
-- sanity check that also caught a buggy first probe): machines `M` where `M (CC-tower k)`
-- strongly normalizes to a small fixed form while its reachable space peaks linearly in `k`
-- (star: `S (C (S C S)) S` — sizes 10..16, peaks 34..118, NFs 5..7). To make such facts
-- machine-checkable one at a time, the engine gains DETECTION: if one saturation round adds
-- nothing (a decidable check), the engine's cone is complete, and non-membership becomes a
-- full unreachability certificate. Demonstrated by re-certifying the minimal mountain through
-- the engine alone.

/-- Detected fixpoint: one stable round certifies the cone is complete. -/
theorem scReachCapped_detect {c : Nat} {t : SCTerm} {n : Nat}
    (h : ∀ v ∈ scReachCapped c t (n + 1), v ∈ scReachCapped c t n)
    {u : SCTerm} (hu : RS.StepsLe RS.SC SCTerm.leafCount c t u) :
    u ∈ scReachCapped c t n := by
  obtain ⟨m, hm⟩ := scReachCapped_complete_start hu
  by_cases hmn : m ≤ n
  · exact scReachCapped_mono_le hmn u hm
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
    exact scReachCapped_stable_forever h j u hm

/-- The certificate: a stable round plus non-membership excludes every capped path. Both
hypotheses are decidable — `#guard`/`decide` can discharge them for concrete instances. -/
theorem scReachCapped_excludes {c : Nat} {t u : SCTerm} {n : Nat}
    (h : ∀ v ∈ scReachCapped c t (n + 1), v ∈ scReachCapped c t n)
    (hu : u ∉ scReachCapped c t n) :
    ¬ RS.StepsLe RS.SC SCTerm.leafCount c t u :=
  fun hle => hu (scReachCapped_detect h hle)

/-- The minimal mountain, re-certified through the engine alone: no path from `scMtT` to
`scMtU` stays within six leaves — by running the capped engine to its (immediately detected)
fixpoint and checking membership. -/
theorem scMt_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 6 scMtT scMtU :=
  scReachCapped_excludes (n := 0) (by decide) (by decide)

-- ## Stage 139: the converse — decidability implies a computable bound
-- The frontier becomes an EQUIVALENCE. Stage 134 proved bound ⟹ decidable; here the converse:
-- from a decision procedure, a bounding function is assembled — decide each same-size pair,
-- and for the reachable ones search upward for a cap that admits a bounded path (the search
-- terminates because every path is bounded by something, Stage 132's `exists_le`; the searcher
-- is a hand-rolled choice-free `find` — core has no `Nat.find`, and `Acc.rec` eliminates into
-- data without choice). So: `{S,C}` reachability is decidable IFF a computable intermediate
-- bound exists. The open frontier question is now a single well-posed sentence.

/-- The ascent relation for least-witness search. -/
private def scLbp (p : Nat → Prop) (m n : Nat) : Prop :=
  m = n + 1 ∧ ∀ k, k ≤ n → ¬ p k

private theorem scLbp_acc (p : Nat → Prop) (H : ∃ n, p n) : ∀ m, Acc (scLbp p) m := by
  obtain ⟨n, hn⟩ := H
  have key : ∀ j m, n ≤ m + j → Acc (scLbp p) m := by
    intro j
    induction j with
    | zero =>
        intro m hm
        refine Acc.intro m ?_
        intro y hy
        exact absurd hn (hy.2 n (by omega))
    | succ j ih =>
        intro m _
        refine Acc.intro m ?_
        intro y hy
        by_cases hnm : n ≤ m
        · exact absurd hn (hy.2 n hnm)
        · rw [hy.1]
          exact ih (m + 1) (by omega)
  intro m
  by_cases h : n ≤ m
  · exact key 0 m (by omega)
  · exact key (n - m) m (by omega)

/-- Choice-free witness search for decidable predicates: `Acc.rec` eliminates into data. -/
private def scFind (p : Nat → Prop) [DecidablePred p] (H : ∃ n, p n) : {n // p n} :=
  (WellFounded.fix (C := fun m => (∀ k, k < m → ¬ p k) → {n // p n})
    ⟨scLbp_acc p H⟩
    (fun m ih hbelow =>
      if h : p m then ⟨m, h⟩
      else
        have hall : ∀ k, k ≤ m → ¬ p k := by
          intro k hk
          by_cases h' : k < m
          · exact hbelow k h'
          · have hkm : k = m := by omega
            rw [hkm]
            exact h
        ih (m + 1) ⟨rfl, hall⟩ (fun k hk => hall k (by omega)))
    0) (fun k hk => absurd hk (Nat.not_lt_zero k))

instance scStepsLeDecPred (t u : SCTerm) :
    DecidablePred (fun c => RS.StepsLe RS.SC SCTerm.leafCount c t u) := fun c =>
  if h : t.leafCount ≤ c then scStepsLe_decidable c t u h
  else isFalse (fun hle => h (RS.StepsLe.head_le hle))

/-- Some cap admitting a bounded path, computed. -/
private def scAnyCap (t u : SCTerm)
    (H : ∃ c, RS.StepsLe RS.SC SCTerm.leafCount c t u) :
    {c // RS.StepsLe RS.SC SCTerm.leafCount c t u} :=
  scFind _ H

private theorem le_foldr_max : ∀ (l : List Nat) {x : Nat}, x ∈ l → x ≤ l.foldr max 0 := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
      intro x hx
      show x ≤ max a (l.foldr max 0)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

/-- The bounding function assembled from a decision procedure. -/
def scBoundFn (hdec : ∀ t u : SCTerm, Decidable (RS.SC.Steps t u)) (n m : Nat) : Nat :=
  ((scEnum n n).flatMap fun t => (scEnum m m).flatMap fun u =>
    match hdec t u with
    | isTrue h => [(scAnyCap t u (RS.Steps.exists_le _ h)).1]
    | isFalse _ => []).foldr max 0

/-- **The converse backbone**: decidability yields a computable intermediate bound. -/
theorem sc_bound_of_decidable (hdec : ∀ t u : SCTerm, Decidable (RS.SC.Steps t u)) :
    ∃ f : Nat → Nat → Nat, ∀ t u : SCTerm, RS.SC.Steps t u →
      RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u := by
  refine ⟨scBoundFn hdec, ?_⟩
  intro t u h
  refine RS.StepsLe.weaken ?_ (scAnyCap t u (RS.Steps.exists_le _ h)).2
  refine le_foldr_max _ ?_
  refine List.mem_flatMap.mpr ⟨t, scEnum_complete t t.leafCount (Nat.le_refl _), ?_⟩
  refine List.mem_flatMap.mpr ⟨u, scEnum_complete u u.leafCount (Nat.le_refl _), ?_⟩
  cases hdec t u with
  | isFalse h' => exact absurd h h'
  | isTrue h' => exact List.mem_cons_self

/-- **THE FRONTIER, WELL-POSED**: `{S,C}` reachability is decidable if and only if some
computable function of the endpoint sizes bounds the intermediates of witnessing paths. -/
theorem sc_decidable_iff_bound :
    Nonempty (∀ t u : SCTerm, Decidable (RS.SC.Steps t u))
    ↔ ∃ f : Nat → Nat → Nat, ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u := by
  constructor
  · rintro ⟨hdec⟩
    exact sc_bound_of_decidable hdec
  · rintro ⟨f, hf⟩
    exact ⟨sc_decidable_of_bound f hf⟩

-- ## Stage 140: the forced-march toolkit — mountains by chain, paths by list
-- A forced (unique-successor) prefix is shared by EVERY reduction path, so a mountain
-- certificate needs no state-space saturation: check the chain of `scSucc` singletons, check
-- the target is off the chain, and every capped path dies at the chain's peak. Dually, any
-- COMPUTED reduction becomes a `Steps` theorem by checking each step's membership in the
-- verified successor list. Both checks are decidable — mountains and reachability facts of
-- arbitrary concrete size are now one `decide` away, with cost linear in the path, not the
-- state space.

/-- A forced chain: from `t`, each listed term is THE unique successor of the last. -/
def SCForced : SCTerm → List SCTerm → Prop
  | _, [] => True
  | t, v :: rest => scSucc t = [v] ∧ SCForced v rest

/-- A checked chain: each listed term is A successor of the last (existence, not uniqueness). -/
def SCChained : SCTerm → List SCTerm → Prop
  | _, [] => True
  | t, v :: rest => v ∈ scSucc t ∧ SCChained v rest

instance instDecidableSCForced : ∀ (t : SCTerm) (l : List SCTerm), Decidable (SCForced t l)
  | _, [] => isTrue trivial
  | t, v :: rest =>
      have : Decidable (SCForced v rest) := instDecidableSCForced v rest
      inferInstanceAs (Decidable (scSucc t = [v] ∧ SCForced v rest))

instance instDecidableSCChained : ∀ (t : SCTerm) (l : List SCTerm), Decidable (SCChained t l)
  | _, [] => isTrue trivial
  | t, v :: rest =>
      have : Decidable (SCChained v rest) := instDecidableSCChained v rest
      inferInstanceAs (Decidable (v ∈ scSucc t ∧ SCChained v rest))

/-- A checked chain is a reduction: computed paths become `Steps` theorems. -/
theorem scChained_steps : ∀ (l : List SCTerm) (t u : SCTerm), SCChained t l →
    u ∈ t :: l → RS.SC.Steps t u := by
  intro l
  induction l with
  | nil =>
      intro t u _ hu
      have : u = t := by
        rcases List.mem_cons.mp hu with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      rw [this]
      exact @RS.Steps.refl RS.SC t
  | cons v rest ih =>
      intro t u hc hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact @RS.Steps.refl RS.SC u
      · exact RS.Steps.tail (scSucc_sound hc.1) (ih v u hc.2 hu')

/-- Generic inversion for bounded paths between distinct endpoints. -/
theorem RS.StepsLe.cases_ne {A : RS} {size : A.Carrier → Nat} {c : Nat} {a b : A.Carrier}
    (h : RS.StepsLe A size c a b) (hne : a ≠ b) :
    ∃ v, A.step a v ∧ RS.StepsLe A size c v b := by
  cases h with
  | refl _ _ => exact absurd rfl hne
  | tail s _ rest => exact ⟨_, s, rest⟩

/-- Every capped path to a point beyond a forced chain rides the whole chain: all chain
terms obey the cap. -/
theorem scForced_all_le {c : Nat} {u : SCTerm} : ∀ (l : List SCTerm) (t : SCTerm),
    SCForced t l → RS.StepsLe RS.SC SCTerm.leafCount c t u → u ∉ t :: l →
    ∀ x ∈ t :: l, x.leafCount ≤ c := by
  intro l
  induction l with
  | nil =>
      intro t hf h _ x hx
      have : x = t := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact h'
        · exact absurd h' List.not_mem_nil
      rw [this]
      exact RS.StepsLe.head_le h
  | cons v rest ih =>
      intro t hf h hu x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact RS.StepsLe.head_le h
      · have hne : t ≠ u := fun he => hu (he ▸ List.mem_cons_self)
        obtain ⟨b, s, rest'⟩ := RS.StepsLe.cases_ne h hne
        have hb := scSucc_complete s
        rw [hf.1] at hb
        have hbv : b = v := by
          rcases List.mem_cons.mp hb with h' | h'
          · exact h'
          · exact absurd h' List.not_mem_nil
        rw [hbv] at rest'
        exact ih v hf.2 rest' (fun hmem => hu (List.mem_cons_of_mem t hmem)) x hx'

/-- **The mountain maker**: a forced chain with a peak above the cap excludes every capped
path to any point beyond the chain. All hypotheses decide. -/
theorem scForced_mountain {c : Nat} {t u : SCTerm} (l : List SCTerm)
    (hf : SCForced t l) (hpeak : ∃ x ∈ t :: l, c < x.leafCount) (hu : u ∉ t :: l) :
    ¬ RS.StepsLe RS.SC SCTerm.leafCount c t u := by
  intro h
  obtain ⟨x, hx, hcx⟩ := hpeak
  exact absurd (scForced_all_le l t hf h hu x hx) (by omega)

/-- The forced march, computed: follow unique successors for `n` steps (stop at any branch). -/
def scForcedMarch : SCTerm → Nat → List SCTerm
  | _, 0 => []
  | t, n + 1 =>
      match scSucc t with
      | [v] => v :: scForcedMarch v n
      | _ => []

/-- The computed march is always a forced chain — no per-instance check needed. -/
theorem scForcedMarch_forced : ∀ (n : Nat) (t : SCTerm), SCForced t (scForcedMarch t n) := by
  intro n
  induction n with
  | zero => intro t; exact trivial
  | succ n ih =>
      intro t
      unfold scForcedMarch
      rcases h : scSucc t with _ | ⟨v, rest⟩
      · exact trivial
      · rcases rest with _ | ⟨w, rest₂⟩
        · exact ⟨h, ih v⟩
        · exact trivial

/-- An eight-leaf term with a 49-step forced prefix peaking at 44 leaves. -/
def scMt2T : SCTerm := .app (.app (.app (.app .S .S) .C) (.app .S (.app (.app .C .S) .S))) .C

/-- A 32-leaf term reachable seven steps past the branch point — off the forced prefix. -/
def scMt2U : SCTerm :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app .S .C) .S) (.app .C .C)) .C)
    (.app .C .C)) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C
    (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S
    (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C

/-- The full witnessing path: the forced march, then seven checked steps to the target. -/
def scMt2Path : List SCTerm :=
  scForcedMarch scMt2T 49 ++
  [.app (.app (.app (.app (.app .C (.app (.app (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)) .C) .C)) .C) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   .app (.app (.app (.app (.app (.app (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)) .C) .C) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   .app (.app (.app (.app (.app (.app (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C) .C) (.app .C .C)) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   .app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C) .C) .C) (.app .C .C)) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   .app (.app (.app (.app (.app (.app (.app (.app (.app .S (.app (.app .C .S) .S)) .C) .C) .C) (.app .C .C)) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   .app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C .S) .S) .C) (.app .C .C)) .C) (.app .C .C)) (.app .S (.app (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C))) .C))) .C) (.app .C (.app .S (.app (.app .C (.app (.app .C (.app .S (.app (.app .C .S) .S))) .C)) .C)))) .C,
   scMt2U]

#guard scMt2T.leafCount = 8
#guard scMt2U.leafCount = 32
#guard (scForcedMarch scMt2T 49).length = 49

/-- The crossing exists. -/
theorem scMt2_steps : RS.SC.Steps scMt2T scMt2U :=
  scChained_steps scMt2Path scMt2T scMt2U (by decide) (by decide)

/-- **The tall mountain**: no path from `scMt2T` (8 leaves) to `scMt2U` (32 leaves) stays
within 43 leaves — the forced prefix peaks at 44. Certified by the chain, not the state
space. -/
theorem scMt2_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 43 scMt2T scMt2U :=
  scForced_mountain (scForcedMarch scMt2T 49) (scForcedMarch_forced 49 scMt2T)
    (by decide) (by decide)

/-- **The floor theorems**: every valid bounding function clears the mountains. -/
theorem sc_bound_floor_6 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    7 ≤ f 6 6 := by
  by_cases h : 7 ≤ f 6 6
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 6 6) scMtT scMtU :=
      hf scMtT scMtU scMt_steps
    exact scMt_no_capped_path (RS.StepsLe.weaken (by omega) hs)

theorem sc_bound_floor_44 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    44 ≤ f 8 32 := by
  by_cases h : 44 ≤ f 8 32
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 8 32) scMt2T scMt2U :=
      hf scMt2T scMt2U scMt2_steps
    exact scMt2_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 141: the march hierarchy — the glider never stalls, and the floor thickens
-- Tying the toolkit to the glider: on the glider's trajectory the computed march never hits
-- a branch, so `scForcedMarch` yields chains of EVERY length — the forced-march "busy beaver"
-- at eight leaves is infinite. (Family search negative, recorded in the ledger: one-parameter
-- perturbations of the tall-mountain seed break forcing; unbounded-excess mountain FAMILIES
-- remain unfound.)

theorem scGliderTraj_march_length : ∀ (n : Nat) {t : SCTerm}, GliderTraj t →
    (scForcedMarch t n).length = n := by
  intro n
  induction n with
  | zero => intro t _; rfl
  | succ n ih =>
      intro t ht
      obtain ⟨v, hv, htv⟩ := gliderTraj_succ ht
      unfold scForcedMarch
      rw [hv]
      show (scForcedMarch v n).length + 1 = n + 1
      rw [ih htv]

/-- **The infinite march**: from the glider seed, the computed forced chain has every
length — deterministic computation without end, measured by the toolkit. -/
theorem scGlider_march_unbounded (n : Nat) :
    (scForcedMarch scGliderSeed n).length = n :=
  scGliderTraj_march_length n (Or.inl rfl)

-- ## Stage 142 (witness): the steep mountain — excess fifteen in thirteen forced steps
-- From the exhaustive n=9 census (13,721 forced-prefix mountains): the most compact steep
-- specimen. Nine leaves, thirteen forced steps to a 25-leaf peak, branching to a ten-leaf
-- target ten checked steps later.

/-- Nine leaves: `S S C (S (S C (C C))) C`. -/
def scMt3T : SCTerm := .app (.app (.app (.app .S .S) .C) (.app .S (.app (.app .S .C) (.app .C .C)))) .C

/-- Ten leaves, reached past the 25-leaf peak. -/
def scMt3U : SCTerm := .app (.app (.app .C (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C) .C

def scMt3Path : List SCTerm :=
  scForcedMarch scMt3T 13 ++
  [.app (.app (.app (.app (.app .C .C) (.app (.app .C .C) .C)) (.app (.app (.app .C .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C)) .C) (.app (.app .C .C) .C),
   .app (.app (.app (.app .C (.app (.app (.app .C .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C)) (.app (.app .C .C) .C)) .C) (.app (.app .C .C) .C),
   .app (.app (.app (.app (.app (.app .C .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C) .C) (.app (.app .C .C) .C)) (.app (.app .C .C) .C),
   .app (.app (.app (.app (.app .C .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C) (.app (.app .C .C) .C)) (.app (.app .C .C) .C),
   .app (.app (.app (.app .C .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) (.app (.app .C .C) .C)) (.app (.app .C .C) .C),
   .app (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) (.app (.app .C .C) .C),
   .app (.app (.app (.app .C .C) .C) (.app (.app .C .C) .C)) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C),
   .app (.app (.app .C (.app (.app .C .C) .C)) .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C),
   .app (.app (.app (.app .C .C) .C) (.app (.app .C (.app .S (.app (.app .S .C) (.app .C .C)))) .C)) .C,
   scMt3U]

#guard scMt3T.leafCount = 9
#guard scMt3U.leafCount = 10

theorem scMt3_steps : RS.SC.Steps scMt3T scMt3U :=
  scChained_steps scMt3Path scMt3T scMt3U (by decide) (by decide)

theorem scMt3_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 24 scMt3T scMt3U :=
  scForced_mountain (scForcedMarch scMt3T 13) (scForcedMarch_forced 13 scMt3T)
    (by decide) (by decide)

theorem sc_bound_floor_25 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    25 ≤ f 9 10 := by
  by_cases h : 25 ≤ f 9 10
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 9 10) scMt3T scMt3U :=
      hf scMt3T scMt3U scMt3_steps
    exact scMt3_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- Stage 164 certificates: the register demo's outcomes are normal, distinct, and each
-- still contains its register (see RungTermination's Stage 164 block).
#guard scSucc (.app (.app .S (.app .C .C)) (.app (.app .S .C) .S)) = []
#guard scSucc (.app (.app .C (.app .S (.app .C .C))) (.app .C .C)) = []
#guard ((.app (.app .S (.app .C .C)) (.app (.app .S .C) .S) : SCTerm)
    ≠ (.app (.app .C (.app .S (.app .C .C))) (.app .C .C)))

-- ## Stage 165: the latch — stash, consult, diverge, survive
-- The Stage-163 read-gadget design, found executing in the wild. The machine
-- `scLatch bit = S (C C) (C scDup) (S S bit) scDup`: its FIRST fire stashes a copy of the
-- register `S S bit` inside `(C scDup) reg`; at fire ten the working copy FIRES — the
-- consultation, exposing the bit — and the two runs diverge into DIFFERENT perpetual
-- five-beat pulses, each still carrying the stashed register as a standing subterm (checked
-- below with a decidable subterm test; the register shape `S S bit` is disjoint from all
-- machinery by construction — the third contamination lesson). A set-once LATCH with a
-- reusable source bit: `{S,C}`'s first pinned control primitive.

/-- Decidable subterm test. -/
def scHasSub (t sub : SCTerm) : Bool :=
  t == sub ||
    match t with
    | .app f x => scHasSub f sub || scHasSub x sub
    | _ => false

/-- The latch over a bit. -/
def scLatch (bit : SCTerm) : SCTerm :=
  .app (.app (.app (.app .S (.app .C .C)) (.app .C scDup)) (.app (.app .S .S) bit)) scDup

/-- The mode-C pulse basepoint. -/
def scModeC : SCTerm :=
  .app (.app (.app (.app (.app .C scDup) scDup) scDup) scDup) (.app (.app .S .S) .C)

/-- The mode-B pulse basepoint. -/
def scModeB : SCTerm :=
  .app (.app (.app (.app (.app (.app .C .C) scDup) scDup) scDup) scDup)
    (.app (.app .S .S) (.app .C .C))

#guard scHasSub scModeC (.app (.app .S .S) .C)
#guard scHasSub scModeB (.app (.app .S .S) (.app .C .C))
#guard ¬ scHasSub scDup (.app (.app .S .S) .C)
#guard ¬ scHasSub scDup (.app (.app .S .S) (.app .C .C))

/-- Bit `C` latches into mode C: sixteen fires (the stash is fire one; the consultation —
the register copy firing — is fire ten). -/
theorem scLatch_run_C : RS.SC.Steps (scLatch .C) scModeC :=
  (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app (.app .S .S) .C) (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) .C))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) .C)) (.app (.app .S .S) .C) (.app (.app .S (.app .C .C)) (.app .C .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) .C) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) .C) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (@RS.Steps.refl RS.SC scModeC)))))))))))))))))

/-- Mode C pulses with period five, carrying the register. -/
theorem scModeC_pulse : RS.SC.StepsN 5 scModeC scModeC :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (@RS.StepsN.refl RS.SC scModeC))))))

/-- Bit `C C` latches into mode B: sixteen fires, the same stash-consult skeleton, a
different perpetual pulse. -/
theorem scLatch_run_B : RS.SC.Steps (scLatch (.app .C .C)) scModeB :=
  (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app (.app .S .S) (.app .C .C)) (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) (.app .C .C)))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .C (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S .S) (.app .C .C))) (.app (.app .S .S) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S .S) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))
  (@RS.Steps.refl RS.SC scModeB)))))))))))))))))

/-- Mode B pulses with period five too — but through DIFFERENT states. -/
theorem scModeB_pulse : RS.SC.StepsN 5 scModeB scModeB :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .C .C)))))
  (@RS.StepsN.refl RS.SC scModeB))))))

-- ## Stage 166: the consultation loop — twelve reads, register alive
-- The reset exists, and it was never a separate mechanism: the machine `S C C` over a
-- register and one `scDup` consults the register TWELVE TIMES in its first 51 fires (bit
-- `C`; forced throughout — the certificates below replay the march in the kernel), with the
-- register present at every point. The consultation event is detected structurally: a step
-- rewriting `reg X` to `(S X) (bit X)` — the register firing, exposing its bit. Read in a
-- loop: C8's reset requirement, observed and build-enforced. (Bit `C C` consults fourteen
-- times in 132 leftmost steps — branching mid-run, so it is recorded by probe rather than
-- kernel replay.)

/-- One step is a consultation of the `S S bit` register: somewhere, `reg X ⟶ (S X) (bit X)`. -/
def scIsConsult (bit : SCTerm) : SCTerm → SCTerm → Bool
  | a, b =>
    (match a, b with
     | .app r x, _ =>
         r == .app (.app .S .S) bit && b == .app (.app .S x) (.app bit x)
     | _, _ => false)
    ||
    (match a, b with
     | .app f x, .app f' x' =>
         (x == x' && scIsConsult bit f f') || (f == f' && scIsConsult bit x x')
     | _, _ => false)

/-- Count consultations along a trace. -/
def scCountConsults (bit : SCTerm) : List SCTerm → Nat
  | a :: b :: rest =>
      (if scIsConsult bit a b then 1 else 0) + scCountConsults bit (b :: rest)
  | _ => 0

/-- The consultation loop machine. -/
def scConsultLoop (bit : SCTerm) : SCTerm :=
  .app (.app (.app (.app .S .C) .C) (.app (.app .S .S) bit)) scDup

-- The bit-C run: 52 forced fires, twelve consultations, register alive at the end.
#guard (scForcedMarch (scConsultLoop .C) 52).length = 52
#guard scCountConsults .C (scConsultLoop .C :: scForcedMarch (scConsultLoop .C) 52) = 12
#guard scHasSub ((scForcedMarch (scConsultLoop .C) 52).getLastD (scConsultLoop .C))
    (.app (.app .S .S) .C)

/-- Forced chains are checked chains. -/
theorem scForced_chained : ∀ (l : List SCTerm) (t : SCTerm),
    SCForced t l → SCChained t l := by
  intro l
  induction l with
  | nil => intro t _; exact trivial
  | cons v rest ih =>
      intro t hf
      exact ⟨by rw [hf.1]; exact List.mem_cons_self, ih v hf.2⟩

-- ## Stage 171: two clocks, by design — the composition's foundation stone
-- The lockstep law (Stage 162) binds deterministic single-spine marches; the composition
-- escapes it by ARCHITECTURE: configurations held as members of a pair-holder reduce
-- independently (congruence), so two word-registers tick on independent clocks and
-- reachability — which quantifies over all schedules — sees every combination of their
-- states. Pinned generically and instantiated: one register decrements while the other
-- holds, and vice versa; the four primitives now have a chassis to compose on.

/-- **Two clocks**: member-held configurations reduce independently under a pair-holder. -/
theorem sc_two_clocks {c₁ c₁' c₂ c₂' : SCTerm}
    (h₁ : RS.SC.Steps c₁ c₁') (h₂ : RS.SC.Steps c₂ c₂') :
    RS.SC.Steps (.app (.app .S c₁) c₂) (.app (.app .S c₁') c₂') :=
  scSteps_congApp (scSteps_congApp (@RS.Steps.refl RS.SC .S) h₁) h₂

/-- Register one decrements (one pop) while register two holds — and the mirror image.
The lockstep law is broken by design: independent word-registers exist. -/
theorem sc_independent_registers (c : Bool) (w : List Bool) :
    RS.SC.Steps
      (.app (.app .S (.app (.app (scWord scDup (c :: w)) scDup) scDup))
        (.app (.app (scWord scDup (c :: w)) scDup) scDup))
      (.app (.app .S (.app (.app (scWord scDup w) scDup) scDup))
        (.app (.app (scWord scDup (c :: w)) scDup) scDup))
    ∧
    RS.SC.Steps
      (.app (.app .S (.app (.app (scWord scDup (c :: w)) scDup) scDup))
        (.app (.app (scWord scDup (c :: w)) scDup) scDup))
      (.app (.app .S (.app (.app (scWord scDup (c :: w)) scDup) scDup))
        (.app (.app (scWord scDup w) scDup) scDup)) :=
  ⟨sc_two_clocks (scRun_step scDup c w) (@RS.Steps.refl RS.SC _),
   sc_two_clocks (@RS.Steps.refl RS.SC _) (scRun_step scDup c w)⟩

-- ## Stage 172: the coupled zero-test — the driver reads a word's value class
-- The coupling's kernel. Registers are INERT WORDS (`scWord S w` is normal — stable data),
-- and the zero-test bit is the word's own head shape: the bare marker `S` (empty word,
-- ZERO) versus the one-cell word `C C S` (NONZERO). One template — `reg reg (C C) S` with
-- `reg = S C word` — reads the class: the ZERO run normalizes in eight fires, the NONZERO
-- in eleven (its last fire member-internal), to DISTINCT normal forms each still carrying
-- its intact register. The driver has consulted the register's VALUE CLASS without
-- consuming the register: dec/test/inc all exist on word-registers, the clocks are
-- independent (Stage 171), and this is the branch.

/-- The word-register under its `S C` guard. -/
def scWReg (w : SCTerm) : SCTerm := .app (.app .S .C) w

/-- ZERO: the empty-word register normalizes in eight fires. -/
theorem sc_ztest_zero :
    RS.SC.Steps (.app (.app (.app (scWReg .S) (scWReg .S)) (.app .C .C)) .S)
      (.app (.app .C (.app .S (.app .S (.app (.app .S .C) .S)))) (.app .S (.app (.app .S .C) .S))) :=
  RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .C .S (.app (.app .S .C) .S))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .C) .S) (.app .S (.app (.app .S .C) .S)) (.app .C .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .C .S (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .S (.app .C .C)) (.app .S (.app (.app .S .C) .S))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app .S (.app (.app .S .C) .S)) (.app .S (.app .C .C))))
  (RS.Steps.tail (SCStep.C_red (.app .S (.app .C .C)) (.app .S (.app (.app .S .C) .S)) .S)
  (RS.Steps.tail (SCStep.S_red (.app .C .C) .S (.app .S (.app (.app .S .C) .S)))
  (RS.Steps.tail (SCStep.C_red .C (.app .S (.app (.app .S .C) .S)) (.app .S (.app .S (.app (.app .S .C) .S))))
  (@RS.Steps.refl RS.SC _))))))))

/-- NONZERO: the one-cell-word register normalizes in eleven fires to a DIFFERENT form. -/
theorem sc_ztest_nonzero :
    RS.SC.Steps
      (.app (.app (.app (scWReg (.app (.app .C .C) .S)) (scWReg (.app (.app .C .C) .S))) (.app .C .C)) .S)
      (.app (.app .S (.app (.app .C (.app (.app .S .C) (.app (.app .C .C) .S))) .S)) .S) :=
  RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S)))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .C) (.app (.app .C .C) .S)) (.app (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S))) (.app .C .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) .S) (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S)))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S))) (.app (.app (.app .C .C) .S) (.app .C .C))))
  (RS.Steps.tail (SCStep.C_red (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S))) .S)
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C .S (.app .C .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app .C .C) .S .S))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C .S .S))
  (RS.Steps.tail (SCStep.C_red .S .S (.app (.app (.app .C .C) .S) (.app (.app .S .C) (.app (.app .C .C) .S))))
  (RS.Steps.tail (SCStep.appL (SCStep.appR (SCStep.C_red .C .S (.app (.app .S .C) (.app (.app .C .C) .S)))))
  (@RS.Steps.refl RS.SC _)))))))))))

-- Certificates: both outcomes normal, distinct, each carrying its intact register.
#guard scSucc (.app (.app .C (.app .S (.app .S (.app (.app .S .C) .S)))) (.app .S (.app (.app .S .C) .S))) = []
#guard scSucc (.app (.app .S (.app (.app .C (.app (.app .S .C) (.app (.app .C .C) .S))) .S)) .S) = []
#guard scHasSub (.app (.app .C (.app .S (.app .S (.app (.app .S .C) .S)))) (.app .S (.app (.app .S .C) .S)))
    (scWReg .S)
#guard scHasSub (.app (.app .S (.app (.app .C (.app (.app .S .C) (.app (.app .C .C) .S))) .S)) .S)
    (scWReg (.app (.app .C .C) .S))

-- ## Stage 173: test-and-decrement — the Minsky half-step, provenance-verified
-- From the NONZERO word-register `S C (C C (S S))` (word [b] over the distinctive marker
-- `S S`), the eight-leaf machine `S (C S) (C C) (S C)` reaches, in sixteen fires, a state
-- containing `S C (S S)` — the DECREMENTED, RE-GUARDED register. Marker provenance is the
-- certificate's core: the machinery contains no `S S` anywhere (search pool excluded it;
-- the #guards below re-verify), so the marker inside the decremented register can only have
-- traveled through the pop from the original word. Three machines survive the provenance
-- null (48 passed the naive test — the difference is the six probe lessons at work). The
-- last six fires are member-internal (appR contexts): the decrement completes inside a
-- member, where the write can reach it.

/-- Test-dec, pinned: sixteen fires from the nonzero register to a state carrying the
decremented, re-guarded register. -/
theorem sc_testdec :
    RS.SC.Steps
      (.app (.app (.app (.app .S (.app .C .S)) (.app .C .C)) (.app .S .C)) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))
      (.app (.app .C (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C))) (.app (.app (.app (.app .S .C) (.app .S .S)) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C))))) :=
  RS.Steps.tail (SCStep.appL (SCStep.S_red (.app .C .S) (.app .C .C) (.app .S .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .S (.app .S .C) (.app (.app .C .C) (.app .S .C))))
  (RS.Steps.tail (SCStep.S_red (.app (.app .C .C) (.app .S .C)) (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app .S .S)) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))) (.app (.app (.app .C .C) (.app .S .S)) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))) (.app .S .C))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red .C (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)))
  (RS.Steps.tail (SCStep.C_red (.app .S .C) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .S)) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))))
  (RS.Steps.tail (SCStep.S_red .C (.app (.app (.app .C .C) (.app .S .S)) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.C_red .C (.app .S .S) (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))))))
  (RS.Steps.tail (SCStep.appR (SCStep.C_red (.app (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))) (.app .S .S) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C))))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.S_red .C (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.C_red (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C))) (.app .S .S)))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app .S .S)) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C)) (.app .S .S))))
  (@RS.Steps.refl RS.SC _))))))))))))))))

-- Provenance certificates: the decremented register is present in the goal, and the
-- machinery is S S-free (the marker can only have come through the pop).
#guard scHasSub
    (.app (.app .C (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C))) (.app (.app (.app (.app .S .C) (.app .S .S)) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)))))
    (.app (.app .S .C) (.app .S .S))
#guard ¬ scHasSub (.app (.app (.app .S (.app .C .S)) (.app .C .C)) (.app .S .C)) (.app .S .S)

-- ## Stage 174: the decrement cycles — two pops, one machine
-- The half-step iterates. The same provenance-verified machine takes the TWO-cell register
-- through the intermediate to the doubly-decremented register: twenty-six fires, the first
-- sixteen delivering `reg 1` (mid, `#guard`ed), ten more delivering `reg 0` (goal,
-- `#guard`ed) — same `S S` dye, machinery still dye-free. The Minsky decrement CYCLES; the
-- assembly's remaining item is the zero-branch exit wired to Stage 172's test.

/-- Leg one: two-cell register to a state carrying the once-decremented register. -/
theorem sc_testdec_leg1 :
    RS.SC.Steps
      (.app (.app (.app (.app .S (.app .S .C)) (.app .C .C)) (.app .S .C)) (.app (.app .S .C) (.app (.app .C .C) (.app (.app .C .C) (.app .S .S)))))
      (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C))))) :=
    (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app .S .C) (.app .C .C) (.app .S .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red .C (.app .S .C) (.app (.app .C .C) (.app .S .C))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .C .C) (.app .S .C)) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C))) (.app (.app .S .C) (.app (.app .C .C) (.app (.app .C .C) (.app .S .S)))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red .C (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app (.app .C .C) (.app .S .S))))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .S .C) (.app (.app .C .C) (.app (.app .C .C) (.app .S .S)))) (.app .S .C) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app (.app .C .C) (.app .S .S))) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C)))))
  (RS.Steps.tail (SCStep.C_red (.app (.app .S .C) (.app (.app .C .C) (.app .S .C))) (.app (.app (.app .C .C) (.app (.app .C .C) (.app .S .S))) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C)))) (.app .S .C))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app .S .C)) (.app .S .C)))
  (RS.Steps.tail (SCStep.C_red (.app .S .C) (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C)) (.app (.app (.app .C .C) (.app (.app .C .C) (.app .S .S))) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C)))))
  (RS.Steps.tail (SCStep.S_red .C (.app (.app (.app .C .C) (.app (.app .C .C) (.app .S .S))) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C)))) (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C)))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app .S .S)) (.app (.app .S .C) (.app (.app .C .C) (.app .S .C))))))
  (RS.Steps.tail (SCStep.appR (SCStep.C_red (.app (.app .S .C) (.app (.app .C .C) (.app .S .C))) (.app (.app .C .C) (.app .S .S)) (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.appR (SCStep.C_red .C (.app .S .C) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.C_red (.app (.app .C (.app .S .C)) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C))) (.app (.app .C .C) (.app .S .S))))
  (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app .S .C) (.app .S .C) (.app (.app .C .C) (.app .S .S)))))
  (@RS.Steps.refl RS.SC _)))))))))))))))))

/-- Leg two: onward to a state carrying the doubly-decremented register. -/
theorem sc_testdec_leg2 :
    RS.SC.Steps
      (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C)))))
      (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app .C (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))) (.app (.app (.app .C (.app .S .C)) (.app (.app .C (.app .S .S)) (.app (.app .S .C) (.app .S .S)))) (.app .S .C)))) :=
    (RS.Steps.tail (SCStep.appR (SCStep.appL (SCStep.S_red .C (.app (.app .C .C) (.app .S .S)) (.app .S .C))))
  (RS.Steps.tail (SCStep.appR (SCStep.C_red (.app .S .C) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.S_red .C (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C))) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.C_red .C (.app .S .C) (.app (.app .C (.app .S .C)) (.app .S .C))))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.C_red (.app (.app .C (.app .S .C)) (.app .S .C)) (.app .S .C) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.C_red (.app .S .C) (.app .S .C) (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.S_red .C (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C)) (.app .S .C)))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.appR (SCStep.appL (SCStep.C_red .C (.app .S .S) (.app .S .C)))))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.appR (SCStep.C_red (.app .S .C) (.app .S .S) (.app .S .C))))))
  (RS.Steps.tail (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.appR (SCStep.S_red .C (.app .S .C) (.app .S .S))))))
  (@RS.Steps.refl RS.SC _)))))))))))

/-- **The decrement cycles**: two pops through one machine. -/
theorem sc_testdec_twice :
    RS.SC.Steps
      (.app (.app (.app (.app .S (.app .S .C)) (.app .C .C)) (.app .S .C)) (.app (.app .S .C) (.app (.app .C .C) (.app (.app .C .C) (.app .S .S)))))
      (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app .C (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))) (.app (.app (.app .C (.app .S .C)) (.app (.app .C (.app .S .S)) (.app (.app .S .C) (.app .S .S)))) (.app .S .C)))) :=
  RS.Steps.trans sc_testdec_leg1 sc_testdec_leg2

#guard scHasSub (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app (.app (.app .S .C) (.app (.app .C .C) (.app .S .S))) (.app .S .C)) (.app (.app (.app .C .C) (.app .S .C)) (.app (.app .C (.app .S .C)) (.app .S .C))))) (.app (.app .S .C) (.app (.app .C .C) (.app .S .S)))
#guard scHasSub (.app (.app .C (.app (.app (.app .C .C) (.app .S .C)) (.app .S .C))) (.app (.app .C (.app (.app (.app .C .C) (.app .S .S)) (.app .S .C))) (.app (.app (.app .C (.app .S .C)) (.app (.app .C (.app .S .S)) (.app (.app .S .C) (.app .S .S)))) (.app .S .C)))) (.app (.app .S .C) (.app .S .S))

-- ## Stage 176: the persistent reader — a machine that outlives its own step
-- The persistence problem's first solution, for read-only state. The consultation loop's
-- march is a CONSULTING SPIRAL with exact period seven: the front
-- `Front = S P (C P) (C r)` (register `r = S S C`, `P = C (C r) (C r)`) reproduces itself
-- VERBATIM every seven fires while emitting one accounted junk block `J = C P (C r)` — and
-- two of the seven fires are the register CONSULTING (`S_red S C …`, the r-fire shape).
-- Since the junk rides as trailing members, the period lifts to the whole family by
-- congruence: the reader steps forever, reads twice per period, and its register — present
-- in every generation by construction — is never consumed. Persistence, interaction, and
-- nondestructive reading in one pinned machine.

/-- The reader's register. -/
def scRdrReg : SCTerm := .app (.app .S .S) .C

/-- `P = C (C r) (C r)`. -/
def scRdrP : SCTerm :=
  .app (.app .C (.app .C scRdrReg)) (.app .C scRdrReg)

/-- The junk block emitted each period. -/
def scRdrJ : SCTerm := .app (.app .C scRdrP) (.app .C scRdrReg)

/-- The reader's front: reproduces itself every seven fires. -/
def scRdrFront : SCTerm :=
  .app (.app (.app .S scRdrP) (.app .C scRdrP)) (.app .C scRdrReg)

/-- **The period**: seven fires, front restored verbatim, one junk block emitted — with the
register consulting twice en route (fires one and four are `r`-fires). -/
theorem scReader_period : RS.SC.Steps scRdrFront (.app scRdrFront scRdrJ) :=
  RS.Steps.tail (SCStep.S_red (.app (.app .C (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .C (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .S .S) .C)))) (.app .C (.app (.app .S .S) .C)))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app .C (.app (.app .S .S) .C)) (.app .C (.app (.app .S .S) .C)) (.app .C (.app (.app .S .S) .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) .C) (.app .C (.app (.app .S .S) .C)) (.app .C (.app (.app .S .S) .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app .C (.app (.app .S .S) .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.S_red (.app .C (.app (.app .S .S) .C)) (.app .C (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .S .S) .C))))
  (RS.Steps.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) .C) (.app .C (.app (.app .S .S) .C)) (.app (.app .C (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .S .S) .C)))))
  (RS.Steps.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app (.app .C (.app .C (.app (.app .S .S) .C))) (.app .C (.app (.app .S .S) .C))))))
  (@RS.Steps.refl RS.SC _)))))))

/-- The reader at generation `n`: the front trailing `n` accounted junk blocks. -/
def scReader : Nat → SCTerm
  | 0 => scRdrFront
  | n + 1 => .app (scReader n) scRdrJ

/-- Each generation steps to the next: the period, lifted by congruence over the junk. -/
theorem scReader_step : ∀ n, RS.SC.Steps (scReader n) (scReader (n + 1))
  | 0 => scReader_period
  | n + 1 => scSteps_appL scRdrJ (scReader_step n)

/-- **THE PERSISTENT READER**: the machine reaches every generation — it outlives its own
step, unboundedly, consulting its register twice per period. -/
theorem scReader_unbounded : ∀ n, RS.SC.Steps scRdrFront (scReader n)
  | 0 => @RS.Steps.refl RS.SC _
  | n + 1 => RS.Steps.trans (scReader_unbounded n) (scReader_step n)

-- The period is forced, contains exactly two consultations, and the register is present.
#guard (scForcedMarch scRdrFront 7).length = 7
#guard scCountConsults .C (scRdrFront :: scForcedMarch scRdrFront 7) = 2
#guard scHasSub scRdrFront scRdrReg
#guard scHasSub scRdrJ scRdrReg

-- ## Stage 178: the parametric pulse — persistence with arbitrary cargo
-- The latch's mode pulse never touches its last member: all five fires live in the body,
-- so the pulse persists with ANY cargo riding — pinned generically. Persistence is now
-- known parametric (this), interactive (the reader), and mode-selectable (the latch). The
-- write-obstruction's final form, from the reader's fire anatomy: `{S,C}` machines write
-- FORWARD-ONLY — products land behind the front and the front never reads backward; junk
-- re-enters the fire zone only when the front BURNS DOWN (the biodegradable lesson). A
-- writing reader is therefore a GROW/BURN ALTERNATOR: emit computed junk, burn to re-read
-- it — the boustrophedon, returning with a complete instrument set.

/-- The pulse body. -/
def scPulseBody : SCTerm :=
  .app (.app (.app (.app .C scDup) scDup) scDup) scDup

/-- **The parametric pulse**: five fires, any cargo, exact return. -/
theorem sc_pulse_parametric (X : SCTerm) :
    RS.SC.StepsN 5 (.app scPulseBody X) (.app scPulseBody X) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red scDup scDup scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup scDup))))
  (@RS.StepsN.refl RS.SC (.app scPulseBody X)))))))

-- ## Stage 180: the parking orbit — persistence without growth
-- C8's persistence problem asked for state that outlives the machine's step; the reader
-- (Stage 176) answered with unbounded growth. The orbit answers with NONE: `C A A A A`
-- (A = `scDup`, 21 leaves) sits on a period-5 limit cycle in which every term has EXACTLY
-- ONE successor — once on the orbit there is no way off, ever. The cycle turns entirely in
-- the head, so ANY cargo appended on the right rides it verbatim, forever, by congruence:
-- bounded eternal persistence of arbitrary state. And the orbit can be ENTERED by a read:
-- a 9-leaf head consults an `S S bit` register exactly once (kernel-counted) and parks it —
-- sixteen fires for either bit, landing at phase 0 for bit `C` and phase 4 for bit `C C`.
-- Equal wall-clock, different phase: THE BIT IS STORED IN THE PHASE of an eternal bounded
-- orbit. (Honest note: the two parked orbits are rotation-equal after abstracting the
-- register — the earlier probe's "bit-dependent cycles" compared signatures without
-- rotation. Probe lesson #8: cyclic signatures compare up to rotation.)

/-- Phase 0 of the orbit: `C A A A A` with `A = scDup`. -/
def scOrb : SCTerm := (.app (.app (.app (.app .C scDup) scDup) scDup) scDup)

/-- Phase 1: `A A A A` — the head `C` has routed, the spine is pure duplicator. -/
def scOrb1 : SCTerm := (.app (.app (.app scDup scDup) scDup) scDup)

/-- Phase 2: the duplicator has fired and split. -/
def scOrb2 : SCTerm := (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C .C) scDup)) scDup) scDup)

/-- Phase 3. -/
def scOrb3 : SCTerm := (.app (.app (.app (.app .C (.app (.app .C .C) scDup)) scDup) scDup) scDup)

/-- Phase 4: one fire from home. -/
def scOrb4 : SCTerm := (.app (.app (.app (.app (.app .C .C) scDup) scDup) scDup) scDup)

/-- **The orbit is inescapable**: each of its five terms has exactly one successor, and the
fifth returns to the first — a forced limit cycle, kernel-checked. -/
theorem scOrb_forced : SCForced scOrb [scOrb1, scOrb2, scOrb3, scOrb4, scOrb] := by decide

/-- Five fires, verbatim return. -/
theorem scOrb_cycle : RS.SC.StepsN 5 scOrb scOrb :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scDup scDup scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup scDup)))
  (@RS.StepsN.refl RS.SC scOrb))))))

/-- **The parking theorem**: ANY cargo rides the orbit — five fires return `scOrb · x`
verbatim, for every `x`. Persistence without growth: the state the composition campaign
fought to keep alive survives here at constant size. -/
theorem sc_park (x : SCTerm) : RS.SC.StepsN 5 (.app scOrb x) (.app scOrb x) :=
  scStepsN_appL x scOrb_cycle

/-- Eternal, by clockwork: every multiple of the period returns the parked state. -/
theorem sc_park_forever (x : SCTerm) :
    ∀ n, RS.SC.StepsN (5 * n) (.app scOrb x) (.app scOrb x)
  | 0 => @RS.StepsN.refl RS.SC (.app scOrb x)
  | n + 1 => by
      rw [Nat.mul_succ]
      exact RS.StepsN.trans (sc_park_forever x n) (sc_park x)

/-- The parking meter: a 9-leaf reader head over an `S S bit` register and a duplicator.
It consults the register once and parks it on the orbit. -/
def scParkSeed (bit : SCTerm) : SCTerm :=
  .app (.app (.app (.app .S (.app .C .C)) (.app .C scDup)) (.app (.app .S .S) bit)) scDup

/-- Bit `C` parks at PHASE 0 in sixteen fires. -/
theorem scPark_entry_C :
    RS.SC.StepsN 16 (scParkSeed .C) (.app scOrb (.app (.app .S .S) .C)) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C scDup) (.app (.app .S .S) .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .S .S) .C) (.app (.app .C scDup) (.app (.app .S .S) .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C scDup) (.app (.app .S .S) .C)) (.app (.app .S .S) .C) scDup)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scDup (.app (.app .S .S) .C) scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup (.app (.app .S .S) .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .S .S) .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) .C) scDup scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S .C scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red scDup (.app .C scDup) scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup (.app (.app .C scDup) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C scDup) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C scDup) scDup) scDup scDup))
  (@RS.StepsN.refl RS.SC (.app scOrb (.app (.app .S .S) .C)))))))))))))))))))

/-- Bit `C C` parks at PHASE 4 in the SAME sixteen fires: equal wall-clock, different
phase — the bit is stored in WHERE ON THE CYCLE the machine is. -/
theorem scPark_entry_CC :
    RS.SC.StepsN 16 (scParkSeed (.app .C .C))
      (.app scOrb4 (.app (.app .S .S) (.app .C .C))) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C scDup) (.app (.app .S .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .S .S) (.app .C .C)) (.app (.app .C scDup) (.app (.app .S .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C scDup) (.app (.app .S .S) (.app .C .C))) (.app (.app .S .S) (.app .C .C)) scDup)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scDup (.app (.app .S .S) (.app .C .C)) scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup (.app (.app .S .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .S .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .S .S) (.app .C .C)) scDup scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red scDup (.app (.app .C .C) scDup) scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) scDup) scDup (.app (.app (.app .C .C) scDup) scDup)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app (.app (.app .C .C) scDup) scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app (.app .C .C) scDup) scDup) scDup scDup))
  (@RS.StepsN.refl RS.SC (.app scOrb4 (.app (.app .S .S) (.app .C .C))))))))))))))))))))

/-- The two landing pads are distinct terms: the phase is observable. -/
theorem sc_phase_distinct : scOrb ≠ scOrb4 := by decide

/-- The bit-`C` entry trace, step by step (for the consultation count). -/
def scParkTraceC : List SCTerm := [(.app (.app (.app (.app .C .C) (.app (.app .S .S) .C)) (.app (.app .C scDup) (.app (.app .S .S) .C))) scDup),
  (.app (.app (.app .C (.app (.app .C scDup) (.app (.app .S .S) .C))) (.app (.app .S .S) .C)) scDup),
  (.app (.app (.app (.app .C scDup) (.app (.app .S .S) .C)) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app scDup scDup) (.app (.app .S .S) .C)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C .C) scDup)) (.app (.app .S .S) .C)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app .C (.app (.app .C .C) scDup)) scDup) (.app (.app .S .S) .C)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .S .S) .C)) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app .C (.app (.app .S .S) .C)) scDup) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .S .S) .C) scDup) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app .S scDup) (.app .C scDup)) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app scDup scDup) (.app (.app .C scDup) scDup)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C .C) scDup)) (.app (.app .C scDup) scDup)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app .C (.app (.app .C .C) scDup)) scDup) (.app (.app .C scDup) scDup)) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C scDup) scDup)) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app .C (.app (.app .C scDup) scDup)) scDup) scDup) (.app (.app .S .S) .C)),
  (.app (.app (.app (.app (.app .C scDup) scDup) scDup) scDup) (.app (.app .S .S) .C))]

/-- The bit-`C C` entry trace. -/
def scParkTraceCC : List SCTerm := [(.app (.app (.app (.app .C .C) (.app (.app .S .S) (.app .C .C))) (.app (.app .C scDup) (.app (.app .S .S) (.app .C .C)))) scDup),
  (.app (.app (.app .C (.app (.app .C scDup) (.app (.app .S .S) (.app .C .C)))) (.app (.app .S .S) (.app .C .C))) scDup),
  (.app (.app (.app (.app .C scDup) (.app (.app .S .S) (.app .C .C))) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app scDup scDup) (.app (.app .S .S) (.app .C .C))) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C .C) scDup)) (.app (.app .S .S) (.app .C .C))) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app .C (.app (.app .C .C) scDup)) scDup) (.app (.app .S .S) (.app .C .C))) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .S .S) (.app .C .C))) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app .C (.app (.app .S .S) (.app .C .C))) scDup) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app .S .S) (.app .C .C)) scDup) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app .S scDup) (.app (.app .C .C) scDup)) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app scDup scDup) (.app (.app (.app .C .C) scDup) scDup)) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app .C .C) scDup)) (.app (.app (.app .C .C) scDup) scDup)) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app .C (.app (.app .C .C) scDup)) scDup) (.app (.app (.app .C .C) scDup) scDup)) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app .C .C) scDup) (.app (.app (.app .C .C) scDup) scDup)) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app .C (.app (.app (.app .C .C) scDup) scDup)) scDup) scDup) (.app (.app .S .S) (.app .C .C))),
  (.app (.app (.app (.app (.app (.app .C .C) scDup) scDup) scDup) scDup) (.app (.app .S .S) (.app .C .C)))]

/-- The traces are genuine reduction paths. -/
theorem scParkTraceC_chained : SCChained (scParkSeed .C) scParkTraceC := by decide

theorem scParkTraceCC_chained :
    SCChained (scParkSeed (.app .C .C)) scParkTraceCC := by decide

-- Each entry path consults its register EXACTLY ONCE, and ends parked on the orbit.
#guard scCountConsults .C (scParkSeed .C :: scParkTraceC) = 1
#guard scCountConsults (.app .C .C) (scParkSeed (.app .C .C) :: scParkTraceCC) = 1
#guard scParkTraceC.getLastD (scParkSeed .C) == .app scOrb (.app (.app .S .S) .C)
#guard scParkTraceCC.getLastD (scParkSeed (.app .C .C))
    == .app scOrb4 (.app (.app .S .S) (.app .C .C))

-- ## Stage 181: the n=10 mountain — the census pays out
-- The exhaustive n=10 census (4,978,688 terms, forced-prefix marches to depth 300) found
-- its best excess at a 10-leaf term whose forced prefix climbs to 186 leaves at step 257
-- and descends to 143 by step 300, one checked step from a 142-leaf off-prefix target.
-- Every path from t to u must traverse the entire forced prefix — including the peak — so
-- every valid intermediate-bound function clears 186 at (10, 142): excess 44, TRIPLE the
-- n=8 mountain's 12 and equal to the n=8 floor's absolute height, from two more leaves.

/-- Ten leaves: the census's best climber. -/
def scMt4T : SCTerm := (.app (.app (.app .S (.app .S .S)) .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- 142 leaves, one checked step past the 300-step forced prefix — off the prefix. -/
def scMt4U : SCTerm := (.app (.app .S (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))))))))))))))))))) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))

/-- The witnessing path: the full forced march, then one checked step. -/
def scMt4Path : List SCTerm := scForcedMarch scMt4T 300 ++ [scMt4U]

section
set_option maxRecDepth 8000

#guard scMt4T.leafCount = 10
#guard scMt4U.leafCount = 142
#guard (scForcedMarch scMt4T 300).length = 300

/-- The crossing exists. -/
theorem scMt4_steps : RS.SC.Steps scMt4T scMt4U :=
  scChained_steps scMt4Path scMt4T scMt4U (by decide) (by decide)

/-- **The n=10 mountain**: no path from `scMt4T` (10 leaves) to `scMt4U` (142 leaves)
stays within 185 leaves — the forced prefix peaks at 186. -/
theorem scMt4_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 185 scMt4T scMt4U :=
  scForced_mountain (scForcedMarch scMt4T 300) (scForcedMarch_forced 300 scMt4T)
    (by decide) (by decide)

/-- **The n=10 floor**: every valid bounding function clears 186 at (10, 142). -/
theorem sc_bound_floor_186 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    186 ≤ f 10 142 := by
  by_cases h : 186 ≤ f 10 142
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 10 142) scMt4T scMt4U :=
      hf scMt4T scMt4U scMt4_steps
    exact scMt4_no_capped_path (RS.StepsLe.weaken (by omega) hs)

end

-- ## Stage 182: the fate machine — the bit decides eternity
-- The bounded reader exists, and it is more than a reader. `scFate bit` (12 leaves) holds
-- an `S S bit` register over a duplicator: with bit `C` it falls in seven fires onto a
-- period-7 cycle (sizes 15–20) that CONSULTS the register once per lap, forever — the
-- consumed register copy is re-minted by the duplicating fire, closing the regeneration
-- loop the parking orbit lacked. With bit `C C` the SAME machine reduces in 36 fires to a
-- normal form. One machine, one bit: runs of every length exist, or a halt exists — the
-- register content decides eternity. (Probe: the bit-`C C` reachable state space is FINITE
-- — 231 states, every schedule — with this NF its unique sink; the eternal/halting contrast
-- below is pinned along explicit paths, schedule-independence recorded here as probe data.)

/-- The fate machine: a 9-leaf head holding an `S S bit` register over `C C`. -/
def scFate (bit : SCTerm) : SCTerm :=
  .app (.app (.app .S (.app .S scDup)) (.app (.app .S .S) bit)) (.app .C .C)

/-- The eternal orbit's phase 0: three register copies abreast. -/
def scFateOrb : SCTerm := (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))

/-- Bit `C`: seven fires from seed to orbit. -/
theorem scFate_entry : RS.SC.StepsN 7 (scFate .C) scFateOrb :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .S .S) .C) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))
  (@RS.StepsN.refl RS.SC scFateOrb))))))))

theorem scFateStep0 : RS.SC.step scFateOrb
    (.app (.app (.app .C (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))
theorem scFateStep1 : RS.SC.step (.app (.app (.app .C (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    (.app (.app (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.C_red (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))
theorem scFateStep2 : RS.SC.step (.app (.app (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    (.app (.app (.app (.app .S (.app .C .C)) (.app .C (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app .C .C)))
theorem scFateStep3 : RS.SC.step (.app (.app (.app (.app .S (.app .C .C)) (.app .C (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.appL (SCStep.S_red (.app .C .C) (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))
theorem scFateStep4 : RS.SC.step (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))))
theorem scFateStep5 : RS.SC.step (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    (.app (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) :=
  SCStep.C_red (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))
theorem scFateStep6 : RS.SC.step (.app (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))
    scFateOrb :=
  SCStep.appL (SCStep.C_red (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))

/-- One lap: seven fires, verbatim return — with a consultation inside. -/
theorem scFate_cycle : RS.SC.StepsN 7 scFateOrb scFateOrb :=
  RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1 (RS.StepsN.tail scFateStep2
  (RS.StepsN.tail scFateStep3 (RS.StepsN.tail scFateStep4 (RS.StepsN.tail scFateStep5
  (RS.StepsN.tail scFateStep6 (@RS.StepsN.refl RS.SC scFateOrb)))))))

/-- Laps compose: every multiple of the period. -/
theorem scFate_forever :
    ∀ n, RS.SC.StepsN (7 * n) scFateOrb scFateOrb
  | 0 => @RS.StepsN.refl RS.SC scFateOrb
  | n + 1 => by
      rw [Nat.mul_succ]
      exact RS.StepsN.trans (scFate_forever n) scFate_cycle

/-- Partial laps: a run of every residue length. -/
theorem scFateOrb_partial : ∀ r, r < 7 → ∃ u, RS.SC.StepsN r scFateOrb u
  | 0, _ => ⟨_, @RS.StepsN.refl RS.SC scFateOrb⟩
  | 1, _ => ⟨_, RS.StepsN.tail scFateStep0 (@RS.StepsN.refl RS.SC _)⟩
  | 2, _ => ⟨_, RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1
      (@RS.StepsN.refl RS.SC _))⟩
  | 3, _ => ⟨_, RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1
      (RS.StepsN.tail scFateStep2 (@RS.StepsN.refl RS.SC _)))⟩
  | 4, _ => ⟨_, RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1
      (RS.StepsN.tail scFateStep2 (RS.StepsN.tail scFateStep3
      (@RS.StepsN.refl RS.SC _))))⟩
  | 5, _ => ⟨_, RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1
      (RS.StepsN.tail scFateStep2 (RS.StepsN.tail scFateStep3
      (RS.StepsN.tail scFateStep4 (@RS.StepsN.refl RS.SC _)))))⟩
  | 6, _ => ⟨_, RS.StepsN.tail scFateStep0 (RS.StepsN.tail scFateStep1
      (RS.StepsN.tail scFateStep2 (RS.StepsN.tail scFateStep3
      (RS.StepsN.tail scFateStep4 (RS.StepsN.tail scFateStep5
      (@RS.StepsN.refl RS.SC _))))))⟩
  | r + 7, h => absurd h (by omega)

/-- **Runs of every length**: bit `C` never has to stop. -/
theorem scFate_runs (n : Nat) : ∃ u, RS.SC.StepsN n scFateOrb u := by
  obtain ⟨u, hu⟩ := scFateOrb_partial (n % 7) (Nat.mod_lt n (by omega))
  refine ⟨u, ?_⟩
  rw [← Nat.div_add_mod n 7]
  exact RS.StepsN.trans (scFate_forever (n / 7)) hu

/-- The bit-`C C` normal form: fifteen leaves, no redex. -/
def scFateNf : SCTerm := (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))

#guard scSucc scFateNf = []

/-- `scFateNf` really is normal. -/
theorem scFateNf_normal : ∀ v, ¬ RS.SC.step scFateNf v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scFateNf = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Bit `C C`: thirty-six fires to the normal form. -/
theorem scFate_halts : RS.SC.StepsN 36 (scFate (.app .C .C)) scFateNf :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .S .S) (.app .C .C)) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C .C) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C .C) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .C) (.app (.app .C .C) (.app .C .C)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C .C) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.S_red .S (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appR (SCStep.S_red .S (.app .C .C) (.app .C .C)))
  (@RS.StepsN.refl RS.SC scFateNf)))))))))))))))))))))))))))))))))))))

/-- **The bit decides eternity**: with bit `C` the machine has runs of EVERY length; with
bit `C C` it reaches a normal form. One 12-leaf term, one register — spin or stop. -/
theorem sc_fate :
    (RS.SC.StepsN 7 (scFate .C) scFateOrb ∧ ∀ n, ∃ u, RS.SC.StepsN n scFateOrb u) ∧
    (∃ u, RS.SC.Steps (scFate (.app .C .C)) u ∧ ∀ v, ¬ RS.SC.step u v) :=
  ⟨⟨scFate_entry, scFate_runs⟩, ⟨scFateNf, RS.StepsN.toSteps scFate_halts, scFateNf_normal⟩⟩

/-- The lap's trace, for the kernel-counted consultation. -/
def scFateLap : List SCTerm := [(.app (.app (.app .C (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app (.app (.app .S .S) .C) (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app (.app .S (.app .C .C)) (.app .C (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C)))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))),
  (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C))) (.app (.app (.app .S .S) .C) (.app .C .C)))]

theorem scFateLap_chained : SCChained scFateOrb scFateLap := by decide

-- One consultation per lap, and the lap closes.
#guard scCountConsults .C (scFateOrb :: scFateLap) = 1
#guard scFateLap.getLastD scFateOrb == scFateOrb

-- ## Stage 183: universal fate — every schedule halts, and 36 is the wall
-- Stage 182 pinned that a halt EXISTS for the bit-`C C` fate machine; this stage pins that
-- nothing else can happen. The certificate is a RANKED CLOSURE: the full reachable state
-- space (231 terms, none above 29 leaves), grouped by height so that every successor of
-- every member sits in a strictly lower group — all kernel-checked. The generic lemma
-- `scRanked_bound` (new toolkit piece, reusable) turns any such certificate into a uniform
-- bound: no reduction from the seed outlives its rank. Here the seed's rank is 36 — and the
-- leftmost path REACHES 36 (`scFate_halts`), so the wall is sharp. Together with the
-- unique-exit theorem (every stuck reachable term IS `scFateNf`, by decide over the space),
-- the fate machine's halt half is now UNIVERSAL: every maximal reduction, under every
-- schedule, ends at `scFateNf` within exactly the leftmost budget. The program's first
-- pinned termination-of-all-paths for a specific term of a non-normalizing calculus.

/-- Rank of a term in a grouped space: index of the first group containing it. -/
def scRankIn (G : List (List SCTerm)) (x : SCTerm) : Nat :=
  G.findIdx (·.contains x)

/-- **The ranked-closure lemma**: if a list is closed under successors and every step
strictly descends a rank, no reduction from a member outlives its rank. -/
theorem scRanked_bound {L : List SCTerm} {rank : SCTerm → Nat}
    (hcl : ∀ x ∈ L, ∀ y ∈ scSucc x, y ∈ L ∧ rank y < rank x)
    {n : Nat} {t u : SCTerm} (h : RS.SC.StepsN n t u) :
    t ∈ L → u ∈ L ∧ n + rank u ≤ rank t := by
  refine h.rec (motive := fun (n : Nat) (a b : SCTerm) _ =>
      a ∈ L → b ∈ L ∧ n + rank b ≤ rank a) ?_ ?_
  · intro a ha
    exact ⟨ha, by omega⟩
  · intro m a b c s rest ih ha
    have hb := hcl _ ha _ (scSucc_complete s)
    have hu := ih hb.1
    exact ⟨hu.1, by have h1 := hb.2; have h2 := hu.2; omega⟩

/-- The bit-`C C` fate machine's complete state space, grouped by height (successors
always in strictly lower groups). 231 states, heights 0–36. -/
def scFateSpace : List (List SCTerm) :=
  [[(.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app scDup (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .S scDup) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app scDup (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app scDup (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app scDup (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app (.app .S scDup) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .S (.app .S scDup)) (.app (.app .S .S) (.app .C .C))) (.app .C .C))]]


/-- Flattened for membership. -/
def scFateStates : List SCTerm := scFateSpace.flatten

section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

#guard scFateStates.length = 231
#guard scRankIn scFateSpace (scFate (.app .C .C)) = 36
#guard scRankIn scFateSpace scFateNf = 0

/-- The certificate: closed under successors, rank strictly descends. -/
theorem scFateSpace_ranked : ∀ x ∈ scFateStates, ∀ y ∈ scSucc x,
    y ∈ scFateStates ∧ scRankIn scFateSpace y < scRankIn scFateSpace x := by decide

theorem scFateSpace_seed : scFate (.app .C .C) ∈ scFateStates := by decide

/-- Within the space, the only stuck term is the normal form. -/
theorem scFateSpace_nf : ∀ x ∈ scFateStates, scSucc x = [] → x = scFateNf := by decide

end

/-- **The wall**: NO reduction from the bit-`C C` fate machine exceeds 36 steps — every
schedule. And `scFate_halts` reaches 36, so the wall is sharp. -/
theorem sc_fate_all_bounded : ∀ (n : Nat) (u : SCTerm),
    RS.SC.StepsN n (scFate (.app .C .C)) u → n ≤ 36 := by
  intro n u h
  have hb := (scRanked_bound scFateSpace_ranked h scFateSpace_seed).2
  have hk : scRankIn scFateSpace (scFate (.app .C .C)) = 36 := rfl
  omega

/-- **Unique exit**: every stuck term reachable from the bit-`C C` seed IS `scFateNf`. -/
theorem sc_fate_unique_exit : ∀ u, RS.SC.Steps (scFate (.app .C .C)) u →
    (∀ v, ¬ RS.SC.step u v) → u = scFateNf := by
  intro u hs hnf
  obtain ⟨n, hn⟩ := RS.Steps.toStepsN hs
  have hu := (scRanked_bound scFateSpace_ranked hn scFateSpace_seed).1
  have hempty : scSucc u = [] := by
    cases hsu : scSucc u with
    | nil => rfl
    | cons a l => exact absurd (scSucc_sound (hsu ▸ List.mem_cons_self)) (hnf a)
  exact scFateSpace_nf u hu hempty

/-- **Universal fate**: with bit `C C`, every reduction is bounded by 36 and every dead
end is the normal form — the machine halts at `scFateNf` under every schedule. With bit
`C` (Stage 182) runs of every length exist. The register decides, universally. -/
theorem sc_fate_universal :
    (∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n (scFate (.app .C .C)) u → n ≤ 36) ∧
    (∀ u, RS.SC.Steps (scFate (.app .C .C)) u → (∀ v, ¬ RS.SC.step u v) → u = scFateNf) :=
  ⟨sc_fate_all_bounded, sc_fate_unique_exit⟩

-- ## Stage 184: the four fates — the fate bit becomes a component
-- Two fate machines under the pair chassis `S c₁ c₂` (the two-clocks holder, Stage 171).
-- The chassis is INERT: `S` with two arguments is no redex, so every step of the pair
-- happens in exactly one member (`scPair_inv`), every pair reduction decomposes into two
-- member reductions (`scPair_decompose`), walls ADD (`scPair_bounded`), and normal members
-- make a normal pair (`scPair_normal`). Instantiated at the fate machine: (C,·) — one
-- spinning member keeps the pair running forever, whatever sits beside it; (CC,CC) — the
-- pair dies at `S scFateNf scFateNf` behind a sharp wall of 72 = 36 + 36, and every stuck
-- reachable term IS that double normal form. Two registers, four futures, all pinned from
-- ONE machine's certificates — the fate bit composes.

/-- `StepsN` under the right argument (mirror of `scStepsN_appL`). -/
theorem scStepsN_appR (f : SCTerm) {x x' : SCTerm} {n : Nat} (h : RS.SC.StepsN n x x') :
    RS.SC.StepsN n (SCTerm.app f x) (SCTerm.app f x') := by
  refine h.rec (motive := fun n a b _ => RS.SC.StepsN n (SCTerm.app f a) (SCTerm.app f b))
    ?_ ?_
  · intro a
    exact @RS.StepsN.refl RS.SC (SCTerm.app f a)
  · intro m a b c s rest ih
    exact RS.StepsN.tail (SCStep.appR s) ih

/-- **Pair inversion**: a step of `S c₁ c₂` is a step of `c₁` or a step of `c₂`. -/
theorem scPair_inv {c₁ c₂ v : SCTerm}
    (h : RS.SC.step (SCTerm.app (SCTerm.app .S c₁) c₂) v) :
    (∃ c₁', RS.SC.step c₁ c₁' ∧ v = .app (.app .S c₁') c₂) ∨
    (∃ c₂', RS.SC.step c₂ c₂' ∧ v = .app (.app .S c₁) c₂') := by
  cases h with
  | appL h' =>
      cases h' with
      | appL h'' => cases h''
      | appR h'' => exact .inl ⟨_, h'', rfl⟩
  | appR h' => exact .inr ⟨_, h', rfl⟩

/-- **Pair decomposition**: every reduction of the pair splits into member reductions. -/
theorem scPair_decompose {n : Nat} {a u : SCTerm} (h : RS.SC.StepsN n a u) :
    ∀ c₁ c₂ : SCTerm, a = SCTerm.app (SCTerm.app .S c₁) c₂ →
      ∃ u₁ u₂ n₁ n₂, u = SCTerm.app (SCTerm.app .S u₁) u₂ ∧ n = n₁ + n₂ ∧
        RS.SC.StepsN n₁ c₁ u₁ ∧ RS.SC.StepsN n₂ c₂ u₂ := by
  refine h.rec (motive := fun n a u _ => ∀ c₁ c₂ : SCTerm,
      a = SCTerm.app (SCTerm.app .S c₁) c₂ →
      ∃ u₁ u₂ n₁ n₂, u = SCTerm.app (SCTerm.app .S u₁) u₂ ∧ n = n₁ + n₂ ∧
        RS.SC.StepsN n₁ c₁ u₁ ∧ RS.SC.StepsN n₂ c₂ u₂) ?_ ?_
  · intro a c₁ c₂ ha
    exact ⟨c₁, c₂, 0, 0, ha, rfl, @RS.StepsN.refl RS.SC c₁, @RS.StepsN.refl RS.SC c₂⟩
  · intro m a b c s rest ih c₁ c₂ ha
    subst ha
    rcases scPair_inv s with ⟨c₁', hs, rfl⟩ | ⟨c₂', hs, rfl⟩
    · obtain ⟨u₁, u₂, n₁, n₂, hu, hn, h1, h2⟩ := ih c₁' c₂ rfl
      exact ⟨u₁, u₂, n₁ + 1, n₂, hu, by omega, RS.StepsN.tail hs h1, h2⟩
    · obtain ⟨u₁, u₂, n₁, n₂, hu, hn, h1, h2⟩ := ih c₁ c₂' rfl
      exact ⟨u₁, u₂, n₁, n₂ + 1, hu, by omega, h1, RS.StepsN.tail hs h2⟩

/-- **Walls add**: member bounds compose to a pair bound. -/
theorem scPair_bounded {c₁ c₂ : SCTerm} {k₁ k₂ : Nat}
    (h₁ : ∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n c₁ u → n ≤ k₁)
    (h₂ : ∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n c₂ u → n ≤ k₂) :
    ∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n (SCTerm.app (SCTerm.app .S c₁) c₂) u → n ≤ k₁ + k₂ := by
  intro n u h
  obtain ⟨u₁, u₂, n₁, n₂, _, hn, hh1, hh2⟩ := scPair_decompose h c₁ c₂ rfl
  have hb1 := h₁ n₁ u₁ hh1
  have hb2 := h₂ n₂ u₂ hh2
  omega

/-- Normal members make a normal pair. -/
theorem scPair_normal {m₁ m₂ : SCTerm} (h₁ : ∀ v, ¬ RS.SC.step m₁ v)
    (h₂ : ∀ v, ¬ RS.SC.step m₂ v) : ∀ v, ¬ RS.SC.step (SCTerm.app (SCTerm.app .S m₁) m₂) v := by
  intro v h
  rcases scPair_inv h with ⟨c', hs, _⟩ | ⟨c', hs, _⟩
  · exact h₁ c' hs
  · exact h₂ c' hs

/-- One spinning member keeps the pair running forever, whatever sits beside it. -/
theorem sc_pair_spin (x : SCTerm) :
    ∀ n, ∃ u, RS.SC.StepsN n (SCTerm.app (SCTerm.app .S scFateOrb) x) u := by
  intro n
  obtain ⟨u, hu⟩ := scFate_runs n
  exact ⟨SCTerm.app (SCTerm.app .S u) x, scStepsN_appL x (scStepsN_appR .S hu)⟩

/-- **The four fates.** Quadrants of `S (scFate a) (scFate b)`:
(C,·): seven member fires reach the orbit and the pair has runs of EVERY length;
(CC,CC): the pair reaches `S scFateNf scFateNf` — a normal form — no schedule exceeds
72 = 36 + 36 fires, and every stuck reachable term is that double normal form. -/
theorem sc_four_fates :
    (∀ b : SCTerm, RS.SC.StepsN 7 (SCTerm.app (SCTerm.app .S (scFate .C)) (scFate b))
        (SCTerm.app (SCTerm.app .S scFateOrb) (scFate b)) ∧
      ∀ n, ∃ u, RS.SC.StepsN n (SCTerm.app (SCTerm.app .S scFateOrb) (scFate b)) u) ∧
    (RS.SC.Steps (SCTerm.app (SCTerm.app .S (scFate (.app .C .C))) (scFate (.app .C .C)))
        (SCTerm.app (SCTerm.app .S scFateNf) scFateNf) ∧
      (∀ v, ¬ RS.SC.step (SCTerm.app (SCTerm.app .S scFateNf) scFateNf) v) ∧
      (∀ (n : Nat) (u : SCTerm),
        RS.SC.StepsN n (SCTerm.app (SCTerm.app .S (scFate (.app .C .C))) (scFate (.app .C .C))) u →
          n ≤ 72) ∧
      (∀ u, RS.SC.Steps (SCTerm.app (SCTerm.app .S (scFate (.app .C .C))) (scFate (.app .C .C))) u →
        (∀ v, ¬ RS.SC.step u v) → u = SCTerm.app (SCTerm.app .S scFateNf) scFateNf)) := by
  refine ⟨fun b => ⟨scStepsN_appL _ (scStepsN_appR .S scFate_entry), sc_pair_spin _⟩,
    ?_, scPair_normal scFateNf_normal scFateNf_normal,
    scPair_bounded sc_fate_all_bounded sc_fate_all_bounded, ?_⟩
  · exact RS.Steps.trans
      (RS.StepsN.toSteps (scStepsN_appL _ (scStepsN_appR .S scFate_halts)))
      (RS.StepsN.toSteps (scStepsN_appR _ scFate_halts))
  · intro u hs hstuck
    obtain ⟨n, hn⟩ := RS.Steps.toStepsN hs
    obtain ⟨u₁, u₂, n₁, n₂, rfl, _, h1, h2⟩ := scPair_decompose hn _ _ rfl
    have hs₁ : ∀ v, ¬ RS.SC.step u₁ v := fun v hv =>
      hstuck _ (SCStep.appL (SCStep.appR hv))
    have hs₂ : ∀ v, ¬ RS.SC.step u₂ v := fun v hv => hstuck _ (SCStep.appR hv)
    rw [sc_fate_unique_exit u₁ (RS.StepsN.toSteps h1) hs₁,
        sc_fate_unique_exit u₂ (RS.StepsN.toSteps h2) hs₂]

-- ## Stage 185: bits are sources — and the relay that houses a fate
-- Conditional eternity asked for a machine whose OUTPUT becomes a fate register. The
-- obstruction is structural and pinned here: every `{S,C}` fire produces a double
-- application, so no reduction ever ends at an atom or at `C C` — THE BITS ARE SOURCES of
-- the reduction order. A fate register's content can never be a computed result; in
-- `{S,C}`, fate is decided by initial conditions. What CAN be computed is housing: the
-- assembler `S S C M` fires once into the pair `S M (C M)` — machine and shadow — and the
-- four-fates calculus applies compositionally. With `M = scFate C` the housed pair is
-- immortal; with `M = scFate (C C)` every schedule dies at `S scFateNf (C scFateNf)`
-- behind a wall of 73 — pinned WITHOUT touching the 53,592-state product space (the probe
-- counted it; the lemmas never see it).

/-- No step produces the atom `C`. -/
theorem scStep_no_atom_C : ∀ t : SCTerm, ¬ RS.SC.step t .C := by
  intro t h
  cases h

/-- No step produces the atom `S`. -/
theorem scStep_no_atom_S : ∀ t : SCTerm, ¬ RS.SC.step t .S := by
  intro t h
  cases h

/-- No step produces the bit `C C`. -/
theorem scStep_no_bit : ∀ t : SCTerm, ¬ RS.SC.step t (.app .C .C) := by
  intro t h
  cases h with
  | appL h' => exact scStep_no_atom_C _ h'
  | appR h' => exact scStep_no_atom_C _ h'

/-- **Bits are sources**: the only term that ever reduces to `C C` is `C C` itself.
The fate register's content is forever an input, never an output. -/
theorem sc_bits_are_sources {t : SCTerm} (h : RS.SC.Steps t (.app .C .C)) :
    t = .app .C .C := by
  suffices h' : ∀ a b : SCTerm, RS.SC.Steps a b →
      b = SCTerm.app .C .C → a = SCTerm.app .C .C from h' _ _ h rfl
  intro a b hab
  refine hab.rec (motive := fun (a b : SCTerm) _ =>
      b = SCTerm.app .C .C → a = SCTerm.app .C .C) ?_ ?_
  · intro a hb
    exact hb
  · intro a b c s rest ih hb
    have hbcc := ih hb
    subst hbcc
    exact absurd s (scStep_no_bit a)

/-- The relay: one `S S` assembler over a payload. -/
def scRelay (M : SCTerm) : SCTerm := .app (.app (.app .S .S) .C) M

/-- The housed pair: machine and shadow. -/
def scHoused (M : SCTerm) : SCTerm := .app (.app .S M) (.app .C M)

/-- The assembly fire. -/
theorem scRelay_fire (M : SCTerm) : RS.SC.step (scRelay M) (scHoused M) :=
  SCStep.S_red .S .C M

/-- **Relay inversion**: a step of `S S C M` is the assembly fire or a payload step. -/
theorem scRelay_inv {M v : SCTerm} (h : RS.SC.step (scRelay M) v) :
    v = scHoused M ∨ (∃ M', RS.SC.step M M' ∧ v = scRelay M') := by
  cases h with
  | S_red f g x => exact .inl rfl
  | appL h' =>
      cases h' with
      | appL h'' => cases h'' with
        | appL h₃ => exact absurd h₃ (fun h => by cases h)
        | appR h₃ => exact absurd h₃ (fun h => by cases h)
      | appR h'' => exact absurd h'' (fun h => by cases h)
  | appR h' => exact .inr ⟨_, h', rfl⟩

/-- **Shadow inversion**: a step of `C m` is a step of `m`. -/
theorem scWrap_inv {m v : SCTerm} (h : RS.SC.step (SCTerm.app .C m) v) :
    ∃ m', RS.SC.step m m' ∧ v = .app .C m' := by
  cases h with
  | appL h' => cases h'
  | appR h' => exact ⟨_, h', rfl⟩

/-- Shadow reductions are payload reductions. -/
theorem scWrap_decompose {n : Nat} {a u : SCTerm} (h : RS.SC.StepsN n a u) :
    ∀ m : SCTerm, a = SCTerm.app .C m →
      ∃ m', u = SCTerm.app .C m' ∧ RS.SC.StepsN n m m' := by
  refine h.rec (motive := fun n a u _ => ∀ m : SCTerm, a = SCTerm.app .C m →
      ∃ m', u = SCTerm.app .C m' ∧ RS.SC.StepsN n m m') ?_ ?_
  · intro a m ha
    exact ⟨m, ha, @RS.StepsN.refl RS.SC m⟩
  · intro k a b c s rest ih m ha
    subst ha
    obtain ⟨m₁, hs, rfl⟩ := scWrap_inv s
    obtain ⟨m', hu, hm⟩ := ih m₁ rfl
    exact ⟨m', hu, RS.StepsN.tail hs hm⟩

/-- Relay reductions: all payload, or payload then assembly then housed-pair. -/
theorem scRelay_decompose {n : Nat} {a u : SCTerm} (h : RS.SC.StepsN n a u) :
    ∀ M : SCTerm, a = scRelay M →
      (∃ M', u = scRelay M' ∧ RS.SC.StepsN n M M') ∨
      (∃ k m M', n = k + 1 + m ∧ RS.SC.StepsN k M M' ∧
        RS.SC.StepsN m (scHoused M') u) := by
  refine h.rec (motive := fun n a u _ => ∀ M : SCTerm, a = scRelay M →
      (∃ M', u = scRelay M' ∧ RS.SC.StepsN n M M') ∨
      (∃ k m M', n = k + 1 + m ∧ RS.SC.StepsN k M M' ∧
        RS.SC.StepsN m (scHoused M') u)) ?_ ?_
  · intro a M ha
    exact .inl ⟨M, ha, @RS.StepsN.refl RS.SC M⟩
  · intro k a b c s rest ih M ha
    subst ha
    rcases scRelay_inv s with rfl | ⟨M₁, hs, rfl⟩
    · exact .inr ⟨0, k, M, by omega, @RS.StepsN.refl RS.SC M, rest⟩
    · rcases ih M₁ rfl with ⟨M', hu, hm⟩ | ⟨k₁, m₁, M', hn, hm, hp⟩
      · exact .inl ⟨M', hu, RS.StepsN.tail hs hm⟩
      · exact .inr ⟨k₁ + 1, m₁, M', by omega, RS.StepsN.tail hs hm, hp⟩

/-- **The housed wall**: the halt-side relay never exceeds 73 fires, any schedule —
pinned compositionally, never touching the 53,592-state product space. -/
theorem sc_relay_wall : ∀ (n : Nat) (u : SCTerm),
    RS.SC.StepsN n (scRelay (scFate (.app .C .C))) u → n ≤ 73 := by
  intro n u h
  rcases scRelay_decompose h _ rfl with ⟨M', _, hm⟩ | ⟨k, m, M', hn, hm, hp⟩
  · exact Nat.le_trans (sc_fate_all_bounded n M' hm) (by omega)
  · have hpair := scPair_decompose hp M' (.app .C M') rfl
    obtain ⟨u₁, u₂, m₁, m₂, _, hm12, h1, h2⟩ := hpair
    have hb1 : k + m₁ ≤ 36 := sc_fate_all_bounded _ u₁ (RS.StepsN.trans hm h1)
    obtain ⟨m₂', _, hm2⟩ := scWrap_decompose h2 M' rfl
    have hb2 : k + m₂ ≤ 36 := sc_fate_all_bounded _ m₂' (RS.StepsN.trans hm hm2)
    omega

/-- **Conditional fate, housed**: the relay with a spinning payload assembles an immortal
pair in eight fires; with a halting payload every schedule dies at machine-and-shadow
normal form behind the 73-fire wall. -/
theorem sc_relay_fates :
    (RS.SC.StepsN 8 (scRelay (scFate .C))
        (SCTerm.app (SCTerm.app .S scFateOrb) (.app .C (scFate .C))) ∧
      ∀ n, ∃ u, RS.SC.StepsN n
        (SCTerm.app (SCTerm.app .S scFateOrb) (.app .C (scFate .C))) u) ∧
    (RS.SC.Steps (scRelay (scFate (.app .C .C)))
        (SCTerm.app (SCTerm.app .S scFateNf) (.app .C scFateNf)) ∧
      (∀ v, ¬ RS.SC.step (SCTerm.app (SCTerm.app .S scFateNf) (.app .C scFateNf)) v) ∧
      ∀ (n : Nat) (u : SCTerm),
        RS.SC.StepsN n (scRelay (scFate (.app .C .C))) u → n ≤ 73) := by
  refine ⟨⟨RS.StepsN.tail (scRelay_fire _) (scStepsN_appL _ (scStepsN_appR .S scFate_entry)),
      sc_pair_spin _⟩, ?_, ?_, sc_relay_wall⟩
  · exact RS.Steps.tail (scRelay_fire _)
      (RS.Steps.trans
        (RS.StepsN.toSteps (scStepsN_appL _ (scStepsN_appR .S scFate_halts)))
        (RS.StepsN.toSteps (scStepsN_appR _ (scStepsN_appR .C scFate_halts))))
  · intro v h
    rcases scPair_inv h with ⟨c', hs, _⟩ | ⟨c', hs, _⟩
    · exact scFateNf_normal c' hs
    · obtain ⟨m', hm, _⟩ := scWrap_inv hs
      exact scFateNf_normal m' hm

-- ## Stage 186: the chassis isolates — a theorem, not a suspicion
-- Bits-are-sources forced hosting to route behavior; the pair chassis was the candidate
-- router. This stage closes the question: it cannot route ANYTHING. Pair reachability is
-- EXACTLY member reachability (`sc_pair_reachable_iff`, an iff): no schedule, however
-- adversarial, lets one member's state influence the other's options. And the housed
-- machine-and-shadow pair decouples instantly (`sc_shadow_drifts`): the shadow replays the
-- machine's reductions on its own clock, any combination of progress reachable. The
-- chassis is a PERFECT ISOLATOR — good for composing certificates (Stages 184–185), a
-- dead end for communication. Hosting needs members that SHARE structure through fires,
-- which is exactly what the one-tag-step / cell-synthesis line builds.

/-- `Steps`-level pair decomposition. -/
theorem scPair_steps_decompose {c₁ c₂ u : SCTerm}
    (h : RS.SC.Steps (SCTerm.app (SCTerm.app .S c₁) c₂) u) :
    ∃ u₁ u₂, u = SCTerm.app (SCTerm.app .S u₁) u₂ ∧
      RS.SC.Steps c₁ u₁ ∧ RS.SC.Steps c₂ u₂ := by
  obtain ⟨n, hn⟩ := RS.Steps.toStepsN h
  obtain ⟨u₁, u₂, n₁, n₂, hu, _, h1, h2⟩ := scPair_decompose hn c₁ c₂ rfl
  exact ⟨u₁, u₂, hu, RS.StepsN.toSteps h1, RS.StepsN.toSteps h2⟩

/-- **The chassis isolates**: pair reachability IS the product of member reachabilities. -/
theorem sc_pair_reachable_iff {c₁ c₂ u : SCTerm} :
    RS.SC.Steps (SCTerm.app (SCTerm.app .S c₁) c₂) u ↔
    ∃ u₁ u₂, u = SCTerm.app (SCTerm.app .S u₁) u₂ ∧
      RS.SC.Steps c₁ u₁ ∧ RS.SC.Steps c₂ u₂ := by
  constructor
  · exact scPair_steps_decompose
  · rintro ⟨u₁, u₂, rfl, h1, h2⟩
    exact sc_two_clocks h1 h2

/-- `Steps`-level shadow decomposition. -/
theorem scWrap_steps_decompose {m u : SCTerm}
    (h : RS.SC.Steps (SCTerm.app .C m) u) :
    ∃ m', u = SCTerm.app .C m' ∧ RS.SC.Steps m m' := by
  obtain ⟨n, hn⟩ := RS.Steps.toStepsN h
  obtain ⟨m', hu, hm⟩ := scWrap_decompose hn m rfl
  exact ⟨m', hu, RS.StepsN.toSteps hm⟩

/-- **The shadow drifts**: the housed pair reaches exactly the machine's reductions in
each slot, independently — every combination of progress, no synchronization. -/
theorem sc_shadow_drifts {M u : SCTerm} :
    RS.SC.Steps (scHoused M) u ↔
    ∃ m₁ m₂, u = SCTerm.app (SCTerm.app .S m₁) (SCTerm.app .C m₂) ∧
      RS.SC.Steps M m₁ ∧ RS.SC.Steps M m₂ := by
  constructor
  · intro h
    obtain ⟨u₁, u₂, rfl, h1, h2⟩ := scPair_steps_decompose h
    obtain ⟨m₂, rfl, hm⟩ := scWrap_steps_decompose h2
    exact ⟨u₁, m₂, rfl, h1, hm⟩
  · rintro ⟨m₁, m₂, rfl, h1, h2⟩
    exact sc_two_clocks h1 (scSteps_appR .C h2)

-- ## Stage 187: the n=12 mountain — excess 57, the ladder steepens
-- The n=12 graft-neighborhood sample (two leaves grafted around the n=10 winner) found a
-- taller mountain immediately: a 12-leaf term whose forced prefix runs the full 400 steps,
-- peaks at 291 leaves at step 338, and hands off to a 234-leaf off-prefix target one
-- checked step later. The floor ladder: f(6,6) ≥ 7, f(8,32) ≥ 44, f(9,10) ≥ 25,
-- f(10,142) ≥ 186, f(12,234) ≥ 291 — excess 12 → 44 → 57 at n = 8 → 10 → 12 (and the
-- random-sample phase is still sweeping). Every rung is one more reason to believe no
-- computable intermediate bound exists.

/-- Twelve leaves: the n=10 winner with a `C S S` graft. -/
def scMt5T : SCTerm := (.app (.app (.app (.app (.app .C .S) .S) (.app .S .S)) .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- 234 leaves, one checked step past the 400-step forced prefix. -/
def scMt5U : SCTerm := (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))

/-- The witnessing path: the full forced march, then one checked step. -/
def scMt5Path : List SCTerm := scForcedMarch scMt5T 400 ++ [scMt5U]

section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

#guard scMt5T.leafCount = 12
#guard scMt5U.leafCount = 234
#guard (scForcedMarch scMt5T 400).length = 400

/-- The crossing exists. -/
theorem scMt5_steps : RS.SC.Steps scMt5T scMt5U :=
  scChained_steps scMt5Path scMt5T scMt5U (by decide) (by decide)

/-- **The n=12 mountain**: no path from `scMt5T` (12 leaves) to `scMt5U` (234 leaves)
stays within 290 leaves — the forced prefix peaks at 291. -/
theorem scMt5_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 290 scMt5T scMt5U :=
  scForced_mountain (scForcedMarch scMt5T 400) (scForcedMarch_forced 400 scMt5T)
    (by decide) (by decide)

end

/-- **The n=12 floor**: every valid bounding function clears 291 at (12, 234). -/
theorem sc_bound_floor_291 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    291 ≤ f 12 234 := by
  by_cases h : 291 ≤ f 12 234
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 12 234) scMt5T scMt5U :=
      hf scMt5T scMt5U scMt5_steps
    exact scMt5_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 188: metabolic assembly — delivery, execution, housing in seven fires
-- The chassis isolates (Stage 186), so machines can only interact through fires — and
-- here is that interaction, pinned end to end from spare parts. Three dead cells (all
-- `C C` shells) burn by the cell-armed pop; the freed head arm is the `S S` MINTER, which
-- executes on the freed cargo and produces `S B (S S B)` — the inert pair chassis housing
-- the cargo NEXT TO its own freshly minted register. Delivery (pop, six fires) →
-- execution (one minting fire) → housing (the chassis, zero fires, by shape). Cell one's
-- contents consumed cell three's contents: the first pinned producer→consumer handoff.
-- Fully parametric in the cargo; at `B = C` the product is `S C (S S C)` — a bit sitting
-- beside the fate register that would spin on it.

/-- Three cells: minter head, minter arm, cargo arm. -/
def scAssembly (B : SCTerm) : SCTerm :=
  .app (.app (.app (.app .C .C) (.app .S .S)) (.app (.app .C .C) (.app .S .S)))
    (.app (.app .C .C) B)

/-- **Metabolic assembly**: the cells burn, the minter runs on the cargo, and the product
is the housed cargo-plus-register — seven fires, any cargo. -/
theorem sc_metabolic_assembly (B : SCTerm) :
    RS.SC.Steps (scAssembly B)
      (SCTerm.app (SCTerm.app .S B) (.app (.app .S .S) B)) :=
  RS.Steps.trans (sc_cellArm_pop (.app .S .S) (.app .S .S) B)
    (RS.Steps.single (SCStep.S_red .S (.app .S .S) B))

/-- The bit instance: three dead cells assemble a bit housed beside its own register. -/
theorem sc_metabolic_assembly_bit :
    RS.SC.Steps (scAssembly .C)
      (SCTerm.app (SCTerm.app .S .C) (.app (.app .S .S) .C)) :=
  sc_metabolic_assembly .C

-- ## Stage 189: the fate machine assembles itself — dead cells to universal fate
-- `scFate b` is EXACTLY a pop product: head cell `S (S scDup)`, arm cell `S S b`, cargo
-- cell `C C`. Three dead cells, six burning fires, and the machine stands assembled —
-- `sc_fate_assembly` is a one-line instantiation of the Stage 156 pop law. The whole
-- lifecycle is now one pinned pipeline: ASSEMBLY (6 fires, dead cells) → FATE (bit `C`:
-- the eternal consulting orbit; bit `C C`: the normal form) — and the halt side carries a
-- UNIVERSAL wall: the assembled-and-run seed space is 237 states graded by height 0–42,
-- so no schedule from the dead cells exceeds 42 = 6 + 36 fires and every dead end is
-- `scFateNf`. Nested housing rounds out the calculus: assemblies take assemblies as
-- cargo (`sc_assembly_line`). From three inert shells to a machine whose register decides
-- eternity, every fire kernel-checked.

/-- The fate seed: three dead cells holding head, register arm, and cargo. -/
def scFateSeed (b : SCTerm) : SCTerm :=
  .app (.app (.app (.app .C .C) (.app .S (.app .S scDup)))
    (.app (.app .C .C) (.app (.app .S .S) b))) (.app (.app .C .C) (.app .C .C))

/-- **The fate machine assembles itself**: six fires from dead cells. -/
theorem sc_fate_assembly (b : SCTerm) :
    RS.SC.Steps (scFateSeed b) (scFate b) :=
  sc_cellArm_pop (.app .S (.app .S scDup)) (.app (.app .S .S) b) (.app .C .C)

/-- Assembly composes with fate, spin side: the dead cells reach the eternal orbit. -/
theorem sc_fate_assembly_spin :
    RS.SC.Steps (scFateSeed .C) scFateOrb ∧ ∀ n, ∃ u, RS.SC.StepsN n scFateOrb u :=
  ⟨RS.Steps.trans (sc_fate_assembly .C) (RS.StepsN.toSteps scFate_entry), scFate_runs⟩

/-- Assembly composes with fate, halt side: the dead cells reach the normal form. -/
theorem sc_fate_assembly_halt :
    RS.SC.Steps (scFateSeed (.app .C .C)) scFateNf :=
  RS.Steps.trans (sc_fate_assembly (.app .C .C)) (RS.StepsN.toSteps scFate_halts)

/-- The halt-side seed's complete state space, height-graded: 237 states, heights 0–42. -/
def scFateSeedSpace : List (List SCTerm) :=
  [[(.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .C (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .C .C) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .C .C) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .C (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app scDup (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .S scDup) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))),
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C))))),
    (.app (.app scDup (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))),
    (.app (.app scDup (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app .S (.app .C .C)) (.app (.app .C .C) (.app .C .C)))))],
   [(.app (.app (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app scDup (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C))))],
   [(.app (.app (.app .S scDup) (.app .C .C)) (.app (.app (.app .S .S) (.app .C .C)) (.app .C .C)))],
   [(.app (.app (.app .S (.app .S scDup)) (.app (.app .S .S) (.app .C .C))) (.app .C .C))],
   [(.app (.app (.app .C (.app .S (.app .S scDup))) (.app .C .C)) (.app (.app .S .S) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app .C .C)) (.app .S (.app .S scDup))) (.app (.app .S .S) (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app .C .C))) (.app (.app .S .S) (.app .C .C))) (.app .S (.app .S scDup)))],
   [(.app (.app (.app (.app .C .C) (.app (.app .S .S) (.app .C .C))) (.app (.app .C .C) (.app .C .C))) (.app .S (.app .S scDup)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app (.app .S .S) (.app .C .C)))) (.app .S (.app .S scDup))) (.app (.app .C .C) (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app .S (.app .S scDup))) (.app (.app .C .C) (.app (.app .S .S) (.app .C .C)))) (.app (.app .C .C) (.app .C .C)))]]


def scFateSeedStates : List SCTerm := scFateSeedSpace.flatten

section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

#guard scFateSeedStates.length = 237
#guard scRankIn scFateSeedSpace (scFateSeed (.app .C .C)) = 42

theorem scFateSeedSpace_ranked : ∀ x ∈ scFateSeedStates, ∀ y ∈ scSucc x,
    y ∈ scFateSeedStates ∧ scRankIn scFateSeedSpace y < scRankIn scFateSeedSpace x := by
  decide

theorem scFateSeedSpace_seed : scFateSeed (.app .C .C) ∈ scFateSeedStates := by decide

theorem scFateSeedSpace_nf : ∀ x ∈ scFateSeedStates, scSucc x = [] → x = scFateNf := by
  decide

end

/-- **Universal fate from dead cells**: no schedule from the halt-side seed exceeds
42 = 6 + 36 fires, and every dead end is `scFateNf`. -/
theorem sc_fate_assembly_universal :
    (∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n (scFateSeed (.app .C .C)) u → n ≤ 42) ∧
    (∀ u, RS.SC.Steps (scFateSeed (.app .C .C)) u →
      (∀ v, ¬ RS.SC.step u v) → u = scFateNf) := by
  constructor
  · intro n u h
    have hb := (scRanked_bound scFateSeedSpace_ranked h scFateSeedSpace_seed).2
    have hk : scRankIn scFateSeedSpace (scFateSeed (.app .C .C)) = 42 := rfl
    omega
  · intro u hs hnf
    obtain ⟨n, hn⟩ := RS.Steps.toStepsN hs
    have hu := (scRanked_bound scFateSeedSpace_ranked hn scFateSeedSpace_seed).1
    have hempty : scSucc u = [] := by
      cases hsu : scSucc u with
      | nil => rfl
      | cons a l => exact absurd (scSucc_sound (hsu ▸ List.mem_cons_self)) (hnf a)
    exact scFateSeedSpace_nf u hu hempty

/-- **The assembly line**: assemblies take assemblies as cargo — nested housing. -/
theorem sc_assembly_line (B : SCTerm) :
    RS.SC.Steps (scAssembly (scAssembly B))
      (SCTerm.app
        (SCTerm.app .S (SCTerm.app (SCTerm.app .S B) (.app (.app .S .S) B)))
        (.app (.app .S .S)
          (SCTerm.app (SCTerm.app .S B) (.app (.app .S .S) B)))) :=
  RS.Steps.trans
    (scSteps_appR _ (scSteps_appR (.app .C .C) (sc_metabolic_assembly B)))
    (sc_metabolic_assembly (SCTerm.app (SCTerm.app .S B) (.app (.app .S .S) B)))

-- ## Stage 190: the frame trichotomy — one head, three registers, three futures
-- The fate frame `S (S scDup) r (C C)` is not a two-way switch but a COMPLETE behavior
-- selector. A census of all 3,238 registers up to six leaves sorts into 1,168 halting,
-- 336 cycling, 1,661 growing — and the three futures are already selected by registers of
-- at most three leaves: `C` halts in a FORCED 11-fire line (12 states, every schedule
-- identical), `C S` falls onto a period-8 bounded orbit ridden forever inside nine terms,
-- and `S S S` grows without bound on a period-7 front (`F ⟶⁷ F·J`, five leaves of junk
-- per lap). `scFate b` is this frame at `r = S S b` — definitional equality — so the
-- eternity switch of Stages 182–189 is one slice of a spectrum: HALT, ORBIT, EXPLODE,
-- selected by register shape, each certified in its own currency.

/-- The fate frame, register abstracted. -/
def scFrame (r : SCTerm) : SCTerm :=
  .app (.app (.app .S (.app .S scDup)) r) (.app .C .C)

/-- `scFate` is the frame at `S S bit`. -/
theorem scFate_is_frame (b : SCTerm) : scFate b = scFrame (.app (.app .S .S) b) := rfl

/-- Register `C`: the 7-leaf normal form. -/
def scFrameHaltNf : SCTerm := (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C .C)))

/-- Register `C`: eleven fires to the normal form. -/
theorem sc_frame_halt : RS.SC.StepsN 11 (scFrame .C) scFrameHaltNf :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) .C (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app .C (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C (.app .C .C)) (.app (.app .C .C) (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C (.app .C .C))) (.app .C (.app .C .C)) (.app (.app .C .C) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C (.app .C .C)) (.app (.app .C .C) (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C (.app .C .C))) (.app .C (.app .C .C)) (.app .C (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C (.app .C .C)) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app .C .C)) (.app .C (.app .C .C)) (.app .C (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red (.app .C .C) (.app .C (.app .C .C)) (.app .C (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app .C (.app .C .C)) (.app .C (.app .C .C)))
  (@RS.StepsN.refl RS.SC scFrameHaltNf))))))))))))

#guard scSucc scFrameHaltNf = []

theorem scFrameHaltNf_normal : ∀ v, ¬ RS.SC.step scFrameHaltNf v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scFrameHaltNf = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- The halt leg's complete state space: a single forced line of 12 states. -/
def scFrameHaltSpace : List (List SCTerm) :=
  [[(.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app .C .C) (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app .C (.app .C .C)) (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app .C (.app .C .C))) (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app .C (.app .C .C)))) (.app .C (.app .C .C))) (.app .C (.app .C .C)))],
   [(.app (.app (.app (.app .C .C) (.app .C (.app .C .C))) (.app (.app .C .C) (.app .C (.app .C .C)))) (.app .C (.app .C .C)))],
   [(.app (.app (.app .C (.app (.app .C .C) (.app .C (.app .C .C)))) (.app .C (.app .C .C))) (.app (.app .C .C) (.app .C (.app .C .C))))],
   [(.app (.app (.app (.app .C .C) (.app .C (.app .C .C))) (.app (.app .C .C) (.app .C (.app .C .C)))) (.app (.app .C .C) (.app .C (.app .C .C))))],
   [(.app (.app scDup (.app .C (.app .C .C))) (.app (.app .C .C) (.app .C (.app .C .C))))],
   [(.app (.app (.app .S scDup) (.app .C .C)) (.app .C (.app .C .C)))],
   [(.app (.app (.app .S (.app .S scDup)) .C) (.app .C .C))]]

def scFrameHaltStates : List SCTerm := scFrameHaltSpace.flatten

section
set_option maxHeartbeats 1000000

#guard scFrameHaltStates.length = 12
#guard scRankIn scFrameHaltSpace (scFrame .C) = 11

theorem scFrameHaltSpace_ranked : ∀ x ∈ scFrameHaltStates, ∀ y ∈ scSucc x,
    y ∈ scFrameHaltStates ∧ scRankIn scFrameHaltSpace y < scRankIn scFrameHaltSpace x := by
  decide

end

/-- The halt is universal: no schedule exceeds eleven fires. -/
theorem sc_frame_halt_universal : ∀ (n : Nat) (u : SCTerm),
    RS.SC.StepsN n (scFrame .C) u → n ≤ 11 := by
  intro n u h
  have hb := (scRanked_bound scFrameHaltSpace_ranked h (by decide)).2
  have hk : scRankIn scFrameHaltSpace (scFrame .C) = 11 := rfl
  omega

/-- Register `C S`: the period-8 orbit's phase 0. -/
def scFrameOrb : SCTerm := (.app (.app (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))

/-- Thirteen fires from seed to orbit. -/
theorem sc_frame_cycle_entry : RS.SC.StepsN 13 (scFrame (.app .C .S)) scFrameOrb :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C .S) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .S) (.app .C .C)) (.app .C .C) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .S) (.app .C .C)) (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scFrameOrb))))))))))))))

theorem scFrameStep0 : RS.SC.step scFrameOrb
    (.app (.app (.app .S (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) :=
  SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
theorem scFrameStep1 : RS.SC.step (.app (.app (.app .S (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
    (.app (.app (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) :=
  SCStep.S_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
theorem scFrameStep2 : RS.SC.step (.app (.app (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))))
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) :=
  SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
theorem scFrameStep3 : RS.SC.step (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))))
    (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .S) (.app .C .C))) :=
  SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
theorem scFrameStep4 : RS.SC.step (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .S) (.app .C .C)))
    (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C))) :=
  SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))))
theorem scFrameStep5 : RS.SC.step (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C)))
    (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) :=
  SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C))
theorem scFrameStep6 : RS.SC.step (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
    (.app (.app (.app .C (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) :=
  SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C)))
theorem scFrameStep7 : RS.SC.step (.app (.app (.app .C (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
    scFrameOrb :=
  SCStep.C_red (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))

/-- The orbit's lap, ending back home. -/
def scFrameLap : List SCTerm := [(.app (.app (.app .S (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))),
  (.app (.app (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))),
  (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))),
  (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .S) (.app .C .C))),
  (.app (.app (.app .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C))),
  (.app (.app (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))),
  (.app (.app (.app .C (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))),
  (.app (.app (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))]

/-- One lap: eight fires, verbatim return. -/
theorem scFrame_cycle : RS.SC.StepsN 8 scFrameOrb scFrameOrb :=
  (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (RS.StepsN.tail scFrameStep3 (RS.StepsN.tail scFrameStep4 (RS.StepsN.tail scFrameStep5 (RS.StepsN.tail scFrameStep6 (RS.StepsN.tail scFrameStep7 (@RS.StepsN.refl RS.SC scFrameOrb)))))))))

theorem scFrame_forever : ∀ n, RS.SC.StepsN (8 * n) scFrameOrb scFrameOrb
  | 0 => @RS.StepsN.refl RS.SC scFrameOrb
  | n + 1 => by
      rw [Nat.mul_succ]
      exact RS.StepsN.trans (scFrame_forever n) scFrame_cycle

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem scFrameOrb_partial : ∀ r, r < 8 →
    ∃ u : SCTerm, RS.SC.StepsN r scFrameOrb u ∧ u ∈ scFrameOrb :: scFrameLap
  | 0, _ => ⟨_, @RS.StepsN.refl RS.SC scFrameOrb, by decide⟩
  | 1, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (@RS.StepsN.refl RS.SC _)), by decide⟩
  | 2, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (@RS.StepsN.refl RS.SC _))), by decide⟩
  | 3, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (@RS.StepsN.refl RS.SC _)))), by decide⟩
  | 4, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (RS.StepsN.tail scFrameStep3 (@RS.StepsN.refl RS.SC _))))), by decide⟩
  | 5, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (RS.StepsN.tail scFrameStep3 (RS.StepsN.tail scFrameStep4 (@RS.StepsN.refl RS.SC _)))))), by decide⟩
  | 6, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (RS.StepsN.tail scFrameStep3 (RS.StepsN.tail scFrameStep4 (RS.StepsN.tail scFrameStep5 (@RS.StepsN.refl RS.SC _))))))), by decide⟩
  | 7, _ => ⟨_, (RS.StepsN.tail scFrameStep0 (RS.StepsN.tail scFrameStep1 (RS.StepsN.tail scFrameStep2 (RS.StepsN.tail scFrameStep3 (RS.StepsN.tail scFrameStep4 (RS.StepsN.tail scFrameStep5 (RS.StepsN.tail scFrameStep6 (@RS.StepsN.refl RS.SC _)))))))), by decide⟩
  | r + 8, h => absurd h (by omega)

end

/-- **The bounded eternity**: runs of every length, all inside nine terms. -/
theorem scFrame_runs (n : Nat) :
    ∃ u : SCTerm, RS.SC.StepsN n scFrameOrb u ∧ u ∈ scFrameOrb :: scFrameLap := by
  obtain ⟨u, hu, hmem⟩ := scFrameOrb_partial (n % 8) (Nat.mod_lt n (by omega))
  refine ⟨u, ?_, hmem⟩
  rw [← Nat.div_add_mod n 8]
  exact RS.StepsN.trans (scFrame_forever (n / 8)) hu

/-- Register `S S S`: the growth front (15 leaves). -/
def scGrowFront : SCTerm := (.app (.app (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))) (.app (.app (.app .S .S) .S) (.app .C .C)))

/-- Five leaves of junk per lap. -/
def scGrowJ : SCTerm := (.app (.app (.app .S .S) .S) (.app .C .C))

/-- Nine fires from seed to front. -/
theorem scGrow_entry : RS.SC.StepsN 9 (scFrame (.app (.app .S .S) .S)) scGrowFront :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .S .S) .S) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C))) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C))) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))
  (@RS.StepsN.refl RS.SC scGrowFront))))))))))

/-- The period: seven fires, one junk block. -/
theorem scGrow_period : RS.SC.StepsN 7 scGrowFront (.app scGrowFront scGrowJ) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red .S .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .S (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app .S (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .S (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C))) (.app (.app (.app .S .S) .S) (.app .C .C)) (.app (.app (.app .S .S) .S) (.app .C .C)))
  (@RS.StepsN.refl RS.SC (.app scGrowFront scGrowJ)))))))))

/-- The growing family. -/
def scGrow : Nat → SCTerm
  | 0 => scGrowFront
  | n + 1 => .app (scGrow n) scGrowJ

theorem scGrow_step : ∀ n, RS.SC.StepsN 7 (scGrow n) (scGrow (n + 1))
  | 0 => scGrow_period
  | n + 1 => scStepsN_appL scGrowJ (scGrow_step n)

theorem scGrow_reach : ∀ n, RS.SC.Steps scGrowFront (scGrow n)
  | 0 => @RS.Steps.refl RS.SC scGrowFront
  | n + 1 => RS.Steps.trans (scGrow_reach n) (RS.StepsN.toSteps (scGrow_step n))

theorem scGrow_size : ∀ n, (scGrow n).leafCount = 15 + 5 * n
  | 0 => rfl
  | n + 1 => by
      show (scGrow n).leafCount + scGrowJ.leafCount = 15 + 5 * (n + 1)
      have hj : scGrowJ.leafCount = 5 := rfl
      rw [scGrow_size n, hj]
      omega

/-- **The unbounded eternity**: the `S S S` register outgrows every bound. -/
theorem sc_frame_grow_unbounded (m : Nat) :
    ∃ u, RS.SC.Steps (scFrame (.app (.app .S .S) .S)) u ∧ m < u.leafCount := by
  refine ⟨scGrow m, RS.Steps.trans (RS.StepsN.toSteps scGrow_entry) (scGrow_reach m), ?_⟩
  rw [scGrow_size m]
  omega

/-- **The frame trichotomy**: one 8-leaf head, three registers of at most three leaves,
three futures — a forced 11-fire halt (universal), a period-8 orbit ridden forever inside
nine terms, and unbounded growth. -/
theorem sc_frame_trichotomy :
    (RS.SC.StepsN 11 (scFrame .C) scFrameHaltNf ∧
      (∀ v, ¬ RS.SC.step scFrameHaltNf v) ∧
      ∀ (n : Nat) (u : SCTerm), RS.SC.StepsN n (scFrame .C) u → n ≤ 11) ∧
    (RS.SC.StepsN 13 (scFrame (.app .C .S)) scFrameOrb ∧
      ∀ n, ∃ u : SCTerm, RS.SC.StepsN n scFrameOrb u ∧ u ∈ scFrameOrb :: scFrameLap) ∧
    (∀ m, ∃ u, RS.SC.Steps (scFrame (.app (.app .S .S) .S)) u ∧ m < u.leafCount) :=
  ⟨⟨sc_frame_halt, scFrameHaltNf_normal, sc_frame_halt_universal⟩,
   ⟨sc_frame_cycle_entry, scFrame_runs⟩,
   sc_frame_grow_unbounded⟩

-- ## Stage 191: unary parity, hosted — the first eight rungs
-- The steering probe found no binary parity in the ≤2-leaf symbol envelope, but the
-- unary family delivered: in the fate frame, register `C^k S` HALTS when `k` is even
-- (11 + 2k fires to a normal form) and ORBITS FOREVER when `k` is odd (period 7 + k) —
-- verified through k = 10, pinned here for k = 0..7. An input predicate — the parity of a
-- unary numeral — is decided by ETERNITY: the first hosted predicate of the program. Each
-- odd rung has its own orbit (the traces never merge, so the general law is registered as
-- conjecture C9 rather than proved by descent). New toolkit: `sc_cycle_forever` /
-- `sc_cycle_unbounded` — any kernel-pinned cycle yields runs of unbounded length, once.

/-- The unary numeral registers: `C^k S`. -/
def scParityReg : Nat → SCTerm
  | 0 => .S
  | k + 1 => .app .C (scParityReg k)

/-- Cycles compose to every multiple. -/
theorem sc_cycle_forever {p : Nat} {x : SCTerm} (h : RS.SC.StepsN p x x) :
    ∀ q, RS.SC.StepsN (p * q) x x
  | 0 => @RS.StepsN.refl RS.SC x
  | q + 1 => by
      rw [Nat.mul_succ]
      exact RS.StepsN.trans (sc_cycle_forever h q) h

/-- **Any pinned cycle is an eternity certificate**: runs of unbounded length. -/
theorem sc_cycle_unbounded {p : Nat} {x : SCTerm} (hp : 1 ≤ p)
    (h : RS.SC.StepsN p x x) : ∀ n, ∃ m, n ≤ m ∧ RS.SC.StepsN m x x := fun n =>
  ⟨p * n, Nat.le_mul_of_pos_left n hp, sc_cycle_forever h n⟩


/-- Parity rung k = 0 (even): the normal form. -/
def scParityNf0 : SCTerm := (.app (.app .C (.app (.app .S (.app .C .C)) (.app .S (.app .C .C)))) (.app .S (.app .C .C)))

theorem scParity_halt0 :
    RS.SC.StepsN 11 (scFrame (scParityReg 0)) scParityNf0 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) .S (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app .S (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .S (.app .C .C)) (.app (.app .C .C) (.app .S (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .S (.app .C .C))) (.app .S (.app .C .C)) (.app (.app .C .C) (.app .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .S (.app .C .C)) (.app (.app .C .C) (.app .S (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .S (.app .C .C))) (.app .S (.app .C .C)) (.app .S (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .S (.app .C .C)) (.app .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app .S (.app .C .C)) (.app .S (.app .C .C)) (.app .S (.app .C .C)))
  (RS.StepsN.tail (SCStep.S_red (.app .C .C) (.app .S (.app .C .C)) (.app .S (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app .S (.app .C .C)) (.app (.app .S (.app .C .C)) (.app .S (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityNf0))))))))))))

theorem scParityNf0_normal : ∀ v, ¬ RS.SC.step scParityNf0 v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scParityNf0 = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Parity rung k = 1 (odd): the orbit, period 8. -/
def scParityOrb1 : SCTerm := (.app (.app (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))

theorem scParity_entry1 :
    RS.SC.StepsN 13 (scFrame (scParityReg 1)) scParityOrb1 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C .S) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .S) (.app .C .C)) (.app .C .C) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .S) (.app .C .C)) (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb1))))))))))))))

theorem scParity_cycle1 : RS.SC.StepsN 8 scParityOrb1 scParityOrb1 :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))) (.app (.app .C .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .S) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .S) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb1)))))))))

/-- Parity rung k = 2 (even): the normal form. -/
def scParityNf2 : SCTerm := (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C)))) (.app (.app .C (.app .C .S)) (.app .C .C)))

theorem scParity_halt2 :
    RS.SC.StepsN 15 (scFrame (scParityReg 2)) scParityNf2 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C .S)) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C))) (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C))) (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app (.app .C (.app .C .S)) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.S_red (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app (.app .C (.app .C .S)) (.app .C .C)) (.app (.app .C (.app .C .S)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C .S)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red .S (.app (.app .C (.app .C .S)) (.app .C .C)) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityNf2))))))))))))))))

theorem scParityNf2_normal : ∀ v, ¬ RS.SC.step scParityNf2 v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scParityNf2 = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Parity rung k = 3 (odd): the orbit, period 10. -/
def scParityOrb3 : SCTerm := (.app (.app (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))

theorem scParity_entry3 :
    RS.SC.StepsN 17 (scFrame (scParityReg 3)) scParityOrb3 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C (.app .C .S))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb3))))))))))))))))))

theorem scParity_cycle3 : RS.SC.StepsN 10 scParityOrb3 scParityOrb3 :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C .S))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb3)))))))))))

/-- Parity rung k = 4 (even): the normal form. -/
def scParityNf4 : SCTerm := (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))

theorem scParity_halt4 :
    RS.SC.StepsN 19 (scFrame (scParityReg 4)) scParityNf4 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.S_red (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C .S)) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red .S (.app (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C)) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityNf4))))))))))))))))))))

theorem scParityNf4_normal : ∀ v, ¬ RS.SC.step scParityNf4 v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scParityNf4 = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Parity rung k = 5 (odd): the orbit, period 12. -/
def scParityOrb5 : SCTerm := (.app (.app (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))

theorem scParity_entry5 :
    RS.SC.StepsN 21 (scFrame (scParityReg 5)) scParityOrb5 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb5))))))))))))))))))))))

theorem scParity_cycle5 : RS.SC.StepsN 12 scParityOrb5 scParityOrb5 :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb5)))))))))))))

/-- Parity rung k = 6 (even): the normal form. -/
def scParityNf6 : SCTerm := (.app (.app .C (.app (.app .S (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))

theorem scParity_halt6 :
    RS.SC.StepsN 23 (scFrame (scParityReg 6)) scParityNf6 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.S_red (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C (.app .C .S)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red (.app .C .S) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red .S (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C)) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityNf6))))))))))))))))))))))))

theorem scParityNf6_normal : ∀ v, ¬ RS.SC.step scParityNf6 v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scParityNf6 = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Parity rung k = 7 (odd): the orbit, period 14. -/
def scParityOrb7 : SCTerm := (.app (.app (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))

theorem scParity_entry7 :
    RS.SC.StepsN 25 (scFrame (scParityReg 7)) scParityOrb7 :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb7))))))))))))))))))))))))))

theorem scParity_cycle7 : RS.SC.StepsN 14 scParityOrb7 scParityOrb7 :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S)))))) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C (.app .C .S))))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C (.app .C .S)))) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C (.app .C .S))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C (.app .C .S)) (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)) (.app (.app .C .C) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C)))) (.app (.app .C .C) (.app (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C (.app .C .S))))))) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scParityOrb7)))))))))))))))

/-- **Unary parity, hosted (rungs 0–7)**: in the fate frame, the numeral `C^k S` HALTS
for even `k` and ORBITS FOREVER for odd `k` — the parity of the input decided by the
machine's eternity. -/
theorem sc_parity_hosted :
    (∀ k ∈ [0, 2, 4, 6], ∃ nf : SCTerm, RS.SC.Steps (scFrame (scParityReg k)) nf ∧
      ∀ v, ¬ RS.SC.step nf v) ∧
    (∀ k ∈ [1, 3, 5, 7], ∃ orb : SCTerm, RS.SC.Steps (scFrame (scParityReg k)) orb ∧
      ∀ n, ∃ m, n ≤ m ∧ RS.SC.StepsN m orb orb) := by
  constructor
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨scParityNf0, RS.StepsN.toSteps scParity_halt0, scParityNf0_normal⟩
    · exact ⟨scParityNf2, RS.StepsN.toSteps scParity_halt2, scParityNf2_normal⟩
    · exact ⟨scParityNf4, RS.StepsN.toSteps scParity_halt4, scParityNf4_normal⟩
    · exact ⟨scParityNf6, RS.StepsN.toSteps scParity_halt6, scParityNf6_normal⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨scParityOrb1, RS.StepsN.toSteps scParity_entry1,
        sc_cycle_unbounded (by omega) scParity_cycle1⟩
    · exact ⟨scParityOrb3, RS.StepsN.toSteps scParity_entry3,
        sc_cycle_unbounded (by omega) scParity_cycle3⟩
    · exact ⟨scParityOrb5, RS.StepsN.toSteps scParity_entry5,
        sc_cycle_unbounded (by omega) scParity_cycle5⟩
    · exact ⟨scParityOrb7, RS.StepsN.toSteps scParity_entry7,
        sc_cycle_unbounded (by omega) scParity_cycle7⟩

-- ## Stage 192: C9 proved — the frame parity law, every k
-- The template proof. Anatomy, fully parametric in the register `r` and numeral index:
-- (1) THE PRELUDE — nine fires take `scFrame r` to the triple `M M M`, `M = r · W`,
-- `W = C C`, for EVERY register (the frame's universal opening). (2) THE STRIP — `C` is
-- flip: `C^(m+1) S · y · z ⟶ C^m S · z · y` in one fire, so `k` strips sort the two
-- arguments by the parity of `k`. (3) THE CLOSE — even parity puts `W` in operator
-- position and the machine dies in an inert `C (S W M) M`; odd parity puts `M` there and
-- the machine locks into the cycle `Φ = M N₁ N₂ ⟶ᵏ⁺⁷ Φ` on the `N`-tower `N₀ = M`,
-- `Nᵢ₊₁ = W Nᵢ` (k strips, one duplicating S-fire, six C-fires — the six-fire tail is one
-- parametric chain). Conjecture C9 closes as `sc_frame_parity_law`: for every `k`, the
-- frame on numeral `C^k S` reaches a normal form iff `k` is even, and for odd `k` admits
-- runs of unbounded length. Parity of a unary numeral, decided by eternity, for ALL
-- inputs: the program's first complete hosting theorem.

/-- The frame's cargo. -/
def scW : SCTerm := .app .C .C

/-- The register complex `r · W`. -/
def scMof (r : SCTerm) : SCTerm := .app r scW

/-- The N-tower over a register. -/
def scNof (r : SCTerm) : Nat → SCTerm
  | 0 => scMof r
  | i + 1 => .app scW (scNof r i)

/-- **The prelude, register-generic**: nine fires from the frame to the triple. -/
theorem sc_frame_prelude (r : SCTerm) :
    RS.SC.StepsN 9 (scFrame r) (.app (.app (scMof r) (scMof r)) (scMof r)) :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) r (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (scMof r))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (scMof r)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scMof r) (.app (.app .C .C) (scMof r))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (scMof r)) (scMof r)
    (.app (.app .C .C) (scMof r)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scMof r) (.app (.app .C .C) (scMof r))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (scMof r)) (scMof r) (scMof r))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scMof r) (scMof r)))
  (RS.StepsN.tail (SCStep.C_red (scMof r) (scMof r) (scMof r))
  (@RS.StepsN.refl RS.SC (.app (.app (scMof r) (scMof r)) (scMof r))))))))))))

/-- **The strip**: `C` is flip. -/
theorem scStrip (m : Nat) (y z : SCTerm) :
    RS.SC.step (.app (.app (scParityReg (m + 1)) y) z)
      (.app (.app (scParityReg m) z) y) :=
  SCStep.C_red (scParityReg m) y z

/-- Even strip runs restore the argument order. -/
theorem scStripRun_even : ∀ (j : Nat) (y z : SCTerm),
    RS.SC.StepsN (2 * j) (.app (.app (scParityReg (2 * j)) y) z) (.app (.app .S y) z)
  | 0, _, _ => @RS.StepsN.refl RS.SC _
  | j + 1, y, z => by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 from by omega]
      exact RS.StepsN.tail (scStrip (2 * j + 1) y z)
        (RS.StepsN.tail (scStrip (2 * j) z y) (scStripRun_even j y z))

/-- Odd strip runs swap the arguments. -/
theorem scStripRun_odd (j : Nat) (y z : SCTerm) :
    RS.SC.StepsN (2 * j + 1) (.app (.app (scParityReg (2 * j + 1)) y) z)
      (.app (.app .S z) y) :=
  RS.StepsN.tail (scStrip (2 * j) y z) (scStripRun_even j z y)

/-- Registers are normal. -/
theorem scParityReg_normal : ∀ k, ∀ v, ¬ RS.SC.step (scParityReg k) v
  | 0, _, h => by cases h
  | k + 1, v, h => by
      obtain ⟨x', hx, _⟩ := scWrap_inv h
      exact scParityReg_normal k x' hx

theorem scW_normal : ∀ v, ¬ RS.SC.step scW v := fun _ h => by
  obtain ⟨x', hx, _⟩ := scWrap_inv h
  cases hx

/-- The register complex is normal. -/
theorem scM_normal : ∀ k, ∀ v, ¬ RS.SC.step (scMof (scParityReg k)) v
  | 0, v, h => by
      cases h with
      | appL h' => cases h'
      | appR h' => exact scW_normal _ h'
  | k + 1, v, h => by
      cases h with
      | appL h' => exact scParityReg_normal (k + 1) _ h'
      | appR h' => exact scW_normal _ h'

/-- Two-argument `C` pairs step only in their members. -/
theorem scCPair_inv {x y v : SCTerm}
    (h : RS.SC.step (SCTerm.app (SCTerm.app .C x) y) v) :
    (∃ x', RS.SC.step x x' ∧ v = .app (.app .C x') y) ∨
    (∃ y', RS.SC.step y y' ∧ v = .app (.app .C x) y') := by
  cases h with
  | appL h' =>
      obtain ⟨x', hx, rfl⟩ := scWrap_inv h'
      exact .inl ⟨x', hx, rfl⟩
  | appR h' => exact .inr ⟨_, h', rfl⟩

/-- The even normal form, parametric. -/
def scParityNfT (k : Nat) : SCTerm :=
  .app (.app .C (.app (.app .S scW) (scMof (scParityReg k)))) (scMof (scParityReg k))

theorem scParityNfT_normal (k : Nat) : ∀ v, ¬ RS.SC.step (scParityNfT k) v := by
  intro v h
  rcases scCPair_inv h with ⟨x', hx, _⟩ | ⟨y', hy, _⟩
  · rcases scPair_inv hx with ⟨a, ha, _⟩ | ⟨b, hb, _⟩
    · exact scW_normal a ha
    · exact scM_normal k b hb
  · exact scM_normal k y' hy

/-- **The even law**: `C^(2j) S` halts in `11 + 4j` fires, every j. -/
theorem sc_parity_even (j : Nat) :
    RS.SC.StepsN (11 + 4 * j) (scFrame (scParityReg (2 * j))) (scParityNfT (2 * j)) := by
  have hM : scMof (scParityReg (2 * j)) = .app (scParityReg (2 * j)) scW := rfl
  have h1 := sc_frame_prelude (scParityReg (2 * j))
  have h2 : RS.SC.StepsN (2 * j)
      (.app (.app (scMof (scParityReg (2 * j))) (scMof (scParityReg (2 * j))))
        (scMof (scParityReg (2 * j))))
      (.app (.app (.app .S scW) (scMof (scParityReg (2 * j))))
        (scMof (scParityReg (2 * j)))) :=
    scStepsN_appL _ (scStripRun_even j scW _)
  have h3 : RS.SC.StepsN (2 * j + 1 + 1)
      (.app (.app (.app .S scW) (scMof (scParityReg (2 * j))))
        (scMof (scParityReg (2 * j)))) (scParityNfT (2 * j)) :=
    RS.StepsN.tail (SCStep.S_red scW _ _)
      (RS.StepsN.tail (SCStep.C_red .C _
        (.app (scMof (scParityReg (2 * j))) (scMof (scParityReg (2 * j)))))
        (scStepsN_appL _ (scStepsN_appR .C (scStripRun_even j scW _))))
  have h := RS.StepsN.trans h1 (RS.StepsN.trans h2 h3)
  rw [show 11 + 4 * j = 9 + (2 * j + (2 * j + 1 + 1)) from by omega]
  exact h

/-- The odd orbit, parametric: `Φ = M N₁ N₂`. -/
def scParityOrbT (k : Nat) : SCTerm :=
  .app (.app (.app (scParityReg k) scW) (scNof (scParityReg k) 1))
    (scNof (scParityReg k) 2)

/-- **The odd cycle**: `Φ ⟶ᵏ⁺⁷ Φ` — k strips, one S-fire, six C-fires. -/
theorem sc_parity_cycle (j : Nat) :
    RS.SC.StepsN (2 * j + 8) (scParityOrbT (2 * j + 1)) (scParityOrbT (2 * j + 1)) := by
  have h1 : RS.SC.StepsN (2 * j + 1)
      (scParityOrbT (2 * j + 1))
      (.app (.app (.app .S (scNof (scParityReg (2 * j + 1)) 1)) scW) (scNof (scParityReg (2 * j + 1)) 2)) :=
    scStepsN_appL _ (scStripRun_odd j scW (scNof (scParityReg (2 * j + 1)) 1))
  have h2 : RS.SC.StepsN 7
      (.app (.app (.app .S (scNof (scParityReg (2 * j + 1)) 1)) scW) (scNof (scParityReg (2 * j + 1)) 2))
      (scParityOrbT (2 * j + 1)) :=
    RS.StepsN.tail (SCStep.S_red (scNof (scParityReg (2 * j + 1)) 1) scW (scNof (scParityReg (2 * j + 1)) 2))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scMof (scParityReg (2 * j + 1))) (scNof (scParityReg (2 * j + 1)) 2)))
    (RS.StepsN.tail (SCStep.C_red (scNof (scParityReg (2 * j + 1)) 2) (scMof (scParityReg (2 * j + 1))) (scNof (scParityReg (2 * j + 1)) 3))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scNof (scParityReg (2 * j + 1)) 1) (scNof (scParityReg (2 * j + 1)) 3)))
    (RS.StepsN.tail (SCStep.C_red (scNof (scParityReg (2 * j + 1)) 3) (scNof (scParityReg (2 * j + 1)) 1) (scMof (scParityReg (2 * j + 1))))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scNof (scParityReg (2 * j + 1)) 2) (scMof (scParityReg (2 * j + 1)))))
    (RS.StepsN.tail (SCStep.C_red (scMof (scParityReg (2 * j + 1))) (scNof (scParityReg (2 * j + 1)) 2) (scNof (scParityReg (2 * j + 1)) 1))
    (@RS.StepsN.refl RS.SC (scParityOrbT (2 * j + 1)))))))))
  have h := RS.StepsN.trans h1 h2
  rw [show 2 * j + 8 = 2 * j + 1 + 7 from by omega]
  exact h

/-- **The odd entry**: `13 + 4j` fires from the frame to the orbit. -/
theorem sc_parity_entry (j : Nat) :
    RS.SC.StepsN (13 + 4 * j) (scFrame (scParityReg (2 * j + 1)))
      (scParityOrbT (2 * j + 1)) := by
  have h1 := sc_frame_prelude (scParityReg (2 * j + 1))
  have h2 : RS.SC.StepsN (2 * j + 1)
      (.app (.app (scMof (scParityReg (2 * j + 1))) (scMof (scParityReg (2 * j + 1)))) (scMof (scParityReg (2 * j + 1))))
      (.app (.app (.app .S (scMof (scParityReg (2 * j + 1)))) scW) (scMof (scParityReg (2 * j + 1)))) :=
    scStepsN_appL _ (scStripRun_odd j scW (scMof (scParityReg (2 * j + 1))))
  have h3 : RS.SC.StepsN 1
      (.app (.app (.app .S (scMof (scParityReg (2 * j + 1)))) scW) (scMof (scParityReg (2 * j + 1))))
      (.app (.app (scMof (scParityReg (2 * j + 1))) (scMof (scParityReg (2 * j + 1)))) (scNof (scParityReg (2 * j + 1)) 1)) :=
    RS.StepsN.tail (SCStep.S_red (scMof (scParityReg (2 * j + 1))) scW (scMof (scParityReg (2 * j + 1)))) (@RS.StepsN.refl RS.SC _)
  have h4 : RS.SC.StepsN (2 * j + 1)
      (.app (.app (scMof (scParityReg (2 * j + 1))) (scMof (scParityReg (2 * j + 1)))) (scNof (scParityReg (2 * j + 1)) 1))
      (.app (.app (.app .S (scMof (scParityReg (2 * j + 1)))) scW) (scNof (scParityReg (2 * j + 1)) 1)) :=
    scStepsN_appL _ (scStripRun_odd j scW (scMof (scParityReg (2 * j + 1))))
  have h5 : RS.SC.StepsN 1
      (.app (.app (.app .S (scMof (scParityReg (2 * j + 1)))) scW) (scNof (scParityReg (2 * j + 1)) 1)) (scParityOrbT (2 * j + 1)) :=
    RS.StepsN.tail (SCStep.S_red (scMof (scParityReg (2 * j + 1))) scW (scNof (scParityReg (2 * j + 1)) 1)) (@RS.StepsN.refl RS.SC _)
  have h := RS.StepsN.trans h1 (RS.StepsN.trans h2 (RS.StepsN.trans h3
    (RS.StepsN.trans h4 h5)))
  rw [show 13 + 4 * j = 9 + (2 * j + 1 + (1 + (2 * j + 1 + 1))) from by omega]
  exact h

/-- **C9, proved — the frame parity law**: for every `k`, the frame on the unary numeral
`C^k S` reaches a normal form when `k` is even and admits runs of unbounded length when
`k` is odd. Parity, decided by eternity, for all inputs. -/
theorem sc_frame_parity_law :
    (∀ j, RS.SC.Steps (scFrame (scParityReg (2 * j))) (scParityNfT (2 * j)) ∧
      ∀ v, ¬ RS.SC.step (scParityNfT (2 * j)) v) ∧
    (∀ j, RS.SC.Steps (scFrame (scParityReg (2 * j + 1))) (scParityOrbT (2 * j + 1)) ∧
      ∀ n, ∃ m, n ≤ m ∧
        RS.SC.StepsN m (scParityOrbT (2 * j + 1)) (scParityOrbT (2 * j + 1))) :=
  ⟨fun j => ⟨RS.StepsN.toSteps (sc_parity_even j), scParityNfT_normal (2 * j)⟩,
   fun j => ⟨RS.StepsN.toSteps (sc_parity_entry j),
     sc_cycle_unbounded (by omega) (sc_parity_cycle j)⟩⟩

-- ## Stage 193: the wrapper ISA — C reads, `C C` calls
-- C9 showed the `C`-wrapper READS a numeral (parity by flips). This stage pins the other
-- wrapper: `C C` EXECUTES. For EVERY register `r`, thirteen fires take the frame on the
-- wrapped register `W r` to `r X X` with `X = (W r) W` — THE HANDOFF: the machine
-- transfers control to its own register, applied to two copies of its wrapped complex.
-- What happens next is the register's choice of program: executing the dead atom `S`
-- halts in two more fires at a 9-leaf normal form (the shield); executing the duplicator
-- locks into a period-9 orbit forever. The frame is an interpreter and the wrapper is its
-- instruction set — one layer of `C` means read, two mean call.

/-- The executed complex: `(W r) W`. -/
def scXof (r : SCTerm) : SCTerm := .app (.app scW r) scW

/-- **The handoff**: thirteen fires from the frame on `W r` to `r X X`, every register. -/
theorem sc_frame_handoff (r : SCTerm) :
    RS.SC.StepsN 13 (scFrame (.app scW r))
      (.app (.app r (scXof r)) (scXof r)) :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .C .C) r) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C))) (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) r) (.app .C .C))) (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app (.app .C .C) r) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app (.app .C .C) r) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app (.app .C .C) r) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C r (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) r (.app (.app (.app .C .C) r) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) r) (.app .C .C)) r))
  (RS.StepsN.tail (SCStep.C_red r (.app (.app (.app .C .C) r) (.app .C .C)) (.app (.app (.app .C .C) r) (.app .C .C)))
  (@RS.StepsN.refl RS.SC (.app (.app r (scXof r)) (scXof r))))))))))))))))

/-- The shield: executing the dead atom halts — 15 fires to a 9-leaf normal form. -/
def scShieldNf : SCTerm :=
  .app (.app .S (.app (.app .C (.app .C .C)) .S)) (.app (.app .C (.app .C .C)) .S)

theorem sc_frame_shield : RS.SC.StepsN 15 (scFrame (.app scW .S)) scShieldNf :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .C .C) .S) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C))) (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) .S) (.app .C .C))) (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) .S (.app (.app (.app .C .C) .S) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) .S) (.app .C .C)) .S))
  (RS.StepsN.tail (SCStep.C_red .S (.app (.app (.app .C .C) .S) (.app .C .C)) (.app (.app (.app .C .C) .S) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appR (SCStep.C_red .C .S (.app .C .C))))
  (RS.StepsN.tail (SCStep.appR (SCStep.C_red .C .S (.app .C .C)))
  (@RS.StepsN.refl RS.SC scShieldNf))))))))))))))))

theorem scShieldNf_normal : ∀ v, ¬ RS.SC.step scShieldNf v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scShieldNf = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

/-- Executing the duplicator: the period-9 orbit. -/
def scExecOrb : SCTerm := (.app (.app (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))) (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C)))) (.app (.app (.app .C .C) scDup) (.app .C .C)))

theorem sc_exec_entry : RS.SC.StepsN 5 (scFrame (.app scW scDup)) scExecOrb :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .C .C) scDup) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))) (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scExecOrb))))))

theorem sc_exec_cycle : RS.SC.StepsN 9 scExecOrb scExecOrb :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))) (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app (.app .C .C) scDup) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app (.app .C .C) scDup) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app (.app .C .C) scDup) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C scDup (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) scDup (.app (.app (.app .C .C) scDup) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) scDup) (.app .C .C)) scDup))
  (RS.StepsN.tail (SCStep.C_red scDup (.app (.app (.app .C .C) scDup) (.app .C .C)) (.app (.app (.app .C .C) scDup) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) scDup) (.app .C .C))))
  (@RS.StepsN.refl RS.SC scExecOrb))))))))))

/-- **The ISA theorem**: one frame, one wrapper depth apart — the dead register's
execution halts, the duplicator's runs forever. -/
theorem sc_wrapper_isa :
    (RS.SC.StepsN 15 (scFrame (.app scW .S)) scShieldNf ∧
      ∀ v, ¬ RS.SC.step scShieldNf v) ∧
    (RS.SC.StepsN 5 (scFrame (.app scW scDup)) scExecOrb ∧
      ∀ n, ∃ m, n ≤ m ∧ RS.SC.StepsN m scExecOrb scExecOrb) :=
  ⟨⟨sc_frame_shield, scShieldNf_normal⟩,
   ⟨sc_exec_entry, sc_cycle_unbounded (by omega) sc_exec_cycle⟩⟩

-- ## Stage 194: the omega instruction — the frame compiles self-application
-- The wrapper algebra's third instruction, and the deepest: the word `W·C·W` takes the
-- frame to NAKED SELF-APPLICATION. For every register `r`, thirty fires take
-- `scFrame (W (C (W r)))` to `r r r` — no residue, no shell, the register applied to
-- itself twice. The interpreter doesn't just read (C) or call (W): composed, its
-- instructions COMPILE the ω-shape, the seed of all self-referential dynamics. At
-- `r = scDup` the output is verbatim `scDup scDup scDup` — the Stage 151 generation-loop
-- seed — so the compiled program composes straight into a pinned eternal cycle: frame to
-- omega in 30, omega to loop in 3, loop forever in 5s.

/-- The omega word: `W (C (W r))`. -/
def scOmegaWord (r : SCTerm) : SCTerm := .app scW (.app .C (.app scW r))

/-- **The omega instruction**: thirty fires from the frame to `r r r`, every register. -/
theorem sc_frame_omega (r : SCTerm) :
    RS.SC.StepsN 30 (scFrame (scOmegaWord r)) (.app (.app r r) r) :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) r)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app .C (.app (.app .C .C) r))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) r)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) r) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C r (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) r (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) r)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) (.app .C (.app (.app .C .C) r))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) r)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) r)
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) r) r (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C r (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) r))) (.app .C .C)) r r)
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) r)) r))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C r (.app .C (.app (.app .C .C) r))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) r)) r r)
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) r) r r)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C r r))
  (RS.StepsN.tail (SCStep.C_red r r r)
  (@RS.StepsN.refl RS.SC (.app (.app r r) r))))))))))))))))))))))))))))))))

/-- The compiled duplicator enters the generation loop: frame to eternal cycle. -/
theorem sc_omega_to_loop :
    RS.SC.Steps (scFrame (scOmegaWord scDup)) scGenLoop :=
  RS.Steps.trans (RS.StepsN.toSteps (sc_frame_omega scDup)) sc_empty_to_loop

/-- ...and therefore runs of unbounded length. -/
theorem sc_omega_unbounded :
    ∀ n, ∃ m, n ≤ m ∧ RS.SC.StepsN m scGenLoop scGenLoop :=
  sc_cycle_unbounded (by omega) sc_generation_cycle

-- ## Stage 195: the addressed fetch — a numeral decides who runs
-- Composing the three proved instructions closes the hosting loop: for the register
-- `C^m · p` (a numeral APPLIED to a payload), the wrapped frame hands off in thirteen
-- fires, the numeral strips sort `p` against the dead complex `X` by parity, and one
-- S-fire dispatches: EVEN address — the payload takes control (`p X (X X)`); ODD address
-- — the dead complex runs and the payload is parked as cargo (`X X (p X)`). The numeral
-- is an INSTRUCTION POINTER: it decides which term becomes the program. Fetch, decode
-- (by parity), execute — all axiom-free, all parametric, assembled without a single new
-- fire from `sc_frame_handoff` and the strip runs of C9.

/-- **Even dispatch**: address `2j` gives the payload control. -/
theorem sc_dispatch_even (j : Nat) (p : SCTerm) :
    RS.SC.StepsN (14 + 2 * j)
      (scFrame (.app scW (.app (scParityReg (2 * j)) p)))
      (.app (.app p (scXof (.app (scParityReg (2 * j)) p)))
        (.app (scXof (.app (scParityReg (2 * j)) p))
          (scXof (.app (scParityReg (2 * j)) p)))) := by
  have h1 := sc_frame_handoff (.app (scParityReg (2 * j)) p)
  have h2 : RS.SC.StepsN (2 * j)
      (.app (.app (.app (scParityReg (2 * j)) p)
        (scXof (.app (scParityReg (2 * j)) p)))
        (scXof (.app (scParityReg (2 * j)) p)))
      (.app (.app (.app .S p) (scXof (.app (scParityReg (2 * j)) p)))
        (scXof (.app (scParityReg (2 * j)) p))) :=
    scStepsN_appL _ (scStripRun_even j p _)
  have h3 := RS.StepsN.tail
    (SCStep.S_red p (scXof (.app (scParityReg (2 * j)) p))
      (scXof (.app (scParityReg (2 * j)) p)))
    (@RS.StepsN.refl RS.SC
      (.app (.app p (scXof (.app (scParityReg (2 * j)) p)))
        (.app (scXof (.app (scParityReg (2 * j)) p))
          (scXof (.app (scParityReg (2 * j)) p)))))
  have h := RS.StepsN.trans h1 (RS.StepsN.trans h2 h3)
  rw [show 14 + 2 * j = 13 + (2 * j + 1) from by omega]
  exact h

/-- **Odd dispatch**: address `2j + 1` parks the payload and runs the dead complex. -/
theorem sc_dispatch_odd (j : Nat) (p : SCTerm) :
    RS.SC.StepsN (15 + 2 * j)
      (scFrame (.app scW (.app (scParityReg (2 * j + 1)) p)))
      (.app (.app (scXof (.app (scParityReg (2 * j + 1)) p))
          (scXof (.app (scParityReg (2 * j + 1)) p)))
        (.app p (scXof (.app (scParityReg (2 * j + 1)) p)))) := by
  have h1 := sc_frame_handoff (.app (scParityReg (2 * j + 1)) p)
  have h2 : RS.SC.StepsN (2 * j + 1)
      (.app (.app (.app (scParityReg (2 * j + 1)) p)
        (scXof (.app (scParityReg (2 * j + 1)) p)))
        (scXof (.app (scParityReg (2 * j + 1)) p)))
      (.app (.app (.app .S (scXof (.app (scParityReg (2 * j + 1)) p))) p)
        (scXof (.app (scParityReg (2 * j + 1)) p))) :=
    scStepsN_appL _ (scStripRun_odd j p _)
  have h3 := RS.StepsN.tail
    (SCStep.S_red (scXof (.app (scParityReg (2 * j + 1)) p)) p
      (scXof (.app (scParityReg (2 * j + 1)) p)))
    (@RS.StepsN.refl RS.SC _)
  have h := RS.StepsN.trans h1 (RS.StepsN.trans h2 h3)
  rw [show 15 + 2 * j = 13 + (2 * j + 1 + 1) from by omega]
  exact h

/-- **The addressed fetch**: one machine shape; the numeral address decides, by parity,
whether the payload becomes the program or the cargo. -/
theorem sc_addressed_fetch (j : Nat) (p : SCTerm) :
    (∃ u, RS.SC.Steps (scFrame (.app scW (.app (scParityReg (2 * j)) p))) u ∧
      ∃ y, u = .app (.app p y) (.app y y)) ∧
    (∃ u, RS.SC.Steps (scFrame (.app scW (.app (scParityReg (2 * j + 1)) p))) u ∧
      ∃ y, u = .app (.app y y) (.app p y)) :=
  ⟨⟨_, RS.StepsN.toSteps (sc_dispatch_even j p), _, rfl⟩,
   ⟨_, RS.StepsN.toSteps (sc_dispatch_odd j p), _, rfl⟩⟩

-- ## Stage 197: machines beget machines — the gene
-- The sequencer exists, and its engine is a 14-leaf payload best called a GENE:
-- `scGene t = C (cell FH) (cell t)` — one cell holding the frame head, one holding the
-- child's register. Addressed at zero and dispatched, the gene EXPRESSES: nine fires
-- emit the fate-seed `(cell FH)(cell t)(cell t)` with two riders, and six pop fires
-- assemble the child `FH t t` in place — `sc_reproduction`, fully parametric in `t`.
-- At `t = W` the child is verbatim `scFrame scW`: twenty-nine kernel fires take a
-- STANDARD ADDRESSED FRAME to a STANDARD FRAME with stack riders (`sc_machines_beget`).
-- Fetch → express → assemble → re-enter. The riders tell the story too: R1 is an
-- unfinished frame (`FH (W t)`, a head awaiting cargo), R2 the spent executed complexes.
-- Machines beget machines, and the parent chooses the child's register.

/-- The gene: frame head in one cell, the child's register in the other. -/
def scGene (t : SCTerm) : SCTerm :=
  .app (.app .C (.app scW (.app .S (.app .S scDup)))) (.app scW t)

/-- The pop, step-counted (six fires — the Stage 156 law transcribed to `StepsN`). -/
theorem scCellArm_popN (X A B : SCTerm) :
    RS.SC.StepsN 6
      (.app (.app (.app (.app .C .C) X) (.app (.app .C .C) A)) (.app (.app .C .C) B))
      (.app (.app X A) B) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C X (.app (.app .C .C) A)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) A) X (.app (.app .C .C) B))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C A (.app (.app .C .C) B)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) B) A X)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C B X))
  (RS.StepsN.tail (SCStep.C_red X B A)
  (@RS.StepsN.refl RS.SC (.app (.app X A) B)))))))

/-- Rider one: an unfinished frame — the head awaiting its cargo. -/
def scRider1 (t : SCTerm) : SCTerm := .app (.app .S (.app .S scDup)) (.app scW t)

/-- Rider two: the spent executed complexes. -/
def scRider2 (t : SCTerm) : SCTerm :=
  .app (scXof (.app .S (scGene t))) (scXof (.app .S (scGene t)))

/-- **Gene expression**: nine fires from the dispatch product to seed-plus-riders. -/
theorem sc_gene_express (t : SCTerm) :
    RS.SC.StepsN 9
      (.app (.app (scGene t) (scXof (.app .S (scGene t))))
        (.app (scXof (.app .S (scGene t))) (scXof (.app .S (scGene t)))))
      (.app (.app (.app (.app (.app (.app .C .C) (.app .S (.app .S scDup)))
          (.app (.app .C .C) t)) (.app (.app .C .C) t))
        (scRider1 t)) (scRider2 t)) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .S (.app .S scDup))) (.app (.app .C .C) t) (.app (.app (.app .C .C) (.app .S (scGene t))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .S (.app .S scDup)) (.app (.app (.app .C .C) (.app .S (scGene t))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app (.app .C .C) (.app .S (scGene t))) (.app .C .C)) (.app .S (.app .S scDup)) (.app (.app .C .C) t)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .S (scGene t)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) (.app .S (scGene t)) (.app (.app .C .C) t))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .C .C) t) (.app .S (scGene t)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .S (scGene t)) (.app (.app .C .C) t) (.app .S (.app .S scDup))))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (scGene t) (.app .S (.app .S scDup)) (.app (.app .C .C) t)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .S (.app .S scDup))) (.app (.app .C .C) t) (.app (.app .C .C) t))))
  (@RS.StepsN.refl RS.SC _))))))))))

/-- **Reproduction**: twenty-nine fires from the addressed parent to the assembled child
`FH t t` with stack riders — the parent's gene chooses the child's register. -/
theorem sc_reproduction (t : SCTerm) :
    RS.SC.StepsN 29 (scFrame (.app scW (.app .S (scGene t))))
      (.app (.app (.app (.app (.app .S (.app .S scDup)) t) t) (scRider1 t))
        (scRider2 t)) := by
  have h1 := sc_dispatch_even 0 (scGene t)
  have h2 := sc_gene_express t
  have h3 : RS.SC.StepsN 6
      (.app (.app (.app (.app (.app (.app .C .C) (.app .S (.app .S scDup)))
          (.app (.app .C .C) t)) (.app (.app .C .C) t))
        (scRider1 t)) (scRider2 t))
      (.app (.app (.app (.app (.app .S (.app .S scDup)) t) t) (scRider1 t))
        (scRider2 t)) :=
    scStepsN_appL _ (scStepsN_appL _ (scCellArm_popN (.app .S (.app .S scDup)) t t))
  have h := RS.StepsN.trans h1 (RS.StepsN.trans h2 h3)
  rw [show 29 = 14 + 2 * 0 + (9 + 6) from by omega]
  exact h

/-- **Machines beget machines**: at `t = W` the child is verbatim the standard frame —
twenty-nine kernel fires from one addressed machine to another, riders as stack. -/
theorem sc_machines_beget :
    RS.SC.StepsN 29 (scFrame (.app scW (.app .S (scGene scW))))
      (.app (.app (scFrame scW) (scRider1 scW)) (scRider2 scW)) :=
  sc_reproduction scW

-- ## Stage 198: the dynasty — lineage, parametric and iterated
-- The verbatim machine-quine is impossible for single-slot genes (child register = child
-- cargo, but an addressed parent needs register ≠ cargo) and probe-dead over 2,143
-- payloads. The three-cell gene dissolves the obstruction: `scGene2 q` holds the frame
-- head, the cargo `W`, and the child's WHOLE ADDRESSED REGISTER `W (S q)` in separate
-- cells. One C-fire orders the cells, six pop fires assemble — and the child is the
-- addressed parent WITH PAYLOAD `q`: `sc_lineage`, twenty-one fires, fully parametric.
-- Iterating the gene iterates the machine: `sc_dynasty` — for every n, the generation-n
-- ancestor `scParent (scGene2ⁿ q)` reduces to a term carrying the FOUNDER `scParent q`
-- in head position, n rider-stacks deep. Not a quine: a genealogy — each generation a
-- real addressed machine, each begetting the next, kernel-certified to any depth.

/-- The addressed parent: the frame fetching payload `p` at address zero. -/
def scParent (p : SCTerm) : SCTerm := scFrame (.app scW (.app .S p))

/-- The three-cell gene: frame head, cargo, and the child's addressed register. -/
def scGene2 (q : SCTerm) : SCTerm :=
  .app (.app (.app .C (.app scW (.app .S (.app .S scDup)))) (.app scW scW))
    (.app scW (.app scW (.app .S q)))

/-- **The lineage law**: twenty-one fires take the parent of `scGene2 q` to the parent
of `q`, riders as stack. -/
theorem sc_lineage (q : SCTerm) :
    RS.SC.StepsN 21 (scParent (scGene2 q))
      (.app (.app (scParent q) (scXof (.app .S (scGene2 q))))
        (.app (scXof (.app .S (scGene2 q))) (scXof (.app .S (scGene2 q))))) := by
  have h1 := sc_dispatch_even 0 (scGene2 q)
  have h2 : RS.SC.StepsN 7
      (.app (.app (scGene2 q) (scXof (.app .S (scGene2 q))))
        (.app (scXof (.app .S (scGene2 q))) (scXof (.app .S (scGene2 q)))))
      (.app (.app (scParent q) (scXof (.app .S (scGene2 q))))
        (.app (scXof (.app .S (scGene2 q))) (scXof (.app .S (scGene2 q))))) :=
    RS.StepsN.tail
      (SCStep.appL (SCStep.appL (SCStep.C_red (.app scW (.app .S (.app .S scDup)))
        (.app scW scW) (.app scW (.app scW (.app .S q))))))
      (scStepsN_appL _ (scStepsN_appL _
        (scCellArm_popN (.app .S (.app .S scDup)) (.app scW (.app .S q)) scW)))
  have h := RS.StepsN.trans h1 h2
  rw [show 21 = 14 + 2 * 0 + 7 from by omega]
  exact h

/-- Generation-n genes. -/
def scGene2Iter : Nat → SCTerm → SCTerm
  | 0, q => q
  | n + 1, q => scGene2 (scGene2Iter n q)

/-- "Carries in head position": the founder as spine prefix. -/
inductive scUnder (pre : SCTerm) : SCTerm → Prop
  | refl : scUnder pre pre
  | app {t x : SCTerm} : scUnder pre t → scUnder pre (.app t x)

/-- **The dynasty**: every generation-n ancestor reduces to a term carrying the founder
in head position — machines beget machines to any depth. -/
theorem sc_dynasty : ∀ (n : Nat) (q : SCTerm),
    ∃ u, RS.SC.Steps (scParent (scGene2Iter n q)) u ∧ scUnder (scParent q) u
  | 0, q => ⟨scParent q, @RS.Steps.refl RS.SC (scParent q), scUnder.refl⟩
  | n + 1, q => by
      obtain ⟨u, hu, hunder⟩ := sc_dynasty n q
      refine ⟨.app (.app u (scXof (.app .S (scGene2 (scGene2Iter n q)))))
        (.app (scXof (.app .S (scGene2 (scGene2Iter n q))))
          (scXof (.app .S (scGene2 (scGene2Iter n q))))), ?_, ?_⟩
      · exact RS.Steps.trans (RS.StepsN.toSteps (sc_lineage (scGene2Iter n q)))
          (scSteps_appL _ (scSteps_appL _ hu))
      · exact scUnder.app (scUnder.app hunder)

-- ## Stage 199: the branch — the payload's numeral selects the successor
-- Lineage passes payloads verbatim; control flow needs a CHOICE. The branch is the
-- dispatch applied to a numeral-headed payload `C^k · y · z`: the fetch hands off, the
-- payload's own strips sort `y` against `z` by the parity of `k`, and one more S-fire
-- gives control to the selected sub-payload — `y X (z X) (X X)` for even `k`,
-- `z X (y X) (X X)` for odd. Zero new fires: fetch + strip runs + one S_red. Composed
-- with the gene, reproduction becomes CONDITIONAL: a parent whose gene carries
-- `C^k g₁ g₂` begets a child that executes gene one or gene two by the numeral's parity
-- — the machine tree forks, and the numeral is the branch condition.

/-- **Even branch**: `C^(2j) y z` gives `y` control. -/
theorem sc_branch_even (j : Nat) (y z : SCTerm) :
    RS.SC.StepsN (15 + 2 * j)
      (scParent (.app (.app (scParityReg (2 * j)) y) z))
      (.app (.app (.app y (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z))))
          (.app z (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z))))) := by
  have h1 := sc_dispatch_even 0 (.app (.app (scParityReg (2 * j)) y) z)
  have h2 : RS.SC.StepsN (2 * j + 1)
      (.app (.app (.app (.app (scParityReg (2 * j)) y) z)
          (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))))
      (.app (.app (.app y (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z))))
          (.app z (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j)) y) z))))) :=
    scStepsN_appL _ (RS.StepsN.trans (scStepsN_appL _ (scStripRun_even j y z))
      (RS.StepsN.tail (SCStep.S_red y z _) (@RS.StepsN.refl RS.SC _)))
  have h := RS.StepsN.trans h1 h2
  rw [show 15 + 2 * j = 14 + 2 * 0 + (2 * j + 1) from by omega]
  exact h

/-- **Odd branch**: `C^(2j+1) y z` gives `z` control. -/
theorem sc_branch_odd (j : Nat) (y z : SCTerm) :
    RS.SC.StepsN (16 + 2 * j)
      (scParent (.app (.app (scParityReg (2 * j + 1)) y) z))
      (.app (.app (.app z (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z))))
          (.app y (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z))))) := by
  have h1 := sc_dispatch_even 0 (.app (.app (scParityReg (2 * j + 1)) y) z)
  have h2 : RS.SC.StepsN (2 * j + 1 + 1)
      (.app (.app (.app (.app (scParityReg (2 * j + 1)) y) z)
          (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))))
      (.app (.app (.app z (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z))))
          (.app y (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))))
        (.app (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z)))
          (scXof (.app .S (.app (.app (scParityReg (2 * j + 1)) y) z))))) :=
    scStepsN_appL _ (RS.StepsN.trans (scStepsN_appL _ (scStripRun_odd j y z))
      (RS.StepsN.tail (SCStep.S_red z y _) (@RS.StepsN.refl RS.SC _)))
  have h := RS.StepsN.trans h1 h2
  rw [show 16 + 2 * j = 14 + 2 * 0 + (2 * j + 1 + 1) from by omega]
  exact h

/-- **Conditional reproduction**: a parent whose gene carries `C^k g₁ g₂` begets a child
that gives control to gene one or gene two by the numeral's parity — the machine tree
forks on a numeral. -/
theorem sc_conditional_dynasty (j : Nat) (g₁ g₂ : SCTerm) :
    ∃ u, RS.SC.Steps
      (scParent (scGene2 (.app (.app (scParityReg (2 * j)) g₁) g₂))) u ∧
      scUnder (.app g₁ (scXof (.app .S (.app (.app (scParityReg (2 * j)) g₁) g₂)))) u := by
  refine ⟨_, RS.Steps.trans (RS.StepsN.toSteps
    (sc_lineage (.app (.app (scParityReg (2 * j)) g₁) g₂)))
    (scSteps_appL _ (scSteps_appL _ (RS.StepsN.toSteps (sc_branch_even j g₁ g₂)))), ?_⟩
  exact scUnder.app (scUnder.app (scUnder.app (scUnder.app scUnder.refl)))

-- ## Stage 200: the tape — a word, read one symbol per generation
-- The hosting construction the ISA was assembled for. A word over {even, odd} is encoded
-- as NESTED BRANCH-GENES — linear size, one gene per symbol — and the machine reads it
-- symbol by symbol across generations: each generation fetches, branches on the current
-- symbol's numeral, and (on even) the next gene takes control and begets the next
-- machine; on odd, the dead atom takes the head and the machine parks. Twenty-two fires
-- per symbol, kernel-certified for every word and every payload. Three lemmas carry it:
-- the gene fires ANYWHERE (`sc_gene_anywhere` — position independence, seven fires), the
-- body induction (`sc_tapeBody_run`), and the top-level entry via lineage. The founder
-- machine `scParent q` arrives in head position after the whole tape is consumed:
-- `sc_tape_run`. This is a read-once tape driven through an addressed machine — the
-- tag-hosting engine's chassis, running.

/-- The gene is position-independent: applied to ANY two arguments, seven fires beget
the child in place, arguments as riders. -/
theorem sc_gene_anywhere (q a b : SCTerm) :
    RS.SC.StepsN 7 (.app (.app (scGene2 q) a) b) (.app (.app (scParent q) a) b) :=
  RS.StepsN.tail
    (SCStep.appL (SCStep.appL (SCStep.C_red (.app scW (.app .S (.app .S scDup)))
      (.app scW scW) (.app scW (.app scW (.app .S q))))))
    (scStepsN_appL _ (scStepsN_appL _
      (scCellArm_popN (.app .S (.app .S scDup)) (.app scW (.app .S q)) scW)))

/-- The tape body: a word as nested branch-genes over a final payload. -/
def scTapeBody : List Bool → SCTerm → SCTerm
  | [], q => q
  | b :: w, q =>
      .app (.app (scParityReg (cond b 1 0)) (scGene2 (scTapeBody w q))) .S

/-- The tape machine: the addressed gene of the whole word. -/
def scTape (w : List Bool) (q : SCTerm) : SCTerm := scGene2 (scTapeBody w q)

/-- The body induction: an all-even word is consumed generation by generation, and the
founder arrives in head position. -/
theorem sc_tapeBody_run : ∀ (w : List Bool) (q : SCTerm), (∀ b ∈ w, b = false) →
    ∃ u, RS.SC.Steps (scParent (scTapeBody w q)) u ∧ scUnder (scParent q) u
  | [], q, _ => ⟨scParent q, @RS.Steps.refl RS.SC (scParent q), scUnder.refl⟩
  | b :: w, q, hall => by
      have hb : b = false := hall b List.mem_cons_self
      subst hb
      obtain ⟨u, hu, hunder⟩ := sc_tapeBody_run w q
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have h1 := sc_branch_even 0 (scGene2 (scTapeBody w q)) .S
      have h2 := sc_gene_anywhere (scTapeBody w q)
        (scXof (.app .S (.app (.app (scParityReg 0)
          (scGene2 (scTapeBody w q))) .S)))
        (.app .S (scXof (.app .S (.app (.app (scParityReg 0)
          (scGene2 (scTapeBody w q))) .S))))
      have hsteps := RS.Steps.trans (RS.StepsN.toSteps h1)
          (RS.Steps.trans (scSteps_appL _ (RS.StepsN.toSteps h2))
            (scSteps_appL _ (scSteps_appL _ (scSteps_appL _ hu))))
      exact ⟨_, hsteps, scUnder.app (scUnder.app (scUnder.app hunder))⟩

/-- **The tape runs**: for every all-even word and every payload, the tape machine
consumes the word across generations and delivers the founder in head position. -/
theorem sc_tape_run (w : List Bool) (q : SCTerm) (hall : ∀ b ∈ w, b = false) :
    ∃ u, RS.SC.Steps (scParent (scTape w q)) u ∧ scUnder (scParent q) u := by
  obtain ⟨u, hu, hunder⟩ := sc_tapeBody_run w q hall
  have hsteps := RS.Steps.trans (RS.StepsN.toSteps (sc_lineage (scTapeBody w q)))
      (scSteps_appL _ (scSteps_appL _ hu))
  exact ⟨_, hsteps, scUnder.app (scUnder.app hunder)⟩

/-- **The tape stops**: an odd first symbol parks the machine — the dead atom takes the
head. -/
theorem sc_tape_stop (w : List Bool) (q : SCTerm) :
    ∃ u x y, RS.SC.Steps (scParent (scTape (true :: w) q)) u ∧
      scUnder (.app (.app .S x) y) u := by
  have h1 := sc_lineage (scTapeBody (true :: w) q)
  have h2 := sc_branch_odd 0 (scGene2 (scTapeBody w q)) .S
  have hsteps := RS.Steps.trans (RS.StepsN.toSteps h1)
    (scSteps_appL _ (scSteps_appL _ (RS.StepsN.toSteps h2)))
  exact ⟨_, _, _, hsteps,
    scUnder.app (scUnder.app (scUnder.app scUnder.refl))⟩

-- ## Stage 201: the successor — numerals are writable after all
-- Bits are sources (Stage 185): no fire produces an atom or `C C`. But numerals GROW:
-- `S_red` with middle argument `C` wraps one more `C` around anything — the only
-- mechanism in the calculus that extends a C-chain, and it is a COMPUTED write. Three
-- laws, each a constructor or two: the successor (`S f C · r ⟶ (f r)(C r)` — the
-- incremented numeral minted as an argument, any continuation `f`); the double increment
-- (`S (C C) C · r ⟶² (C² r) r` — parity-preserving, the old numeral kept as cargo); and
-- the routed successor (`S (C y) C · r ⟶² (y (C r)) r` — the continuation RECEIVES the
-- incremented numeral in operator position, ready to branch). Write-back is no longer
-- missing: a generation can compute its child's symbol. The tape (200) reads; the
-- successor writes; the gene copies. Tag hosting's parts list is complete.

/-- **The successor**: one fire mints `C r` beside the continuation. -/
theorem sc_successor (f r : SCTerm) :
    RS.SC.step (.app (.app (.app .S f) .C) r) (.app (.app f r) (.app .C r)) :=
  SCStep.S_red f .C r

/-- **The double increment**: two fires, parity preserved, old numeral kept. -/
theorem sc_double_increment (r : SCTerm) :
    RS.SC.StepsN 2 (.app (.app (.app .S (.app .C .C)) .C) r)
      (.app (.app .C (.app .C r)) r) :=
  RS.StepsN.tail (SCStep.S_red (.app .C .C) .C r)
  (RS.StepsN.tail (SCStep.C_red .C r (.app .C r))
  (@RS.StepsN.refl RS.SC (.app (.app .C (.app .C r)) r)))

/-- **The routed successor**: the continuation receives the incremented numeral in
operator position, the old numeral as cargo. -/
theorem sc_routed_successor (y r : SCTerm) :
    RS.SC.StepsN 2 (.app (.app (.app .S (.app .C y)) .C) r)
      (.app (.app y (.app .C r)) r) :=
  RS.StepsN.tail (SCStep.S_red (.app .C y) .C r)
  (RS.StepsN.tail (SCStep.C_red y r (.app .C r))
  (@RS.StepsN.refl RS.SC (.app (.app y (.app .C r)) r)))

/-- Numeral form: the successor of `C^k S` is `C^(k+1) S`, on the nose. -/
theorem sc_successor_numeral (f : SCTerm) (k : Nat) :
    RS.SC.step (.app (.app (.app .S f) .C) (scParityReg k))
      (.app (.app f (scParityReg k)) (scParityReg (k + 1))) :=
  sc_successor f (scParityReg k)

-- ## Stage 203: the second n=12 mountain — excess 69
-- The random phase of the n=12 census plateaued at a witness the graft neighborhood
-- missed: a 12-leaf term whose fully forced 400-step prefix peaks at 87 leaves (step 143)
-- and descends to 19, one checked step from an 18-leaf off-prefix target. A different
-- kind of mountain from Stage 187's: modest peak, tiny endpoint — excess 69, the
-- program's highest. The ladder gains a second n=12 point: f(12,18) ≥ 87 beside
-- f(12,234) ≥ 291. Excess by n now reads 12, 44, 69 — worse than tripling per two
-- leaves on the best-witness line.

/-- Twelve leaves: the census's excess champion. -/
def scMt6T : SCTerm :=
  .app (.app (.app (.app .C .S) (.app .C .C)) (.app (.app .S .S) .C))
    (.app (.app .C (.app (.app .S .S) .S)) .C)

/-- Eighteen leaves, one checked step past the 400-step forced prefix. -/
def scMt6U : SCTerm :=
  .app (.app (.app (.app (.app (.app .S .S) .S) (.app (.app .S .C) .C)) .C)
    (.app .C (.app (.app .C (.app (.app .S .S) .S)) .C)))
    (.app (.app .C (.app (.app .S .S) .S)) .C)

/-- The witnessing path: the full forced march, then one checked step. -/
def scMt6Path : List SCTerm := scForcedMarch scMt6T 400 ++ [scMt6U]

section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

#guard scMt6T.leafCount = 12
#guard scMt6U.leafCount = 18
#guard (scForcedMarch scMt6T 400).length = 400

/-- The crossing exists. -/
theorem scMt6_steps : RS.SC.Steps scMt6T scMt6U :=
  scChained_steps scMt6Path scMt6T scMt6U (by decide) (by decide)

/-- **The excess champion**: no path from 12 leaves to 18 leaves stays within 86. -/
theorem scMt6_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 86 scMt6T scMt6U :=
  scForced_mountain (scForcedMarch scMt6T 400) (scForcedMarch_forced 400 scMt6T)
    (by decide) (by decide)

end

/-- **The second n=12 floor**: every valid bounding function clears 87 at (12, 18). -/
theorem sc_bound_floor_87 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    87 ≤ f 12 18 := by
  by_cases h : 87 ≤ f 12 18
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 12 18) scMt6T scMt6U :=
      hf scMt6T scMt6U scMt6_steps
    exact scMt6_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 204: the ISA algebra, complete — the cheap omega and the successor call
-- The exhaustive wrapper-word map (all 30 words of length ≤ 4 over {C, W},
-- placeholder-register emission, leak-checked): EVERY word eventually hands control to
-- the register; the word chooses the arguments and the price. The table's two new
-- instructions, pinned: `C·W` compiles SELF-APPLICATION in seventeen fires — the omega
-- shape at nearly half Stage 194's price, with cargo `W` and legible junk — and `W·C·W·C`
-- compiles THE SUCCESSOR CALL: `r (C r) (C r)` — the register executed on its own
-- incremented self, thirty-one fires, every register. The successor call is the
-- C10-relevant primitive: a register that reads numerals now can be handed its own
-- successor as input. The full map lives in the ledger; the remaining 26 words deliver
-- rearrangements of `r`, its wrappings, and X-complex junk — no third novelty.

/-- **The cheap omega**: `C·W` compiles self-application in seventeen fires. -/
theorem sc_cheap_omega (r : SCTerm) :
    RS.SC.StepsN 17 (scFrame (.app .C (.app scW r)))
      (.app (.app (.app r r) (.app .C .C))
        (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))) :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app .C (.app (.app .C .C) r)) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) r) (.app .C .C) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C r (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)) r (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) r) (.app .C .C) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C r (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) r (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C .C) r)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red r (.app .C .C) r))
  (@RS.StepsN.refl RS.SC (.app (.app (.app r r) (.app .C .C)) (.app (.app .C (.app (.app .C .C) r)) (.app .C .C)))))))))))))))))))))

/-- **The successor call**: `W·C·W·C` hands the register its own successor, twice. -/
theorem sc_successor_call (r : SCTerm) :
    RS.SC.StepsN 31 (scFrame (.app scW (.app .C (.app scW (.app .C r)))))
      (.app (.app r (.app .C r)) (.app .C r)) :=
  (RS.StepsN.tail (SCStep.S_red (.app .S scDup) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))
  (RS.StepsN.tail (SCStep.S_red scDup (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app .C (.app (.app .C .C) (.app .C r)))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C r))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C r)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C r) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app .C r) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app .C (.app (.app .C .C) (.app .C r)))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C r))) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app .C r))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C r)) (.app .C r) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C r) (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.C_red (.app (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r)))) (.app .C .C)) (.app .C r) (.app .C r))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C r))) (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C (.app (.app .C .C) (.app .C r))) (.app .C r)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C r) (.app .C (.app (.app .C .C) (.app .C r)))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C r))) (.app .C r) (.app .C r))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C r)) (.app .C r) (.app .C r))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C r) (.app .C r)))
  (RS.StepsN.tail (SCStep.C_red (.app .C r) (.app .C r) (.app .C r))
  (RS.StepsN.tail (SCStep.C_red r (.app .C r) (.app .C r))
  (@RS.StepsN.refl RS.SC (.app (.app r (.app .C r)) (.app .C r))))))))))))))))))))))))))))))))))

-- ## Stage 206: the counting chain — bounded odometers exist, and their fuel is pre-built
-- C10 asks for a live counter; this is the sharpest thing below it, pinned. Iterating the
-- routed successor gives THE COUNTING CHAIN: `scChain n y` is a linear-size machine
-- (3 leaves per increment) that delivers `C^n r` — the n-fold successor of ANY numeral —
-- to any continuation `y` in exactly `2n` fires, the intermediate numerals trailing as
-- legible junk. With `r = C^k S` the continuation receives `C^(k+n) S` on the nose
-- (`sc_iterC_numeral`). Counters exist; what C10 asks, precisely, is whether the chain's
-- fuel (the n nested prefabs, consumed one per increment) can ever be REGROWN by the
-- machine itself. Every piece of an odometer is now pinned except the regrowth.

/-- The n-fold increment prefab: `S (C ·) C` nested. -/
def scChain : Nat → SCTerm → SCTerm
  | 0, y => y
  | n + 1, y => .app (.app .S (.app .C (scChain n y))) .C

/-- The n-fold successor. -/
def scIterC : Nat → SCTerm → SCTerm
  | 0, r => r
  | n + 1, r => .app .C (scIterC n r)

/-- On numerals, iterated successor is numeral addition. -/
theorem sc_iterC_numeral : ∀ n k, scIterC n (scParityReg k) = scParityReg (k + n)
  | 0, _ => rfl
  | n + 1, k => by
      show .app .C (scIterC n (scParityReg k)) = scParityReg (k + (n + 1))
      rw [sc_iterC_numeral n k]
      rfl

/-- One chain stage: two fires, one increment. -/
theorem sc_chain_fire (n : Nat) (y r : SCTerm) :
    RS.SC.StepsN 2 (.app (scChain (n + 1) y) r)
      (.app (.app (scChain n y) (.app .C r)) r) :=
  sc_routed_successor (scChain n y) r

/-- **The counting chain**: `2n` fires deliver the n-fold successor to the continuation,
for every start numeral — the intermediate numerals trail as junk. -/
theorem sc_chain_run : ∀ (n : Nat) (y r : SCTerm),
    ∃ u, RS.SC.Steps (.app (scChain n y) r) u ∧ scUnder (.app y (scIterC n r)) u
  | 0, y, r => ⟨SCTerm.app y r, @RS.Steps.refl RS.SC (SCTerm.app y r), scUnder.refl⟩
  | n + 1, y, r => by
      obtain ⟨u, hu, hunder⟩ := sc_chain_run n y (.app .C r)
      have hsteps := RS.Steps.trans (RS.StepsN.toSteps (sc_chain_fire n y r))
        (scSteps_appL r hu)
      refine ⟨.app u r, hsteps, ?_⟩
      have : scIterC (n + 1) r = scIterC n (.app .C r) := by
        clear hsteps hu hunder u
        induction n with
        | zero => rfl
        | succ m ih =>
            show SCTerm.app .C (scIterC (m + 1) r)
              = SCTerm.app .C (scIterC m (SCTerm.app .C r))
            rw [ih]
      rw [this]
      exact scUnder.app hunder

/-- **The bounded odometer**: for every `n` and `k`, a machine of `3n + 3` leaves plus
the numeral delivers `C^(n+k) S` to the continuation. Counting is free; only REGROWING
the counter is (C10-)hard. -/
theorem sc_bounded_odometer (n k : Nat) (y : SCTerm) :
    ∃ u, RS.SC.Steps (.app (scChain n y) (scParityReg k)) u ∧
      scUnder (.app y (scParityReg (k + n))) u := by
  obtain ⟨u, hu, hunder⟩ := sc_chain_run n y (scParityReg k)
  rw [sc_iterC_numeral n k] at hunder
  exact ⟨u, hu, hunder⟩

-- ## Stage 207: the n=14 mountain — excess 86
-- The n=14 graft neighborhood (seeded by both n=12 species) delivered inside 352 tries:
-- a 14-leaf term whose fully forced 500-step prefix peaks at 366 leaves (step 422),
-- with a 280-leaf off-prefix target eight checked steps past the end. Excess 86; the
-- best-witness ladder reads 12 → 44 → 69 → 86 at n = 8 → 10 → 12 → 14, and the floor
-- family gains f(14,280) ≥ 366. The forced-march technology at march-500: cost still
-- linear in the path.

/-- Fourteen leaves: the n=12 champion with a two-leaf graft in the numeral tail. -/
def scMt7T : SCTerm :=
  .app (.app (.app (.app (.app .C .S) .S) (.app .S .S)) .C)
    (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)

/-- 280 leaves, eight checked steps past the 500-step forced prefix. -/
def scMt7U : SCTerm := (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))

/-- The witnessing path: the full forced march, then eight checked steps. -/
def scMt7Path : List SCTerm := scForcedMarch scMt7T 500 ++
  [(.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))),
   (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C .C)) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))]

section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

#guard scMt7T.leafCount = 14
#guard scMt7U.leafCount = 280
#guard (scForcedMarch scMt7T 500).length = 500

/-- The crossing exists. -/
theorem scMt7_steps : RS.SC.Steps scMt7T scMt7U :=
  scChained_steps scMt7Path scMt7T scMt7U (by decide) (by decide)

/-- **The n=14 mountain**: no path from 14 leaves to 280 leaves stays within 365. -/
theorem scMt7_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 365 scMt7T scMt7U :=
  scForced_mountain (scForcedMarch scMt7T 500) (scForcedMarch_forced 500 scMt7T)
    (by decide) (by decide)

end

/-- **The n=14 floor**: every valid bounding function clears 366 at (14, 280). -/
theorem sc_bound_floor_366 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    366 ≤ f 14 280 := by
  by_cases h : 366 ≤ f 14 280
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 14 280) scMt7T scMt7U :=
      hf scMt7T scMt7U scMt7_steps
    exact scMt7_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 211: the spine dichotomy — every step is a mutation or a call
-- The invariant program's opening theorem. View any term as head-atom plus spine
-- arguments. Then every step does exactly one of two things: (i) MUTATE — the head and
-- the argument list survive, one argument steps in place; or (ii) CALL — the head atom
-- is consumed, the FIRST argument becomes the new program (its head is the new head, its
-- arguments prepend), and the fire's products join the argument list. This is the
-- structural law behind all five walls: nothing returns to head position except by
-- having been argument one — the leftmost branch is the return stack. Head restoration —
-- the heart of C10 — is therefore exactly the question of what a machine can place in
-- its own a₁-chain.

/-- The spine head: the leftmost atom. -/
def scSpineHead : SCTerm → SCTerm
  | .app f _ => scSpineHead f
  | t => t

/-- The spine arguments, left to right. -/
def scSpineArgs : SCTerm → List SCTerm
  | .app f x => scSpineArgs f ++ [x]
  | _ => []

/-- One list element steps in place. -/
inductive scStepAt : List SCTerm → List SCTerm → Prop
  | head {a a' : SCTerm} {l : List SCTerm} :
      RS.SC.step a a' → scStepAt (a :: l) (a' :: l)
  | tail {a : SCTerm} {l l' : List SCTerm} :
      scStepAt l l' → scStepAt (a :: l) (a :: l')

theorem scStepAt_append {l l' m : List SCTerm} (h : scStepAt l l') :
    scStepAt (l ++ m) (l' ++ m) := by
  induction h with
  | head s => exact scStepAt.head s
  | tail _ ih => exact scStepAt.tail ih

theorem scStepAt_last {y y' : SCTerm} (l : List SCTerm) (h : RS.SC.step y y') :
    scStepAt (l ++ [y]) (l ++ [y']) := by
  induction l with
  | nil => exact scStepAt.head h
  | cons a l ih => exact scStepAt.tail ih

/-- **The spine dichotomy**: every step is a mutation (head and argument list survive,
one argument steps) or a call (the first argument becomes the program). -/
theorem sc_spine_dichotomy {t u : SCTerm} (h : RS.SC.step t u) :
    (scSpineHead u = scSpineHead t ∧ scStepAt (scSpineArgs t) (scSpineArgs u)) ∨
    (∃ f g x rest,
      scSpineHead u = scSpineHead f ∧
      ((scSpineHead t = .S ∧ scSpineArgs t = f :: g :: x :: rest ∧
        scSpineArgs u = scSpineArgs f ++ x :: .app g x :: rest) ∨
       (scSpineHead t = .C ∧ scSpineArgs t = f :: g :: x :: rest ∧
        scSpineArgs u = scSpineArgs f ++ x :: g :: rest))) := by
  induction h with
  | S_red f g x =>
      refine .inr ⟨f, g, x, [], rfl, .inl ⟨rfl, ?_, ?_⟩⟩
      · show scSpineArgs (.app (.app (.app .S f) g) x) = [f, g, x]
        simp [scSpineArgs]
      · show scSpineArgs (.app (.app f x) (.app g x))
          = scSpineArgs f ++ [x, .app g x]
        simp [scSpineArgs]
  | C_red f g x =>
      refine .inr ⟨f, g, x, [], rfl, .inr ⟨rfl, ?_, ?_⟩⟩
      · show scSpineArgs (.app (.app (.app .C f) g) x) = [f, g, x]
        simp [scSpineArgs]
      · show scSpineArgs (.app (.app f x) g) = scSpineArgs f ++ [x, g]
        simp [scSpineArgs]
  | @appL t₀ t₀' y h' ih =>
      rcases ih with ⟨hh, hargs⟩ | ⟨f, g, x, rest, hf, hcase⟩
      · exact .inl ⟨hh, scStepAt_append hargs⟩
      · refine .inr ⟨f, g, x, rest ++ [y], hf, ?_⟩
        rcases hcase with ⟨hS, hargs, hargs'⟩ | ⟨hC, hargs, hargs'⟩
        · refine .inl ⟨hS, ?_, ?_⟩
          · show scSpineArgs t₀ ++ [y] = f :: g :: x :: (rest ++ [y])
            rw [hargs]; rfl
          · show scSpineArgs t₀' ++ [y]
              = scSpineArgs f ++ x :: .app g x :: (rest ++ [y])
            rw [hargs']; simp
        · refine .inr ⟨hC, ?_, ?_⟩
          · show scSpineArgs t₀ ++ [y] = f :: g :: x :: (rest ++ [y])
            rw [hargs]; rfl
          · show scSpineArgs t₀' ++ [y]
              = scSpineArgs f ++ x :: g :: (rest ++ [y])
            rw [hargs']; simp
  | appR h' =>
      exact .inl ⟨rfl, scStepAt_last _ h'⟩

/-- **The call lemma**: the machine's next program is always its first argument — the
head changes only by calling `a₁`. -/
theorem sc_call_source {t u : SCTerm} (h : RS.SC.step t u) :
    scSpineHead u = scSpineHead t ∨
    ∃ f rest, scSpineArgs t = f :: rest ∧ scSpineHead u = scSpineHead f := by
  rcases sc_spine_dichotomy h with ⟨hh, _⟩ | ⟨f, g, x, rest, hf, hcase⟩
  · exact .inl hh
  · rcases hcase with ⟨_, hargs, _⟩ | ⟨_, hargs, _⟩
    · exact .inr ⟨f, g :: x :: rest, hargs, hf⟩
    · exact .inr ⟨f, g :: x :: rest, hargs, hf⟩

-- ## Stage 212: head provenance — the return stack, iterated
-- The dichotomy, closed under reduction. For ANY multi-step reduction, the final head
-- atom either survived from the very start (a pure mutation history — all computation
-- argument-internal) or was SUPPLIED BY THE FIRST ARGUMENT of some reachable state: the
-- last call's callee. There is no third source. For recurrent machines this is the
-- return-stack law: a machine that restores its head after calling has necessarily
-- re-supplied that head from its own a₁-chain — the reader does it every period (its
-- consultation product is its next front), and C10 asks whether the re-supplied copy
-- can ever carry an incremented address.

/-- **Head provenance**: over any reduction, the head either survives or is the head of
a first argument of some reachable state. -/
theorem sc_head_provenance {t u : SCTerm} (h : RS.SC.Steps t u) :
    scSpineHead u = scSpineHead t ∨
    ∃ v f rest, RS.SC.Steps t v ∧ scSpineArgs v = f :: rest ∧
      scSpineHead u = scSpineHead f := by
  refine h.rec (motive := fun (a b : SCTerm) _ =>
      scSpineHead b = scSpineHead a ∨
      ∃ v f rest, RS.SC.Steps a v ∧ scSpineArgs v = f :: rest ∧
        scSpineHead b = scSpineHead f) ?_ ?_
  · intro a
    exact .inl rfl
  · intro a b c s rest' ih
    rcases ih with hh | ⟨v, f, fr, hv, hargs, hf⟩
    · rcases sc_call_source s with hs | ⟨f, fr, hargs, hf⟩
      · exact .inl (hh.trans hs)
      · exact .inr ⟨a, f, fr, @RS.Steps.refl RS.SC a, hargs, hh.trans hf⟩
    · exact .inr ⟨v, f, fr, RS.Steps.tail s hv, hargs, hf⟩

-- ## Stage 213: the numeral speed limit — wall six, quantitative
-- Address flow, resolved by a stronger source theorem. `sc_numerals_are_sources`
-- generalizes bits-are-sources to every numeral depth: NO step ever produces a numeral
-- as its result — root fires make double applications, appL-targets would need a
-- produced atom, and appR-targets descend infinitely through the wrap. Numerals exist
-- only where they were written. The corollary is the program's sixth wall, and its first
-- QUANTITATIVE one: the maximum numeral depth in a term grows by AT MOST ONE per fire
-- (`sc_numeral_speed_limit`) — every fresh wrap comes from an atom `C` meeting the
-- x-seat, and one fire has one x-seat. Any C10 odometer is fire-paced: a machine of
-- period p can advance its address by at most p per lap, and every unit of advance
-- costs a mint fire the machine must also afford to regrow.

/-- Numeral recognition: `C^k S ↦ k`. -/
def scIsReg : SCTerm → Option Nat
  | .S => some 0
  | .app .C w => (scIsReg w).map (· + 1)
  | _ => none

/-- **Numerals are sources**: no step produces a numeral. -/
theorem sc_numerals_are_sources : ∀ {t u : SCTerm}, RS.SC.step t u → scIsReg u = none
  | _, _, h => by
      induction h with
      | S_red f g x => rfl
      | C_red f g x => rfl
      | appL h' ih =>
          cases h' <;> rfl
      | @appR t₀ y y' h' ih =>
          cases t₀ with
          | S => rfl
          | C => show (scIsReg y').map (· + 1) = none; rw [ih]; rfl
          | app a b => rfl

/-- Maximum numeral depth occurring in a term. -/
def scMaxReg : SCTerm → Nat
  | .S => 0
  | .C => 0
  | .app f x => max (max (scMaxReg f) (scMaxReg x)) ((scIsReg (.app f x)).getD 0)

/-- A term's own numeral value is at most its max depth. -/
theorem scMaxReg_ge_isReg : ∀ t : SCTerm, (scIsReg t).getD 0 ≤ scMaxReg t
  | .S => Nat.le_refl 0
  | .C => Nat.zero_le 0
  | .app _ _ => Nat.le_max_right _ _

/-- A fresh wrap's value is bounded by its body's depth plus one. -/
theorem sc_wrap_bound (f x : SCTerm) :
    (scIsReg (.app f x)).getD 0 ≤ scMaxReg x + 1 := by
  cases f with
  | S => exact Nat.zero_le _
  | C =>
      show ((scIsReg x).map (· + 1)).getD 0 ≤ scMaxReg x + 1
      cases hx : scIsReg x with
      | none => exact Nat.zero_le _
      | some j =>
          have := scMaxReg_ge_isReg x
          rw [hx] at this
          simpa using Nat.succ_le_succ this
  | app a b => exact Nat.zero_le _

/-- **The numeral speed limit**: one fire advances the maximum numeral depth by at most
one — every fresh wrap costs an atom `C` meeting the x-seat, and a fire has one x-seat. -/
theorem sc_numeral_speed_limit : ∀ {t u : SCTerm}, RS.SC.step t u →
    scMaxReg u ≤ scMaxReg t + 1 := by
  intro t u h
  induction h with
  | S_red f g x =>
      have h1 := sc_wrap_bound f x
      have h2 := sc_wrap_bound g x
      have r1 : scIsReg (SCTerm.app (.app f x) (.app g x)) = none := rfl
      have r2 : scIsReg (SCTerm.app (.app (.app .S f) g) x) = none := rfl
      have r3 : scIsReg (SCTerm.app (.app .S f) g) = none := rfl
      have r4 : scIsReg (SCTerm.app .S f) = none := rfl
      simp only [scMaxReg, r1, r2, r3, r4, Option.getD_none]
      omega
  | C_red f g x =>
      have h1 := sc_wrap_bound f x
      have r1 : scIsReg (SCTerm.app (.app f x) g) = none := rfl
      have r2 : scIsReg (SCTerm.app (.app (.app .C f) g) x) = none := rfl
      have r3 : scIsReg (SCTerm.app (.app .C f) g) = none := rfl
      simp only [scMaxReg, r1, r2, r3, Option.getD_none]
      omega
  | @appL t₀ t₀' y h' ih =>
      have h1 : scIsReg (.app t₀' y) = none := by
        cases h' <;> rfl
      have h2 : (scIsReg (.app t₀ y)).getD 0 ≤ scMaxReg (.app t₀ y) :=
        scMaxReg_ge_isReg _
      simp only [scMaxReg, h1, Option.getD_none] at *
      omega
  | @appR t₀ y y' h' ih =>
      have h1 : scIsReg (.app t₀ y') = none := by
        cases t₀ with
        | S => rfl
        | C =>
            show (scIsReg y').map (· + 1) = none
            rw [sc_numerals_are_sources h']
            rfl
        | app a b => rfl
      simp only [scMaxReg, h1, Option.getD_none] at *
      omega

/-- Over a counted reduction, numeral depth grows at most linearly in the fire count. -/
theorem sc_numeral_speed_limit_run : ∀ {n : Nat} {t u : SCTerm},
    RS.SC.StepsN n t u → scMaxReg u ≤ scMaxReg t + n := by
  intro n t u h
  refine h.rec (motive := fun (n : Nat) (a b : SCTerm) _ =>
      scMaxReg b ≤ scMaxReg a + n) ?_ ?_
  · intro a
    exact Nat.le_refl _
  · intro m a b c s rest ih
    have := sc_numeral_speed_limit s
    omega

-- ## Stage 214: the cargo law — the rightmost argument survives every fire
-- A positional corollary of the dichotomy, and the theorem behind every FIFO machine in
-- the program. The rightmost spine argument of any term survives every step: usually
-- verbatim in last position, sometimes stepped in place, and in exactly one case
-- displaced — a BOTTOM CALL, a call whose frame consumes the entire argument list
-- (arity exactly three), which slides the old cargo to second-to-last and installs the
-- call's product as the new last. Cargo is never erased and never skipped: a machine
-- must burn down to arity three to touch its own tail — which is precisely how the
-- biodegradable word machines (Stage 148) always worked, now as a theorem.

theorem scStepAt_snoc : ∀ {l m : List SCTerm} {y : SCTerm},
    scStepAt (l ++ [y]) m →
    (∃ l', m = l' ++ [y] ∧ scStepAt l l') ∨
    (∃ y' : SCTerm, RS.SC.step y y' ∧ m = l ++ [y']) := by
  intro l
  induction l with
  | nil =>
      intro m y h
      cases h with
      | head s => exact .inr ⟨_, s, rfl⟩
      | tail h' => cases h'
  | cons a l₀ ih =>
      intro m y h
      cases h with
      | head s => exact .inl ⟨_ :: l₀, rfl, scStepAt.head s⟩
      | tail h' =>
          rcases ih h' with ⟨l', rfl, hl⟩ | ⟨y', hy, rfl⟩
          · exact .inl ⟨a :: l', rfl, scStepAt.tail hl⟩
          · exact .inr ⟨y', hy, rfl⟩

/-- **The cargo law**: the rightmost spine argument survives every fire — verbatim in
last position, stepped in place, or (bottom call only, arity exactly three) displaced
one slot with the call's product installed after it. -/
theorem sc_cargo_law {t u : SCTerm} (h : RS.SC.step t u) {pre : List SCTerm}
    {y : SCTerm} (hargs : scSpineArgs t = pre ++ [y]) :
    (∃ pre', scSpineArgs u = pre' ++ [y]) ∨
    (∃ (pre' : List SCTerm) (y' : SCTerm),
      RS.SC.step y y' ∧ scSpineArgs u = pre' ++ [y']) ∨
    (∃ f g w, pre = [f, g] ∧ scSpineArgs u = scSpineArgs f ++ [y, w]) := by
  rcases sc_spine_dichotomy h with ⟨_, hstep⟩ | ⟨f, g, x, rest, _, hcase⟩
  · rw [hargs] at hstep
    rcases scStepAt_snoc hstep with ⟨l', hm, _⟩ | ⟨y', hy, hm⟩
    · exact .inl ⟨l', hm⟩
    · exact .inr (.inl ⟨_, y', hy, hm⟩)
  · have hargst : scSpineArgs t = f :: g :: x :: rest :=
      hcase.elim (fun hc => hc.2.1) (fun hc => hc.2.1)
    obtain ⟨w, hu⟩ : ∃ w, scSpineArgs u = scSpineArgs f ++ x :: w :: rest :=
      hcase.elim (fun hc => ⟨.app g x, hc.2.2⟩) (fun hc => ⟨g, hc.2.2⟩)
    rcases List.eq_nil_or_concat rest with hrest | ⟨zs, z, hrest⟩
    · subst hrest
      have h3 : pre ++ [y] = [f, g] ++ [x] := by
        rw [← hargs, hargst]
        rfl
      have hlen : pre.length = 2 := by
        have h4 := congrArg List.length h3
        simp at h4
        omega
      obtain ⟨hpre, hyx⟩ := List.append_inj h3 (by simp [hlen])
      have hy : y = x := by simpa using hyx
      subst hy
      exact .inr (.inr ⟨f, g, w, hpre, by rw [hu]⟩)
    · subst hrest
      have h3 : pre ++ [y] = (f :: g :: x :: zs) ++ [z] := by
        rw [← hargs, hargst]
        simp
      have hyz : y = z := by
        have hlen : pre.length = (f :: g :: x :: zs).length := by
          have := congrArg List.length h3
          simp at this
          simpa using this
        obtain ⟨_, hy⟩ := List.append_inj h3 hlen
        simpa using hy
      subst hyz
      refine .inl ⟨scSpineArgs f ++ x :: w :: zs, ?_⟩
      rw [hu]
      simp

-- ## Stage 215: the stamp — one fire wraps the x-seat in any prefab
-- The write-half primitive the tag step needs, and the common generalization of the
-- successor (Stage 201) and the assembler: `S f g x ⟶ (f x) (g x)` read as an
-- INSTRUCTION says the prefab `g` STAMPS the x-seat — `g = C` mints numeral successors,
-- `g = C C` mints CELLS (`sc_cell_mint`), any `g` mints `g`-applications — with the
-- continuation `f` receiving the raw operand beside the stamped copy. Rotation status,
-- from the cargo law plus the pinned traversal: the READ half of the identity tag step
-- exists (scBWord traversal delivers word contents as FIFO arguments); the WRITE half is
-- cell-stamping arguments back into a chain, for which this is the per-symbol fire. The
-- remaining engineering is the walk: a head that stamps each argument in turn and folds
-- the stamped cells into a word — the rotator sweep (24,036 heads, zero) says that walk
-- exceeds seven leaves, not that it is walled.

/-- **The stamp**: one fire wraps the x-seat in any prefab, continuation alongside. -/
theorem sc_stamp (f g x : SCTerm) :
    RS.SC.step (.app (.app (.app .S f) g) x) (.app (.app f x) (.app g x)) :=
  SCStep.S_red f g x

/-- **The cell mint**: stamping with `C C` builds a cell of the operand — the write-half
of the tag step, one fire per symbol. -/
theorem sc_cell_mint (f x : SCTerm) :
    RS.SC.step (.app (.app (.app .S f) (.app .C .C)) x)
      (.app (.app f x) (.app (.app .C .C) x)) :=
  SCStep.S_red f (.app .C .C) x

-- ## Stage 217: the suffix law — no overtaking on the spine
-- The fueled-walk sweep was chasing an impossible shape, and the impossibility is the
-- theorem. Any argument-list suffix lying beyond the call frame (the first three
-- arguments) is untouchable: a step either leaves it verbatim — same elements, same
-- order, same distance from the end — or steps ONE of its elements in place. Products
-- never migrate rightward past surviving material; the unread queue is sacred; stamped
-- output accumulating "behind" the queue cannot exist. Walk architectures are therefore
-- forced onto the scBWord chassis — queue in the head-chain, products appended by the
-- per-cell bottom calls — which is precisely the one machine family in the program that
-- already does both halves. The walk's remaining freedom is one dimension: the arm
-- supply.

theorem scStepAt_split : ∀ {pre suf m : List SCTerm},
    scStepAt (pre ++ suf) m →
    (∃ pre', m = pre' ++ suf ∧ scStepAt pre pre') ∨
    (∃ suf', m = pre ++ suf' ∧ scStepAt suf suf') := by
  intro pre
  induction pre with
  | nil =>
      intro suf m h
      exact .inr ⟨m, rfl, h⟩
  | cons a pre₀ ih =>
      intro suf m h
      cases h with
      | head s => exact .inl ⟨_ :: pre₀, rfl, scStepAt.head s⟩
      | tail h' =>
          rcases ih h' with ⟨pre', rfl, hp⟩ | ⟨suf', rfl, hs⟩
          · exact .inl ⟨a :: pre', rfl, scStepAt.tail hp⟩
          · exact .inr ⟨suf', rfl, hs⟩

/-- **The suffix law**: an argument suffix beyond the call frame survives every step —
verbatim, or with one element stepped in place. No product ever overtakes it. -/
theorem sc_suffix_law {t u : SCTerm} (h : RS.SC.step t u) {pre suf : List SCTerm}
    (hargs : scSpineArgs t = pre ++ suf) (hlen : 3 ≤ pre.length) :
    ∃ pre', (scSpineArgs u = pre' ++ suf) ∨
      (∃ suf', scStepAt suf suf' ∧ scSpineArgs u = pre' ++ suf') := by
  rcases sc_spine_dichotomy h with ⟨_, hstep⟩ | ⟨f, g, x, rest, _, hcase⟩
  · rw [hargs] at hstep
    rcases scStepAt_split hstep with ⟨pre', hm, _⟩ | ⟨suf', hm, hs⟩
    · exact ⟨pre', .inl hm⟩
    · exact ⟨pre, .inr ⟨suf', hs, hm⟩⟩
  · have hargst : scSpineArgs t = f :: g :: x :: rest :=
      hcase.elim (fun hc => hc.2.1) (fun hc => hc.2.1)
    obtain ⟨w, hu⟩ : ∃ w, scSpineArgs u = scSpineArgs f ++ x :: w :: rest :=
      hcase.elim (fun hc => ⟨.app g x, hc.2.2⟩) (fun hc => ⟨g, hc.2.2⟩)
    have h3 : f :: g :: x :: rest = pre ++ suf := by rw [← hargst, hargs]
    match pre, hlen with
    | [a, b, c], _ =>
        have : f = a ∧ g = b ∧ x = c ∧ rest = suf := by
          simpa using h3
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact ⟨scSpineArgs f ++ [x, w], .inl (by rw [hu]; simp)⟩
    | a :: b :: c :: d :: pre₀, _ =>
        have : f = a ∧ g = b ∧ x = c ∧ rest = (d :: pre₀) ++ suf := by
          simpa using h3
        obtain ⟨rfl, rfl, rfl, hrest⟩ := this
        refine ⟨scSpineArgs f ++ x :: w :: d :: pre₀, .inl ?_⟩
        rw [hu, hrest]
        simp

-- ## Stage 218: the pass-through word — one fire per symbol, the arm conserved
-- The arm-supply search ended in one C_red: the PASS-THROUGH CELL `C M W` fires on any
-- arm `A` as `(C M W) A ⟶ (M A) W` — the arm hands through to the next cell untouched
-- and the symbol appends behind it. A word stored as nested C-pairs (`scCWord`) therefore
-- unrolls at ONE fire per symbol on a SINGLE conserved arm — against the Stage 148
-- chassis's seven fires and one consumed arm per symbol — and the symbols emerge in
-- rotation order: the front of the stored word lands rightmost. Read-half of the tag
-- step, final form. The arm-supply dimension is closed: nothing is consumed. What
-- remains of the identity tag machine is only the loop: an end-marker that re-packs
-- emitted arguments into a fresh C-word — the walk, now with its cost floor known
-- (one fire per symbol is optimal; the pass-through achieves it).

/-- A word as nested pass-through cells. -/
def scCWord : List SCTerm → SCTerm → SCTerm
  | [], E => E
  | W :: ws, E => .app (.app .C (scCWord ws E)) W

/-- Left-application of a list of arguments. -/
def scAppList : SCTerm → List SCTerm → SCTerm
  | t, [] => t
  | t, w :: ws => scAppList (.app t w) ws

/-- **The pass-through cell**: one fire; the arm survives, the symbol appends. -/
theorem sc_passthrough (M W A : SCTerm) :
    RS.SC.step (.app (.app (.app .C M) W) A) (.app (.app M A) W) :=
  SCStep.C_red M W A

/-- Reversed unroll target: symbols emerge front-to-rightmost. -/
def scUnrolled (E A : SCTerm) : List SCTerm → SCTerm
  | [] => .app E A
  | W :: ws => .app (scUnrolled E A ws) W

/-- **The one-arm traversal**: a k-symbol word unrolls in exactly k fires on one
conserved arm, front symbol landing rightmost — rotation order. -/
theorem sc_cword_run : ∀ (ws : List SCTerm) (E A : SCTerm),
    RS.SC.StepsN ws.length (.app (scCWord ws E) A) (scUnrolled E A ws)
  | [], E, A => @RS.StepsN.refl RS.SC (.app E A)
  | W :: ws, E, A => by
      show RS.SC.StepsN (ws.length + 1) _ _
      exact RS.StepsN.tail (sc_passthrough (scCWord ws E) W A)
        (scStepsN_appL W (sc_cword_run ws E A))

-- ## Stage 220: the burn — the reader's storage reads itself back
-- Stage 179 called the reader's junk C-shelled register storage; Stage 218 identified
-- the shell as a pass-through cell; this stage certifies the consequence: THE STORAGE IS
-- LIVE. Three junk blocks applied to each other ignite — the first fire is the
-- pass-through, two more expose the stored register in head position, and the fourth
-- fire is a CONSULTATION: the register `S S C` fires on stored material. The burn does
-- not decay: probe-traced, the stream metabolizes — registers consult, fresh cells form
-- around junk pairs (second-order storage), and the configuration grows reader-like.
-- The alternator's burn phase exists; grow and burn are two behaviors of one medium.

/-- **The ignition**: three junk blocks ignite in four fires — pass-through, register
exposure, and the stored register's consultation fire. -/
theorem sc_junk_ignition :
    RS.SC.StepsN 4 (.app (.app scRdrJ scRdrJ) scRdrJ)
      (.app (.app (.app (.app (.app .S (.app .C scRdrReg))
        (.app .C (.app .C scRdrReg))) scRdrJ) (.app .C scRdrReg)) scRdrJ) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scRdrP (.app .C scRdrReg) scRdrJ))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scRdrReg) (.app .C scRdrReg) scRdrJ)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ (.app .C scRdrReg))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app .C scRdrReg)))))
  (@RS.StepsN.refl RS.SC _)))))

/-- The junk block is a pass-through cell: one fire unloads it onto any arm. -/
theorem sc_junk_is_cell (A : SCTerm) :
    RS.SC.step (.app scRdrJ A) (.app (.app scRdrP A) (.app .C scRdrReg)) :=
  SCStep.C_red scRdrP (.app .C scRdrReg) A

-- ## Stage 222: the pulse, pinned — the toolkit's fourth recurrence technology
-- The burn's period-12 wave decodes into a VERBATIM-PERIODIC family after all — the
-- front detector missed it because the growth is mid-spine (before the conserved tail,
-- exactly as the cargo law dictates). The family: `scPulse m` is the spine
-- `S · PRE · BLOCK^m · SUF` over the reader's junk vocabulary, with the 67-leaf block
-- `[C r, C J J, C (C (C r) J) J]`. Pinned: the ignition lands on `scPulse 0` (fire 4 —
-- the Stage 220 target IS the pulse's phase zero), twelve more fires reach `scPulse 1`
-- (`sc_pulse_entry`), and the CORE LAW — twelve fires grow one block inside a six-
-- argument window, everything beyond riding by the new `scStepsN_appList` lift — gives
-- `scPulse (m+1) ⟶¹² scPulse (m+2)` for every m (`sc_pulse_law`). Corollary: the junk
-- medium's burn is an ETERNAL WAVE (`sc_burn_wave`: three junk blocks reach every pulse
-- phase). Periodic drift joins verbatim, cyclic, and graded recurrence as certified
-- technology — and the alternator's burn phase is now a pinned persistent process.

/-- `StepsN` under any rider list. -/
theorem scStepsN_appList {n : Nat} {t t' : SCTerm} (l : List SCTerm)
    (h : RS.SC.StepsN n t t') :
    RS.SC.StepsN n (scAppList t l) (scAppList t' l) := by
  induction l generalizing t t' with
  | nil => exact h
  | cons w ws ih => exact ih (scStepsN_appL w h)

theorem scAppList_append : ∀ (l₁ l₂ : List SCTerm) (t : SCTerm),
    scAppList t (l₁ ++ l₂) = scAppList (scAppList t l₁) l₂
  | [], _, _ => rfl
  | _ :: l₁, l₂, _ => scAppList_append l₁ l₂ _

/-- The pulse's fixed prelude arguments. -/
def scBurnPre : List SCTerm :=
  [.app .C scRdrReg, .app .C (.app .C scRdrReg), scRdrJ]

/-- The 67-leaf pulse block. -/
def scBurnBlock : List SCTerm :=
  [.app .C scRdrReg, .app (.app .C scRdrJ) scRdrJ,
   .app (.app .C (.app (.app .C (.app .C scRdrReg)) scRdrJ)) scRdrJ]

/-- The pulse's conserved tail. -/
def scBurnSuf : List SCTerm := [.app .C scRdrReg, scRdrJ]

def scBurnArgs : Nat → List SCTerm
  | 0 => scBurnSuf
  | m + 1 => scBurnBlock ++ scBurnArgs m

/-- The pulse family: `S · PRE · BLOCK^m · SUF`. -/
def scPulseW (m : Nat) : SCTerm := scAppList .S (scBurnPre ++ scBurnArgs m)

/-- The ignition target is the pulse's phase zero. -/
theorem sc_ignition_is_pulse :
    RS.SC.StepsN 4 (.app (.app scRdrJ scRdrJ) scRdrJ) (scPulseW 0) :=
  sc_junk_ignition

/-- Twelve fires from phase zero to phase one. -/
theorem sc_pulse_entry : RS.SC.StepsN 12 (scPulseW 0) (scPulseW 1) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C scRdrReg) (.app .C (.app .C scRdrReg)) scRdrJ)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ (.app (.app .C (.app .C scRdrReg)) scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app (.app .C (.app .C scRdrReg)) scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C (.app .C scRdrReg)) scRdrJ) (.app .C (.app (.app .C (.app .C scRdrReg)) scRdrJ)) scRdrJ)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scRdrReg) scRdrJ scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red scRdrJ (.app .C scRdrJ) scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrP (.app .C scRdrReg) scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scRdrReg) (.app .C scRdrReg) scRdrJ))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ (.app .C scRdrReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app .C scRdrReg))))))))
  (@RS.StepsN.refl RS.SC (scPulseW 1))))))))))))))

/-- **The core law**: twelve fires grow one block inside the six-argument window. -/
theorem sc_pulse_core :
    RS.SC.StepsN 12 (scAppList .S (scBurnPre ++ scBurnBlock))
      (scAppList .S (scBurnPre ++ (scBurnBlock ++ scBurnBlock))) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C scRdrReg) (.app .C (.app .C scRdrReg)) scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ (.app (.app .C (.app .C scRdrReg)) scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app (.app .C (.app .C scRdrReg)) scRdrJ))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C (.app .C scRdrReg)) scRdrJ) (.app .C (.app (.app .C (.app .C scRdrReg)) scRdrJ)) scRdrJ))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scRdrReg) scRdrJ scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C scRdrJ))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red scRdrJ (.app .C scRdrJ) scRdrJ)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrP (.app .C scRdrReg) scRdrJ))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scRdrReg) (.app .C scRdrReg) scRdrJ)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scRdrReg scRdrJ (.app .C scRdrReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S .C (.app .C scRdrReg)))))))))
  (@RS.StepsN.refl RS.SC (scAppList .S (scBurnPre ++ (scBurnBlock ++ scBurnBlock))))))))))))))))

/-- **The pulse law**: every phase reaches the next in twelve fires. -/
theorem sc_pulse_law (m : Nat) :
    RS.SC.StepsN 12 (scPulseW (m + 1)) (scPulseW (m + 2)) := by
  have h := scStepsN_appList (scBurnArgs m) sc_pulse_core
  rw [← scAppList_append, ← scAppList_append] at h
  show RS.SC.StepsN 12 (scAppList .S (scBurnPre ++ (scBurnBlock ++ scBurnArgs m)))
    (scAppList .S (scBurnPre ++ (scBurnBlock ++ (scBurnBlock ++ scBurnArgs m))))
  rw [show scBurnPre ++ (scBurnBlock ++ scBurnArgs m)
      = (scBurnPre ++ scBurnBlock) ++ scBurnArgs m from by simp,
    show scBurnPre ++ (scBurnBlock ++ (scBurnBlock ++ scBurnArgs m))
      = (scBurnPre ++ (scBurnBlock ++ scBurnBlock)) ++ scBurnArgs m from by simp]
  exact h

/-- **The eternal wave**: three junk blocks reach every pulse phase — the burn is a
pinned persistent process. -/
theorem sc_burn_wave : ∀ m, RS.SC.Steps (.app (.app scRdrJ scRdrJ) scRdrJ) (scPulseW m)
  | 0 => RS.StepsN.toSteps sc_ignition_is_pulse
  | 1 => RS.Steps.trans (RS.StepsN.toSteps sc_ignition_is_pulse)
      (RS.StepsN.toSteps sc_pulse_entry)
  | m + 2 => RS.Steps.trans (sc_burn_wave (m + 1))
      (RS.StepsN.toSteps (sc_pulse_law m))

-- ## Stage 223: the alternator, coexistence form — grow and burn in one term
-- Both alternator phases are pinned waves; the two-clocks chassis holds them together.
-- `S · Front · (J J J)` reaches `S · (Front·Jⁿ) · (pulse m)` for EVERY n and m: one term
-- in which the reader writes storage forever while a burn wave consumes storage forever,
-- schedule-interleaved at will. This is the alternator's COEXISTENCE form — C8-final's
-- machinery demonstrated jointly. The FEEDING form (the grow-phase's own junk igniting)
-- reduces, by the probes of this stage, to exactly one missing mechanism: FRONT DEATH.
-- In-place ignition is impossible (a junk block is an inert two-argument cell until it
-- reaches head position), the immortal reader never yields the head, and the mortal-
-- reader candidate (bit `C C`) turns out to be a third wave rather than a corpse. The
-- alternator's remaining gap is a front that expires — the fate machine's halt, inside
-- a reader — and that is a design target with both endpoint technologies pinned.

/-- **The alternator, coexistence form**: the chassis holds an eternal writer beside an
eternal burner — every joint phase `(n, m)` is reachable. -/
theorem sc_alternator_coexist (n m : Nat) :
    RS.SC.Steps
      (.app (.app .S scRdrFront) (.app (.app scRdrJ scRdrJ) scRdrJ))
      (.app (.app .S (scReader n)) (scPulseW m)) :=
  sc_two_clocks
    (show RS.SC.Steps scRdrFront (scReader n) from by
      have h : ∀ k, RS.SC.Steps scRdrFront (scReader k) := by
        intro k
        induction k with
        | zero => exact @RS.Steps.refl RS.SC scRdrFront
        | succ j ih => exact RS.Steps.trans ih (scReader_step j)
      exact h n)
    (sc_burn_wave m)

-- ## Stage 224: the ouroboros — the front that writes its storage and then eats it
-- FRONT DEATH, found at three leaves. Put the register `ρ = S (S S)` in the reader
-- frame: the first fire WRITES the junk block (the reader's own write mechanism,
-- verbatim); the register's consultations then route that block leftward — `ρ`'s fire
-- duplicates the junk into operator position — and at fire ten THE WRITTEN BLOCK TAKES
-- THE HEAD; fire eleven unloads its stored payload. One 24-leaf term: grow feeds burn.
-- The alternator's feeding form exists — not as two coupled machines but as one machine
-- whose register calls its own storage. C8-final's last mechanism, pinned; probe-traced
-- past the pin, the burn metabolizes onward (a third wave, growing through 400 leaves).

def scOuroReg : SCTerm := .app .S (.app .S .S)

def scOuroP : SCTerm :=
  .app (.app .C (.app .C scOuroReg)) (.app .C scOuroReg)

def scOuroJ : SCTerm := .app (.app .C scOuroP) (.app .C scOuroReg)

/-- The ouroboros front: the reader frame over `S (S S)`. -/
def scOuro : SCTerm :=
  .app (.app (.app .S scOuroP) (.app .C scOuroP)) (.app .C scOuroReg)

/-- **The write beat**: the first fire writes the junk block, verbatim reader mechanics. -/
theorem sc_ouro_writes :
    RS.SC.step scOuro (.app (.app scOuroP (.app .C scOuroReg)) scOuroJ) :=
  SCStep.S_red scOuroP (.app .C scOuroP) (.app .C scOuroReg)

/-- **The ouroboros**: eleven fires — the block written at fire one takes the head at
fire ten and unloads at fire eleven. Grow feeds burn in one term. -/
theorem sc_ouroboros :
    RS.SC.StepsN 11 scOuro
      (.app (.app (.app (.app scOuroP (.app .C scOuroReg)) (.app .C scOuroReg))
        (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))
          scOuroJ))
        (.app (.app (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg)))
          (.app (.app (.app .C scOuroReg)
            (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ))) :=
  (RS.StepsN.tail (SCStep.S_red scOuroP (.app .C scOuroP) (.app .C scOuroReg))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C scOuroReg) (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) scOuroJ))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .S .S) scOuroJ (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.S_red (.app scOuroJ (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red scOuroP (.app .C scOuroReg) (.app .C scOuroReg))))
  (@RS.StepsN.refl RS.SC _))))))))))))

-- ## Stage 225: the ouroboros wave — the medium's third wave, pinned
-- The post-splice burn templates exactly like the pulse: `scOuroWave m` is the spine
-- `C · PRE · BLOCK^m · SUF` over the ouroboros vocabulary, BLOCK a 160-leaf quadruple,
-- period SIXTEEN fires. Same recipe as Stage 222: forty concrete fires from the
-- ouroboros seed to phase one (`sc_ouroWave_entry` — the write, the feeding, and the
-- first full period in one chain), a sixteen-fire core law in an eight-argument window
-- (`sc_ouroWave_core`), the rider lift, and every phase reachable (`sc_ouro_eternal`).
-- All three observed behaviors of the junk medium are now certified processes: the
-- reader wave (period 7, verbatim), the burn pulse (period 12, drift), and the
-- ouroboros wave (period 16, drift) — one substance, three pinned metabolisms, and the
-- machine that writes its own food is immortal after all: it eats and GROWS.

def scOuroPre : List SCTerm := [scOuroReg,
   (.app (.app .C scOuroReg) (.app .C scOuroReg)),
   (.app .C scOuroReg),
   (.app .C scOuroReg)]

/-- The 160-leaf wave block. -/
def scOuroBlock : List SCTerm := [(.app (.app (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))) (.app .C scOuroReg)),
   (.app (.app .C scOuroReg) (.app .C scOuroReg)),
   (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))),
   (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))]

def scOuroSuf : List SCTerm := [(.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))),
   (.app (.app (.app .C scOuroReg) (.app (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)))),
   (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ),
   (.app (.app (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ))]

def scOuroArgs : Nat → List SCTerm
  | 0 => scOuroSuf
  | m + 1 => scOuroBlock ++ scOuroArgs m

/-- The ouroboros wave family: `C · PRE · BLOCK^m · SUF`. -/
def scOuroWave (m : Nat) : SCTerm := scAppList .C (scOuroPre ++ scOuroArgs m)

/-- Forty fires from the ouroboros seed to the wave's phase one — write, feed, burn,
and the first full period in one chain. -/
theorem sc_ouroWave_entry : RS.SC.StepsN 40 scOuro (scOuroWave 1) :=
  (RS.StepsN.tail (SCStep.S_red scOuroP (.app .C scOuroP) (.app .C scOuroReg))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C scOuroReg) (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.S_red (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) scOuroJ))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .S .S) scOuroJ (.app .C scOuroReg)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.S_red (.app scOuroJ (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app scOuroJ (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) scOuroJ))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red scOuroP (.app .C scOuroReg) (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scOuroReg) (.app .C scOuroReg) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app .C scOuroReg)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))) (.app .C scOuroReg)))))))))
  (@RS.StepsN.refl RS.SC (scOuroWave 1))))))))))))))))))))))))))))))))))))))))))

/-- **The core law**: sixteen fires grow one block in an eight-argument window. -/
theorem sc_ouroWave_core :
    RS.SC.StepsN 16 (scAppList .C (scOuroPre ++ scOuroBlock))
      (scAppList .C (scOuroPre ++ (scOuroBlock ++ scOuroBlock))) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg)))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app (.app (.app (.app .C scOuroReg) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg)))) (.app .C scOuroReg))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scOuroReg (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app .S .S) (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .S (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)))))))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg)) (.app (.app .C scOuroReg) (.app (.app (.app .C scOuroReg) (.app (.app .C scOuroReg) (.app .C scOuroReg))) (.app .C scOuroReg))) (.app .C scOuroReg)))))))))
  (@RS.StepsN.refl RS.SC (scAppList .C (scOuroPre ++ (scOuroBlock ++ scOuroBlock))))))))))))))))))))

/-- **The wave law**: every phase to the next in sixteen fires. -/
theorem sc_ouroWave_law (m : Nat) :
    RS.SC.StepsN 16 (scOuroWave (m + 1)) (scOuroWave (m + 2)) := by
  have h := scStepsN_appList (scOuroArgs m) sc_ouroWave_core
  rw [← scAppList_append, ← scAppList_append] at h
  show RS.SC.StepsN 16 (scAppList .C (scOuroPre ++ (scOuroBlock ++ scOuroArgs m)))
    (scAppList .C (scOuroPre ++ (scOuroBlock ++ (scOuroBlock ++ scOuroArgs m))))
  rw [show scOuroPre ++ (scOuroBlock ++ scOuroArgs m)
      = (scOuroPre ++ scOuroBlock) ++ scOuroArgs m from by simp,
    show scOuroPre ++ (scOuroBlock ++ (scOuroBlock ++ scOuroArgs m))
      = (scOuroPre ++ (scOuroBlock ++ scOuroBlock)) ++ scOuroArgs m from by simp]
  exact h

/-- **The eternal ouroboros**: the self-eating front reaches every wave phase. -/
theorem sc_ouro_eternal : ∀ m, RS.SC.Steps scOuro (scOuroWave (m + 1))
  | 0 => RS.StepsN.toSteps sc_ouroWave_entry
  | m + 1 => RS.Steps.trans (sc_ouro_eternal m)
      (RS.StepsN.toSteps (sc_ouroWave_law m))

-- ## Stage 228: the waves are numeral-free — no-deepening, first pinned instances
-- The bestiary said the medium copies but never counts; here that becomes theorem for
-- every pinned wave. Spine nodes over a non-`C`-atom head are never numerals, so a
-- numeral-free head with numeral-free arguments stays numeral-free under application
-- (`scMaxReg_appList_zero`); the wave families are explicit lists over a numeral-free
-- vocabulary, so induction over phases gives `scMaxReg (scPulseW m) = 0` and
-- `scMaxReg (scOuroWave m) = 0` for EVERY m. The eternal processes of this calculus run
-- at numeral depth zero, forever — the speed limit's budget of one deepening per fire is
-- never spent. C10's no-deepening invariant has its first two certified cases, covering
-- every pinned eternal machine of the medium.

/-- A numeral-free head with numeral-free arguments stays numeral-free. -/
theorem scMaxReg_appList_zero : ∀ (l : List SCTerm) (t : SCTerm),
    (t = .S ∨ ∃ a b, t = .app a b) → scMaxReg t = 0 →
    (∀ x ∈ l, scMaxReg x = 0) →
    scMaxReg (scAppList t l) = 0
  | [], _, _, ht0, _ => ht0
  | a :: l, t, ht, ht0, hl => by
      have ha : scMaxReg a = 0 := hl a List.mem_cons_self
      have hIsReg : scIsReg (.app t a) = none := by
        rcases ht with rfl | ⟨f, g, rfl⟩ <;> rfl
      have h0 : scMaxReg (.app t a) = 0 := by
        show max (max (scMaxReg t) (scMaxReg a)) ((scIsReg (.app t a)).getD 0) = 0
        rw [hIsReg, ht0, ha]
        rfl
      exact scMaxReg_appList_zero l (.app t a) (.inr ⟨t, a, rfl⟩) h0
        (fun x hx => hl x (List.mem_cons_of_mem a hx))

theorem scBurnArgs_numeral_free : ∀ m, ∀ x ∈ scBurnArgs m, scMaxReg x = 0
  | 0, x, hx => by
      have : ∀ y ∈ scBurnSuf, scMaxReg y = 0 := by decide
      exact this x hx
  | m + 1, x, hx => by
      rcases List.mem_append.mp hx with h | h
      · have : ∀ y ∈ scBurnBlock, scMaxReg y = 0 := by decide
        exact this x h
      · exact scBurnArgs_numeral_free m x h

/-- **The pulse is numeral-free at every phase.** -/
theorem sc_pulse_numeral_free (m : Nat) : scMaxReg (scPulseW m) = 0 := by
  refine scMaxReg_appList_zero _ .S (.inl rfl) rfl ?_
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · have : ∀ y ∈ scBurnPre, scMaxReg y = 0 := by decide
    exact this x h
  · exact scBurnArgs_numeral_free m x h

theorem scOuroArgs_numeral_free : ∀ m, ∀ x ∈ scOuroArgs m, scMaxReg x = 0
  | 0, x, hx => by
      have : ∀ y ∈ scOuroSuf, scMaxReg y = 0 := by decide
      exact this x hx
  | m + 1, x, hx => by
      rcases List.mem_append.mp hx with h | h
      · have : ∀ y ∈ scOuroBlock, scMaxReg y = 0 := by decide
        exact this x h
      · exact scOuroArgs_numeral_free m x h

/-- **The ouroboros wave is numeral-free at every phase.** -/
theorem sc_ouroWave_numeral_free (m : Nat) : scMaxReg (scOuroWave m) = 0 := by
  have hargs : ∀ x ∈ scOuroPre ++ scOuroArgs m, scMaxReg x = 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · have : ∀ y ∈ scOuroPre, scMaxReg y = 0 := by decide
      exact this x h
    · exact scOuroArgs_numeral_free m x h
  show scMaxReg (scAppList .C (scOuroPre ++ scOuroArgs m)) = 0
  cases hl : scOuroPre ++ scOuroArgs m with
  | nil => rfl
  | cons a rest =>
      have ha : scMaxReg a = 0 := hargs a (hl ▸ List.mem_cons_self)
      have hIsReg : scIsReg (.app .C a) = none := by
        have : a = scOuroReg := by
          have := congrArg (List.head?) hl
          simp [scOuroPre] at this ⊢
          exact this.symm
        rw [this]
        rfl
      have h0 : scMaxReg (.app .C a) = 0 := by
        show max (max (scMaxReg .C) (scMaxReg a)) ((scIsReg (.app .C a)).getD 0) = 0
        rw [hIsReg, ha]
        rfl
      show scMaxReg (scAppList (.app .C a) rest) = 0
      exact scMaxReg_appList_zero rest (.app .C a) (.inr ⟨.C, a, rfl⟩) h0
        (fun x hx => hargs x (hl ▸ List.mem_cons_of_mem a hx))

-- ## Stage 229: the carrier theorem — any depth rides forever; only deepening is forbidden
-- The chapter's capstone calibration. Numeral registers cannot POWER eternity (the
-- reader-frame halts on every pure numeral — flips have no engine), but eternity can
-- CARRY numerals: the odd parity orbits hold their numeral verbatim at every phase, and
-- here that is quantitative — `scMaxReg (scParityOrbT k) = k` for every k. Together with
-- Stage 228: the medium's eternal processes realize numeral depth k for EVERY k, held
-- constant forever; across all pinned machines and 3.5 million probes, depth never
-- grows along any run. C10's final calibration: carrying is free at every level,
-- deepening has never been seen, and the speed limit prices it at one fire per level.

theorem scIsReg_parityReg : ∀ k, scIsReg (scParityReg k) = some k
  | 0 => rfl
  | k + 1 => by
      show (scIsReg (scParityReg k)).map (· + 1) = some (k + 1)
      rw [scIsReg_parityReg k]
      rfl

theorem scMaxReg_parityReg : ∀ k, scMaxReg (scParityReg k) = k
  | 0 => rfl
  | k + 1 => by
      show max (max (scMaxReg .C) (scMaxReg (scParityReg k)))
        ((scIsReg (.app .C (scParityReg k))).getD 0) = k + 1
      have h1 : scIsReg (.app .C (scParityReg k)) = some (k + 1) := by
        show (scIsReg (scParityReg k)).map (· + 1) = some (k + 1)
        rw [scIsReg_parityReg k]
        rfl
      rw [h1, scMaxReg_parityReg k]
      show max (max 0 k) (k + 1) = k + 1
      omega

theorem scIsReg_app_parityReg (k : Nat) (x : SCTerm) :
    scIsReg (.app (scParityReg k) x) = none := by
  cases k with
  | zero => rfl
  | succ j => rfl

/-- **The carrier theorem**: the parity orbit at index k holds numeral depth exactly k —
combined with its eternity (Stage 192), every depth rides forever. -/
theorem sc_orbit_carries_depth (k : Nat) : scMaxReg (scParityOrbT k) = k := by
  have hM : scMaxReg (.app (scParityReg k) scW) = k := by
    show max (max (scMaxReg (scParityReg k)) (scMaxReg scW))
      ((scIsReg (.app (scParityReg k) scW)).getD 0) = k
    rw [scMaxReg_parityReg k, scIsReg_app_parityReg k]
    show max (max k 0) 0 = k
    omega
  have hN : ∀ i, scMaxReg (scNof (scParityReg k) i) = k := by
    intro i
    induction i with
    | zero => exact hM
    | succ j ih =>
        show max (max (scMaxReg scW) (scMaxReg (scNof (scParityReg k) j)))
          ((scIsReg (.app scW (scNof (scParityReg k) j))).getD 0) = k
        have : scIsReg (.app scW (scNof (scParityReg k) j)) = none := rfl
        rw [this, ih]
        show max (max 0 k) 0 = k
        omega
  show max (max (scMaxReg (.app (.app (scParityReg k) scW) (scNof (scParityReg k) 1)))
      (scMaxReg (scNof (scParityReg k) 2)))
    ((scIsReg (scParityOrbT k)).getD 0) = k
  have h2 : scIsReg (scParityOrbT k) = none := by
    show scIsReg (.app (.app (.app (scParityReg k) scW) _) _) = none
    rfl
  have h3 : scMaxReg (.app (.app (scParityReg k) scW) (scNof (scParityReg k) 1)) = k := by
    show max (max (scMaxReg (.app (scParityReg k) scW))
        (scMaxReg (scNof (scParityReg k) 1)))
      ((scIsReg (.app (.app (scParityReg k) scW) (scNof (scParityReg k) 1))).getD 0) = k
    have : scIsReg (.app (.app (scParityReg k) scW) (scNof (scParityReg k) 1)) = none := rfl
    rw [this, hM, hN 1]
    show max (max k k) 0 = k
    omega
  rw [h2, h3, hN 2]
  show max (max k k) 0 = k
  omega

-- ## Stage 230: C10, formalized — the deepening question as a proposition
-- The regrowth question becomes a Lean statement: `scDeepening` — some single term whose
-- reachable set attains every numeral depth. The quantifier order IS the question: the
-- counting chain gives the swapped form for free (`sc_depth_breadth`: for every n, SOME
-- term reaches depth n — breadth), and the speed limit prices the strong form
-- (`sc_depth_cost`: reaching depth n from a depth-zero term costs at least n fires —
-- deepening is linear-time at best). Every pinned eternal machine refutes its own
-- candidacy (Stages 228–229); 3.5 million probes found no witness; and no counting
-- invariant can refute it (S-stock farms). The program's second frontier now lives in
-- the theory itself, one definition long.

/-- **C10, the deepening question**: does any single term reach every numeral depth? -/
def scDeepening : Prop :=
  ∃ t : SCTerm, ∀ n : Nat, ∃ u : SCTerm, RS.SC.Steps t u ∧ n ≤ scMaxReg u

/-- **Breadth is free**: for every depth, SOME term reaches it — the counting chain
delivers `C^n S` to a continuation. The quantifier swap between this and `scDeepening`
is the entire question. -/
theorem sc_depth_breadth : ∀ n : Nat, ∃ t u : SCTerm,
    RS.SC.Steps t u ∧ n ≤ scMaxReg u := by
  intro n
  obtain ⟨u, hu, hunder⟩ := sc_bounded_odometer n 0 .S
  refine ⟨.app (scChain n .S) (scParityReg 0), u, hu, ?_⟩
  have : scMaxReg (.app .S (scParityReg (0 + n))) = n := by
    show max (max (scMaxReg .S) (scMaxReg (scParityReg (0 + n))))
      ((scIsReg (.app .S (scParityReg (0 + n)))).getD 0) = n
    have h1 : scIsReg (.app .S (scParityReg (0 + n))) = none := rfl
    rw [h1, scMaxReg_parityReg]
    show max (max 0 (0 + n)) 0 = n
    omega
  clear hu
  induction hunder with
  | refl => omega
  | @app w x _ ih =>
      show n ≤ max (max (scMaxReg w) (scMaxReg x)) ((scIsReg (.app w x)).getD 0)
      omega

/-- **Deepening is linear-time at best**: reaching depth `n` from a depth-zero start
costs at least `n` fires. -/
theorem sc_depth_cost {n m : Nat} {t u : SCTerm}
    (h : RS.SC.StepsN m t u) (ht : scMaxReg t = 0) (hu : n ≤ scMaxReg u) :
    n ≤ m := by
  have := sc_numeral_speed_limit_run h
  omega

-- ## Stage 231: the medium reads order — words in junk, fate in sequence
-- Mixed junk streams are WORDS: over 231 register pairs, twenty-seven give
-- order-sensitive burns — the same multiset of blocks, applied in different orders, has
-- different fates. Pinned exemplar: blocks `J(S)` and `J(C C)` (the reader-frame junk of
-- the atoms). The order `J(CC)·J(S)·J(S)` dies in nineteen fires at a 21-leaf normal
-- form (`sc_order_halts`, axiom-free, normality included); the order `J(S)·J(CC)·J(S)`
-- ignites a period-2 growth wave, past 2,500 leaves by fire 149 (probe; its template is
-- a compound insert-and-mutate process, recorded unpinned). The burn is not just alive —
-- it is a READER of block sequences, and junk streams carry information in their order:
-- the medium is a tape after all, written by machines and read by fate.

/-- The junk block of the atom `S`. -/
def scJS : SCTerm :=
  .app (.app .C (.app (.app .C (.app .C .S)) (.app .C .S))) (.app .C .S)

/-- The junk block of the dead bit `C C`. -/
def scJW : SCTerm :=
  .app (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C .C))))
    (.app .C (.app .C .C))

/-- The halting order's normal form. -/
def scOrderNf : SCTerm :=
  .app (.app .C scJS) (.app (.app .S scJS) (.app .C (.app .C .C)))

/-- **Order decides fate, halting side**: `J(CC)·J(S)·J(S)` dies in nineteen fires. -/
theorem sc_order_halts :
    RS.SC.StepsN 19 (.app (.app scJW scJS) scJS) scOrderNf :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C .C))) (.app .C (.app .C .C)) scJS))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app .C .C)) (.app .C (.app .C .C)) scJS)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) scJS (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app .C .C)) scJS)))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scJS (.app .C (.app .C .C)) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C (.app .C .S)) (.app .C .S)) (.app .C .S) (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .S) (.app .C .S) (.app .C (.app .C .C))))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C (.app .C .C)) (.app .C .S)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C .S) (.app .C (.app .C .C)) (.app .C .S))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .S) (.app (.app .C (.app .C .C)) (.app .C .S)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app (.app .C (.app .C .C)) (.app .C .S)) (.app .C .S) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C .S) (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app .C .C)) (.app .C .S))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) (.app .C (.app .C .C)) (.app (.app .C .S) (.app .C (.app .C .C)))))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app (.app .C .S) (.app .C (.app .C .C))) (.app .C (.app .C .C))))
  (RS.StepsN.tail (SCStep.S_red (.app .C (.app .C .C)) (.app (.app .C .S) (.app .C (.app .C .C))) scJS)
  (RS.StepsN.tail (SCStep.C_red (.app .C .C) scJS (.app (.app (.app .C .S) (.app .C (.app .C .C))) scJS))
  (RS.StepsN.tail (SCStep.C_red .C (.app (.app (.app .C .S) (.app .C (.app .C .C))) scJS) scJS)
  (RS.StepsN.tail (SCStep.appR (SCStep.C_red .S (.app .C (.app .C .C)) scJS))
  (@RS.StepsN.refl RS.SC scOrderNf))))))))))))))))))))

theorem scOrderNf_normal : ∀ v, ¬ RS.SC.step scOrderNf v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scOrderNf = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

-- ## Stage 232: the n=16 mountain — excess 101, five rungs
-- The graft heuristic's fourth straight win (208 tries): a 16-leaf climber in the same
-- structural family runs a fully forced 600-step prefix to a 308-leaf peak (step 503),
-- with a 207-leaf off-prefix target four checked steps past the end. Excess 101 — the
-- ladder crosses one hundred: 12, 44, 69, 86, 101 at n = 8, 10, 12, 14, 16, one family
-- of climbers, cost still linear in the path (march-600).

/-- Sixteen leaves: the n=14 champion with the same graft pattern extended. -/
def scMt8T : SCTerm := (.app (.app (.app (.app (.app .C (.app .S (.app .S .S))) .S) (.app .S .S)) .C) (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))

/-- 207 leaves, four checked steps past the 600-step forced prefix. -/
def scMt8U : SCTerm := (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S .C) (.app (.app .S (.app (.app .S .S) .S)) .C)))

def scMt8Path : List SCTerm := scForcedMarch scMt8T 600 ++
  [(.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S .C) (.app (.app .S (.app (.app .S .S) .S)) .C))),
   (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S .C) (.app (.app .S (.app (.app .S .S) .S)) .C))),
   (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S .C) (.app (.app .S (.app (.app .S .S) .S)) .C))),
   (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C) (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app (.app .C (.app .C (.app .C .C))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C))))))))))))))))))))))))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app .C (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)) (.app .C (.app (.app .S (.app (.app .C .S) (.app .C (.app .C (.app .C .C))))) .C)))) (.app (.app .S .C) (.app (.app .S (.app (.app .S .S) .S)) .C)))]

section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

#guard scMt8T.leafCount = 16
#guard scMt8U.leafCount = 207
#guard (scForcedMarch scMt8T 600).length = 600

/-- The crossing exists. -/
theorem scMt8_steps : RS.SC.Steps scMt8T scMt8U :=
  scChained_steps scMt8Path scMt8T scMt8U (by decide) (by decide)

/-- **The n=16 mountain**: no path from 16 to 207 leaves stays within 307. -/
theorem scMt8_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 307 scMt8T scMt8U :=
  scForced_mountain (scForcedMarch scMt8T 600) (scForcedMarch_forced 600 scMt8T)
    (by decide) (by decide)

end

/-- **The n=16 floor**: every valid bounding function clears 308 at (16, 207). -/
theorem sc_bound_floor_308 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    308 ≤ f 16 207 := by
  by_cases h : 308 ≤ f 16 207
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 16 207) scMt8T scMt8U :=
      hf scMt8T scMt8U scMt8_steps
    exact scMt8_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 233: the corridor — one term, unbounded forced flight, mountains on the path
-- The n=12 climber `scMt5T` does not merely climb once: its reduction path is FORCED for
-- at least sixty thousand fires (probe), oscillating through peaks past 3,500 leaves —
-- a single 12-leaf term whose entire reachable set is one corridor. Mountains now live
-- ON the path: the new lemma `scForced_mountain_last` certifies capped-path exclusion
-- for an on-path target (every path to the corridor's fire-k state IS the corridor's
-- first k fires), and the pinned instance takes the fire-1958 peak (666 leaves) against
-- the fire-2109 dip (515 leaves): `sc_bound_floor_666` — excess 151 at (12, 515), from
-- the same term that gave excess 57 at Stage 187. The corridor's deeper dips give excess
-- 241, 420, and beyond (probe); the kernel march is the only budget.

/-- On-path version of the chain-bound: a forced chain ending at `u` bounds every
earlier element under any capped path to `u`. -/
theorem scForced_all_le_last : ∀ (l₁ : List SCTerm) (t u : SCTerm) (c : Nat),
    SCForced t (l₁ ++ [u]) → RS.StepsLe RS.SC SCTerm.leafCount c t u →
    u ∉ t :: l₁ → ∀ x ∈ t :: l₁, x.leafCount ≤ c := by
  intro l₁
  induction l₁ with
  | nil =>
      intro t u c hf h hu x hx
      have hne : t ≠ u := fun he => hu (he ▸ List.mem_cons_self)
      have hx' : x = t := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact h'
        · exact absurd h' List.not_mem_nil
      rw [hx']
      exact RS.StepsLe.head_le h
  | cons v l₁ ih =>
      intro t u c hf h hu x hx
      have hne : t ≠ u := fun he => hu (he ▸ List.mem_cons_self)
      obtain ⟨b, s, rest⟩ := RS.StepsLe.cases_ne h hne
      have hb := scSucc_complete s
      rw [hf.1] at hb
      have hbv : b = v := by
        rcases List.mem_cons.mp hb with h' | h'
        · exact h'
        · exact absurd h' List.not_mem_nil
      subst hbv
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact RS.StepsLe.head_le h
      · exact ih b u c hf.2 rest
          (fun hmem => hu (List.mem_cons_of_mem t hmem)) x hx'

/-- **The on-path mountain**: a forced chain to `u` with an earlier over-cap peak
excludes every capped path to `u`. -/
theorem scForced_mountain_last {c : Nat} {t u : SCTerm} (l₁ : List SCTerm)
    (hf : SCForced t (l₁ ++ [u])) (hpeak : ∃ x ∈ t :: l₁, c < x.leafCount)
    (hu : u ∉ t :: l₁) :
    ¬ RS.StepsLe RS.SC SCTerm.leafCount c t u := by
  intro h
  obtain ⟨x, hx, hcx⟩ := hpeak
  exact absurd (scForced_all_le_last l₁ t u c hf h hu x hx) (by omega)

/-- The corridor's fire-2109 state: 515 leaves, past the 666-leaf peak. -/
def scMt9U : SCTerm := (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))

section
set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

#guard scMt9U.leafCount = 515
#guard (scForcedMarch scMt5T 2109).length = 2109
#guard (scForcedMarch scMt5T 2109).getLastD scMt5T == scMt9U

/-- The crossing: the corridor itself. -/
theorem scMt9_steps : RS.SC.Steps scMt5T scMt9U :=
  scChained_steps (scForcedMarch scMt5T 2109) scMt5T scMt9U
    (scForced_chained _ _ (scForcedMarch_forced 2109 scMt5T)) (by decide)

/-- **The corridor mountain**: no path from `scMt5T` to the fire-2109 state stays
within 665 leaves. -/
theorem scMt9_no_capped_path : ¬ RS.StepsLe RS.SC SCTerm.leafCount 665 scMt5T scMt9U :=
  scForced_mountain_last (scForcedMarch scMt5T 2108)
    (by
      have h : scForcedMarch scMt5T 2108 ++ [scMt9U] = scForcedMarch scMt5T 2109 := by
        decide
      rw [h]
      exact scForcedMarch_forced 2109 scMt5T)
    (by decide) (by decide)

end

/-- **The corridor floor**: every valid bounding function clears 666 at (12, 515) —
the same 12-leaf term that held the excess-57 record now yields excess 151, with
241-plus available deeper in its corridor. -/
theorem sc_bound_floor_666 (f : Nat → Nat → Nat)
    (hf : ∀ t u : SCTerm, RS.SC.Steps t u →
        RS.StepsLe RS.SC SCTerm.leafCount (f t.leafCount u.leafCount) t u) :
    666 ≤ f 12 515 := by
  by_cases h : 666 ≤ f 12 515
  · exact h
  · exfalso
    have hs : RS.StepsLe RS.SC SCTerm.leafCount (f 12 515) scMt5T scMt9U :=
      hf scMt5T scMt9U scMt9_steps
    exact scMt9_no_capped_path (RS.StepsLe.weaken (by omega) hs)

-- ## Stage 236: the spiral family, anchored — C11's formal ground floor
-- The Φ(j) family of the spiral law, defined exactly from the corridor's template and
-- ANCHORED: forty-four concrete fires take the n=12 climber `scMt5T` to `scSpiral 0`.
-- The family: `Φ(j) = C · A · (C · x · B₁ · Y · T(j) · B₂^(3+j))` with the tower growing
-- by the pass-through context `(C C)·(C ·)` per cycle and the run adding one B₂. C11 —
-- `∀ j, Φ(j) ⟶^(30+6j) Φ(j+1)` — is stated as the target; its proof (twelve fixed fires
-- plus six per run-block, tower passive) is the program's next formalization arc, with
-- every constant verified through eighty probe cycles.

/-- The spiral's outer argument. -/
def scSpA : SCTerm := (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- The prefix block. -/
def scSpB1 : SCTerm := (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))))

/-- The run block. -/
def scSpB2 : SCTerm := (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- The nineteen-leaf anchor argument. -/
def scSpY : SCTerm := (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))))))

/-- The tower's base. -/
def scSpT0 : SCTerm := (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))))))

/-- The tower: one pass-through context per cycle. -/
def scSpTower : Nat → SCTerm
  | 0 => scSpT0
  | j + 1 => .app (.app .C .C) (.app .C (scSpTower j))

/-- The spiral state at cycle `j`. -/
def scSpiral (j : Nat) : SCTerm :=
  .app (.app .C scSpA)
    (scAppList .C ([.C, scSpB1, scSpY, scSpTower j] ++ List.replicate (3 + j) scSpB2))

/-- **The anchor**: forty-four fires from the n=12 climber to the spiral's ground state. -/
theorem sc_spiral_anchor : RS.SC.StepsN 44 scMt5T (scSpiral 0) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .S .S (.app .S .S))))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .S .S) .S .C))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .S .C (.app .S .C)))
  (RS.StepsN.tail (SCStep.S_red (.app .S .C) (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))
  (RS.StepsN.tail (SCStep.S_red .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpA)
  (RS.StepsN.tail (SCStep.appR (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C scSpA))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red .S (.app .C .C) scSpA)))
  (RS.StepsN.tail (SCStep.appR (SCStep.S_red scSpA (.app .C .C) (.app .C scSpA)))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))
  (RS.StepsN.tail (SCStep.appR (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 (.app (.app .C .C) (.app .C scSpA))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C (.app (.app .C .C) (.app .C scSpA)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.S_red (.app (.app .C .C) (.app .C scSpA)) (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C scSpA) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (.app .C scSpA))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C scSpA)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app .C scSpA) (.app .C scSpA) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red scSpA (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (.app .C scSpA))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (.app .C .C) scSpB1))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app (.app .C .C) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (.app (.app .C .C) scSpB1) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app (.app .C .C) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (.app (.app .C .C) scSpB1) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C scSpA) (.app (.app .C .C) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (.app (.app .C .C) scSpB1) (.app .C scSpA)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpA) (.app .C scSpA) (.app (.app .C .C) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red scSpA (.app (.app .C .C) scSpB1) (.app .C scSpA)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 (.app (.app .C .C) scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C (.app (.app .C .C) scSpB1))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) (.app (.app .C .C) scSpB1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .C) scSpB1) (.app .C .C) scSpY)))))
  (@RS.StepsN.refl RS.SC (scSpiral 0))))))))))))))))))))))))))))))))))))))))))))))

/-- **C11, the spiral law** (registered target): every cycle in `30 + 6j` fires. -/
def scSpiralLaw : Prop :=
  ∀ j : Nat, RS.SC.StepsN (30 + 6 * j) (scSpiral j) (scSpiral (j + 1))

-- ## Stage 237: the spiral turns — cycle law at j = 0 and j = 1
-- The first two turns of the spiral, kernel-certified: thirty fires from `scSpiral 0`
-- to `scSpiral 1`, thirty-six from `scSpiral 1` to `scSpiral 2` — the 30 + 6j schedule
-- live, the family definitions exact against the corridor. With the anchor this gives
-- `scMt5T ⟶⁴⁴⁺³⁰⁺³⁶ scSpiral 2` outright, and the parametric `scSpiralLaw` now rests on
-- one remaining lemma: the six-fire run-block step, whose shape these two concrete
-- cycles pin from both ends.

/-- **The first turn**: thirty fires, `scSpiral 0` to `scSpiral 1`. -/
theorem sc_spiral_turn0 : RS.SC.StepsN 30 (scSpiral 0) (scSpiral 1) :=
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpY))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpB1 scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) scSpT0 scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpB1))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 scSpB1 scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) scSpT0 scSpB1)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpB1))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) scSpT0 (.app .C (.app (.app .C .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) scSpT0 (.app .C (.app (.app .C .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C scSpA) scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) scSpT0 (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpA) (.app .C scSpA) scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpA scSpT0 (.app .C scSpA))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 scSpT0)))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C scSpT0))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) scSpT0)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red scSpT0 (.app .C .C) (.app .C scSpT0)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY (.app .C scSpT0))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpT0) scSpY (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpT0 (scSpTower 1) scSpY))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY scSpY)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpY (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) (scSpTower 1) scSpY))))))
  (@RS.StepsN.refl RS.SC (scSpiral 1))))))))))))))))))))))))))))))))

/-- **The second turn**: thirty-six fires, `scSpiral 1` to `scSpiral 2`. -/
theorem sc_spiral_turn1 : RS.SC.StepsN 36 (scSpiral 1) (scSpiral 2) :=
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpY)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpB1 (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) (scSpTower 1) scSpB1))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpB1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 scSpB1 (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (scSpTower 1) scSpB1))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpB1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 (.app .C (.app (.app .C .C) (.app .C scSpA))) (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (scSpTower 1) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))) (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (scSpTower 1) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C scSpA) (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (scSpTower 1) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpA) (.app .C scSpA) (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpA (scSpTower 1) (.app .C scSpA)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 (scSpTower 1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C (scSpTower 1))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) (scSpTower 1)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (scSpTower 1) (.app .C .C) (.app .C (scSpTower 1)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpT0) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (scSpTower 1)) (.app .C scSpT0) (.app (.app .C .C) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (scSpTower 1) (.app (.app .C .C) (.app .C (scSpTower 1))) (.app .C scSpT0))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpT0) (.app .C scSpT0)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpT0) (.app .C scSpT0) (.app (.app .C .C) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpT0 (.app (.app .C .C) (.app .C (scSpTower 1))) (.app .C scSpT0))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY (.app .C scSpT0)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpT0) scSpY (.app (.app .C .C) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpT0 (.app (.app .C .C) (.app .C (scSpTower 1))) scSpY)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY scSpY))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpY (.app (.app .C .C) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) (.app (.app .C .C) (.app .C (scSpTower 1))) scSpY)))))))
  (@RS.StepsN.refl RS.SC (scSpiral 2))))))))))))))))))))))))))))))))))))))

/-- The climber reaches the spiral's third state in 110 fires. -/
theorem sc_spiral_reach2 : RS.SC.StepsN 110 scMt5T (scSpiral 2) := by
  have h := RS.StepsN.trans sc_spiral_anchor
    (RS.StepsN.trans sc_spiral_turn0 sc_spiral_turn1)
  rw [show (110 : Nat) = 44 + (30 + 36) from rfl]
  exact h


-- ## Stage 238: the third turn — and the cycle's true anatomy
-- Forty-two more fires certify the third schedule point (30, 36, 42 all kernel facts).
-- The walker analysis corrected the cycle's anatomy: the block run never ignites — it
-- rides as passive suffix, exactly as the cargo law prescribes; all thirty-plus fires
-- churn the blob's leading four arguments. The head matter burns, the TOWER passes
-- through the mill and re-emerges one layer taller, a fresh run-block is minted at the
-- burn's bottom, and the front rebuilds. The 6j in the schedule is six fires per TOWER
-- LAYER (tower and block count are locked at +1 per cycle, indistinguishable by
-- arithmetic alone — only the trace separates them). The spiral is head-metabolism with
-- a passive wake: the machine reprocesses its own growing tower every cycle, the first
-- pinned process whose period grows because its own state does.

/-- **The third turn**: forty-two fires, `scSpiral 2` to `scSpiral 3`. -/
theorem sc_spiral_turn2 : RS.SC.StepsN 42 (scSpiral 2) (scSpiral 3) :=
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpY))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpB1 (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) (scSpTower 2) scSpB1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpB1 scSpB1))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 scSpB1 (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (scSpTower 2) scSpB1)))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) scSpB1))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpB1 (.app .C (.app (.app .C .C) (.app .C scSpA))) (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C (.app (.app .C .C) (.app .C scSpA)))) (scSpTower 2) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C (.app (.app .C .C) (.app .C scSpA))) (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (scSpTower 2) (.app .C (.app (.app .C .C) (.app .C scSpA))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C (.app (.app .C .C) (.app .C scSpA)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C scSpA))) (.app .C scSpA) (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app .C scSpA)) (scSpTower 2) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpA) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpA) (.app .C scSpA) (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpA (scSpTower 2) (.app .C scSpA))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scSpA)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red .C (.app .C scSpA) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) scSpB2 (scSpTower 2))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C (scSpTower 2)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) (scSpTower 2))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.S_red (scSpTower 2) (.app .C .C) (.app .C (scSpTower 2))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (scSpTower 1)) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (scSpTower 2)) (.app .C (scSpTower 1)) (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (scSpTower 2) (.app (.app .C .C) (.app .C (scSpTower 2))) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C (scSpTower 1)) (.app .C (scSpTower 1)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (scSpTower 1)) (.app .C (scSpTower 1)) (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (scSpTower 1) (.app (.app .C .C) (.app .C (scSpTower 2))) (.app .C (scSpTower 1))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpT0) (.app .C (scSpTower 1)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (scSpTower 1)) (.app .C scSpT0) (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (scSpTower 1) (.app (.app .C .C) (.app .C (scSpTower 2))) (.app .C scSpT0)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app .C scSpT0) (.app .C scSpT0))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpT0) (.app .C scSpT0) (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpT0 (.app (.app .C .C) (.app .C (scSpTower 2))) (.app .C scSpT0)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY (.app .C scSpT0))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C scSpT0) scSpY (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpT0 (.app (.app .C .C) (.app .C (scSpTower 2))) scSpY))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C scSpY scSpY)))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red scSpY scSpY (.app (.app .C .C) (.app .C (scSpTower 2)))))))))))
  (RS.StepsN.tail (SCStep.appR (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) scSpB1) (.app (.app .C .C) (.app .C (scSpTower 2))) scSpY))))))))
  (@RS.StepsN.refl RS.SC (scSpiral 3))))))))))))))))))))))))))))))))))))))))))))

/-- The climber reaches the spiral's fourth state in 152 fires. -/
theorem sc_spiral_reach3 : RS.SC.StepsN 152 scMt5T (scSpiral 3) := by
  have h := RS.StepsN.trans sc_spiral_reach2 sc_spiral_turn2
  rw [show (152 : Nat) = 110 + 42 from rfl]
  exact h

-- ## Stage 240: THE MILL LAWS — C11 dissolves into two six-fire lemmas
-- The spiral's engine, fully reverse-engineered, is almost nothing: the corridor runs on
-- a two-counter machine `G a m = T_a · (C T_a) · T_m` over the layer grammar
-- `L x = (C C)(C x)` and a nine-leaf core `K` — and B₁, Y, the tower, even the junk
-- block are all tower-terms in disguise (B₁ = C·T₂, Y = C·T₃, B₂ = (C·K)·tail₈ with
-- tail₈ the climber's own original tail). Two laws drive everything: THE DESCENT
-- (`(L x)·(C (L x))·y ⟶⁶ x·(C x)·y`, any x y — the counter strips a layer) and THE
-- TURNOVER (`K·(C K)·M ⟶⁶ M·(C M)·(L M)·B₂`, any M — at zero the core fires, the
-- counter is REBUILT AS A COPY OF THE TOWER in one duplication, the tower gains a
-- layer, one junk block falls out). The cycle law, the eternal spiral, and the
-- unbounded corridor are arithmetic over these two lemmas. C11, proved.

/-- The layer: `L x = (C C)(C x)`. -/
def scMillL (x : SCTerm) : SCTerm := .app (.app .C .C) (.app .C x)

/-- The nine-leaf core at the bottom of every tower. -/
def scMillK : SCTerm := (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- The tower: `m` layers over the core. -/
def scMillT : Nat → SCTerm
  | 0 => scMillK
  | m + 1 => scMillL (scMillT m)

/-- The junk block: the core, C-parked, holding the climber's original tail. -/
def scMillB2 : SCTerm := (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))

/-- The two-counter state. -/
def scMillG (a m : Nat) : SCTerm :=
  .app (.app (scMillT a) (.app .C (scMillT a))) (scMillT m)

/-- **THE DESCENT**: six fires strip one counter layer — any payloads. -/
theorem sc_mill_descent (x y : SCTerm) :
    RS.SC.StepsN 6
      (.app (.app (scMillL x) (.app .C (scMillL x))) y)
      (.app (.app x (.app .C x)) y) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C x) (.app .C (.app (.app .C .C) (.app .C x)))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C x))) (.app .C x) y)
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C x)) y (.app .C x))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C x) (.app .C x)))
  (RS.StepsN.tail (SCStep.C_red (.app .C x) (.app .C x) y)
  (RS.StepsN.tail (SCStep.C_red x y (.app .C x))
  (@RS.StepsN.refl RS.SC (.app (.app x (.app .C x)) y))))))))

/-- **THE TURNOVER**: at counter zero the core fires — the counter is rebuilt as a copy
of the tower (one duplication, six fires at every scale), the tower gains a layer, one
junk block is emitted. -/
theorem sc_mill_turnover (M : SCTerm) :
    RS.SC.StepsN 6
      (.app (.app scMillK (.app .C scMillK)) M)
      (.app (.app (.app M (.app .C M)) (.app (.app .C .C) (.app .C M))) scMillB2) :=
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app .C scMillK)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red .C (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) M)
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app (.app .C .S) (.app .C .C)) .C M))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .S (.app .C .C) M)))
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red M (.app .C .C) (.app .C M)))
  (@RS.StepsN.refl RS.SC (.app (.app (.app M (.app .C M)) (.app (.app .C .C) (.app .C M))) scMillB2))))))))

/-- Descent, iterated. -/
theorem sc_mill_descent_run : ∀ (d a m : Nat),
    RS.SC.StepsN (6 * d) (scMillG (a + d) m) (scMillG a m)
  | 0, _, _ => @RS.StepsN.refl RS.SC _
  | d + 1, a, m => by
      rw [show 6 * (d + 1) = 6 + 6 * d from by omega,
        show a + (d + 1) = (a + d) + 1 from by omega]
      exact RS.StepsN.trans (sc_mill_descent (scMillT (a + d)) (scMillT m))
        (sc_mill_descent_run d a m)

/-- **THE CYCLE**: one revolution from counter zero in `6(m+1)` fires, one block out. -/
theorem sc_mill_cycle (m : Nat) :
    RS.SC.StepsN (6 * (m + 1)) (scMillG 0 m) (.app (scMillG 0 (m + 1)) scMillB2) := by
  have h1 := sc_mill_turnover (scMillT m)
  have h2 : RS.SC.StepsN (6 * m) (.app (scMillG (0 + m) (m + 1)) scMillB2)
      (.app (scMillG 0 (m + 1)) scMillB2) :=
    scStepsN_appL scMillB2 (sc_mill_descent_run m 0 (m + 1))
  rw [show (0 : Nat) + m = m from by omega] at h2
  rw [show 6 * (m + 1) = 6 + 6 * m from by omega]
  exact RS.StepsN.trans h1 h2

/-- `Steps` under a rider list. -/
theorem scSteps_appList {t t' : SCTerm} (l : List SCTerm) (h : RS.SC.Steps t t') :
    RS.SC.Steps (scAppList t l) (scAppList t' l) := by
  induction l generalizing t t' with
  | nil => exact h
  | cons w ws ih => exact ih (scSteps_appL w h)

/-- **THE ETERNAL SPIRAL**: `k` revolutions raise the tower by `k`, leave `k` blocks. -/
theorem sc_mill_eternal : ∀ (k m : Nat),
    RS.SC.Steps (scMillG 0 m)
      (scAppList (scMillG 0 (m + k)) (List.replicate k scMillB2))
  | 0, m => @RS.Steps.refl RS.SC (scMillG 0 m)
  | k + 1, m => by
      have hstep : RS.SC.StepsN (6 * (m + k + 1))
          (scAppList (scMillG 0 (m + k)) (List.replicate k scMillB2))
          (scAppList (.app (scMillG 0 (m + k + 1)) scMillB2)
            (List.replicate k scMillB2)) :=
        scStepsN_appList (List.replicate k scMillB2) (sc_mill_cycle (m + k))
      have h := RS.Steps.trans (sc_mill_eternal k m) (RS.StepsN.toSteps hstep)
      rw [show m + (k + 1) = m + k + 1 from by omega, List.replicate_succ]
      exact h

theorem scMillT_size : ∀ m, (scMillT m).leafCount = 9 + 3 * m
  | 0 => rfl
  | m + 1 => by
      show 1 + 1 + (1 + (scMillT m).leafCount) = 9 + 3 * (m + 1)
      rw [scMillT_size m]
      omega

theorem scAppList_leaf_ge : ∀ (l : List SCTerm) (t : SCTerm),
    t.leafCount ≤ (scAppList t l).leafCount
  | [], _ => Nat.le_refl _
  | w :: ws, t => by
      have h1 : t.leafCount ≤ (SCTerm.app t w).leafCount := by
        show t.leafCount ≤ t.leafCount + w.leafCount
        omega
      exact Nat.le_trans h1 (scAppList_leaf_ge ws (.app t w))

/-- The spiral's ground state is a zero-phase-adjacent mill state, three blocks riding. -/
theorem sc_spiral_is_mill :
    scSpiral 0 = .app (.app .C scSpA)
      (scAppList (scMillG 3 4) (List.replicate 3 scMillB2)) := by
  decide

/-- **THE CORRIDOR IS INFINITE**: the 12-leaf climber's reachable set is unbounded —
certified end to end, anchor through mill. C11's headline corollary. -/
theorem sc_corridor_unbounded (n : Nat) :
    ∃ u : SCTerm, RS.SC.Steps scMt5T u ∧ n ≤ u.leafCount := by
  refine ⟨.app (.app .C scSpA)
    (scAppList (scAppList (scMillG 0 (4 + n)) (List.replicate n scMillB2))
      (List.replicate 3 scMillB2)), ?_, ?_⟩
  · have h0 : RS.SC.Steps scMt5T (scSpiral 0) := RS.StepsN.toSteps sc_spiral_anchor
    rw [sc_spiral_is_mill] at h0
    have hd : RS.SC.StepsN (6 * 3) (scMillG (0 + 3) 4) (scMillG 0 4) :=
      sc_mill_descent_run 3 0 4
    have hd' : RS.SC.Steps (scMillG 3 4) (scMillG 0 4) := by
      have := RS.StepsN.toSteps hd
      rw [show (0 : Nat) + 3 = 3 from rfl] at this
      exact this
    exact RS.Steps.trans h0 (scSteps_appR _
      (RS.Steps.trans (scSteps_appList _ hd')
        (scSteps_appList _ (sc_mill_eternal n 4))))
  · have hk : (scMillT 0).leafCount = 9 := rfl
    have hm := scMillT_size (4 + n)
    have hG : n ≤ (scMillG 0 (4 + n)).leafCount := by
      show n ≤ (scMillT 0).leafCount + (1 + (scMillT 0).leafCount)
        + (scMillT (4 + n)).leafCount
      omega
    have h1 := scAppList_leaf_ge (List.replicate n scMillB2) (scMillG 0 (4 + n))
    have h2 := scAppList_leaf_ge (List.replicate 3 scMillB2)
      (scAppList (scMillG 0 (4 + n)) (List.replicate n scMillB2))
    show n ≤ (1 + scSpA.leafCount)
      + (scAppList (scAppList (scMillG 0 (4 + n)) (List.replicate n scMillB2))
          (List.replicate 3 scMillB2)).leafCount
    omega

-- ## Stage 241 (part): the towers are normal — forcedness groundwork
-- The mill's data is inert: the core and every tower over it are normal forms. This is
-- the ground layer of the parametric-forcedness project (the mill path as the UNIQUE
-- path, which would make every mill peak an on-path mountain at every scale).

theorem scMillK_normal : ∀ v, ¬ RS.SC.step scMillK v := by
  intro v h
  have hm := scSucc_complete h
  rw [show scSucc scMillK = [] from rfl] at hm
  exact absurd hm List.not_mem_nil

theorem scMillL_normal {t : SCTerm} (ht : ∀ v, ¬ RS.SC.step t v) :
    ∀ v, ¬ RS.SC.step (scMillL t) v := by
  intro v h
  rcases scCPair_inv h with ⟨x', hx, _⟩ | ⟨y', hy, _⟩
  · cases hx
  · obtain ⟨m', hm, _⟩ := scWrap_inv hy
    exact ht m' hm

theorem scMillT_normal : ∀ m, ∀ v, ¬ RS.SC.step (scMillT m) v
  | 0 => scMillK_normal
  | m + 1 => scMillL_normal (scMillT_normal m)

-- ## Stage 242 (feat): the mill is FORCED — unique successors, parametrically
-- The mill laws gave existence; these give uniqueness. Given normal payloads, every
-- state of the descent and the turnover has EXACTLY ONE successor — the mill path is
-- the only path, parametrically in the towers. With `SCForced_append` the revolutions
-- chain, and the parametric staircase (every mill peak an on-path mountain, at every
-- scale, in one theorem) is now an assembly task over these pieces.

/-- Normality computes: a normal term has an empty successor list. -/
theorem scSucc_nil_of_normal {t : SCTerm} (h : ∀ v, ¬ RS.SC.step t v) :
    scSucc t = [] := by
  cases hs : scSucc t with
  | nil => rfl
  | cons a l =>
      exact absurd (scSucc_sound (hs ▸ List.mem_cons_self)) (h a)

/-- Forced chains concatenate. -/
theorem SCForced_append : ∀ {l₁ l₂ : List SCTerm} {t : SCTerm},
    SCForced t l₁ → SCForced (l₁.getLastD t) l₂ → SCForced t (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ t _ h2; exact h2
  | cons v rest ih =>
      intro l₂ t h1 h2
      refine ⟨h1.1, ih h1.2 ?_⟩
      have : (v :: rest).getLastD t = rest.getLastD v := by
        cases rest <;> rfl
      rw [← this]
      exact h2

/-- **The descent is forced**: with normal payloads, each of its six fires is the only
possible fire. -/
theorem sc_mill_descent_forced (x y : SCTerm)
    (hx : scSucc x = []) (hy : scSucc y = []) :
    SCForced (.app (.app (scMillL x) (.app .C (scMillL x))) y)
      [(.app (.app (.app .C (.app .C (.app (.app .C .C) (.app .C x)))) (.app .C x)) y),
       (.app (.app (.app .C (.app (.app .C .C) (.app .C x))) y) (.app .C x)),
       (.app (.app (.app (.app .C .C) (.app .C x)) (.app .C x)) y),
       (.app (.app (.app .C (.app .C x)) (.app .C x)) y),
       (.app (.app (.app .C x) y) (.app .C x)),
       (.app (.app x (.app .C x)) y)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    simp [scMillL, scSucc, scSuccRoot, hx, hy]

/-- **The turnover is forced**: with a normal tower, each of its six fires is the only
possible fire. -/
theorem sc_mill_turnover_forced (M : SCTerm) (hM : scSucc M = []) :
    SCForced (.app (.app scMillK (.app .C scMillK)) M)
      [(.app (.app (.app (.app .S .C) (.app .C scMillK)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) M),
       (.app (.app (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) M),
       (.app (.app (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) M) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
       (.app (.app (.app (.app (.app .C .S) (.app .C .C)) M) (.app .C M)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
       (.app (.app (.app (.app .S M) (.app .C .C)) (.app .C M)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
       (.app (.app (.app M (.app .C M)) (.app (.app .C .C) (.app .C M))) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    simp [scMillK, scSucc, scSuccRoot, hM]

-- ## Stage 242 (part two): the forced descent run — the staircase's spine
-- The descent chain as an explicit list-family, forced at every counter height: the run
-- from `G (a+d) m` to `G a m` is the ONLY reduction, parametrically.

/-- The six descent states for counter payload `x` and tower payload `y`. -/
def scMillDescentStates (x y : SCTerm) : List SCTerm :=
  [(.app (.app (.app .C (.app .C (.app (.app .C .C) (.app .C x)))) (.app .C x)) y),
   (.app (.app (.app .C (.app (.app .C .C) (.app .C x))) y) (.app .C x)),
   (.app (.app (.app (.app .C .C) (.app .C x)) (.app .C x)) y),
   (.app (.app (.app .C (.app .C x)) (.app .C x)) y),
   (.app (.app (.app .C x) y) (.app .C x)),
   (.app (.app x (.app .C x)) y)]

/-- The descent chain from height `a + d` down to `a`. -/
def scMillDescentChain : (d a m : Nat) → List SCTerm
  | 0, _, _ => []
  | d + 1, a, m =>
      scMillDescentStates (scMillT (a + d)) (scMillT m) ++ scMillDescentChain d a m

/-- **The forced descent run**: the mill's way down is the only way. -/
theorem sc_mill_descent_run_forced : ∀ (d a m : Nat),
    SCForced (scMillG (a + d) m) (scMillDescentChain d a m)
  | 0, _, _ => trivial
  | d + 1, a, m => by
      have hx : scSucc (scMillT (a + d)) = [] :=
        scSucc_nil_of_normal (scMillT_normal (a + d))
      have hy : scSucc (scMillT m) = [] :=
        scSucc_nil_of_normal (scMillT_normal m)
      exact SCForced_append
        (by
          show SCForced (scMillG (a + (d + 1)) m)
            (scMillDescentStates (scMillT (a + d)) (scMillT m))
          have h := sc_mill_descent_forced (scMillT (a + d)) (scMillT m) hx hy
          rw [show a + (d + 1) = (a + d) + 1 from by omega]
          exact h)
        (by
          show SCForced ((scMillDescentStates (scMillT (a + d))
            (scMillT m)).getLastD _) (scMillDescentChain d a m)
          exact sc_mill_descent_run_forced d a m)

-- ## Stage 244 (feat): forcedness survives riders — the corridor's junk changes nothing
-- The mill emits a junk block every revolution, so the corridor's states carry ever more
-- riders; this lemma says the riders never open an escape: if a chain is forced and the
-- rider is normal (and no root redex forms at the join), the ridden chain is forced too.
-- With it, forcedness propagates through the junk stack — the last ingredient of the
-- no-normal-form corollary and the parametric staircase.

/-- Forced chains stay forced under a normal rider that forms no root redex. -/
theorem sc_forced_rider : ∀ {l : List SCTerm} {t x : SCTerm},
    scSucc x = [] →
    (∀ u ∈ t :: l, scSuccRoot (.app u x) = []) →
    SCForced t l →
    SCForced (.app t x) (l.map (.app · x)) := by
  intro l
  induction l with
  | nil => intro t x _ _ _; exact trivial
  | cons v rest ih =>
      intro t x hx hroot hf
      refine ⟨?_, ?_⟩
      · show scSucc (.app t x) = [.app v x]
        show scSuccRoot (.app t x)
          ++ (scSucc t).map (fun f' => .app f' x)
          ++ (scSucc x).map (fun x' => .app t x') = [.app v x]
        rw [hroot t List.mem_cons_self, hf.1, hx]
        rfl
      · exact ih hx
          (fun u hu => hroot u (List.mem_cons_of_mem t hu)) hf.2

-- Stage 244 assembly: root-vanishing helpers and the generic no-normal-form principle.

theorem scMillT_isApp : ∀ m, ∃ a b : SCTerm, scMillT m = .app a b
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- A four-deep application spine has no root redex. -/
theorem scSuccRoot_deep_nil {p q g x z : SCTerm} :
    scSuccRoot (.app (.app (.app (.app p q) g) x) z) = [] := rfl

/-- **The no-normal-form principle**: an infinite family of nonempty forced chains,
each ending where the next begins, traps every reduction — everything reachable from
the family's start still steps. -/
theorem sc_forced_forever_no_nf (F : Nat → SCTerm) (chain : Nat → List SCTerm)
    (hf : ∀ k, SCForced (F k) (chain k))
    (hlast : ∀ k, (chain k).getLastD (F k) = F (k + 1))
    (hne : ∀ k, chain k ≠ []) :
    ∀ u, RS.SC.Steps (F 0) u → ∃ v, RS.SC.step u v := by
  have hmem_succ : ∀ k u, (u = F k ∨ u ∈ chain k) → ∃ w,
      scSucc u = [w] ∧
        ((w = F (k + 1) ∨ w ∈ chain (k + 1)) ∨ w ∈ chain k) := by
    intro k u hu
    rcases hu with rfl | hu
    · cases hc : chain k with
      | nil => exact absurd hc (hne k)
      | cons v rest =>
          have h1 := hf k
          rw [hc] at h1
          exact ⟨v, h1.1, .inr List.mem_cons_self⟩
    · have hwalk : ∀ (l : List SCTerm) (t : SCTerm), SCForced t l →
          l.getLastD t = F (k + 1) → ∀ u ∈ l, ∃ w, scSucc u = [w] ∧
            ((w = F (k + 1) ∨ w ∈ chain (k + 1)) ∨ w ∈ l) := by
        intro l
        induction l with
        | nil => intro t _ _ u hu; exact absurd hu List.not_mem_nil
        | cons v rest ih =>
            intro t hfl hl u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · cases hr : rest with
              | nil =>
                  have hv : u = F (k + 1) := by
                    rw [hr] at hl
                    simpa using hl
                  cases hc2 : chain (k + 1) with
                  | nil => exact absurd hc2 (hne (k + 1))
                  | cons w2 r2 =>
                      have h2 := hf (k + 1)
                      rw [hc2] at h2
                      exact ⟨w2, by rw [hv]; exact h2.1,
                        .inl (.inr List.mem_cons_self)⟩
              | cons v2 r2 =>
                  have h2 := hfl.2
                  rw [hr] at h2
                  exact ⟨v2, h2.1,
                    .inr (List.mem_cons.mpr (.inr List.mem_cons_self))⟩
            · have hl' : rest.getLastD v = F (k + 1) := by
                have hstep : (v :: rest).getLastD t = rest.getLastD v := by
                  cases rest <;> rfl
                rw [← hstep, hl]
              obtain ⟨w, hw, hwm⟩ := ih v hfl.2 hl' u hu'
              exact ⟨w, hw, hwm.imp id (List.mem_cons_of_mem v)⟩
      obtain ⟨w, hw, hwm⟩ := hwalk (chain k) (F k) (hf k) (hlast k) u hu
      exact ⟨w, hw, hwm⟩
  have hreach : ∀ (a u : SCTerm), RS.SC.Steps a u →
      (∃ k, a = F k ∨ a ∈ chain k) → ∃ k, u = F k ∨ u ∈ chain k := by
    intro a u h
    refine h.rec (motive := fun (x y : SCTerm) _ =>
        (∃ k, x = F k ∨ x ∈ chain k) → ∃ k, y = F k ∨ y ∈ chain k) ?_ ?_
    · intro _ hx
      exact hx
    · intro x y c s rest ih hx
      obtain ⟨k, hk⟩ := hx
      obtain ⟨w, hw, hwm⟩ := hmem_succ k x hk
      have hy : y = w := by
        have hm := scSucc_complete s
        rw [hw] at hm
        simpa using hm
      subst hy
      apply ih
      rcases hwm with h1 | h2
      · exact ⟨k + 1, h1.imp id id⟩
      · exact ⟨k, .inr h2⟩
  intro u hsteps
  obtain ⟨k, hk⟩ := hreach (F 0) u hsteps ⟨0, .inl rfl⟩
  obtain ⟨w, hw, _⟩ := hmem_succ k u hk
  exact ⟨w, scSucc_sound (hw ▸ List.mem_cons_self)⟩

-- ## Stage 245: the corridor no-NF assembly, piece A — carriers and chain plumbing.

/-- Mirror of the rider lemma: forcedness survives an inert left carrier. -/
theorem sc_forced_carrier : ∀ {l : List SCTerm} {t c : SCTerm},
    scSucc c = [] →
    (∀ u ∈ t :: l, scSuccRoot (.app c u) = []) →
    SCForced t l →
    SCForced (.app c t) (l.map (.app c ·)) := by
  intro l
  induction l with
  | nil => intro t c _ _ _; exact trivial
  | cons v rest ih =>
      intro t c hc hroot hf
      refine ⟨?_, ?_⟩
      · show scSucc (.app c t) = [.app c v]
        show scSuccRoot (.app c t)
          ++ (scSucc c).map (fun f' => .app f' t)
          ++ (scSucc t).map (fun x' => .app c x') = [.app c v]
        rw [hroot t List.mem_cons_self, hc, hf.1]
        rfl
      · exact ih hc (fun u hu => hroot u (List.mem_cons_of_mem t hu)) hf.2

/-- The outer spiral carrier is inert. -/
theorem scSpCarrier_succ_nil : scSucc (.app .C scSpA) = [] := rfl

/-- The outer carrier never forms a root redex. -/
theorem scSpCarrier_root_nil (u : SCTerm) :
    scSuccRoot (.app (.app .C scSpA) u) = [] := rfl

/-- `getLastD` of an append with a nonempty right part. -/
theorem List.getLastD_append_right {α : Type} {l₂ : List α} (l₁ : List α)
    (h : l₂ ≠ []) : ∀ d d' : α, (l₁ ++ l₂).getLastD d = l₂.getLastD d' := by
  induction l₁ with
  | nil =>
      intro d d'
      cases l₂ with
      | nil => exact absurd rfl h
      | cons a t => rw [List.nil_append, List.getLastD_cons, List.getLastD_cons]
  | cons a l₁ ih =>
      intro d d'
      rw [List.cons_append, List.getLastD_cons]
      exact ih a d'

-- ## Stage 245 piece B: spine depth, iterated riders, and the revolution chain.
-- The route to no-normal-form: every corridor state has left-spine depth ≥ 3, so no
-- rider (junk block or stack) can ever complete a root redex; forcedness therefore
-- survives the whole junk stack and the outer carrier, and the revolutions chain into
-- the family the principle needs.

/-- Left-spine depth at least three: enough structure that no rider completes a redex. -/
def SCSpine3 (u : SCTerm) : Prop :=
  ∃ p q g x : SCTerm, u = .app (.app (.app p q) g) x

/-- A spine-3 term ridden by anything has no root redex. -/
theorem scSuccRoot_nil_of_spine3 {u z : SCTerm} (h : SCSpine3 u) :
    scSuccRoot (.app u z) = [] := by
  obtain ⟨p, q, g, x, rfl⟩ := h
  exact scSuccRoot_deep_nil

/-- Spine depth only grows under application. -/
theorem SCSpine3.app {u : SCTerm} (h : SCSpine3 u) (z : SCTerm) :
    SCSpine3 (.app u z) := by
  obtain ⟨p, q, g, x, rfl⟩ := h
  exact ⟨.app p q, g, x, z, rfl⟩

/-- The two-counter state is spine-3 (towers are applications). -/
theorem scMillG_spine3 (a m : Nat) : SCSpine3 (scMillG a m) := by
  obtain ⟨p, q, hpq⟩ := scMillT_isApp a
  refine ⟨p, q, .app .C (scMillT a), scMillT m, ?_⟩
  show SCTerm.app (.app (scMillT a) (.app .C (scMillT a))) (scMillT m) = _
  rw [hpq]

/-- Every descent state is spine-3 when the counter payload is an application. -/
theorem scMillDescentStates_spine3 {x : SCTerm} (y : SCTerm)
    (hx : ∃ a b, x = .app a b) :
    ∀ u ∈ scMillDescentStates x y, SCSpine3 u := by
  obtain ⟨a, b, rfl⟩ := hx
  intro u hu
  simp only [scMillDescentStates, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩

/-- Every state of the descent run is spine-3. -/
theorem scMillDescentChain_spine3 : ∀ (d a m : Nat),
    ∀ u ∈ scMillDescentChain d a m, SCSpine3 u
  | 0, _, _ => by intro u hu; exact absurd hu (List.not_mem_nil)
  | d + 1, a, m => by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact scMillDescentStates_spine3 (scMillT m) (scMillT_isApp (a + d)) u h
      · exact scMillDescentChain_spine3 d a m u h

/-- A positive descent run is a nonempty chain. -/
theorem scMillDescentChain_ne (d a m : Nat) (hd : 1 ≤ d) :
    scMillDescentChain d a m ≠ [] := by
  cases d with
  | zero => omega
  | succ d =>
      show scMillDescentStates _ _ ++ _ ≠ []
      simp [scMillDescentStates]

/-- The descent run ends at the ground state `G a m`. -/
theorem scMillDescentChain_last (a m : Nat) : ∀ d, 1 ≤ d → ∀ dflt : SCTerm,
    (scMillDescentChain d a m).getLastD dflt = scMillG a m := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
      intro _ dflt
      cases d with
      | zero =>
          show (scMillDescentStates (scMillT (a + 0)) (scMillT m)
            ++ scMillDescentChain 0 a m).getLastD dflt = scMillG a m
          rw [show scMillDescentChain 0 a m = [] from rfl, List.append_nil]
          rfl
      | succ d' =>
          show (scMillDescentStates (scMillT (a + (d' + 1))) (scMillT m)
            ++ scMillDescentChain (d' + 1) a m).getLastD dflt = scMillG a m
          rw [List.getLastD_append_right _
            (scMillDescentChain_ne (d' + 1) a m (by omega)) dflt dflt]
          exact ih (by omega) dflt

/-- The junk block is inert. -/
theorem scMillB2_succ_nil : scSucc scMillB2 = [] := rfl

/-- Forced chains stay forced under a whole stack of inert riders, provided every state
is spine-3 (so no root redex ever forms at any level of the stack). -/
theorem sc_forced_riders : ∀ (zs : List SCTerm) {t : SCTerm} {l : List SCTerm},
    (∀ z ∈ zs, scSucc z = []) →
    (∀ u ∈ t :: l, SCSpine3 u) →
    SCForced t l →
    SCForced (scAppList t zs) (l.map (scAppList · zs)) := by
  intro zs
  induction zs with
  | nil =>
      intro t l _ _ hf
      show SCForced t (l.map (scAppList · []))
      rw [show l.map (scAppList · []) = l from by simp [scAppList]]
      exact hf
  | cons z zs ih =>
      intro t l hz hsp hf
      show SCForced (scAppList (.app t z) zs) (l.map (scAppList · (z :: zs)))
      rw [show l.map (scAppList · (z :: zs))
          = (l.map (.app · z)).map (scAppList · zs) from by
        rw [List.map_map]; rfl]
      refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_ ?_
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact (hsp t List.mem_cons_self).app z
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
          exact (hsp w (List.mem_cons_of_mem t hw)).app z
      · exact sc_forced_rider (hz z List.mem_cons_self)
          (fun u hu => scSuccRoot_nil_of_spine3 (hsp u hu)) hf

/-- The six turnover states for tower payload `M`. -/
def scMillTurnStates (M : SCTerm) : List SCTerm :=
  [(.app (.app (.app (.app .S .C) (.app .C scMillK)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) M),
   (.app (.app (.app .C (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))) M),
   (.app (.app (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C) M) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
   (.app (.app (.app (.app (.app .C .S) (.app .C .C)) M) (.app .C M)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
   (.app (.app (.app (.app .S M) (.app .C .C)) (.app .C M)) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))),
   (.app (.app (.app M (.app .C M)) (.app (.app .C .C) (.app .C M))) (.app (.app .C scMillK) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))]

/-- The turnover, restated over the named states: from `G 0 m`, six forced fires. -/
theorem scMillTurnStates_forced (m : Nat) :
    SCForced (scMillG 0 m) (scMillTurnStates (scMillT m)) :=
  sc_mill_turnover_forced (scMillT m) (scSucc_nil_of_normal (scMillT_normal m))

/-- Every turnover state is spine-3 when the tower payload is an application. -/
theorem scMillTurnStates_spine3 {M : SCTerm} (hM : ∃ a b, M = .app a b) :
    ∀ u ∈ scMillTurnStates M, SCSpine3 u := by
  obtain ⟨a, b, rfl⟩ := hM
  intro u hu
  simp only [scMillTurnStates, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩

/-- One full revolution from `G 0 m`: six turnover fires, then the descent home under
the freshly emitted junk rider. -/
def scMillRevStates (m : Nat) : List SCTerm :=
  scMillTurnStates (scMillT m)
    ++ (scMillDescentChain m 0 (m + 1)).map (.app · scMillB2)

/-- **The revolution is forced** — from `G 0 m`, the whole cycle is the only reduction. -/
theorem scMillRevStates_forced (m : Nat) :
    SCForced (scMillG 0 m) (scMillRevStates m) := by
  refine SCForced_append (scMillTurnStates_forced m) ?_
  rw [show (scMillTurnStates (scMillT m)).getLastD (scMillG 0 m)
      = .app (scMillG m (m + 1)) scMillB2 from rfl]
  refine sc_forced_rider scMillB2_succ_nil ?_ ?_
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact scSuccRoot_nil_of_spine3 (scMillG_spine3 m (m + 1))
    · exact scSuccRoot_nil_of_spine3 (scMillDescentChain_spine3 m 0 (m + 1) u hu)
  · have h := sc_mill_descent_run_forced m 0 (m + 1)
    rw [Nat.zero_add] at h
    exact h

/-- The revolution ends one tower higher, one junk block richer. -/
theorem scMillRevStates_getLastD (m : Nat) (hm : 1 ≤ m) (dflt : SCTerm) :
    (scMillRevStates m).getLastD dflt = .app (scMillG 0 (m + 1)) scMillB2 := by
  have h1 : (scMillRevStates m).getLastD dflt
      = ((scMillDescentChain m 0 (m + 1)).map (.app · scMillB2)).getLastD
          (.app (scMillG 0 (m + 1)) scMillB2) :=
    List.getLastD_append_right _
      (fun h => scMillDescentChain_ne m 0 (m + 1) hm (List.map_eq_nil_iff.mp h))
      dflt _
  have h2 : ((scMillDescentChain m 0 (m + 1)).map (SCTerm.app · scMillB2)).getLastD
      (SCTerm.app (scMillG 0 (m + 1)) scMillB2)
      = SCTerm.app ((scMillDescentChain m 0 (m + 1)).getLastD (scMillG 0 (m + 1))) scMillB2 :=
    List.getLastD_map
  rw [h1, h2, scMillDescentChain_last 0 (m + 1) m hm]

/-- Revolutions are nonempty chains. -/
theorem scMillRevStates_ne (m : Nat) : scMillRevStates m ≠ [] := by
  show scMillTurnStates (scMillT m) ++ _ ≠ []
  simp [scMillTurnStates]

/-- Every revolution state is spine-3. -/
theorem scMillRevStates_spine3 (m : Nat) :
    ∀ u ∈ scMillRevStates m, SCSpine3 u := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact scMillTurnStates_spine3 (scMillT_isApp m) u h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact (scMillDescentChain_spine3 m 0 (m + 1) w hw).app scMillB2

-- ## Stage 245 piece C: the family, and the climber's no-normal-form theorem.
-- The chain family the principle needs: the forty-four-fire anchor march, the initial
-- three-layer descent, then one ridden revolution per generation — each under the
-- spiral carrier and an ever-deeper junk stack.

/-- The corridor's generation-`k` state: the climber, the spiral ground state, then
tower `4+j` over a `3+j`-deep junk stack under the carrier. -/
def scNoNFF : Nat → SCTerm
  | 0 => scMt5T
  | 1 => .app (.app .C scSpA) (scAppList (scMillG 3 4) (List.replicate 3 scMillB2))
  | j + 2 => .app (.app .C scSpA)
      (scAppList (scMillG 0 (4 + j)) (List.replicate (3 + j) scMillB2))

/-- The generation-`k` forced chain: anchor march, ridden initial descent, then the
ridden revolutions. -/
def scNoNFChain : Nat → List SCTerm
  | 0 => scForcedMarch scMt5T 44
  | 1 => ((scMillDescentChain 3 0 4).map
      (scAppList · (List.replicate 3 scMillB2))).map (.app (.app .C scSpA) ·)
  | j + 2 => ((scMillRevStates (4 + j)).map
      (scAppList · (List.replicate (3 + j) scMillB2))).map (.app (.app .C scSpA) ·)

/-- Every generation's chain is forced. -/
theorem scNoNFF_forced : ∀ k, SCForced (scNoNFF k) (scNoNFChain k)
  | 0 => scForcedMarch_forced 44 scMt5T
  | 1 => by
      refine sc_forced_carrier scSpCarrier_succ_nil
        (fun u _ => scSpCarrier_root_nil u) ?_
      refine sc_forced_riders _ ?_ ?_ ?_
      · intro z hz; rw [List.eq_of_mem_replicate hz]; exact scMillB2_succ_nil
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact scMillG_spine3 3 4
        · exact scMillDescentChain_spine3 3 0 4 u hu
      · exact sc_mill_descent_run_forced 3 0 4
  | j + 2 => by
      refine sc_forced_carrier scSpCarrier_succ_nil
        (fun u _ => scSpCarrier_root_nil u) ?_
      refine sc_forced_riders _ ?_ ?_ ?_
      · intro z hz; rw [List.eq_of_mem_replicate hz]; exact scMillB2_succ_nil
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact scMillG_spine3 0 (4 + j)
        · exact scMillRevStates_spine3 (4 + j) u hu
      · exact scMillRevStates_forced (4 + j)

/-- Each generation's chain ends exactly where the next generation begins. -/
theorem scNoNFChain_last : ∀ k, (scNoNFChain k).getLastD (scNoNFF k) = scNoNFF (k + 1)
  | 0 => by
      have h : (scForcedMarch scMt5T 44).getLastD scMt5T = scSpiral 0 := by decide
      show (scForcedMarch scMt5T 44).getLastD scMt5T = scNoNFF 1
      rw [h, sc_spiral_is_mill]
      rfl
  | 1 => by
      have h1 : (((scMillDescentChain 3 0 4).map
            (scAppList · (List.replicate 3 scMillB2))).map
              (.app (.app .C scSpA) ·)).getLastD
            (SCTerm.app (.app .C scSpA)
              (scAppList (scMillG 3 4) (List.replicate 3 scMillB2)))
          = SCTerm.app (.app .C scSpA)
              (((scMillDescentChain 3 0 4).map
                (scAppList · (List.replicate 3 scMillB2))).getLastD
                  (scAppList (scMillG 3 4) (List.replicate 3 scMillB2))) :=
        List.getLastD_map
      have h2 : ((scMillDescentChain 3 0 4).map
            (scAppList · (List.replicate 3 scMillB2))).getLastD
            (scAppList (scMillG 3 4) (List.replicate 3 scMillB2))
          = scAppList ((scMillDescentChain 3 0 4).getLastD (scMillG 3 4))
              (List.replicate 3 scMillB2) :=
        List.getLastD_map
      show (((scMillDescentChain 3 0 4).map
          (scAppList · (List.replicate 3 scMillB2))).map
            (.app (.app .C scSpA) ·)).getLastD (scNoNFF 1) = scNoNFF 2
      exact h1.trans (by rw [h2, scMillDescentChain_last 0 4 3 (by omega)]; exact rfl)
  | k + 2 => by
      have h1 : (((scMillRevStates (4 + k)).map
            (scAppList · (List.replicate (3 + k) scMillB2))).map
              (.app (.app .C scSpA) ·)).getLastD
            (SCTerm.app (.app .C scSpA)
              (scAppList (scMillG 0 (4 + k)) (List.replicate (3 + k) scMillB2)))
          = SCTerm.app (.app .C scSpA)
              (((scMillRevStates (4 + k)).map
                (scAppList · (List.replicate (3 + k) scMillB2))).getLastD
                  (scAppList (scMillG 0 (4 + k)) (List.replicate (3 + k) scMillB2))) :=
        List.getLastD_map
      have h2 : ((scMillRevStates (4 + k)).map
            (scAppList · (List.replicate (3 + k) scMillB2))).getLastD
            (scAppList (scMillG 0 (4 + k)) (List.replicate (3 + k) scMillB2))
          = scAppList ((scMillRevStates (4 + k)).getLastD (scMillG 0 (4 + k)))
              (List.replicate (3 + k) scMillB2) :=
        List.getLastD_map
      show (((scMillRevStates (4 + k)).map
          (scAppList · (List.replicate (3 + k) scMillB2))).map
            (.app (.app .C scSpA) ·)).getLastD (scNoNFF (k + 2)) = scNoNFF (k + 3)
      refine h1.trans ?_
      rw [h2, scMillRevStates_getLastD (4 + k) (by omega) (scMillG 0 (4 + k))]
      show SCTerm.app (.app .C scSpA)
          (scAppList (scMillG 0 (4 + k + 1)) (List.replicate (3 + k + 1) scMillB2))
        = scNoNFF (k + 3)
      rw [show 4 + k + 1 = 4 + (k + 1) from by omega,
          show 3 + k + 1 = 3 + (k + 1) from by omega]
      exact rfl

/-- No generation's chain is empty. -/
theorem scNoNFChain_ne : ∀ k, scNoNFChain k ≠ []
  | 0 => fun h => by
      have h0 := scNoNFChain_last 0
      rw [h] at h0
      exact absurd h0 (by decide)
  | 1 => fun h => by
      have h' : ((scMillDescentChain 3 0 4).map
          (scAppList · (List.replicate 3 scMillB2))).map
            (SCTerm.app (.app .C scSpA) ·) = [] := h
      exact scMillDescentChain_ne 3 0 4 (by omega)
        (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h'))
  | k + 2 => fun h => by
      have h' : ((scMillRevStates (4 + k)).map
          (scAppList · (List.replicate (3 + k) scMillB2))).map
            (SCTerm.app (.app .C scSpA) ·) = [] := h
      exact scMillRevStates_ne (4 + k)
        (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h'))

/-- **THE CLIMBER NEVER RESTS**: every term reachable from the census's twelve-leaf
climber still has a step — `scMt5T` has no reachable normal form. The corridor is not
just unbounded (Stage 240); it is inescapable: forty-four anchor fires, the initial
descent, and then one forced revolution after another, forever, with the junk stack
and the carrier never opening an exit. -/
theorem sc_mt5T_no_nf : ∀ u, RS.SC.Steps scMt5T u → ∃ v, RS.SC.step u v :=
  sc_forced_forever_no_nf scNoNFF scNoNFChain scNoNFF_forced scNoNFChain_last
    scNoNFChain_ne

-- ## Stage 246: the parametric staircase — unbounded excess along the corridor.
-- The mill's peaks pinned at every scale: right after each turnover the state stands
-- `6m` leaves above the ground it descends to, and the road runs through both. The
-- hand-built floor ladder measured this at three scales; here it is for all of them.

/-- From any member of a checked chain, the reduction continues to the chain's last. -/
theorem scChained_steps_last : ∀ (l : List SCTerm) (t u : SCTerm), SCChained t l →
    u ∈ t :: l → RS.SC.Steps u (l.getLastD t) := by
  intro l
  induction l with
  | nil =>
      intro t u _ hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact @RS.Steps.refl RS.SC u
      · exact absurd hu (List.not_mem_nil)
  | cons v rest ih =>
      intro t u hc hu
      rw [List.getLastD_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact RS.Steps.tail (scSucc_sound hc.1) (ih v v hc.2 List.mem_cons_self)
      · exact ih v u hc.2 hu

/-- Every generation's start is reachable from the climber. -/
theorem scNoNFF_steps : ∀ k, RS.SC.Steps scMt5T (scNoNFF k)
  | 0 => @RS.Steps.refl RS.SC scMt5T
  | k + 1 => by
      have h2 : RS.SC.Steps (scNoNFF k) ((scNoNFChain k).getLastD (scNoNFF k)) :=
        scChained_steps_last (scNoNFChain k) (scNoNFF k) (scNoNFF k)
          (scForced_chained _ _ (scNoNFF_forced k)) List.mem_cons_self
      rw [scNoNFChain_last k] at h2
      exact RS.Steps.trans (scNoNFF_steps k) h2

/-- The peak inside each revolution: right after the turnover, before the descent. -/
def scMillPeak (m : Nat) : SCTerm := .app (scMillG m (m + 1)) scMillB2

/-- The peak is the turnover's last state. -/
theorem scMillPeak_mem (m : Nat) :
    scMillPeak m ∈ scMillTurnStates (scMillT m) :=
  List.Mem.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- The full-dress peak at generation `j`: under the carrier, over the junk stack. -/
def scNoNFPeak (j : Nat) : SCTerm :=
  .app (.app .C scSpA)
    (scAppList (scMillPeak (4 + j)) (List.replicate (3 + j) scMillB2))

/-- The full-dress peak lies on generation `j`'s forced chain. -/
theorem scNoNFPeak_mem (j : Nat) : scNoNFPeak j ∈ scNoNFChain (j + 2) := by
  show _ ∈ ((scMillRevStates (4 + j)).map
      (scAppList · (List.replicate (3 + j) scMillB2))).map
        (SCTerm.app (.app .C scSpA) ·)
  exact List.mem_map_of_mem
    (List.mem_map_of_mem
      (List.mem_append_left _ (scMillPeak_mem (4 + j))))

/-- The climber reaches every peak. -/
theorem scNoNFPeak_reach (j : Nat) : RS.SC.Steps scMt5T (scNoNFPeak j) :=
  RS.Steps.trans (scNoNFF_steps (j + 2))
    (scChained_steps _ _ _ (scForced_chained _ _ (scNoNFF_forced (j + 2)))
      (List.mem_cons_of_mem _ (scNoNFPeak_mem j)))

/-- Every peak descends to the next generation's start. -/
theorem scNoNFPeak_descends (j : Nat) :
    RS.SC.Steps (scNoNFPeak j) (scNoNFF (j + 3)) := by
  have h := scChained_steps_last (scNoNFChain (j + 2)) (scNoNFF (j + 2)) (scNoNFPeak j)
    (scForced_chained _ _ (scNoNFF_forced (j + 2)))
    (List.mem_cons_of_mem _ (scNoNFPeak_mem j))
  rw [scNoNFChain_last (j + 2)] at h
  exact h

/-- Leaf count distributes over an application list. -/
theorem scAppList_size : ∀ (zs : List SCTerm) (t : SCTerm),
    (scAppList t zs).leafCount = t.leafCount + (zs.map SCTerm.leafCount).sum := by
  intro zs
  induction zs with
  | nil => intro t; simp [scAppList]
  | cons z zs ih =>
      intro t
      show (scAppList (.app t z) zs).leafCount = _
      rw [ih (.app t z), List.map_cons, List.sum_cons,
        show (SCTerm.app t z).leafCount = t.leafCount + z.leafCount from rfl]
      omega

/-- The junk block weighs sixteen leaves. -/
theorem scMillB2_size : scMillB2.leafCount = 16 := rfl

/-- The junk stack's total weight. -/
theorem scRepB2_sum : ∀ n : Nat,
    ((List.replicate n scMillB2).map SCTerm.leafCount).sum = 16 * n
  | 0 => rfl
  | n + 1 => by
      show 16 + ((List.replicate n scMillB2).map SCTerm.leafCount).sum = 16 * (n + 1)
      rw [scRepB2_sum n]
      omega

/-- The two-counter state's weight. -/
theorem scMillG_size (a m : Nat) : (scMillG a m).leafCount = 28 + 6 * a + 3 * m := by
  show (scMillT a).leafCount + (1 + (scMillT a).leafCount) + (scMillT m).leafCount = _
  rw [scMillT_size, scMillT_size]
  omega

/-- The peak's weight. -/
theorem scMillPeak_size (m : Nat) : (scMillPeak m).leafCount = 47 + 9 * m := by
  show (scMillG m (m + 1)).leafCount + scMillB2.leafCount = _
  rw [scMillG_size, scMillB2_size]
  omega

/-- The full-dress peak's weight at generation `j`. -/
theorem scNoNFPeak_size (j : Nat) : (scNoNFPeak j).leafCount = 141 + 25 * j := by
  show 1 + scSpA.leafCount
      + (scAppList (scMillPeak (4 + j)) (List.replicate (3 + j) scMillB2)).leafCount = _
  rw [scAppList_size, scRepB2_sum, scMillPeak_size,
    show scSpA.leafCount = 9 from rfl]
  omega

/-- The generation start's weight. -/
theorem scNoNFF_size (j : Nat) : (scNoNFF (j + 3)).leafCount = 117 + 19 * j := by
  show 1 + scSpA.leafCount
      + (scAppList (scMillG 0 (4 + (j + 1)))
          (List.replicate (3 + (j + 1)) scMillB2)).leafCount = _
  rw [scAppList_size, scRepB2_sum, scMillG_size,
    show scSpA.leafCount = 9 from rfl]
  omega

/-- **THE PARAMETRIC STAIRCASE**: excess is unbounded along the corridor — at every
scale `d`, the climber's road climbs to a peak at least `d` leaves above a state the
peak itself still reaches. The floor ladder, at all scales at once. -/
theorem sc_corridor_excess (d : Nat) : ∃ u w : SCTerm,
    RS.SC.Steps scMt5T u ∧ RS.SC.Steps u w ∧ w.leafCount + d ≤ u.leafCount := by
  refine ⟨scNoNFPeak d, scNoNFF (d + 3), scNoNFPeak_reach d,
    scNoNFPeak_descends d, ?_⟩
  rw [scNoNFPeak_size, scNoNFF_size]
  omega

-- ## Stage 247: the reachable-set characterization — the corridor, exactly.
-- The no-NF principle's induction knows more than "everything still steps": it knows
-- WHERE everything is. Extracted here: every term reachable from the family's start
-- lies on the family; instantiated to the climber, with the converse, this is the
-- complete description of the wildest census term's reachable set.

/-- **The family membership theorem**: everything reachable from `F 0` is a generation
start or lies on a generation's chain. -/
theorem sc_forced_family_mem (F : Nat → SCTerm) (chain : Nat → List SCTerm)
    (hf : ∀ k, SCForced (F k) (chain k))
    (hlast : ∀ k, (chain k).getLastD (F k) = F (k + 1))
    (hne : ∀ k, chain k ≠ []) :
    ∀ u, RS.SC.Steps (F 0) u → ∃ k, u = F k ∨ u ∈ chain k := by
  have hmem_succ : ∀ k u, (u = F k ∨ u ∈ chain k) → ∃ w,
      scSucc u = [w] ∧
        ((w = F (k + 1) ∨ w ∈ chain (k + 1)) ∨ w ∈ chain k) := by
    intro k u hu
    rcases hu with rfl | hu
    · cases hc : chain k with
      | nil => exact absurd hc (hne k)
      | cons v rest =>
          have h1 := hf k
          rw [hc] at h1
          exact ⟨v, h1.1, .inr List.mem_cons_self⟩
    · have hwalk : ∀ (l : List SCTerm) (t : SCTerm), SCForced t l →
          l.getLastD t = F (k + 1) → ∀ u ∈ l, ∃ w, scSucc u = [w] ∧
            ((w = F (k + 1) ∨ w ∈ chain (k + 1)) ∨ w ∈ l) := by
        intro l
        induction l with
        | nil => intro t _ _ u hu; exact absurd hu List.not_mem_nil
        | cons v rest ih =>
            intro t hfl hl u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · cases hr : rest with
              | nil =>
                  have hv : u = F (k + 1) := by
                    rw [hr] at hl
                    simpa using hl
                  cases hc2 : chain (k + 1) with
                  | nil => exact absurd hc2 (hne (k + 1))
                  | cons w2 r2 =>
                      have h2 := hf (k + 1)
                      rw [hc2] at h2
                      exact ⟨w2, by rw [hv]; exact h2.1,
                        .inl (.inr List.mem_cons_self)⟩
              | cons v2 r2 =>
                  have h2 := hfl.2
                  rw [hr] at h2
                  exact ⟨v2, h2.1,
                    .inr (List.mem_cons.mpr (.inr List.mem_cons_self))⟩
            · have hl' : rest.getLastD v = F (k + 1) := by
                have hstep : (v :: rest).getLastD t = rest.getLastD v := by
                  cases rest <;> rfl
                rw [← hstep, hl]
              obtain ⟨w, hw, hwm⟩ := ih v hfl.2 hl' u hu'
              exact ⟨w, hw, hwm.imp id (List.mem_cons_of_mem v)⟩
      obtain ⟨w, hw, hwm⟩ := hwalk (chain k) (F k) (hf k) (hlast k) u hu
      exact ⟨w, hw, hwm⟩
  have hreach : ∀ (a u : SCTerm), RS.SC.Steps a u →
      (∃ k, a = F k ∨ a ∈ chain k) → ∃ k, u = F k ∨ u ∈ chain k := by
    intro a u h
    refine h.rec (motive := fun (x y : SCTerm) _ =>
        (∃ k, x = F k ∨ x ∈ chain k) → ∃ k, y = F k ∨ y ∈ chain k) ?_ ?_
    · intro _ hx
      exact hx
    · intro x y c s rest ih hx
      obtain ⟨k, hk⟩ := hx
      obtain ⟨w, hw, hwm⟩ := hmem_succ k x hk
      have hy : y = w := by
        have hm := scSucc_complete s
        rw [hw] at hm
        simpa using hm
      subst hy
      apply ih
      rcases hwm with h1 | h2
      · exact ⟨k + 1, h1.imp id id⟩
      · exact ⟨k, .inr h2⟩
  intro u hsteps
  exact hreach (F 0) u hsteps ⟨0, .inl rfl⟩

/-- **THE CORRIDOR, EXACTLY**: a term is reachable from the census's twelve-leaf
climber if and only if it is a generation start or lies on a generation's forced
chain. The complete reachable set of the wildest known term, in closed form. -/
theorem sc_mt5T_reach_iff (u : SCTerm) :
    RS.SC.Steps scMt5T u ↔ ∃ k, u = scNoNFF k ∨ u ∈ scNoNFChain k := by
  constructor
  · exact sc_forced_family_mem scNoNFF scNoNFChain scNoNFF_forced scNoNFChain_last
      scNoNFChain_ne u
  · rintro ⟨k, rfl | hu⟩
    · exact scNoNFF_steps k
    · exact RS.Steps.trans (scNoNFF_steps k)
        (scChained_steps _ _ _ (scForced_chained _ _ (scNoNFF_forced k))
          (List.mem_cons_of_mem _ hu))

-- ## Stage 248: reachability from the climber is DECIDABLE.
-- The closed-form reachable set plus a size floor per generation turns membership into
-- a terminating search: no state of generation `j+2` weighs less than `59 + 16j`, so a
-- candidate of `n` leaves can only live in the first `n + 2` generations.

/-- The generation size floor: nothing in generation `j+2` weighs less than `59+16j`. -/
theorem scNoNFGen_size_lb (j : Nat) (u : SCTerm)
    (hu : u = scNoNFF (j + 2) ∨ u ∈ scNoNFChain (j + 2)) :
    59 + 16 * j ≤ u.leafCount := by
  rcases hu with rfl | hu
  · show 59 + 16 * j ≤ 1 + scSpA.leafCount
      + (scAppList (scMillG 0 (4 + j)) (List.replicate (3 + j) scMillB2)).leafCount
    rw [scAppList_size, scRepB2_sum, scMillG_size,
      show scSpA.leafCount = 9 from rfl]
    omega
  · have h' : u ∈ ((scMillRevStates (4 + j)).map
        (scAppList · (List.replicate (3 + j) scMillB2))).map
          (SCTerm.app (.app .C scSpA) ·) := hu
    obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp h'
    obtain ⟨w0, _, rfl⟩ := List.mem_map.mp hw1
    show 59 + 16 * j ≤ 1 + scSpA.leafCount
      + (scAppList w0 (List.replicate (3 + j) scMillB2)).leafCount
    rw [scAppList_size, scRepB2_sum, show scSpA.leafCount = 9 from rfl]
    have := SCTerm.leafCount_pos w0
    omega

/-- The reachable set, bounded: only the first `|u| + 2` generations can hold `u`. -/
theorem sc_mt5T_reach_bounded (u : SCTerm) :
    RS.SC.Steps scMt5T u
      ↔ ∃ k, k < u.leafCount + 2 ∧ (u = scNoNFF k ∨ u ∈ scNoNFChain k) := by
  rw [sc_mt5T_reach_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    rcases Nat.lt_or_ge k (u.leafCount + 2) with h | h
    · exact h
    · have hb := scNoNFGen_size_lb (k - 2) u
        (by rw [show k - 2 + 2 = k from by omega]; exact hk)
      omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- The decider: scan the first `|u| + 2` generations. -/
def scMt5TReach (u : SCTerm) : Bool :=
  (List.range (u.leafCount + 2)).any
    (fun k => decide (u = scNoNFF k) || decide (u ∈ scNoNFChain k))

/-- The decider is correct. -/
theorem scMt5TReach_iff (u : SCTerm) :
    scMt5TReach u = true ↔ RS.SC.Steps scMt5T u := by
  rw [sc_mt5T_reach_bounded]
  show ((List.range (u.leafCount + 2)).any
    (fun k => decide (u = scNoNFF k) || decide (u ∈ scNoNFChain k))) = true ↔ _
  simp [List.any_eq_true, List.mem_range]

/-- **REACHABILITY FROM THE CLIMBER IS DECIDABLE**: the first decision procedure for
reachability from a growth-unbounded {S,C} term, certified end to end. -/
instance scMt5TReach_decidable (u : SCTerm) : Decidable (RS.SC.Steps scMt5T u) :=
  decidable_of_iff (scMt5TReach u = true) (scMt5TReach_iff u)

#guard scMt5TReach .S = false
#guard scMt5TReach (.app .S .S) = false

-- ## Stage 249: the six champions are corridors — every n=12 drop-leader is forced.
-- The crash screen's top six terms by drop, probed for 6000 fires each: ZERO branch
-- points, all with mill-signature revolutions whose periods grow arithmetically
-- (+6 or +4 per cycle). Pinned here: five hundred consecutive forced fires apiece.

def scChamp211 : SCTerm := (.app .S (.app (.app (.app (.app .S .S) .C) (.app .S .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)))
def scChamp209 : SCTerm := (.app (.app (.app .S (.app (.app .C .C) .S)) (.app .C .C)) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C))
def scChamp206 : SCTerm := (.app .S (.app (.app (.app (.app .S .S) .C) (.app (.app .S (.app (.app .C .S) (.app .C .C))) .C)) (.app .C .S)))
def scChamp205 : SCTerm := (.app (.app (.app (.app .S .S) .C) (.app (.app .S .C) .C)) (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C)))
def scChamp170 : SCTerm := (.app (.app (.app (.app .C (.app (.app .S .C) .C)) .S) (.app (.app .S (.app (.app .C .S) .C)) .C)) (.app .C .C))
def scChamp159 : SCTerm := (.app (.app (.app .S (.app .S (.app (.app .C .S) .C))) (.app .S (.app (.app .C .S) .C))) (.app .C (.app .C .C)))

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Five hundred forced fires: the n=12 drop champion is a corridor. -/
theorem sc_champ211_corridor : (scForcedMarch scChamp211 500).length = 500 := by decide
/-- Five hundred forced fires apiece: every n=12 drop-leader is a corridor. -/
theorem sc_champ209_corridor : (scForcedMarch scChamp209 500).length = 500 := by decide
theorem sc_champ206_corridor : (scForcedMarch scChamp206 500).length = 500 := by decide
theorem sc_champ205_corridor : (scForcedMarch scChamp205 500).length = 500 := by decide
theorem sc_champ170_corridor : (scForcedMarch scChamp170 500).length = 500 := by decide
theorem sc_champ159_corridor : (scForcedMarch scChamp159 500).length = 500 := by decide

-- ## Stage 250: THE CLIMBER NEVER DEEPENS — flatness over the whole reachable set.
-- The mill's towers are `(C C)(C ·)`-nests, not numerals: no state the climber ever
-- reaches holds a register deeper than one. The wildest term is size-unbounded,
-- dynamically rigid — and numerically FLAT. In particular it is no C10 witness.

theorem scIsReg_app_app (p q x : SCTerm) : scIsReg (.app (.app p q) x) = none := rfl
theorem scIsReg_app_S (x : SCTerm) : scIsReg (.app .S x) = none := rfl
theorem scIsReg_atomC : scIsReg .C = none := rfl
theorem scIsReg_CS : scIsReg (.app .C .S) = some 1 := rfl
theorem scIsReg_CC : scIsReg (.app .C .C) = none := rfl
theorem scIsReg_c_app_app (p q x : SCTerm) :
    scIsReg (.app .C (.app (.app p q) x)) = none := rfl
theorem scIsReg_c_app_S (x : SCTerm) :
    scIsReg (.app .C (.app .S x)) = none := rfl
theorem scIsReg_cc_app_app (p q x : SCTerm) :
    scIsReg (.app .C (.app .C (.app (.app p q) x))) = none := rfl
theorem scIsReg_millT : ∀ m, scIsReg (scMillT m) = none
  | 0 => rfl
  | _ + 1 => rfl

/-- A `C`-parked tower is no numeral. -/
theorem scIsReg_c_millT (m : Nat) : scIsReg (.app .C (scMillT m)) = none := by
  show (scIsReg (scMillT m)).map (· + 1) = none
  rw [scIsReg_millT]
  rfl

/-- Nor is a doubly parked one. -/
theorem scIsReg_cc_millT (m : Nat) :
    scIsReg (.app .C (.app .C (scMillT m))) = none := by
  show (scIsReg (.app .C (scMillT m))).map (· + 1) = none
  rw [scIsReg_c_millT]
  rfl

/-- A tower in function position blocks the register pattern. -/
theorem scIsReg_millT_app (m : Nat) (x : SCTerm) :
    scIsReg (.app (scMillT m) x) = none := by
  obtain ⟨p, q, hp⟩ := scMillT_isApp m
  rw [hp]
  exact scIsReg_app_app p q x

/-- A spine-3 term in function position blocks the register pattern. -/
theorem scIsReg_of_spine3 {u : SCTerm} (h : SCSpine3 u) (z : SCTerm) :
    scIsReg (.app u z) = none := by
  obtain ⟨p, q, g, x, rfl⟩ := h
  exact scIsReg_app_app _ _ _

/-- Spine-3 terms are applications. -/
theorem SCSpine3.isApp {u : SCTerm} (h : SCSpine3 u) : ∃ p q, u = .app p q := by
  obtain ⟨p, q, g, x, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- The towers are flat: no register deeper than one, at any height. -/
theorem scMaxReg_millT : ∀ m, scMaxReg (scMillT m) ≤ 1
  | 0 => Nat.le_refl 1
  | m + 1 => by
      have ih := scMaxReg_millT m
      show scMaxReg (.app (.app .C .C) (.app .C (scMillT m))) ≤ 1
      simp only [scMaxReg, Option.getD, scIsReg_app_app, scIsReg_CC,
        scIsReg_c_millT]
      omega

/-- Flatness climbs one application, absent a fresh register at the root. -/
theorem scMaxReg_app_le {f x : SCTerm} (h : scIsReg (.app f x) = none)
    (hf : scMaxReg f ≤ 1) (hx : scMaxReg x ≤ 1) : scMaxReg (.app f x) ≤ 1 := by
  show max (max (scMaxReg f) (scMaxReg x)) ((scIsReg (.app f x)).getD 0) ≤ 1
  rw [h]
  simp only [Option.getD]
  omega

/-- Every descent state is flat. -/
theorem scMaxReg_descentStates (a m : Nat) :
    ∀ u ∈ scMillDescentStates (scMillT a) (scMillT m), scMaxReg u ≤ 1 := by
  have ha := scMaxReg_millT a
  have hm := scMaxReg_millT m
  intro u hu
  simp only [scMillDescentStates, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [scMaxReg, Option.getD, scIsReg_app_app, scIsReg_CC,
      scIsReg_c_app_app, scIsReg_cc_app_app, scIsReg_c_millT, scIsReg_cc_millT,
      scIsReg_millT_app]; omega)

/-- Every state of the descent run is flat. -/
theorem scMaxReg_descentChain : ∀ (d a m : Nat),
    ∀ u ∈ scMillDescentChain d a m, scMaxReg u ≤ 1
  | 0, _, _ => by intro u hu; exact absurd hu (List.not_mem_nil)
  | d + 1, a, m => by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact scMaxReg_descentStates (a + d) m u h
      · exact scMaxReg_descentChain d a m u h

/-- Every turnover state is flat. -/
theorem scMaxReg_turnStates (m : Nat) :
    ∀ u ∈ scMillTurnStates (scMillT m), scMaxReg u ≤ 1 := by
  have hm := scMaxReg_millT m
  intro u hu
  simp only [scMillTurnStates, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [scMillK, scMaxReg, Option.getD, scIsReg_app_app, scIsReg_app_S,
      scIsReg_CC, scIsReg_CS, scIsReg_c_app_app, scIsReg_c_app_S,
      scIsReg_c_millT, scIsReg_millT_app];
     omega)

/-- The two-counter state is flat. -/
theorem scMaxReg_millG (a m : Nat) : scMaxReg (scMillG a m) ≤ 1 := by
  have ha := scMaxReg_millT a
  have hm := scMaxReg_millT m
  show scMaxReg (.app (.app (scMillT a) (.app .C (scMillT a))) (scMillT m)) ≤ 1
  simp only [scMaxReg, Option.getD, scIsReg_app_app, scIsReg_c_millT,
    scIsReg_millT_app]
  omega

/-- The junk block is flat. -/
theorem scMaxReg_millB2 : scMaxReg scMillB2 = 1 := rfl

/-- Every revolution state is flat. -/
theorem scMaxReg_revStates (m : Nat) :
    ∀ u ∈ scMillRevStates m, scMaxReg u ≤ 1 := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact scMaxReg_turnStates m u h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact scMaxReg_app_le
      (scIsReg_of_spine3 (scMillDescentChain_spine3 m 0 (m + 1) w hw) scMillB2)
      (scMaxReg_descentChain m 0 (m + 1) w hw)
      (Nat.le_of_eq scMaxReg_millB2)

/-- Flatness survives the junk stack. -/
theorem scMaxReg_appList : ∀ (zs : List SCTerm) {t : SCTerm},
    (∃ p q, t = .app p q) → scMaxReg t ≤ 1 →
    (∀ z ∈ zs, scMaxReg z ≤ 1) → scMaxReg (scAppList t zs) ≤ 1 := by
  intro zs
  induction zs with
  | nil => intro t _ ht _; exact ht
  | cons z zs ih =>
      intro t hap ht hz
      obtain ⟨p, q, rfl⟩ := hap
      show scMaxReg (scAppList (.app (.app p q) z) zs) ≤ 1
      exact ih ⟨_, _, rfl⟩
        (scMaxReg_app_le (scIsReg_app_app _ _ _) ht (hz z List.mem_cons_self))
        (fun w hw => hz w (List.mem_cons_of_mem z hw))

/-- Flatness survives the carrier. -/
theorem scMaxReg_carrier {x : SCTerm} (hx : scMaxReg x ≤ 1) :
    scMaxReg (.app (.app .C scSpA) x) ≤ 1 :=
  scMaxReg_app_le (scIsReg_app_app _ _ _)
    (Nat.le_of_eq (rfl : scMaxReg (.app .C scSpA) = 1)) hx

/-- Every generation is flat. -/
theorem scMaxReg_gen : ∀ k, ∀ u, (u = scNoNFF k ∨ u ∈ scNoNFChain k) →
    scMaxReg u ≤ 1
  | 0 => by
      intro u hu
      rcases hu with rfl | hu
      · decide
      · revert hu
        revert u
        decide
  | 1 => by
      intro u hu
      have hrep : ∀ z ∈ List.replicate 3 scMillB2, scMaxReg z ≤ 1 := by
        intro z hz
        rw [List.eq_of_mem_replicate hz]
        exact Nat.le_of_eq scMaxReg_millB2
      rcases hu with rfl | hu
      · exact scMaxReg_carrier
          (scMaxReg_appList _ ⟨_, _, rfl⟩ (scMaxReg_millG 3 4) hrep)
      · have h' : u ∈ ((scMillDescentChain 3 0 4).map
            (scAppList · (List.replicate 3 scMillB2))).map
              (SCTerm.app (.app .C scSpA) ·) := hu
        obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp h'
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw1
        exact scMaxReg_carrier (scMaxReg_appList _
          (scMillDescentChain_spine3 3 0 4 w0 hw0).isApp
          (scMaxReg_descentChain 3 0 4 w0 hw0) hrep)
  | j + 2 => by
      intro u hu
      have hrep : ∀ z ∈ List.replicate (3 + j) scMillB2, scMaxReg z ≤ 1 := by
        intro z hz
        rw [List.eq_of_mem_replicate hz]
        exact Nat.le_of_eq scMaxReg_millB2
      rcases hu with rfl | hu
      · exact scMaxReg_carrier (scMaxReg_appList _ ⟨_, _, rfl⟩
          (scMaxReg_millG 0 (4 + j)) hrep)
      · have h' : u ∈ ((scMillRevStates (4 + j)).map
            (scAppList · (List.replicate (3 + j) scMillB2))).map
              (SCTerm.app (.app .C scSpA) ·) := hu
        obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp h'
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw1
        exact scMaxReg_carrier (scMaxReg_appList _
          (scMillRevStates_spine3 (4 + j) w0 hw0).isApp
          (scMaxReg_revStates (4 + j) w0 hw0) hrep)

/-- **THE CLIMBER NEVER DEEPENS**: no reachable state holds a register deeper than
one. Size-unbounded, dynamically rigid — and numerically flat. -/
theorem sc_mt5T_flat : ∀ u, RS.SC.Steps scMt5T u → scMaxReg u ≤ 1 := by
  intro u h
  obtain ⟨k, hk⟩ := (sc_mt5T_reach_iff u).mp h
  exact scMaxReg_gen k u hk

/-- The climber is no C10 witness: its reachable set misses every depth past one. -/
theorem sc_mt5T_not_deepening :
    ¬ (∀ n : Nat, ∃ u : SCTerm, RS.SC.Steps scMt5T u ∧ n ≤ scMaxReg u) := by
  intro h
  obtain ⟨u, hu, hn⟩ := h 2
  have := sc_mt5T_flat u hu
  omega

-- ## Stage 255: THE LINE — the climber's reachable set is totally ordered.
-- Forcedness means there is only one road: any two reachable states are comparable
-- under reduction. The strongest closed-form corollary of the reachable-set theorem,
-- and the formal seed of every must-pass/all-paths statement about the corridor.

/-- Along a checked chain, any two states are comparable. -/
theorem scChained_comparable : ∀ (l : List SCTerm) (t : SCTerm), SCChained t l →
    ∀ u ∈ t :: l, ∀ v ∈ t :: l, RS.SC.Steps u v ∨ RS.SC.Steps v u := by
  intro l
  induction l with
  | nil =>
      intro t _ u hu v hv
      have hu' : u = t := by
        rcases List.mem_cons.mp hu with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      have hv' : v = t := by
        rcases List.mem_cons.mp hv with h | h
        · exact h
        · exact absurd h List.not_mem_nil
      rw [hu', hv']
      exact .inl (@RS.Steps.refl RS.SC t)
  | cons w rest ih =>
      intro t hc u hu v hv
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact .inl (scChained_steps _ _ _ hc hv)
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact .inr (scChained_steps _ _ _ hc hu)
        · exact ih w hc.2 u hu' v hv'

/-- Any state of generation `k` reduces to the next generation's start. -/
theorem scNoNF_mem_to_next (k : Nat) {u : SCTerm}
    (hu : u = scNoNFF k ∨ u ∈ scNoNFChain k) :
    RS.SC.Steps u (scNoNFF (k + 1)) := by
  have h := scChained_steps_last (scNoNFChain k) (scNoNFF k) u
    (scForced_chained _ _ (scNoNFF_forced k)) (List.mem_cons.mpr hu)
  rw [scNoNFChain_last k] at h
  exact h

/-- Generation starts reduce forward. -/
theorem scNoNFF_steps_from (k : Nat) : ∀ d, RS.SC.Steps (scNoNFF k) (scNoNFF (k + d))
  | 0 => @RS.Steps.refl RS.SC _
  | d + 1 => RS.Steps.trans (scNoNFF_steps_from k d)
      (scNoNF_mem_to_next (k + d) (.inl rfl))

/-- **THE LINE**: any two states reachable from the climber are comparable — the
reachable set is one infinite road, totally ordered by reduction. -/
theorem sc_mt5T_line : ∀ u v, RS.SC.Steps scMt5T u → RS.SC.Steps scMt5T v →
    RS.SC.Steps u v ∨ RS.SC.Steps v u := by
  have cross : ∀ k k', k < k' → ∀ u v, (u = scNoNFF k ∨ u ∈ scNoNFChain k) →
      (v = scNoNFF k' ∨ v ∈ scNoNFChain k') → RS.SC.Steps u v := by
    intro k k' hkk u v hu hv
    have h1 : RS.SC.Steps u (scNoNFF (k + 1)) := scNoNF_mem_to_next k hu
    have h2 : RS.SC.Steps (scNoNFF (k + 1)) (scNoNFF k') := by
      have h := scNoNFF_steps_from (k + 1) (k' - (k + 1))
      rw [show k + 1 + (k' - (k + 1)) = k' from by omega] at h
      exact h
    have h3 : RS.SC.Steps (scNoNFF k') v := by
      rcases hv with rfl | hv
      · exact @RS.Steps.refl RS.SC _
      · exact scChained_steps _ _ _ (scForced_chained _ _ (scNoNFF_forced k'))
          (List.mem_cons_of_mem _ hv)
    exact RS.Steps.trans h1 (RS.Steps.trans h2 h3)
  intro u v hu hv
  obtain ⟨k, hk⟩ := (sc_mt5T_reach_iff u).mp hu
  obtain ⟨k', hk'⟩ := (sc_mt5T_reach_iff v).mp hv
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact .inl (cross k k' h u v hk hk')
  · subst h
    exact scChained_comparable (scNoNFChain k) (scNoNFF k)
      (scForced_chained _ _ (scNoNFF_forced k)) u (List.mem_cons.mpr hk)
      v (List.mem_cons.mpr hk')
  · exact .inr (cross k' k h v u hk' hk)

-- ## Stage 257: THE SWAPMILL — the second engine species, core laws.
-- Inside scChamp170 (and its +4-period siblings) runs a leaner mill: the counter is a
-- bare C-chain `C^k B`, descent is rider ping-pong (one C-fire per layer, two per net
-- pair), and the turnover is three fires through the driver `S ((C S) C) C` — which
-- re-emits the SAME `x·(C x)` pattern that drives the first mill, plus the junk seed
-- `C (C T)`. The driver even lives inside the chain's ten-leaf base: the engine
-- carries its own blueprint. Species one grows 3 leaves per layer and pays 6 fires;
-- the swapmill grows 1 and pays 2 — the leanest G-machine yet seen.

/-- The swap tower: a bare `C`-chain over base `f`. -/
def scSwapT : Nat → SCTerm → SCTerm
  | 0, f => f
  | k + 1, f => .app .C (scSwapT k f)

/-- The swapmill driver's argument block. -/
def scSwapA : SCTerm := .app (.app .C .S) .C

/-- **THE SWAP**: one fire exchanges the two riders and strips a layer. -/
theorem sc_swap (f y z : SCTerm) :
    RS.SC.StepsN 1 (.app (.app (.app .C f) y) z) (.app (.app f z) y) :=
  RS.StepsN.tail (SCStep.C_red f y z) (@RS.StepsN.refl RS.SC _)

/-- **THE DOUBLE SWAP**: two fires strip two layers and restore rider order. -/
theorem sc_swap2 (f y z : SCTerm) :
    RS.SC.StepsN 2 (.app (.app (.app .C (.app .C f)) y) z) (.app (.app f y) z) :=
  RS.StepsN.tail (SCStep.C_red (.app .C f) y z)
    (RS.StepsN.tail (SCStep.C_red f z y) (@RS.StepsN.refl RS.SC _))

/-- **THE SWAP DESCENT**: an even chain unwinds in one fire per layer, riders home. -/
theorem sc_swap_run : ∀ (j : Nat) (f y z : SCTerm),
    RS.SC.StepsN (2 * j) (.app (.app (scSwapT (2 * j) f) y) z) (.app (.app f y) z)
  | 0, f, y, z => @RS.StepsN.refl RS.SC _
  | j + 1, f, y, z => by
      show RS.SC.StepsN (2 * j + 2)
        (.app (.app (scSwapT (2 * j + 2) f) y) z) (.app (.app f y) z)
      have h := RS.StepsN.trans (sc_swap2 (scSwapT (2 * j) f) y z)
        (sc_swap_run j f y z)
      rw [show (2 : Nat) + 2 * j = 2 * j + 2 from by omega] at h
      exact h

/-- **THE SWAP TURNOVER**: three fires through the driver re-emit the mill pattern
`T·(C T)` and the junk seed `C (C T)`. -/
theorem sc_swap_turnover (T : SCTerm) :
    RS.SC.StepsN 3 (.app (.app (.app .S scSwapA) .C) T)
      (.app (.app T (.app .C T)) (.app .C (.app .C T))) :=
  RS.StepsN.tail (SCStep.S_red scSwapA .C T)
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S .C T))
      (RS.StepsN.tail (SCStep.S_red T .C (.app .C T)) (@RS.StepsN.refl RS.SC _)))

-- ## Stage 258: the swapmill cycle — turnover and descent composed, and the reseed.
-- The abstract revolution, parametric in BOTH the layer count and the base: from the
-- driver over an even chain, `3 + 2j` fires reach the base holding `C T` — and `C T`
-- IS the next tower: regrowth costs nothing, the turnover's junk seed pays for it.
-- The concrete base then reseeds in two fires, handing `(C T)` its own successor.

/-- The swapmill's ten-leaf base, as found in scChamp170's valleys: it carries the
driver inside itself. -/
def scSwapB : SCTerm :=
  .app (.app .C .C) (.app (.app .C (.app (.app .S scSwapA) .C)) (.app .C .C))

/-- **THE SWAPMILL CYCLE**: turnover then full descent, parametric in layer count and
base — `3 + 2j` fires from the driver to the base holding the grown tower `C T`. -/
theorem sc_swap_cycle (j : Nat) (B : SCTerm) :
    RS.SC.StepsN (3 + 2 * j)
      (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) B))
      (.app (.app B (.app .C (scSwapT (2 * j) B)))
        (.app .C (.app .C (scSwapT (2 * j) B)))) :=
  RS.StepsN.trans (sc_swap_turnover (scSwapT (2 * j) B))
    (sc_swap_run j B (.app .C (scSwapT (2 * j) B))
      (.app .C (.app .C (scSwapT (2 * j) B))))

/-- **THE RESEED**: the concrete base hands its riders forward in two fires,
exposing the junk block `G = (C (S scSwapA C)) (C C)`. -/
theorem sc_swap_reseed (y z : SCTerm) :
    RS.SC.StepsN 2 (.app (.app scSwapB y) z)
      (.app (.app y z)
        (.app (.app .C (.app (.app .S scSwapA) .C)) (.app .C .C))) :=
  RS.StepsN.tail
    (SCStep.appL
      (SCStep.C_red .C (.app (.app .C (.app (.app .S scSwapA) .C)) (.app .C .C)) y))
    (RS.StepsN.tail
      (SCStep.C_red y (.app (.app .C (.app (.app .S scSwapA) .C)) (.app .C .C)) z)
      (@RS.StepsN.refl RS.SC _))

-- ## Stage 260: THE UNIT DROP LAW — no fire loses more than one leaf.
-- The arithmetic beneath the storm floor: an S-fire duplicates its third argument and
-- never shrinks (Δ = |x| − 1 ≥ 0); a C-fire drops exactly its own head (Δ = −1). So
-- any path's total descent is bounded by its C-fire count — and the probes show storm
-- states hold only a handful of C-redexes (median 9), which is why adversarial digs
-- max out at 26: the drop budget IS the C-redex inventory.

/-- **THE UNIT DROP LAW**: every fire loses at most one leaf. -/
theorem sc_unit_drop : ∀ {t u : SCTerm}, RS.SC.step t u →
    t.leafCount ≤ u.leafCount + 1 := by
  intro t u h
  induction h with
  | S_red f g x =>
      show SCTerm.leafCount .S + f.leafCount + g.leafCount + x.leafCount
        ≤ f.leafCount + x.leafCount + (g.leafCount + x.leafCount) + 1
      have := SCTerm.leafCount_pos x
      show 1 + f.leafCount + g.leafCount + x.leafCount ≤ _
      omega
  | C_red f g x =>
      show SCTerm.leafCount .C + f.leafCount + g.leafCount + x.leafCount
        ≤ f.leafCount + x.leafCount + g.leafCount + 1
      show 1 + f.leafCount + g.leafCount + x.leafCount ≤ _
      omega
  | appL h ih =>
      show _ + _ ≤ _ + _ + 1
      omega
  | appR h ih =>
      show _ + _ ≤ _ + _ + 1
      omega

/-- **THE DESCENT SPEED LIMIT**: over `n` fires, at most `n` leaves are lost — reaching
a small term from a big one takes at least their size difference in fires. -/
theorem sc_descent_speed : ∀ {n : Nat} {t u : SCTerm}, RS.SC.StepsN n t u →
    t.leafCount ≤ u.leafCount + n := by
  intro n t u h
  refine h.rec (motive := fun n t u _ =>
      SCTerm.leafCount t ≤ SCTerm.leafCount u + n) ?_ ?_
  · intro a
    exact Nat.le_refl _
  · intro m a b c s rest ih
    have h1 := sc_unit_drop s
    omega

-- ## Stage 262: THE COLD LAW — C-fires never mint C-redexes.
-- The probe said it (390 C-fires, not one inventory increase); here is why. The
-- fired redex is consumed, and at most one of the two fresh application nodes can
-- complete a new redex — paid for exactly by the head shape the fire destroys. The
-- invariant is `Cinv + isC3` (inventory plus a two-spine head indicator), monotone
-- under every C-fire. The ninth wall, and one half of C14's minting ledger.

/-- Indicator: the atom `C`. -/
def scIsAtomC : SCTerm → Nat
  | .C => 1
  | _ => 0

/-- Indicator: a `C`-headed one-app (whose parent-of-parent is a redex). -/
def scIsHd1C : SCTerm → Nat
  | .app .C _ => 1
  | _ => 0

/-- Indicator: a `C`-headed two-spine (the shape that makes its parent a redex). -/
def scIsC3 : SCTerm → Nat
  | .app (.app .C _) _ => 1
  | _ => 0

/-- The C-redex inventory. -/
def scCInv : SCTerm → Nat
  | .S => 0
  | .C => 0
  | .app a b => scIsC3 a + scCInv a + scCInv b

/-- The two-spine indicator of an application, read off its function part. -/
theorem scIsC3_app (p q : SCTerm) : scIsC3 (.app p q) = scIsHd1C p := by
  rcases p with _ | _ | ⟨(_ | _ | ⟨a, b⟩), s⟩ <;> rfl

/-- The one-app indicator of an application, read off its function part. -/
theorem scIsHd1C_app (p q : SCTerm) : scIsHd1C (.app p q) = scIsAtomC p := by
  cases p <;> rfl

/-- The three head shapes are mutually exclusive. -/
theorem sc_shape_excl (x : SCTerm) :
    scIsHd1C x + scIsC3 x + scIsAtomC x ≤ 1 := by
  rcases x with _ | _ | ⟨(_ | _ | ⟨(_ | _ | ⟨a, b⟩), s⟩), v⟩ <;> simp [scIsHd1C, scIsC3, scIsAtomC]

/-- The two-spine indicator is at most one. -/
theorem scIsC3_le_one (q : SCTerm) : scIsC3 q ≤ 1 := by
  have := sc_shape_excl q
  omega

/-- Reading the two-spine indicator backwards. -/
theorem scIsC3_eq_one {q : SCTerm} (h : scIsC3 q = 1) :
    ∃ w v, q = .app (.app .C w) v := by
  rcases q with _ | _ | ⟨(_ | _ | ⟨(_ | _ | ⟨a, b⟩), s⟩), v⟩
  · simp [scIsC3] at h
  · simp [scIsC3] at h
  · simp [scIsC3] at h
  · simp [scIsC3] at h
  · simp [scIsC3] at h
  · exact ⟨s, v, rfl⟩
  · simp [scIsC3] at h

/-- C-steps fire inside applications. -/
theorem scStepC_src_app {r r' : SCTerm} (h : SCStepC r r') :
    ∃ a b, r = .app a b := by
  cases h with
  | C_red x y z => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

/-- C-steps land on applications. -/
theorem scStepC_tgt_app {r r' : SCTerm} (h : SCStepC r r') :
    ∃ a b, r' = .app a b := by
  cases h with
  | C_red x y z => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

/-- The one-app head indicator is invariant under C-fires. -/
theorem scStepC_hd1C {p p' : SCTerm} (h : SCStepC p p') :
    scIsHd1C p' = scIsHd1C p := by
  cases h with
  | C_red x y z => rfl
  | appL h' =>
      obtain ⟨a, b, rfl⟩ := scStepC_src_app h'
      obtain ⟨a', b', rfl⟩ := scStepC_tgt_app h'
      rfl
  | appR h' =>
      rename_i r s s'
      cases r <;> rfl

/-- Two-spines stay two-spines under C-fires: the root cannot fire, and inner fires
preserve the skeleton. -/
theorem scStepC_c3 {w v u : SCTerm}
    (h : SCStepC (.app (.app .C w) v) u) : scIsC3 u = 1 := by
  cases h with
  | appL h' =>
      cases h' with
      | appL h'' => cases h''
      | appR h'' => rfl
  | appR h' => rfl

/-- **The cold invariant**: `Cinv + isC3` never increases across a C-fire. -/
theorem scStepC_psi : ∀ {t u : SCTerm}, SCStepC t u →
    scCInv u + scIsC3 u ≤ scCInv t + scIsC3 t := by
  intro t u h
  induction h with
  | C_red x y z =>
      have e1 : scCInv (.app (.app (.app .C x) y) z)
          = 1 + scCInv x + scCInv y + scCInv z := by
        show 1 + (0 + (0 + 0 + scCInv x) + scCInv y) + scCInv z = _
        omega
      have e2 : scCInv (.app (.app x z) y)
          = scIsHd1C x + (scIsC3 x + scCInv x + scCInv z) + scCInv y := by
        show scIsC3 (.app x z) + (scIsC3 x + scCInv x + scCInv z) + scCInv y = _
        rw [scIsC3_app]
      have e3 : scIsC3 (.app (.app x z) y) = scIsAtomC x := by
        rw [scIsC3_app, scIsHd1C_app]
      have e4 : scIsC3 (.app (.app (.app .C x) y) z) = 0 := rfl
      have e5 := sc_shape_excl x
      rw [e1, e2, e3, e4]
      omega
  | appL h' ih =>
      rename_i p p' q
      rw [show scCInv (.app p' q) = scIsC3 p' + scCInv p' + scCInv q from rfl,
        show scCInv (.app p q) = scIsC3 p + scCInv p + scCInv q from rfl,
        scIsC3_app, scIsC3_app, scStepC_hd1C h']
      omega
  | appR h' ih =>
      rename_i p q q'
      rw [show scCInv (.app p q') = scIsC3 p + scCInv p + scCInv q' from rfl,
        show scCInv (.app p q) = scIsC3 p + scCInv p + scCInv q from rfl,
        scIsC3_app, scIsC3_app]
      have hq : scCInv q' ≤ scCInv q := by
        rcases hc : scIsC3 q with _ | n
        · omega
        · have hone : scIsC3 q = 1 := by
            have := scIsC3_le_one q
            omega
          obtain ⟨w, v, rfl⟩ := scIsC3_eq_one hone
          have h1 := scStepC_c3 h'
          have h2 : scIsC3 (.app (.app .C w) v) = 1 := rfl
          omega
      omega

/-- **THE COLD LAW**: a C-fire never increases the C-redex inventory. -/
theorem sc_cold_law {t u : SCTerm} (h : SCStepC t u) : scCInv u ≤ scCInv t := by
  have hpsi := scStepC_psi h
  rcases hc : scIsC3 t with _ | n
  · omega
  · have hone : scIsC3 t = 1 := by
      have := scIsC3_le_one t
      omega
    obtain ⟨w, v, rfl⟩ := scIsC3_eq_one hone
    have h1 := scStepC_c3 h
    have h2 : scIsC3 (.app (.app .C w) v) = 1 := rfl
    omega

-- ## Stage 263: THE MINTING LAW — inventory growth is paid for in leaves.
-- The hot half of C14's ledger, for the FULL step relation: across any fire, the
-- C-redex inventory (plus the head indicator) grows by at most the leaf growth plus
-- two. An S-fire's mint is dominated by its own duplication — a term's inventory
-- sits strictly below its leaf count — and a C-fire's mint is paid by the shape it
-- destroys. With the cold law and the unit drop law, every reduction's descent
-- budget is now accounted: drops come from C-fires, C-fires come from inventory,
-- and inventory comes from growth.

/-- Inventory sits strictly below leaf count. -/
theorem scCInv_succ_le_leaf : ∀ t : SCTerm, scCInv t + 1 ≤ t.leafCount
  | .S => Nat.le_refl 1
  | .C => Nat.le_refl 1
  | .app a b => by
      have ha := scCInv_succ_le_leaf a
      have hb := scCInv_succ_le_leaf b
      have hc := scIsC3_le_one a
      show scIsC3 a + scCInv a + scCInv b + 1 ≤ a.leafCount + b.leafCount
      omega

/-- Full steps fire inside applications. -/
theorem scStep_src_app {r r' : SCTerm} (h : SCStep r r') :
    ∃ a b, r = .app a b := by
  cases h with
  | S_red f g x => exact ⟨_, _, rfl⟩
  | C_red f g x => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

/-- Full steps land on applications. -/
theorem scStep_tgt_app {r r' : SCTerm} (h : SCStep r r') :
    ∃ a b, r' = .app a b := by
  cases h with
  | S_red f g x => exact ⟨_, _, rfl⟩
  | C_red f g x => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

/-- The one-app head indicator is invariant under all fires. -/
theorem scStep_hd1C {p p' : SCTerm} (h : SCStep p p') :
    scIsHd1C p' = scIsHd1C p := by
  cases h with
  | S_red f g x => rfl
  | C_red f g x => rfl
  | appL h' =>
      obtain ⟨a, b, rfl⟩ := scStep_src_app h'
      obtain ⟨a', b', rfl⟩ := scStep_tgt_app h'
      rfl
  | appR h' =>
      rename_i r s s'
      cases r <;> rfl

/-- Two-spines stay two-spines under all fires. -/
theorem scStep_c3 {w v u : SCTerm}
    (h : SCStep (.app (.app .C w) v) u) : scIsC3 u = 1 := by
  cases h with
  | appL h' =>
      cases h' with
      | appL h'' => cases h''
      | appR h'' => rfl
  | appR h' => rfl

/-- **THE MINTING LAW**: across any fire, inventory-plus-indicator grows by at most
the leaf growth plus two. -/
theorem sc_minting_law : ∀ {t u : SCTerm}, SCStep t u →
    scCInv u + scIsC3 u + t.leafCount
      ≤ scCInv t + scIsC3 t + u.leafCount + 2 := by
  intro t u h
  induction h with
  | S_red f g x =>
      have e1 : scCInv (.app (.app (.app .S f) g) x)
          = scCInv f + scCInv g + scCInv x := by
        show 0 + (0 + (0 + 0 + scCInv f) + scCInv g) + scCInv x = _
        omega
      have e2 : scCInv (.app (.app f x) (.app g x))
          = scIsHd1C f + (scIsC3 f + scCInv f + scCInv x)
            + (scIsC3 g + scCInv g + scCInv x) := by
        show scIsC3 (.app f x) + (scIsC3 f + scCInv f + scCInv x)
          + (scIsC3 g + scCInv g + scCInv x) = _
        rw [scIsC3_app]
      have e3 : scIsC3 (.app (.app f x) (.app g x)) = scIsAtomC f := by
        rw [scIsC3_app, scIsHd1C_app]
      have e4 : scIsC3 (.app (.app (.app .S f) g) x) = 0 := rfl
      have e5 := sc_shape_excl f
      have e6 := scIsC3_le_one g
      have e7 := scCInv_succ_le_leaf x
      have e8 : (SCTerm.app (.app (.app .S f) g) x).leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := by
        show 1 + f.leafCount + g.leafCount + x.leafCount = _
        omega
      have e9 : (SCTerm.app (.app f x) (.app g x)).leafCount
          = f.leafCount + x.leafCount + (g.leafCount + x.leafCount) := rfl
      rw [e1, e2, e3, e4, e8, e9]
      omega
  | C_red f g x =>
      have e1 : scCInv (.app (.app (.app .C f) g) x)
          = 1 + scCInv f + scCInv g + scCInv x := by
        show 1 + (0 + (0 + 0 + scCInv f) + scCInv g) + scCInv x = _
        omega
      have e2 : scCInv (.app (.app f x) g)
          = scIsHd1C f + (scIsC3 f + scCInv f + scCInv x) + scCInv g := by
        show scIsC3 (.app f x) + (scIsC3 f + scCInv f + scCInv x) + scCInv g = _
        rw [scIsC3_app]
      have e3 : scIsC3 (.app (.app f x) g) = scIsAtomC f := by
        rw [scIsC3_app, scIsHd1C_app]
      have e4 : scIsC3 (.app (.app (.app .C f) g) x) = 0 := rfl
      have e5 := sc_shape_excl f
      have e8 : (SCTerm.app (.app (.app .C f) g) x).leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := by
        show 1 + f.leafCount + g.leafCount + x.leafCount = _
        omega
      have e9 : (SCTerm.app (.app f x) g).leafCount
          = f.leafCount + x.leafCount + g.leafCount := rfl
      rw [e1, e2, e3, e4, e8, e9]
      omega
  | appL h' ih =>
      rename_i p p' q
      rw [show scCInv (.app p' q) = scIsC3 p' + scCInv p' + scCInv q from rfl,
        show scCInv (.app p q) = scIsC3 p + scCInv p + scCInv q from rfl,
        scIsC3_app, scIsC3_app, scStep_hd1C h',
        show (SCTerm.app p' q).leafCount = p'.leafCount + q.leafCount from rfl,
        show (SCTerm.app p q).leafCount = p.leafCount + q.leafCount from rfl]
      omega
  | appR h' ih =>
      rename_i p q q'
      rw [show scCInv (.app p q') = scIsC3 p + scCInv p + scCInv q' from rfl,
        show scCInv (.app p q) = scIsC3 p + scCInv p + scCInv q from rfl,
        scIsC3_app, scIsC3_app,
        show (SCTerm.app p q').leafCount = p.leafCount + q'.leafCount from rfl,
        show (SCTerm.app p q).leafCount = p.leafCount + q.leafCount from rfl]
      have hq : scCInv q' + q.leafCount ≤ scCInv q + q'.leafCount + 2 := by
        rcases hc : scIsC3 q with _ | n
        · omega
        · have hone : scIsC3 q = 1 := by
            have := scIsC3_le_one q
            omega
          obtain ⟨w, v, rfl⟩ := scIsC3_eq_one hone
          have h1 := scStep_c3 h'
          have h2 : scIsC3 (.app (.app .C w) v) = 1 := rfl
          omega
      omega

-- ## Stage 266: the integrated minting law — the ledger, summed along any path.
-- Over `n` fires, inventory-plus-indicator grows by at most the net leaf growth plus
-- `2n`. With the descent speed limit this bounds every reduction's bookkeeping from
-- both sides: leaves fall at most one per fire, and the C-redex stock that pays for
-- those falls is minted at a bounded exchange rate against the leaves gained.

/-- **The integrated minting law**: over `n` fires, inventory grows by at most the
net leaf growth plus `2n`. -/
theorem sc_minting_run : ∀ {n : Nat} {t u : SCTerm}, RS.SC.StepsN n t u →
    scCInv u + scIsC3 u + t.leafCount
      ≤ scCInv t + scIsC3 t + u.leafCount + 2 * n := by
  intro n t u h
  refine h.rec (motive := fun n t u _ =>
      scCInv u + scIsC3 u + SCTerm.leafCount t
        ≤ scCInv t + scIsC3 t + SCTerm.leafCount u + 2 * n) ?_ ?_
  · intro a
    omega
  · intro m a b c s rest ih
    have h1 := sc_minting_law s
    omega

-- ## Stage 267: THE RIDDEN REVOLUTION — the swapmill's full cycle, generic riders.
-- The revolution decomposes into seven phases, five already pinned: the cycle
-- (turnover + first descent), the reseed, a one-fire trigger, the SECOND descent
-- (the same run law), a second reseed, and the one-fire REBIRTH — where the junk
-- block `J₁ = (C driver)(C C)` reveals itself as a parked copy of the driver, and
-- the twice-wrapped old tower `C (C T)` becomes the new tower. Growth by wrapping,
-- rebirth by unparking: the engine's whole biography in `4j + 9` fires, and the law
-- is fully generic in the rider stack — the junk pairs `(C C, J₁)` are emitted in
-- front and nothing behind them is ever touched.

/-- The swapmill's junk block: the driver, C-parked over `C C` — the reseed's gift. -/
def scSwapJ1 : SCTerm :=
  .app (.app .C (.app (.app .S scSwapA) .C)) (.app .C .C)

/-- **THE TRIGGER**: one fire hands the fresh junk to the tower. -/
theorem sc_swap_trigger (T z : SCTerm) :
    RS.SC.StepsN 1
      (.app (.app (.app .C T) z) scSwapJ1)
      (.app (.app T scSwapJ1) z) :=
  RS.StepsN.tail (SCStep.C_red T z scSwapJ1) (@RS.StepsN.refl RS.SC _)

/-- **THE REBIRTH**: one fire unparks the driver from the junk block, and the
twice-wrapped tower rides into place. -/
theorem sc_swap_rebirth (w z : SCTerm) :
    RS.SC.StepsN 1
      (.app (.app scSwapJ1 w) z)
      (.app (.app (.app (.app (.app .S scSwapA) .C) w) (.app .C .C)) z) :=
  RS.StepsN.tail
    (SCStep.appL (SCStep.C_red (.app (.app .S scSwapA) .C) (.app .C .C) w))
    (@RS.StepsN.refl RS.SC _)

/-- **THE RIDDEN REVOLUTION**: from the driver over an even tower, under ANY rider
stack, `4j + 9` fires reach the driver over the tower-plus-two, with the junk pair
`(C C, J₁)` emitted in front of the untouched stack. -/
theorem sc_swap_revolution (j : Nat) (zs : List SCTerm) :
    RS.SC.StepsN (4 * j + 9)
      (scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) scSwapB)) zs)
      (scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j + 2) scSwapB))
        (.app .C .C :: scSwapJ1 :: zs)) := by
  have core : RS.SC.StepsN (4 * j + 9)
      (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) scSwapB))
      (scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j + 2) scSwapB))
        [.app .C .C, scSwapJ1]) := by
    have h1 := sc_swap_cycle j scSwapB
    have h2 := sc_swap_reseed (.app .C (scSwapT (2 * j) scSwapB))
      (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
    have h3 := sc_swap_trigger (scSwapT (2 * j) scSwapB)
      (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
    have h4 := sc_swap_run j scSwapB scSwapJ1
      (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
    have h5 := sc_swap_reseed scSwapJ1
      (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
    have h6 := sc_swap_rebirth
      (.app .C (.app .C (scSwapT (2 * j) scSwapB))) scSwapJ1
    have hcomp := RS.StepsN.trans h1 (RS.StepsN.trans h2 (RS.StepsN.trans h3
      (RS.StepsN.trans h4 (RS.StepsN.trans h5 h6))))
    rw [show 3 + 2 * j + (2 + (1 + (2 * j + (2 + 1)))) = 4 * j + 9 from by omega] at hcomp
    exact hcomp
  have lifted := scStepsN_appList zs core
  rw [← scAppList_append] at lifted
  exact lifted

-- ## Stage 268: THE SWAPMILL IS ETERNAL — the second engine runs forever.
-- Iterating the ridden revolution: from the fifteen-leaf pure seed, every number of
-- revolutions is realized, the tower climbs two per cycle, and the junk pairs pile
-- up in front of a stack nothing ever touches. The second species' analog of
-- sc_mill_eternal and sc_corridor_unbounded, at half the leaf budget.

/-- `r` revolutions' worth of emitted junk pairs. -/
def scSwapPairs : Nat → List SCTerm
  | 0 => []
  | r + 1 => .app .C .C :: scSwapJ1 :: scSwapPairs r

/-- Uniform pairs slide past one pair. -/
theorem scSwapPairs_shift : ∀ (r : Nat) (zs : List SCTerm),
    scSwapPairs r ++ .app .C .C :: scSwapJ1 :: zs
      = .app .C .C :: scSwapJ1 :: (scSwapPairs r ++ zs)
  | 0, zs => rfl
  | r + 1, zs => by
      show .app .C .C :: scSwapJ1 :: (scSwapPairs r ++ .app .C .C :: scSwapJ1 :: zs)
        = .app .C .C :: scSwapJ1 :: (.app .C .C :: scSwapJ1 :: (scSwapPairs r ++ zs))
      rw [scSwapPairs_shift r zs]

/-- The swapmill's state after `r` revolutions from tower height `2j`. -/
def scSwapState (j : Nat) (zs : List SCTerm) : SCTerm :=
  scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) scSwapB)) zs

/-- **THE SWAPMILL IS ETERNAL**: every revolution count is realized. -/
theorem sc_swap_eternal : ∀ (r j : Nat) (zs : List SCTerm),
    RS.SC.Steps (scSwapState j zs) (scSwapState (j + r) (scSwapPairs r ++ zs))
  | 0, j, zs => @RS.Steps.refl RS.SC _
  | r + 1, j, zs => by
      have h1 : RS.SC.Steps (scSwapState j zs)
          (scSwapState (j + 1) (.app .C .C :: scSwapJ1 :: zs)) := by
        have h := sc_swap_revolution j zs
        rw [show 2 * j + 2 = 2 * (j + 1) from by omega] at h
        exact RS.StepsN.toSteps h
      have h2 := sc_swap_eternal r (j + 1) (.app .C .C :: scSwapJ1 :: zs)
      have h := RS.Steps.trans h1 h2
      rw [show j + 1 + r = j + (r + 1) from by omega] at h
      rw [show scSwapPairs (r + 1) ++ zs
          = scSwapPairs r ++ (.app .C .C :: scSwapJ1 :: zs) from
        (scSwapPairs_shift r zs).symm]
      exact h

/-- The tower's weight. -/
theorem scSwapT_size : ∀ (k : Nat) (f : SCTerm),
    (scSwapT k f).leafCount = k + f.leafCount
  | 0, f => by show f.leafCount = 0 + f.leafCount; omega
  | k + 1, f => by
      show 1 + (scSwapT k f).leafCount = _
      rw [scSwapT_size k f]
      omega

/-- **THE SECOND CORRIDOR IS INFINITE**: the fifteen-leaf pure swapmill seed has an
unbounded reachable set. -/
theorem sc_swap_unbounded (n : Nat) :
    ∃ u, RS.SC.Steps (scSwapState 0 []) u ∧ n ≤ u.leafCount := by
  have hs := sc_swap_eternal n 0 []
  rw [Nat.zero_add] at hs
  refine ⟨scSwapState n (scSwapPairs n ++ []), hs, ?_⟩
  show n ≤ (scAppList (.app (.app (.app .S scSwapA) .C)
    (scSwapT (2 * n) scSwapB)) (scSwapPairs n ++ [])).leafCount
  have h := scAppList_leaf_ge (scSwapPairs n ++ [])
    (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * n) scSwapB))
  have h2 : (SCTerm.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * n) scSwapB)).leafCount
      = 5 + (scSwapT (2 * n) scSwapB).leafCount := by
    show 1 + 3 + 1 + (scSwapT (2 * n) scSwapB).leafCount = _
    omega
  rw [scSwapT_size] at h2
  have h3 : scSwapB.leafCount = 10 := rfl
  omega

-- ## Stage 269: THE FORCED SWAPMILL — every phase is the only move.
-- SCForced versions of the revolution's phases: towers of C over a normal base are
-- normal, the ping-pong run is forced at every layer (with the riders swapping), and
-- the four concrete phases (turnover, reseed, trigger, rebirth) are forced given
-- normal payloads. The generic pipeline (family membership, no-normal-form,
-- decidability) is already proved once and for all — these are its inputs.

/-- Towers over a normal base are normal. -/
theorem scSwapT_succ_nil {f : SCTerm} (hf : scSucc f = []) :
    ∀ k, scSucc (scSwapT k f) = []
  | 0 => hf
  | k + 1 => by
      show scSuccRoot (.app .C (scSwapT k f))
        ++ (scSucc .C).map (fun f' => .app f' (scSwapT k f))
        ++ (scSucc (scSwapT k f)).map (fun x' => .app .C x') = []
      rw [scSwapT_succ_nil hf k]
      rfl

/-- The base and the junk block are inert. -/
theorem scSwapB_succ_nil : scSucc scSwapB = [] := rfl
theorem scSwapJ1_succ_nil : scSucc scSwapJ1 = [] := rfl

/-- The ping-pong run's states: one swap per layer, riders alternating. -/
def scSwapRunChain : (d : Nat) → SCTerm → SCTerm → SCTerm → List SCTerm
  | 0, _, _, _ => []
  | d + 1, f, y, z =>
      (.app (.app (scSwapT d f) z) y) :: scSwapRunChain d f z y

/-- **The run is forced**: at every layer, the swap is the only move. -/
theorem scSwapRun_forced : ∀ (d : Nat) (f y z : SCTerm),
    scSucc f = [] → scSucc y = [] → scSucc z = [] →
    SCForced (.app (.app (scSwapT d f) y) z) (scSwapRunChain d f y z)
  | 0, _, _, _ => fun _ _ _ => trivial
  | d + 1, f, y, z => by
      intro hf hy hz
      refine ⟨?_, scSwapRun_forced d f z y hf hz hy⟩
      show scSucc (.app (.app (.app .C (scSwapT d f)) y) z)
        = [.app (.app (scSwapT d f) z) y]
      simp [scSucc, scSuccRoot, scSwapT_succ_nil hf, hy, hz]

/-- The run chain is never empty for positive height. -/
theorem scSwapRunChain_ne (d : Nat) (f y z : SCTerm) :
    scSwapRunChain (d + 1) f y z ≠ [] := by
  show _ :: _ ≠ []
  simp

/-- A positive even run ends at the base with riders home. -/
theorem scSwapRunChain_last : ∀ (j : Nat) (f y z dflt : SCTerm), 1 ≤ j →
    (scSwapRunChain (2 * j) f y z).getLastD dflt = .app (.app f y) z := by
  intro j
  induction j with
  | zero => intro _ _ _ _ h; omega
  | succ j ih =>
      intro f y z dflt _
      show ((.app (.app (scSwapT (2 * j + 1) f) z) y)
        :: (.app (.app (scSwapT (2 * j) f) y) z)
        :: scSwapRunChain (2 * j) f y z).getLastD dflt = .app (.app f y) z
      rw [List.getLastD_cons, List.getLastD_cons]
      cases j with
      | zero => rfl
      | succ j' => exact ih f y z _ (by omega)

/-- **The turnover is forced**: with a normal tower, each of its three fires is the
only possible fire. -/
theorem sc_swap_turnover_forced (T : SCTerm) (hT : scSucc T = []) :
    SCForced (.app (.app (.app .S scSwapA) .C) T)
      [(.app (.app scSwapA T) (.app .C T)),
       (.app (.app (.app .S T) .C) (.app .C T)),
       (.app (.app T (.app .C T)) (.app .C (.app .C T)))] := by
  refine ⟨?_, ?_, ?_, trivial⟩ <;>
    simp [scSucc, scSuccRoot, scSwapA, hT]

/-- **The reseed is forced**: with normal riders, both fires are the only moves. -/
theorem sc_swap_reseed_forced (y z : SCTerm)
    (hy : scSucc y = []) (hz : scSucc z = []) :
    SCForced (.app (.app scSwapB y) z)
      [(.app (.app (.app .C y) scSwapJ1) z),
       (.app (.app y z) scSwapJ1)] := by
  refine ⟨?_, ?_, trivial⟩ <;>
    simp [scSucc, scSuccRoot, scSwapB, scSwapJ1, scSwapA, hy, hz]

/-- **The trigger is forced.** -/
theorem sc_swap_trigger_forced (T z : SCTerm)
    (hT : scSucc T = []) (hz : scSucc z = []) :
    SCForced (.app (.app (.app .C T) z) scSwapJ1)
      [(.app (.app T scSwapJ1) z)] := by
  refine ⟨?_, trivial⟩
  simp [scSucc, scSuccRoot, scSwapJ1, scSwapA, hT, hz]

/-- **The rebirth is forced.** -/
theorem sc_swap_rebirth_forced (w z : SCTerm)
    (hw : scSucc w = []) (hz : scSucc z = []) :
    SCForced (.app (.app scSwapJ1 w) z)
      [(.app (.app (.app (.app (.app .S scSwapA) .C) w) (.app .C .C)) z)] := by
  refine ⟨?_, trivial⟩
  simp [scSucc, scSuccRoot, scSwapJ1, scSwapA, hw, hz]

-- ## Stage 270: THE FORCED REVOLUTION — the swapmill's whole cycle admits no choice.
-- The five phase chains, appended: turnover, first run, reseed, trigger, second run,
-- second reseed, rebirth — `4j + 9` states, every one the only possible successor.

/-- The revolution's full state chain from the driver over tower `2j`. -/
def scSwapRevChain (j : Nat) : List SCTerm :=
  [(.app (.app scSwapA (scSwapT (2 * j) scSwapB))
      (.app .C (scSwapT (2 * j) scSwapB))),
   (.app (.app (.app .S (scSwapT (2 * j) scSwapB)) .C)
      (.app .C (scSwapT (2 * j) scSwapB))),
   (.app (.app (scSwapT (2 * j) scSwapB) (.app .C (scSwapT (2 * j) scSwapB)))
      (.app .C (.app .C (scSwapT (2 * j) scSwapB))))]
  ++ (scSwapRunChain (2 * j) scSwapB (.app .C (scSwapT (2 * j) scSwapB))
        (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
  ++ ([(.app (.app (.app .C (.app .C (scSwapT (2 * j) scSwapB))) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))),
       (.app (.app (.app .C (scSwapT (2 * j) scSwapB))
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) scSwapJ1)]
  ++ ([(.app (.app (scSwapT (2 * j) scSwapB) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB))))]
  ++ (scSwapRunChain (2 * j) scSwapB scSwapJ1
        (.app .C (.app .C (scSwapT (2 * j) scSwapB)))
  ++ ([(.app (.app (.app .C scSwapJ1) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))),
       (.app (.app scSwapJ1 (.app .C (.app .C (scSwapT (2 * j) scSwapB))))
          scSwapJ1)]
  ++ [(.app (.app (.app (.app (.app .S scSwapA) .C)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) (.app .C .C))
          scSwapJ1)])))))

/-- **THE FORCED REVOLUTION**: from the driver over a positive even tower, all
`4j + 9` fires of the revolution are the only possible fires. -/
theorem sc_swap_rev_forced (j : Nat) (hj : 1 ≤ j) :
    SCForced (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) scSwapB))
      (scSwapRevChain j) := by
  have hB := scSwapB_succ_nil
  have hT := scSwapT_succ_nil hB (2 * j)
  have hCT : scSucc (.app .C (scSwapT (2 * j) scSwapB)) = [] :=
    scSwapT_succ_nil hB (2 * j + 1)
  have hCCT : scSucc (.app .C (.app .C (scSwapT (2 * j) scSwapB))) = [] :=
    scSwapT_succ_nil hB (2 * j + 2)
  have hJ := scSwapJ1_succ_nil
  refine SCForced_append (sc_swap_turnover_forced _ hT) ?_
  rw [show ([(.app (.app scSwapA (scSwapT (2 * j) scSwapB))
      (.app .C (scSwapT (2 * j) scSwapB))),
     (.app (.app (.app .S (scSwapT (2 * j) scSwapB)) .C)
      (.app .C (scSwapT (2 * j) scSwapB))),
     (.app (.app (scSwapT (2 * j) scSwapB) (.app .C (scSwapT (2 * j) scSwapB)))
      (.app .C (.app .C (scSwapT (2 * j) scSwapB))))] : List SCTerm).getLastD _
      = (.app (.app (scSwapT (2 * j) scSwapB)
          (.app .C (scSwapT (2 * j) scSwapB)))
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) from rfl]
  refine SCForced_append (scSwapRun_forced (2 * j) scSwapB _ _ hB hCT hCCT) ?_
  rw [scSwapRunChain_last j scSwapB _ _ _ hj]
  refine SCForced_append (sc_swap_reseed_forced _ _ hCT hCCT) ?_
  rw [show ([(.app (.app (.app .C (.app .C (scSwapT (2 * j) scSwapB))) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))),
       (.app (.app (.app .C (scSwapT (2 * j) scSwapB))
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) scSwapJ1)] : List SCTerm).getLastD _
      = (.app (.app (.app .C (scSwapT (2 * j) scSwapB))
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) scSwapJ1) from rfl]
  refine SCForced_append (sc_swap_trigger_forced _ _ hT hCCT) ?_
  rw [show ([(.app (.app (scSwapT (2 * j) scSwapB) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB))))] : List SCTerm).getLastD _
      = (.app (.app (scSwapT (2 * j) scSwapB) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) from rfl]
  refine SCForced_append (scSwapRun_forced (2 * j) scSwapB _ _ hB hJ hCCT) ?_
  rw [scSwapRunChain_last j scSwapB _ _ _ hj]
  refine SCForced_append (sc_swap_reseed_forced _ _ hJ hCCT) ?_
  rw [show ([(.app (.app (.app .C scSwapJ1) scSwapJ1)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))),
       (.app (.app scSwapJ1 (.app .C (.app .C (scSwapT (2 * j) scSwapB))))
          scSwapJ1)] : List SCTerm).getLastD _
      = (.app (.app scSwapJ1 (.app .C (.app .C (scSwapT (2 * j) scSwapB))))
          scSwapJ1) from rfl]
  exact sc_swap_rebirth_forced _ _ hCCT hJ

-- ## Stage 271: THE SWAPMILL NEVER RESTS — family, membership, no normal form.
-- The 245-replay on species two: revolutions as a chain family under growing junk,
-- every state spine-3, the generic principle instantiated. The pure seventeen-leaf
-- seed (driver over the two-layer tower) has no reachable normal form.

/-- Swap towers are applications. -/
theorem scSwapT_isApp : ∀ (k : Nat), ∃ a b, scSwapT k scSwapB = .app a b
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- Run states are spine-3 when the base is an application. -/
theorem scSwapRunChain_spine3 : ∀ (d : Nat) (f y z : SCTerm),
    (∃ a b, f = .app a b) →
    ∀ u ∈ scSwapRunChain d f y z, SCSpine3 u
  | 0, _, _, _ => by intro _ u hu; exact absurd hu List.not_mem_nil
  | d + 1, f, y, z => by
      intro hf u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · cases d with
        | zero =>
            obtain ⟨a, b, hab⟩ := hf
            exact ⟨a, b, z, y, by rw [show scSwapT 0 f = f from rfl, hab]⟩
        | succ d' => exact ⟨_, _, _, _, rfl⟩
      · exact scSwapRunChain_spine3 d f z y hf u hu

/-- Every revolution state is spine-3. -/
theorem scSwapRevChain_spine3 (j : Nat) :
    ∀ u ∈ scSwapRevChain j, SCSpine3 u := by
  intro u hu
  obtain ⟨a, b, hT⟩ := scSwapT_isApp (2 * j)
  rcases List.mem_append.mp hu with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨a, b, _, _, by rw [hT]⟩
  rcases List.mem_append.mp h with h | h
  · exact scSwapRunChain_spine3 (2 * j) scSwapB _ _ ⟨_, _, rfl⟩ u h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact ⟨a, b, _, _, by rw [hT]⟩
  rcases List.mem_append.mp h with h | h
  · exact scSwapRunChain_spine3 (2 * j) scSwapB _ _ ⟨_, _, rfl⟩ u h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact ⟨_, _, _, _, rfl⟩

/-- The driver state is spine-3. -/
theorem scSwapDriver_spine3 (j : Nat) :
    SCSpine3 (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * j) scSwapB)) :=
  ⟨_, _, _, _, rfl⟩

/-- The revolution chain is nonempty. -/
theorem scSwapRevChain_ne (j : Nat) : scSwapRevChain j ≠ [] := by
  show _ :: _ ≠ []
  simp

/-- The revolution chain ends at the rebirth state. -/
theorem scSwapRevChain_last (j : Nat) (dflt : SCTerm) :
    (scSwapRevChain j).getLastD dflt
      = .app (.app (.app (.app (.app .S scSwapA) .C)
          (.app .C (.app .C (scSwapT (2 * j) scSwapB)))) (.app .C .C))
          scSwapJ1 := by
  have hne : ∀ (l r : List SCTerm), r ≠ [] → l ++ r ≠ [] :=
    fun l r hr h => hr (List.append_eq_nil_iff.mp h).2
  have h1 : ∀ zs : List SCTerm, zs ≠ [] → ∀ (l : List SCTerm) (d d' : SCTerm),
      (l ++ zs).getLastD d = zs.getLastD d' :=
    fun zs hzs l d d' => List.getLastD_append_right l hzs d d'
  simp only [scSwapRevChain]
  rw [h1 _ (hne _ _ (hne _ _ (hne _ _ (hne _ _ (hne _ _ (by simp)))))) _ dflt dflt]
  rw [h1 _ (hne _ _ (hne _ _ (hne _ _ (hne _ _ (by simp))))) _ dflt dflt]
  rw [h1 _ (hne _ _ (hne _ _ (hne _ _ (by simp)))) _ dflt dflt]
  rw [h1 _ (hne _ _ (hne _ _ (by simp))) _ dflt dflt]
  rw [h1 _ (hne _ _ (by simp)) _ dflt dflt]
  rw [h1 _ (by simp) _ dflt dflt]
  rfl

/-- The junk stack is inert. -/
theorem scSwapPairs_succ_nil : ∀ (r : Nat), ∀ z ∈ scSwapPairs r, scSucc z = []
  | 0 => by intro z hz; exact absurd hz List.not_mem_nil
  | r + 1 => by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact scSwapJ1_succ_nil
        · exact scSwapPairs_succ_nil r z hz

/-- The swapmill family: generation `r` is the driver over tower `2(1+r)` riding
`r` junk pairs. -/
def scSwapF (r : Nat) : SCTerm :=
  scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * (1 + r)) scSwapB))
    (scSwapPairs r)

/-- The family's chains: the ridden revolutions. -/
def scSwapChain (r : Nat) : List SCTerm :=
  (scSwapRevChain (1 + r)).map (scAppList · (scSwapPairs r))

/-- Every generation's chain is forced. -/
theorem scSwapF_forced (r : Nat) : SCForced (scSwapF r) (scSwapChain r) := by
  refine sc_forced_riders _ (scSwapPairs_succ_nil r) ?_
    (sc_swap_rev_forced (1 + r) (by omega))
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact scSwapDriver_spine3 (1 + r)
  · exact scSwapRevChain_spine3 (1 + r) u hu

/-- Each generation's chain ends where the next begins. -/
theorem scSwapChain_last (r : Nat) :
    (scSwapChain r).getLastD (scSwapF r) = scSwapF (r + 1) := by
  have h1 : (scSwapChain r).getLastD
      (scAppList (.app (.app (.app .S scSwapA) .C)
        (scSwapT (2 * (1 + r)) scSwapB)) (scSwapPairs r))
      = scAppList ((scSwapRevChain (1 + r)).getLastD
          (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * (1 + r)) scSwapB)))
          (scSwapPairs r) :=
    List.getLastD_map
  rw [show scSwapF r = scAppList (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + r)) scSwapB)) (scSwapPairs r) from rfl, h1,
    scSwapRevChain_last]
  show scAppList (scAppList (.app (.app (.app .S scSwapA) .C)
      (.app .C (.app .C (scSwapT (2 * (1 + r)) scSwapB))))
      [.app .C .C, scSwapJ1]) (scSwapPairs r) = _
  rw [← scAppList_append]
  show scAppList (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + r) + 2) scSwapB))
      (.app .C .C :: scSwapJ1 :: scSwapPairs r) = _
  rw [show 2 * (1 + r) + 2 = 2 * (1 + (r + 1)) from by omega]
  rfl

/-- Chains are nonempty. -/
theorem scSwapChain_ne (r : Nat) : scSwapChain r ≠ [] := by
  intro h
  exact scSwapRevChain_ne (1 + r) (List.map_eq_nil_iff.mp h)

/-- **THE SWAPMILL NEVER RESTS**: the pure seventeen-leaf seed has no reachable
normal form. -/
theorem sc_swapseed_no_nf :
    ∀ u, RS.SC.Steps (scSwapF 0) u → ∃ v, RS.SC.step u v :=
  sc_forced_forever_no_nf scSwapF scSwapChain scSwapF_forced scSwapChain_last
    scSwapChain_ne

/-- Every generation start is reachable from the seed. -/
theorem scSwapF_steps : ∀ k, RS.SC.Steps (scSwapF 0) (scSwapF k)
  | 0 => @RS.Steps.refl RS.SC _
  | k + 1 => by
      have h2 : RS.SC.Steps (scSwapF k) ((scSwapChain k).getLastD (scSwapF k)) :=
        scChained_steps_last (scSwapChain k) (scSwapF k) (scSwapF k)
          (scForced_chained _ _ (scSwapF_forced k)) List.mem_cons_self
      rw [scSwapChain_last k] at h2
      exact RS.Steps.trans (scSwapF_steps k) h2

/-- **THE SECOND CORRIDOR, EXACTLY**: a term is reachable from the swapmill seed iff
it is a generation start or lies on a generation's forced chain. -/
theorem sc_swapseed_reach_iff (u : SCTerm) :
    RS.SC.Steps (scSwapF 0) u ↔ ∃ k, u = scSwapF k ∨ u ∈ scSwapChain k := by
  constructor
  · exact sc_forced_family_mem scSwapF scSwapChain scSwapF_forced scSwapChain_last
      scSwapChain_ne u
  · rintro ⟨k, rfl | hu⟩
    · exact scSwapF_steps k
    · exact RS.Steps.trans (scSwapF_steps k)
        (scChained_steps _ _ _ (scForced_chained _ _ (scSwapF_forced k))
          (List.mem_cons_of_mem _ hu))

-- ## Stage 272: THE LINE, GENERIC — total order is a property of forced families.
-- Extracted from the mill's proof: ANY forced chain family's reachable set is
-- totally ordered by reduction. Both engines get their lines as instances; so will
-- every engine C13's classification ever finds.

/-- Any family state reduces to the next generation's start. -/
theorem sc_forced_family_to_next (F : Nat → SCTerm) (chain : Nat → List SCTerm)
    (hf : ∀ k, SCForced (F k) (chain k))
    (hlast : ∀ k, (chain k).getLastD (F k) = F (k + 1))
    (k : Nat) {u : SCTerm} (hu : u = F k ∨ u ∈ chain k) :
    RS.SC.Steps u (F (k + 1)) := by
  have h := scChained_steps_last (chain k) (F k) u
    (scForced_chained _ _ (hf k)) (List.mem_cons.mpr hu)
  rw [hlast k] at h
  exact h

/-- Generation starts reduce forward. -/
theorem sc_forced_family_steps_from (F : Nat → SCTerm) (chain : Nat → List SCTerm)
    (hf : ∀ k, SCForced (F k) (chain k))
    (hlast : ∀ k, (chain k).getLastD (F k) = F (k + 1)) :
    ∀ (k d : Nat), RS.SC.Steps (F k) (F (k + d))
  | _, 0 => @RS.Steps.refl RS.SC _
  | k, d + 1 =>
      RS.Steps.trans (sc_forced_family_steps_from F chain hf hlast k d)
        (sc_forced_family_to_next F chain hf hlast (k + d) (.inl rfl))

/-- **THE LINE, GENERIC**: a forced chain family's reachable set is totally ordered
by reduction — one road, for every engine. -/
theorem sc_forced_family_line (F : Nat → SCTerm) (chain : Nat → List SCTerm)
    (hf : ∀ k, SCForced (F k) (chain k))
    (hlast : ∀ k, (chain k).getLastD (F k) = F (k + 1))
    (hne : ∀ k, chain k ≠ []) :
    ∀ u v, RS.SC.Steps (F 0) u → RS.SC.Steps (F 0) v →
      RS.SC.Steps u v ∨ RS.SC.Steps v u := by
  have cross : ∀ k k', k < k' → ∀ u v, (u = F k ∨ u ∈ chain k) →
      (v = F k' ∨ v ∈ chain k') → RS.SC.Steps u v := by
    intro k k' hkk u v hu hv
    have h1 := sc_forced_family_to_next F chain hf hlast k hu
    have h2 : RS.SC.Steps (F (k + 1)) (F k') := by
      have h := sc_forced_family_steps_from F chain hf hlast (k + 1) (k' - (k + 1))
      rw [show k + 1 + (k' - (k + 1)) = k' from by omega] at h
      exact h
    have h3 : RS.SC.Steps (F k') v := by
      rcases hv with rfl | hv
      · exact @RS.Steps.refl RS.SC _
      · exact scChained_steps _ _ _ (scForced_chained _ _ (hf k'))
          (List.mem_cons_of_mem _ hv)
    exact RS.Steps.trans h1 (RS.Steps.trans h2 h3)
  intro u v hu hv
  obtain ⟨k, hk⟩ := sc_forced_family_mem F chain hf hlast hne u hu
  obtain ⟨k', hk'⟩ := sc_forced_family_mem F chain hf hlast hne v hv
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact .inl (cross k k' h u v hk hk')
  · subst h
    exact scChained_comparable (chain k) (F k)
      (scForced_chained _ _ (hf k)) u (List.mem_cons.mpr hk)
      v (List.mem_cons.mpr hk')
  · exact .inr (cross k' k h v u hk' hk)

/-- **THE SECOND LINE**: the swapmill seed's reachable set is one road. -/
theorem sc_swapseed_line : ∀ u v,
    RS.SC.Steps (scSwapF 0) u → RS.SC.Steps (scSwapF 0) v →
    RS.SC.Steps u v ∨ RS.SC.Steps v u :=
  sc_forced_family_line scSwapF scSwapChain scSwapF_forced scSwapChain_last
    scSwapChain_ne

-- ## Stage 273: REACHABILITY FROM THE SWAPMILL SEED IS DECIDABLE.
-- The second certified decision procedure, by the same bounded scan: junk pairs
-- weigh ten leaves each, so a candidate of `n` leaves can only live in the first
-- `n` generations.

/-- The junk stack's weight: ten leaves per pair. -/
theorem scSwapPairs_sum : ∀ r : Nat,
    ((scSwapPairs r).map SCTerm.leafCount).sum = 10 * r
  | 0 => rfl
  | r + 1 => by
      show 2 + (8 + ((scSwapPairs r).map SCTerm.leafCount).sum) = 10 * (r + 1)
      rw [scSwapPairs_sum r]
      omega

/-- The generation size floor: nothing in generation `k` weighs less than `1+10k`. -/
theorem scSwapGen_size_lb (k : Nat) (u : SCTerm)
    (hu : u = scSwapF k ∨ u ∈ scSwapChain k) :
    1 + 10 * k ≤ u.leafCount := by
  rcases hu with rfl | hu
  · show 1 + 10 * k ≤ (scAppList (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + k)) scSwapB)) (scSwapPairs k)).leafCount
    rw [scAppList_size, scSwapPairs_sum]
    have := SCTerm.leafCount_pos (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + k)) scSwapB))
    omega
  · have h' : u ∈ (scSwapRevChain (1 + k)).map
        (scAppList · (scSwapPairs k)) := hu
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp h'
    rw [scAppList_size, scSwapPairs_sum]
    have := SCTerm.leafCount_pos w
    omega

/-- The reachable set, bounded: only the first `|u|` generations can hold `u`. -/
theorem sc_swapseed_reach_bounded (u : SCTerm) :
    RS.SC.Steps (scSwapF 0) u
      ↔ ∃ k, k < u.leafCount ∧ (u = scSwapF k ∨ u ∈ scSwapChain k) := by
  rw [sc_swapseed_reach_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    rcases Nat.lt_or_ge k u.leafCount with h | h
    · exact h
    · have hb := scSwapGen_size_lb k u hk
      omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- The decider: scan the first `|u|` generations. -/
def scSwapReach (u : SCTerm) : Bool :=
  (List.range u.leafCount).any
    (fun k => decide (u = scSwapF k) || decide (u ∈ scSwapChain k))

/-- The decider is correct. -/
theorem scSwapReach_iff (u : SCTerm) :
    scSwapReach u = true ↔ RS.SC.Steps (scSwapF 0) u := by
  rw [sc_swapseed_reach_bounded]
  show ((List.range u.leafCount).any
    (fun k => decide (u = scSwapF k) || decide (u ∈ scSwapChain k))) = true ↔ _
  simp [List.any_eq_true, List.mem_range]

/-- **REACHABILITY FROM THE SWAPMILL SEED IS DECIDABLE**: the second certified
decision procedure, from the same generic pipeline. -/
instance scSwapReach_decidable (u : SCTerm) :
    Decidable (RS.SC.Steps (scSwapF 0) u) :=
  decidable_of_iff (scSwapReach u = true) (scSwapReach_iff u)

#guard scSwapReach .S = false
#guard scSwapReach (.app .S .C) = false

-- ## Stage 274: THE CHAMPION ANCHOR — scChamp170 joins the swapmill family.
-- The census's fifth drop-champion reaches the swapmill engine in thirteen fires
-- (driver over the bare base, one junk rider) and completes its first even-tower
-- valley at fire twenty-two. The family, generalized over any inert base stack,
-- then carries it forever: the champion has no reachable normal form.

/-- The swapmill family over an arbitrary inert base stack. -/
def scSwapFam (zs : List SCTerm) (r : Nat) : SCTerm :=
  scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * (1 + r)) scSwapB))
    (scSwapPairs r ++ zs)

/-- Its chains: the ridden revolutions. -/
def scSwapFamChain (zs : List SCTerm) (r : Nat) : List SCTerm :=
  (scSwapRevChain (1 + r)).map (scAppList · (scSwapPairs r ++ zs))

/-- Forced, for any inert base stack. -/
theorem scSwapFam_forced (zs : List SCTerm) (hzs : ∀ z ∈ zs, scSucc z = [])
    (r : Nat) : SCForced (scSwapFam zs r) (scSwapFamChain zs r) := by
  refine sc_forced_riders _ ?_ ?_ (sc_swap_rev_forced (1 + r) (by omega))
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact scSwapPairs_succ_nil r z h
    · exact hzs z h
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact scSwapDriver_spine3 (1 + r)
    · exact scSwapRevChain_spine3 (1 + r) u hu

/-- Chain ends meet generation starts. -/
theorem scSwapFamChain_last (zs : List SCTerm) (r : Nat) :
    (scSwapFamChain zs r).getLastD (scSwapFam zs r) = scSwapFam zs (r + 1) := by
  have h1 : (scSwapFamChain zs r).getLastD
      (scAppList (.app (.app (.app .S scSwapA) .C)
        (scSwapT (2 * (1 + r)) scSwapB)) (scSwapPairs r ++ zs))
      = scAppList ((scSwapRevChain (1 + r)).getLastD
          (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * (1 + r)) scSwapB)))
          (scSwapPairs r ++ zs) :=
    List.getLastD_map
  rw [show scSwapFam zs r = scAppList (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + r)) scSwapB)) (scSwapPairs r ++ zs) from rfl, h1,
    scSwapRevChain_last]
  show scAppList (scAppList (.app (.app (.app .S scSwapA) .C)
      (.app .C (.app .C (scSwapT (2 * (1 + r)) scSwapB))))
      [.app .C .C, scSwapJ1]) (scSwapPairs r ++ zs) = _
  rw [← scAppList_append]
  show scAppList (.app (.app (.app .S scSwapA) .C)
      (scSwapT (2 * (1 + r) + 2) scSwapB))
      (.app .C .C :: scSwapJ1 :: (scSwapPairs r ++ zs)) = _
  rw [show 2 * (1 + r) + 2 = 2 * (1 + (r + 1)) from by omega]
  rfl

/-- Chains are nonempty. -/
theorem scSwapFamChain_ne (zs : List SCTerm) (r : Nat) :
    scSwapFamChain zs r ≠ [] := by
  intro h
  exact scSwapRevChain_ne (1 + r) (List.map_eq_nil_iff.mp h)

/-- The champion's base stack after its transient. -/
def scChampStack : List SCTerm := [.app .C .C, scSwapJ1, scSwapJ1]

/-- The champion's stack is inert. -/
theorem scChampStack_nil : ∀ z ∈ scChampStack, scSucc z = [] := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · exact absurd hz List.not_mem_nil

/-- **THE ANCHOR**: twenty-two forced fires take the champion into the family. -/
theorem sc_champ170_anchor :
    (scForcedMarch scChamp170 22).getLastD scChamp170
      = scSwapFam scChampStack 0 := by decide

/-- The champion's shifted family: itself, then the swapmill generations. -/
def scChampF : Nat → SCTerm
  | 0 => scChamp170
  | r + 1 => scSwapFam scChampStack r

def scChampChain : Nat → List SCTerm
  | 0 => scForcedMarch scChamp170 22
  | r + 1 => scSwapFamChain scChampStack r

theorem scChampF_forced : ∀ r, SCForced (scChampF r) (scChampChain r)
  | 0 => scForcedMarch_forced 22 scChamp170
  | r + 1 => scSwapFam_forced scChampStack scChampStack_nil r

theorem scChampChain_last : ∀ r,
    (scChampChain r).getLastD (scChampF r) = scChampF (r + 1)
  | 0 => sc_champ170_anchor
  | r + 1 => scSwapFamChain_last scChampStack r

theorem scChampChain_ne : ∀ r, scChampChain r ≠ []
  | 0 => fun h =>
      absurd (h : scForcedMarch scChamp170 22 = []) (by decide)
  | r + 1 => scSwapFamChain_ne scChampStack r

/-- **THE CHAMPION NEVER RESTS**: the census's fifth drop-champion — a wild
twelve-leaf term — has no reachable normal form. -/
theorem sc_champ170_no_nf :
    ∀ u, RS.SC.Steps scChamp170 u → ∃ v, RS.SC.step u v :=
  sc_forced_forever_no_nf scChampF scChampChain scChampF_forced scChampChain_last
    scChampChain_ne

-- ## Stage 278: C12, STATED — the linear-excess conjecture and its payoff, named.
-- The static-potential program for the storm floor ends here: both the inventory
-- floor and the depth-weighted potential are falsified by late-completing S-redexes
-- (duplications invisible to any static count). The viable mechanism was pinned at
-- Stage 132 all along: THE BACKBONE (sc_decidable_of_bound). What remains is its
-- hypothesis — stated now as a named conjecture, with the payoff as a theorem.

/-- **C12, the linear-excess conjecture**: some affine function of the endpoint
sizes bounds the intermediates of some path between any two reachable terms. -/
def scLinearExcess : Prop :=
  ∃ a b c : Nat, ∀ t u : SCTerm, RS.SC.Steps t u →
    RS.StepsLe RS.SC SCTerm.leafCount
      (a * t.leafCount + b * u.leafCount + c) t u

/-- **C12 SUFFICES**: the linear-excess conjecture implies `{S,C}` reachability is
decidable — the program's central question, reduced to one quantitative law. -/
theorem sc_c12_decides (h : scLinearExcess) :
    ∀ t u : SCTerm, Nonempty (Decidable (RS.SC.Steps t u)) := by
  obtain ⟨a, b, c, hf⟩ := h
  intro t u
  exact ⟨sc_decidable_of_bound (fun m n => a * m + b * n + c) hf t u⟩

-- ## Stage 281: THE DRIVER LAW — one turnover for the whole swap-driver family.
-- d159 decodes as the swap-driver with a heavier third slot (`C (C C)` in place of
-- `C`) and snapshot junk; the turnover computation never inspects that slot. So the
-- law generalizes: for ANY third slot `X` and tower `T`, three fires re-emit the
-- self-application pattern with `X T` as payload. The swapmill's turnover is the
-- `X = C` instance; d159's is `X = C (C C)`; every species this driver motif powers
-- inherits the law. C13's classification gains its first family-level theorem.

/-- **THE DRIVER LAW**: the swap-driver's turnover, parametric in the third slot. -/
theorem sc_driver_law (X T : SCTerm) :
    RS.SC.StepsN 3 (.app (.app (.app .S scSwapA) X) T)
      (.app (.app T (.app X T)) (.app .C (.app X T))) :=
  RS.StepsN.tail (SCStep.S_red scSwapA X T)
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S .C T))
      (RS.StepsN.tail (SCStep.S_red T .C (.app X T)) (@RS.StepsN.refl RS.SC _)))

-- ## Stage 283: the species-3 descent — four fires per layer, riders home.
-- d159's tower runs on the layer `L₃ x = (C (C C)) (C x)`: four C-fires strip one
-- layer and return both riders to their places (no ping-pong parity). With the
-- family driver law, species 3's core is two laws deep — the C13 grid takes shape:
-- slot X × layer grammar × junk policy.

/-- The species-3 layer. -/
def scSwap3L (x : SCTerm) : SCTerm := .app (.app .C (.app .C .C)) (.app .C x)

/-- **THE SPECIES-3 DESCENT**: four fires strip a layer, riders home. -/
theorem sc_l3_descent (w y z : SCTerm) :
    RS.SC.StepsN 4 (.app (.app (scSwap3L w) y) z) (.app (.app w y) z) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .C) (.app .C w) y))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C y (.app .C w)))
      (RS.StepsN.tail (SCStep.C_red (.app .C w) y z)
        (RS.StepsN.tail (SCStep.C_red w z y) (@RS.StepsN.refl RS.SC _))))

/-- The species-3 descent is forced with inert payloads. -/
theorem sc_l3_descent_forced (w y z : SCTerm)
    (hw : scSucc w = []) (hy : scSucc y = []) (hz : scSucc z = []) :
    SCForced (.app (.app (scSwap3L w) y) z)
      [(.app (.app (.app (.app .C .C) y) (.app .C w)) z),
       (.app (.app (.app .C (.app .C w)) y) z),
       (.app (.app (.app .C w) z) y),
       (.app (.app w y) z)] := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    simp [scSwap3L, scSucc, scSuccRoot, hw, hy, hz]

-- ## Stage 284: THE METRONOME — a predicted species with new dynamics.
-- The C13 grid, asked to predict: seeds synthesized for unseen slots. X = C (C C)
-- runs eternal as a heavier tower-climber (as predicted); igniting slots branch (as
-- predicted); and X = C C is a DISCOVERY — a fixed-period oscillator. Its core block
-- never grows: seventeen forced fires return the core EXACTLY, emitting one junk
-- pair. Not a mill (no tower, no growing period) — a pump. The first constant-period
-- eternal engine, found by synthesis before any census ever saw it.

/-- The metronome's slot block (`X = C C`) driver, base, head, and junk. -/
def scMetroB : SCTerm :=
  .app (.app .C .C)
    (.app (.app .C (.app (.app .S scSwapA) (.app .C .C))) (.app .C .C))

def scMetroH : SCTerm := .app (.app .C .C) (.app .C (.app .C scMetroB))

def scMetroJ : SCTerm :=
  .app (.app .C (.app (.app .S scSwapA) (.app .C .C))) (.app .C .C)

/-- The metronome's core: seventeen fires from here return here. -/
def scMetroCore : SCTerm :=
  .app (.app (.app .C scMetroH) scMetroJ) (.app .C scMetroH)

/-- **THE METRONOME LAW**: seventeen fires, the core returns exactly, one junk pair
emitted — a fixed point modulo emission. -/
theorem sc_metro_law :
    RS.SC.StepsN 17 scMetroCore
      (.app (.app scMetroCore (.app .C .C)) scMetroJ) :=
    (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))))
    (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))
    (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))
    (RS.StepsN.tail (SCStep.C_red (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))
    (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))
    (RS.StepsN.tail (SCStep.C_red (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C)) (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .S) .C) (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .S .C (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))) .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))) (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))) (.app .C (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))) (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C)) (.app (.app .C .C) (.app .C (.app .C (.app (.app .C .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C .C))) (.app .C .C))))))))))
    (@RS.StepsN.refl RS.SC _))))))))))))))))))

/-- `r` pump cycles' worth of junk pairs. -/
def scMetroPairs : Nat → List SCTerm
  | 0 => []
  | r + 1 => .app .C .C :: scMetroJ :: scMetroPairs r

/-- Uniform pairs slide past one pair. -/
theorem scMetroPairs_shift : ∀ (r : Nat) (zs : List SCTerm),
    scMetroPairs r ++ .app .C .C :: scMetroJ :: zs
      = .app .C .C :: scMetroJ :: (scMetroPairs r ++ zs)
  | 0, zs => rfl
  | r + 1, zs => by
      show .app .C .C :: scMetroJ :: (scMetroPairs r ++ .app .C .C :: scMetroJ :: zs)
        = .app .C .C :: scMetroJ :: (.app .C .C :: scMetroJ :: (scMetroPairs r ++ zs))
      rw [scMetroPairs_shift r zs]

/-- **THE METRONOME IS ETERNAL**: constant-period pumping forever, under any riders. -/
theorem sc_metro_eternal : ∀ (r : Nat) (zs : List SCTerm),
    RS.SC.Steps (scAppList scMetroCore zs)
      (scAppList scMetroCore (scMetroPairs r ++ zs))
  | 0, zs => @RS.Steps.refl RS.SC _
  | r + 1, zs => by
      have h1 : RS.SC.Steps (scAppList scMetroCore zs)
          (scAppList scMetroCore (.app .C .C :: scMetroJ :: zs)) := by
        have h := scStepsN_appList zs sc_metro_law
        exact RS.StepsN.toSteps h
      have h2 := sc_metro_eternal r (.app .C .C :: scMetroJ :: zs)
      have h := RS.Steps.trans h1 h2
      rw [show scMetroPairs (r + 1) ++ zs
          = scMetroPairs r ++ (.app .C .C :: scMetroJ :: zs) from
        (scMetroPairs_shift r zs).symm]
      exact h

-- ## Stage 286: THE METRONOME'S TRICHOTOMY — the cheapest portrait yet.
-- Constant chains make everything decide-powered: the forced march IS the chain,
-- its last state and nonemptiness are kernel computations, and the family is pure
-- pairs. Third complete portrait; first for the pumping regime.

/-- A Bool spine-3 check, for decide-powered membership sweeps. -/
def scSpine3b : SCTerm → Bool
  | .app (.app (.app _ _) _) _ => true
  | _ => false

theorem scSpine3b_sound : ∀ {u : SCTerm}, scSpine3b u = true → SCSpine3 u
  | .app (.app (.app p q) g) x, _ => ⟨p, q, g, x, rfl⟩
  | .S, h => Bool.noConfusion h
  | .C, h => Bool.noConfusion h
  | .app .S _, h => Bool.noConfusion h
  | .app .C _, h => Bool.noConfusion h
  | .app (.app .S _) _, h => Bool.noConfusion h
  | .app (.app .C _) _, h => Bool.noConfusion h

/-- The metronome family: the core over `r` cycles of junk pairs. -/
def scMetroF (r : Nat) : SCTerm := scAppList scMetroCore (scMetroPairs r)

/-- Its chains: the ridden seventeen-fire march. -/
def scMetroChain (r : Nat) : List SCTerm :=
  (scForcedMarch scMetroCore 17).map (scAppList · (scMetroPairs r))

/-- The pairs are inert. -/
theorem scMetroPairs_succ_nil : ∀ (r : Nat), ∀ z ∈ scMetroPairs r, scSucc z = []
  | 0 => by intro z hz; exact absurd hz List.not_mem_nil
  | r + 1 => by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · exact scMetroPairs_succ_nil r z hz

/-- Every generation is forced. -/
theorem scMetroF_forced (r : Nat) : SCForced (scMetroF r) (scMetroChain r) := by
  refine sc_forced_riders _ (scMetroPairs_succ_nil r) ?_
    (scForcedMarch_forced 17 scMetroCore)
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨_, _, _, _, rfl⟩
  · exact scSpine3b_sound
      (List.all_eq_true.mp (by decide :
        (scForcedMarch scMetroCore 17).all scSpine3b = true) u hu)

/-- Chain ends meet generation starts. -/
theorem scMetroChain_last (r : Nat) :
    (scMetroChain r).getLastD (scMetroF r) = scMetroF (r + 1) := by
  have h1 : (scMetroChain r).getLastD (scAppList scMetroCore (scMetroPairs r))
      = scAppList ((scForcedMarch scMetroCore 17).getLastD scMetroCore)
          (scMetroPairs r) :=
    List.getLastD_map
  rw [show scMetroF r = scAppList scMetroCore (scMetroPairs r) from rfl, h1,
    show (scForcedMarch scMetroCore 17).getLastD scMetroCore
      = .app (.app scMetroCore (.app .C .C)) scMetroJ from by decide]
  rfl

/-- Chains are nonempty. -/
theorem scMetroChain_ne (r : Nat) : scMetroChain r ≠ [] := by
  intro h
  exact (by decide : scForcedMarch scMetroCore 17 ≠ [])
    (List.map_eq_nil_iff.mp h)

/-- **THE METRONOME NEVER RESTS.** -/
theorem sc_metro_no_nf :
    ∀ u, RS.SC.Steps (scMetroF 0) u → ∃ v, RS.SC.step u v :=
  sc_forced_forever_no_nf scMetroF scMetroChain scMetroF_forced scMetroChain_last
    scMetroChain_ne

/-- **THE THIRD CORRIDOR, EXACTLY.** -/
theorem sc_metro_reach_iff (u : SCTerm) :
    RS.SC.Steps (scMetroF 0) u ↔ ∃ k, u = scMetroF k ∨ u ∈ scMetroChain k := by
  constructor
  · exact sc_forced_family_mem scMetroF scMetroChain scMetroF_forced
      scMetroChain_last scMetroChain_ne u
  · rintro ⟨k, rfl | hu⟩
    · have h := sc_forced_family_steps_from scMetroF scMetroChain scMetroF_forced
        scMetroChain_last 0 k
      rw [Nat.zero_add] at h
      exact h
    · have h := sc_forced_family_steps_from scMetroF scMetroChain scMetroF_forced
        scMetroChain_last 0 k
      rw [Nat.zero_add] at h
      exact RS.Steps.trans h
        (scChained_steps _ _ _ (scForced_chained _ _ (scMetroF_forced k))
          (List.mem_cons_of_mem _ hu))

/-- The pairs' weight: eleven leaves per cycle. -/
theorem scMetroPairs_sum : ∀ r : Nat,
    ((scMetroPairs r).map SCTerm.leafCount).sum = 11 * r
  | 0 => rfl
  | r + 1 => by
      show 2 + (9 + ((scMetroPairs r).map SCTerm.leafCount).sum) = 11 * (r + 1)
      rw [scMetroPairs_sum r]
      omega

/-- The generation size floor. -/
theorem scMetroGen_size_lb (k : Nat) (u : SCTerm)
    (hu : u = scMetroF k ∨ u ∈ scMetroChain k) :
    1 + 11 * k ≤ u.leafCount := by
  rcases hu with rfl | hu
  · show 1 + 11 * k ≤ (scAppList scMetroCore (scMetroPairs k)).leafCount
    rw [scAppList_size, scMetroPairs_sum]
    have := SCTerm.leafCount_pos scMetroCore
    omega
  · have h' : u ∈ (scForcedMarch scMetroCore 17).map
        (scAppList · (scMetroPairs k)) := hu
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp h'
    rw [scAppList_size, scMetroPairs_sum]
    have := SCTerm.leafCount_pos w
    omega

/-- Bounded scan. -/
theorem sc_metro_reach_bounded (u : SCTerm) :
    RS.SC.Steps (scMetroF 0) u
      ↔ ∃ k, k < u.leafCount ∧ (u = scMetroF k ∨ u ∈ scMetroChain k) := by
  rw [sc_metro_reach_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    rcases Nat.lt_or_ge k u.leafCount with h | h
    · exact h
    · have hb := scMetroGen_size_lb k u hk
      omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- The decider. -/
def scMetroReach (u : SCTerm) : Bool :=
  (List.range u.leafCount).any
    (fun k => decide (u = scMetroF k) || decide (u ∈ scMetroChain k))

theorem scMetroReach_iff (u : SCTerm) :
    scMetroReach u = true ↔ RS.SC.Steps (scMetroF 0) u := by
  rw [sc_metro_reach_bounded]
  show ((List.range u.leafCount).any
    (fun k => decide (u = scMetroF k) || decide (u ∈ scMetroChain k))) = true ↔ _
  simp [List.any_eq_true, List.mem_range]

/-- **REACHABILITY FROM THE METRONOME IS DECIDABLE** — the third certified decider. -/
instance scMetroReach_decidable (u : SCTerm) :
    Decidable (RS.SC.Steps (scMetroF 0) u) :=
  decidable_of_iff (scMetroReach u = true) (scMetroReach_iff u)

-- ## Stage 287: THE MILL FAMILY LAW — the second driver motif, slot-parametric.
-- The mill's six-fire turnover, hand-retraced, never inspects its layer block: for
-- ANY slot `z`, the core `K_z = (C (S C))((S ((C S) z)) C)` turns over to the
-- self-application pattern with layer `z (C M)` and junk `(C K_z)((S ((C S) z)) C)`.
-- The mill is the `z = C C` instance (kernel-checked against the pinned turnover).
-- Both driver motifs now have family-level laws: C13's enumeration is two axes of
-- slots over two cores.

/-- The mill-family core at slot `z`. -/
def scMillFamK (z : SCTerm) : SCTerm :=
  .app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) z)) .C)

/-- **THE MILL FAMILY LAW**: six fires, any slot — layer `z (C M)`, junk carries the
core. -/
theorem sc_millfam_law (z M : SCTerm) :
    RS.SC.StepsN 6
      (.app (.app (scMillFamK z) (.app .C (scMillFamK z))) M)
      (.app (.app (.app M (.app .C M)) (.app z (.app .C M)))
        (.app (.app .C (scMillFamK z)) (.app (.app .S (.app (.app .C .S) z)) .C))) :=
    (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .S .C) (.app (.app .S (.app (.app .C .S) z)) .C) (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) z)) .C)))))
    (RS.StepsN.tail (SCStep.appL (SCStep.S_red .C (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) z)) .C))) (.app (.app .S (.app (.app .C .S) z)) .C)))
    (RS.StepsN.tail (SCStep.C_red (.app (.app .S (.app (.app .C .S) z)) .C) (.app (.app .C (.app (.app .C (.app .S .C)) (.app (.app .S (.app (.app .C .S) z)) .C))) (.app (.app .S (.app (.app .C .S) z)) .C)) M)
    (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app (.app .C .S) z) .C M))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .S z M)))
    (RS.StepsN.tail (SCStep.appL (SCStep.S_red M z (.app .C M)))
    (@RS.StepsN.refl RS.SC _)))))))

-- ## Stage 290: THE TENSTROKE — the second pump, pinned.
-- The grid's period-8-flagged engine resolves at period TEN: a twenty-six-leaf core
-- returns exactly every ten forced fires, emitting FOUR riders per stroke
-- (C, C, a twenty-leaf junk block, C C). Pumps are a family with varied periods and
-- emission signatures; each is a fixed point modulo emission, each pinnable by one
-- mechanical emission.

/-- The tenstroke's core. -/
def scTenCore : SCTerm :=
  (.app (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))

/-- Its twenty-leaf junk block. -/
def scTenJ : SCTerm :=
  (.app .C (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))

/-- **THE TENSTROKE LAW**: ten fires, the core returns, four riders emitted. -/
theorem sc_ten_law :
    RS.SC.StepsN 10 scTenCore
      (.app (.app (.app (.app scTenCore .C) .C) scTenJ) (.app .C .C)) :=
    (RS.StepsN.tail (SCStep.C_red (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C))) (.app .C .C) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))
    (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app (.app .C .S) .C) (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .S .C (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))) .C (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) .C) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C .C (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))) .C (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C .C) .C) (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C .C (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))))
    (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)) .C (.app (.app .C (.app (.app .C .C) .C)) (.app (.app .C (.app (.app .S (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .C)))) (.app .C .C)))))))
    (@RS.StepsN.refl RS.SC _)))))))))))

-- ## Stage 291: THE PUMP PRINCIPLE — one theorem, every pump eternal.
-- Any core satisfying a fixed-point-modulo-emission law pumps forever under any
-- riders. The metronome and the tenstroke become instances; so will every pump the
-- grid ever finds.

/-- `r` repetitions of an emission block. -/
def scRep : Nat → List SCTerm → List SCTerm
  | 0, _ => []
  | r + 1, em => em ++ scRep r em

/-- Repetitions slide past one block. -/
theorem scRep_shift : ∀ (r : Nat) (em zs : List SCTerm),
    scRep r em ++ (em ++ zs) = em ++ (scRep r em ++ zs)
  | 0, _, _ => rfl
  | r + 1, em, zs => by
      show (em ++ scRep r em) ++ (em ++ zs) = em ++ ((em ++ scRep r em) ++ zs)
      rw [List.append_assoc, scRep_shift r em zs, List.append_assoc]

/-- **THE PUMP PRINCIPLE**: a fixed point modulo emission pumps forever. -/
theorem sc_pump_eternal (core : SCTerm) (p : Nat) (em : List SCTerm)
    (hlaw : RS.SC.StepsN p core (scAppList core em)) :
    ∀ (r : Nat) (zs : List SCTerm),
      RS.SC.Steps (scAppList core zs) (scAppList core (scRep r em ++ zs))
  | 0, zs => @RS.Steps.refl RS.SC _
  | r + 1, zs => by
      have h1 : RS.SC.StepsN p (scAppList core zs)
          (scAppList core (em ++ zs)) := by
        have h := scStepsN_appList zs hlaw
        rw [← scAppList_append] at h
        exact h
      have h2 := sc_pump_eternal core p em hlaw r (em ++ zs)
      have h := RS.Steps.trans (RS.StepsN.toSteps h1) h2
      rw [show scRep (r + 1) em ++ zs = scRep r em ++ (em ++ zs) from by
        show (em ++ scRep r em) ++ zs = scRep r em ++ (em ++ zs)
        rw [scRep_shift r em zs, ← List.append_assoc]]
      exact h

/-- **THE TENSTROKE IS ETERNAL** — by the principle, in one line. -/
theorem sc_ten_eternal : ∀ (r : Nat) (zs : List SCTerm),
    RS.SC.Steps (scAppList scTenCore zs)
      (scAppList scTenCore (scRep r [.C, .C, scTenJ, .app .C .C] ++ zs)) :=
  sc_pump_eternal scTenCore 10 [.C, .C, scTenJ, .app .C .C] sc_ten_law

-- ## Stage 293: THE CLIMB PRINCIPLE — one theorem, every climber eternal.
-- The pump principle's growing twin: a family of cores, each reaching the next with
-- a fixed emission, climbs forever under any riders. The mill and the swapmill
-- become instances of ONE statement; the corridor phase's known dynamics are now
-- two principles over two family laws.

/-- **THE CLIMB PRINCIPLE**: a graded fixed point modulo emission climbs forever. -/
theorem sc_climb_eternal (core : Nat → SCTerm) (p : Nat → Nat) (em : List SCTerm)
    (hlaw : ∀ k, RS.SC.StepsN (p k) (core k) (scAppList (core (k + 1)) em)) :
    ∀ (r k : Nat) (zs : List SCTerm),
      RS.SC.Steps (scAppList (core k) zs)
        (scAppList (core (k + r)) (scRep r em ++ zs))
  | 0, k, zs => @RS.Steps.refl RS.SC _
  | r + 1, k, zs => by
      have h1 : RS.SC.StepsN (p k) (scAppList (core k) zs)
          (scAppList (core (k + 1)) (em ++ zs)) := by
        have h := scStepsN_appList zs (hlaw k)
        rw [← scAppList_append] at h
        exact h
      have h2 := sc_climb_eternal core p em hlaw r (k + 1) (em ++ zs)
      have h := RS.Steps.trans (RS.StepsN.toSteps h1) h2
      rw [show k + 1 + r = k + (r + 1) from by omega] at h
      rw [show scRep (r + 1) em ++ zs = scRep r em ++ (em ++ zs) from by
        show (em ++ scRep r em) ++ zs = scRep r em ++ (em ++ zs)
        rw [scRep_shift r em zs, ← List.append_assoc]]
      exact h

/-- **THE SWAPMILL CLIMBS, by the principle** — one line. -/
theorem sc_swap_eternal' : ∀ (r k : Nat) (zs : List SCTerm),
    RS.SC.Steps
      (scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * k) scSwapB)) zs)
      (scAppList (.app (.app (.app .S scSwapA) .C) (scSwapT (2 * (k + r)) scSwapB))
        (scRep r [.app .C .C, scSwapJ1] ++ zs)) := by
  intro r k zs
  have h := sc_climb_eternal
    (fun k => .app (.app (.app .S scSwapA) .C) (scSwapT (2 * k) scSwapB))
    (fun k => 4 * k + 9) [.app .C .C, scSwapJ1]
    (fun k => by
      have h2 := sc_swap_revolution k []
      rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at h2
      exact h2) r k zs
  exact h

-- ## Stage 294: THE CONSERVATION ARC OPENS — strong normalization, founded.
-- WN = SN for {S,C} (the non-erasing conservation theorem) is the assembly's
-- largest remaining piece. Foundations first: SN as accessibility, its subterm
-- laws, and SN ⟹ WN. The route decision is recorded in the ledger.

/-- Strong normalization: every reduction from `t` terminates. -/
def SCSN (t : SCTerm) : Prop := Acc (fun u v => SCStep v u) t

/-- Atoms are strongly normalizing. -/
theorem scSN_S : SCSN .S := Acc.intro _ (fun _ h => nomatch h)
theorem scSN_C : SCSN .C := Acc.intro _ (fun _ h => nomatch h)

/-- SN passes to the function part. -/
theorem scSN_appL : ∀ {t : SCTerm}, SCSN t → ∀ a b, t = .app a b → SCSN a := by
  intro t ht
  induction ht with
  | intro x hx ih =>
      intro a b hx'
      subst hx'
      exact Acc.intro a (fun a' ha' =>
        ih (.app a' b) (SCStep.appL ha') a' b rfl)

/-- SN passes to the argument part. -/
theorem scSN_appR : ∀ {t : SCTerm}, SCSN t → ∀ a b, t = .app a b → SCSN b := by
  intro t ht
  induction ht with
  | intro x hx ih =>
      intro a b hx'
      subst hx'
      exact Acc.intro b (fun b' hb' =>
        ih (.app a b') (SCStep.appR hb') a b' rfl)

/-- Strong normalization yields a normal form. -/
theorem scSN_wn : ∀ {t : SCTerm}, SCSN t →
    ∃ n, RS.SC.Steps t n ∧ ∀ v, ¬ RS.SC.step n v := by
  intro t ht
  induction ht with
  | intro x hx ih =>
      cases hc : scSucc x with
      | nil =>
          refine ⟨x, @RS.Steps.refl RS.SC x, ?_⟩
          intro v hv
          have hm := scSucc_complete hv
          rw [hc] at hm
          exact absurd hm List.not_mem_nil
      | cons u rest =>
          have hstep : SCStep x u := scSucc_sound (by rw [hc]; exact List.mem_cons_self)
          obtain ⟨n, hn, hnf⟩ := ih u hstep
          exact ⟨n, RS.Steps.tail hstep hn, hnf⟩

-- ## Stage 295: THE ROOT EXPANSION LEMMAS — conservation's heart.
-- An infinite path from a root redex either stays inside the components forever
-- (impossible when they are SN) or eventually fires the root — landing on a REDUCT
-- of the contractum, since the components only stepped in the meantime. So strong
-- normalization of the contractum forces strong normalization of the redex. These
-- are the {S,C} analogs of the λI conservation kernel.

/-- SN is preserved by one step. -/
theorem scSN_step {t u : SCTerm} (h : SCSN t) (s : SCStep t u) : SCSN u :=
  h.inv s

/-- SN is preserved along reductions. -/
theorem scSN_steps : ∀ {t u : SCTerm}, SCSN t → RS.SC.Steps t u → SCSN u := by
  intro t u ht h
  refine h.rec (motive := fun (a b : SCTerm) _ => SCSN a → SCSN b) ?_ ?_ ht
  · intro _ h
    exact h
  · intro a b c s _ ih ha
    exact ih (scSN_step ha s)

/-- One step embeds into a reduction. -/
theorem scStep_toSteps {t u : SCTerm} (s : SCStep t u) : RS.SC.Steps t u :=
  RS.Steps.tail s (@RS.Steps.refl RS.SC u)

/-- **THE S-EXPANSION CORE**: SN components whose every joint future contractum is
SN make the S-redex SN. -/
theorem sc_sn_S_crit : ∀ (f g x : SCTerm),
    SCSN f → SCSN g → SCSN x →
    (∀ f' g' x', RS.SC.Steps f f' → RS.SC.Steps g g' → RS.SC.Steps x x' →
      SCSN (.app (.app f' x') (.app g' x'))) →
    SCSN (.app (.app (.app .S f) g) x) := by
  intro f g x hf
  induction hf generalizing g x with
  | intro f hfacc ihf =>
      intro hg
      induction hg generalizing x with
      | intro g hgacc ihg =>
          intro hx
          induction hx with
          | intro x hxacc ihx =>
              intro hcon
              refine Acc.intro _ (fun u hu => ?_)
              cases hu with
              | S_red _ _ _ =>
                  exact hcon f g x (@RS.Steps.refl RS.SC f)
                    (@RS.Steps.refl RS.SC g) (@RS.Steps.refl RS.SC x)
              | appL h' =>
                  cases h' with
                  | appL h'' =>
                      cases h'' with
                      | appL h3 => cases h3
                      | appR h3 =>
                          exact ihf _ h3 g x (Acc.intro g hgacc)
                            (Acc.intro x hxacc)
                            (fun f' g' x' hf' hg' hx' =>
                              hcon f' g' x'
                                (RS.Steps.tail h3 hf') hg' hx')
                  | appR h'' =>
                      exact ihg _ h'' x (Acc.intro x hxacc)
                        (fun f' g' x' hf' hg' hx' =>
                          hcon f' g' x' hf'
                            (RS.Steps.tail h'' hg') hx')
              | appR h' =>
                  exact ihx _ h'
                    (fun f' g' x' hf' hg' hx' =>
                      hcon f' g' x' hf' hg'
                        (RS.Steps.tail h' hx'))

/-- **THE C-EXPANSION CORE.** -/
theorem sc_sn_C_crit : ∀ (f g x : SCTerm),
    SCSN f → SCSN g → SCSN x →
    (∀ f' g' x', RS.SC.Steps f f' → RS.SC.Steps g g' → RS.SC.Steps x x' →
      SCSN (.app (.app f' x') g')) →
    SCSN (.app (.app (.app .C f) g) x) := by
  intro f g x hf
  induction hf generalizing g x with
  | intro f hfacc ihf =>
      intro hg
      induction hg generalizing x with
      | intro g hgacc ihg =>
          intro hx
          induction hx with
          | intro x hxacc ihx =>
              intro hcon
              refine Acc.intro _ (fun u hu => ?_)
              cases hu with
              | C_red _ _ _ =>
                  exact hcon f g x (@RS.Steps.refl RS.SC f)
                    (@RS.Steps.refl RS.SC g) (@RS.Steps.refl RS.SC x)
              | appL h' =>
                  cases h' with
                  | appL h'' =>
                      cases h'' with
                      | appL h3 => cases h3
                      | appR h3 =>
                          exact ihf _ h3 g x (Acc.intro g hgacc)
                            (Acc.intro x hxacc)
                            (fun f' g' x' hf' hg' hx' =>
                              hcon f' g' x'
                                (RS.Steps.tail h3 hf') hg' hx')
                  | appR h'' =>
                      exact ihg _ h'' x (Acc.intro x hxacc)
                        (fun f' g' x' hf' hg' hx' =>
                          hcon f' g' x' hf'
                            (RS.Steps.tail h'' hg') hx')
              | appR h' =>
                  exact ihx _ h'
                    (fun f' g' x' hf' hg' hx' =>
                      hcon f' g' x' hf' hg'
                        (RS.Steps.tail h' hx'))

/-- **S-EXPANSION**: SN of the contractum forces SN of the redex. -/
theorem sc_sn_S_step (f g x : SCTerm)
    (h : SCSN (.app (.app f x) (.app g x))) :
    SCSN (.app (.app (.app .S f) g) x) := by
  refine sc_sn_S_crit f g x ?_ ?_ ?_ ?_
  · exact scSN_appL (scSN_appL h _ _ rfl) f x rfl
  · exact scSN_appL (scSN_appR h _ _ rfl) g x rfl
  · exact scSN_appR (scSN_appL h _ _ rfl) f x rfl
  · intro f' g' x' hf' hg' hx'
    exact scSN_steps h
      (scSteps_congApp (scSteps_congApp hf' hx') (scSteps_congApp hg' hx'))

/-- **C-EXPANSION**: SN of the contractum forces SN of the redex. -/
theorem sc_sn_C_step (f g x : SCTerm)
    (h : SCSN (.app (.app f x) g)) :
    SCSN (.app (.app (.app .C f) g) x) := by
  refine sc_sn_C_crit f g x ?_ ?_ ?_ ?_
  · exact scSN_appL (scSN_appL h _ _ rfl) f x rfl
  · exact scSN_appR h _ _ rfl
  · exact scSN_appR (scSN_appL h _ _ rfl) f x rfl
  · intro f' g' x' hf' hg' hx'
    exact scSN_steps h
      (scSteps_congApp (scSteps_congApp hf' hx') hg')

-- ## Stage 296: SHAPE STABILITY — two-spines stay two-spines, componentwise.
-- Needed by every conservation route: a two-spine's reducts are two-spines with the
-- same head and componentwise-reduced parts, so a contractum-of-reducts is always a
-- reduct of the contractum.

/-- Reducts of an S-two-spine are S-two-spines, componentwise. -/
theorem sc_steps_S2 : ∀ {t u : SCTerm}, RS.SC.Steps t u →
    ∀ f g, t = .app (.app .S f) g →
    ∃ f' g', u = .app (.app .S f') g' ∧ RS.SC.Steps f f' ∧ RS.SC.Steps g g' := by
  intro t u h
  refine h.rec (motive := fun (a b : SCTerm) _ => ∀ f g, a = .app (.app .S f) g →
    ∃ f' g', b = .app (.app .S f') g' ∧ RS.SC.Steps f f' ∧ RS.SC.Steps g g') ?_ ?_
  · intro a f g rfl
    exact ⟨f, g, rfl, @RS.Steps.refl RS.SC f, @RS.Steps.refl RS.SC g⟩
  · intro a b c s _ ih f g ha
    subst ha
    cases s with
    | appL h' =>
        cases h' with
        | appL h'' => cases h''
        | @appR _ _ f₁ h'' =>
            obtain ⟨f', g', hb, hf, hg⟩ := ih f₁ g rfl
            exact ⟨f', g', hb, RS.Steps.tail h'' hf, hg⟩
    | @appR _ _ g₁ h' =>
        obtain ⟨f', g', hb, hf, hg⟩ := ih f g₁ rfl
        exact ⟨f', g', hb, hf, RS.Steps.tail h' hg⟩

/-- Reducts of a C-two-spine are C-two-spines, componentwise. -/
theorem sc_steps_C2 : ∀ {t u : SCTerm}, RS.SC.Steps t u →
    ∀ f g, t = .app (.app .C f) g →
    ∃ f' g', u = .app (.app .C f') g' ∧ RS.SC.Steps f f' ∧ RS.SC.Steps g g' := by
  intro t u h
  refine h.rec (motive := fun (a b : SCTerm) _ => ∀ f g, a = .app (.app .C f) g →
    ∃ f' g', b = .app (.app .C f') g' ∧ RS.SC.Steps f f' ∧ RS.SC.Steps g g') ?_ ?_
  · intro a f g rfl
    exact ⟨f, g, rfl, @RS.Steps.refl RS.SC f, @RS.Steps.refl RS.SC g⟩
  · intro a b c s _ ih f g ha
    subst ha
    cases s with
    | appL h' =>
        cases h' with
        | appL h'' => cases h''
        | @appR _ _ f₁ h'' =>
            obtain ⟨f', g', hb, hf, hg⟩ := ih f₁ g rfl
            exact ⟨f', g', hb, RS.Steps.tail h'' hf, hg⟩
    | @appR _ _ g₁ h' =>
        obtain ⟨f', g', hb, hf, hg⟩ := ih f g₁ rfl
        exact ⟨f', g', hb, hf, RS.Steps.tail h' hg⟩

-- ## Stage 298: THE SN-CLASS DECIDER — reachability from any SN term is decidable.
-- Pillar one, completed modulo conservation itself: strong normalization makes the
-- reachable set searchable by well-founded recursion over the successor lists. Once
-- WN ⟹ SN lands, every normalizing term inherits this decider.

/-- Reachability unfolds one step. -/
theorem scSteps_head_cases {t u : SCTerm} (h : RS.SC.Steps t u) :
    u = t ∨ ∃ v, SCStep t v ∧ RS.SC.Steps v u := by
  refine h.rec (motive := fun (a b : SCTerm) _ =>
    b = a ∨ ∃ v, SCStep a v ∧ RS.SC.Steps v b) ?_ ?_
  · intro a
    exact .inl rfl
  · intro a b c s rest _
    exact .inr ⟨b, s, rest⟩

/-- Membership-dependent bounded existential decision. -/
def scDecideBEx : (l : List SCTerm) → (P : SCTerm → Prop) →
    (∀ v ∈ l, Decidable (P v)) → Decidable (∃ v ∈ l, P v)
  | [], _, _ => isFalse (by rintro ⟨v, hv, _⟩; exact absurd hv List.not_mem_nil)
  | v :: rest, P, hd =>
      match hd v List.mem_cons_self with
      | isTrue h => isTrue ⟨v, List.mem_cons_self, h⟩
      | isFalse hn =>
          match scDecideBEx rest P
              (fun w hw => hd w (List.mem_cons_of_mem v hw)) with
          | isTrue hex => isTrue (by
              obtain ⟨w, hw, hp⟩ := hex
              exact ⟨w, List.mem_cons_of_mem v hw, hp⟩)
          | isFalse hn2 => isFalse (by
              rintro ⟨w, hw, hp⟩
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hn hp
              · exact hn2 ⟨w, hw', hp⟩)

/-- **Reachability from a strongly normalizing term is decidable.** -/
def sc_sn_decide (t : SCTerm) (h : SCSN t) : ∀ u, Decidable (RS.SC.Steps t u) :=
  h.rec (motive := fun t _ => ∀ u, Decidable (RS.SC.Steps t u))
    (fun t _ ih u =>
      match (inferInstanceAs (DecidableEq SCTerm)) u t with
      | isTrue hut =>
          isTrue (by subst hut; exact @RS.Steps.refl RS.SC u)
      | isFalse hut =>
          match scDecideBEx (scSucc t) (fun v => RS.SC.Steps v u)
              (fun v hv => ih v (scSucc_sound hv) u) with
          | isTrue hex => isTrue (by
              obtain ⟨v, hv, hs⟩ := hex
              exact RS.Steps.tail (scSucc_sound hv) hs)
          | isFalse hn => isFalse (by
              intro hs
              rcases scSteps_head_cases hs with rfl | ⟨v, hv, hs'⟩
              · exact hut rfl
              · exact hn ⟨v, scSucc_complete hv, hs'⟩))

-- ## Stage 299: PARALLEL DERIVATIONS AS DATA — the finite-development kernel.
-- The conservation endgame needs to MEASURE how much development work a parallel
-- step still owes; Prop-level SCPar cannot carry a measure, so here is its
-- Type-level twin, the canonical complete-development derivation, the FD weight
-- (duplicating slots count double), and the kernel dichotomy: a single step is
-- either ALIGNED with a derivation (and strictly decreases its weight) or ESCAPES it.

/-- Type-level parallel derivations. -/
inductive SCParD : SCTerm → SCTerm → Type
  | S : SCParD .S .S
  | C : SCParD .C .C
  | app {t t' u u' : SCTerm} :
      SCParD t t' → SCParD u u' → SCParD (.app t u) (.app t' u')
  | S_red {f f' g g' x x' : SCTerm} :
      SCParD f f' → SCParD g g' → SCParD x x' →
      SCParD (.app (.app (.app .S f) g) x) (.app (.app f' x') (.app g' x'))
  | C_red {x x' y y' z z' : SCTerm} :
      SCParD x x' → SCParD y y' → SCParD z z' →
      SCParD (.app (.app (.app .C x) y) z) (.app (.app x' z') y')

/-- Derivations are sound for the Prop-level relation. -/
def SCParD.toPar : ∀ {t u : SCTerm}, SCParD t u → SCPar t u
  | _, _, .S => SCPar.S
  | _, _, .C => SCPar.C
  | _, _, .app d₁ d₂ => SCPar.app d₁.toPar d₂.toPar
  | _, _, .S_red df dg dx => SCPar.S_red df.toPar dg.toPar dx.toPar
  | _, _, .C_red dx dy dz => SCPar.C_red dx.toPar dy.toPar dz.toPar

/-- The identity derivation. -/
def SCParD.refl : ∀ (t : SCTerm), SCParD t t
  | .S => .S
  | .C => .C
  | .app a b => .app (SCParD.refl a) (SCParD.refl b)

/-- The finite-development weight: one per contracted redex, duplicating slots
count double. -/
def SCParD.mu : ∀ {t u : SCTerm}, SCParD t u → Nat
  | _, _, .S => 0
  | _, _, .C => 0
  | _, _, .app d₁ d₂ => d₁.mu + d₂.mu
  | _, _, .S_red df dg dx => 1 + df.mu + dg.mu + 2 * dx.mu
  | _, _, .C_red dx dy dz => 1 + dx.mu + dy.mu + dz.mu

/-- Every step admits a derivation (steps are Props, so the derivation lives in an
existential). -/
theorem scStep_exists_parD : ∀ {t u : SCTerm}, SCStep t u →
    Nonempty (SCParD t u) := by
  intro t u h
  induction h with
  | S_red f g x =>
      exact ⟨.S_red (SCParD.refl f) (SCParD.refl g) (SCParD.refl x)⟩
  | C_red f g x =>
      exact ⟨.C_red (SCParD.refl f) (SCParD.refl g) (SCParD.refl x)⟩
  | appL _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨.app d (SCParD.refl _)⟩
  | appR _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨.app (SCParD.refl _) d⟩

/-- The canonical complete-development derivation. -/
def SCParD.toDev : ∀ (t : SCTerm), SCParD t (scDev t)
  | .S => .S
  | .C => .C
  | .app (.app (.app .S f) g) x =>
      .S_red (SCParD.toDev f) (SCParD.toDev g) (SCParD.toDev x)
  | .app (.app (.app .C f) g) x =>
      .C_red (SCParD.toDev f) (SCParD.toDev g) (SCParD.toDev x)
  | .app .S u => .app .S (SCParD.toDev u)
  | .app .C u => .app .C (SCParD.toDev u)
  | .app (.app .S f) g =>
      .app (.app .S (SCParD.toDev f)) (SCParD.toDev g)
  | .app (.app .C f) g =>
      .app (.app .C (SCParD.toDev f)) (SCParD.toDev g)
  | .app (.app (.app (.app a b) c) d) e =>
      .app (SCParD.toDev (.app (.app (.app a b) c) d)) (SCParD.toDev e)

/-- The identity derivation weighs nothing. -/
theorem SCParD.mu_refl : ∀ (t : SCTerm), (SCParD.refl t).mu = 0
  | .S => rfl
  | .C => rfl
  | .app a b => by
      show (SCParD.refl a).mu + (SCParD.refl b).mu = 0
      rw [SCParD.mu_refl a, SCParD.mu_refl b]

-- ## Stage 300: THE PROJECTION METHOD — conservation without residuals.
-- The breakthrough route: fix an INNERMOST redex σ (a redex whose arguments are
-- normal — its occurrences in any term are pairwise disjoint, nothing ever fires
-- inside one, and it never occurs in its own contractum). Collapse every occurrence
-- at once with a simple recursive function. The per-step ledger (next stage) then
-- says: a step either contracts an occurrence (projection stalls, count drops by
-- one) or projects to at least one real step with creations paid for by the count.
-- No positions, no residuals, no derivation measures — counting and recursion.

/-- An innermost redex with its contractum: arguments normal, both rule shapes. -/
def SCInnerRedex (σ r : SCTerm) : Prop :=
  (∃ f g x, scSucc f = [] ∧ scSucc g = [] ∧ scSucc x = [] ∧
    σ = .app (.app (.app .S f) g) x ∧ r = .app (.app f x) (.app g x)) ∨
  (∃ f g x, scSucc f = [] ∧ scSucc g = [] ∧ scSucc x = [] ∧
    σ = .app (.app (.app .C f) g) x ∧ r = .app (.app f x) g)

/-- Occurrence count of a fixed subterm. -/
def scCount (σ : SCTerm) : SCTerm → Nat
  | .app a b => if .app a b = σ then 1 else scCount σ a + scCount σ b
  | _ => 0

/-- Collapse every occurrence of `σ` to `r`. -/
def scProj (σ r : SCTerm) : SCTerm → SCTerm
  | .app a b => if .app a b = σ then r else .app (scProj σ r a) (scProj σ r b)
  | .S => .S
  | .C => .C

/-- Normal applications decompose. -/
theorem scSucc_app_nil {a b : SCTerm} (h : scSucc (.app a b) = []) :
    scSuccRoot (.app a b) = [] ∧ scSucc a = [] ∧ scSucc b = [] := by
  have h' : scSuccRoot (.app a b)
      ++ (scSucc a).map (fun f' => .app f' b)
      ++ (scSucc b).map (fun x' => .app a x') = [] := h
  rcases List.append_eq_nil_iff.mp h' with ⟨h12, h3⟩
  rcases List.append_eq_nil_iff.mp h12 with ⟨h1, h2⟩
  exact ⟨h1, List.map_eq_nil_iff.mp h2, List.map_eq_nil_iff.mp h3⟩

/-- The innermost redex is not normal. -/
theorem scInner_not_normal {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ¬ scSucc σ = [] := by
  rcases h with ⟨f, g, x, _, _, _, rfl, _⟩ | ⟨f, g, x, _, _, _, rfl, _⟩ <;>
    (intro hn
     have h1 := (scSucc_app_nil hn).1
     exact absurd h1 (by simp [scSuccRoot]))

/-- Normal terms hold no occurrences. -/
theorem scCount_normal {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ {t : SCTerm}, scSucc t = [] → scCount σ t = 0
  | .S, _ => rfl
  | .C, _ => rfl
  | .app a b, hn => by
      obtain ⟨_, ha, hb⟩ := scSucc_app_nil hn
      show (if .app a b = σ then 1 else scCount σ a + scCount σ b) = 0
      rw [if_neg (fun hσ => scInner_not_normal h (by rw [← hσ]; exact hn))]
      rw [scCount_normal h ha, scCount_normal h hb]

/-- Projection fixes normal terms. -/
theorem scProj_normal {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ {t : SCTerm}, scSucc t = [] → scProj σ r t = t
  | .S, _ => rfl
  | .C, _ => rfl
  | .app a b, hn => by
      obtain ⟨_, ha, hb⟩ := scSucc_app_nil hn
      show (if .app a b = σ then r else .app (scProj σ r a) (scProj σ r b))
        = .app a b
      rw [if_neg (fun hσ => scInner_not_normal h (by rw [← hσ]; exact hn))]
      rw [scProj_normal h ha, scProj_normal h hb]

/-- The redex never occurs in its own contractum. -/
theorem scCount_contractum {σ r : SCTerm} (h : SCInnerRedex σ r) :
    scCount σ r = 0 := by
  rcases h with ⟨f, g, x, hf, hg, hx, hσ, hr⟩ | ⟨f, g, x, hf, hg, hx, hσ, hr⟩
  · have hinner : SCInnerRedex σ r := .inl ⟨f, g, x, hf, hg, hx, hσ, hr⟩
    subst hσ hr
    have e1 : SCTerm.app (.app f x) (.app g x)
        ≠ SCTerm.app (.app (.app .S f) g) x := by
      intro he
      have h2 : (SCTerm.app (.app f x) (.app g x)).leafCount
          = (SCTerm.app (.app (.app .S f) g) x).leafCount := by rw [he]
      have h3 : f.leafCount + x.leafCount + (g.leafCount + x.leafCount)
          = 1 + f.leafCount + g.leafCount + x.leafCount := h2
      have h5 := SCTerm.leafCount_pos x
      have h6 := congrArg (fun t => match t with
        | SCTerm.app _ b => b.leafCount | _ => 0) he
      have h7 : g.leafCount + x.leafCount = x.leafCount := h6
      have h8 := SCTerm.leafCount_pos g
      omega
    have e2 : SCTerm.app f x ≠ SCTerm.app (.app (.app .S f) g) x := by
      intro he
      have h2 : (SCTerm.app f x).leafCount
          = (SCTerm.app (.app (.app .S f) g) x).leafCount := by rw [he]
      have h3 : f.leafCount + x.leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := h2
      have h5 := SCTerm.leafCount_pos g
      omega
    have e3 : SCTerm.app g x ≠ SCTerm.app (.app (.app .S f) g) x := by
      intro he
      have h2 : (SCTerm.app g x).leafCount
          = (SCTerm.app (.app (.app .S f) g) x).leafCount := by rw [he]
      have h3 : g.leafCount + x.leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := h2
      have h5 := SCTerm.leafCount_pos f
      omega
    show (if SCTerm.app (.app f x) (.app g x)
        = SCTerm.app (.app (.app .S f) g) x then 1
      else scCount _ (.app f x) + scCount _ (.app g x)) = 0
    rw [if_neg e1]
    show (if SCTerm.app f x = SCTerm.app (.app (.app .S f) g) x then 1
        else scCount _ f + scCount _ x)
      + ((if SCTerm.app g x = SCTerm.app (.app (.app .S f) g) x then 1
        else scCount _ g + scCount _ x)) = 0
    rw [if_neg e2, if_neg e3, scCount_normal hinner hf, scCount_normal hinner hg,
      scCount_normal hinner hx]
  · have hinner : SCInnerRedex σ r := .inr ⟨f, g, x, hf, hg, hx, hσ, hr⟩
    subst hσ hr
    have e1 : SCTerm.app (.app f x) g
        ≠ SCTerm.app (.app (.app .C f) g) x := by
      intro he
      have h2 : (SCTerm.app (.app f x) g).leafCount
          = (SCTerm.app (.app (.app .C f) g) x).leafCount := by rw [he]
      have h3 : f.leafCount + x.leafCount + g.leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := h2
      omega
    have e2 : SCTerm.app f x ≠ SCTerm.app (.app (.app .C f) g) x := by
      intro he
      have h2 : (SCTerm.app f x).leafCount
          = (SCTerm.app (.app (.app .C f) g) x).leafCount := by rw [he]
      have h3 : f.leafCount + x.leafCount
          = 1 + f.leafCount + g.leafCount + x.leafCount := h2
      have h5 := SCTerm.leafCount_pos g
      omega
    show (if SCTerm.app (.app f x) g
        = SCTerm.app (.app (.app .C f) g) x then 1
      else scCount _ (.app f x) + scCount _ g) = 0
    rw [if_neg e1]
    show (if SCTerm.app f x = SCTerm.app (.app (.app .C f) g) x then 1
        else scCount _ f + scCount _ x) + scCount _ g = 0
    rw [if_neg e2, scCount_normal hinner hf, scCount_normal hinner hg,
      scCount_normal hinner hx]

/-- A positive count survives to the enclosing application. -/
theorem scCount_pos_left {σ r : SCTerm} (_ : SCInnerRedex σ r) {a : SCTerm}
    (b : SCTerm) (ha : 1 ≤ scCount σ a) : 1 ≤ scCount σ (.app a b) := by
  show 1 ≤ if SCTerm.app a b = σ then 1 else scCount σ a + scCount σ b
  by_cases he : SCTerm.app a b = σ
  · rw [if_pos he]
    exact Nat.le_refl 1
  · rw [if_neg he]
    omega

/-- A positive count survives to the enclosing application (right). -/
theorem scCount_pos_right {σ r : SCTerm} (_ : SCInnerRedex σ r) (a : SCTerm)
    {b : SCTerm} (hb : 1 ≤ scCount σ b) : 1 ≤ scCount σ (.app a b) := by
  show 1 ≤ if SCTerm.app a b = σ then 1 else scCount σ a + scCount σ b
  by_cases he : SCTerm.app a b = σ
  · rw [if_pos he]
    exact Nat.le_refl 1
  · rw [if_neg he]
    omega

/-- **Innermost existence**: every non-normal term holds an innermost occurrence. -/
theorem sc_inner_exists : ∀ {t : SCTerm}, scSucc t ≠ [] →
    ∃ σ r, SCInnerRedex σ r ∧ 1 ≤ scCount σ t
  | .S, h => absurd rfl h
  | .C, h => absurd rfl h
  | .app a b, h => by
      by_cases ha : scSucc a = []
      · by_cases hb : scSucc b = []
        · -- components normal: the root must be the redex
          have hroot : scSuccRoot (.app a b) ≠ [] := by
            intro hr
            apply h
            show scSuccRoot (.app a b)
              ++ (scSucc a).map (fun f' => .app f' b)
              ++ (scSucc b).map (fun x' => .app a x') = []
            rw [hr, ha, hb]
            rfl
          -- extract the 3-spine shape
          rcases a with _ | _ | ⟨(_ | _ | ⟨(_ | _ | ⟨p, q⟩), g0⟩), f0⟩
          · exact absurd rfl hroot
          · exact absurd rfl hroot
          · exact absurd rfl hroot
          · exact absurd rfl hroot
          · obtain ⟨_, ha1, ha2⟩ := scSucc_app_nil ha
            obtain ⟨_, ha3, ha4⟩ := scSucc_app_nil ha1
            refine ⟨_, _, .inl ⟨g0, f0, b, ha4, ha2, hb, rfl, rfl⟩, ?_⟩
            show 1 ≤ if SCTerm.app (.app (.app .S g0) f0) b
              = SCTerm.app (.app (.app .S g0) f0) b then 1 else _
            rw [if_pos rfl]
            exact Nat.le_refl 1
          · obtain ⟨_, ha1, ha2⟩ := scSucc_app_nil ha
            obtain ⟨_, ha3, ha4⟩ := scSucc_app_nil ha1
            refine ⟨_, _, .inr ⟨g0, f0, b, ha4, ha2, hb, rfl, rfl⟩, ?_⟩
            show 1 ≤ if SCTerm.app (.app (.app .C g0) f0) b
              = SCTerm.app (.app (.app .C g0) f0) b then 1 else _
            rw [if_pos rfl]
            exact Nat.le_refl 1
          · exact absurd rfl hroot
        · obtain ⟨σ, r, hi, hc⟩ := sc_inner_exists hb
          exact ⟨σ, r, hi, scCount_pos_right hi a hc⟩
      · obtain ⟨σ, r, hi, hc⟩ := sc_inner_exists ha
        exact ⟨σ, r, hi, scCount_pos_left hi b hc⟩

-- ## Stage 301: THE PROJECTION LEDGER — every step, accounted.
-- Helpers, then the beast: a step either contracts an occurrence (projection
-- stalls, count drops by one) or projects to at least one step, creations paid.

/-- Occurrence-free terms project to themselves. -/
theorem scProj_of_count_zero {σ r : SCTerm} :
    ∀ {t : SCTerm}, scCount σ t = 0 → scProj σ r t = t
  | .S, _ => rfl
  | .C, _ => rfl
  | .app a b, hc => by
      have hne : SCTerm.app a b ≠ σ := by
        intro he
        rw [show scCount σ (.app a b) = 1 from by
          show (if SCTerm.app a b = σ then 1 else _) = 1
          rw [if_pos he]] at hc
        exact absurd hc (by omega)
      have hc' : scCount σ a + scCount σ b = 0 := by
        have : scCount σ (.app a b) = scCount σ a + scCount σ b := by
          show (if SCTerm.app a b = σ then 1 else _) = _
          rw [if_neg hne]
        omega
      show (if SCTerm.app a b = σ then r
        else .app (scProj σ r a) (scProj σ r b)) = .app a b
      rw [if_neg hne, scProj_of_count_zero (by omega : scCount σ a = 0),
        scProj_of_count_zero (by omega : scCount σ b = 0)]

/-- The innermost redex fires to its contractum. -/
theorem scInner_step {σ r : SCTerm} (h : SCInnerRedex σ r) : SCStep σ r := by
  rcases h with ⟨f, g, x, _, _, _, rfl, rfl⟩ | ⟨f, g, x, _, _, _, rfl, rfl⟩
  · exact SCStep.S_red f g x
  · exact SCStep.C_red f g x

/-- Normal terms take no step. -/
theorem scNormal_no_step {t u : SCTerm} (hn : scSucc t = []) (hs : SCStep t u) :
    False := by
  have hm := scSucc_complete hs
  rw [hn] at hm
  exact absurd hm List.not_mem_nil

/-- One-apps with atom heads are not the redex. -/
theorem scInner_ne1 {σ r : SCTerm} (h : SCInnerRedex σ r)
    {A : SCTerm} (hA : A = .S ∨ A = .C) (u : SCTerm) :
    SCTerm.app A u ≠ σ := by
  rcases h with ⟨f, g, x, _, _, _, rfl, _⟩ | ⟨f, g, x, _, _, _, rfl, _⟩ <;>
    (intro he
     rcases SCTerm.app.injEq .. ▸ he with ⟨h1, _⟩
     rcases hA with rfl | rfl <;> exact SCTerm.noConfusion h1)

/-- Two-spines with atom heads are not the redex. -/
theorem scInner_ne2 {σ r : SCTerm} (h : SCInnerRedex σ r)
    {A : SCTerm} (hA : A = .S ∨ A = .C) (u v : SCTerm) :
    SCTerm.app (.app A u) v ≠ σ := by
  rcases h with ⟨f, g, x, _, _, _, rfl, _⟩ | ⟨f, g, x, _, _, _, rfl, _⟩ <;>
    (intro he
     rcases SCTerm.app.injEq .. ▸ he with ⟨h1, _⟩
     rcases SCTerm.app.injEq .. ▸ h1 with ⟨h2, _⟩
     rcases hA with rfl | rfl <;> exact SCTerm.noConfusion h2)

/-- Two-spines over normal parts are normal. -/
theorem scSucc_2spine_nil {A f g : SCTerm} (hA : A = .S ∨ A = .C)
    (hf : scSucc f = []) (hg : scSucc g = []) :
    scSucc (.app (.app A f) g) = [] := by
  have h1 : scSucc (.app A f) = [] := by
    show scSuccRoot (.app A f) ++ (scSucc A).map _ ++ (scSucc f).map _ = []
    rcases hA with rfl | rfl <;> (rw [hf]; rfl)
  show scSuccRoot (.app (.app A f) g)
    ++ (scSucc (.app A f)).map _ ++ (scSucc g).map _ = []
  rw [h1, hg]
  rcases hA with rfl | rfl <;> rfl

/-- If the redex appears as an application, its two components are normal. -/
theorem scInner_components {σ r a b : SCTerm} (h : SCInnerRedex σ r)
    (he : σ = .app a b) : scSucc a = [] ∧ scSucc b = [] := by
  rcases h with ⟨f, g, x, hf, hg, hx, hσ, _⟩ | ⟨f, g, x, hf, hg, hx, hσ, _⟩
  · rw [hσ] at he
    rcases SCTerm.app.injEq .. ▸ he.symm with ⟨h1, h2⟩
    subst h1
    subst h2
    exact ⟨scSucc_2spine_nil (.inl rfl) hf hg, hx⟩
  · rw [hσ] at he
    rcases SCTerm.app.injEq .. ▸ he.symm with ⟨h1, h2⟩
    subst h1
    subst h2
    exact ⟨scSucc_2spine_nil (.inr rfl) hf hg, hx⟩

/-- Count at a matched node. -/
theorem scCount_self {σ a b : SCTerm} (h : SCTerm.app a b = σ) :
    scCount σ (.app a b) = 1 := by
  show (if SCTerm.app a b = σ then 1 else _) = 1
  rw [if_pos h]

/-- Count at an unmatched node. -/
theorem scCount_app_ne {σ a b : SCTerm} (h : SCTerm.app a b ≠ σ) :
    scCount σ (.app a b) = scCount σ a + scCount σ b := by
  show (if SCTerm.app a b = σ then 1 else _) = _
  rw [if_neg h]

/-- Projection at a matched node. -/
theorem scProj_self {σ r a b : SCTerm} (h : SCTerm.app a b = σ) :
    scProj σ r (.app a b) = r := by
  show (if SCTerm.app a b = σ then r else _) = r
  rw [if_pos h]

/-- Projection at an unmatched node. -/
theorem scProj_app_ne {σ r a b : SCTerm} (h : SCTerm.app a b ≠ σ) :
    scProj σ r (.app a b) = .app (scProj σ r a) (scProj σ r b) := by
  show (if SCTerm.app a b = σ then r else _) = _
  rw [if_neg h]

/-- The ledger's conclusion, named. -/
def SCLedger (σ r t s : SCTerm) : Prop :=
  (scProj σ r t = scProj σ r s ∧ scCount σ s + 1 = scCount σ t) ∨
  (∃ j, 1 ≤ j ∧ RS.SC.StepsN j (scProj σ r t) (scProj σ r s) ∧
    j + scCount σ t ≤ 1 + scCount σ s)

/-- The S-fire ledger. -/
theorem sc_ledger_S {σ r : SCTerm} (h : SCInnerRedex σ r) (f g x : SCTerm) :
    SCLedger σ r (.app (.app (.app .S f) g) x) (.app (.app f x) (.app g x)) := by
  by_cases ht : SCTerm.app (.app (.app .S f) g) x = σ
  · -- the step contracts the occurrence itself
    rcases h with ⟨f₀, g₀, x₀, hf, hg, hx, hσ, hr⟩ | ⟨f₀, g₀, x₀, hf, hg, hx, hσ, hr⟩
    · rw [hσ] at ht
      rcases SCTerm.app.injEq .. ▸ ht with ⟨h1, h2⟩
      rcases SCTerm.app.injEq .. ▸ h1 with ⟨h3, h4⟩
      rcases SCTerm.app.injEq .. ▸ h3 with ⟨_, h5⟩
      subst h2; subst h4; subst h5
      subst hσ; subst hr
      have hinner : SCInnerRedex (.app (.app (.app .S f) g) x)
          (.app (.app f x) (.app g x)) :=
        .inl ⟨f, g, x, hf, hg, hx, rfl, rfl⟩
      refine .inl ⟨?_, ?_⟩
      · rw [scProj_self rfl, scProj_of_count_zero (scCount_contractum hinner)]
      · rw [scCount_self rfl, scCount_contractum hinner]
    · rw [hσ] at ht
      rcases SCTerm.app.injEq .. ▸ ht with ⟨h1, _⟩
      rcases SCTerm.app.injEq .. ▸ h1 with ⟨h3, _⟩
      rcases SCTerm.app.injEq .. ▸ h3 with ⟨h5, _⟩
      exact absurd h5 (fun hh => SCTerm.noConfusion hh)
  · -- the occurrence survives; the step projects
    have hP : scProj σ r (.app (.app (.app .S f) g) x)
        = .app (.app (.app .S (scProj σ r f)) (scProj σ r g)) (scProj σ r x) := by
      rw [scProj_app_ne ht, scProj_app_ne (scInner_ne2 h (.inl rfl) f g),
        scProj_app_ne (scInner_ne1 h (.inl rfl) f)]
      rfl
    have hN : scCount σ (.app (.app (.app .S f) g) x)
        = scCount σ f + scCount σ g + scCount σ x := by
      rw [scCount_app_ne ht, scCount_app_ne (scInner_ne2 h (.inl rfl) f g),
        scCount_app_ne (scInner_ne1 h (.inl rfl) f)]
      show 0 + scCount σ f + scCount σ g + scCount σ x = _
      omega
    by_cases hs : SCTerm.app (.app f x) (.app g x) = σ
    · -- the fire ASSEMBLES the occurrence at the root
      obtain ⟨hfx, hgx⟩ := scInner_components h hs.symm
      obtain ⟨_, hfn, hxn⟩ := scSucc_app_nil hfx
      obtain ⟨_, hgn, _⟩ := scSucc_app_nil hgx
      have hPf := scProj_normal h hfn (σ := σ) (r := r)
      have hPg := scProj_normal h hgn (σ := σ) (r := r)
      have hPx := scProj_normal h hxn (σ := σ) (r := r)
      refine .inr ⟨2, by omega, ?_, ?_⟩
      · rw [hP, hPf, hPg, hPx, scProj_self hs]
        exact RS.StepsN.tail (SCStep.S_red f g x)
          (RS.StepsN.tail (by rw [hs]; exact scInner_step h)
            (@RS.StepsN.refl RS.SC r))
      · rw [hN, scCount_self hs, scCount_normal h hfn, scCount_normal h hgn,
          scCount_normal h hxn]
        omega
    · -- no assembly at the root; check the two fresh nodes
      have hPs : scProj σ r (.app (.app f x) (.app g x))
          = .app (scProj σ r (.app f x)) (scProj σ r (.app g x)) :=
        scProj_app_ne hs
      have hNs : scCount σ (.app (.app f x) (.app g x))
          = scCount σ (.app f x) + scCount σ (.app g x) :=
        scCount_app_ne hs
      by_cases h1 : SCTerm.app f x = σ <;> by_cases h2 : SCTerm.app g x = σ
      · -- both assembled
        obtain ⟨hfn, hxn⟩ := scInner_components h h1.symm
        obtain ⟨hgn, _⟩ := scInner_components h h2.symm
        refine .inr ⟨3, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_normal h hfn, scProj_normal h hgn,
            scProj_normal h hxn, scProj_self h1, scProj_self h2]
          exact RS.StepsN.tail (SCStep.S_red f g x)
            (RS.StepsN.tail (SCStep.appL (by rw [h1]; exact scInner_step h))
              (RS.StepsN.tail (SCStep.appR (by rw [h2]; exact scInner_step h))
                (@RS.StepsN.refl RS.SC _)))
        · rw [hN, hNs, scCount_self h1, scCount_self h2,
            scCount_normal h hfn, scCount_normal h hgn, scCount_normal h hxn]
          omega
      · -- left assembled only
        obtain ⟨hfn, hxn⟩ := scInner_components h h1.symm
        refine .inr ⟨2, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_normal h hfn, scProj_normal h hxn,
            scProj_self h1, scProj_app_ne h2, scProj_normal h hxn]
          exact RS.StepsN.tail (SCStep.S_red f (scProj σ r g) x)
            (RS.StepsN.tail (SCStep.appL (by rw [h1]; exact scInner_step h))
              (@RS.StepsN.refl RS.SC _))
        · rw [hN, hNs, scCount_self h1, scCount_app_ne h2,
            scCount_normal h hfn, scCount_normal h hxn]
          omega
      · -- right assembled only
        obtain ⟨hgn, hxn⟩ := scInner_components h h2.symm
        refine .inr ⟨2, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_normal h hgn, scProj_normal h hxn,
            scProj_self h2, scProj_app_ne h1, scProj_normal h hxn]
          exact RS.StepsN.tail (SCStep.S_red (scProj σ r f) g x)
            (RS.StepsN.tail (SCStep.appR (by rw [h2]; exact scInner_step h))
              (@RS.StepsN.refl RS.SC _))
        · rw [hN, hNs, scCount_self h2, scCount_app_ne h1,
            scCount_normal h hgn, scCount_normal h hxn]
          omega
      · -- neither
        refine .inr ⟨1, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_app_ne h1, scProj_app_ne h2]
          exact RS.StepsN.tail
            (SCStep.S_red (scProj σ r f) (scProj σ r g) (scProj σ r x))
            (@RS.StepsN.refl RS.SC _)
        · rw [hN, hNs, scCount_app_ne h1, scCount_app_ne h2]
          omega

/-- The C-fire ledger. -/
theorem sc_ledger_C {σ r : SCTerm} (h : SCInnerRedex σ r) (f g x : SCTerm) :
    SCLedger σ r (.app (.app (.app .C f) g) x) (.app (.app f x) g) := by
  by_cases ht : SCTerm.app (.app (.app .C f) g) x = σ
  · rcases h with ⟨f₀, g₀, x₀, hf, hg, hx, hσ, hr⟩ | ⟨f₀, g₀, x₀, hf, hg, hx, hσ, hr⟩
    · rw [hσ] at ht
      rcases SCTerm.app.injEq .. ▸ ht with ⟨h1, _⟩
      rcases SCTerm.app.injEq .. ▸ h1 with ⟨h3, _⟩
      rcases SCTerm.app.injEq .. ▸ h3 with ⟨h5, _⟩
      exact absurd h5 (fun hh => SCTerm.noConfusion hh)
    · rw [hσ] at ht
      rcases SCTerm.app.injEq .. ▸ ht with ⟨h1, h2⟩
      rcases SCTerm.app.injEq .. ▸ h1 with ⟨h3, h4⟩
      rcases SCTerm.app.injEq .. ▸ h3 with ⟨_, h5⟩
      subst h2; subst h4; subst h5
      subst hσ; subst hr
      have hinner : SCInnerRedex (.app (.app (.app .C f) g) x)
          (.app (.app f x) g) :=
        .inr ⟨f, g, x, hf, hg, hx, rfl, rfl⟩
      refine .inl ⟨?_, ?_⟩
      · rw [scProj_self rfl, scProj_of_count_zero (scCount_contractum hinner)]
      · rw [scCount_self rfl, scCount_contractum hinner]
  · have hP : scProj σ r (.app (.app (.app .C f) g) x)
        = .app (.app (.app .C (scProj σ r f)) (scProj σ r g)) (scProj σ r x) := by
      rw [scProj_app_ne ht, scProj_app_ne (scInner_ne2 h (.inr rfl) f g),
        scProj_app_ne (scInner_ne1 h (.inr rfl) f)]
      rfl
    have hN : scCount σ (.app (.app (.app .C f) g) x)
        = scCount σ f + scCount σ g + scCount σ x := by
      rw [scCount_app_ne ht, scCount_app_ne (scInner_ne2 h (.inr rfl) f g),
        scCount_app_ne (scInner_ne1 h (.inr rfl) f)]
      show 0 + scCount σ f + scCount σ g + scCount σ x = _
      omega
    by_cases hs : SCTerm.app (.app f x) g = σ
    · obtain ⟨hfx, hgn⟩ := scInner_components h hs.symm
      obtain ⟨_, hfn, hxn⟩ := scSucc_app_nil hfx
      refine .inr ⟨2, by omega, ?_, ?_⟩
      · rw [hP, scProj_normal h hfn, scProj_normal h hgn,
          scProj_normal h hxn, scProj_self hs]
        exact RS.StepsN.tail (SCStep.C_red f g x)
          (RS.StepsN.tail (by rw [hs]; exact scInner_step h)
            (@RS.StepsN.refl RS.SC r))
      · rw [hN, scCount_self hs, scCount_normal h hfn, scCount_normal h hgn,
          scCount_normal h hxn]
        omega
    · have hPs : scProj σ r (.app (.app f x) g)
          = .app (scProj σ r (.app f x)) (scProj σ r g) :=
        scProj_app_ne hs
      have hNs : scCount σ (.app (.app f x) g)
          = scCount σ (.app f x) + scCount σ g :=
        scCount_app_ne hs
      by_cases h1 : SCTerm.app f x = σ
      · obtain ⟨hfn, hxn⟩ := scInner_components h h1.symm
        refine .inr ⟨2, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_normal h hfn, scProj_normal h hxn,
            scProj_self h1]
          exact RS.StepsN.tail (SCStep.C_red f (scProj σ r g) x)
            (RS.StepsN.tail (SCStep.appL (by rw [h1]; exact scInner_step h))
              (@RS.StepsN.refl RS.SC _))
        · rw [hN, hNs, scCount_self h1,
            scCount_normal h hfn, scCount_normal h hxn]
          omega
      · refine .inr ⟨1, by omega, ?_, ?_⟩
        · rw [hP, hPs, scProj_app_ne h1]
          exact RS.StepsN.tail
            (SCStep.C_red (scProj σ r f) (scProj σ r g) (scProj σ r x))
            (@RS.StepsN.refl RS.SC _)
        · rw [hN, hNs, scCount_app_ne h1]
          omega

/-- **THE PROJECTION LEDGER**: every step either contracts an occurrence (the
projection stalls, the count drops by one) or projects to at least one step, with
any assembled occurrences paid for by the count. -/
theorem sc_proj_ledger {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ {t s : SCTerm}, SCStep t s → SCLedger σ r t s := by
  intro t s hstep
  induction hstep with
  | S_red f g x => exact sc_ledger_S h f g x
  | C_red f g x => exact sc_ledger_C h f g x
  | @appL a a' b h' ih =>
      have ht : SCTerm.app a b ≠ σ := by
        intro he
        obtain ⟨han, _⟩ := scInner_components h he.symm
        exact scNormal_no_step han h'
      have hPt : scProj σ r (.app a b)
          = .app (scProj σ r a) (scProj σ r b) := scProj_app_ne ht
      have hNt : scCount σ (.app a b)
          = scCount σ a + scCount σ b := scCount_app_ne ht
      by_cases hs : SCTerm.app a' b = σ
      · obtain ⟨ha'n, hbn⟩ := scInner_components h hs.symm
        have hca' : scCount σ a' = 0 := scCount_normal h ha'n
        rcases ih with ⟨hpe, hce⟩ | ⟨j, hj1, hsteps, hled⟩
        · refine .inr ⟨1, by omega, ?_, ?_⟩
          · rw [hPt, scProj_self hs, hpe, scProj_normal h ha'n,
              scProj_normal h hbn]
            exact RS.StepsN.tail (by rw [hs]; exact scInner_step h)
              (@RS.StepsN.refl RS.SC r)
          · rw [hNt, scCount_self hs, scCount_normal h hbn]
            omega
        · refine .inr ⟨j + 1, by omega, ?_, ?_⟩
          · rw [hPt, scProj_self hs]
            have hch := scStepsN_appL (scProj σ r b) hsteps
            have hfin : SCStep (.app (scProj σ r a') (scProj σ r b)) r := by
              rw [scProj_normal h ha'n, scProj_normal h hbn, hs]
              exact scInner_step h
            exact RS.StepsN.trans hch
              (RS.StepsN.tail hfin (@RS.StepsN.refl RS.SC r))
          · rw [hNt, scCount_self hs, scCount_normal h hbn]
            omega
      · have hPs : scProj σ r (.app a' b)
            = .app (scProj σ r a') (scProj σ r b) := scProj_app_ne hs
        have hNs : scCount σ (.app a' b)
            = scCount σ a' + scCount σ b := scCount_app_ne hs
        rcases ih with ⟨hpe, hce⟩ | ⟨j, hj1, hsteps, hled⟩
        · exact .inl ⟨by rw [hPt, hPs, hpe], by rw [hNt, hNs]; omega⟩
        · refine .inr ⟨j, hj1, ?_, ?_⟩
          · rw [hPt, hPs]
            exact scStepsN_appL (scProj σ r b) hsteps
          · rw [hNt, hNs]
            omega
  | @appR a b b' h' ih =>
      have ht : SCTerm.app a b ≠ σ := by
        intro he
        obtain ⟨_, hbn⟩ := scInner_components h he.symm
        exact scNormal_no_step hbn h'
      have hPt : scProj σ r (.app a b)
          = .app (scProj σ r a) (scProj σ r b) := scProj_app_ne ht
      have hNt : scCount σ (.app a b)
          = scCount σ a + scCount σ b := scCount_app_ne ht
      by_cases hs : SCTerm.app a b' = σ
      · obtain ⟨han, hb'n⟩ := scInner_components h hs.symm
        have hcb' : scCount σ b' = 0 := scCount_normal h hb'n
        rcases ih with ⟨hpe, hce⟩ | ⟨j, hj1, hsteps, hled⟩
        · refine .inr ⟨1, by omega, ?_, ?_⟩
          · rw [hPt, scProj_self hs, hpe, scProj_normal h hb'n,
              scProj_normal h han]
            exact RS.StepsN.tail (by rw [hs]; exact scInner_step h)
              (@RS.StepsN.refl RS.SC r)
          · rw [hNt, scCount_self hs, scCount_normal h han]
            omega
        · refine .inr ⟨j + 1, by omega, ?_, ?_⟩
          · rw [hPt, scProj_self hs]
            have hch := scStepsN_appR (scProj σ r a) hsteps
            have hfin : SCStep (.app (scProj σ r a) (scProj σ r b')) r := by
              rw [scProj_normal h han, scProj_normal h hb'n, hs]
              exact scInner_step h
            exact RS.StepsN.trans hch
              (RS.StepsN.tail hfin (@RS.StepsN.refl RS.SC r))
          · rw [hNt, scCount_self hs, scCount_normal h han]
            omega
      · have hPs : scProj σ r (.app a b')
            = .app (scProj σ r a) (scProj σ r b') := scProj_app_ne hs
        have hNs : scCount σ (.app a b')
            = scCount σ a + scCount σ b' := scCount_app_ne hs
        rcases ih with ⟨hpe, hce⟩ | ⟨j, hj1, hsteps, hled⟩
        · exact .inl ⟨by rw [hPt, hPs, hpe], by rw [hNt, hNs]; omega⟩
        · refine .inr ⟨j, hj1, ?_, ?_⟩
          · rw [hPt, hPs]
            exact scStepsN_appR (scProj σ r a) hsteps
          · rw [hNt, hNs]
            omega

-- ## Stage 302: CONSERVATION — weak normalization is strong normalization.
-- The assembly: accessibility transfers through the projection (stalls consume the
-- count, real moves descend the image), the ledger chains along any witness, and
-- the witness's length strictly dominates its own projection. {S,C} is non-erasing,
-- and now, formally: a term with any path to normal form has no infinite paths.

/-- Normal terms are strongly normalizing. -/
theorem scSN_of_normal {t : SCTerm} (hn : scSucc t = []) : SCSN t :=
  Acc.intro _ (fun _ hu =>
    absurd (scSucc_complete hu) (by rw [hn]; exact List.not_mem_nil))

/-- Counted reductions of length zero are identities. -/
theorem scStepsN_zero {t u : SCTerm} (h : RS.SC.StepsN 0 t u) : t = u := by
  refine h.rec (motive := fun n a b _ => n = 0 → a = b) ?_ ?_ rfl
  · intro _ _
    rfl
  · intro n a b c _ _ _ h0
    exact absurd h0 (Nat.succ_ne_zero n)

/-- Counted reductions decompose at the head. -/
theorem scStepsN_head {j : Nat} {t u : SCTerm} (h : RS.SC.StepsN j t u) :
    (j = 0 ∧ t = u) ∨ ∃ m b, j = m + 1 ∧ SCStep t b ∧ RS.SC.StepsN m b u := by
  refine h.rec (motive := fun n a c _ =>
    (n = 0 ∧ a = c) ∨ ∃ m b, n = m + 1 ∧ SCStep a b ∧ RS.SC.StepsN m b c) ?_ ?_
  · intro a
    exact .inl ⟨rfl, rfl⟩
  · intro n a b c s rest _
    exact .inr ⟨n, b, rfl, s, rest⟩

/-- Accessibility under single steps gives accessibility under positive chains. -/
theorem scSN_acc_plus {p : SCTerm} (h : SCSN p) :
    Acc (fun z q => ∃ j, 1 ≤ j ∧ RS.SC.StepsN j q z) p := by
  induction h with
  | intro p _ ih =>
      refine Acc.intro _ (fun z hz => ?_)
      obtain ⟨j, hj, hchain⟩ := hz
      rcases scStepsN_head hchain with ⟨h0, _⟩ | ⟨m, b, _, s, rest⟩
      · exact absurd (h0 ▸ hj) (by omega)
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hzb : b = z := scStepsN_zero rest
          rw [hzb] at s
          exact ih z s
        · exact (ih b s).inv ⟨m, hm, rest⟩

/-- **THE SN TRANSFER**: strong normalization pulls back through the projection. -/
theorem sc_sn_proj {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ {t : SCTerm}, SCSN (scProj σ r t) → SCSN t := by
  suffices H : ∀ p, Acc (fun z q => ∃ j, 1 ≤ j ∧ RS.SC.StepsN j q z) p →
      ∀ B t, scProj σ r t = p → scCount σ t ≤ B → SCSN t by
    intro t hp
    exact H _ (scSN_acc_plus hp) (scCount σ t) t rfl (Nat.le_refl _)
  intro p hp
  induction hp with
  | intro p _ ihp =>
      intro B
      induction B with
      | zero =>
          intro t hpe hce
          refine Acc.intro _ (fun s hs => ?_)
          rcases sc_proj_ledger h hs with ⟨_, hc⟩ | ⟨j, hj1, hsteps, _⟩
          · exact absurd hc (by omega)
          · rw [hpe] at hsteps
            exact ihp (scProj σ r s) ⟨j, hj1, hsteps⟩ (scCount σ s) s rfl
              (Nat.le_refl _)
      | succ B ihB =>
          intro t hpe hce
          refine Acc.intro _ (fun s hs => ?_)
          rcases sc_proj_ledger h hs with ⟨hpe', hc⟩ | ⟨j, hj1, hsteps, _⟩
          · exact ihB s (by rw [← hpe', hpe]) (by omega)
          · rw [hpe] at hsteps
            exact ihp (scProj σ r s) ⟨j, hj1, hsteps⟩ (scCount σ s) s rfl
              (Nat.le_refl _)

/-- The ledger, chained along a counted reduction. -/
theorem sc_ledger_chain {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ {ℓ : Nat} {t u : SCTerm}, RS.SC.StepsN ℓ t u →
    ∃ j, RS.SC.StepsN j (scProj σ r t) (scProj σ r u)
      ∧ j + scCount σ t ≤ ℓ + scCount σ u := by
  intro ℓ t u hch
  refine hch.rec (motive := fun n a b _ =>
    ∃ j, RS.SC.StepsN j (scProj σ r a) (scProj σ r b)
      ∧ j + scCount σ a ≤ n + scCount σ b) ?_ ?_
  · intro a
    exact ⟨0, @RS.StepsN.refl RS.SC _, Nat.le_refl _⟩
  · intro n a b c s _ ih
    obtain ⟨j', hch', hled'⟩ := ih
    rcases sc_proj_ledger h s with ⟨hpe, hc⟩ | ⟨j₁, _, hsteps, hled₁⟩
    · exact ⟨j', by rw [hpe]; exact hch', by omega⟩
    · refine ⟨j₁ + j', RS.StepsN.trans hsteps hch', by omega⟩

/-- **CONSERVATION**: a term with a path to normal form has no infinite paths —
weak normalization is strong normalization in {S,C}. -/
theorem sc_wn_sn : ∀ (B ℓ : Nat) (t n : SCTerm), ℓ ≤ B →
    RS.SC.StepsN ℓ t n → scSucc n = [] → SCSN t := by
  intro B
  induction B with
  | zero =>
      intro ℓ t n hB hch hn
      have h0 : ℓ = 0 := by omega
      subst h0
      rw [scStepsN_zero hch]
      exact scSN_of_normal hn
  | succ B ihB =>
      intro ℓ t n hB hch hn
      by_cases ht : scSucc t = []
      · exact scSN_of_normal ht
      · obtain ⟨σ, r, hinner, hcount⟩ := sc_inner_exists ht
        obtain ⟨j, hjch, hled⟩ := sc_ledger_chain hinner hch
        rw [scProj_normal hinner hn] at hjch
        have hcn : scCount σ n = 0 := scCount_normal hinner hn
        exact sc_sn_proj hinner
          (ihB j (scProj σ r t) n (by omega) hjch hn)

/-- **THE BULK IS DECIDABLE**: reachability from any weakly normalizing term is
decidable — conservation plus the SN-class decider. -/
def sc_wn_decide {ℓ : Nat} {t n : SCTerm} (hch : RS.SC.StepsN ℓ t n)
    (hn : scSucc n = []) : ∀ u, Decidable (RS.SC.Steps t u) :=
  sc_sn_decide t (sc_wn_sn ℓ ℓ t n (Nat.le_refl ℓ) hch hn)

-- ## Stage 303: THE PHASE BOUNDARY IS ABSOLUTE — storms only reach storms.
-- With conservation, the map's boundary is a wall: a term with no path to normal
-- form can never reach a term that has one; the normalizing bulk is unreachable
-- from outside. Reachability questions never cross the boundary inward.

/-- Weak normalization, as a predicate. -/
def SCWN (t : SCTerm) : Prop :=
  ∃ n, RS.SC.Steps t n ∧ scSucc n = []

/-- WN pulls back along reachability. -/
theorem scWN_of_steps {t u : SCTerm} (h : RS.SC.Steps t u) (hu : SCWN u) :
    SCWN t := by
  obtain ⟨n, hn, hnf⟩ := hu
  exact ⟨n, RS.Steps.trans h hn, hnf⟩

/-- **Storms only reach storms**: non-normalizing terms never reach normalizing
ones. -/
theorem sc_storm_closed {t u : SCTerm} (h : RS.SC.Steps t u) (ht : ¬ SCWN t) :
    ¬ SCWN u :=
  fun hu => ht (scWN_of_steps h hu)

/-- Every reduct of a strongly normalizing term is strongly normalizing — and by
conservation, every reduct of a NORMALIZING term is strongly normalizing. -/
theorem scSN_of_wn_reduct {t u : SCTerm} (h : RS.SC.Steps t u) (ht : SCWN t) :
    SCSN u := by
  obtain ⟨n, hn, hnf⟩ := ht
  obtain ⟨ℓ, hch⟩ := RS.Steps.toStepsN hn
  exact scSN_steps (sc_wn_sn ℓ ℓ t n (Nat.le_refl ℓ) hch hnf) h

-- ## Stage 305: THE PROJECTION IS A REDUCT — the tower fact.
-- Completing the projection API: collapsing every occurrence of an innermost redex
-- is itself a reduction, so `t →* P t →* P² t →* …` is a canonical reduction tower
-- (the innermost-parallel strategy, factored through the conservation machinery).

/-- Collapsing all occurrences is a reduction. -/
theorem scSteps_to_proj {σ r : SCTerm} (h : SCInnerRedex σ r) :
    ∀ (t : SCTerm), RS.SC.Steps t (scProj σ r t)
  | .S => @RS.Steps.refl RS.SC .S
  | .C => @RS.Steps.refl RS.SC .C
  | .app a b => by
      by_cases he : SCTerm.app a b = σ
      · rw [scProj_self he]
        exact RS.Steps.tail
          (show SCStep (.app a b) r from by rw [he]; exact scInner_step h)
          (@RS.Steps.refl RS.SC r)
      · rw [scProj_app_ne he]
        exact scSteps_congApp (scSteps_to_proj h a) (scSteps_to_proj h b)

-- ## Stage 307: THE DEV TOWER IS COFINAL — every road rejoins the canonical line.
-- Dev-monotonicity falls to a DOUBLE TRIANGLE (no case analysis: parallel steps
-- from `b` land at `scDev b`, and `b` par-reaches `scDev a`, so `scDev a` par-
-- reaches `scDev b`). Iterating: the development tower t, dev t, dev² t, … absorbs
-- every reachable term — reachability factors through one computable line per term.

/-- Dev-monotonicity, by double triangle. -/
theorem SCPar.dev_mono {a b : SCTerm} (h : SCPar a b) :
    SCPar (scDev a) (scDev b) :=
  SCPar.triangle (SCPar.triangle h)

/-- The development tower. -/
def scDevIter : Nat → SCTerm → SCTerm
  | 0, t => t
  | k + 1, t => scDevIter k (scDev t)

/-- Tower monotonicity. -/
theorem scDevIter_mono : ∀ (k : Nat) {a b : SCTerm}, SCPar a b →
    SCPar (scDevIter k a) (scDevIter k b)
  | 0, _, _, h => h
  | k + 1, _, _, h => scDevIter_mono k (SCPar.dev_mono h)

/-- Parallel chains extend at the tail. -/
theorem SCPars.snoc : ∀ {t u v : SCTerm}, SCPars t u → SCPar u v → SCPars t v := by
  intro t u v h hp
  induction h with
  | refl => exact SCPars.tail hp (SCPars.refl _)
  | tail h1 _ ih => exact SCPars.tail h1 (ih hp)

/-- **THE DEV TOWER IS COFINAL**: every reachable term par-reaches some tower
iterate — one computable rendezvous line per term. -/
theorem sc_dev_cofinal : ∀ {t u : SCTerm}, RS.SC.Steps t u →
    ∃ k, SCPars u (scDevIter k t) := by
  intro t u h
  refine h.rec (motive := fun (a b : SCTerm) _ =>
    ∃ k, SCPars b (scDevIter k a)) ?_ ?_
  · intro a
    exact ⟨0, SCPars.refl a⟩
  · intro a b c s _ ih
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    show SCPars c (scDevIter k (scDev a))
    exact hk.snoc (scDevIter_mono k (SCPar.triangle (SCPar.of_step s)))

-- ## Stage 321: THE COUNTDOWN-CALL LAW — the machine shop's first universal part.
-- The swapmill's base is `(C C) P` with P a parked payload; its reseed never
-- inspects P. Abstracted: `scCall P` swaps its two riders and hands them to any
-- payload, then leaves P in the tail — countdown-reaches-base-then-calls-P, the
-- procedure-call primitive. scSwapB is the P = J₁ (self) instance.

/-- The call gadget: base holding payload `P`. -/
def scCall (P : SCTerm) : SCTerm := .app (.app .C .C) P

/-- **THE COUNTDOWN-CALL LAW**: reaching the base applies the two riders and leaves
the payload in the tail — for ANY payload. -/
theorem sc_call_law (P y z : SCTerm) :
    RS.SC.StepsN 2 (.app (.app (scCall P) y) z) (.app (.app y z) P) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C P y))
    (RS.StepsN.tail (SCStep.C_red y P z) (@RS.StepsN.refl RS.SC _))

/-- The swapmill's base is the self-call instance. -/
theorem scSwapB_is_call : scSwapB = scCall scSwapJ1 := rfl

/-- **THE GENERIC REBIRTH**: any C-parked payload `(C P)(C C)` unparks `P` and hands
it the two riders (swapped) — the return-from-call primitive. -/
theorem sc_park_law (P w z : SCTerm) :
    RS.SC.StepsN 1
      (.app (.app (.app (.app .C P) (.app .C .C)) w) z)
      (.app (.app (.app P w) (.app .C .C)) z) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red P (.app .C .C) w))
    (@RS.StepsN.refl RS.SC _)


-- ## Stage 323: THE S-COUNT DELTA LAW — duplication is the only S-source.
-- Correction stage: an earlier draft assumed S-count conserved; it is NOT — the
-- S-rule DUPLICATES its third argument, manufacturing S-material. The exact law:
-- a C-fire preserves the S-count; an S-fire replaces the head S and one copy of x's
-- S-count with TWO copies, so `result + 1 = redex + countS x`. Consequence: an
-- S-fire on an S-FREE argument strictly burns one S; that is the only S-count sink,
-- and duplication the only source. The erasure asymmetry (C-code burns, S-code
-- grows) is thus real but NOT a linear invariant — the embedding question stays open.

/-- **THE S-COUNT DELTA (S-fire)**: the head S is spent, the third argument doubled. -/
theorem sc_countS_S (f g x : SCTerm) :
    (SCTerm.app (.app f x) (.app g x)).countS + 1
      = (SCTerm.app (.app (.app .S f) g) x).countS + x.countS := by
  show (f.countS + x.countS) + (g.countS + x.countS) + 1
    = ((1 + f.countS) + g.countS) + x.countS + x.countS
  omega

/-- **THE S-COUNT DELTA (C-fire)**: the S-count is preserved. -/
theorem sc_countS_C (f g x : SCTerm) :
    (SCTerm.app (.app f x) g).countS
      = (SCTerm.app (.app (.app .C f) g) x).countS := by
  show (f.countS + x.countS) + g.countS
    = ((0 + f.countS) + g.countS) + x.countS
  omega

/-- An S-fire on an S-free argument strictly decreases the S-count. -/
theorem sc_countS_burn (f g x : SCTerm) (hx : x.countS = 0) :
    (SCTerm.app (.app f x) (.app g x)).countS
      < (SCTerm.app (.app (.app .S f) g) x).countS := by
  have h := sc_countS_S f g x
  omega

-- ## Stage 325: THE REACHABILITY REDUCTION — the open region is exactly storm→storm.
-- Correction to Stage 324's over-stated "four-coats equivalence": a WN-decider does
-- NOT decide all reachability (storm→storm survives). What IS true and clean: source
-- weak-normalization makes reachability decidable, and a storm can never reach a
-- normalizing term. So `Steps t u` is decidable whenever EITHER endpoint normalizes;
-- the sole open region is storm-to-storm — precisely the frontier, delimited.

/-- Weak normalization gives strong normalization. -/
theorem scSN_of_WN {t : SCTerm} (h : SCWN t) : SCSN t := by
  obtain ⟨n, hn, hnf⟩ := h
  obtain ⟨ℓ, hch⟩ := RS.Steps.toStepsN hn
  exact sc_wn_sn ℓ ℓ t n (Nat.le_refl ℓ) hch hnf

/-- **Reachability from a weakly normalizing source is decidable.** -/
def sc_reach_dec_of_source_wn {t : SCTerm} (h : SCWN t) :
    ∀ u, Decidable (RS.SC.Steps t u) :=
  sc_sn_decide t (scSN_of_WN h)

/-- **A storm never reaches a normal-form-having term.** -/
theorem sc_not_reach_storm_to_wn {t u : SCTerm}
    (ht : ¬ SCWN t) (hu : SCWN u) : ¬ RS.SC.Steps t u :=
  fun h => ht (scWN_of_steps h hu)

/-- **THE REACHABILITY REDUCTION**: `Steps t u` is decidable whenever either endpoint
weakly normalizes; the only undecided region is storm-to-storm. -/
def sc_reach_dec_of_either_wn {t u : SCTerm} (h : SCWN t ∨ SCWN u)
    [Decidable (SCWN t)] : Decidable (RS.SC.Steps t u) :=
  match ‹Decidable (SCWN t)› with
  | isTrue ht => sc_reach_dec_of_source_wn ht u
  | isFalse ht =>
      isFalse (fun hs => by
        rcases h with hwt | hwu
        · exact ht hwt
        · exact ht (scWN_of_steps hs hwu))


-- ## Stage 329: THE ERASABILITY–COMPUTATION COMPLEMENTARITY — S-free code is trivial.
-- The construction sprint's finding: in a dispatch BOTH branches always survive
-- (non-erasure, concrete), and the untaken branch is collectable iff it is S-FREE
-- (a C-chain in head position burns to a constant; an S-bearing flag explodes). But
-- S-free code CANNOT compute — every fire in an S-free term is a C-fire dropping
-- exactly one leaf, so it strongly normalizes in at most `leafCount` steps: pure C is
-- permutation, not computation. Erasable ⟹ trivial. This is the sharpest argument the
-- undecidability investigation has produced, and it points back toward DECIDABILITY.

/-- A step out of an S-free term is S-free and drops exactly one leaf. -/
theorem scStep_sfree : ∀ {t u : SCTerm}, t.countS = 0 → SCStep t u →
    u.countS = 0 ∧ u.leafCount + 1 = t.leafCount := by
  intro t u h0 hstep
  induction hstep with
  | S_red f g x =>
      exact absurd h0 (by
        show ((1 + f.countS) + g.countS) + x.countS ≠ 0
        omega)
  | C_red f g x =>
      refine ⟨?_, ?_⟩
      · rw [sc_countS_C f g x]; exact h0
      · simp only [SCTerm.leafCount]; omega
  | @appL a a' b h' ih =>
      simp only [SCTerm.countS] at h0
      have ha : a.countS = 0 := by omega
      obtain ⟨hc, hl⟩ := ih ha
      refine ⟨by simp only [SCTerm.countS]; omega, ?_⟩
      simp only [SCTerm.leafCount]; omega
  | @appR a b b' h' ih =>
      simp only [SCTerm.countS] at h0
      have hb : b.countS = 0 := by omega
      obtain ⟨hc, hl⟩ := ih hb
      refine ⟨by simp only [SCTerm.countS]; omega, ?_⟩
      simp only [SCTerm.leafCount]; omega

/-- **S-FREE TERMS STRONGLY NORMALIZE**: erasable (S-free) code cannot compute — it
settles in at most `leafCount` steps. Pure C is permutation, not computation. -/
theorem sc_sfree_SN : ∀ (n : Nat) (t : SCTerm), t.countS = 0 → t.leafCount ≤ n →
    SCSN t := by
  intro n
  induction n with
  | zero =>
      intro t _ hle
      exact absurd hle (by
        have := SCTerm.leafCount_pos t
        omega)
  | succ n ih =>
      intro t h0 hle
      refine Acc.intro _ (fun u hu => ?_)
      obtain ⟨hc, hl⟩ := scStep_sfree h0 hu
      exact ih u hc (by omega)

-- ## Stage 330: THE S-EROSION LIMIT — S-material can only be run off, never dropped.
-- The indirection probe confirmed the complementarity extends: a C-selector routing
-- one entry leaves the non-selected S-heavy entries with their S-count intact — no
-- indirection collects them. The formal capture: S-count drops by at most one per
-- fire (the S-analog of the leaf unit-drop), so erasing `s` S's costs at least `s`
-- fires, and each requires an actual S-redex to fire — S-material erodes only by
-- being executed, never freely discarded.

/-- **THE S-EROSION LIMIT (per step)**: a fire lowers the S-count by at most one. -/
theorem sc_countS_drop : ∀ {t u : SCTerm}, SCStep t u → t.countS ≤ u.countS + 1 := by
  intro t u h
  induction h with
  | S_red f g x =>
      have := sc_countS_S f g x
      omega
  | C_red f g x =>
      have := sc_countS_C f g x
      omega
  | @appL a a' b _ ih =>
      show a.countS + b.countS ≤ (a'.countS + b.countS) + 1
      omega
  | @appR a b b' _ ih =>
      show a.countS + b.countS ≤ (a.countS + b'.countS) + 1
      omega

/-- **THE S-EROSION LIMIT (integrated)**: over `n` fires, at most `n` S's are lost —
erasing S-material requires proportionally many executed fires. -/
theorem sc_countS_erosion : ∀ {n : Nat} {t u : SCTerm}, RS.SC.StepsN n t u →
    t.countS ≤ u.countS + n := by
  intro n t u h
  refine h.rec (motive := fun n a b _ => SCTerm.countS a ≤ SCTerm.countS b + n) ?_ ?_
  · intro a; exact Nat.le_add_right _ _
  · intro m a b c s _ ih
    have h1 := sc_countS_drop s
    omega

-- ## Stage 331: THE BURN COST — clearing S-material is proportional to it.
-- A corollary of the erosion limit, and the vise's quantitative form: reaching any
-- S-free term from `t` costs at least `countS t` executed fires. Since S-free code is
-- SN (Stage 329), "collecting" S-garbage is never free and never faster than running
-- its S's off one at a time.

/-- **THE BURN COST**: reaching an S-free term takes at least `countS t` fires. -/
theorem sc_burn_cost {n : Nat} {t u : SCTerm} (h : RS.SC.StepsN n t u)
    (hu : u.countS = 0) : t.countS ≤ n := by
  have := sc_countS_erosion h
  omega

-- ## Stage 334: BOUNDED-ORBIT DECIDABILITY — the first storm slice of L1.
-- A genuine decidable class beyond the SN bulk and the forced corridors: terms whose
-- ENTIRE ORBIT stays within a size cap. Such a term may branch freely and cycle
-- forever (a real storm, not normalizing, not forced) — yet if it never outgrows a
-- bound, its reachable set is finite and reachability from it is decidable. This is
-- L1's engine-plus-bounded-transient in its degenerate case (the whole orbit is the
-- bounded transient), and the first concrete storm-class decidability result.

/-- A reduction whose every state is reachable-and-bounded is a bounded path. -/
theorem scSteps_toStepsLe {c : Nat} {t u : SCTerm}
    (hb : ∀ w, RS.SC.Steps t w → w.leafCount ≤ c)
    (h : RS.SC.Steps t u) : RS.StepsLe RS.SC SCTerm.leafCount c t u := by
  refine (h.rec (motive := fun (x y : SCTerm) _ =>
    RS.SC.Steps t x → RS.StepsLe RS.SC SCTerm.leafCount c x y) ?_ ?_) (@RS.Steps.refl RS.SC t)
  · intro x hx
    exact RS.StepsLe.refl x (hb x hx)
  · intro x y d s _ ih hx
    refine RS.StepsLe.tail s (hb x hx) (ih ?_)
    exact RS.Steps.trans hx (RS.Steps.tail s (@RS.Steps.refl RS.SC y))

/-- **BOUNDED-ORBIT DECIDABILITY**: if `t`'s whole orbit stays within a size cap,
reachability from `t` is decidable — a storm may branch and cycle forever, but if it
never outgrows a bound its reachable set is finite. -/
def sc_bounded_orbit_decide {c : Nat} {t : SCTerm} (hc : t.leafCount ≤ c)
    (hb : ∀ w, RS.SC.Steps t w → w.leafCount ≤ c) :
    ∀ u, Decidable (RS.SC.Steps t u) := by
  intro u
  have hd : Decidable (RS.StepsLe RS.SC SCTerm.leafCount c t u) :=
    scStepsLe_decidable c t u hc
  refine decidable_of_iff (RS.StepsLe RS.SC SCTerm.leafCount c t u)
    ⟨RS.StepsLe.toSteps, fun h => scSteps_toStepsLe hb h⟩

-- ## Stage 335: THE EVENTUALLY-CORRIDOR THEOREM — forced prefix into a decider.
-- The champion anchor (Stage 274) hard-coded scChamp170's prefix and the swapmill
-- family. Here it is general: a term forced along a finite chain to an EXIT state `s`
-- has reachable set = {prefix states} ∪ reach(s), so if `s` has decidable
-- reachability, so does the original term. This lifts the proved bracket one layer:
-- SN ⊂ bounded-orbit ⊂ forced-prefix-into-decidable.

/-- A forced state's reducts stay put or pass through the unique successor. -/
theorem scSteps_forced_head {t v u : SCTerm} (hf : scSucc t = [v])
    (h : RS.SC.Steps t u) : u = t ∨ RS.SC.Steps v u := by
  rcases scSteps_head_cases h with rfl | ⟨w, s, rest⟩
  · exact .inl rfl
  · have hm := scSucc_complete s
    rw [hf] at hm
    have hwv : w = v := by simpa using hm
    exact .inr (hwv ▸ rest)

/-- **THE FORCED-PREFIX REACH CHARACTERIZATION**: along a forced chain to exit `s`,
reachability splits into on-the-prefix or reachable-from-`s`. -/
theorem sc_forced_prefix_reach : ∀ (l : List SCTerm) (t u : SCTerm),
    SCForced t l → (RS.SC.Steps t u ↔ (u ∈ t :: l ∨ RS.SC.Steps (l.getLastD t) u)) := by
  intro l
  induction l with
  | nil =>
      intro t u _
      constructor
      · intro h; exact .inr h
      · rintro (hu | h)
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact @RS.Steps.refl RS.SC u
          · exact absurd hu' List.not_mem_nil
        · exact h
  | cons v rest ih =>
      intro t u hf
      have hfv : scSucc t = [v] := hf.1
      have hrest : SCForced v rest := hf.2
      rw [List.getLastD_cons]
      constructor
      · intro h
        rcases scSteps_forced_head hfv h with rfl | hv
        · exact .inl List.mem_cons_self
        · rcases (ih v u hrest).mp hv with hmem | hlast
          · exact .inl (List.mem_cons_of_mem t hmem)
          · exact .inr hlast
      · rintro (hu | hlast)
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact @RS.Steps.refl RS.SC u
          · exact RS.Steps.tail (scSucc_sound (by rw [hfv]; exact List.mem_cons_self))
              ((ih v u hrest).mpr (.inl hu'))
        · exact RS.Steps.tail (scSucc_sound (by rw [hfv]; exact List.mem_cons_self))
            ((ih v u hrest).mpr (.inr hlast))

/-- Explicit decidable membership for `SCTerm` lists (sidesteps Carrier/SCTerm
instance mismatch). -/
def scMemDec : (u : SCTerm) → (l : List SCTerm) → Decidable (u ∈ l)
  | _, [] => isFalse (by simp)
  | u, v :: rest =>
      match (inferInstanceAs (DecidableEq SCTerm)) u v with
      | isTrue h => isTrue (by rw [h]; exact List.mem_cons_self)
      | isFalse hne =>
          match scMemDec u rest with
          | isTrue h => isTrue (List.mem_cons_of_mem v h)
          | isFalse hn => isFalse (by
              intro hm
              rcases List.mem_cons.mp hm with rfl | h'
              · exact hne rfl
              · exact hn h')

/-- **EVENTUALLY-CORRIDOR DECIDABILITY**: a term forced along a finite chain to an
exit whose reachability is decidable, has decidable reachability. -/
def sc_forced_prefix_decide (l : List SCTerm) (t : SCTerm) (hf : SCForced t l)
    (dexit : ∀ u, Decidable (RS.SC.Steps (l.getLastD t) u)) :
    ∀ u, Decidable (RS.SC.Steps t u) := by
  intro u
  letI : Decidable (RS.SC.Steps (l.getLastD t) u) := dexit u
  letI : Decidable (u ∈ t :: l) := scMemDec u (t :: l)
  exact decidable_of_iff (u ∈ t :: l ∨ RS.SC.Steps (l.getLastD t) u)
    (sc_forced_prefix_reach l t u hf).symm

-- ## Stage 339: NON-REACHABILITY CERTIFICATES — the co-semidecider's provable core.
-- Ideonomy (Stage 338) reframed decidability as the existence of computable
-- separation certificates. The first clean ones: S-free-ness and C-free-ness are
-- preserved along reduction, so a source lacking an atom can never reach a target
-- containing it. These are the provable half of the two-sided decider (search
-- certifies reachability; these certify non-reachability), and the first instances
-- of the certificate algebra whose completeness is the open L1.

/-- S-freeness is preserved along reductions. -/
theorem scSteps_sfree_pres {t u : SCTerm} (h0 : t.countS = 0)
    (h : RS.SC.Steps t u) : u.countS = 0 := by
  refine h.rec (motive := fun (a b : SCTerm) _ => a.countS = 0 → b.countS = 0)
    ?_ ?_ h0
  · intro a ha; exact ha
  · intro a b c s _ ih ha
    exact ih (scStep_sfree ha s).1

/-- **S-CERTIFICATE**: an S-free source cannot reach an S-bearing target. -/
theorem sc_sfree_not_reach {t u : SCTerm} (ht : t.countS = 0) (hu : 0 < u.countS) :
    ¬ RS.SC.Steps t u :=
  fun h => by have := scSteps_sfree_pres ht h; omega

/-- A step out of a C-free term is C-free. -/
theorem scStep_cfree : ∀ {t u : SCTerm}, t.countC = 0 → SCStep t u → u.countC = 0 := by
  intro t u h0 hstep
  induction hstep with
  | S_red f g x =>
      simp only [SCTerm.countC] at h0 ⊢
      omega
  | C_red f g x =>
      exact absurd h0 (by simp only [SCTerm.countC]; omega)
  | @appL a a' b _ ih =>
      simp only [SCTerm.countC] at h0 ⊢
      have : a.countC = 0 := by omega
      have hb : b.countC = 0 := by omega
      rw [ih this]; omega
  | @appR a b b' _ ih =>
      simp only [SCTerm.countC] at h0 ⊢
      have ha : a.countC = 0 := by omega
      have : b.countC = 0 := by omega
      rw [ih this]; omega

/-- C-freeness is preserved along reductions. -/
theorem scSteps_cfree_pres {t u : SCTerm} (h0 : t.countC = 0)
    (h : RS.SC.Steps t u) : u.countC = 0 := by
  refine h.rec (motive := fun (a b : SCTerm) _ => a.countC = 0 → b.countC = 0)
    ?_ ?_ h0
  · intro a ha; exact ha
  · intro a b c s _ ih ha
    exact ih (scStep_cfree ha s)

/-- **C-CERTIFICATE**: a C-free source cannot reach a C-bearing target. -/
theorem sc_cfree_not_reach {t u : SCTerm} (ht : t.countC = 0) (hu : 0 < u.countC) :
    ¬ RS.SC.Steps t u :=
  fun h => by have := scSteps_cfree_pres ht h; omega

-- ## Stage 347: THE UNBOUNDED-JUMP OBSTRUCTION — why the convergence bound is global.
-- Attempting the convergence bound (the open core): the natural strategies are a
-- size-based transient bound (refuted empirically — variable transients) and an
-- inductive affine band invariant `countS ≤ a·leaf + b` (refuted on paper: an S-fire
-- adds countS(x)−1, needing countS(x) ≤ a|x|−a+1, false for S-heavy x). The common
-- cause, pinned here: a SINGLE S-fire can raise the S-count by an UNBOUNDED amount
-- (it duplicates an arbitrary argument). So no per-step (local/inductive) invariant
-- can confine the reachable band — the band's boundedness is a GLOBAL/emergent
-- property, which is precisely why the convergence bound resists a local proof.

/-- An S-stack of `k` copies: S-count exactly `k`. -/
def scSStack : Nat → SCTerm
  | 0 => .C
  | k + 1 => .app .S (scSStack k)

theorem scSStack_countS : ∀ k, (scSStack k).countS = k
  | 0 => rfl
  | k + 1 => by
      have h1 : SCTerm.countS .S = 1 := rfl
      show SCTerm.countS .S + (scSStack k).countS = k + 1
      rw [scSStack_countS k, h1]
      omega

/-- **THE UNBOUNDED-JUMP OBSTRUCTION**: for every bound `B`, a single fire raises the
S-count by at least `B`. Hence no locally-bounded (inductive) invariant confines the
reachable feature-band; the convergence bound must be global. -/
theorem sc_countS_jump_unbounded (B : Nat) :
    ∃ t u : SCTerm, SCStep t u ∧ t.countS + B ≤ u.countS := by
  refine ⟨.app (.app (.app .S .C) .C) (scSStack (B + 1)),
    .app (.app .C (scSStack (B + 1))) (.app .C (scSStack (B + 1))),
    SCStep.S_red .C .C (scSStack (B + 1)), ?_⟩
  show ((1 + 0) + 0) + (scSStack (B + 1)).countS + B
    ≤ (0 + (scSStack (B + 1)).countS) + (0 + (scSStack (B + 1)).countS)
  rw [scSStack_countS]
  omega

-- ## Stage 361: CLEAN COUNTERS, PINNED — and the second counter rides along.
-- Stage 360's simulator-level counter gadgets, now theorems, UNIFORM in the counter
-- value k (the tower is an opaque subterm in every fire): increment in two fires, peel
-- in seven, collect-to-zero by induction. The composition fact the two-counter probe
-- turned up is pinned too: the `D D` driver operates on the HEAD counter and any term
-- to its right RIDES ALONG untouched (`sc_tower_ride`), so counting A down to zero and
-- then dispatching on B is a pinned sequential program (`sc_countdown_dispatch`) — but
-- the dispatch is a one-shot: it decrements B once and halts in a normal form. Sequential
-- composition is free; a LOOP that returns to A is what {S,C} has not given up.

/-- The tower base (Stage 360's zero-test dispatcher): `C (C C C) (C C C)`. -/
def scTowerBase : SCTerm := .app (.app .C (.app (.app .C .C) .C)) (.app (.app .C .C) .C)

/-- The tower numeral `N_k = (C C)^k base`. -/
def scTower : Nat → SCTerm
  | 0 => scTowerBase
  | k + 1 => .app (.app .C .C) (scTower k)

/-- The increment gadget `C (C C) C`. -/
def scIncG : SCTerm := .app (.app .C (.app .C .C)) .C

#guard scSucc scTowerBase = []
#guard (scTower 3).leafCount = 13

/-- **Increment**: `C (C C) C · N_k ⟶² N_{k+1}`, for every k. A pre-made `C C` is
permuted into head position; nothing is copied. -/
theorem sc_tower_inc (k : Nat) :
    RS.SC.StepsN 2 (.app scIncG (scTower k)) (scTower (k + 1)) :=
  RS.StepsN.tail (SCStep.C_red (.app .C .C) .C (scTower k))
  (RS.StepsN.tail (SCStep.C_red .C (scTower k) .C)
  (RS.StepsN.refl _))

/-- **Peel**: `N_{k+1} D D ⟶⁷ N_k D D`, for every k — the `D D` driver strips one layer
and regenerates itself. -/
theorem sc_tower_peel (k : Nat) :
    RS.SC.StepsN 7 (.app (.app (scTower (k + 1)) scDup) scDup)
      (.app (.app (scTower k) scDup) scDup) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scTower k) scDup))
  (RS.StepsN.tail (SCStep.C_red scDup (scTower k) scDup)
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) scDup))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C scDup (.app (.app .C .C) scDup)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) scDup) scDup (scTower k))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C scDup (scTower k)))
  (RS.StepsN.tail (SCStep.C_red (scTower k) scDup scDup)
  (RS.StepsN.refl _)))))))

/-- **Ride-along**: the peel is a head operation; any `w` to the right is untouched. -/
theorem sc_tower_ride (k : Nat) (w : SCTerm) :
    RS.SC.StepsN 7 (.app (.app (.app (scTower (k + 1)) scDup) scDup) w)
      (.app (.app (.app (scTower k) scDup) scDup) w) :=
  scStepsN_appL w (sc_tower_peel k)

/-- The driver at zero burns itself out: `base D D ⟶¹⁶ base`, forced. -/
def scZeroBurn : SCTerm := .app (.app scTowerBase scDup) scDup
#guard (scForcedMarch scZeroBurn 16).length = 16
#guard (scForcedMarch scZeroBurn 16).getLastD scZeroBurn = scTowerBase

theorem sc_zero_burn : RS.SC.Steps scZeroBurn scTowerBase :=
  scChained_steps (scForcedMarch scZeroBurn 16) scZeroBurn scTowerBase
    (scForced_chained _ _ (scForcedMarch_forced 16 scZeroBurn)) (by decide)

/-- **Collect**: `N_k D D ⟶* N_0` for every k — a tower of any height burns down to the
ZERO numeral itself (k-independent residue; the counter is reset, not leaked). -/
theorem sc_tower_collect : ∀ k, RS.SC.Steps (.app (.app (scTower k) scDup) scDup) scTowerBase
  | 0 => sc_zero_burn
  | k + 1 => RS.Steps.trans (RS.StepsN.toSteps (sc_tower_peel k)) (sc_tower_collect k)

/-- **Countdown with a passenger**: `N_a D D w ⟶* base w` for every a and every w. -/
theorem sc_countdown (a : Nat) (w : SCTerm) :
    RS.SC.Steps (.app (.app (.app (scTower a) scDup) scDup) w) (.app scTowerBase w) :=
  scSteps_congApp (sc_tower_collect a) (@RS.Steps.refl RS.SC w)

/-- **Dispatch**: the zero counter hands control to its argument: `base w ⟶³ w (C C C) C`. -/
theorem sc_zero_dispatch (w : SCTerm) :
    RS.SC.StepsN 3 (.app scTowerBase w)
      (.app (.app w (.app (.app .C .C) .C)) .C) :=
  RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) .C) (.app (.app .C .C) .C) w)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C .C w))
  (RS.StepsN.tail (SCStep.C_red w .C (.app (.app .C .C) .C))
  (RS.StepsN.refl _)))

/-- **Dispatch on a nonzero counter**: `base (C C u) ⟶⁷ C u C` — the passenger is
DECREMENTED once and parked as the middle argument of an inert `C _ _`. -/
theorem sc_zero_dispatch_nonzero (u : SCTerm) :
    RS.SC.StepsN 7 (.app scTowerBase (.app (.app .C .C) u)) (.app (.app .C u) .C) :=
  RS.StepsN.trans (sc_zero_dispatch (.app (.app .C .C) u))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C u (.app (.app .C .C) .C)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) .C) u .C)
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C .C .C))
  (RS.StepsN.tail (SCStep.C_red .C .C u)
  (RS.StepsN.refl _)))))

/-- **The pinned two-counter program**: count A down to zero, then decrement B once and
halt: `N_a D D N_{b+1} ⟶* C N_b C`, a normal form for every a, b. Sequential composition of
two counters under the forced schedule is FREE; what it lacks is a return to A. -/
theorem sc_countdown_dispatch (a b : Nat) :
    RS.SC.Steps (.app (.app (.app (scTower a) scDup) scDup) (scTower (b + 1)))
      (.app (.app .C (scTower b)) .C) :=
  RS.Steps.trans (sc_countdown a (scTower (b + 1)))
    (RS.StepsN.toSteps (sc_zero_dispatch_nonzero (scTower b)))

#guard scSucc (.app (.app .C (scTower 2)) .C) = []


-- ## Stage 362: THE MINTING FIRE — an S-fire CAN deliver `C C` onto a tower as an inert member.
-- Stage 361 asked whether a minted `C C` can reach a tower head in a position the leftmost
-- schedule will not fire. It can: `D u = S (C C) (C C) u ⟶² C (C C u) u`. The second copy of
-- `C C` lands on `u` as the S-fire's `g x`, an ARGUMENT, and the head copy fires once as a
-- permuter to park the result inside an inert `C _ _`. On a tower this is `D N_k ⟶² C N_{k+1} N_k`:
-- the increment EXISTS as a member — at the price of a copy of the old counter beside it,
-- in a normal form with no driver left. Minting is not the obstruction; disposing of the
-- copy and returning control is (the loop detector census, `probes/stage362_loop_detector.lean`).

/-- **The minting fire**: `D u ⟶² C (C C u) u`, for every u. -/
theorem sc_dup_mint (u : SCTerm) :
    RS.SC.StepsN 2 (.app scDup u) (.app (.app .C (.app (.app .C .C) u)) u) :=
  RS.StepsN.tail (SCStep.S_red (.app .C .C) (.app .C .C) u)
  (RS.StepsN.tail (SCStep.C_red .C u (.app (.app .C .C) u))
  (RS.StepsN.refl _))

/-- On a tower: `D N_k ⟶² C N_{k+1} N_k` — the incremented counter as an inert member, with a
copy of the old one beside it. -/
theorem sc_tower_mint (k : Nat) :
    RS.SC.StepsN 2 (.app scDup (scTower k)) (.app (.app .C (scTower (k + 1))) (scTower k)) :=
  sc_dup_mint (scTower k)

-- The result is a normal form: minting without a driver is a dead end.
#guard scSucc (.app (.app .C (scTower 3)) (scTower 2)) = []

-- ## Stage 363: THE PREFAB LAW — the kernel of the layer law (C23), pinned.
-- Counters are towers `(C C)^k base`; a LAYER is a `C C` sitting on a tower. Where can a
-- layer come from? Count the `C C` nodes (`scCCs`) and the layers (`scLayers`) in a term and
-- track every fire: C-fires never create a `C C` (K1) and create at most one layer, only by
-- spending a FREE `C C` — a prefab — that was already there (K3); S-fires create `C C`s only
-- as copies of the duplicated argument, plus at most two assembled from bare `C`s when the
-- argument is `C` itself (K2). So every layer a machine ever puts on a counter traces back
-- to a `C C` copied by an S-fire. The loop detector (Stage 362) found no loop that nets a
-- layer; the missing half of C23 is that the copy an S-fire makes to mint a layer must be
-- burned again inside any exact-context loop, and burning costs its height.

/-- Occurrences of the node `C C` anywhere in a term. -/
def scCCs : SCTerm → Nat
  | .app f x => scCCs f + scCCs x + (if f = .C ∧ x = .C then 1 else 0)
  | _ => 0

/-- `(C C)^k b`, as a decidable predicate. -/
def scIsTower (b : SCTerm) : SCTerm → Bool
  | .app (.app .C .C) w => scIsTower b w
  | t => decide (t = b)

/-- Layers: nodes `(C C) w` with `w` a tower over `b`. Nested, so a tower of height k
contributes k. -/
def scLayers (b : SCTerm) : SCTerm → Nat
  | .app f x => scLayers b f + scLayers b x + (if f = .app .C .C ∧ scIsTower b x then 1 else 0)
  | _ => 0

#guard scCCs scDup = 2
#guard scLayers scTowerBase (scTower 3) = 3
#guard scLayers scTowerBase (.app (.app .C (scTower 2)) (scTower 1)) = 3
#guard scCCs (scTower 3) = 5   -- three layers, plus the two `C C` nodes inside the base

/-- Steps produce applications. -/
theorem scStep_result_app {t u : SCTerm} (h : SCStep t u) : ∃ a b, u = .app a b := by
  cases h with
  | S_red f g x => exact ⟨_, _, rfl⟩
  | C_red x y z => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

theorem scStep_result_ne_C {t u : SCTerm} (h : SCStep t u) : u ≠ .C := by
  obtain ⟨a, b, rfl⟩ := scStep_result_app h
  exact SCTerm.noConfusion

/-- Steps never produce the bare node `C C`. -/
theorem scStep_result_ne_CC {t u : SCTerm} (h : SCStep t u) : u ≠ .app .C .C := by
  cases h with
  | S_red f g x => intro e; cases e
  | C_red x y z => intro e; cases e
  | appL s => intro e; cases e; exact scStep_result_ne_C s rfl
  | appR s => intro e; cases e; exact scStep_result_ne_C s rfl

theorem scStep_source_ne_C {t u : SCTerm} (h : SCStep t u) : t ≠ .C := by
  intro e; subst e; cases h

theorem scStep_source_ne_CC {t u : SCTerm} (h : SCStep t u) : t ≠ .app .C .C := by
  intro e; subst e
  cases h with
  | appL s => exact scStep_source_ne_C s rfl
  | appR s => exact scStep_source_ne_C s rfl

/-- A tower whose head is not `C C` is the base itself. -/
theorem scIsTower_app_ne {b f w : SCTerm} (hf : f ≠ .app .C .C)
    (hx : scIsTower b (.app f w) = true) : SCTerm.app f w = b := by
  match f, hf, hx with
  | .S, _, hx => exact of_decide_eq_true hx
  | .C, _, hx => exact of_decide_eq_true hx
  | .app .S _, _, hx => exact of_decide_eq_true hx
  | .app .C .S, _, hx => exact of_decide_eq_true hx
  | .app .C .C, h, _ => exact absurd rfl h
  | .app .C (.app _ _), _, hx => exact of_decide_eq_true hx
  | .app (.app _ _) _, _, hx => exact of_decide_eq_true hx

/-- Towers over a normal base are normal: no step leaves one. -/
theorem scIsTower_no_step (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) :
    ∀ {x u : SCTerm}, scIsTower b x = true → SCStep x u → False := by
  intro x
  induction x with
  | S => intro u hx hs; cases hs
  | C => intro u hx hs; cases hs
  | app f w ihf ihw =>
      intro u hx hs
      by_cases hf : f = .app .C .C
      · subst hf
        have hw : scIsTower b w = true := hx
        cases hs with
        | appL s => exact scStep_source_ne_CC s rfl
        | appR s => exact ihw hw s
      · exact hb u ((scIsTower_app_ne hf hx) ▸ hs)

/-- The C-fire embeds into the step relation. -/
theorem scStepC_toStep {t u : SCTerm} (h : SCStepC t u) : SCStep t u := by
  induction h with
  | C_red x y z => exact SCStep.C_red x y z
  | appL _ ih => exact SCStep.appL ih
  | appR _ ih => exact SCStep.appR ih

/-- **K1 — C-fires never create a `C C`.** -/
theorem scStepC_CCs {t u : SCTerm} (h : SCStepC t u) : scCCs u ≤ scCCs t := by
  induction h with
  | C_red x y z =>
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appL s ih =>
      have h1 := scStep_source_ne_C (scStepC_toStep s)
      have h2 := scStep_result_ne_C (scStepC_toStep s)
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appR s ih =>
      have h1 := scStep_source_ne_C (scStepC_toStep s)
      have h2 := scStep_result_ne_C (scStepC_toStep s)
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega

/-- **K3 — C-fires create layers only by spending free prefabs**: the free count
`scCCs − scLayers` never rises (stated without subtraction). -/
theorem scStepC_free (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) {t u : SCTerm} (h : SCStepC t u) :
    scCCs u + scLayers b t ≤ scCCs t + scLayers b u := by
  induction h with
  | C_red x y z =>
      simp only [scCCs, scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appL s ih =>
      have h1 := scStep_source_ne_C (scStepC_toStep s)
      have h2 := scStep_result_ne_C (scStepC_toStep s)
      have h3 := scStep_source_ne_CC (scStepC_toStep s)
      have h4 := scStep_result_ne_CC (scStepC_toStep s)
      simp only [scCCs, scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appR s ih =>
      have h1 := scStep_source_ne_C (scStepC_toStep s)
      have h2 := scStep_result_ne_C (scStepC_toStep s)
      have h5 : ¬ scIsTower b _ = true := fun hx => scIsTower_no_step b hb hx (scStepC_toStep s)
      simp only [scCCs, scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega

/-- S-fires at any depth, indexed by the duplicated argument. -/
inductive SCStepS (x : SCTerm) : SCTerm → SCTerm → Prop
  | S_red (f g : SCTerm) :
      SCStepS x (.app (.app (.app .S f) g) x) (.app (.app f x) (.app g x))
  | appL {t t' u : SCTerm} : SCStepS x t t' → SCStepS x (.app t u) (.app t' u)
  | appR {t u u' : SCTerm} : SCStepS x u u' → SCStepS x (.app t u) (.app t u')

theorem scStepS_toStep {x t u : SCTerm} (h : SCStepS x t u) : SCStep t u := by
  induction h with
  | S_red f g => exact SCStep.S_red f g x
  | appL _ ih => exact SCStep.appL ih
  | appR _ ih => exact SCStep.appR ih

/-- Every step is a C-fire or an S-fire on some argument. -/
theorem scStep_split {t u : SCTerm} (h : SCStep t u) : SCStepC t u ∨ ∃ x, SCStepS x t u := by
  induction h with
  | S_red f g x => exact Or.inr ⟨x, SCStepS.S_red f g⟩
  | C_red x y z => exact Or.inl (SCStepC.C_red x y z)
  | appL _ ih =>
      rcases ih with h | ⟨x, h⟩
      · exact Or.inl (SCStepC.appL h)
      · exact Or.inr ⟨x, SCStepS.appL h⟩
  | appR _ ih =>
      rcases ih with h | ⟨x, h⟩
      · exact Or.inl (SCStepC.appR h)
      · exact Or.inr ⟨x, SCStepS.appR h⟩

/-- **K2 — S-fires create `C C`s only by copying the duplicated argument** (plus at most
two assembled from bare `C`s when that argument is `C` itself). -/
theorem scStepS_CCs {x t u : SCTerm} (h : SCStepS x t u) :
    scCCs u ≤ scCCs t + scCCs x + (if x = .C then 2 else 0) := by
  induction h with
  | S_red f g =>
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appL s ih =>
      have h1 := scStep_source_ne_C (scStepS_toStep s)
      have h2 := scStep_result_ne_C (scStepS_toStep s)
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appR s ih =>
      have h1 := scStep_source_ne_C (scStepS_toStep s)
      have h2 := scStep_result_ne_C (scStepS_toStep s)
      simp only [scCCs]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega

/-- **THE PREFAB LAW, assembled**: along any step, a rise in the `C C` count is an S-fire, and
bounded by the copied argument. -/
theorem sc_prefab_law {t u : SCTerm} (h : SCStep t u) (hup : scCCs t < scCCs u) :
    ∃ x, SCStepS x t u ∧ scCCs u ≤ scCCs t + scCCs x + (if x = .C then 2 else 0) := by
  rcases scStep_split h with hc | ⟨x, hs⟩
  · exact absurd (scStepC_CCs hc) (Nat.not_le.mpr hup)
  · exact ⟨x, hs, scStepS_CCs hs⟩

theorem scTowerBase_no_step : ∀ v, ¬ SCStep scTowerBase v := by
  intro v h
  have := scSucc_complete h
  simp [scSucc, scSuccRoot, scTowerBase] at this

-- ## Stage 364: THE COPY-FREE INCREMENT — a layer landed by C-fires alone, no copy of the counter.
-- Stage 362's minting fire copies the counter (`sc_dup_mint`). It need not: the prefab
-- `C (C (C C))` with a spare `C` lands a layer on a MIDDLE argument in three C-fires,
-- `C (C (C C)) u C ⟶³ C C u`, consuming one free `C C` (K3) and three bare `C`s, copying
-- nothing. So the disposal half of C23 cannot rest on "minting copies the counter": a
-- transfer engine only has to deliver this 5-leaf prefab beside B once per period, and
-- what it must dispose of is the second copy of whatever S-fire supplied the prefab.

/-- The copy-free increment prefab `C (C (C C))`. -/
def scInc2 : SCTerm := .app .C (.app .C (.app .C .C))

/-- **Copy-free increment**: `C (C (C C)) u C ⟶³ C C u`, for every u. -/
theorem sc_inc2 (u : SCTerm) :
    RS.SC.StepsN 3 (.app (.app scInc2 u) .C) (.app (.app .C .C) u) :=
  RS.StepsN.tail (SCStep.C_red (.app .C (.app .C .C)) u .C)
  (RS.StepsN.tail (SCStep.C_red (.app .C .C) .C u)
  (RS.StepsN.tail (SCStep.C_red .C u .C)
  (RS.StepsN.refl _)))

/-- On a tower: `C (C (C C)) N_k C ⟶³ N_{k+1}`. -/
theorem sc_tower_inc2 (k : Nat) :
    RS.SC.StepsN 3 (.app (.app scInc2 (scTower k)) .C) (scTower (k + 1)) :=
  sc_inc2 (scTower k)

-- With anything after it the landed layer is undone: `C (C (C C)) u C w ⟶⁴ C w u`.
theorem sc_inc2_undone (u w : SCTerm) :
    RS.SC.StepsN 4 (.app (.app (.app scInc2 u) .C) w) (.app (.app .C w) u) :=
  RS.StepsN.trans (scStepsN_appL w (sc_inc2 u))
    (RS.StepsN.tail (SCStep.C_red .C u w) (RS.StepsN.refl _))

-- ## Stage 367: THE EATERS — dead junk launders.
-- C24 (Stage 366) says no engine's junk block has an eater. The eatable-junk catalog
-- (`probes/stage367a_eatable_junk.lean`) shows what DOES have one: bare atoms and the bare
-- `C C` block. An eater `E` with `E J ⟶* E` clears any number of trailing blocks by
-- congruence (`sc_eater_clears`). So the laundering question is about the SHAPE of the junk:
-- a seed (the mill's C-parked core) has no small eater; an atom does. An engine designed to
-- shed atoms would clear its own history.

/-- **Eating a `C`**: `C C x C ⟶ C C x`, for every x. -/
theorem sc_eat_C (x : SCTerm) : RS.SC.StepsN 1 (.app (.app (.app .C .C) x) .C) (.app (.app .C .C) x) :=
  RS.StepsN.tail (SCStep.C_red .C x .C) (RS.StepsN.refl _)

/-- The S-eater `C (S (C C)) (C C)`. -/
def scEatS : SCTerm := .app (.app .C (.app .S (.app .C .C))) (.app .C .C)

/-- **Eating an `S`**: `scEatS S ⟶³ scEatS`. -/
theorem sc_eat_S : RS.SC.StepsN 3 (.app scEatS .S) scEatS :=
  RS.StepsN.tail (SCStep.C_red (.app .S (.app .C .C)) (.app .C .C) .S)
  (RS.StepsN.tail (SCStep.S_red (.app .C .C) .S (.app .C .C))
  (RS.StepsN.tail (SCStep.C_red .C (.app .C .C) (.app .S (.app .C .C)))
  (RS.StepsN.refl _)))

/-- The `C C`-eater `C (C C) (C C)`. -/
def scEatCC : SCTerm := .app (.app .C (.app .C .C)) (.app .C .C)

/-- **Eating a `C C` block**: `scEatCC (C C) ⟶² scEatCC`. -/
theorem sc_eat_CC : RS.SC.StepsN 2 (.app scEatCC (.app .C .C)) scEatCC :=
  RS.StepsN.tail (SCStep.C_red (.app .C .C) (.app .C .C) (.app .C .C))
  (RS.StepsN.tail (SCStep.C_red .C (.app .C .C) (.app .C .C))
  (RS.StepsN.refl _))

/-- **Eaters clear histories**: if `E J ⟶* E` then `E J^k ⟶* E` for every k. -/
theorem sc_eater_clears (E J : SCTerm) (h : RS.SC.Steps (.app E J) E) :
    ∀ k, RS.SC.Steps (scAppList E (List.replicate k J)) E
  | 0 => @RS.Steps.refl RS.SC E
  | k + 1 => by
      have h1 : RS.SC.Steps (scAppList (.app E J) (List.replicate k J))
          (scAppList E (List.replicate k J)) := scSteps_appList _ h
      have h2 : scAppList E (List.replicate (k + 1) J) = scAppList (.app E J) (List.replicate k J) := by
        simp [List.replicate_succ, scAppList]
      rw [h2]
      exact RS.Steps.trans h1 (sc_eater_clears E J h k)

/-- A trail of `k` bare `S` atoms is cleared: `scEatS S^k ⟶* scEatS`. -/
theorem sc_S_trail_clears (k : Nat) : RS.SC.Steps (scAppList scEatS (List.replicate k .S)) scEatS :=
  sc_eater_clears scEatS .S (RS.StepsN.toSteps sc_eat_S) k


/-- **The base eats the driver**: `base D ⟶⁸ base`, forced — the zero-burn of Stage 361 is two eats. -/
def scBaseEatsD : SCTerm := .app scTowerBase scDup
#guard (scForcedMarch scBaseEatsD 8).length = 8
#guard (scForcedMarch scBaseEatsD 8).getLastD scBaseEatsD = scTowerBase
theorem sc_eat_D : RS.SC.Steps (.app scTowerBase scDup) scTowerBase :=
  scChained_steps (scForcedMarch scBaseEatsD 8) scBaseEatsD scTowerBase
    (scForced_chained _ _ (scForcedMarch_forced 8 scBaseEatsD)) (by decide)

/-- Hence a trail of k drivers is cleared by the zero counter: `base D^k ⟶* base`. -/
theorem sc_D_trail_clears (k : Nat) : RS.SC.Steps (scAppList scTowerBase (List.replicate k scDup)) scTowerBase :=
  sc_eater_clears scTowerBase scDup sc_eat_D k

-- ## Stage 368: THE COPY BUDGET — every fire consumes one leaf; only S-fires put leaves back.
-- A path is recorded fire by fire: `none` for a C-fire, `some x` for an S-fire that copied `x`.
-- Two identities then hold exactly (`scPath_leaf`, `scPath_countS`), and for a LOOP — a path
-- from a term back to itself — they say: the fires copy exactly as many leaves as there were
-- fires, and the S-fires copy exactly as many S leaves as there were S-fires
-- (`sc_loop_copies_its_fires`, `sc_loop_S_budget`). This is why every self-reproducing driver is
-- D-shaped (one S, copied once per period), and it is the accounting under the junk–growth
-- tradeoff: growth by 2Δ leaves in a fixed context needs Σ|x_i| = n + 2Δ.

/-- A recorded path: one entry per fire, `some x` when an S-fire copied `x`. -/
inductive SCPath : SCTerm → SCTerm → List (Option SCTerm) → Prop
  | nil (t : SCTerm) : SCPath t t []
  | consC {t v u : SCTerm} {l : List (Option SCTerm)} :
      SCStepC t v → SCPath v u l → SCPath t u (none :: l)
  | consS {t v u x : SCTerm} {l : List (Option SCTerm)} :
      SCStepS x t v → SCPath v u l → SCPath t u (some x :: l)

/-- Leaves copied along a recorded path. -/
def scCopied (f : SCTerm → Nat) : List (Option SCTerm) → Nat
  | [] => 0
  | none :: l => scCopied f l
  | some x :: l => f x + scCopied f l

/-- Number of S-fires along a recorded path. -/
def scSFires : List (Option SCTerm) → Nat
  | [] => 0
  | none :: l => scSFires l
  | some _ :: l => scSFires l + 1

/-- A C-fire consumes exactly one leaf. -/
theorem scStepC_leaf {t u : SCTerm} (h : SCStepC t u) : u.leafCount + 1 = t.leafCount := by
  induction h with
  | C_red x y z => simp only [SCTerm.leafCount]; omega
  | appL _ ih => simp only [SCTerm.leafCount]; omega
  | appR _ ih => simp only [SCTerm.leafCount]; omega

/-- An S-fire consumes one leaf and copies its argument. -/
theorem scStepS_leaf {x t u : SCTerm} (h : SCStepS x t u) : u.leafCount + 1 = t.leafCount + x.leafCount := by
  induction h with
  | S_red f g => simp only [SCTerm.leafCount]; omega
  | appL _ ih => simp only [SCTerm.leafCount]; omega
  | appR _ ih => simp only [SCTerm.leafCount]; omega

/-- An S-fire consumes one S and copies the S's of its argument. -/
theorem scStepS_countS {x t u : SCTerm} (h : SCStepS x t u) : u.countS + 1 = t.countS + x.countS := by
  induction h with
  | S_red f g => simp only [SCTerm.countS]; omega
  | appL _ ih => simp only [SCTerm.countS]; omega
  | appR _ ih => simp only [SCTerm.countS]; omega

/-- **THE LEAF IDENTITY**: `|u| + (#fires) = |t| + (leaves copied)`. -/
theorem scPath_leaf : ∀ {t u : SCTerm} {l : List (Option SCTerm)}, SCPath t u l →
    u.leafCount + l.length = t.leafCount + scCopied SCTerm.leafCount l := by
  intro t u l h
  induction h with
  | nil t => simp [scCopied]
  | consC s _ ih =>
      have := scStepC_leaf s
      simp only [List.length_cons, scCopied]
      omega
  | consS s _ ih =>
      have := scStepS_leaf s
      simp only [List.length_cons, scCopied]
      omega

/-- **THE S IDENTITY**: `countS u + (#S-fires) = countS t + (S leaves copied)`. -/
theorem scPath_countS : ∀ {t u : SCTerm} {l : List (Option SCTerm)}, SCPath t u l →
    u.countS + scSFires l = t.countS + scCopied SCTerm.countS l := by
  intro t u l h
  induction h with
  | nil t => simp [scSFires, scCopied]
  | consC s _ ih =>
      have := scStepC_countS s
      simp only [scSFires, scCopied]
      omega
  | consS s _ ih =>
      have := scStepS_countS s
      simp only [scSFires, scCopied]
      omega

/-- Every counted path is a recorded path (`scStep_split` names each fire). -/
theorem scPath_of_stepsN : ∀ {n : Nat} {t u : SCTerm}, RS.SC.StepsN n t u →
    ∃ l : List (Option SCTerm), l.length = n ∧ SCPath t u l := by
  intro n t u h
  refine h.rec (motive := fun n a b _ => ∃ l : List (Option SCTerm), l.length = n ∧ SCPath a b l) ?_ ?_
  · intro a; exact ⟨[], rfl, SCPath.nil a⟩
  · intro m a b c s _ ih
    obtain ⟨l, hl, hp⟩ := ih
    rcases scStep_split s with hc | ⟨x, hs⟩
    · exact ⟨none :: l, by simp [hl], SCPath.consC hc hp⟩
    · exact ⟨some x :: l, by simp [hl], SCPath.consS hs hp⟩

/-- **A LOOP COPIES EXACTLY ITS FIRES**: on a path from `t` back to `t`, the copied leaves
number exactly the fires. -/
theorem sc_loop_copies_its_fires {t : SCTerm} {l : List (Option SCTerm)} (h : SCPath t t l) :
    scCopied SCTerm.leafCount l = l.length := by
  have := scPath_leaf h
  omega

/-- **THE S BUDGET OF A LOOP**: the S-fires copy exactly as many S leaves as there are S-fires. -/
theorem sc_loop_S_budget {t : SCTerm} {l : List (Option SCTerm)} (h : SCPath t t l) :
    scCopied SCTerm.countS l = scSFires l := by
  have := scPath_countS h
  omega

/-- **GROWTH COSTS COPIES**: a path that gains `2Δ` leaves copies `n + 2Δ` leaves in `n` fires —
in a fixed context around `(C C)^k` towers, `2Δ` is twice the height gained. -/
theorem sc_growth_costs_copies {t u : SCTerm} {l : List (Option SCTerm)} (h : SCPath t u l)
    (d : Nat) (hu : u.leafCount = t.leafCount + 2 * d) :
    scCopied SCTerm.leafCount l = l.length + 2 * d := by
  have := scPath_leaf h
  omega

/-- Eating costs S-fires: a loop `E J ⟶* E` fires at least `countS J` S's (each S-fire lowers
the S-count by at most one). -/
theorem sc_eating_costs_S_fires {E J : SCTerm} {l : List (Option SCTerm)}
    (h : SCPath (.app E J) E l) : J.countS ≤ scSFires l := by
  have h1 := scPath_countS h
  have h2 : (SCTerm.app E J).countS = E.countS + J.countS := rfl
  omega


-- ## Stage 373: THE PEEL LAW — a layer is lost only when the tower itself acts.
-- The prefab law (Stage 363) said where layers come from: copies of `C C`, landed by a C-fire
-- spending a free prefab. This is the other half: where layers GO. An S-fire never destroys a
-- layer (`scStepS_layers_mono`); a C-fire destroys at most one (`scStepC_layers_drop_le_one`);
-- and when it does, the redex is a PEEL — the tower is the head, `C C N z → C z N`, with `z ≠ C`
-- (`scStepC_peel_of_drop`). A tower in argument position is never
-- touched by a fire except to be permuted or copied whole; it loses a layer only after being
-- made a head and given something other than a `C` (a `C` it simply eats: `sc_eat_C`). This is
-- why no small head eats layers off an argument tower (Stage 372) and why the mill must carry
-- two copies: the only peeler in the calculus is the tower acting on itself.

/-- A PEEL: a C-fire whose redex is an acting tower `C C N z`, `N` a tower over `b`, `z ≠ C`. -/
inductive SCPeel (b : SCTerm) : SCTerm → SCTerm → Prop
  | C_red (N z : SCTerm) (hN : scIsTower b N = true) (hz : z ≠ .C) :
      SCPeel b (.app (.app (.app .C .C) N) z) (.app (.app .C z) N)
  | appL {t t' u : SCTerm} : SCPeel b t t' → SCPeel b (.app t u) (.app t' u)
  | appR {t u u' : SCTerm} : SCPeel b u u' → SCPeel b (.app t u) (.app t u')

/-- **S-fires never destroy a layer.** -/
theorem scStepS_layers_mono (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) {x t u : SCTerm}
    (h : SCStepS x t u) : scLayers b t ≤ scLayers b u := by
  induction h with
  | S_red f g =>
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appL s ih =>
      have h3 := scStep_source_ne_CC (scStepS_toStep s)
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appR s ih =>
      have h5 : ¬ scIsTower b _ = true := fun hx => scIsTower_no_step b hb hx (scStepS_toStep s)
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega

/-- **A C-fire destroys at most one layer.** -/
theorem scStepC_layers_drop_le_one (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) {t u : SCTerm}
    (h : SCStepC t u) : scLayers b t ≤ scLayers b u + 1 := by
  induction h with
  | C_red x y z =>
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appL s ih =>
      have h3 := scStep_source_ne_CC (scStepC_toStep s)
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega
  | appR s ih =>
      have h5 : ¬ scIsTower b _ = true := fun hx => scIsTower_no_step b hb hx (scStepC_toStep s)
      simp only [scLayers]
      simp
      repeat' split
      all_goals (try simp_all)
      all_goals omega

/-- **THE PEEL LAW**: a C-fire that loses a layer is a peel. -/
theorem scStepC_peel_of_drop (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) {t u : SCTerm}
    (h : SCStepC t u) (hd : scLayers b u + 1 = scLayers b t) : SCPeel b t u := by
  induction h with
  | C_red x y z =>
      -- from the arithmetic: x = C, y a tower, z ≠ C
      simp only [scLayers, SCTerm.app.injEq, reduceCtorEq, false_and, if_false, true_and] at hd
      rcases Decidable.em (x = .C) with hx | hx
      · subst hx
        rcases Decidable.em (scIsTower b y = true) with hy | hy
        · rcases Decidable.em (z = .C) with hz | hz
          · exfalso
            subst hz
            simp only [hy, if_true, reduceCtorEq, false_and, if_false, and_self] at hd
            omega
          · exact SCPeel.C_red y z hy hz
        · exfalso
          simp only [hy, and_false, if_false, reduceCtorEq, false_and] at hd
          omega
      · exfalso
        simp only [hx, false_and, if_false] at hd
        omega
  | appL s ih =>
      have h3 := scStep_source_ne_CC (scStepC_toStep s)
      have h4 := scStep_result_ne_CC (scStepC_toStep s)
      have hle := scStepC_layers_drop_le_one b hb s
      apply SCPeel.appL
      apply ih
      simp only [scLayers] at hd
      try simp at hd
      revert hd
      repeat' split
      all_goals (intro hd; first | omega | (simp_all; try omega) | simp_all)
  | appR s ih =>
      have h5 : ¬ scIsTower b _ = true := fun hx => scIsTower_no_step b hb hx (scStepC_toStep s)
      have hle := scStepC_layers_drop_le_one b hb s
      apply SCPeel.appR
      apply ih
      simp only [scLayers] at hd
      try simp at hd
      revert hd
      repeat' split
      all_goals (intro hd; first | omega | (simp_all; try omega) | simp_all)

/-- **Layers are lost only in peels** (any step). -/
theorem sc_layer_lost_is_peel (b : SCTerm) (hb : ∀ v, ¬ SCStep b v) {t u : SCTerm}
    (h : SCStep t u) (hd : scLayers b u < scLayers b t) : SCPeel b t u := by
  rcases scStep_split h with hc | ⟨x, hs⟩
  · have := scStepC_layers_drop_le_one b hb hc
    exact scStepC_peel_of_drop b hb hc (by omega)
  · exact absurd (scStepS_layers_mono b hb hs) (Nat.not_le.mpr hd)


-- ## Stage 374: THE OCCURRENCE LAW, S-half — towers are born by copying; and bases can be assembled.
-- `scTowers t` counts the MAXIMAL tower occurrences over the program's base. An S-fire adds
-- at least the towers inside its copied argument (`scStepS_towers_ge`) and at most two more
-- (`scStepS_towers_le`), the excess only from ASSEMBLING the height-zero tower — the base
-- itself — as `f x` or `g x`. A C-fire can assemble it too: `C C (C C C) (C C C) →
-- C (C C C) (C C C)` (`sc_base_assembled`), just as it can land a prefab layer (K3). Layers
-- cannot be made; bases can, from the parts `C` and `C C C`. The three-law arithmetic for a path is
-- therefore: Δ(layers) = copied layers + landings − peels (Stages 363, 373), and Δ(towers) =
-- copied towers + assemblies − dispatches, with assemblies bounded by the `C C C` parts present.

/-- Maximal tower occurrences over the program's base. -/
def scTowers : SCTerm → Nat
  | .app f x => if scIsTower scTowerBase (.app f x) then 1 else scTowers f + scTowers x
  | t => if scIsTower scTowerBase t then 1 else 0

#guard scTowers (scTower 3) = 1
#guard scTowers (.app (.app .C (scTower 2)) (scTower 1)) = 2
#guard scTowers (.app (.app (scTower 2) scDup) scDup) = 1
#guard scTowers scDup = 0

theorem scTowerBase_ne_CC : scTowerBase ≠ .app .C .C := by decide
theorem scIsTower_CC : scIsTower scTowerBase (.app .C .C) = false := by decide
theorem scIsTower_C : scIsTower scTowerBase .C = false := by decide
theorem scIsTower_S : scIsTower scTowerBase .S = false := by decide

/-- The tower predicate on an application, unfolded to the base's parts. -/
theorem scIsTower_app (f x : SCTerm) :
    scIsTower scTowerBase (.app f x) = true ↔
      (f = .app .C .C ∧ scIsTower scTowerBase x = true) ∨
      (f = .app .C (.app (.app .C .C) .C) ∧ x = .app (.app .C .C) .C) := by
  constructor
  · intro h
    rcases Decidable.em (f = .app .C .C) with hf | hf
    · subst hf; exact Or.inl ⟨rfl, h⟩
    · have := scIsTower_app_ne hf h
      simp only [scTowerBase, SCTerm.app.injEq] at this
      exact Or.inr this
  · intro h
    rcases h with ⟨hf, hx⟩ | ⟨hf, hx⟩
    · subst hf; exact hx
    · subst hf; subst hx; decide

/-- An S-headed spine is never a tower. -/
theorem scIsTower_Shead (f g x : SCTerm) :
    scIsTower scTowerBase (.app (.app (.app .S f) g) x) = false := by
  cases h : scIsTower scTowerBase (.app (.app (.app .S f) g) x) with
  | false => rfl
  | true =>
    exfalso
    rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1
    · cases h1

/-- An S-fire's result `f x (g x)` is never a tower (it would need `x = C C C` and `x = C`). -/
theorem scIsTower_Sresult (f g x : SCTerm) :
    scIsTower scTowerBase (.app (.app f x) (.app g x)) = false := by
  cases h : scIsTower scTowerBase (.app (.app f x) (.app g x)) with
  | false => rfl
  | true =>
    exfalso
    rcases (scIsTower_app _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- f x = C C: f = C, x = C; then g C would have to be a tower
      cases h1
      rcases (scIsTower_app _ _).mp h2 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact absurd h3 (by decide)
      · cases h3
    · -- f x = C (C C C) and g x = C C C: x = C C C and x = C
      cases h1
      cases h2

/-- A tower is exactly one occurrence. -/
theorem scTowers_of_tower {x : SCTerm} (hx : scIsTower scTowerBase x = true) : scTowers x = 1 := by
  cases x with
  | S => simp [scTowers, hx]
  | C => simp [scTowers, hx]
  | app f w => simp [scTowers, hx]

/-- A non-tower application counts its two sides. -/
theorem scTowers_app_of_not {f x : SCTerm} (h : ¬ scIsTower scTowerBase (.app f x) = true) :
    scTowers (.app f x) = scTowers f + scTowers x := by
  simp [scTowers, h]

/-- **Counting is superadditive on applications**: the two sides never exceed the whole. (When
the whole is a tower it is `C C` over a tower, or the base assembled from `C (C C C)` and
`C C C`; in both cases the sides count at most one.) -/
theorem scTowers_app_ge (f x : SCTerm) : scTowers f + scTowers x ≤ scTowers (.app f x) := by
  rcases Decidable.em (scIsTower scTowerBase (.app f x) = true) with h | h
  · rw [scTowers_of_tower h]
    rcases (scIsTower_app f x).mp h with ⟨hf, hx⟩ | ⟨hf, hx⟩
    · subst hf; rw [scTowers_of_tower hx]; decide
    · subst hf; subst hx; decide
  · rw [scTowers_app_of_not h]
    exact Nat.le_refl _

/-- ...and subadditive up to one. -/
theorem scTowers_app_le (f x : SCTerm) : scTowers (.app f x) ≤ scTowers f + scTowers x + 1 := by
  rcases Decidable.em (scIsTower scTowerBase (.app f x) = true) with h | h
  · rw [scTowers_of_tower h]; omega
  · rw [scTowers_app_of_not h]; omega

theorem scIsTower_S1 (a : SCTerm) : scIsTower scTowerBase (.app .S a) = false := by
  cases h : scIsTower scTowerBase (.app .S a) with
  | false => rfl
  | true => exfalso; rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
theorem scIsTower_S2 (a b : SCTerm) : scIsTower scTowerBase (.app (.app .S a) b) = false := by
  cases h : scIsTower scTowerBase (.app (.app .S a) b) with
  | false => rfl
  | true => exfalso; rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- The S-redex counts its three arguments. -/
theorem scTowers_Sredex (f g x : SCTerm) :
    scTowers (.app (.app (.app .S f) g) x) = scTowers f + scTowers g + scTowers x := by
  rw [scTowers_app_of_not (by simp [scIsTower_Shead]),
      scTowers_app_of_not (by simp [scIsTower_S2]),
      scTowers_app_of_not (by simp [scIsTower_S1])]
  simp [scTowers, scIsTower_S]

/-- A term that steps is not a tower, so its count splits. -/
theorem scTowers_app_of_step {f x u : SCTerm} (h : SCStep (.app f x) u) :
    scTowers (.app f x) = scTowers f + scTowers x :=
  scTowers_app_of_not (fun hx => scIsTower_no_step scTowerBase scTowerBase_no_step hx h)

/-- **S-fires add at least the towers inside the copied argument.** -/
theorem scStepS_towers_ge {x t u : SCTerm} (h : SCStepS x t u) :
    scTowers t + scTowers x ≤ scTowers u := by
  induction h with
  | S_red f g =>
      rw [scTowers_Sredex]
      have h1 := scTowers_app_ge (.app f x) (.app g x)
      have h2 := scTowers_app_ge f x
      have h3 := scTowers_app_ge g x
      omega
  | @appL t₁ t₁' u₁ s ih =>
      rw [scTowers_app_of_step (SCStep.appL (scStepS_toStep s))]
      have h1 := scTowers_app_ge t₁' u₁
      omega
  | @appR t₁ u₁ u₁' s ih =>
      rw [scTowers_app_of_step (SCStep.appR (scStepS_toStep s))]
      have h1 := scTowers_app_ge t₁ u₁'
      omega

/-- **...and at most two more**, which can only be bases assembled as `f x` or `g x`. -/
theorem scStepS_towers_le {x t u : SCTerm} (h : SCStepS x t u) :
    scTowers u ≤ scTowers t + scTowers x + 2 := by
  induction h with
  | S_red f g =>
      rw [scTowers_Sredex, scTowers_app_of_not (by simp [scIsTower_Sresult])]
      have h2 := scTowers_app_le f x
      have h3 := scTowers_app_le g x
      omega
  | appL s ih =>
      rw [scTowers_app_of_step (SCStep.appL (scStepS_toStep s))]
      rcases Decidable.em (scIsTower scTowerBase (.app _ _) = true) with hh | hh
      · rw [scTowers_of_tower hh]; omega
      · rw [scTowers_app_of_not hh]; omega
  | appR s ih =>
      rw [scTowers_app_of_step (SCStep.appR (scStepS_toStep s))]
      rcases Decidable.em (scIsTower scTowerBase (.app _ _) = true) with hh | hh
      · rw [scTowers_of_tower hh]; omega
      · rw [scTowers_app_of_not hh]; omega

/-- **A base can be assembled by a C-fire**: `C C (C C C) (C C C) → base`, so C-fires can create a
height-zero tower — from the parts `C`, `C C C`, `C C C`, never a layer. -/
theorem sc_base_assembled :
    SCStep (.app (.app (.app .C .C) (.app (.app .C .C) .C)) (.app (.app .C .C) .C)) scTowerBase :=
  SCStep.C_red .C (.app (.app .C .C) .C) (.app (.app .C .C) .C)
#guard scTowers (.app (.app (.app .C .C) (.app (.app .C .C) .C)) (.app (.app .C .C) .C)) = 0
#guard scTowers scTowerBase = 1


-- ## Stage 375: THE OCCURRENCE LAW, C-half — a tower occurrence dies only by DISPATCH.
-- A C-fire moves the maximal-tower count by at most one either way (`scStepC_towers_le`,
-- `scStepC_towers_ge`); it gains one only by assembling the base at the redex (Stage 374), and
-- it loses one only as a DISPATCH — the base itself is the redex head, `base w → (C C C) w (C C C)`
-- (`scStepC_dispatch_of_drop`). Peels do not change the count: the peeled tower continues one
-- layer shorter. With the S-half and the peel law, every path's tower arithmetic is
--   Δ(towers) = copied towers + assemblies − dispatches,   Δ(layers) = copied layers + landings − peels,
-- each term a pinned event kind (`sc_tower_lost_is_dispatch` closes the destruction side).

/-- A DISPATCH: the base is the redex head, at any depth. -/
inductive SCDispatch : SCTerm → SCTerm → Prop
  | C_red (w : SCTerm) :
      SCDispatch (.app scTowerBase w)
        (.app (.app (.app (.app .C .C) .C) w) (.app (.app .C .C) .C))
  | appL {t t' u : SCTerm} : SCDispatch t t' → SCDispatch (.app t u) (.app t' u)
  | appR {t u u' : SCTerm} : SCDispatch u u' → SCDispatch (.app t u) (.app t u')

def cccT : SCTerm := .app (.app .C .C) .C

theorem scIsTower_CCC : scIsTower scTowerBase cccT = false := by decide

/-- `C x` is never a tower. -/
theorem scIsTower_Cx (x : SCTerm) : scIsTower scTowerBase (.app .C x) = false := by
  cases h : scIsTower scTowerBase (.app .C x) with
  | false => rfl
  | true => exfalso; rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

theorem scTowers_Cx (x : SCTerm) : scTowers (.app .C x) = scTowers x := by
  rw [scTowers_app_of_not (by simp [scIsTower_Cx])]
  simp [scTowers, scIsTower_C]

/-- `C x y` is a tower exactly when it is `C C N` over a tower, or the base `C (C C C) (C C C)`. -/
theorem scIsTower_Cxy (x y : SCTerm) :
    scIsTower scTowerBase (.app (.app .C x) y) = true ↔
      (x = .C ∧ scIsTower scTowerBase y = true) ∨ (x = cccT ∧ y = cccT) := by
  rw [scIsTower_app]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · cases h1; exact Or.inl ⟨rfl, h2⟩
    · cases h1; exact Or.inr ⟨rfl, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; exact Or.inl ⟨rfl, h2⟩
    · subst h1; subst h2; exact Or.inr ⟨rfl, rfl⟩

/-- A C-redex is never a tower. -/
theorem scIsTower_Cxyz (x y z : SCTerm) :
    scIsTower scTowerBase (.app (.app (.app .C x) y) z) = false := by
  cases h : scIsTower scTowerBase (.app (.app (.app .C x) y) z) with
  | false => rfl
  | true =>
    exfalso
    rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1
    · cases h1

/-- The dispatch result `(C C C) w (C C C)` counts exactly the towers of `w`. -/
theorem scTowers_dispatch_result (w : SCTerm) :
    scTowers (.app (.app cccT w) cccT) = scTowers w := by
  have h1 : ¬ scIsTower scTowerBase (.app (.app cccT w) cccT) = true := by
    intro h
    rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have h2 : ¬ scIsTower scTowerBase (.app cccT w) = true := by
    intro h
    rcases (scIsTower_app _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  rw [scTowers_app_of_not h1, scTowers_app_of_not h2]
  have : scTowers cccT = 0 := by decide
  omega

/-- **The root C-fire moves the count by at most one, and drops it only as a dispatch.** -/
theorem scTowers_Cred (x y z : SCTerm) :
    scTowers (.app (.app x z) y) ≤ scTowers (.app (.app (.app .C x) y) z) + 1 ∧
    scTowers (.app (.app (.app .C x) y) z) ≤ scTowers (.app (.app x z) y) + 1 ∧
    (scTowers (.app (.app x z) y) + 1 = scTowers (.app (.app (.app .C x) y) z) → x = cccT ∧ y = cccT) := by
  have ht : scTowers (.app (.app (.app .C x) y) z) = scTowers (.app (.app .C x) y) + scTowers z :=
    scTowers_app_of_not (by simp [scIsTower_Cxyz])
  rcases Decidable.em (scIsTower scTowerBase (.app (.app .C x) y) = true) with hxy | hxy
  · rw [scTowers_of_tower hxy] at ht
    rcases (scIsTower_Cxy x y).mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · -- x = C, y a tower: u = C z y, count unchanged
      subst hx
      have hu : scTowers (.app (.app .C z) y) = scTowers z + 1 := by
        rcases Decidable.em (scIsTower scTowerBase (.app (.app .C z) y) = true) with hzy | hzy
        · rw [scTowers_of_tower hzy]
          rcases (scIsTower_Cxy z y).mp hzy with ⟨hz, _⟩ | ⟨_, hy'⟩
          · subst hz; decide
          · subst hy'; exact absurd hy (by decide)
        · rw [scTowers_app_of_not hzy, scTowers_Cx, scTowers_of_tower hy]
      refine ⟨by omega, by omega, fun h => ?_⟩
      omega
    · -- the base itself is the redex head: dispatch
      subst hx; subst hy
      have hu : scTowers (.app (.app cccT z) cccT) = scTowers z := scTowers_dispatch_result z
      exact ⟨by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
  · rw [scTowers_app_of_not hxy, scTowers_Cx] at ht
    have hge := scTowers_app_ge (.app x z) y
    have hge2 := scTowers_app_ge x z
    have hle := scTowers_app_le (.app x z) y
    have hle2 := scTowers_app_le x z
    refine ⟨?_, by omega, fun h => ?_⟩
    · -- an extra unit can arise only as an assembly of the base at the root or at `x z`
      rcases Decidable.em (scIsTower scTowerBase (.app (.app x z) y) = true) with hu | hu
      · rw [scTowers_of_tower hu]; omega
      · rw [scTowers_app_of_not hu]; omega
    · omega

/-- **A C-fire creates at most one occurrence.** -/
theorem scStepC_towers_le {t u : SCTerm} (h : SCStepC t u) : scTowers u ≤ scTowers t + 1 := by
  induction h with
  | C_red x y z => exact (scTowers_Cred x y z).1
  | @appL t₁ t₁' u₁ s ih =>
      rw [scTowers_app_of_step (SCStep.appL (scStepC_toStep s))]
      rcases Decidable.em (scIsTower scTowerBase (.app t₁' u₁) = true) with hh | hh
      · rw [scTowers_of_tower hh]; omega
      · rw [scTowers_app_of_not hh]; omega
  | @appR t₁ u₁ u₁' s ih =>
      rw [scTowers_app_of_step (SCStep.appR (scStepC_toStep s))]
      rcases Decidable.em (scIsTower scTowerBase (.app t₁ u₁') = true) with hh | hh
      · rw [scTowers_of_tower hh]; omega
      · rw [scTowers_app_of_not hh]; omega

/-- **A C-fire destroys at most one occurrence.** -/
theorem scStepC_towers_ge {t u : SCTerm} (h : SCStepC t u) : scTowers t ≤ scTowers u + 1 := by
  induction h with
  | C_red x y z => exact (scTowers_Cred x y z).2.1
  | @appL t₁ t₁' u₁ s ih =>
      rw [scTowers_app_of_step (SCStep.appL (scStepC_toStep s))]
      have := scTowers_app_ge t₁' u₁
      omega
  | @appR t₁ u₁ u₁' s ih =>
      rw [scTowers_app_of_step (SCStep.appR (scStepC_toStep s))]
      have := scTowers_app_ge t₁ u₁'
      omega

/-- **THE DISPATCH LAW**: a C-fire that loses an occurrence is a dispatch. -/
theorem scStepC_dispatch_of_drop {t u : SCTerm} (h : SCStepC t u)
    (hd : scTowers u + 1 = scTowers t) : SCDispatch t u := by
  induction h with
  | C_red x y z =>
      obtain ⟨hx, hy⟩ := (scTowers_Cred x y z).2.2 hd
      subst hx; subst hy
      exact SCDispatch.C_red z
  | @appL t₁ t₁' u₁ s ih =>
      rw [scTowers_app_of_step (SCStep.appL (scStepC_toStep s))] at hd
      have hle := scStepC_towers_ge s
      rcases Decidable.em (scIsTower scTowerBase (.app t₁' u₁) = true) with hh | hh
      · rw [scTowers_of_tower hh] at hd
        -- the enclosing node became the base: then t₁' = C (C C C), u₁ = C C C, and t₁ counts ≤ 1;
        -- a drop would force scTowers t₁ = 2, contradicting `hle`
        rcases (scIsTower_app _ _).mp hh with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact absurd h1 (scStep_result_ne_CC (scStepC_toStep s))
        · subst h1; subst h2
          have e1 : scTowers (SCTerm.app .C (.app (.app .C .C) .C)) = 0 := by decide
          have e2 : scTowers (SCTerm.app (.app .C .C) .C) = 0 := by decide
          exfalso
          omega
      · rw [scTowers_app_of_not hh] at hd
        exact SCDispatch.appL (ih (by omega))
  | @appR t₁ u₁ u₁' s ih =>
      rw [scTowers_app_of_step (SCStep.appR (scStepC_toStep s))] at hd
      have hle := scStepC_towers_ge s
      rcases Decidable.em (scIsTower scTowerBase (.app t₁ u₁') = true) with hh | hh
      · rw [scTowers_of_tower hh] at hd
        rcases (scIsTower_app _ _).mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- `C C u₁'` completed a tower: the inner fire dropped the count itself, and is the dispatch
          subst h1
          have e1 : scTowers (SCTerm.app .C .C) = 0 := by decide
          have e2 := scTowers_of_tower h2
          exact SCDispatch.appR (ih (by omega))
        · subst h1; subst h2
          have e1 : scTowers (SCTerm.app .C (.app (.app .C .C) .C)) = 0 := by decide
          have e2 : scTowers (SCTerm.app (.app .C .C) .C) = 0 := by decide
          exfalso
          omega
      · rw [scTowers_app_of_not hh] at hd
        exact SCDispatch.appR (ih (by omega))

/-- **Occurrences are lost only in dispatches** (any step). -/
theorem sc_tower_lost_is_dispatch {t u : SCTerm} (h : SCStep t u)
    (hd : scTowers u < scTowers t) : SCDispatch t u := by
  rcases scStep_split h with hc | ⟨x, hs⟩
  · have := scStepC_towers_ge hc
    exact scStepC_dispatch_of_drop hc (by omega)
  · have := scStepS_towers_ge hs
    exfalso
    omega


-- ## Stage 376: THE GROWTH BOUND — a counter grows at most by the `C C`s copied along the way.
-- The prefab law lifted from one fire to a path. Along any recorded path, the `C C` count rises
-- by at most the `C C`s inside the copied arguments, plus two per S-fire that copies a bare `C`
-- (`scPath_CCs`). A tower's layers ARE `C C` nodes, and a context's `C C`s are fixed, so for a
-- tower of height `a` in a one-hole context `H` reaching the same context with height `b`:
--   b ≤ a + Σ_S (CCs in x_i) + 2·#{S-fires copying C}          (`sc_growth_bound`).
-- This is the theorem behind every census rise: a one-shot supply of copied prefabs, bounded by
-- the material present. What it does NOT say is that the bound is zero on a loop — that would
-- need the copies' twins to be shown unlandable, which is C23's remaining content.

/-- Contexts with holes. -/
inductive SCCtx : Type
  | hole : SCCtx
  | S : SCCtx
  | C : SCCtx
  | app : SCCtx → SCCtx → SCCtx
deriving DecidableEq

/-- Fill every hole. -/
def SCCtx.fill : SCCtx → SCTerm → SCTerm
  | .hole, n => n
  | .S, _ => .S
  | .C, _ => .C
  | .app f x, n => .app (f.fill n) (x.fill n)

/-- Number of holes. -/
def SCCtx.holes : SCCtx → Nat
  | .hole => 1
  | .S => 0
  | .C => 0
  | .app f x => f.holes + x.holes

/-- A filled context is `C` only if the context is `C`, whenever the filler is not `C`. -/
theorem SCCtx.fill_eq_C {H : SCCtx} {n : SCTerm} (hn : n ≠ .C) : H.fill n = .C ↔ H = .C := by
  cases H with
  | hole => simp [SCCtx.fill]; exact fun h => absurd h hn
  | S => simp [SCCtx.fill]
  | C => simp [SCCtx.fill]
  | app f x => simp [SCCtx.fill]

/-- The `C C` count of a filled context is the count with holes filled by `S` plus one copy of
the filler's count per hole, for any filler that is not `C`. -/
theorem scCCs_fill (H : SCCtx) (n : SCTerm) (hn : n ≠ .C) :
    scCCs (H.fill n) = scCCs (H.fill .S) + H.holes * scCCs n := by
  induction H with
  | hole => simp [SCCtx.fill, SCCtx.holes, scCCs]
  | S => simp [SCCtx.fill, SCCtx.holes, scCCs]
  | C => simp [SCCtx.fill, SCCtx.holes, scCCs]
  | app f x ihf ihx =>
      simp only [SCCtx.fill, SCCtx.holes, scCCs]
      rw [ihf, ihx]
      have e1 := @SCCtx.fill_eq_C f n hn
      have e2 := @SCCtx.fill_eq_C x n hn
      have e3 := @SCCtx.fill_eq_C f .S (by simp)
      have e4 := @SCCtx.fill_eq_C x .S (by simp)
      have key : (if f.fill n = .C ∧ x.fill n = .C then 1 else 0)
          = (if f.fill .S = .C ∧ x.fill .S = .C then 1 else 0) := by
        rcases Decidable.em (f = .C) with hf | hf <;> rcases Decidable.em (x = .C) with hx | hx
        all_goals simp [SCCtx.fill, e1, e2, e3, e4, hf, hx]
      rw [key, Nat.add_mul]
      omega

/-- `C C` nodes in a tower: its height plus those in the base. -/
theorem scCCs_tower (k : Nat) : scCCs (scTower k) = k + scCCs scTowerBase := by
  induction k with
  | zero => simp [scTower]
  | succ k ih =>
      simp only [scTower, scCCs]
      rw [ih]
      simp
      omega

theorem scTower_ne_C (k : Nat) : scTower k ≠ .C := by
  cases k with
  | zero => simp [scTower, scTowerBase]
  | succ k => simp [scTower]

/-- **THE `C C` PATH BOUND**: along a recorded path the `C C` count rises at most by the `C C`s
copied, plus two per S-fire that copies a bare `C`. -/
theorem scPath_CCs : ∀ {t u : SCTerm} {l : List (Option SCTerm)}, SCPath t u l →
    scCCs u ≤ scCCs t + scCopied (fun x => scCCs x + if x = .C then 2 else 0) l := by
  intro t u l h
  induction h with
  | nil t => simp [scCopied]
  | consC s _ ih =>
      have := scStepC_CCs s
      simp only [scCopied]
      omega
  | @consS t v u x l s _ ih =>
      have hs := scStepS_CCs s
      simp only [scCopied]
      rcases Decidable.em (x = .C) with hx | hx
      · simp only [hx, if_true] at hs ⊢
        omega
      · simp only [hx, if_false] at hs ⊢
        omega

/-- **THE GROWTH BOUND**: a tower of height `a` in a one-hole context that reaches the same
context at height `b` gained at most the `C C`s copied on the way. -/
theorem sc_growth_bound (H : SCCtx) (h1 : H.holes = 1) {a b : Nat} {l : List (Option SCTerm)}
    (hp : SCPath (H.fill (scTower a)) (H.fill (scTower b)) l) :
    b ≤ a + scCopied (fun x => scCCs x + if x = .C then 2 else 0) l := by
  have hb := scPath_CCs hp
  rw [scCCs_fill H _ (scTower_ne_C a), scCCs_fill H _ (scTower_ne_C b), h1, scCCs_tower, scCCs_tower] at hb
  omega

/-- The bound from a counted path: growth needs copies. -/
theorem sc_growth_needs_copies (H : SCCtx) (h1 : H.holes = 1) {a b n : Nat}
    (hs : RS.SC.StepsN n (H.fill (scTower a)) (H.fill (scTower b))) :
    ∃ l : List (Option SCTerm), l.length = n ∧
      b ≤ a + scCopied (fun x => scCCs x + if x = .C then 2 else 0) l := by
  obtain ⟨l, hl, hp⟩ := scPath_of_stepsN hs
  exact ⟨l, hl, sc_growth_bound H h1 hp⟩


-- ## Stage 381: THE BLIND-ARM LEMMA — a σ₂-cell only swaps the arms.
-- A word `scWord E w` at the head with two arms pops its first symbol. The σ₂-cell
-- `C (C C · rest)` fires ONCE into the σ₁-cell with the arms swapped (`scWord_true_swap`), so the
-- two symbols differ only by which arm ends up acting. With EQUAL arms they are the same term
-- one fire apart (`scWord_blind`): a word read by identical arms leaves no trace of its symbols
-- anywhere — not in the arms, not in the rest, not in any passenger. The symbol survives a pop
-- only if the arms differ, and Stages 379–380 found no differing arms that persist. This is the
-- exact form of the re-consultable-read wall (C8, Stage 161) in the queue encoding.

/-- **A σ₂-cell swaps the arms and becomes a σ₁-cell**, in one fire. -/
theorem scWord_true_swap (E : SCTerm) (w : List Bool) (β₁ β₂ : SCTerm) :
    SCStep (.app (.app (scWord E (true :: w)) β₁) β₂) (.app (.app (scWord E (false :: w)) β₂) β₁) :=
  SCStep.C_red (.app (.app .C .C) (scWord E w)) β₁ β₂

/-- **Blind arms**: with equal arms the two symbols are one fire apart. -/
theorem scWord_blind (E : SCTerm) (w : List Bool) (β : SCTerm) :
    SCStep (.app (.app (scWord E (true :: w)) β) β) (.app (.app (scWord E (false :: w)) β) β) :=
  scWord_true_swap E w β β

/-- Hence anything reachable from the σ₁-reading is reachable from the σ₂-reading: a blind reader's
future does not depend on the symbol. -/
theorem scWord_blind_future (E : SCTerm) (w : List Bool) (β u : SCTerm)
    (h : RS.SC.Steps (.app (.app (scWord E (false :: w)) β) β) u) :
    RS.SC.Steps (.app (.app (scWord E (true :: w)) β) β) u :=
  RS.Steps.tail (scWord_blind E w β) h


-- ## Stage 383: THE ARM CALCULUS — swap, rotate, refill.
-- A word at the head with two arms pops a symbol; what happens next is decided by the acting arm.
-- Three laws, all uniform in the word and the arms:
--  · SWAP (Stage 381, `scWord_true_swap`): a σ₂-cell fires once into the σ₁-cell with arms swapped.
--  · ROTATE (`sc_arm_rotate`): an arm that is a σ₂-cell over a payload, `C (C C v)`, acting first
--    brings the word back to the head with arms `(β, v)` — the other arm, and the payload, one
--    wrapper unwrapped.  `word(σ₁::w) (C (C C v)) β ⟶⁵ word(w) β v`.
--  · REFILL (`sc_arm_refill`): the self-copier `D` acting first brings the word back with arms
--    `(β, β)`.  `word(σ₁::w) D β ⟶⁷ word(w) β β`.
-- Arm nesting depth therefore never increases: reads unwrap, copies preserve. Every reader built
-- from σ₂-cell arms and `D` ends in `(D, D)` — the sink structure the Stage-380 census found. A
-- persistent reader needs an arm RE-WRAPPER, and wrapping is a prefab landing (K3): it must be
-- supplied by copying — the mill's incrementer, with its junk. Fork B's control is a countdown
-- plus a refuelling incrementer.

/-- **ROTATE**: a σ₂-cell arm acting first unwraps and rotates. -/
theorem sc_arm_rotate (E : SCTerm) (w : List Bool) (v β : SCTerm) :
    RS.SC.StepsN 5 (.app (.app (scWord E (false :: w)) (.app .C (.app (.app .C .C) v))) β)
      (.app (.app (scWord E w) β) v) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scWord E w) (.app .C (.app (.app .C .C) v))))
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app (.app .C .C) v)) (scWord E w) β)
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) v) β (scWord E w))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C v (scWord E w)))
  (RS.StepsN.tail (SCStep.C_red (scWord E w) v β)
  (RS.StepsN.refl _)))))

/-- **REFILL**: the self-copier acting first copies the other arm into both positions. -/
theorem sc_arm_refill (E : SCTerm) (w : List Bool) (β : SCTerm) :
    RS.SC.StepsN 7 (.app (.app (scWord E (false :: w)) scDup) β)
      (.app (.app (scWord E w) β) β) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scWord E w) scDup))
  (RS.StepsN.tail (SCStep.C_red scDup (scWord E w) β)
  (RS.StepsN.tail (SCStep.appL (SCStep.S_red (.app .C .C) (.app .C .C) β))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C β (.app (.app .C .C) β)))
  (RS.StepsN.tail (SCStep.C_red (.app (.app .C .C) β) β (scWord E w))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .C β (scWord E w)))
  (RS.StepsN.tail (SCStep.C_red (scWord E w) β β)
  (RS.StepsN.refl _)))))))

/-- The σ₂ versions: swap, then the other arm acts. -/
theorem sc_arm_rotate_true (E : SCTerm) (w : List Bool) (v β : SCTerm) :
    RS.SC.StepsN 6 (.app (.app (scWord E (true :: w)) β) (.app .C (.app (.app .C .C) v)))
      (.app (.app (scWord E w) β) v) :=
  RS.StepsN.tail (scWord_true_swap E w β (.app .C (.app (.app .C .C) v))) (sc_arm_rotate E w v β)

theorem sc_arm_refill_true (E : SCTerm) (w : List Bool) (β : SCTerm) :
    RS.SC.StepsN 8 (.app (.app (scWord E (true :: w)) β) scDup)
      (.app (.app (scWord E w) β) β) :=
  RS.StepsN.tail (scWord_true_swap E w β scDup) (sc_arm_refill E w β)

/-- The countdown family of arms: `A 0 = D`, `A (k+1) = C (C C (A k))` — a σ₂-cell over the previous. -/
def scCountArm : Nat → SCTerm
  | 0 => scDup
  | k + 1 => .app .C (.app (.app .C .C) (scCountArm k))

/-- Reading σ₁ with arms `(A (i+1), A j)` gives `(A j, A i)`; with `(D, A j)` gives `(A j, A j)`. -/
theorem sc_countdown_step (E : SCTerm) (w : List Bool) (i j : Nat) :
    RS.SC.StepsN 5 (.app (.app (scWord E (false :: w)) (scCountArm (i + 1))) (scCountArm j))
      (.app (.app (scWord E w) (scCountArm j)) (scCountArm i)) :=
  sc_arm_rotate E w (scCountArm i) (scCountArm j)

theorem sc_countdown_refill (E : SCTerm) (w : List Bool) (j : Nat) :
    RS.SC.StepsN 7 (.app (.app (scWord E (false :: w)) (scCountArm 0)) (scCountArm j))
      (.app (.app (scWord E w) (scCountArm j)) (scCountArm j)) :=
  sc_arm_refill E w (scCountArm j)

/-- **THE FIRST PERSISTENT MULTI-STATE READER**: with arms `(A 2, A 2)`, three σ₂ reads pass through
`(A 2, A 1)` and `(A 2, A 0)` and return to `(A 2, A 2)` — a counter modulo three that survives
its reads. Twenty fires, uniform in the rest of the word. -/
theorem sc_reader_cycle (E : SCTerm) (w : List Bool) :
    RS.SC.StepsN 20 (.app (.app (scWord E (true :: true :: true :: w)) (scCountArm 2)) (scCountArm 2))
      (.app (.app (scWord E w) (scCountArm 2)) (scCountArm 2)) :=
  RS.StepsN.trans (sc_arm_rotate_true E (true :: true :: w) (scCountArm 1) (scCountArm 2))
  (RS.StepsN.trans (sc_arm_rotate_true E (true :: w) (scCountArm 0) (scCountArm 2))
  (sc_arm_refill_true E w (scCountArm 2)))

/-- Every three σ₂'s: the reader returns, for every k. -/
theorem sc_reader_cycles (E : SCTerm) : ∀ (k : Nat) (w : List Bool),
    RS.SC.Steps (.app (.app (scWord E (List.replicate (3 * k) true ++ w)) (scCountArm 2)) (scCountArm 2))
      (.app (.app (scWord E w) (scCountArm 2)) (scCountArm 2))
  | 0, w => @RS.Steps.refl RS.SC _
  | k + 1, w => by
      have h1 := sc_reader_cycle E (List.replicate (3 * k) true ++ w)
      have e : List.replicate (3 * (k + 1)) true ++ w
          = true :: true :: true :: (List.replicate (3 * k) true ++ w) := by
        rw [Nat.mul_succ]
        rfl
      rw [e]
      exact RS.Steps.trans (RS.StepsN.toSteps h1) (sc_reader_cycles E k w)

/-- And σ₁ reads DRAIN it: four σ₁'s take `(A 2, A 2)` to `(D, D)`, the blind sink. -/
theorem sc_reader_drains (E : SCTerm) (w : List Bool) :
    RS.SC.Steps (.app (.app (scWord E (false :: false :: false :: false :: w)) (scCountArm 2)) (scCountArm 2))
      (.app (.app (scWord E w) scDup) scDup) :=
  RS.Steps.trans (RS.StepsN.toSteps (sc_countdown_step E _ 1 2))
  (RS.Steps.trans (RS.StepsN.toSteps (sc_countdown_step E _ 1 1))
  (RS.Steps.trans (RS.StepsN.toSteps (sc_countdown_step E _ 0 1))
  (RS.StepsN.toSteps (sc_countdown_step E w 0 0))))


-- ### Stage 384: the countdown reader of every depth — `(A k, A k)` is a counter modulo k+1.
-- `j` σ₂ reads take `(A k, A j)` down to `(A k, A 0)` by rotations, and one more σ₂ read
-- refills to `(A k, A k)`: a persistent reader with `k+1` states, for every `k`, uniform in the
-- rest of the word and the end marker.

theorem scReplicate_succ_append {α : Type} (a : α) : ∀ (k : Nat) (w : List α),
    List.replicate (k + 1) a ++ w = List.replicate k a ++ (a :: w)
  | 0, _ => rfl
  | k + 1, w => congrArg (a :: ·) (scReplicate_succ_append a k w)

/-- `j` σ₂ reads rotate `(A k, A j)` down to `(A k, A 0)`. -/
theorem sc_reader_down (E : SCTerm) (k : Nat) : ∀ (j : Nat) (w : List Bool),
    RS.SC.Steps (.app (.app (scWord E (List.replicate j true ++ w)) (scCountArm k)) (scCountArm j))
      (.app (.app (scWord E w) (scCountArm k)) (scCountArm 0))
  | 0, _ => @RS.Steps.refl RS.SC _
  | j + 1, w => by
      have h := sc_arm_rotate_true E (List.replicate j true ++ w) (scCountArm j) (scCountArm k)
      have e : List.replicate (j + 1) true ++ w = true :: (List.replicate j true ++ w) := rfl
      rw [e]
      exact RS.Steps.trans (RS.StepsN.toSteps h) (sc_reader_down E k j w)

/-- **The reader of depth k**: `k+1` σ₂ reads return `(A k, A k)` to itself — a counter modulo
`k+1` that survives its reads, for every `k`. -/
theorem sc_reader_cycle_k (E : SCTerm) (k : Nat) (w : List Bool) :
    RS.SC.Steps (.app (.app (scWord E (List.replicate (k + 1) true ++ w)) (scCountArm k)) (scCountArm k))
      (.app (.app (scWord E w) (scCountArm k)) (scCountArm k)) := by
  rw [scReplicate_succ_append]
  exact RS.Steps.trans (sc_reader_down E k k (true :: w))
    (RS.StepsN.toSteps (sc_arm_refill_true E w (scCountArm k)))


-- ### Stage 384: THE RELAUNCH LAW — how a word comes back to the head with two arms.
-- Fork B's control state is the arm pair `(W, Y)` behind the word: `word W Y`. Every step that
-- lands `word(σ₁::w) W Y` is one of nine shapes (`SCRelaunchSource`): an argument stepped in
-- place (mutation — never the forced step, since the word with two arms is itself a redex); or a
-- call, and the spine dichotomy (`sc_spine_dichotomy`) makes the call one of
--   STANDARD RELAUNCH   `C word Y W → word W Y`                        (the arm calculus)
--   TRANSCRIBER         `S word g W → word W (g W)`                    (Y is a copy of W)
--   σ₁ PUSH             `C (C C) W (word w) Y → C C (word w) W Y`      (the word grew)
--   σ₁ PUSH WITH COPY   `S (C C) g (word w) Y → C C (word w) (g word) Y`
--   EAT-C               `C C (word w) C W Y → C C (word w) W Y`
--   ASSEMBLY            `S C g C W Y → C C (g C) W Y`  (only if `word w = g C`).
-- So a NEW arm pair is minted only as `(W, Y)` from `C word Y W` — the two arms were already
-- present as arguments — or as `(W, g W)` by copying `W`, or by pushing onto the word. The
-- wrapper `C (C C ·)` that the countdown reader spends per read is never rebuilt by a relaunch;
-- it can only be copied in whole (`g W`) or pushed onto the word — the law behind
-- "what persists forgets": 133,464 seeds, zero strongly connected arm automata (Stage 384 census).

/-- Every term is its spine head applied to its spine arguments. -/
theorem scSpine_eta : ∀ (t : SCTerm), scAppList (scSpineHead t) (scSpineArgs t) = t
  | .S => rfl
  | .C => rfl
  | .app f x => by
      simp only [scSpineHead, scSpineArgs]
      rw [scAppList_append]
      simp only [scAppList]
      rw [scSpine_eta f]

/-- The nine sources of a σ₁-word relaunch `C C (word w) W Y`. -/
inductive SCRelaunchSource (E : SCTerm) (w : List Bool) (W Y : SCTerm) : SCTerm → Prop
  | mutW (W' : SCTerm) (s : SCStep W' W) :
      SCRelaunchSource E w W Y (.app (.app (scWord E (false :: w)) W') Y)
  | mutY (Y' : SCTerm) (s : SCStep Y' Y) :
      SCRelaunchSource E w W Y (.app (.app (scWord E (false :: w)) W) Y')
  | mutWord (r : SCTerm) (s : SCStep r (scWord E w)) :
      SCRelaunchSource E w W Y (.app (.app (.app (.app .C .C) r) W) Y)
  | relaunch : SCRelaunchSource E w W Y (.app (.app (.app .C (scWord E (false :: w))) Y) W)
  | transcribe (g : SCTerm) (hY : Y = .app g W) :
      SCRelaunchSource E w W Y (.app (.app (.app .S (scWord E (false :: w))) g) W)
  | push : SCRelaunchSource E w W Y (.app (.app (.app (.app .C (.app .C .C)) W) (scWord E w)) Y)
  | pushCopy (g : SCTerm) (hW : W = .app g (scWord E w)) :
      SCRelaunchSource E w W Y (.app (.app (.app (.app .S (.app .C .C)) g) (scWord E w)) Y)
  | eatC : SCRelaunchSource E w W Y (.app (.app (.app (.app (.app .C .C) (scWord E w)) .C) W) Y)
  | assemble (g : SCTerm) (hw : scWord E w = .app g .C) :
      SCRelaunchSource E w W Y (.app (.app (.app (.app (.app .S .C) g) .C) W) Y)

/-- **THE RELAUNCH LAW (σ₁ word)**: every step landing `word(σ₁::w) W Y` has one of the nine
sources. -/
theorem sc_relaunch_law (E : SCTerm) (w : List Bool) (W Y t : SCTerm)
    (h : SCStep t (.app (.app (scWord E (false :: w)) W) Y)) : SCRelaunchSource E w W Y t := by
  have hu : scSpineHead (.app (.app (scWord E (false :: w)) W) Y) = .C := by
    simp [scSpineHead, scWord]
  have hargs : scSpineArgs (.app (.app (scWord E (false :: w)) W) Y) = [.C, scWord E w, W, Y] := by
    simp [scSpineArgs, scWord]
  have heta := scSpine_eta t
  rcases sc_spine_dichotomy h with ⟨hh, hst⟩ | ⟨f, g, x, rest, hf, hcall⟩
  · -- mutation
    rw [hu] at hh
    rw [hargs] at hst
    rw [← hh] at heta
    -- which argument stepped?
    generalize hl : scSpineArgs t = l at hst heta
    cases hst with
    | head s => cases s
    | tail hst =>
      cases hst with
      | head s => simp only [scAppList] at heta; subst heta; exact .mutWord _ s
      | tail hst =>
        cases hst with
        | head s => simp only [scAppList] at heta; subst heta; exact .mutW _ s
        | tail hst =>
          cases hst with
          | head s => simp only [scAppList] at heta; subst heta; exact .mutY _ s
          | tail hst => cases hst
  · -- call
    rw [hu] at hf
    have hfeta := scSpine_eta f
    rw [← hf] at hfeta
    rcases hcall with ⟨hS, hargsT, hargsU⟩ | ⟨hC, hargsT, hargsU⟩
    · -- S-call: spineArgs f ++ x :: g x :: rest = [C, word w, W, Y]
      rw [hargs] at hargsU
      rw [hS, hargsT] at heta
      simp only [scAppList] at heta
      generalize hl : scSpineArgs f = l at hargsU hfeta
      match l, hargsU with
      | [], hargsU =>
          simp only [List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, hgx, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .assemble g hgx
      | [a], hargsU =>
          simp only [List.singleton_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, hgx, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .pushCopy g hgx
      | [a, b], hargsU =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl, hgx, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .transcribe g hgx
      | _ :: _ :: _ :: _, hargsU =>
          exfalso
          have := congrArg List.length hargsU
          simp at this
          omega
    · -- C-call: spineArgs f ++ x :: g :: rest = [C, word w, W, Y]
      rw [hargs] at hargsU
      rw [hC, hargsT] at heta
      simp only [scAppList] at heta
      generalize hl : scSpineArgs f = l at hargsU hfeta
      match l, hargsU with
      | [], hargsU =>
          simp only [List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .eatC
      | [a], hargsU =>
          simp only [List.singleton_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .push
      | [a, b], hargsU =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .relaunch
      | _ :: _ :: _ :: _, hargsU =>
          exfalso
          have := congrArg List.length hargsU
          simp at this
          omega


/-- The seven sources of a σ₂-word relaunch `C (C C (word w)) W Y`. -/
inductive SCRelaunchSource2 (E : SCTerm) (w : List Bool) (W Y : SCTerm) : SCTerm → Prop
  | mutW (W' : SCTerm) (s : SCStep W' W) :
      SCRelaunchSource2 E w W Y (.app (.app (scWord E (true :: w)) W') Y)
  | mutY (Y' : SCTerm) (s : SCStep Y' Y) :
      SCRelaunchSource2 E w W Y (.app (.app (scWord E (true :: w)) W) Y')
  | mutCell (c : SCTerm) (s : SCStep c (.app (.app .C .C) (scWord E w))) :
      SCRelaunchSource2 E w W Y (.app (.app (.app .C c) W) Y)
  | relaunch : SCRelaunchSource2 E w W Y (.app (.app (.app .C (scWord E (true :: w))) Y) W)
  | transcribe (g : SCTerm) (hY : Y = .app g W) :
      SCRelaunchSource2 E w W Y (.app (.app (.app .S (scWord E (true :: w))) g) W)
  | push : SCRelaunchSource2 E w W Y
      (.app (.app (.app (.app .C .C) W) (.app (.app .C .C) (scWord E w))) Y)
  | pushCopy (g : SCTerm) (hW : W = .app g (.app (.app .C .C) (scWord E w))) :
      SCRelaunchSource2 E w W Y
        (.app (.app (.app (.app .S .C) g) (.app (.app .C .C) (scWord E w))) Y)

/-- **THE RELAUNCH LAW (σ₂ word)**: every step landing `word(σ₂::w) W Y` has one of the seven
sources; in particular the σ₂-cell — a wrapper `C (C C ·)` — is born at the head only by the
σ₂ push `C C W (C C v) → C (C C v) W`, already applied to its first arm. -/
theorem sc_relaunch_law_true (E : SCTerm) (w : List Bool) (W Y t : SCTerm)
    (h : SCStep t (.app (.app (scWord E (true :: w)) W) Y)) : SCRelaunchSource2 E w W Y t := by
  have hu : scSpineHead (.app (.app (scWord E (true :: w)) W) Y) = .C := by
    simp [scSpineHead, scWord]
  have hargs : scSpineArgs (.app (.app (scWord E (true :: w)) W) Y)
      = [.app (.app .C .C) (scWord E w), W, Y] := by
    simp [scSpineArgs, scWord]
  have heta := scSpine_eta t
  rcases sc_spine_dichotomy h with ⟨hh, hst⟩ | ⟨f, g, x, rest, hf, hcall⟩
  · rw [hu] at hh
    rw [hargs] at hst
    rw [← hh] at heta
    generalize hl : scSpineArgs t = l at hst heta
    cases hst with
    | head s => simp only [scAppList] at heta; subst heta; exact .mutCell _ s
    | tail hst =>
      cases hst with
      | head s => simp only [scAppList] at heta; subst heta; exact .mutW _ s
      | tail hst =>
        cases hst with
        | head s => simp only [scAppList] at heta; subst heta; exact .mutY _ s
        | tail hst => cases hst
  · rw [hu] at hf
    have hfeta := scSpine_eta f
    rw [← hf] at hfeta
    rcases hcall with ⟨hS, hargsT, hargsU⟩ | ⟨hC, hargsT, hargsU⟩
    · rw [hargs] at hargsU
      rw [hS, hargsT] at heta
      simp only [scAppList] at heta
      generalize hl : scSpineArgs f = l at hargsU hfeta
      match l, hargsU with
      | [], hargsU =>
          simp only [List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, hgx, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .pushCopy g hgx
      | [a], hargsU =>
          simp only [List.singleton_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, hgx, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .transcribe g hgx
      | _ :: _ :: _, hargsU =>
          exfalso
          have := congrArg List.length hargsU
          simp at this
          omega
    · rw [hargs] at hargsU
      rw [hC, hargsT] at heta
      simp only [scAppList] at heta
      generalize hl : scSpineArgs f = l at hargsU hfeta
      match l, hargsU with
      | [], hargsU =>
          simp only [List.nil_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .push
      | [a], hargsU =>
          simp only [List.singleton_append, List.cons.injEq] at hargsU
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hargsU
          simp only [scAppList] at hfeta
          subst hfeta; subst heta
          exact .relaunch
      | _ :: _ :: _, hargsU =>
          exfalso
          have := congrArg List.length hargsU
          simp at this
          omega



-- ### Stage 385: THE NEW-ARGUMENT LAW and THE TWIN-FIRST LAW.
-- A spine argument of `u` after a step `t → u` is an argument of `t`, a spine argument of an
-- argument of `t` (released when that argument was called), a one-step reduct of an argument of
-- `t` (a mutation), or `g x` for two arguments `g`, `x` of `t` — the ONLY way a new argument is
-- built. So an argument enters another argument only by being copied (`g x`), and a pushed cell
-- `C C V` appears among the arguments only as `g x` with `g = C C`, `x = V`: the S-fire
-- `S f (C C) V → f V (C C V)`, which places the twin `V` immediately before the new cell.

/-- Membership in a mutated list: the element is old or a reduct of an old one. -/
theorem scStepAt_mem {l l' : List SCTerm} (h : scStepAt l l') :
    ∀ a ∈ l', a ∈ l ∨ ∃ b ∈ l, SCStep b a := by
  induction h with
  | @head b b' l s =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ⟨b, List.mem_cons_self .., s⟩
      · exact Or.inl (List.mem_cons_of_mem _ ha)
  | @tail b l l' _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih a ha with h1 | ⟨c, hc, s⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, s⟩

/-- **THE NEW-ARGUMENT LAW.** -/
theorem sc_new_argument_law {t u : SCTerm} (h : SCStep t u) :
    ∀ a ∈ scSpineArgs u,
      a ∈ scSpineArgs t ∨
      (∃ b ∈ scSpineArgs t, a ∈ scSpineArgs b) ∨
      (∃ b ∈ scSpineArgs t, SCStep b a) ∨
      (∃ g ∈ scSpineArgs t, ∃ x ∈ scSpineArgs t, a = .app g x) := by
  intro a ha
  rcases sc_spine_dichotomy h with ⟨_, hst⟩ | ⟨f, g, x, rest, _, hcall⟩
  · rcases scStepAt_mem hst a ha with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  · rcases hcall with ⟨_, hT, hU⟩ | ⟨_, hT, hU⟩
    · rw [hU] at ha
      rw [hT]
      rcases List.mem_append.mp ha with hf | hx
      · exact Or.inr (Or.inl ⟨f, by simp, hf⟩)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (by simp)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr (Or.inr (Or.inr ⟨g, by simp, x, by simp, rfl⟩))
          · exact Or.inl (by simp [hx])
    · rw [hU] at ha
      rw [hT]
      rcases List.mem_append.mp ha with hf | hx
      · exact Or.inr (Or.inl ⟨f, by simp, hf⟩)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (by simp)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (by simp)
          · exact Or.inl (by simp [hx])

/-- **THE TWIN-FIRST LAW**: a cell `C C V` that is new among the arguments — not an argument
before, not inside an argument, not a reduct of one — is `g x` with `g = C C`, `x = V`, and the
step is the S-call `S f (C C) V rest → f V (C C V) rest`: the twin `V` immediately precedes it. -/
theorem sc_twin_first {t u V : SCTerm} (h : SCStep t u)
    (hnew : .app (.app .C .C) V ∈ scSpineArgs u)
    (h1 : .app (.app .C .C) V ∉ scSpineArgs t)
    (h2 : ∀ b ∈ scSpineArgs t, .app (.app .C .C) V ∉ scSpineArgs b)
    (h3 : ∀ b ∈ scSpineArgs t, ¬ SCStep b (.app (.app .C .C) V)) :
    ∃ f rest, scSpineHead t = .S ∧ scSpineArgs t = f :: .app .C .C :: V :: rest ∧
      scSpineArgs u = scSpineArgs f ++ V :: .app (.app .C .C) V :: rest := by
  rcases sc_spine_dichotomy h with ⟨_, hst⟩ | ⟨f, g, x, rest, _, hcall⟩
  · exfalso
    rcases scStepAt_mem hst _ hnew with hh | ⟨b, hb, s⟩
    · exact h1 hh
    · exact h3 b hb s
  · rcases hcall with ⟨hS, hT, hU⟩ | ⟨_, hT, hU⟩
    · rw [hU] at hnew
      rcases List.mem_append.mp hnew with hf | hx
      · exact absurd hf (h2 f (by rw [hT]; simp))
      · rcases List.mem_cons.mp hx with hx | hx
        · exact absurd (by rw [hT, hx]; simp) h1
        · rcases List.mem_cons.mp hx with hx | hx
          · simp only [SCTerm.app.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨f, rest, hS, hT, hU⟩
          · exact absurd (by rw [hT]; simp [hx]) h1
    · exfalso
      rw [hU] at hnew
      rcases List.mem_append.mp hnew with hf | hx
      · exact h2 f (by rw [hT]; simp) hf
      · rcases List.mem_cons.mp hx with hx | hx
        · exact h1 (by rw [hT, hx]; simp)
        · rcases List.mem_cons.mp hx with hx | hx
          · exact h1 (by rw [hT, hx]; simp)
          · exact h1 (by rw [hT]; simp [hx])



-- ### Stage 387: THE INSERTING LAYER — a mill layer that pushes an item.
-- The mill reads a word with an exact copy of it as baggage, `L x (C (L x)) y ⟶⁶ x (C x) y`
-- (`sc_mill_descent`). Replace the plain layer by `scInsCell A x := S (S (C C A) C x)`: read
-- with its shadow it relaunches the rest with its shadow rebuilt from a copy of `x`, an item
-- `A` INSERTED in front of `y`, and the old shadow parked behind `y` as the register
-- `C (scInsCell A x) y`. Four fires, uniform in `x`, `y`, `A`. This is the first push gadget whose
-- junk lands BEHIND the live arguments: the copy `g y` of an S-fire lands right after `y`.

/-- A layer carrying an item `A` over the rest `x`. -/
def scInsCell (A x : SCTerm) : SCTerm := .app .S (.app (.app (.app .S (.app (.app .C .C) A)) .C) x)

/-- **THE INSERTING LAYER**: `Q (C Q) y ⟶⁴ x (C x) A y (C Q y)` with `Q = scInsCell A x`. -/
theorem sc_insert_layer (A x y : SCTerm) :
    RS.SC.StepsN 4 (.app (.app (scInsCell A x) (.app .C (scInsCell A x))) y)
      (.app (.app (.app (.app x (.app .C x)) A) y) (.app (.app .C (scInsCell A x)) y)) :=
  RS.StepsN.tail (SCStep.S_red (.app (.app (.app .S (.app (.app .C .C) A)) .C) x) (.app .C (scInsCell A x)) y)
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.S_red (.app (.app .C .C) A) .C x)))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.appL (SCStep.C_red .C A x))))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red x A (.app .C x))))
  (@RS.StepsN.refl RS.SC _))))

/-- The plain mill layer is the item-free case: `L x (C (L x)) y ⟶⁶ x (C x) y` (`sc_mill_descent`);
the inserting layer costs two fewer fires and leaves the item and a dead register. -/
theorem sc_insert_layer_steps (A x y : SCTerm) :
    RS.SC.Steps (.app (.app (scInsCell A x) (.app .C (scInsCell A x))) y)
      (.app (.app (.app (.app x (.app .C x)) A) y) (.app (.app .C (scInsCell A x)) y)) :=
  RS.StepsN.toSteps (sc_insert_layer A x y)



-- ### Stage 387: THE READ-AND-PUSH CELL, and THE FLIP.
-- Format F1: `W B J⃗` — the read word at the head, the back word `B` first, dead junk behind.
-- An OWN-REST cell `scReadPush a W' := S (C (C (C W'))) (C a)` pops itself and pushes the cell
-- `C a ·` onto `B` in four fires, leaving the stale copy of `B` behind the new back word: F1 is
-- stable (`sc_read_push`). The pushed cells are EXTERNAL-REST, `C a B'`; reading one in F1 with
-- the natural pusher `a = C (C S (C p))` relaunches `B' X (C p X)` — the stale copy lands in
-- front of the new back word (F2), three fires (`sc_pushed_read_flips`). The S-fire that copies
-- the back word places the copy right after the head's own arguments, and an external rest is
-- behind the back word before the fire, so it stays behind the copy: an external-rest cell can
-- never relaunch in F1, and no instruction ≤ 8 leaves reads a cell in F2 at all
-- (`probes/stage387_pushed_cell_read.py`). Reading what was written is the wall.

/-- The own-rest cell: pops itself, pushes `C a ·` onto the back word. -/
def scReadPush (a W' : SCTerm) : SCTerm :=
  .app (.app .S (.app .C (.app .C (.app .C W')))) (.app .C a)

/-- **READ-AND-PUSH (F1 → F1)**: `scReadPush a W' B ⟶⁴ W' (C a B) B`. -/
theorem sc_read_push (a W' B : SCTerm) :
    RS.SC.StepsN 4 (.app (scReadPush a W') B)
      (.app (.app W' (.app (.app .C a) B)) B) :=
  RS.StepsN.tail (SCStep.S_red (.app .C (.app .C (.app .C W'))) (.app .C a) B)
  (RS.StepsN.tail (SCStep.C_red (.app .C (.app .C W')) B (.app (.app .C a) B))
  (RS.StepsN.tail (SCStep.C_red (.app .C W') (.app (.app .C a) B) B)
  (RS.StepsN.tail (SCStep.C_red W' B (.app (.app .C a) B))
  (@RS.StepsN.refl RS.SC _))))

/-- Under trailing junk the same four fires happen (F1 with junk behind). -/
theorem sc_read_push_junk (a W' B : SCTerm) (J : List SCTerm) :
    RS.SC.Steps (scAppList (.app (scReadPush a W') B) J)
      (scAppList (.app (.app W' (.app (.app .C a) B)) B) J) :=
  scSteps_appList J (RS.StepsN.toSteps (sc_read_push a W' B))

/-- **THE FLIP**: reading a pushed (external-rest) cell `C a B'` in F1 with `a = C (C S (C p))`
relaunches `B'` with the stale back word in front of the new one. -/
theorem sc_pushed_read_flips (p B' X : SCTerm) :
    RS.SC.StepsN 3 (.app (.app (.app .C (.app (.app .C .S) (.app .C p))) X) B')
      (.app (.app B' X) (.app (.app .C p) X)) :=
  RS.StepsN.tail (SCStep.C_red (.app (.app .C .S) (.app .C p)) X B')
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S (.app .C p) B'))
  (RS.StepsN.tail (SCStep.S_red B' (.app .C p) X)
  (@RS.StepsN.refl RS.SC _)))



-- ### Stage 388: THE INSERTING CELL — the item stack.
-- An own-rest cell `C (C W') A` pops itself and inserts the item `A` in front of the externals in
-- two fires with no junk at all: `C (C W') A I⃗ ⟶² W' A I⃗`. A word of such cells is a program
-- that pushes constants onto the external list; the core `C` hands control to the top item
-- (`C I₁ I₂ I₃ → I₁ I₃ I₂`). Together with the spine dichotomy this exhibits the forced march
-- as a stack machine: head = program word (pop only), externals = one stack (push by insertion,
-- pop by running the top item as head). Pushing onto the program word costs a copy (twin-first),
-- and reading a pushed word flips the format (Stage 387): the second stack is the wall.

/-- The inserting cell. -/
def scInsertCell (A W' : SCTerm) : SCTerm := .app (.app .C (.app .C W')) A

/-- **INSERT**: `C (C W') A B ⟶² W' A B`, no junk. -/
theorem sc_insert_cell (A W' B : SCTerm) :
    RS.SC.StepsN 2 (.app (scInsertCell A W') B) (.app (.app W' A) B) :=
  RS.StepsN.tail (SCStep.C_red (.app .C W') A B)
  (RS.StepsN.tail (SCStep.C_red W' B A)
  (@RS.StepsN.refl RS.SC _))

/-- Under any list of further items. -/
theorem sc_insert_cell_items (A W' B : SCTerm) (I : List SCTerm) :
    RS.SC.Steps (scAppList (.app (scInsertCell A W') B) I)
      (scAppList (.app (.app W' A) B) I) :=
  scSteps_appList I (RS.StepsN.toSteps (sc_insert_cell A W' B))

/-- The core `C` hands control to the top item. -/
theorem sc_core_handoff (I₁ I₂ I₃ : SCTerm) :
    SCStep (.app (.app (.app .C I₁) I₂) I₃) (.app (.app I₁ I₃) I₂) :=
  SCStep.C_red I₁ I₂ I₃



-- ### Stage 388b: THE DESTRUCTIVE READ — reading a pushed word as a stack of symbols.
-- A pushed cell `C a B'` whose instruction is `a = C (C C p)` pops itself and lays the item `p`
-- down BEHIND the top external, in three fires with nothing copied: `C (C C p) q B' X ⟶³ B' q p X`.
-- Reading a pushed word `C a₁ (C a₂ (… K₀))` this way leaves `K₀ X pₙ … p₁`: the symbols as an
-- item stack, innermost on top — the order needed to rebuild an own-rest word from the inside
-- out. Rebuilding is blocked by the twin: each wrapping S-fire leaves a stale copy of the word
-- so far in front of the next item (ledger, Stage 388).

/-- **DESTRUCTIVE READ**: `C (C C p) q B' X ⟶³ B' q p X`. -/
theorem sc_destructive_read (p q B' X : SCTerm) :
    RS.SC.StepsN 3 (.app (.app (.app (.app .C (.app (.app .C .C) p)) q) B') X)
      (.app (.app (.app B' q) p) X) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app (.app .C .C) p) q B'))
  (RS.StepsN.tail (SCStep.appL (SCStep.appL (SCStep.C_red .C p B')))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red B' p q))
  (@RS.StepsN.refl RS.SC _)))



-- ### Stage 389: THE P/K CYCLE — pushed words that can be read back, at half speed.
-- Two-level cells `C (C a) ·`. Two formats: F1 = `W B J⃗` (back word first), F2 = `W X B J⃗`
-- (a scratch item, then the back word). Two instructions:
--   PUSH g = C S g    in F1: `C (C (C S g)) W' B ⟶⁴ W' B (g B)`     push `g` onto `B`; the stale
--                                                                  copy of `B` becomes the scratch (F2)
--   KILL = C (C S)    in F2: `C (C (C (C S))) W' X B ⟶⁵ W' B (X B)` the back word copied to the front,
--                                                                  the scratch killed as `X B` (F1)
-- `X B` fires once to `C a B rest` (`sc_killed_is_dead`). CORRECTION (Stage 399): that is a C-redex,
-- not stuck — a KILL-topped scratch sticks (as `S r B`), but a PUSH-topped one re-runs its stale
-- word (`… → rest B (g B)`). So (PUSH, KILL) is one push (`sc_pk_cycle`, 9 fires) whose junk may
-- re-execute, and pushed words — which
-- consist of PUSH- and KILL-cells — can be read back. But a PUSH-cell read in F2 pushes onto the
-- scratch, so every push must be followed by a KILL: a pushed word pushes at most one cell per
-- two cells read. THE HALVING LAW (C25 in the ledger).

/-- Two-level cell. -/
def scCell2 (a rest : SCTerm) : SCTerm := .app (.app .C (.app .C a)) rest
/-- The push instruction. -/
def scPush (g : SCTerm) : SCTerm := .app (.app .C .S) g
/-- The kill instruction. -/
def scKill : SCTerm := .app .C (.app .C .S)

/-- **PUSH (F1 → F2)**: `C (C (C S g)) W' B ⟶⁴ W' B (g B)`. -/
theorem sc_push_cell (g W' B : SCTerm) :
    RS.SC.StepsN 4 (.app (scCell2 (scPush g) W') B) (.app (.app W' B) (.app g B)) :=
  RS.StepsN.tail (SCStep.C_red (.app .C (scPush g)) W' B)
  (RS.StepsN.tail (SCStep.C_red (scPush g) B W')
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S g W'))
  (RS.StepsN.tail (SCStep.S_red W' g B)
  (@RS.StepsN.refl RS.SC _))))

/-- **KILL (F2 → F1)**: `C (C (C (C S))) W' X B ⟶⁵ W' B (X B)`. -/
theorem sc_kill_cell (W' X B : SCTerm) :
    RS.SC.StepsN 5 (.app (.app (scCell2 scKill W') X) B) (.app (.app W' B) (.app X B)) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C scKill) W' X))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red scKill X W'))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red (.app .C .S) W' X))
  (RS.StepsN.tail (SCStep.appL (SCStep.C_red .S X W'))
  (RS.StepsN.tail (SCStep.S_red W' X B)
  (@RS.StepsN.refl RS.SC _)))))

/-- **THE CYCLE**: a PUSH-cell over a KILL-cell pushes `g` and leaves the stale copy dead:
`C (C (C S g)) (C (C (C (C S))) W'') B ⟶⁹ W'' (g B) (B (g B))`. -/
theorem sc_pk_cycle (g W'' B : SCTerm) :
    RS.SC.StepsN 9 (.app (scCell2 (scPush g) (scCell2 scKill W'')) B)
      (.app (.app W'' (.app g B)) (.app B (.app g B))) :=
  RS.StepsN.trans (sc_push_cell g (scCell2 scKill W'') B) (sc_kill_cell W'' B (.app g B))

/-- The killed scratch's first fire: a two-level word applied to one argument steps to `C a B rest`.
(Not dead in general — Stage 399: for a PUSH-topped `a` this re-runs the stale word.) -/
theorem sc_killed_is_dead (a rest B : SCTerm) :
    SCStep (.app (scCell2 a rest) B) (.app (.app (.app .C a) B) rest) :=
  SCStep.C_red (.app .C a) rest B



-- ### Stage 391: THE ADVANCE LAW — how far an argument can move in one fire.
-- By the spine dichotomy a call consumes the first three spine arguments `f g x` and lays down
-- `args(f) ++ [x, g x]` (S) or `args(f) ++ [x, g]` (C) in front of the rest. So the tail behind
-- the third argument is untouched and sits behind at least two arguments; the third argument is
-- the only one that advances (to the first position after `f`'s own arguments); the second stays
-- second or is nested; the first becomes the head. Consequences used throughout Stages 385–389:
-- an argument at position ≥ 4 never becomes head in one fire; the first external after a pop
-- (the rest word) is consumed by the first S-fire that reaches anything behind it, as its `f`
-- (relaunch) or its `g` (frozen relaunch); and a copy made by `S f g x` lands right after `x`.

/-- **THE ADVANCE LAW**: a call that is not a mutation consumes exactly the first three
arguments and keeps the rest as a block behind `x` and the second argument. -/
theorem sc_advance_law {t u : SCTerm} (h : SCStep t u) (f g x : SCTerm) (rest : List SCTerm)
    (hT : scSpineArgs t = f :: g :: x :: rest)
    (hnm : ¬ scStepAt (scSpineArgs t) (scSpineArgs u)) :
    scSpineArgs u = scSpineArgs f ++ x :: .app g x :: rest ∨
    scSpineArgs u = scSpineArgs f ++ x :: g :: rest := by
  rcases sc_spine_dichotomy h with ⟨_, hst⟩ | ⟨f', g', x', rest', _, hc⟩
  · exact absurd hst hnm
  · rcases hc with ⟨_, hT', hU⟩ | ⟨_, hT', hU⟩
    · rw [hT] at hT'
      simp only [List.cons.injEq] at hT'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hT'
      exact Or.inl hU
    · rw [hT] at hT'
      simp only [List.cons.injEq] at hT'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hT'
      exact Or.inr hU



-- ### Stage 392: THE STALE-FIRST LAW over variable terms (the kernel of C25, one step).
-- Over `SCV` (variables never fire) the spine dichotomy ports verbatim. Invariant `StaleInv r b t`:
-- the spine head is an atom, the spine arguments split as `E₁ ++ var b :: E₂` with `var r ∈ E₁`
-- (the rest word ahead of the back word), and `b` occurs nowhere else. One step from such a term
-- either preserves the invariant or is one of five EVENTS: the head becomes a variable
-- (a relaunch if it is `r`, the back word running if it is `b`); the back word is nested as the
-- `g` of an S-call; the rest is frozen as the `g` of an S-call; the back word is COPIED — and then
-- the rest is the call's `f` or `g`, so the relaunch is stale-first or the rest is frozen; or the
-- back word overtakes the rest by a C-call `C f r b → f b r`.

namespace SCV
def sHead : SCV → SCV
  | .app f _ => sHead f
  | t => t
def sArgs : SCV → List SCV
  | .app f x => sArgs f ++ [x]
  | _ => []
def hasV (i : Nat) : SCV → Bool
  | .var j => i == j
  | .app f x => hasV i f || hasV i x
  | _ => false
end SCV

inductive scvStepAt : List SCV → List SCV → Prop
  | head {a a' : SCV} {l : List SCV} : SCVStep a a' → scvStepAt (a :: l) (a' :: l)
  | tail {a : SCV} {l l' : List SCV} : scvStepAt l l' → scvStepAt (a :: l) (a :: l')

theorem scvStepAt_append {l l' m : List SCV} (h : scvStepAt l l') :
    scvStepAt (l ++ m) (l' ++ m) := by
  induction h with
  | head s => exact scvStepAt.head s
  | tail _ ih => exact scvStepAt.tail ih

theorem scvStepAt_last {y y' : SCV} (l : List SCV) (h : SCVStep y y') :
    scvStepAt (l ++ [y]) (l ++ [y']) := by
  induction l with
  | nil => exact scvStepAt.head h
  | cons a l ih => exact scvStepAt.tail ih

theorem scv_spine_dichotomy {t u : SCV} (h : SCVStep t u) :
    (SCV.sHead u = SCV.sHead t ∧ scvStepAt (SCV.sArgs t) (SCV.sArgs u)) ∨
    (∃ f g x rest,
      SCV.sHead u = SCV.sHead f ∧
      ((SCV.sHead t = .S ∧ SCV.sArgs t = f :: g :: x :: rest ∧
        SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest) ∨
       (SCV.sHead t = .C ∧ SCV.sArgs t = f :: g :: x :: rest ∧
        SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest))) := by
  induction h with
  | S_red f g x =>
      refine .inr ⟨f, g, x, [], rfl, .inl ⟨rfl, ?_, ?_⟩⟩
      · show SCV.sArgs (.app (.app (.app .S f) g) x) = [f, g, x]
        simp [SCV.sArgs]
      · show SCV.sArgs (.app (.app f x) (.app g x)) = SCV.sArgs f ++ [x, .app g x]
        simp [SCV.sArgs]
  | C_red f g x =>
      refine .inr ⟨f, g, x, [], rfl, .inr ⟨rfl, ?_, ?_⟩⟩
      · show SCV.sArgs (.app (.app (.app .C f) g) x) = [f, g, x]
        simp [SCV.sArgs]
      · show SCV.sArgs (.app (.app f x) g) = SCV.sArgs f ++ [x, g]
        simp [SCV.sArgs]
  | @appL t₀ t₀' y h' ih =>
      rcases ih with ⟨hh, hargs⟩ | ⟨f, g, x, rest, hf, hcase⟩
      · exact .inl ⟨hh, scvStepAt_append hargs⟩
      · refine .inr ⟨f, g, x, rest ++ [y], hf, ?_⟩
        rcases hcase with ⟨hS, hargs, hargs'⟩ | ⟨hC, hargs, hargs'⟩
        · refine .inl ⟨hS, ?_, ?_⟩
          · show SCV.sArgs t₀ ++ [y] = f :: g :: x :: (rest ++ [y])
            rw [hargs]; rfl
          · show SCV.sArgs t₀' ++ [y] = SCV.sArgs f ++ x :: .app g x :: (rest ++ [y])
            rw [hargs']; simp
        · refine .inr ⟨hC, ?_, ?_⟩
          · show SCV.sArgs t₀ ++ [y] = f :: g :: x :: (rest ++ [y])
            rw [hargs]; rfl
          · show SCV.sArgs t₀' ++ [y] = SCV.sArgs f ++ x :: g :: (rest ++ [y])
            rw [hargs']; simp
  | appR h' =>
      exact .inl ⟨rfl, scvStepAt_last _ h'⟩

/-- Variables never step. -/
theorem scv_var_no_step {i : Nat} {u : SCV} (h : SCVStep (.var i) u) : False := by cases h

/-- Steps create no variables. -/
theorem scv_step_hasVar {i : Nat} {t u : SCV} (h : SCVStep t u) (hu : SCV.hasV i u = true) :
    SCV.hasV i t = true := by
  induction h with
  | S_red f g x =>
      simp only [SCV.hasV, Bool.or_eq_true] at hu ⊢
      rcases hu with (hf | hx) | (hg | hx) <;> simp_all
  | C_red x y z =>
      simp only [SCV.hasV, Bool.or_eq_true] at hu ⊢
      rcases hu with (hx | hz) | hy <;> simp_all
  | appL _ ih =>
      simp only [SCV.hasV, Bool.or_eq_true] at hu ⊢
      rcases hu with h1 | h2
      · exact Or.inl (ih h1)
      · exact Or.inr h2
  | appR _ ih =>
      simp only [SCV.hasV, Bool.or_eq_true] at hu ⊢
      rcases hu with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih h2)

theorem scvStepAt_mem {l l' : List SCV} (h : scvStepAt l l') :
    ∀ a ∈ l', a ∈ l ∨ ∃ b ∈ l, SCVStep b a := by
  induction h with
  | @head b b' l s =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ⟨b, List.mem_cons_self .., s⟩
      · exact Or.inl (List.mem_cons_of_mem _ ha)
  | @tail b l l' _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih a ha with h1 | ⟨c, hc, s⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, s⟩

/-- A mutation keeps length and every variable element in place. -/
theorem scvStepAt_var_fixed {l l' : List SCV} (h : scvStepAt l l') :
    ∀ (i v : Nat), l[i]? = some (SCV.var v) → l'[i]? = some (SCV.var v) := by
  induction h with
  | @head a a' l s =>
      intro i v hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact absurd s scv_var_no_step
      | succ i => simpa using hi
  | @tail a l l' _ ih =>
      intro i v hi
      cases i with
      | zero => simpa using hi
      | succ i =>
          have := ih i v (by simpa using hi)
          simpa using this

/-- A mutation never turns a non-variable into a variable. -/
theorem scvStepAt_var_back {l l' : List SCV} (h : scvStepAt l l') :
    ∀ (i v : Nat), l'[i]? = some (SCV.var v) → l[i]? = some (SCV.var v) := by
  induction h with
  | @head a a' l s =>
      intro i v hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          obtain ⟨p, q, hpq⟩ := scvStep_result_isApp s
          rw [hpq] at hi
          exact SCV.noConfusion hi
      | succ i => simpa using hi
  | @tail a l l' _ ih =>
      intro i v hi
      cases i with
      | zero => simpa using hi
      | succ i =>
          have := ih i v (by simpa using hi)
          simpa using this

theorem scv_hasVar_spineHead {b : Nat} : ∀ {f : SCV}, SCV.hasV b (SCV.sHead f) = true → SCV.hasV b f = true
  | .S, h => h
  | .C, h => h
  | .var _, h => h
  | .app f x, h => by
      simp only [SCV.sHead] at h
      simp only [SCV.hasV, Bool.or_eq_true]
      exact Or.inl (scv_hasVar_spineHead h)

theorem scv_hasVar_spineArgs {b : Nat} : ∀ {f e : SCV}, e ∈ SCV.sArgs f → SCV.hasV b e = true → SCV.hasV b f = true
  | .S, _, h, _ => by simp [SCV.sArgs] at h
  | .C, _, h, _ => by simp [SCV.sArgs] at h
  | .var _, _, h, _ => by simp [SCV.sArgs] at h
  | .app f x, e, h, he => by
      simp only [SCV.sArgs, List.mem_append, List.mem_singleton] at h
      simp only [SCV.hasV, Bool.or_eq_true]
      rcases h with h | rfl
      · exact Or.inl (scv_hasVar_spineArgs h he)
      · exact Or.inr he

theorem scv_spineHead_atom : ∀ (t : SCV), SCV.sHead t = .S ∨ SCV.sHead t = .C ∨ ∃ v, SCV.sHead t = SCV.var v
  | .S => Or.inl rfl
  | .C => Or.inr (Or.inl rfl)
  | .var v => Or.inr (Or.inr ⟨v, rfl⟩)
  | .app f _ => scv_spineHead_atom f

/-- **The stale-first invariant**: an atomic head; the rest word `var r` ahead of the back word
`var b` among the spine arguments; `b` occurs nowhere but as that one argument. -/
def StaleInv (r b : Nat) (t : SCV) : Prop :=
  (SCV.sHead t = .S ∨ SCV.sHead t = .C) ∧
  ∃ i j : Nat, i < j ∧
    (SCV.sArgs t)[i]? = some (SCV.var r) ∧
    (SCV.sArgs t)[j]? = some (SCV.var b) ∧
    (∀ e ∈ SCV.sArgs t, SCV.hasV b e = true → e = SCV.var b) ∧
    (∀ j' : Nat, (SCV.sArgs t)[j']? = some (SCV.var b) → j' = j) ∧
    SCV.hasV b (SCV.sHead t) = false

/-- The five events a step from a stale-first state can be. -/
inductive StaleEvent (r b : Nat) (t u : SCV) : Prop
  | headVar (v : Nat) (h : SCV.sHead u = SCV.var v)
  | nestB (f x : SCV) (rest : List SCV) (hS : SCV.sHead t = .S)
      (hT : SCV.sArgs t = f :: SCV.var b :: x :: rest)
  | freeze (f x : SCV) (rest : List SCV) (hS : SCV.sHead t = .S)
      (hT : SCV.sArgs t = f :: SCV.var r :: x :: rest)
  | copy (f g : SCV) (rest : List SCV) (hS : SCV.sHead t = .S)
      (hT : SCV.sArgs t = f :: g :: SCV.var b :: rest) (hr : f = SCV.var r ∨ g = SCV.var r)
  | overtake (f : SCV) (rest : List SCV) (hC : SCV.sHead t = .C)
      (hT : SCV.sArgs t = f :: SCV.var r :: SCV.var b :: rest)

theorem getElem?_app2_x (A : List SCV) (x y : SCV) (rest : List SCV) :
    (A ++ x :: y :: rest)[A.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _)]; simp
theorem getElem?_app2_y (A : List SCV) (x y : SCV) (rest : List SCV) :
    (A ++ x :: y :: rest)[A.length + 1]? = some y := by
  rw [List.getElem?_append_right (by omega)]; simp
theorem getElem?_app2_rest (A : List SCV) (x y : SCV) (rest : List SCV) (k : Nat) :
    (A ++ x :: y :: rest)[A.length + 2 + k]? = rest[k]? := by
  rw [List.getElem?_append_right (by omega)]
  rw [show A.length + 2 + k - A.length = k + 2 from by omega]
  simp

/-- Where a variable can sit in `A ++ x :: y :: rest`. -/
theorem getElem?_app2_cases (A : List SCV) (x y : SCV) (rest : List SCV) (j' : Nat) (v : SCV)
    (h : (A ++ x :: y :: rest)[j']? = some v) :
    v ∈ A ∨ v = x ∨ v = y ∨ ∃ k, j' = A.length + 2 + k ∧ rest[k]? = some v := by
  rcases Nat.lt_or_ge j' A.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at h
    exact Or.inl (List.mem_of_getElem? h)
  · rw [List.getElem?_append_right hge] at h
    generalize hm : j' - A.length = m at h
    rcases m with _ | _ | d
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact Or.inr (Or.inl h.symm)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inl h.symm))
    · simp only [List.getElem?_cons_succ] at h
      exact Or.inr (Or.inr (Or.inr ⟨d, by omega, h⟩))

theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

theorem scv_hasVar_var (b : Nat) : SCV.hasV b (SCV.var b) = true := nat_beq_self b

/-- Preservation of the invariant across a call whose copied/third argument is not `b`. -/
theorem stale_preserved {r b : Nat} {u f x y : SCV} {rest : List SCV} {k : Nat}
    (hU : SCV.sArgs u = SCV.sArgs f ++ x :: y :: rest)
    (hhead : SCV.sHead u = .S ∨ SCV.sHead u = .C)
    (hfree : SCV.hasV b (SCV.sHead u) = false)
    (hfb : SCV.hasV b f = false) (hxb : SCV.hasV b x = false) (hyb : SCV.hasV b y = false)
    (hrest : ∀ e ∈ rest, SCV.hasV b e = true → e = SCV.var b)
    (hbk : rest[k]? = some (SCV.var b))
    (honce : ∀ k', rest[k']? = some (SCV.var b) → k' = k)
    (pos : x = SCV.var r ∨ y = SCV.var r ∨ ∃ m, m < k ∧ rest[m]? = some (SCV.var r)) :
    StaleInv r b u := by
  refine ⟨hhead, ?_⟩
  have hbare : ∀ e ∈ SCV.sArgs u, SCV.hasV b e = true → e = SCV.var b := by
    intro e he hbe
    rw [hU] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · have := scv_hasVar_spineArgs he hbe; rw [hfb] at this; exact Bool.noConfusion this
    · rw [hxb] at hbe; exact Bool.noConfusion hbe
    · rw [hyb] at hbe; exact Bool.noConfusion hbe
    · exact hrest e he hbe
  have honce' : ∀ j', (SCV.sArgs u)[j']? = some (SCV.var b) → j' = (SCV.sArgs f).length + 2 + k := by
    intro j' hj'
    rw [hU] at hj'
    rcases getElem?_app2_cases _ _ _ _ _ _ hj' with hm | hvx | hvy | ⟨d, hd, hdk⟩
    · have := scv_hasVar_spineArgs hm (scv_hasVar_var b); rw [hfb] at this; exact Bool.noConfusion this
    · rw [← hvx, scv_hasVar_var] at hxb; exact Bool.noConfusion hxb
    · rw [← hvy, scv_hasVar_var] at hyb; exact Bool.noConfusion hyb
    · rw [honce d hdk] at hd; exact hd
  have hbpos : (SCV.sArgs u)[(SCV.sArgs f).length + 2 + k]? = some (SCV.var b) := by
    rw [hU, getElem?_app2_rest]; exact hbk
  rcases pos with rfl | rfl | ⟨m, hm, hmr⟩
  · exact ⟨(SCV.sArgs f).length, (SCV.sArgs f).length + 2 + k, by omega,
      by rw [hU, getElem?_app2_x], hbpos, hbare, honce', hfree⟩
  · exact ⟨(SCV.sArgs f).length + 1, (SCV.sArgs f).length + 2 + k, by omega,
      by rw [hU, getElem?_app2_y], hbpos, hbare, honce', hfree⟩
  · exact ⟨(SCV.sArgs f).length + 2 + m, (SCV.sArgs f).length + 2 + k, by omega,
      by rw [hU, getElem?_app2_rest]; exact hmr, hbpos, hbare, honce', hfree⟩

/-- **THE STALE-FIRST LAW (one step)**: from a stale-first state, a step preserves the invariant
or is one of the five events; in the COPY event the rest word is the call's `f` or `g`. -/
theorem scv_stale_first {r b : Nat} {t u : SCV} (hI : StaleInv r b t) (h : SCVStep t u) :
    StaleInv r b u ∨ StaleEvent r b t u := by
  obtain ⟨hhead, i, j, hij, hr, hb, hbare, honce, hfree⟩ := hI
  rcases scv_spine_dichotomy h with ⟨hh, hst⟩ | ⟨f, g, x, rest, hf, hcall⟩
  · -- mutation
    left
    refine ⟨by rw [hh]; exact hhead, i, j, hij, scvStepAt_var_fixed hst i r hr,
      scvStepAt_var_fixed hst j b hb, ?_, ?_, by rw [hh]; exact hfree⟩
    · intro e he hbe
      rcases scvStepAt_mem hst e he with h1 | ⟨e₀, he₀, s⟩
      · exact hbare e h1 hbe
      · have := hbare e₀ he₀ (scv_step_hasVar s hbe)
        subst this
        exact absurd s scv_var_no_step
    · intro j' hj'
      exact honce j' (scvStepAt_var_back hst j' b hj')
  · -- call
    have hTS : SCV.sArgs t = f :: g :: x :: rest := by
      rcases hcall with ⟨_, hT, _⟩ | ⟨_, hT, _⟩ <;> exact hT
    rw [hTS] at hr hb hbare honce
    rcases scv_spineHead_atom f with hfS | hfC | ⟨v, hv⟩
    rotate_left 2
    · exact Or.inr (StaleEvent.headVar v (by rw [hf, hv]))
    all_goals
      have hheadu : SCV.sHead u = .S ∨ SCV.sHead u = .C := by
        rw [hf]; first | exact Or.inl hfS | exact Or.inr hfC
      rcases j with _ | _ | _ | k
      · -- j = 0: f = var b, its head is var b
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        exact Or.inr (StaleEvent.headVar b (by rw [hf, hb]; rfl))
      · -- j = 1: g = var b, i = 0
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        rcases hcall with ⟨hS, _, _⟩ | ⟨hC, _, _⟩
        · exact Or.inr (StaleEvent.nestB f x rest hS (by rw [hTS, hb]))
        · exact Or.inr (StaleEvent.headVar r (by rw [hf, hr]; rfl))
      · -- j = 2: x = var b
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hcall with ⟨hS, _, _⟩ | ⟨hC, _, _⟩
        · refine Or.inr (StaleEvent.copy f g rest hS (by rw [hTS, hb]) ?_)
          rcases hi01 with rfl | rfl
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; exact Or.inl hr
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr; exact Or.inr hr
        · rcases hi01 with rfl | rfl
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
            exact Or.inr (StaleEvent.headVar r (by rw [hf, hr]; rfl))
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
            exact Or.inr (StaleEvent.overtake f rest hC (by rw [hTS, hr, hb]))
      · -- j = k + 3: b in rest
        simp only [List.getElem?_cons_succ] at hb
        have hfb : SCV.hasV b f = false := by
          cases hh : SCV.hasV b f
          · rfl
          · have := hbare f (by simp) hh; subst this
            have := honce 0 (by simp); omega
        have hgb : SCV.hasV b g = false := by
          cases hh : SCV.hasV b g
          · rfl
          · have := hbare g (by simp) hh; subst this
            have := honce 1 (by simp); omega
        have hxb : SCV.hasV b x = false := by
          cases hh : SCV.hasV b x
          · rfl
          · have := hbare x (by simp) hh; subst this
            have := honce 2 (by simp); omega
        have hrest : ∀ e ∈ rest, SCV.hasV b e = true → e = SCV.var b :=
          fun e he hbe => hbare e (by simp [he]) hbe
        have honce_rest : ∀ k', rest[k']? = some (SCV.var b) → k' = k := by
          intro k' hk'
          have := honce (k' + 3) (by simpa using hk')
          omega
        have hfreeu : SCV.hasV b (SCV.sHead u) = false := by
          rw [hf]
          cases hh : SCV.hasV b (SCV.sHead f)
          · rfl
          · have := scv_hasVar_spineHead hh; rw [hfb] at this; exact Bool.noConfusion this
        rcases i with _ | _ | _ | m
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
          exact Or.inr (StaleEvent.headVar r (by rw [hf, hr]; rfl))
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
          rcases hcall with ⟨hS, _, _⟩ | ⟨hC, _, hU⟩
          · exact Or.inr (StaleEvent.freeze f x rest hS (by rw [hTS, hr]))
          · exact Or.inl (stale_preserved hU hheadu hfreeu hfb hxb hgb hrest hb honce_rest
              (Or.inr (Or.inl hr)))
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
          rcases hcall with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
          · exact Or.inl (stale_preserved hU hheadu hfreeu hfb hxb
              (by simp only [SCV.hasV, hgb, hxb, Bool.or_self]) hrest hb honce_rest (Or.inl hr))
          · exact Or.inl (stale_preserved hU hheadu hfreeu hfb hxb hgb hrest hb honce_rest (Or.inl hr))
        · simp only [List.getElem?_cons_succ] at hr
          have hmk : m < k := by omega
          rcases hcall with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
          · exact Or.inl (stale_preserved hU hheadu hfreeu hfb hxb
              (by simp only [SCV.hasV, hgb, hxb, Bool.or_self]) hrest hb honce_rest (Or.inr (Or.inr ⟨m, hmk, hr⟩)))
          · exact Or.inl (stale_preserved hU hheadu hfreeu hfb hxb hgb hrest hb honce_rest
              (Or.inr (Or.inr ⟨m, hmk, hr⟩)))



-- ### Stage 393: THE STALE-FIRST LAW, iterated — and NO GROWTH AT RELAUNCH.
-- Along any reduction from a stale-first state the invariant holds up to the FIRST event, which
-- is one of the five (`scv_stale_first_steps`). And a relaunch — a step whose new head is the
-- rest word — from a stale-first state hands the rest a first argument that is the back word
-- itself or a term free of it (`scv_relaunch_first_arg`): the back word is never handed back
-- grown. With the copy event (`f = r`: the stale copy first; `g = r`: the rest frozen with the
-- back word as it was) this is the halving law's kernel: growth of the back word inside a read
-- can only be seen by a rest word that was overtaken or frozen, which (advance law) is buried
-- behind the copies it would have to run to come back.

/-- Multi-step stale-first: the invariant holds until the first event. -/
theorem scv_stale_first_steps {r b : Nat} : ∀ {t u : SCV}, StaleInv r b t → RS.SCV.Steps t u →
    StaleInv r b u ∨
    ∃ w w', RS.SCV.Steps t w ∧ StaleInv r b w ∧ SCVStep w w' ∧ StaleEvent r b w w' ∧ RS.SCV.Steps w' u := by
  intro t u hI h
  refine RS.Steps.rec (A := RS.SCV)
    (motive := fun t u _ => StaleInv r b t → StaleInv r b u ∨
      ∃ w w', RS.SCV.Steps t w ∧ StaleInv r b w ∧ SCVStep w w' ∧ StaleEvent r b w w' ∧ RS.SCV.Steps w' u)
    ?_ ?_ h hI
  · intro a hI; exact Or.inl hI
  · intro a w u s rest ih hI
    rcases scv_stale_first hI s with hw | hev
    · rcases ih hw with hu | ⟨w₁, w₁', h1, h2, h3, h4, h5⟩
      · exact Or.inl hu
      · exact Or.inr ⟨w₁, w₁', RS.Steps.tail s h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨a, w, RS.Steps.refl a, hI, s, hev, rest⟩

/-- **NO GROWTH AT RELAUNCH**: a step from a stale-first state whose new head is the rest word
gives the rest a first argument that is `var b` or free of `b`. -/
theorem scv_relaunch_first_arg {r b : Nat} {t u : SCV} (hI : StaleInv r b t) (h : SCVStep t u)
    (hr : SCV.sHead u = SCV.var r) :
    ∃ x rest, SCV.sArgs u = x :: rest ∧ (x = SCV.var b ∨ SCV.hasV b x = false) := by
  obtain ⟨hhead, i, j, hij, hri, hbj, hbare, honce, hfree⟩ := hI
  rcases scv_spine_dichotomy h with ⟨hh, _⟩ | ⟨f, g, x, rest, hf, hcall⟩
  · exfalso
    rw [hh] at hr
    rcases hhead with h1 | h1 <;> rw [h1] at hr <;> exact SCV.noConfusion hr
  · have hTS : SCV.sArgs t = f :: g :: x :: rest := by
      rcases hcall with ⟨_, hT, _⟩ | ⟨_, hT, _⟩ <;> exact hT
    have hfmem : f ∈ SCV.sArgs t := by rw [hTS]; simp
    have hxmem : x ∈ SCV.sArgs t := by rw [hTS]; simp
    -- the new argument list is sArgs f ++ x :: _ :: rest
    have hU : ∃ y, SCV.sArgs u = SCV.sArgs f ++ x :: y :: rest := by
      rcases hcall with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
      · exact ⟨_, hU⟩
      · exact ⟨_, hU⟩
    obtain ⟨y, hUy⟩ := hU
    cases hA : SCV.sArgs f with
    | nil =>
        refine ⟨x, y :: rest, by rw [hUy, hA]; rfl, ?_⟩
        cases hxb : SCV.hasV b x
        · exact Or.inr rfl
        · exact Or.inl (hbare x hxmem hxb)
    | cons z zs =>
        refine ⟨z, zs ++ x :: y :: rest, by rw [hUy, hA]; rfl, ?_⟩
        cases hzb : SCV.hasV b z
        · exact Or.inr rfl
        · exfalso
          have hzmem : z ∈ SCV.sArgs f := by rw [hA]; simp
          have := hbare f hfmem (scv_hasVar_spineArgs hzmem hzb)
          rw [this] at hA
          have hnil : SCV.sArgs (SCV.var b) = [] := rfl
          rw [hnil] at hA
          cases hA



-- ### Stage 394: THE BURIED LAW — two data items ahead of the rest are never cleared.
-- A DATA item is a spine argument containing the back word `b`. Let `p` be the index of the first
-- spine argument containing the rest word `r`. `Buried r b t`: the head is an atom and at least
-- two data items sit at indices below `p`. A step whose callee (the call's first argument) is a
-- program — free of `b`, with an atomic head — preserves `Buried`, and a buried state never has
-- `var r` as its head: the rest cannot be relaunched without running data. Together with the
-- stale-first law (Stages 392–393) this is the halving law's mechanism: a push while the rest is
-- ahead relaunches stale-first or freezes the rest; a push after the back word overtook the rest
-- buries it.

/-- Non-erasure: a step preserves every variable occurrence. -/
theorem scv_step_hasV_iff {i : Nat} {t u : SCV} (h : SCVStep t u) : SCV.hasV i u = SCV.hasV i t := by
  induction h with
  | S_red f g x =>
      simp only [SCV.hasV]
      cases SCV.hasV i f <;> cases SCV.hasV i g <;> cases SCV.hasV i x <;> rfl
  | C_red x y z =>
      simp only [SCV.hasV]
      cases SCV.hasV i x <;> cases SCV.hasV i y <;> cases SCV.hasV i z <;> rfl
  | appL _ ih => simp only [SCV.hasV]; rw [ih]
  | appR _ ih => simp only [SCV.hasV]; rw [ih]

/-- A mutation keeps every variable-containment fact in place. -/
theorem scvStepAt_hasV {l l' : List SCV} (h : scvStepAt l l') :
    l'.length = l.length ∧ ∀ (n i : Nat) (e' : SCV), l'[n]? = some e' →
      ∃ e, l[n]? = some e ∧ SCV.hasV i e' = SCV.hasV i e := by
  induction h with
  | @head a a' l s =>
      refine ⟨rfl, ?_⟩
      intro n i e' hn
      cases n with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
          exact ⟨a, rfl, hn ▸ scv_step_hasV_iff s⟩
      | succ n => exact ⟨e', by rw [List.getElem?_cons_succ]; rw [List.getElem?_cons_succ] at hn; exact hn, rfl⟩
  | @tail a l l' _ ih =>
      refine ⟨by simp only [List.length_cons, ih.1], ?_⟩
      intro n i e' hn
      cases n with
      | zero => exact ⟨e', by rw [List.getElem?_cons_zero] at hn ⊢; exact hn, rfl⟩
      | succ n =>
          rw [List.getElem?_cons_succ] at hn
          obtain ⟨e, he, hh⟩ := ih.2 n i e' hn
          exact ⟨e, by rw [List.getElem?_cons_succ]; exact he, hh⟩

/-- Count of data items among the first `n` arguments. -/
def SCV.dcount (b : Nat) : List SCV → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | e :: l, n + 1 => (SCV.hasV b e).toNat + SCV.dcount b l n

/-- **Buried**: an atomic head; the first `p` arguments are free of `r`, the `p`-th contains `r`,
and at least two of the first `p` contain `b`. -/
def Buried (r b : Nat) (t : SCV) : Prop :=
  (SCV.sHead t = .S ∨ SCV.sHead t = .C) ∧
  ∃ p : Nat, (∀ n < p, ∀ e, (SCV.sArgs t)[n]? = some e → SCV.hasV r e = false) ∧
    (∃ e, (SCV.sArgs t)[p]? = some e ∧ SCV.hasV r e = true) ∧
    2 ≤ SCV.dcount b (SCV.sArgs t) p

theorem scv_dcount_zero_of_free (b : Nat) : ∀ (A : List SCV), (∀ e ∈ A, SCV.hasV b e = false) → SCV.dcount b A A.length = 0
  | [], _ => rfl
  | e :: A, h => by
      simp only [List.length_cons, SCV.dcount]
      rw [h e (List.mem_cons_self ..), scv_dcount_zero_of_free b A (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
      rfl

theorem scv_dcount_append_cons2 (b : Nat) : ∀ (A : List SCV) (x y : SCV) (rest : List SCV) (k : Nat),
    SCV.dcount b (A ++ x :: y :: rest) (A.length + (k + 2)) =
      SCV.dcount b A A.length + ((SCV.hasV b x).toNat + ((SCV.hasV b y).toNat + SCV.dcount b rest k))
  | [], x, y, rest, k => by simp only [List.nil_append, List.length_nil, Nat.zero_add, SCV.dcount]
  | e :: A, x, y, rest, k => by
      simp only [List.cons_append, List.length_cons]
      rw [show A.length + 1 + (k + 2) = (A.length + (k + 2)) + 1 from by omega]
      simp only [SCV.dcount]
      rw [scv_dcount_append_cons2 b A x y rest k]; omega

theorem scv_dcount_cons3 (b : Nat) (f g x : SCV) (rest : List SCV) (k : Nat) :
    SCV.dcount b (f :: g :: x :: rest) (k + 3) =
      (SCV.hasV b f).toNat + ((SCV.hasV b g).toNat + ((SCV.hasV b x).toNat + SCV.dcount b rest k)) := by
  simp only [SCV.dcount]

/-- dcount only depends on containment, position by position. -/
theorem scv_dcount_congr (b : Nat) : ∀ (l l' : List SCV) (n : Nat),
    l'.length = l.length →
    (∀ (m : Nat) (e' : SCV), l'[m]? = some e' → ∃ e, l[m]? = some e ∧ SCV.hasV b e' = SCV.hasV b e) →
    SCV.dcount b l' n = SCV.dcount b l n
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp only [List.length_cons, List.length_nil] at h; exact absurd h (Nat.succ_ne_zero _)
  | _ :: _, [], _, h, _ => by simp only [List.length_cons, List.length_nil] at h; exact absurd h.symm (Nat.succ_ne_zero _)
  | e :: l, e' :: l', 0, _, _ => rfl
  | e :: l, e' :: l', n + 1, hlen, hc => by
      simp only [SCV.dcount]
      obtain ⟨e₀, he₀, hh⟩ := hc 0 e' rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he₀
      subst he₀
      simp only [List.length_cons] at hlen
      rw [hh, scv_dcount_congr b l l' n (Nat.succ.inj hlen)
        (fun m e'' hm => by
          obtain ⟨e₁, he₁, hh₁⟩ := hc (m + 1) e'' (by rw [List.getElem?_cons_succ]; exact hm)
          rw [List.getElem?_cons_succ] at he₁
          exact ⟨e₁, he₁, hh₁⟩)]

/-- Where an index falls in `A ++ x :: y :: rest`. -/
theorem getElem?_app2_index (A : List SCV) (x y : SCV) (rest : List SCV) (n : Nat) (e : SCV)
    (h : (A ++ x :: y :: rest)[n]? = some e) :
    (n < A.length ∧ e ∈ A) ∨ (n = A.length ∧ e = x) ∨ (n = A.length + 1 ∧ e = y) ∨
      ∃ m, n = A.length + 2 + m ∧ rest[m]? = some e := by
  rcases Nat.lt_or_ge n A.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at h
    exact Or.inl ⟨hlt, List.mem_of_getElem? h⟩
  · rw [List.getElem?_append_right hge] at h
    generalize hm : n - A.length = m at h
    rcases m with _ | _ | d
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨by omega, h.symm⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨by omega, h.symm⟩))
    · simp only [List.getElem?_cons_succ] at h
      exact Or.inr (Or.inr (Or.inr ⟨d, by omega, h⟩))

theorem bool_toNat_or_ge (a c : Bool) : a.toNat ≤ (a || c).toNat := by
  cases a <;> cases c <;> decide

/-- **THE BURIED LAW (one step)**: a step whose callee is a program preserves `Buried`. -/
theorem scv_buried_step {r b : Nat} {t u : SCV} (hB : Buried r b t) (h : SCVStep t u)
    (hcallee : ∀ f g x rest, SCV.sArgs t = f :: g :: x :: rest →
        (SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest ∨ SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest) →
        SCV.hasV b f = false ∧ (SCV.sHead f = .S ∨ SCV.sHead f = .C)) :
    Buried r b u := by
  obtain ⟨hhead, p, hfree, ⟨er, her, hrr⟩, hcnt⟩ := hB
  rcases scv_spine_dichotomy h with ⟨hh, hst⟩ | ⟨f, g, x, rest, hf, hcall⟩
  · obtain ⟨hlen, hpos⟩ := scvStepAt_hasV hst
    refine ⟨by rw [hh]; exact hhead, p, ?_, ?_, ?_⟩
    · intro n hn e he
      obtain ⟨e₀, he₀, hh₀⟩ := hpos n r e he
      rw [hh₀]; exact hfree n hn e₀ he₀
    · have hlt : p < (SCV.sArgs u).length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.mp her).1
      have he' : (SCV.sArgs u)[p]? = some ((SCV.sArgs u)[p]) := List.getElem?_eq_getElem hlt
      obtain ⟨e₀, he₀, hh₀⟩ := hpos p r _ he'
      rw [her] at he₀
      simp only [Option.some.injEq] at he₀
      subst he₀
      exact ⟨_, he', by rw [hh₀]; exact hrr⟩
    · rw [scv_dcount_congr b (SCV.sArgs t) (SCV.sArgs u) p hlen (fun m e' hm => hpos m b e' hm)]
      exact hcnt
  · have hTS : SCV.sArgs t = f :: g :: x :: rest := by
      rcases hcall with ⟨_, hT, _⟩ | ⟨_, hT, _⟩ <;> exact hT
    have hUor : SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest ∨ SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest := by
      rcases hcall with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
      · exact Or.inl hU
      · exact Or.inr hU
    obtain ⟨hfb, hfhead⟩ := hcallee f g x rest hTS hUor
    rw [hTS] at hfree her hcnt
    -- p ≥ 3: otherwise f or g must carry b twice among two slots, contradicting hfb
    have hp3 : 3 ≤ p := by
      rcases p with _ | _ | _ | k
      · simp only [SCV.dcount] at hcnt; omega
      · simp only [SCV.dcount] at hcnt
        rw [hfb] at hcnt
        simp only [Bool.toNat_false, Nat.zero_add] at hcnt
        omega
      · simp only [SCV.dcount, Nat.add_zero] at hcnt
        rw [hfb] at hcnt
        have := Bool.toNat_le (SCV.hasV b g)
        simp only [Bool.toNat_false, Nat.zero_add] at hcnt
        omega
      · omega
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    have hfr : SCV.hasV r f = false := hfree 0 (by omega) f rfl
    have hgr : SCV.hasV r g = false := hfree 1 (by omega) g rfl
    have hxr : SCV.hasV r x = false := hfree 2 (by omega) x rfl
    have hrestr : ∀ m < k, ∀ e, rest[m]? = some e → SCV.hasV r e = false :=
      fun m hm e he => hfree (m + 3) (by omega) e (by simpa using he)
    simp only [List.getElem?_cons_succ] at her
    rw [scv_dcount_cons3, hfb] at hcnt
    simp only [Bool.toNat_false, Nat.zero_add] at hcnt
    -- the new state
    have hheadu : SCV.sHead u = .S ∨ SCV.sHead u = .C := by rw [hf]; exact hfhead
    have hAfree : ∀ e ∈ SCV.sArgs f, SCV.hasV b e = false := by
      intro e he
      cases hh : SCV.hasV b e
      · rfl
      · have := scv_hasVar_spineArgs he hh; rw [hfb] at this; exact Bool.noConfusion this
    have hArfree : ∀ e ∈ SCV.sArgs f, SCV.hasV r e = false := by
      intro e he
      cases hh : SCV.hasV r e
      · rfl
      · have := scv_hasVar_spineArgs he hh; rw [hfr] at this; exact Bool.noConfusion this
    have hA0 : SCV.dcount b (SCV.sArgs f) (SCV.sArgs f).length = 0 := scv_dcount_zero_of_free b _ hAfree
    -- generic finish for y ∈ {g x, g}
    have finish : ∀ y, SCV.sArgs u = SCV.sArgs f ++ x :: y :: rest → SCV.hasV r y = false →
        (SCV.hasV b g).toNat ≤ (SCV.hasV b y).toNat → Buried r b u := by
      intro y hU hyr hyb
      refine ⟨hheadu, (SCV.sArgs f).length + (k + 2), ?_, ?_, ?_⟩
      · intro n hn e he
        rw [hU] at he
        rcases getElem?_app2_index _ _ _ _ _ _ he with ⟨_, hm⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨m, hnm, hme⟩
        · exact hArfree e hm
        · exact hxr
        · exact hyr
        · exact hrestr m (by omega) e hme
      · refine ⟨er, ?_, hrr⟩
        rw [hU, show (SCV.sArgs f).length + (k + 2) = (SCV.sArgs f).length + 2 + k from by omega,
          getElem?_app2_rest]
        exact her
      · rw [hU, scv_dcount_append_cons2, hA0]
        omega
    rcases hUor with hU | hU
    · exact finish _ hU (by simp only [SCV.hasV, hgr, hxr, Bool.or_self]) (by simp only [SCV.hasV]; exact bool_toNat_or_ge _ _)
    · exact finish _ hU hgr (Nat.le_refl _)

/-- A buried state's head is never the rest word. -/
theorem scv_buried_not_relaunched {r b : Nat} {t : SCV} (hB : Buried r b t) : SCV.sHead t ≠ SCV.var r := by
  rcases hB.1 with h | h <;> rw [h] <;> exact fun h' => SCV.noConfusion h'

/-- A step is a PROGRAM CALL if, whenever it is a call, its callee is free of `b` with an atomic
head. -/
def ProgramStep (b : Nat) (t u : SCV) : Prop :=
  ∀ f g x rest, SCV.sArgs t = f :: g :: x :: rest →
    (SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest ∨ SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest) →
    SCV.hasV b f = false ∧ (SCV.sHead f = .S ∨ SCV.sHead f = .C)

/-- **THE BURIED LAW (iterated)**: along a run of program steps, a buried rest stays buried, so it
is never relaunched. -/
theorem scv_buried_steps {r b : Nat} : ∀ {t u : SCV}, Buried r b t → RS.SCV.Steps t u →
    (∀ w w', RS.SCV.Steps t w → SCVStep w w' → RS.SCV.Steps w' u → ProgramStep b w w') →
    Buried r b u := by
  intro t u hB h
  refine RS.Steps.rec (A := RS.SCV)
    (motive := fun t u _ => Buried r b t →
      (∀ w w', RS.SCV.Steps t w → SCVStep w w' → RS.SCV.Steps w' u → ProgramStep b w w') → Buried r b u)
    ?_ ?_ h hB
  · intro a hB _; exact hB
  · intro a w u s rest ih hB hP
    have hw : Buried r b w := scv_buried_step hB s (hP a w (RS.Steps.refl a) s rest)
    exact ih hw (fun w₁ w₁' h1 h2 h3 => hP w₁ w₁' (RS.Steps.tail s h1) h2 h3)



-- ### Stage 395: GROWN items and CLEAN states — the residual of C25 isolated to latent carriers.
-- A GROWN argument is a program head over the back word: it contains `b`, not `r`, and its spine
-- head is an atom. A state is CLEAN when its head is an atom, no argument is grown, and every
-- r-headed argument (a frozen carrier `r Y⃗`) has an ungrown first argument. Then:
--   `scv_clean_relaunch`  a relaunch from a clean state hands the rest an ungrown first argument;
--   `scv_clean_call`      a call from a clean state whose callee is a program free of `r` lands in a
--                         clean state or in a buried one (a grown item is born only as `g x` behind
--                         the copied data item `x`, and both sit ahead of every argument holding `r`);
--   `scv_buried_steps`    buried is absorbing (Stage 394).
-- The single uncovered case is a call whose callee is a program CONTAINING the rest — a latent
-- carrier such as `C r` — copying a data item. Its impossibility is the own-origin order.

/-- Grown: a program head over the back word. -/
def SCV.grown (r b : Nat) (e : SCV) : Prop :=
  SCV.hasV b e = true ∧ SCV.hasV r e = false ∧ (SCV.sHead e = .S ∨ SCV.sHead e = .C)

instance (r b : Nat) (e : SCV) : Decidable (SCV.grown r b e) := by
  unfold SCV.grown; infer_instance

/-- First occurrence of the rest word in a list, if any. -/
theorem scv_first_r (r : Nat) : ∀ (l : List SCV),
    (∀ e ∈ l, SCV.hasV r e = false) ∨
    ∃ (k : Nat) (e : SCV), l[k]? = some e ∧ SCV.hasV r e = true ∧ ∀ m < k, ∀ e', l[m]? = some e' → SCV.hasV r e' = false
  | [] => Or.inl (fun e he => by simp at he)
  | a :: l => by
      cases ha : SCV.hasV r a with
      | true => exact Or.inr ⟨0, a, rfl, ha, fun m hm => by omega⟩
      | false =>
          rcases scv_first_r r l with hl | ⟨k, e, hk, he, hm⟩
          · left
            intro e he'
            rcases List.mem_cons.mp he' with rfl | he'
            · exact ha
            · exact hl e he'
          · right
            refine ⟨k + 1, e, by rw [List.getElem?_cons_succ]; exact hk, he, ?_⟩
            intro m hmk e' hm'
            cases m with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hm'; subst hm'; exact ha
            | succ m => rw [List.getElem?_cons_succ] at hm'; exact hm m (by omega) e' hm'

/-- Clean. -/
def Clean (r b : Nat) (t : SCV) : Prop :=
  (SCV.sHead t = .S ∨ SCV.sHead t = .C) ∧
  (∀ e ∈ SCV.sArgs t, ¬ SCV.grown r b e) ∧
  (∀ e ∈ SCV.sArgs t, SCV.sHead e = SCV.var r → ∀ y ys, SCV.sArgs e = y :: ys → ¬ SCV.grown r b y)

theorem scv_call_mem {f x y : SCV} {rest : List SCV} {e : SCV}
    (he : e ∈ SCV.sArgs f ++ x :: y :: rest) :
    e ∈ SCV.sArgs f ∨ e = x ∨ e = y ∨ e ∈ rest := by
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- A term whose spine head is a variable and which is not that bare variable has a first argument. -/
theorem scv_sArgs_of_varhead : ∀ (e : SCV) (v : Nat), SCV.sHead e = SCV.var v → e ≠ SCV.var v →
    ∃ y ys, SCV.sArgs e = y :: ys
  | .S, v, h, _ => SCV.noConfusion h
  | .C, v, h, _ => SCV.noConfusion h
  | .var w, v, h, hne => absurd h hne
  | .app f x, v, h, _ => by
      simp only [SCV.sHead] at h
      simp only [SCV.sArgs]
      rcases (show f = SCV.var v ∨ f ≠ SCV.var v from Decidable.em _) with hf | hf
      · subst hf; exact ⟨x, [], rfl⟩
      · obtain ⟨y, ys, hys⟩ := scv_sArgs_of_varhead f v h hf
        exact ⟨y, ys ++ [x], by rw [hys]; rfl⟩

/-- The spine head of a subterm's argument: `sHead (app f x) = sHead f`. -/
theorem scv_sHead_app (f x : SCV) : SCV.sHead (.app f x) = SCV.sHead f := rfl

/-- **UNGROWN RELAUNCH**: a step from a clean state whose new head is the rest word gives the
rest a first argument that is not grown. -/
theorem scv_clean_relaunch {r b : Nat} {t u : SCV} (hC : Clean r b t) (h : SCVStep t u)
    (hr : SCV.sHead u = SCV.var r) :
    ∀ x rest, SCV.sArgs u = x :: rest → ¬ SCV.grown r b x := by
  intro x rest hU hx
  obtain ⟨hhead, hng, hfr⟩ := hC
  rcases scv_spine_dichotomy h with ⟨hh, _⟩ | ⟨f, g, x', rest', hf, hcall⟩
  · rw [hh] at hr
    rcases hhead with h1 | h1 <;> rw [h1] at hr <;> exact SCV.noConfusion hr
  · have hTS : SCV.sArgs t = f :: g :: x' :: rest' := by
      rcases hcall with ⟨_, hT, _⟩ | ⟨_, hT, _⟩ <;> exact hT
    have hfmem : f ∈ SCV.sArgs t := by rw [hTS]; exact List.mem_cons_self ..
    have hfhead : SCV.sHead f = SCV.var r := by rw [← hf]; exact hr
    have hU' : ∃ y, SCV.sArgs u = SCV.sArgs f ++ x' :: y :: rest' := by
      rcases hcall with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
      · exact ⟨_, hU⟩
      · exact ⟨_, hU⟩
    obtain ⟨y, hUy⟩ := hU'
    cases hA : SCV.sArgs f with
    | nil =>
        -- f is the bare rest; the first argument is x'
        rw [hUy, hA] at hU
        simp only [List.nil_append, List.cons.injEq] at hU
        obtain ⟨hxx, _⟩ := hU
        subst hxx
        exact hng _ (by rw [hTS]; simp) hx
    | cons z zs =>
        -- f is a frozen carrier; the first argument is its own first argument z
        rw [hUy, hA] at hU
        simp only [List.cons_append, List.cons.injEq] at hU
        obtain ⟨hxz, _⟩ := hU
        subst hxz
        exact hfr f hfmem hfhead _ zs hA hx

/-- A step never makes a term grown. -/
theorem scv_step_not_grown {r b : Nat} {e e' : SCV} (s : SCVStep e e') (hne : ¬ SCV.grown r b e) :
    ¬ SCV.grown r b e' := by
  intro hg
  obtain ⟨hb, hr, hh⟩ := hg
  rw [scv_step_hasV_iff s] at hb hr
  apply hne
  refine ⟨hb, hr, ?_⟩
  -- the head of e is an atom: a variable-headed term has no root step, so its head survives;
  -- an atom-headed term's head may change to another atom or a variable under a root S/C step
  -- only through its callee f — but then hasV of f... we use: if sHead e were a variable v, then
  -- e has no root redex and every step is internal, keeping the head.
  rcases scv_spineHead_atom e with h1 | h1 | ⟨v, hv⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    -- a var-headed term steps only internally, so sHead e' = var v, contradicting hh
    have : SCV.sHead e' = SCV.var v := by
      clear hne hb hr hh
      induction s with
      | S_red f g x => simp [SCV.sHead] at hv
      | C_red x y z => simp [SCV.sHead] at hv
      | @appL t t' u s ih => exact ih (by simpa [SCV.sHead] using hv)
      | appR _ => simpa [SCV.sHead] using hv
    rw [this] at hh
    rcases hh with h2 | h2 <;> exact SCV.noConfusion h2

/-- **CLEAN CALL**: a call from a clean state whose callee is a program free of `r` lands in a
clean state or a buried one. -/
theorem scv_clean_call {r b : Nat} {t u : SCV} (hC : Clean r b t)
    (f g x : SCV) (rest : List SCV) (hT : SCV.sArgs t = f :: g :: x :: rest)
    (hU : SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest ∨ SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest)
    (hfh : SCV.sHead u = SCV.sHead f)
    (hfb : SCV.hasV b f = false) (hfr : SCV.hasV r f = false)
    (hfa : SCV.sHead f = .S ∨ SCV.sHead f = .C) :
    Clean r b u ∨ Buried r b u ∨ (∀ e ∈ SCV.sArgs u, SCV.hasV r e = false) := by
  obtain ⟨hhead, hng, hfrz⟩ := hC
  have hAfree : ∀ e ∈ SCV.sArgs f, SCV.hasV b e = false ∧ SCV.hasV r e = false := by
    intro e he
    constructor
    · cases hh : SCV.hasV b e
      · rfl
      · have := scv_hasVar_spineArgs he hh; rw [hfb] at this; exact Bool.noConfusion this
    · cases hh : SCV.hasV r e
      · rfl
      · have := scv_hasVar_spineArgs he hh; rw [hfr] at this; exact Bool.noConfusion this
  have hheadu : SCV.sHead u = .S ∨ SCV.sHead u = .C := by rw [hfh]; exact hfa
  have hgmem : g ∈ SCV.sArgs t := by rw [hT]; simp
  have hxmem : x ∈ SCV.sArgs t := by rw [hT]; simp
  -- the C-call and the S-call with an ungrown g x are clean; the S-call with a grown g x is buried
  rcases hU with hU | hU
  · -- S-call
    rcases (show SCV.grown r b (.app g x) ∨ ¬ SCV.grown r b (.app g x) from Decidable.em _) with hgx | hgx
    · -- grown g x: x carries b and neither g nor x carries r; every r-holder is in rest
      obtain ⟨hbgx, hrgx, hhgx⟩ := hgx
      simp only [SCV.hasV, Bool.or_eq_true] at hbgx
      have hrg : SCV.hasV r g = false := by
        cases hh : SCV.hasV r g
        · rfl
        · simp [SCV.hasV, hh] at hrgx
      have hrx : SCV.hasV r x = false := by
        cases hh : SCV.hasV r x
        · rfl
        · simp [SCV.hasV, hh] at hrgx
      have hbx : SCV.hasV b x = true := by
        rcases hbgx with hbg | hbx
        · -- g carries b but is ungrown at t: it is var-headed or carries r; with hrg it is var-headed,
          -- and then g x is var-headed, not grown
          exfalso
          have hgng := hng g hgmem
          rcases scv_spineHead_atom g with h1 | h1 | ⟨v, hv⟩
          · exact hgng ⟨hbg, hrg, Or.inl h1⟩
          · exact hgng ⟨hbg, hrg, Or.inr h1⟩
          · rw [scv_sHead_app, hv] at hhgx
            rcases hhgx with h2 | h2 <;> exact SCV.noConfusion h2
        · exact hbx
      -- Buried with p = the first r-holder in rest, or Dead if there is none
      rcases scv_first_r r rest with hdead | ⟨k, er, hk, her, hkm⟩
      · right; right
        intro e he
        rw [hU] at he
        rcases scv_call_mem he with hA | rfl | rfl | hR
        · exact (hAfree e hA).2
        · exact hrx
        · simp only [SCV.hasV, hrg, hrx]; rfl
        · exact hdead e hR
      · right; left
        refine ⟨hheadu, (SCV.sArgs f).length + 2 + k, ?_, ⟨er, ?_, her⟩, ?_⟩
        · intro n hn e he
          rw [hU] at he
          rcases getElem?_app2_index _ _ _ _ _ _ he with ⟨_, hm⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨m, hnm, hme⟩
          · exact (hAfree e hm).2
          · exact hrx
          · simp only [SCV.hasV, hrg, hrx]; rfl
          · exact hkm m (by omega) e hme
        · rw [hU, getElem?_app2_rest]; exact hk
        · rw [hU, show (SCV.sArgs f).length + 2 + k = (SCV.sArgs f).length + (k + 2) from by omega,
            scv_dcount_append_cons2, scv_dcount_zero_of_free b _ (fun e he => (hAfree e he).1)]
          have hbgx' : SCV.hasV b (.app g x) = true := by simp only [SCV.hasV, hbx, Bool.or_true]
          rw [hbx, hbgx']
          simp only [Bool.toNat_true]
          omega
    · left
      refine ⟨hheadu, ?_, ?_⟩
      · intro e he
        rw [hU] at he
        rcases scv_call_mem he with hA | rfl | rfl | hR
        · intro hg; have h1 := hg.1; rw [(hAfree e hA).1] at h1; exact Bool.noConfusion h1
        · exact hng e hxmem
        · exact hgx
        · exact hng e (by rw [hT]; simp [hR])
      · intro e he hre y ys hys
        rw [hU] at he
        rcases scv_call_mem he with hA | rfl | rfl | hR
        · exfalso
          have := scv_hasVar_spineHead (f := e) (by rw [hre]; exact scv_hasVar_var r)
          rw [(hAfree e hA).2] at this; exact Bool.noConfusion this
        · exact hfrz e hxmem hre y ys hys
        · -- e = g x with head r: g is r-headed; g x's first argument is g's first argument or x
          rw [scv_sHead_app] at hre
          simp only [SCV.sArgs] at hys
          cases hA : SCV.sArgs g with
          | nil =>
              rw [hA] at hys; simp only [List.nil_append, List.cons.injEq] at hys
              obtain ⟨hyx, _⟩ := hys
              subst hyx
              exact hng _ hxmem
          | cons z zs =>
              rw [hA] at hys; simp only [List.cons_append, List.cons.injEq] at hys
              obtain ⟨hyz, _⟩ := hys
              subst hyz
              exact hfrz g hgmem hre _ zs hA
        · exact hfrz e (by rw [hT]; simp [hR]) hre y ys hys
  · -- C-call: no new term; every argument is old or an argument of the program f
    left
    refine ⟨hheadu, ?_, ?_⟩
    · intro e he
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · intro hg; have h1 := hg.1; rw [(hAfree e hA).1] at h1; exact Bool.noConfusion h1
      · exact hng e hxmem
      · exact hng e hgmem
      · exact hng e (by rw [hT]; simp [hR])
    · intro e he hre y ys hys
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · exfalso
        have := scv_hasVar_spineHead (f := e) (by rw [hre]; exact scv_hasVar_var r)
        rw [(hAfree e hA).2] at this; exact Bool.noConfusion this
      · exact hfrz e hxmem hre y ys hys
      · exact hfrz e hgmem hre y ys hys
      · exact hfrz e (by rw [hT]; simp [hR]) hre y ys hys



-- ### Stage 396: C25 MODULO THE LATENT LEMMA — the closing theorem of the halving law.
-- The machine is abstracted to CALLS on spine argument lists: `IsCall t u f g x rest` says the
-- head consumed `f g x` and laid down `args f ++ x :: (g x | g) :: rest` with head `sHead f`
-- (exactly the call case of the spine dichotomy). A callee is a PROGRAM if it is free of the
-- back word and atomically headed. The state space is `Clean ∨ Buried ∨ Dead`. Every program
-- call whose callee is free of the rest word stays in the space (`scv_clean_call`,
-- `scv_buried_call`, `scv_dead_call`), a buried or dead state cannot relaunch, and a relaunch
-- from a clean state is ungrown (`scv_clean_relaunch'`). THE LATENT LEMMA — a program callee
-- CONTAINING the rest word stays in the space — is the one hypothesis; with it, C25's kernel:
-- along any program run from a clean state, a relaunch hands the rest an ungrown first argument
-- (`scv_c25_of_latent`).

def IsCall (t u f g x : SCV) (rest : List SCV) : Prop :=
  SCV.sArgs t = f :: g :: x :: rest ∧
  (SCV.sArgs u = SCV.sArgs f ++ x :: .app g x :: rest ∨ SCV.sArgs u = SCV.sArgs f ++ x :: g :: rest) ∧
  SCV.sHead u = SCV.sHead f

def Program (b : Nat) (f : SCV) : Prop :=
  SCV.hasV b f = false ∧ (SCV.sHead f = .S ∨ SCV.sHead f = .C)

def Dead (r : Nat) (t : SCV) : Prop :=
  (SCV.sHead t = .S ∨ SCV.sHead t = .C) ∧ ∀ e ∈ SCV.sArgs t, SCV.hasV r e = false

/-- Every actual step that is a call is an `IsCall`. -/
theorem scv_isCall_of_step {t u : SCV} (h : SCVStep t u) :
    (SCV.sHead u = SCV.sHead t ∧ scvStepAt (SCV.sArgs t) (SCV.sArgs u)) ∨
    ∃ f g x rest, IsCall t u f g x rest := by
  rcases scv_spine_dichotomy h with hm | ⟨f, g, x, rest, hf, hc⟩
  · exact Or.inl hm
  · right
    refine ⟨f, g, x, rest, ?_, ?_, hf⟩
    · rcases hc with ⟨_, hT, _⟩ | ⟨_, hT, _⟩ <;> exact hT
    · rcases hc with ⟨_, _, hU⟩ | ⟨_, _, hU⟩
      · exact Or.inl hU
      · exact Or.inr hU

/-- A relaunch from a clean state is ungrown (call form). -/
theorem scv_clean_relaunch' {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hC : Clean r b t)
    (hc : IsCall t u f g x rest) (hr : SCV.sHead u = SCV.var r) :
    ∀ y ys, SCV.sArgs u = y :: ys → ¬ SCV.grown r b y := by
  intro y ys hU hy
  obtain ⟨_, hng, hfr⟩ := hC
  obtain ⟨hTS, hUor, hf⟩ := hc
  have hfmem : f ∈ SCV.sArgs t := by rw [hTS]; exact List.mem_cons_self ..
  have hfhead : SCV.sHead f = SCV.var r := by rw [← hf]; exact hr
  have hU' : ∃ z, SCV.sArgs u = SCV.sArgs f ++ x :: z :: rest := by
    rcases hUor with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  obtain ⟨z, hUz⟩ := hU'
  cases hA : SCV.sArgs f with
  | nil =>
      rw [hUz, hA] at hU
      simp only [List.nil_append, List.cons.injEq] at hU
      obtain ⟨hyx, _⟩ := hU
      subst hyx
      exact hng _ (by rw [hTS]; simp) hy
  | cons w ws =>
      rw [hUz, hA] at hU
      simp only [List.cons_append, List.cons.injEq] at hU
      obtain ⟨hyw, _⟩ := hU
      subst hyw
      exact hfr f hfmem hfhead _ ws hA hy

/-- A buried state cannot relaunch: the callee is free of the rest word. -/
theorem scv_buried_callee_free {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hB : Buried r b t)
    (hc : IsCall t u f g x rest) : SCV.hasV r f = false := by
  obtain ⟨_, p, hfree, _, hcnt⟩ := hB
  obtain ⟨hTS, _, _⟩ := hc
  rw [hTS] at hfree hcnt
  have hp : 1 ≤ p := by
    rcases p with _ | p
    · simp only [SCV.dcount] at hcnt; omega
    · omega
  exact hfree 0 (by omega) f rfl

theorem scv_buried_no_relaunch {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hB : Buried r b t)
    (hc : IsCall t u f g x rest) : SCV.sHead u ≠ SCV.var r := by
  intro hr
  have hfr := scv_buried_callee_free hB hc
  have := scv_hasVar_spineHead (f := f) (by rw [← hc.2.2, hr]; exact scv_hasVar_var r)
  rw [hfr] at this; exact Bool.noConfusion this

theorem scv_dead_no_relaunch {r : Nat} {t u f g x : SCV} {rest : List SCV} (hD : Dead r t)
    (hc : IsCall t u f g x rest) : SCV.sHead u ≠ SCV.var r := by
  intro hr
  have hfr := hD.2 f (by rw [hc.1]; exact List.mem_cons_self ..)
  have := scv_hasVar_spineHead (f := f) (by rw [← hc.2.2, hr]; exact scv_hasVar_var r)
  rw [hfr] at this; exact Bool.noConfusion this

/-- Buried is preserved by program calls (call form of `scv_buried_step`). -/
theorem scv_buried_call {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hB : Buried r b t)
    (hc : IsCall t u f g x rest) (hP : Program b f) : Buried r b u := by
  obtain ⟨hhead, p, hfree, ⟨er, her, hrr⟩, hcnt⟩ := hB
  obtain ⟨hTS, hUor, hf⟩ := hc
  obtain ⟨hfb, hfhead⟩ := hP
  rw [hTS] at hfree her hcnt
  have hp3 : 3 ≤ p := by
    rcases p with _ | _ | _ | k
    · simp only [SCV.dcount] at hcnt; omega
    · simp only [SCV.dcount] at hcnt
      rw [hfb] at hcnt
      simp only [Bool.toNat_false, Nat.zero_add] at hcnt
      omega
    · simp only [SCV.dcount, Nat.add_zero] at hcnt
      rw [hfb] at hcnt
      have := Bool.toNat_le (SCV.hasV b g)
      simp only [Bool.toNat_false, Nat.zero_add] at hcnt
      omega
    · omega
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have hfr : SCV.hasV r f = false := hfree 0 (by omega) f rfl
  have hgr : SCV.hasV r g = false := hfree 1 (by omega) g rfl
  have hxr : SCV.hasV r x = false := hfree 2 (by omega) x rfl
  have hrestr : ∀ m < k, ∀ e, rest[m]? = some e → SCV.hasV r e = false :=
    fun m hm e he => hfree (m + 3) (by omega) e (by simpa using he)
  simp only [List.getElem?_cons_succ] at her
  rw [scv_dcount_cons3, hfb] at hcnt
  simp only [Bool.toNat_false, Nat.zero_add] at hcnt
  have hheadu : SCV.sHead u = .S ∨ SCV.sHead u = .C := by rw [hf]; exact hfhead
  have hAfree : ∀ e ∈ SCV.sArgs f, SCV.hasV b e = false := by
    intro e he
    cases hh : SCV.hasV b e
    · rfl
    · have := scv_hasVar_spineArgs he hh; rw [hfb] at this; exact Bool.noConfusion this
  have hArfree : ∀ e ∈ SCV.sArgs f, SCV.hasV r e = false := by
    intro e he
    cases hh : SCV.hasV r e
    · rfl
    · have := scv_hasVar_spineArgs he hh; rw [hfr] at this; exact Bool.noConfusion this
  have hA0 : SCV.dcount b (SCV.sArgs f) (SCV.sArgs f).length = 0 := scv_dcount_zero_of_free b _ hAfree
  have hfreeu : SCV.hasV b (SCV.sHead u) = false := by
    rw [hf]
    cases hh : SCV.hasV b (SCV.sHead f)
    · rfl
    · have := scv_hasVar_spineHead hh; rw [hfb] at this; exact Bool.noConfusion this
  have finish : ∀ y, SCV.sArgs u = SCV.sArgs f ++ x :: y :: rest → SCV.hasV r y = false →
      (SCV.hasV b g).toNat ≤ (SCV.hasV b y).toNat → Buried r b u := by
    intro y hU hyr hyb
    refine ⟨hheadu, (SCV.sArgs f).length + (k + 2), ?_, ?_, ?_⟩
    · intro n hn e he
      rw [hU] at he
      rcases getElem?_app2_index _ _ _ _ _ _ he with ⟨_, hm⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨m, hnm, hme⟩
      · exact hArfree e hm
      · exact hxr
      · exact hyr
      · exact hrestr m (by omega) e hme
    · refine ⟨er, ?_, hrr⟩
      rw [hU, show (SCV.sArgs f).length + (k + 2) = (SCV.sArgs f).length + 2 + k from by omega,
        getElem?_app2_rest]
      exact her
    · rw [hU, scv_dcount_append_cons2, hA0]
      omega
  rcases hUor with hU | hU
  · exact finish _ hU (by simp only [SCV.hasV, hgr, hxr, Bool.or_self]) (by simp only [SCV.hasV]; exact bool_toNat_or_ge _ _)
  · exact finish _ hU hgr (Nat.le_refl _)

/-- Dead is preserved by program calls. -/
theorem scv_dead_call {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hD : Dead r t)
    (hc : IsCall t u f g x rest) (hP : Program b f) : Dead r u := by
  obtain ⟨_, hfree⟩ := hD
  obtain ⟨hTS, hUor, hf⟩ := hc
  refine ⟨by rw [hf]; exact hP.2, ?_⟩
  have hfr : SCV.hasV r f = false := hfree f (by rw [hTS]; exact List.mem_cons_self ..)
  have hgr : SCV.hasV r g = false := hfree g (by rw [hTS]; simp)
  have hxr : SCV.hasV r x = false := hfree x (by rw [hTS]; simp)
  intro e he
  have hcases : e ∈ SCV.sArgs f ∨ e = x ∨ e = .app g x ∨ e = g ∨ e ∈ rest := by
    rcases hUor with hU | hU <;> rw [hU] at he <;> rcases scv_call_mem he with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hcases with h | rfl | rfl | rfl | h
  · cases hh : SCV.hasV r e
    · rfl
    · have := scv_hasVar_spineArgs h hh; rw [hfr] at this; exact Bool.noConfusion this
  · exact hxr
  · simp only [SCV.hasV, hgr, hxr]; rfl
  · exact hgr
  · exact hfree e (by rw [hTS]; simp [h])

/-- The state space. -/
def Phase (r b : Nat) (t : SCV) : Prop := Clean r b t ∨ Buried r b t ∨ Dead r t

/-- **THE LATENT LEMMA** (hypothesis): a program call whose callee contains the rest word keeps
the state in the phase space. -/
def LatentLemma (r b : Nat) : Prop :=
  ∀ t u f g x rest, Clean r b t → IsCall t u f g x rest → Program b f → SCV.hasV r f = true →
    Phase r b u

/-- Program runs: sequences of calls with program callees. -/
inductive ProgRun (b : Nat) : SCV → SCV → Prop
  | refl (t : SCV) : ProgRun b t t
  | step {t w u f g x : SCV} {rest : List SCV} :
      ProgRun b t w → IsCall w u f g x rest → Program b f → ProgRun b t u

/-- The phase space is preserved by program runs, given the latent lemma. -/
theorem scv_phase_run {r b : Nat} (L : LatentLemma r b) : ∀ {t u : SCV},
    Phase r b t → ProgRun b t u → Phase r b u := by
  intro t u hP h
  induction h with
  | refl => exact hP
  | @step w u f g x rest _ hc hprog ih =>
      rcases ih with hC | hB | hD
      · cases hfr : SCV.hasV r f with
        | true => exact L w u f g x rest hC hc hprog hfr
        | false =>
            rcases scv_clean_call hC f g x rest hc.1 hc.2.1 hc.2.2 hprog.1 hfr hprog.2 with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨by rw [hc.2.2]; exact hprog.2, h1⟩)
      · exact Or.inr (Or.inl (scv_buried_call hB hc hprog))
      · exact Or.inr (Or.inr (scv_dead_call hD hc hprog))

/-- **C25 MODULO THE LATENT LEMMA**: along a program run from a clean state, a relaunch hands the
rest an ungrown first argument. -/
theorem scv_c25_of_latent {r b : Nat} (L : LatentLemma r b) {t₀ t u f g x : SCV} {rest : List SCV}
    (hC : Clean r b t₀) (hrun : ProgRun b t₀ t) (hc : IsCall t u f g x rest)
    (hr : SCV.sHead u = SCV.var r) :
    ∀ y ys, SCV.sArgs u = y :: ys → ¬ SCV.grown r b y := by
  rcases scv_phase_run L (Or.inl hC) hrun with hCt | hBt | hDt
  · exact scv_clean_relaunch' hCt hc hr
  · exact absurd hr (scv_buried_no_relaunch hBt hc)
  · exact absurd hr (scv_dead_no_relaunch hDt hc)



-- ### Stage 397: THE LATENT PUSH — the residual of C25 is one spine pattern.
-- A call from a clean state whose callee is a program CONTAINING the rest word keeps the phase
-- space, unless it is a LATENT PUSH: an S-call whose second argument is a program free of the
-- rest and whose third argument is a data item free of the rest (`scv_latent_call`). So the
-- latent lemma reduces to the unreachability of the pattern `[f ∋ r program, g program, x data]`
-- at the front of the spine (`NoLatentPush`), and C25's kernel follows from it
-- (`scv_c25_of_no_latent_push`). The pattern's impossibility is the own-origin order.

/-- The latent push pattern at the front of a state's spine. -/
def LatentPush (r b : Nat) (t : SCV) : Prop :=
  ∃ f g x rest, SCV.sArgs t = f :: g :: x :: rest ∧ Program b f ∧ SCV.hasV r f = true ∧
    Program b g ∧ SCV.hasV r g = false ∧ SCV.hasV b x = true ∧ SCV.hasV r x = false

/-- **THE LATENT CALL**: from a clean state, a call with a program callee containing the rest
word keeps the phase space, unless it is a latent push. -/
theorem scv_latent_call {r b : Nat} {t u f g x : SCV} {rest : List SCV} (hC : Clean r b t)
    (hc : IsCall t u f g x rest) (hP : Program b f) (hfr : SCV.hasV r f = true)
    (hnot : ¬ LatentPush r b t) :
    Clean r b u := by
  obtain ⟨hhead, hng, hfrz⟩ := hC
  obtain ⟨hT, hUor, hf⟩ := hc
  obtain ⟨hfb, hfa⟩ := hP
  have hAfree : ∀ e ∈ SCV.sArgs f, SCV.hasV b e = false := by
    intro e he
    cases hh : SCV.hasV b e
    · rfl
    · have := scv_hasVar_spineArgs he hh; rw [hfb] at this; exact Bool.noConfusion this
  have hheadu : SCV.sHead u = .S ∨ SCV.sHead u = .C := by rw [hf]; exact hfa
  have hgmem : g ∈ SCV.sArgs t := by rw [hT]; simp
  have hxmem : x ∈ SCV.sArgs t := by rw [hT]; simp
  -- arguments of the program f are ungrown, and their r-headed members have b-free first args
  have hAng : ∀ e ∈ SCV.sArgs f, ¬ SCV.grown r b e := by
    intro e he hg; have h1 := hg.1; rw [hAfree e he] at h1; exact Bool.noConfusion h1
  have hAfrz : ∀ e ∈ SCV.sArgs f, SCV.sHead e = SCV.var r → ∀ y ys, SCV.sArgs e = y :: ys → ¬ SCV.grown r b y := by
    intro e he _ y ys hys hg
    have hymem : y ∈ SCV.sArgs e := by rw [hys]; exact List.mem_cons_self ..
    have h1 := scv_hasVar_spineArgs hymem hg.1
    rw [hAfree e he] at h1; exact Bool.noConfusion h1
  rcases hUor with hU | hU
  · -- S-call: the new item is g x
    have hgx : ¬ SCV.grown r b (.app g x) := by
      intro hg
      obtain ⟨hbgx, hrgx, hhgx⟩ := hg
      simp only [SCV.hasV, Bool.or_eq_true] at hbgx
      have hrg : SCV.hasV r g = false := by
        cases hh : SCV.hasV r g
        · rfl
        · simp [SCV.hasV, hh] at hrgx
      have hrx : SCV.hasV r x = false := by
        cases hh : SCV.hasV r x
        · rfl
        · simp [SCV.hasV, hh] at hrgx
      rw [scv_sHead_app] at hhgx
      -- g is program-headed and r-free; it is ungrown at t, so it is b-free; hence x carries b
      have hgb : SCV.hasV b g = false := by
        cases hh : SCV.hasV b g
        · rfl
        · exact absurd ⟨hh, hrg, hhgx⟩ (hng g hgmem)
      have hbx : SCV.hasV b x = true := by
        rcases hbgx with h1 | h1
        · rw [hgb] at h1; exact Bool.noConfusion h1
        · exact h1
      -- this is exactly a latent push
      exact hnot ⟨f, g, x, rest, hT, ⟨hfb, hfa⟩, hfr, ⟨hgb, hhgx⟩, hrg, hbx, hrx⟩
    refine ⟨hheadu, ?_, ?_⟩
    · intro e he
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · exact hAng e hA
      · exact hng e hxmem
      · exact hgx
      · exact hng e (by rw [hT]; simp [hR])
    · intro e he hre y ys hys
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · exact hAfrz e hA hre y ys hys
      · exact hfrz e hxmem hre y ys hys
      · rw [scv_sHead_app] at hre
        simp only [SCV.sArgs] at hys
        cases hA : SCV.sArgs g with
        | nil =>
            rw [hA] at hys; simp only [List.nil_append, List.cons.injEq] at hys
            obtain ⟨hyx, _⟩ := hys; subst hyx
            exact hng _ hxmem
        | cons z zs =>
            rw [hA] at hys; simp only [List.cons_append, List.cons.injEq] at hys
            obtain ⟨hyz, _⟩ := hys; subst hyz
            exact hfrz g hgmem hre _ zs hA
      · exact hfrz e (by rw [hT]; simp [hR]) hre y ys hys
  · -- C-call: nothing new
    refine ⟨hheadu, ?_, ?_⟩
    · intro e he
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · exact hAng e hA
      · exact hng e hxmem
      · exact hng e hgmem
      · exact hng e (by rw [hT]; simp [hR])
    · intro e he hre y ys hys
      rw [hU] at he
      rcases scv_call_mem he with hA | rfl | rfl | hR
      · exact hAfrz e hA hre y ys hys
      · exact hfrz e hxmem hre y ys hys
      · exact hfrz e hgmem hre y ys hys
      · exact hfrz e (by rw [hT]; simp [hR]) hre y ys hys

/-- No latent push along a run. -/
def NoLatentPush (r b : Nat) (t₀ : SCV) : Prop := ∀ t, ProgRun b t₀ t → ¬ LatentPush r b t

/-- The phase space is preserved along program runs free of latent pushes. -/
theorem scv_phase_run' {r b : Nat} {t₀ : SCV} (N : NoLatentPush r b t₀) : ∀ {u : SCV},
    Phase r b t₀ → ProgRun b t₀ u → Phase r b u := by
  intro u hP h
  induction h with
  | refl => exact hP
  | @step w u f g x rest hrun hc hprog ih =>
      rcases ih with hC | hB | hD
      · cases hfr : SCV.hasV r f with
        | true => exact Or.inl (scv_latent_call hC hc hprog hfr (N w hrun))
        | false =>
            rcases scv_clean_call hC f g x rest hc.1 hc.2.1 hc.2.2 hprog.1 hfr hprog.2 with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨by rw [hc.2.2]; exact hprog.2, h1⟩)
      · exact Or.inr (Or.inl (scv_buried_call hB hc hprog))
      · exact Or.inr (Or.inr (scv_dead_call hD hc hprog))

/-- **C25 MODULO NO LATENT PUSH**: along a program run from a clean state in which the latent push
pattern never appears, every relaunch hands the rest an ungrown first argument. -/
theorem scv_c25_of_no_latent_push {r b : Nat} {t₀ t u f g x : SCV} {rest : List SCV}
    (N : NoLatentPush r b t₀) (hC : Clean r b t₀) (hrun : ProgRun b t₀ t) (hc : IsCall t u f g x rest)
    (hr : SCV.sHead u = SCV.var r) :
    ∀ y ys, SCV.sArgs u = y :: ys → ¬ SCV.grown r b y := by
  rcases scv_phase_run' N (Or.inl hC) hrun with hCt | hBt | hDt
  · exact scv_clean_relaunch' hCt hc hr
  · exact absurd hr (scv_buried_no_relaunch hBt hc)
  · exact absurd hr (scv_dead_no_relaunch hDt hc)

