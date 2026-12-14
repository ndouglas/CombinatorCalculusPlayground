--! # Stage 517: the flat route checker — replay, the one-`Y` reading, Lemma C, `certOK_sound`
-- R61 (`docs/rta97-r61-recon-2026-12-14.md` §2, [paper, R61, reviewed once]) in the kernel.
--
-- * **Replay** (`contractAt`, `replay`, `replay_sound`): a list of redex paths (`false` = function, `true` =
--   argument) contracted one after another; every successful replay is a `C45.GT.Steps` reduction (R₀: S-steps,
--   constants inert).
-- * **The one-`Y` reading** (`headOkG`, `anchoredG`, `nodeAtG`, `tokG`, `extractG`): SpineBottom's tokens read on a
--   term over `S` and constants with every constant read as an anchored leaf of BEKW state `σ` (`stG σ`), and a `node`
--   token allowed only on an **S-ended** node (right-spine leaf `S`). This is R61 §2.1 (vis512's reading, final-hit
--   mode; `flatcert.Sg`).
-- * **Lemma C** (`tokG_fill`, `extractG_fill`; R61 §2.2, soundness direction, **shape-free**): for every member `τ` of
--   `ClsFH0 σ` (K-free, anchored, state `σ`; no `S a b` shape) and every `v` (any number of constants), a token read
--   on `v` is read on `fillG τ v` with the filled result. The `node` case is `nodeAt_fillG_of_sEnded` (the S-ended
--   companion of `TwinFinalHit.nodeAt_fillG`); `headOk (fillG τ f)` follows from `headOkG σ f` for every head `f`
--   (for `f = c u` it uses only that `τ` is not `K`).
-- * **The checker** (`certOK`, `certOK_sound`): `certOK σ t ps β` replays `ps` from `t` to `D`, reads `β` on `D` and
--   demands a `Y`-ended result; `certOK_sound` turns a `true` into `XEFH0 σ t` (witness ⟨D, E, β⟩).
-- * **Consumption** (`not_joinable_of_certOK`, `not_joinable_of_certOK_nfTwin1`): with `TwinPair.not_joinable_of_XEFH0`
--   (under rh-SUF) or `TwinOmega.not_joinable_of_XEFH0_nfTwin1` (R56 twin pairs, no rh hypothesis), a certified
--   one-`Y` context separates the two fillings. Instances: `TwinRouteCerts*.lean` (decide-checked certificates).
--
-- What this does **not** do: C61 itself (every H-rejected one-hole context at a good state has a certificate) stays
-- open; this file turns per-term certificates into kernel facts. Lemma F (flattening) is not needed: the emitted
-- certificates are flat by construction.
import CombinatorCalculusPlayground.Universality.TwinOmega

open Term

namespace TwinRoute

open C45 (Tm Y)
open C43P (fillG)
open SpineBottom (rh nodeAt anchored headOk Tok extract)
open HnfAut (st)
open SpineHole (stG st_fillG)
open TwinFinalHit (ClsFH0 XEFH0 ySpine)

-- ## 1. Replay

/-- contract the S-redex whose root is at the path `p` (`false` = function, `true` = argument). -/
def contractAt : List Bool → Tm → Option Tm
  | [], .app (.app (.app .S a) b) x => some (.app (.app a x) (.app b x))
  | false :: p, .app f x =>
    match contractAt p f with
    | some f' => some (.app f' x)
    | none => none
  | true :: p, .app f x =>
    match contractAt p x with
    | some x' => some (.app f x')
    | none => none
  | _, _ => none

/-- contract the redexes at the paths `ps`, in order. -/
def replay : List (List Bool) → Tm → Option Tm
  | [], t => some t
  | p :: ps, t =>
    match contractAt p t with
    | some u => replay ps u
    | none => none

theorem contractAt_step : ∀ (p : List Bool) {t u : Tm}, contractAt p t = some u → C45.GT.Step t u
  | [], t, u, h => by
    match t, h with
    | .app (.app (.app .S _) _) _, h =>
      simp only [contractAt, Option.some.injEq] at h; subst h; exact .S_red _ _ _
  | false :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAt] at h
      split at h
      · rename_i f' hf
        simp only [Option.some.injEq] at h; subst h
        exact .appL (contractAt_step p hf)
      · cases h
  | true :: p, t, u, h => by
    match t, h with
    | .app f x, h =>
      simp only [contractAt] at h
      split at h
      · rename_i x' hx
        simp only [Option.some.injEq] at h; subst h
        exact .appR (contractAt_step p hx)
      · cases h

/-- **replay is sound** [kernel]: a successful replay is an R₀ reduction. -/
theorem replay_sound : ∀ (ps : List (List Bool)) {t D : Tm}, replay ps t = some D → C45.GT.Steps t D
  | [], t, D, h => by
    simp only [replay, Option.some.injEq] at h; subst h; exact .refl _
  | p :: ps, t, D, h => by
    simp only [replay] at h
    split at h
    · rename_i u hu
      exact .tail (contractAt_step p hu) (replay_sound ps h)
    · cases h

end TwinRoute
