module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Notation
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Pistols at Dawn under Unknown Opponent Accuracy

This module formalizes Section 6 (`\label{sec:pistols}`) of Aldous and Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

Two duelists `A` and `B` walk toward each other with decreasing-in-distance hit probabilities
`pA` and `pB`. Under known hit probabilities, firing at distance `x*` satisfying
`pA x* + pB x* = 1` forms a minimax saddle-point equilibrium with win probabilities `pA x*` and
`pB x*` (`\label{eq:duel1}`). In the hyperbolic accuracy model `p(x) = min (ρ / x) 1` with
`ρA, ρB > 0`, the unique positive equilibrium distance is `x* = ρA + ρB`, yielding win
probabilities `ρA / (ρA + ρB)` and `ρB / (ρA + ρB)` (`\label{AAB}`), which coincides with the
Bradley–Terry logistic model under `ρ ↦ log ρ`.

When each duelist knows their own accuracy parameter but misperceives the opponent's as
`ρB + ξA` and `ρA + ξB`, firing occurs at `ρA + ρB + ξA` and `ρA + ρB + ξB`. For zero-mean
bounded exchangeable (or i.i.d. atomless) errors `(σ * ZA, σ * ZB)`, the winning-probability
perturbation has a cusp at `σ = 0` proportional to `|σ|`: its right-hand derivative at `σ = 0⁺`
equals `((ρB - ρA) / (4 * (ρA + ρB)²)) * E[|ZA - ZB|]`, giving generic first-order `O(σ)`
scaling (`σ ≥ 0`), and when `A` knows `B`'s ability, inducing `B` to overestimate `A` (`ξB > 0`)
strictly increases `A`'s win probability.

## Main declarations

* `Papers.«arxiv-2312.10331».generalDuelWinProbA` — win probability of duelist `A`
  for general hit-probability functions `pA, pB` and firing distances `xA, xB`.
* `Papers.«arxiv-2312.10331».generalDuelWinProbA_left_eq_of_le`,
  `Papers.«arxiv-2312.10331».generalDuelWinProbA_right_eq_of_le`,
  `Papers.«arxiv-2312.10331».generalDuelWinProbA_le_of_antitoneOn`,
  `Papers.«arxiv-2312.10331».le_generalDuelWinProbA_of_antitoneOn`,
  `Papers.«arxiv-2312.10331».generalDuelWinProbA_equilibrium` — minimax saddle-point
  equilibrium and Eq. `\label{eq:duel1}`.
* `Papers.«arxiv-2312.10331».duelHitProb`,
  `Papers.«arxiv-2312.10331».duelHitProb_antitoneOn`,
  `Papers.«arxiv-2312.10331».duelHitProb_add_eq_one_iff`,
  `Papers.«arxiv-2312.10331».duelHitProb_equilibrium_winProbA`,
  `Papers.«arxiv-2312.10331».duelHitProb_equilibrium_winProbB`,
  `Papers.«arxiv-2312.10331».duelHitProb_eq_bradleyTerry` — parametric model
  `min (ρ / x) 1`, unique equilibrium `x* = ρA + ρB` (Eq. `\label{AAB}`), and Bradley–Terry
  log-reparametrization.
* `Papers.«arxiv-2312.10331».duelWinProbA`,
  `Papers.«arxiv-2312.10331».duelWinProbA_eq_generalDuelWinProbA` — win probability
  of `A` under additive accuracy perception errors `(ξA, ξB)`.
* `Papers.«arxiv-2312.10331».hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable`,
  `Papers.«arxiv-2312.10331».hasDerivWithinAt_Iic_duelWinProbA_of_exchangeable`,
  `Papers.«arxiv-2312.10331».tendsto_duelWinProbA_sub_div_abs_of_exchangeable`,
  `Papers.«arxiv-2312.10331».hasDerivWithinAt_Ici_duelWinProbA_of_iid`,
  `Papers.«arxiv-2312.10331».duelWinProbA_linear_slope_pos`,
  `Papers.«arxiv-2312.10331».exists_duelWinProbA_uniform_witness` — first-order
  `O(σ)` scaling (`σ ≥ 0`), cusp non-differentiability at `σ = 0`, and `Uniform(-1, 1)` witness.
* `Papers.«arxiv-2312.10331».duelWinProbA_zero_self_lt_of_pos`,
  `Papers.«arxiv-2312.10331».strictMonoOn_duelWinProbA_zero_right`,
  `Papers.«arxiv-2312.10331».duelWinProbA_zero_self_of_neg` — mis-representation
  monotonicity for `ξB > 0` vs `ξB < 0`.

## Source correspondence

* Section 6 (`\label{sec:pistols}`), Eq. `\label{eq:duel1}` (lines 624–632):
  `generalDuelWinProbA`, `generalDuelWinProbA_left_eq_of_le`,
  `generalDuelWinProbA_right_eq_of_le`, `generalDuelWinProbA_le_of_antitoneOn`,
  `le_generalDuelWinProbA_of_antitoneOn`, `generalDuelWinProbA_equilibrium`.
* Section 6, Eq. `\label{AAB}` and Bradley–Terry footnote (lines 633–645):
  `duelHitProb`, `duelHitProb_antitoneOn`, `duelHitProb_add_eq_one_iff`,
  `duelHitProb_equilibrium_winProbA`, `duelHitProb_equilibrium_winProbB`,
  `duelHitProb_eq_bradleyTerry`.
* Section 6, unknown opponent accuracy model & `O(σ)` scaling (lines 646–665):
  `duelWinProbA`, `duelWinProbA_eq_generalDuelWinProbA`,
  `hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable`,
  `hasDerivWithinAt_Iic_duelWinProbA_of_exchangeable`,
  `tendsto_duelWinProbA_sub_div_abs_of_exchangeable`,
  `hasDerivWithinAt_Ici_duelWinProbA_of_iid`,
  `duelWinProbA_linear_slope_pos`, `exists_duelWinProbA_uniform_witness`.
* Section 6, mis-representation monotonicity (lines 666–668):
  `duelWinProbA_zero_self_lt_of_pos`, `strictMonoOn_duelWinProbA_zero_right`,
  `duelWinProbA_zero_self_of_neg`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2312_10331

/-! ### General known hit-probability duel -/

/-- Win probability for duelist `A` when `A` plans to fire at distance `xA`, `B` plans to fire
at distance `xB`, and their hit probabilities at distance `x` are `pA x` and `pB x`. If `xB < xA`,
`A` fires first and wins iff `A` hits (`pA xA`); otherwise `B` fires first and `A` wins iff `B`
misses (`1 - pB xB`). -/
noncomputable def generalDuelWinProbA (pA pB : ℝ → ℝ) (xA xB : ℝ) : ℝ :=
  if xB < xA then pA xA else 1 - pB xB

lemma generalDuelWinProbA_def (pA pB : ℝ → ℝ) (xA xB : ℝ) :
    generalDuelWinProbA pA pB xA xB = if xB < xA then pA xA else 1 - pB xB := rfl

@[simp]
lemma generalDuelWinProbA_of_lt {pA pB : ℝ → ℝ} {xA xB : ℝ} (h : xB < xA) :
    generalDuelWinProbA pA pB xA xB = pA xA :=
  ite_eq_left h

@[simp]
lemma generalDuelWinProbA_of_le {pA pB : ℝ → ℝ} {xA xB : ℝ} (h : xA ≤ xB) :
    generalDuelWinProbA pA pB xA xB = 1 - pB xB :=
  ite_eq_right (not_lt.mpr h)

/-- If `x*` satisfies `pA x* + pB x* = 1`, then shooting at or inside `x*` against `B` at `x*`
gives `A` exact win probability `pA x*`. -/
theorem generalDuelWinProbA_left_eq_of_le {pA pB : ℝ → ℝ} {xStar xA : ℝ}
    (hsum : pA xStar + pB xStar = 1) (hxA : xA ≤ xStar) :
    generalDuelWinProbA pA pB xA xStar = pA xStar := by
  rw [generalDuelWinProbA_of_le hxA]
  linarith

/-- If `x*` satisfies `pA x* + pB x* = 1`, then against any `xB ≤ x*`, shooting at `x*` gives
`A` exact win probability `pA x*`. -/
theorem generalDuelWinProbA_right_eq_of_le {pA pB : ℝ → ℝ} {xStar xB : ℝ}
    (hsum : pA xStar + pB xStar = 1) (hxB : xB ≤ xStar) :
    generalDuelWinProbA pA pB xStar xB = pA xStar := by
  rcases lt_or_eq_of_le hxB with hlt | rfl
  · exact generalDuelWinProbA_of_lt hlt
  · rw [generalDuelWinProbA_of_le le_rfl]
    linarith

/-- Minimax upper bound for `A`: when `pA` is antitone on `s` and `pA x* + pB x* = 1`, no firing
distance `xA ∈ s` beats `pA x*` against `B` firing at `x*`. -/
theorem generalDuelWinProbA_le_of_antitoneOn {s : Set ℝ} {pA pB : ℝ → ℝ} {xStar xA : ℝ}
    (hpA : AntitoneOn pA s) (hxStar : xStar ∈ s) (hxA : xA ∈ s)
    (hsum : pA xStar + pB xStar = 1) :
    generalDuelWinProbA pA pB xA xStar ≤ pA xStar := by
  rcases le_or_gt xA xStar with hle | hlt
  · exact (generalDuelWinProbA_left_eq_of_le hsum hle).le
  · rw [generalDuelWinProbA_of_lt hlt]
    exact hpA hxStar hxA hlt.le

/-- Minimax lower bound for `A`: when `pB` is antitone on `s` and `pA x* + pB x* = 1`, firing at
`x*` guarantees `A` win probability at least `pA x*` against any `xB ∈ s`. -/
theorem le_generalDuelWinProbA_of_antitoneOn {s : Set ℝ} {pA pB : ℝ → ℝ} {xStar xB : ℝ}
    (hpB : AntitoneOn pB s) (hxStar : xStar ∈ s) (hxB : xB ∈ s)
    (hsum : pA xStar + pB xStar = 1) :
    pA xStar ≤ generalDuelWinProbA pA pB xStar xB := by
  rcases le_or_gt xB xStar with hle | hlt
  · exact (generalDuelWinProbA_right_eq_of_le hsum hle).ge
  · rw [generalDuelWinProbA_of_le hlt.le]
    have hpBle : pB xB ≤ pB xStar := hpB hxStar hxB hlt.le
    linarith

/-- Equilibrium theorem for the known hit-probability duel (Eq. `\label{eq:duel1}`): if `pA` and
`pB` are antitone on `s` and `pA x* + pB x* = 1` at `x* ∈ s`, then `x*` is a saddle point with
`P(A wins) = pA x*` and `P(B wins) = 1 - pA x* = pB x*`. -/
theorem generalDuelWinProbA_equilibrium {s : Set ℝ} {pA pB : ℝ → ℝ} {xStar : ℝ}
    (hpA : AntitoneOn pA s) (hpB : AntitoneOn pB s) (hxStar : xStar ∈ s)
    (hsum : pA xStar + pB xStar = 1) :
    (∀ xA ∈ s, generalDuelWinProbA pA pB xA xStar ≤ pA xStar) ∧
      (∀ xA ≤ xStar, generalDuelWinProbA pA pB xA xStar = pA xStar) ∧
      (∀ xB ∈ s, pA xStar ≤ generalDuelWinProbA pA pB xStar xB) ∧
      (∀ xB ≤ xStar, generalDuelWinProbA pA pB xStar xB = pA xStar) ∧
      generalDuelWinProbA pA pB xStar xStar = pA xStar ∧
      1 - generalDuelWinProbA pA pB xStar xStar = pB xStar := by
  refine ⟨fun xA hxA ↦ generalDuelWinProbA_le_of_antitoneOn hpA hxStar hxA hsum,
    fun xA hxA ↦ generalDuelWinProbA_left_eq_of_le hsum hxA,
    fun xB hxB ↦ le_generalDuelWinProbA_of_antitoneOn hpB hxStar hxB hsum,
    fun xB hxB ↦ generalDuelWinProbA_right_eq_of_le hsum hxB,
    generalDuelWinProbA_left_eq_of_le hsum le_rfl, ?_⟩
  rw [generalDuelWinProbA_left_eq_of_le hsum le_rfl]
  linarith

/-! ### Parametric accuracy model and Bradley–Terry reparametrization -/

/-- Hit probability `p(x) = min (ρ / x) 1` at distance `x` for accuracy parameter `ρ`. -/
noncomputable def duelHitProb (ρ x : ℝ) : ℝ := min (ρ / x) 1

lemma duelHitProb_def (ρ x : ℝ) : duelHitProb ρ x = min (ρ / x) 1 := rfl

lemma duelHitProb_eq_div_of_le {ρ x : ℝ} (hx : 0 < x) (hρx : ρ ≤ x) :
    duelHitProb ρ x = ρ / x :=
  min_eq_left ((div_le_one hx).mpr hρx)

lemma duelHitProb_eq_one_of_le {ρ x : ℝ} (hx : 0 < x) (hxρ : x ≤ ρ) :
    duelHitProb ρ x = 1 :=
  min_eq_right ((one_le_div hx).mpr hxρ)

/-- For `ρ ≥ 0`, `x ↦ duelHitProb ρ x` is antitone on `(0, ∞)`. -/
theorem duelHitProb_antitoneOn {ρ : ℝ} (hρ : 0 ≤ ρ) :
    AntitoneOn (duelHitProb ρ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact min_le_min_right 1 (div_le_div_of_nonneg_left hρ hx hxy)

/-- At `x* = ρA + ρB` with `0 < ρA`, `0 < ρB`, the hit probabilities sum to `1`. -/
theorem duelHitProb_add_eq_one {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    duelHitProb ρA (ρA + ρB) + duelHitProb ρB (ρA + ρB) = 1 := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  rw [duelHitProb_eq_div_of_le hAB (by linarith), duelHitProb_eq_div_of_le hAB (by linarith)]
  field_simp

/-- On `(0, ∞)`, `x* = ρA + ρB` is the unique positive solution to
`duelHitProb ρA x + duelHitProb ρB x = 1`. -/
theorem duelHitProb_add_eq_one_iff {ρA ρB x : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) (hx : 0 < x) :
    duelHitProb ρA x + duelHitProb ρB x = 1 ↔ x = ρA + ρB := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ duelHitProb_add_eq_one hA hB⟩
  have hltA : ρA < x := by
    by_contra hle
    have h1 : duelHitProb ρA x = 1 := duelHitProb_eq_one_of_le hx (not_lt.mp hle)
    have h2 : 0 < duelHitProb ρB x := lt_min (div_pos hB hx) zero_lt_one
    linarith
  have hltB : ρB < x := by
    by_contra hle
    have h2 : duelHitProb ρB x = 1 := duelHitProb_eq_one_of_le hx (not_lt.mp hle)
    have h1 : 0 < duelHitProb ρA x := lt_min (div_pos hA hx) zero_lt_one
    linarith
  rw [duelHitProb_eq_div_of_le hx hltA.le, duelHitProb_eq_div_of_le hx hltB.le] at h
  have hmul : (ρA + ρB) / x = 1 := by simpa [add_div] using h
  exact ((div_eq_one_iff_eq hx.ne').mp hmul).symm

/-- Equilibrium win probability for duelist `A` in the parametric model (Eq. `\label{AAB}`),
together with the saddle-point property on `(0, ∞)`. -/
theorem duelHitProb_equilibrium_winProbA {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    duelHitProb ρA (ρA + ρB) = ρA / (ρA + ρB) ∧
      generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB) (ρA + ρB) (ρA + ρB) =
        ρA / (ρA + ρB) ∧
      (∀ xA ∈ Set.Ioi 0,
        generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB) xA (ρA + ρB) ≤ ρA / (ρA + ρB)) ∧
      (∀ xB ∈ Set.Ioi 0,
        ρA / (ρA + ρB) ≤ generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB) (ρA + ρB) xB) := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hval : duelHitProb ρA (ρA + ρB) = ρA / (ρA + ρB) :=
    duelHitProb_eq_div_of_le hAB (by linarith)
  have heq := generalDuelWinProbA_equilibrium (s := Set.Ioi 0)
    (duelHitProb_antitoneOn hA.le) (duelHitProb_antitoneOn hB.le)
    hAB (duelHitProb_add_eq_one hA hB)
  rcases heq with ⟨hle, _, hge, _, hAA, _⟩
  rw [hval] at hle hge hAA
  exact ⟨hval, hAA, hle, hge⟩

/-- Equilibrium win probability for duelist `B` in the parametric model (Eq. `\label{AAB}`). -/
theorem duelHitProb_equilibrium_winProbB {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    duelHitProb ρB (ρA + ρB) = ρB / (ρA + ρB) ∧
      1 - generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB) (ρA + ρB) (ρA + ρB) =
        ρB / (ρA + ρB) := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hval : duelHitProb ρB (ρA + ρB) = ρB / (ρA + ρB) :=
    duelHitProb_eq_div_of_le hAB (by linarith)
  have hAeq := (duelHitProb_equilibrium_winProbA hA hB).2.1
  refine ⟨hval, ?_⟩
  rw [hAeq]
  field_simp
  ring

/-- Bradley–Terry log-reparametrization of Eq. `\label{AAB}`: under `ρ ↦ log ρ`, the win
probability `ρA / (ρA + ρB)` equals the logistic function `exp (log ρA - log ρB) /
(1 + exp (log ρA - log ρB))`. -/
theorem duelHitProb_eq_bradleyTerry {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    ρA / (ρA + ρB) =
      Real.exp (Real.log ρA - Real.log ρB) / (1 + Real.exp (Real.log ρA - Real.log ρB)) := by
  rw [Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  field_simp
  rw [add_comm]

/-! ### Unknown opponent accuracy model and first-order `O(σ)` scaling -/

/-- Win probability of duelist `A` when `A` perceives `B`'s accuracy as `ρB + ξA` (firing at
`ρA + ρB + ξA`) and `B` perceives `A`'s accuracy as `ρA + ξB` (firing at `ρA + ρB + ξB`). -/
noncomputable def duelWinProbA (ρA ρB ξA ξB : ℝ) : ℝ :=
  if ξB < ξA then ρA / (ρA + ρB + ξA) else 1 - ρB / (ρA + ρB + ξB)

lemma duelWinProbA_def (ρA ρB ξA ξB : ℝ) :
    duelWinProbA ρA ρB ξA ξB =
      if ξB < ξA then ρA / (ρA + ρB + ξA) else 1 - ρB / (ρA + ρB + ξB) := rfl

@[simp]
lemma duelWinProbA_zero {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    duelWinProbA ρA ρB 0 0 = ρA / (ρA + ρB) := by
  rw [duelWinProbA_def, ite_eq_right (lt_irrefl 0), add_zero]
  field_simp [(add_pos hA hB).ne']
  ring

/-- Bridge to the general duel model: whenever `-ρB ≤ ξA` and `-ρA ≤ ξB`, `duelWinProbA`
coincides with `generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB)` at planned firing
distances `ρA + ρB + ξA` and `ρA + ρB + ξB`. -/
theorem duelWinProbA_eq_generalDuelWinProbA {ρA ρB ξA ξB : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB) (hξA : -ρB ≤ ξA) (hξB : -ρA ≤ ξB) :
    duelWinProbA ρA ρB ξA ξB =
      generalDuelWinProbA (duelHitProb ρA) (duelHitProb ρB) (ρA + ρB + ξA) (ρA + ρB + ξB) := by
  have hxA_pos : 0 < ρA + ρB + ξA := by linarith
  have hxB_pos : 0 < ρA + ρB + ξB := by linarith
  rw [duelWinProbA_def, generalDuelWinProbA_def]
  have hlt : (ρA + ρB + ξB < ρA + ρB + ξA) ↔ (ξB < ξA) := by
    constructor <;> intro h <;> linarith
  rw [if_congr hlt rfl rfl]
  split_ifs
  · rw [duelHitProb_eq_div_of_le hxA_pos (by linarith)]
  · rw [duelHitProb_eq_div_of_le hxB_pos (by linarith)]

private lemma half_add_le_add_mul {c M σ x : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hx : |x| ≤ M) (hσ : |σ| < c / (2 * (M + 1))) :
    c / 2 ≤ c + σ * x := by
  have hM1 : 0 < M + 1 := by linarith
  have hmul : |σ * x| ≤ c / 2 := by
    rw [abs_mul]
    calc |σ| * |x| ≤ (c / (2 * (M + 1))) * M :=
          mul_le_mul hσ.le hx (abs_nonneg x) (by positivity)
      _ ≤ (c / (2 * (M + 1))) * (M + 1) := by gcongr; linarith
      _ = c / 2 := by field_simp [hM1.ne']
  linarith [neg_abs_le (σ * x)]

private lemma duelWinProbA_slope_pos_formula {ρA ρB a b σ : ℝ} (hAB : 0 < ρA + ρB)
    (hσ : 0 < σ) (ha : ρA + ρB + σ * a ≠ 0) (hb : ρA + ρB + σ * b ≠ 0) :
    (duelWinProbA ρA ρB (σ * a) (σ * b) - ρA / (ρA + ρB)) / σ =
      if b < a then -(ρA * a) / ((ρA + ρB) * (ρA + ρB + σ * a))
      else ρB * b / ((ρA + ρB) * (ρA + ρB + σ * b)) := by
  have hcmp : (σ * b < σ * a) ↔ b < a := mul_lt_mul_iff_right₀ hσ
  rw [duelWinProbA_def, if_congr hcmp rfl rfl, div_eq_iff hσ.ne']
  split_ifs
  · field_simp [hAB.ne', ha]
    ring
  · field_simp [hAB.ne', hb]
    ring

private lemma duelWinProbA_slope_neg_formula {ρA ρB a b σ : ℝ} (hAB : 0 < ρA + ρB)
    (hσ : σ < 0) (ha : ρA + ρB + σ * a ≠ 0) (hb : ρA + ρB + σ * b ≠ 0) :
    (duelWinProbA ρA ρB (σ * a) (σ * b) - ρA / (ρA + ρB)) / σ =
      if a < b then -(ρA * a) / ((ρA + ρB) * (ρA + ρB + σ * a))
      else ρB * b / ((ρA + ρB) * (ρA + ρB + σ * b)) := by
  have hcmp : (σ * b < σ * a) ↔ a < b :=
    ⟨fun h ↦ lt_of_mul_lt_mul_of_nonpos_left h hσ.le, fun h ↦ mul_lt_mul_of_neg_left h hσ⟩
  rw [duelWinProbA_def, if_congr hcmp rfl rfl, div_eq_iff hσ.ne]
  split_ifs
  · field_simp [hAB.ne', ha]
    ring
  · field_simp [hAB.ne', hb]
    ring

private lemma duelWinProbA_slope_norm_bound {ρA ρB a b σ M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hσne : σ ≠ 0) (hσlt : |σ| < (ρA + ρB) / (2 * (M + 1))) :
    ‖(duelWinProbA ρA ρB (σ * a) (σ * b) - ρA / (ρA + ρB)) / σ‖ ≤
      max ρA ρB * M / ((ρA + ρB) * ((ρA + ρB) / 2)) := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hM0 : 0 ≤ M := (abs_nonneg a).trans ha
  have hden_pos : 0 < (ρA + ρB) * ((ρA + ρB) / 2) := mul_pos hAB (half_pos hAB)
  have hda : (ρA + ρB) / 2 ≤ ρA + ρB + σ * a := half_add_le_add_mul hAB hM0 ha hσlt
  have hdb : (ρA + ρB) / 2 ≤ ρA + ρB + σ * b := half_add_le_add_mul hAB hM0 hb hσlt
  have hda_pos : 0 < ρA + ρB + σ * a := lt_of_lt_of_le (half_pos hAB) hda
  have hdb_pos : 0 < ρA + ρB + σ * b := lt_of_lt_of_le (half_pos hAB) hdb
  have htermA : ‖-(ρA * a) / ((ρA + ρB) * (ρA + ρB + σ * a))‖ ≤
      max ρA ρB * M / ((ρA + ρB) * ((ρA + ρB) / 2)) := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hA, abs_mul, abs_of_pos hAB,
      abs_of_pos hda_pos]
    exact div_le_div₀ (by positivity) (mul_le_mul (le_max_left ρA ρB) ha (abs_nonneg a)
      (by positivity)) hden_pos (mul_le_mul_of_nonneg_left hda hAB.le)
  have htermB : ‖ρB * b / ((ρA + ρB) * (ρA + ρB + σ * b))‖ ≤
      max ρA ρB * M / ((ρA + ρB) * ((ρA + ρB) / 2)) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hB, abs_mul, abs_of_pos hAB,
      abs_of_pos hdb_pos]
    exact div_le_div₀ (by positivity) (mul_le_mul (le_max_right ρA ρB) hb (abs_nonneg b)
      (by positivity)) hden_pos (mul_le_mul_of_nonneg_left hdb hAB.le)
  rcases lt_or_gt_of_ne hσne with hσneg | hσpos
  · rw [duelWinProbA_slope_neg_formula hAB hσneg hda_pos.ne' hdb_pos.ne']
    split_ifs <;> assumption
  · rw [duelWinProbA_slope_pos_formula hAB hσpos hda_pos.ne' hdb_pos.ne']
    split_ifs <;> assumption

private lemma measurable_duelWinProbA_comp {Ω : Type*} [MeasurableSpace Ω]
    {ZA ZB : Ω → ℝ} (hZA : Measurable ZA) (hZB : Measurable ZB) (ρA ρB σ : ℝ) :
    Measurable fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω) := by
  unfold duelWinProbA
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_lt (measurable_const.mul hZB) (measurable_const.mul hZA)
  · exact measurable_const.div (measurable_const.add (measurable_const.mul hZA))
  · exact measurable_const.sub
      (measurable_const.div (measurable_const.add (measurable_const.mul hZB)))

private lemma integrable_duelWinProbA_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M σ : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hσlt : |σ| < (ρA + ρB) / (2 * (M + 1))) :
    Integrable (fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)) P := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hbdA.exists
    exact (abs_nonneg _).trans hω
  have hbound : ∀ᵐ ω ∂P,
      ‖duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)‖ ≤
        max (ρA / ((ρA + ρB) / 2)) (1 + ρB / ((ρA + ρB) / 2)) := by
    filter_upwards [hbdA, hbdB] with ω ha hb
    have ha_low := half_add_le_add_mul hAB hM0 ha hσlt
    have hb_low := half_add_le_add_mul hAB hM0 hb hσlt
    rw [duelWinProbA_def, Real.norm_eq_abs]
    split_ifs
    · rw [abs_div, abs_of_pos hA, abs_of_pos (lt_of_lt_of_le (half_pos hAB) ha_low)]
      exact (div_le_div_of_nonneg_left hA.le (half_pos hAB) ha_low).trans (le_max_left _ _)
    · refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_div, abs_of_pos hB, abs_of_pos (lt_of_lt_of_le (half_pos hAB) hb_low)]
      exact (add_le_add_right (div_le_div_of_nonneg_left hB.le (half_pos hAB) hb_low) 1).trans
        (le_max_right _ _)
  exact Integrable.of_bound
    (measurable_duelWinProbA_comp hZA hZB ρA ρB σ).aestronglyMeasurable _ hbound

private lemma integral_comp_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ZA ZB : Ω → ℝ}
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) :
    P[fun ω ↦ φ (ZA ω, ZB ω)] = P[fun ω ↦ φ (ZB ω, ZA ω)] := by
  change ∫ ω, φ (ZA ω, ZB ω) ∂P = ∫ ω, φ (ZB ω, ZA ω) ∂P
  rw [← integral_map hexch.aemeasurable_fst hφ.aestronglyMeasurable, hexch.map_eq,
    integral_map hexch.aemeasurable_snd hφ.aestronglyMeasurable]

private lemma integral_indicator_lt_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {M : ℝ}
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0) :
    P[fun ω ↦ if ZB ω < ZA ω then ZA ω else 0] = (1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] ∧
      P[fun ω ↦ if ZA ω < ZB ω then ZB ω else 0] = (1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] := by
  have hintA : Integrable ZA P :=
    Integrable.of_bound hZA.aestronglyMeasurable M (hbdA.mono fun _ h ↦ h)
  have hintB : Integrable ZB P :=
    Integrable.of_bound hZB.aestronglyMeasurable M (hbdB.mono fun _ h ↦ h)
  have hmeanB : P[ZB] = 0 := by
    have hZ : IdentDistrib ZA ZB P P := hexch.comp measurable_fst
    rw [← hZ.integral_eq, hmean]
  have hint_posA : Integrable (fun ω ↦ if ZB ω < ZA ω then ZA ω else 0) P :=
    hintA.norm.mono'
      (Measurable.ite (measurableSet_lt hZB hZA) hZA measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hint_posB : Integrable (fun ω ↦ if ZA ω < ZB ω then ZB ω else 0) P :=
    hintB.norm.mono'
      (Measurable.ite (measurableSet_lt hZA hZB) hZB measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hswap : P[fun ω ↦ if ZB ω < ZA ω then ZA ω else 0] =
      P[fun ω ↦ if ZA ω < ZB ω then ZB ω else 0] := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then p.1 else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        measurable_fst measurable_const
    exact integral_comp_of_identDistrib hexch hm
  have hne_ae : ∀ᵐ ω ∂P, ZA ω ≠ ZB ω := by simpa [ae_iff] using hne
  have hae_max : (fun ω ↦ (if ZB ω < ZA ω then ZA ω else 0) +
      (if ZA ω < ZB ω then ZB ω else 0)) =ᵐ[P] fun ω ↦ max (ZA ω) (ZB ω) := by
    filter_upwards [hne_ae] with ω hω
    rcases lt_trichotomy (ZA ω) (ZB ω) with hlt | heq | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, zero_add, max_eq_right hlt.le]
    · exact False.elim (hω heq)
    · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le), add_zero, max_eq_left hgt.le]
  have hmax_eq : P[fun ω ↦ max (ZA ω) (ZB ω)] = (1 / 2 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] := by
    have hpt : (fun ω ↦ max (ZA ω) (ZB ω)) =
        fun ω ↦ ((ZA ω + ZB ω) + |ZA ω - ZB ω|) / 2 := by
      funext ω
      rcases le_total (ZA ω) (ZB ω) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hint_sum : Integrable (fun ω ↦ ZA ω + ZB ω) P := hintA.add hintB
    have hint_abs : Integrable (fun ω ↦ |ZA ω - ZB ω|) P := (hintA.sub hintB).abs
    rw [hpt, integral_div]
    change (∫ ω, (ZA ω + ZB ω) + |ZA ω - ZB ω| ∂P) / 2 =
      (1 / 2 : ℝ) * ∫ ω, |ZA ω - ZB ω| ∂P
    rw [integral_add hint_sum hint_abs]
    have hz : ∫ ω, ZA ω + ZB ω ∂P = 0 := by
      rw [integral_add hintA hintB, hmean, hmeanB, add_zero]
    rw [hz, zero_add]
    ring
  have hsum : P[fun ω ↦ if ZB ω < ZA ω then ZA ω else 0] +
      P[fun ω ↦ if ZA ω < ZB ω then ZB ω else 0] =
        (1 / 2 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] := by
    rw [← integral_add hint_posA hint_posB, integral_congr_ae hae_max, hmax_eq]
  rw [← hswap] at hsum
  refine ⟨by linarith, by linarith⟩

private lemma integral_indicator_lt_mul_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {M : ℝ}
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0) :
    P[fun ω ↦ if ZA ω < ZB ω then ZA ω else 0] = -(1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] ∧
      P[fun ω ↦ if ZB ω < ZA ω then ZB ω else 0] = -(1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|] := by
  have hneg := integral_indicator_lt_mul_eq (ZA := fun ω ↦ -ZA ω) (ZB := fun ω ↦ -ZB ω)
    hZA.neg hZB.neg
    (hbdA.mono fun ω h ↦ by simpa only [abs_neg] using h)
    (hbdB.mono fun ω h ↦ by simpa only [abs_neg] using h)
    (by change ∫ ω, -ZA ω ∂P = 0; rw [integral_neg, hmean, neg_zero])
    (hexch.comp (measurable_neg.prodMap measurable_neg))
    (by simpa [neg_inj] using hne)
  have h1 : (fun ω ↦ if -ZB ω < -ZA ω then -ZA ω else 0) =
      fun ω ↦ -(if ZA ω < ZB ω then ZA ω else 0) := by
    funext ω; by_cases h : ZA ω < ZB ω <;> simp [h]
  have h2 : (fun ω ↦ if -ZA ω < -ZB ω then -ZB ω else 0) =
      fun ω ↦ -(if ZB ω < ZA ω then ZB ω else 0) := by
    funext ω; by_cases h : ZB ω < ZA ω <;> simp [h]
  have h3 : (fun ω ↦ |-ZA ω - -ZB ω|) = fun ω ↦ |ZA ω - ZB ω| := by
    funext ω; rw [← abs_neg (ZA ω - ZB ω)]; congr 1; ring
  rw [h1, h2, h3] at hneg
  simp_rw [integral_neg] at hneg
  exact ⟨by linarith [hneg.1], by linarith [hneg.2]⟩

private lemma tendsto_slope_duelWinProbA_within {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hne : P {ω | ZA ω = ZB ω} = 0)
    {s : Set ℝ} (hs : s = Set.Ioi 0 ∨ s = Set.Iio 0)
    (hs_mem : ∀ᶠ σ in 𝓝[s] (0 : ℝ), |σ| < (ρA + ρB) / (2 * (M + 1)) ∧ σ ≠ 0) :
    let f : Ω → ℝ := fun ω ↦
      if (if s = Set.Ioi 0 then ZB ω < ZA ω else ZA ω < ZB ω)
      then -(ρA * ZA ω) / (ρA + ρB) ^ 2 else ρB * ZB ω / (ρA + ρB) ^ 2
    Tendsto (slope (fun σ ↦ P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)]) 0)
      (𝓝[s] 0) (𝓝 P[f]) := by
  intro f
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hbdA.exists
    exact (abs_nonneg _).trans hω
  let F : ℝ → Ω → ℝ := fun σ ω ↦ (duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω) - ρA / (ρA + ρB)) / σ
  have hF_meas : ∀ᶠ σ in 𝓝[s] (0 : ℝ), AEStronglyMeasurable (F σ) P :=
    Eventually.of_forall fun σ ↦
      (((measurable_duelWinProbA_comp hZA hZB ρA ρB σ).sub measurable_const).div_const
        σ).aestronglyMeasurable
  have hF_bound : ∀ᶠ σ in 𝓝[s] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖F σ ω‖ ≤ max ρA ρB * M / ((ρA + ρB) * ((ρA + ρB) / 2)) := by
    filter_upwards [hs_mem] with σ ⟨hσlt, hσne⟩
    filter_upwards [hbdA, hbdB] with ω ha hb
    exact duelWinProbA_slope_norm_bound hA hB ha hb hσne hσlt
  have hne_ae : ∀ᵐ ω ∂P, ZA ω ≠ ZB ω := by simpa [ae_iff] using hne
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun σ ↦ F σ ω) (𝓝[s] 0) (𝓝 (f ω)) := by
    filter_upwards [hne_ae, hbdA, hbdB] with ω _ ha hb
    let p : Prop := if s = Set.Ioi 0 then ZB ω < ZA ω else ZA ω < ZB ω
    have hcont : ContinuousAt (fun σ : ℝ ↦
        if p then -(ρA * ZA ω) / ((ρA + ρB) * (ρA + ρB + σ * ZA ω))
        else ρB * ZB ω / ((ρA + ρB) * (ρA + ρB + σ * ZB ω))) 0 := by
      by_cases hp : p <;> simp only [hp, ↓reduceIte]
      · refine ContinuousAt.div continuousAt_const
          (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
          (by simp [hAB.ne'])
      · refine ContinuousAt.div continuousAt_const
          (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
          (by simp [hAB.ne'])
    have hval0 : (if p then -(ρA * ZA ω) / ((ρA + ρB) * (ρA + ρB + 0 * ZA ω))
        else ρB * ZB ω / ((ρA + ρB) * (ρA + ρB + 0 * ZB ω))) = f ω := by
      dsimp [f, p]
      split_ifs <;> ring
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := s))
    rw [hval0] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs_mem] with σ hσ ⟨hσlt, _⟩
    have hden_pos : ∀ x : ℝ, |x| ≤ M → ρA + ρB + σ * x ≠ 0 := fun x hx ↦
      (lt_of_lt_of_le (half_pos hAB) (half_add_le_add_mul hAB hM0 hx hσlt)).ne'
    rcases hs with rfl | rfl
    · simpa [F, p] using
        (duelWinProbA_slope_pos_formula hAB hσ (hden_pos _ ha) (hden_pos _ hb)).symm
    · have hne_io : ¬((Set.Iio (0 : ℝ)) = Set.Ioi 0) := fun h ↦ by
        have hmem : (-1 : ℝ) ∈ Set.Iio 0 := by norm_num
        rw [h] at hmem
        norm_num at hmem
      simpa [F, p, hne_io] using
        (duelWinProbA_slope_neg_formula hAB hσ (hden_pos _ ha) (hden_pos _ hb)).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω ↦ max ρA ρB * M / ((ρA + ρB) * ((ρA + ρB) / 2)))
    hF_meas hF_bound (integrable_const _) hF_lim
  refine hdct.congr' ?_
  filter_upwards [hs_mem] with σ ⟨hσlt, _⟩
  have hint1 : Integrable (fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)) P :=
    integrable_duelWinProbA_of_bound hZA hZB hA hB hbdA hbdB hσlt
  have h0 : P[fun ω ↦ duelWinProbA ρA ρB (0 * ZA ω) (0 * ZB ω)] = ρA / (ρA + ρB) := by
    simp [zero_mul, duelWinProbA_zero hA hB]
  rw [slope_def_field, sub_zero, h0]
  dsimp only [F]
  rw [integral_div, integral_sub hint1 (integrable_const (ρA / (ρA + ρB))), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

private lemma integral_duelWinProbA_limit_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hne : P {ω | ZA ω = ZB ω} = 0)
    (cA cB : ℝ)
    (hcA : P[fun ω ↦ if ZB ω < ZA ω then ZA ω else 0] = cA)
    (hcB : P[fun ω ↦ if ZA ω < ZB ω then ZB ω else 0] = cB) :
    P[fun ω ↦ if ZB ω < ZA ω then -(ρA * ZA ω) / (ρA + ρB) ^ 2
      else ρB * ZB ω / (ρA + ρB) ^ 2] =
      -(ρA / (ρA + ρB) ^ 2) * cA + (ρB / (ρA + ρB) ^ 2) * cB := by
  have hintA : Integrable (fun ω ↦ if ZB ω < ZA ω then ZA ω else 0) P :=
    (Integrable.of_bound hZA.aestronglyMeasurable M (hbdA.mono fun _ h ↦ h)).norm.mono'
      (Measurable.ite (measurableSet_lt hZB hZA) hZA measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hintB : Integrable (fun ω ↦ if ZA ω < ZB ω then ZB ω else 0) P :=
    (Integrable.of_bound hZB.aestronglyMeasurable M (hbdB.mono fun _ h ↦ h)).norm.mono'
      (Measurable.ite (measurableSet_lt hZA hZB) hZB measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hne_ae : ∀ᵐ ω ∂P, ZA ω ≠ ZB ω := by simpa [ae_iff] using hne
  have hae : (fun ω ↦ if ZB ω < ZA ω then -(ρA * ZA ω) / (ρA + ρB) ^ 2
      else ρB * ZB ω / (ρA + ρB) ^ 2) =ᵐ[P]
      fun ω ↦ -(ρA / (ρA + ρB) ^ 2) * (if ZB ω < ZA ω then ZA ω else 0) +
        (ρB / (ρA + ρB) ^ 2) * (if ZA ω < ZB ω then ZB ω else 0) := by
    filter_upwards [hne_ae] with ω hω
    rcases lt_trichotomy (ZA ω) (ZB ω) with hlt | heq | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
      ring
    · exact False.elim (hω heq)
    · rw [ite_eq_left hgt, ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le)]
      ring
  rw [integral_congr_ae hae, integral_add (hintA.const_mul _) (hintB.const_mul _),
    integral_const_mul, integral_const_mul, hcA, hcB]

/-- First-order `O(σ)` scaling for `σ ≥ 0` (lines 663–665): under bounded mean-zero
exchangeable errors `(ZA, ZB)` with `P {ZA = ZB} = 0`, the right-hand derivative of
`σ ↦ E[duelWinProbA ρA ρB (σ * ZA) (σ * ZB)]` at `σ = 0` equals
`((ρB - ρA) / (4 * (ρA + ρB)²)) * E[|ZA - ZB|]`. -/
theorem hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0) :
    HasDerivWithinAt
      (fun σ ↦ P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)])
      ((ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|])
      (Set.Ici 0) 0 := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hbdA.exists
    exact (abs_nonneg _).trans hω
  have hδ : (0 : ℝ) < (ρA + ρB) / (2 * (M + 1)) := by positivity
  have hs_mem : ∀ᶠ σ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ),
      |σ| < (ρA + ρB) / (2 * (M + 1)) ∧ σ ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with σ hσ
    exact ⟨by rw [abs_of_pos hσ.1]; exact hσ.2, hσ.1.ne'⟩
  have ht := tendsto_slope_duelWinProbA_within hZA hZB hA hB hbdA hbdB hne (Or.inl rfl) hs_mem
  simp only [↓reduceIte] at ht
  have ⟨hcA, hcB⟩ := integral_indicator_lt_mul_eq hZA hZB hbdA hbdB hmean hexch hne
  have hval := integral_duelWinProbA_limit_eq (ρA := ρA) (ρB := ρB)
    hZA hZB hbdA hbdB hne _ _ hcA hcB
  have hcoeff : -(ρA / (ρA + ρB) ^ 2) * ((1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|]) +
      ρB / (ρA + ρB) ^ 2 * ((1 / 4 : ℝ) * P[fun ω ↦ |ZA ω - ZB ω|]) =
      (ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|] := by
    field_simp
    ring
  rw [hval, hcoeff] at ht
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  exact ht

/-- Left-hand derivative at `σ = 0⁻` for `σ ↦ E[duelWinProbA ρA ρB (σ * ZA) (σ * ZB)]`: the sign
reverses to `-((ρB - ρA) / (4 * (ρA + ρB)²)) * E[|ZA - ZB|]`, exhibiting the `|σ|` cusp at `0`. -/
theorem hasDerivWithinAt_Iic_duelWinProbA_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0) :
    HasDerivWithinAt
      (fun σ ↦ P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)])
      (-((ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|]))
      (Set.Iic 0) 0 := by
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hbdA.exists
    exact (abs_nonneg _).trans hω
  have hδ : (0 : ℝ) < (ρA + ρB) / (2 * (M + 1)) := by positivity
  have hs_mem : ∀ᶠ σ in 𝓝[Set.Iio (0 : ℝ)] (0 : ℝ),
      |σ| < (ρA + ρB) / (2 * (M + 1)) ∧ σ ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with σ hσ
    exact ⟨by rw [abs_of_neg hσ.2]; linarith [hσ.1], hσ.2.ne⟩
  have ht := tendsto_slope_duelWinProbA_within hZA hZB hA hB hbdA hbdB hne (Or.inr rfl) hs_mem
  have hne_io : ¬((Set.Iio (0 : ℝ)) = Set.Ioi 0) := fun h ↦ by
    have hmem : (-1 : ℝ) ∈ Set.Iio 0 := by norm_num
    rw [h] at hmem
    norm_num at hmem
  simp only [hne_io, ↓reduceIte] at ht
  have ⟨hcA, hcB⟩ := integral_indicator_lt_mul_neg_eq hZA hZB hbdA hbdB hmean hexch hne
  have hintA : Integrable (fun ω ↦ if ZA ω < ZB ω then ZA ω else 0) P :=
    (Integrable.of_bound hZA.aestronglyMeasurable M (hbdA.mono fun _ h ↦ h)).norm.mono'
      (Measurable.ite (measurableSet_lt hZA hZB) hZA measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hintB : Integrable (fun ω ↦ if ZB ω < ZA ω then ZB ω else 0) P :=
    (Integrable.of_bound hZB.aestronglyMeasurable M (hbdB.mono fun _ h ↦ h)).norm.mono'
      (Measurable.ite (measurableSet_lt hZB hZA) hZB measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hne_ae : ∀ᵐ ω ∂P, ZA ω ≠ ZB ω := by simpa [ae_iff] using hne
  have hae : (fun ω ↦ if ZA ω < ZB ω then -(ρA * ZA ω) / (ρA + ρB) ^ 2
      else ρB * ZB ω / (ρA + ρB) ^ 2) =ᵐ[P]
      fun ω ↦ -(ρA / (ρA + ρB) ^ 2) * (if ZA ω < ZB ω then ZA ω else 0) +
        (ρB / (ρA + ρB) ^ 2) * (if ZB ω < ZA ω then ZB ω else 0) := by
    filter_upwards [hne_ae] with ω hω
    rcases lt_trichotomy (ZA ω) (ZB ω) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le)]; ring
    · exact False.elim (hω heq)
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
      ring
  have hswap_eq : P[fun ω ↦ if ZA ω < ZB ω then -(ρA * ZA ω) / (ρA + ρB) ^ 2
      else ρB * ZB ω / (ρA + ρB) ^ 2] =
      -((ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|]) := by
    rw [integral_congr_ae hae, integral_add (hintA.const_mul _) (hintB.const_mul _),
      integral_const_mul, integral_const_mul, hcA, hcB]
    field_simp
    ring
  rw [hswap_eq] at ht
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  exact ht

/-- Two-sided `|σ|` first-order scaling limit: as `σ → 0` (`σ ≠ 0`),
`(E[duelWinProbA ρA ρB (σ * ZA) (σ * ZB)] - ρA / (ρA + ρB)) / |σ|` converges to
`((ρB - ρA) / (4 * (ρA + ρB)²)) * E[|ZA - ZB|]`. -/
theorem tendsto_duelWinProbA_sub_div_abs_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0) :
    Tendsto
      (fun σ ↦ (P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)] - ρA / (ρA + ρB)) / |σ|)
      (𝓝[≠] 0)
      (𝓝 ((ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|])) := by
  let F : ℝ → ℝ := fun σ ↦ P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)]
  let L : ℝ := (ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|]
  have hF0 : F 0 = ρA / (ρA + ρB) := by
    simp [F, zero_mul, duelWinProbA_zero hA hB]
  have hF0' : ∫ x, duelWinProbA ρA ρB (0 * ZA x) (0 * ZB x) ∂P = ρA / (ρA + ρB) := by
    simp [zero_mul, duelWinProbA_zero hA hB]
  have hpos := (hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable hZA hZB hA hB hbdA hbdB
    hmean hexch hne).mono Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hpos
  have hneg := (hasDerivWithinAt_Iic_duelWinProbA_of_exchangeable hZA hZB hA hB hbdA hbdB
    hmean hexch hne).mono Iio_subset_Iic_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hneg
  have hsplit : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
    rw [← nhdsWithin_union, Iio_union_Ioi]
  rw [hsplit]
  refine Tendsto.sup ?_ ?_
  · have hneg' : Tendsto (fun σ ↦ -(slope F 0 σ)) (𝓝[<] 0) (𝓝 (-(-L))) := hneg.neg
    rw [neg_neg] at hneg'
    refine hneg'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : σ < 0)
    rw [slope_def_field, sub_zero, hF0, abs_of_neg hσ]
    ring
  · refine hpos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [slope_def_field, sub_zero, hF0', abs_of_pos hσ]

private lemma identDistrib_swap_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB)
    (hind : IndepFun ZA ZB P) (hid : IdentDistrib ZA ZB P P) :
    IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P := by
  refine ⟨(hZA.prodMk hZB).aemeasurable, (hZB.prodMk hZA).aemeasurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hZA.aemeasurable hZB.aemeasurable,
    hind.symm.map_prod_eq_prod_map_map hZB.aemeasurable hZA.aemeasurable, hid.map_eq]

private lemma measure_eq_zero_of_indepFun_of_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB)
    (hind : IndepFun ZA ZB P) [NullSingletonClass (P.map ZA)] :
    P {ω | ZA ω = ZB ω} = 0 := by
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {ω | ZA ω = ZB ω} = (fun ω ↦ (ZA ω, ZB ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply (hZA.prodMk hZB) hdiag,
    hind.map_prod_eq_prod_map_map hZA.aemeasurable hZB.aemeasurable,
    Measure.prod_apply_symm hdiag]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hsec : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
  rw [hsec, measure_singleton]
  rfl

/-- First-order `O(σ)` scaling (lines 663–665) for i.i.d. bounded mean-zero errors with an
atomless common law (`NullSingletonClass (P.map ZA)`). -/
theorem hasDerivWithinAt_Ici_duelWinProbA_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0) (hind : IndepFun ZA ZB P) (hid : IdentDistrib ZA ZB P P)
    [NullSingletonClass (P.map ZA)] :
    HasDerivWithinAt
      (fun σ ↦ P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)])
      ((ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|])
      (Set.Ici 0) 0 :=
  hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable hZA hZB hA hB hbdA hbdB hmean
    (identDistrib_swap_of_indepFun hZA hZB hind hid)
    (measure_eq_zero_of_indepFun_of_nullSingletonClass hZA hZB hind)

/-- When `A` is the worse shot (`ρA < ρB`) and `E[|ZA - ZB|] > 0`, the first-order `σ`-slope
is strictly positive, so `A` strictly improves their win probability for all sufficiently small
`σ > 0`. -/
theorem duelWinProbA_linear_slope_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ZA ZB : Ω → ℝ}
    (hZA : Measurable ZA) (hZB : Measurable ZB) {ρA ρB M : ℝ}
    (hA : 0 < ρA) (hAB : ρA < ρB)
    (hbdA : ∀ᵐ ω ∂P, |ZA ω| ≤ M) (hbdB : ∀ᵐ ω ∂P, |ZB ω| ≤ M)
    (hmean : P[ZA] = 0)
    (hexch : IdentDistrib (fun ω ↦ (ZA ω, ZB ω)) (fun ω ↦ (ZB ω, ZA ω)) P P)
    (hne : P {ω | ZA ω = ZB ω} = 0)
    (habs : 0 < P[fun ω ↦ |ZA ω - ZB ω|]) :
    0 < (ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|] ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        ρA / (ρA + ρB) < P[fun ω ↦ duelWinProbA ρA ρB (σ * ZA ω) (σ * ZB ω)] := by
  have hB : 0 < ρB := hA.trans hAB
  have hc_pos : 0 < (ρB - ρA) / (4 * (ρA + ρB) ^ 2) * P[fun ω ↦ |ZA ω - ZB ω|] :=
    mul_pos (div_pos (sub_pos.mpr hAB) (by positivity)) habs
  refine ⟨hc_pos, ?_⟩
  have hd := hasDerivWithinAt_Ici_duelWinProbA_of_exchangeable hZA hZB hA hB hbdA hbdB
    hmean hexch hne
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have hevt := (hd.eventually (eventually_gt_nhds hc_pos)).and self_mem_nhdsWithin
  filter_upwards [hevt] with σ ⟨hslope, hσ⟩
  have h0 : P[fun ω ↦ duelWinProbA ρA ρB (0 * ZA ω) (0 * ZB ω)] = ρA / (ρA + ρB) := by
    simp [zero_mul, duelWinProbA_zero hA hB]
  rw [slope_def_field, sub_zero, h0] at hslope
  have hpos_mul := mul_pos hslope hσ
  rwa [div_mul_cancel₀ _ hσ.ne', sub_pos] at hpos_mul

/-- Intended-domain witness with i.i.d. `Uniform(-1, 1)` perception errors `(ZA, ZB)` and
`ρA = 2`, `ρB = 3` (satisfying `1 < ρA < ρB`): `E[|ZA - ZB|] = 2 / 3`, the right-hand derivative
at `σ = 0⁺` is `1 / 150 > 0`, and the win probability is not two-sided differentiable at `σ = 0`
due to the `|σ|` cusp. -/
theorem exists_duelWinProbA_uniform_witness :
    let μ := uniformMeasure (-1 : ℝ) 1
    let P := μ.prod μ
    let f : ℝ → ℝ := fun σ ↦ P[fun p : ℝ × ℝ ↦ duelWinProbA 2 3 (σ * p.1) (σ * p.2)]
    IsProbabilityMeasure P ∧
      P[fun p : ℝ × ℝ ↦ |p.1 - p.2|] = (2 / 3 : ℝ) ∧
      HasDerivWithinAt f ((1 : ℝ) / 150) (Set.Ici 0) 0 ∧
      (0 : ℝ) < (1 : ℝ) / 150 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  let μ : Measure ℝ := uniformMeasure (-1 : ℝ) 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  let f : ℝ → ℝ := fun σ ↦ P[fun p : ℝ × ℝ ↦ duelWinProbA 2 3 (σ * p.1) (σ * p.2)]
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure hlt
  have hP : IsProbabilityMeasure P := inferInstance
  have hnull : NullSingletonClass μ := ⟨fun x ↦ by
    change uniformMeasure (-1) 1 {x} = 0
    rw [uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  have hmap : P.map Prod.fst = μ := by simp [P]
  have hnull_map : NullSingletonClass (P.map Prod.fst) := hmap.symm ▸ hnull
  have hbdA : ∀ᵐ p ∂P, |p.1| ≤ 1 := by
    rw [ae_iff]
    have hpre : {p : ℝ × ℝ | ¬ |p.1| ≤ 1} = Prod.fst ⁻¹' ({x : ℝ | |x| ≤ 1}ᶜ) := rfl
    rw [hpre,
      ← Measure.map_apply measurable_fst
        (measurableSet_le continuous_abs.measurable measurable_const).compl,
      Measure.map_fst_prod, measure_univ, one_smul]
    change μ {x : ℝ | ¬ |x| ≤ 1} = 0
    rw [← ae_iff]
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (-1 : ℝ)) (b := 1)] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hbdB : ∀ᵐ p ∂P, |p.2| ≤ 1 := by
    rw [ae_iff]
    have hpre : {p : ℝ × ℝ | ¬ |p.2| ≤ 1} = Prod.snd ⁻¹' ({x : ℝ | |x| ≤ 1}ᶜ) := rfl
    rw [hpre,
      ← Measure.map_apply measurable_snd
        (measurableSet_le continuous_abs.measurable measurable_const).compl,
      Measure.map_snd_prod, measure_univ, one_smul]
    change μ {x : ℝ | ¬ |x| ≤ 1} = 0
    rw [← ae_iff]
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (-1 : ℝ)) (b := 1)] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hmean : P[Prod.fst] = 0 := by
    change ∫ p : ℝ × ℝ, id p.1 ∂(μ.prod μ) = 0
    rw [← MeasureTheory.integral_map measurable_fst.aemeasurable aestronglyMeasurable_id,
      Measure.map_fst_prod]
    simp [μ, integral_id_uniformMeasure hlt]
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hid : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P P :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp [P]⟩
  have hexch := identDistrib_swap_of_indepFun measurable_fst measurable_snd hind hid
  have hne : P {p : ℝ × ℝ | p.1 = p.2} = 0 :=
    measure_eq_zero_of_indepFun_of_nullSingletonClass measurable_fst measurable_snd hind
  have habs_val : P[fun p : ℝ × ℝ ↦ |p.1 - p.2|] = (2 / 3 : ℝ) := by
    have hbd_sub : ∀ᵐ p ∂P, ‖|p.1 - p.2|‖ ≤ (2 : ℝ) := by
      filter_upwards [hbdA, hbdB] with p ha hb
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub p.1 p.2).trans (by linarith)
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) P :=
      Integrable.of_bound
        ((measurable_fst.sub measurable_snd).norm).aestronglyMeasurable 2 hbd_sub
    have h1 : P[fun p : ℝ × ℝ ↦ |p.1 - p.2|] = ∫ a, (∫ b, |a - b| ∂μ) ∂μ :=
      integral_prod (fun p : ℝ × ℝ ↦ |p.1 - p.2|) hint_prod
    have hinner (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
        ∫ b, |a - b| ∂μ = (a ^ 2 + 1) / 2 := by
      change ∫ b, |a - b| ∂uniformMeasure (-1) 1 = (a ^ 2 + 1) / 2
      rw [integral_uniformMeasure hlt.le (fun b ↦ |a - b|), smul_eq_mul]
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (-1 : ℝ)) (b := a) (c := 1) (f := fun b ↦ |a - b|)
        (((continuous_const.sub continuous_id).abs).intervalIntegrable _ _)
        (((continuous_const.sub continuous_id).abs).intervalIntegrable _ _)).symm
      rw [hsp]
      have hl : ∫ b in (-1 : ℝ)..a, |a - b| = ∫ b in (-1 : ℝ)..a, (a - b) :=
        intervalIntegral.integral_congr fun b hb ↦ by
          rw [Set.uIcc_of_le ha.1] at hb
          exact abs_of_nonneg (sub_nonneg.mpr hb.2)
      have hr : ∫ b in a..1, |a - b| = ∫ b in a..1, (b - a) :=
        intervalIntegral.integral_congr fun b hb ↦ by
          rw [Set.uIcc_of_le ha.2] at hb
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hb.1)
      have hid_int (u v : ℝ) : IntervalIntegrable (fun b : ℝ ↦ b) volume u v :=
        continuous_id.intervalIntegrable u v
      rw [hl, hr, intervalIntegral.integral_sub intervalIntegrable_const (hid_int _ _),
        intervalIntegral.integral_sub (hid_int _ _) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    have hcongr : (fun a ↦ ∫ b, |a - b| ∂μ) =ᵐ[μ] fun a ↦ (a ^ 2 + 1) / 2 := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with a ha
      exact hinner a (Set.Ioc_subset_Icc_self ha)
    rw [h1, integral_congr_ae hcongr]
    change ∫ a, (a ^ 2 + 1) / 2 ∂uniformMeasure (-1) 1 = 2 / 3
    rw [integral_uniformMeasure hlt.le (fun a : ℝ ↦ (a ^ 2 + 1) / 2), smul_eq_mul,
      intervalIntegral.integral_div,
      intervalIntegral.integral_add (continuous_pow 2 |>.intervalIntegrable _ _)
        intervalIntegrable_const]
    simp only [integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hd_pos := hasDerivWithinAt_Ici_duelWinProbA_of_iid measurable_fst measurable_snd
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hbdA hbdB hmean hind hid
  have hd_neg := hasDerivWithinAt_Iic_duelWinProbA_of_exchangeable measurable_fst measurable_snd
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hbdA hbdB hmean hexch hne
  have hval_pos : ((3 : ℝ) - 2) / (4 * (2 + 3) ^ 2) * P[fun p : ℝ × ℝ ↦ |p.1 - p.2|] =
      (1 : ℝ) / 150 := by
    rw [habs_val]; norm_num
  rw [hval_pos] at hd_pos hd_neg
  refine ⟨hP, habs_val, hd_pos, by norm_num, fun hdiff ↦ ?_⟩
  have hderiv := hdiff.hasDerivAt
  have heq_pos : (1 : ℝ) / 150 = deriv f 0 := by
    rw [← hd_pos.derivWithin (uniqueDiffOn_Ici 0 0 (by simp)),
      hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (by simp))]
  have heq_neg : -((1 : ℝ) / 150) = deriv f 0 := by
    rw [← hd_neg.derivWithin (uniqueDiffOn_Iic 0 0 (by simp)),
      hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 0 (by simp))]
  linarith

/-! ### Mis-representation monotonicity -/

/-- If `A` knows `B`'s ability (`ξA = 0`) and induces `B` to overestimate `A`'s ability
(`ξB > 0`), then `A` strictly increases their win probability above `ρA / (ρA + ρB)`
(lines 666–668). -/
theorem duelWinProbA_zero_self_lt_of_pos {ρA ρB ξB : ℝ}
    (hA : 0 < ρA) (hB : 0 < ρB) (hξB : 0 < ξB) :
    ρA / (ρA + ρB) < duelWinProbA ρA ρB 0 ξB := by
  rw [duelWinProbA_def, ite_eq_right (not_lt.mpr hξB.le)]
  have hAB : 0 < ρA + ρB := add_pos hA hB
  have hden : ρA + ρB < ρA + ρB + ξB := lt_add_of_pos_right _ hξB
  have hdiv : ρB / (ρA + ρB + ξB) < ρB / (ρA + ρB) := div_lt_div_of_pos_left hB hAB hden
  have h1 : ρA / (ρA + ρB) = 1 - ρB / (ρA + ρB) := by
    field_simp [hAB.ne']
    ring
  linarith

/-- For `0 < ρA`, `0 < ρB`, the function `ξB ↦ duelWinProbA ρA ρB 0 ξB` is strictly increasing
on `[0, ∞)` (and in particular on `(0, ∞)`). -/
theorem strictMonoOn_duelWinProbA_zero_right {ρA ρB : ℝ} (hA : 0 < ρA) (hB : 0 < ρB) :
    StrictMonoOn (fun ξB ↦ duelWinProbA ρA ρB 0 ξB) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [duelWinProbA_def, duelWinProbA_def, ite_eq_right (not_lt.mpr hx),
    ite_eq_right (not_lt.mpr hy)]
  have hx_pos : 0 < ρA + ρB + x := add_pos_of_pos_of_nonneg (add_pos hA hB) hx
  have hxy' : ρA + ρB + x < ρA + ρB + y := by linarith
  have hdiv : ρB / (ρA + ρB + y) < ρB / (ρA + ρB + x) := div_lt_div_of_pos_left hB hx_pos hxy'
  linarith

/-- If `B` under-estimates `A`'s ability (`ξB < 0`) while `A` knows `B`'s ability (`ξA = 0`), `A`
fires first at the true equilibrium distance `ρA + ρB` and obtains exact win probability
`ρA / (ρA + ρB)` (in particular for `-(ρA + ρB) < ξB < 0`). -/
theorem duelWinProbA_zero_self_of_neg {ρA ρB ξB : ℝ} (hξB : ξB < 0) :
    duelWinProbA ρA ρB 0 ξB = ρA / (ρA + ρB) := by
  rw [duelWinProbA_def, ite_eq_left hξB, add_zero]

end Papers.arxiv_2312_10331
