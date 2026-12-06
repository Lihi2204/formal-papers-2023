module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_02355.GameSetup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Player Strongly Variationally Stable Game Failing Restricted Strong Monotonicity

Formalization of Example 2 and the separation asserted in Remark 1
from Tatarenko and Kamgarpour (`arXiv:2304.02355v2`), exhibiting a 2-player 1-dimensional game
on `[0, 1]^2` with equal cost functions
`J^i(a^1, a^2) = (1 / 4) * ((a^1)^2 + (a^2)^2) - (1 / 4) * a^1 * a^2`
`+ 2 * √(1 + a^1) + 2 * √(1 + a^2)`:

- Each player's action set `[0, 1]` is nonempty, convex, closed, and compact.
- Unilateral cost sections are Fréchet differentiable whenever `∀ j, -1 < a j 0` (in particular
  on `[0, 1]^2`) and convex on `[0, 1]` (via nonnegativity of the second derivative
  `1 / 2 - 1 / (2 * (1 + t) * √(1 + t))` on `(0, 1)`), even though convexity fails on `(-1, 0)`.
- `(0, 0)` is the unique minimizer of the equal cost functions, the unique cost-minimization Nash
  equilibrium, and globally `(1 / 4)`-strongly variationally stable on `[0, 1]^2`.
- At `a = (1, 1) ∈ [0, 1]^2`, `⟨M(a) - M(0), a - 0⟩ = √2 - 3 / 2 < 0`, so the pseudo-gradient
  is not restricted strongly monotone for any modulus `ν ≥ 0` and any anchor `aStar`.

## Main declarations

- `Papers.arxiv_2304_02355.twoPlayerActionSet`,
  `Papers.arxiv_2304_02355.twoPlayerActionSet_def`,
  `Papers.arxiv_2304_02355.mem_twoPlayerActionSet_iff`,
  `Papers.arxiv_2304_02355.nonempty_twoPlayerActionSet`,
  `Papers.arxiv_2304_02355.convex_twoPlayerActionSet`,
  `Papers.arxiv_2304_02355.isClosed_twoPlayerActionSet`,
  `Papers.arxiv_2304_02355.isCompact_twoPlayerActionSet`.
- `Papers.arxiv_2304_02355.twoPlayerCost`, `Papers.arxiv_2304_02355.twoPlayerCost_def`,
  `Papers.arxiv_2304_02355.twoPlayerCost_apply`,
  `Papers.arxiv_2304_02355.twoPlayerPseudoGradExplicit`,
  `Papers.arxiv_2304_02355.twoPlayerPseudoGradExplicit_def`,
  `Papers.arxiv_2304_02355.twoPlayerPseudoGradExplicit_apply_zero`,
  `Papers.arxiv_2304_02355.twoPlayerPseudoGradExplicit_apply_one`.
- `Papers.arxiv_2304_02355.differentiableAt_twoPlayerCost_update`,
  `Papers.arxiv_2304_02355.differentiableAt_twoPlayerCost_update_of_mem`,
  `Papers.arxiv_2304_02355.costPseudoGradient_twoPlayerCost_eq`,
  `Papers.arxiv_2304_02355.costPseudoGradient_twoPlayerCost_eq_of_mem`,
  `Papers.arxiv_2304_02355.convexOn_twoPlayerCost_update`.
- `Papers.arxiv_2304_02355.twoPlayerCost_min_on_actionSet`,
  `Papers.arxiv_2304_02355.isCostNashEquilibriumOn_twoPlayer_zero`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_twoPlayer_zero`,
  `Papers.arxiv_2304_02355.existsUnique_isCostNashEquilibriumOn_twoPlayer`.
- `Papers.arxiv_2304_02355.twoPlayerPoint11`, `Papers.arxiv_2304_02355.twoPlayerPoint11_def`,
  `Papers.arxiv_2304_02355.twoPlayerPoint11_apply`,
  `Papers.arxiv_2304_02355.twoPlayerPoint11_mem`,
  `Papers.arxiv_2304_02355.inner_twoPlayerPseudoGrad_sub_at_11_lt_zero`,
  `Papers.arxiv_2304_02355.not_isRestrictedStronglyMonotoneOn_twoPlayer`,
  `Papers.arxiv_2304_02355.not_exists_isRestrictedStronglyMonotoneOn_twoPlayer`,
  `Papers.arxiv_2304_02355.exists_svs_game_not_restrictedStronglyMonotone`.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Section II, Remark 1 (lines 302–304) and Example 2 (lines 306–314).

## Formalization notes

None.
-/

public section

open Metric Set GameTheory
open scoped Topology

namespace Papers.arxiv_2304_02355

/-! ### Action Sets, Cost Function, and Explicit Pseudo-Gradient -/

section GameDefinition

/-- Action set `[0, 1]` in coordinate `0` of `EuclideanSpace ℝ (Fin 1)` for each of the two
players in Example 2. -/
def twoPlayerActionSet : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `Papers.arxiv_2304_02355.twoPlayerActionSet`. -/
theorem twoPlayerActionSet_def :
    twoPlayerActionSet = fun _ ↦ {x | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[grind =]
theorem mem_twoPlayerActionSet_iff {i : Fin 2} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoPlayerActionSet i ↔ (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := by exact Iff.rfl

/-- Each player's action set `twoPlayerActionSet i` is nonempty (contains `0`). -/
theorem nonempty_twoPlayerActionSet (i : Fin 2) : (twoPlayerActionSet i).Nonempty :=
  ⟨0, by simp [mem_twoPlayerActionSet_iff]⟩

/-- Each player's action set `twoPlayerActionSet i` is convex. -/
theorem convex_twoPlayerActionSet (i : Fin 2) : Convex ℝ (twoPlayerActionSet i) := by
  have heq : twoPlayerActionSet i =
      (EuclideanSpace.proj (0 : Fin 1)).toLinearMap ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
  rw [heq]
  exact (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap

/-- Each player's action set `twoPlayerActionSet i` is closed. -/
theorem isClosed_twoPlayerActionSet (i : Fin 2) : IsClosed (twoPlayerActionSet i) :=
  isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Each player's action set `twoPlayerActionSet i` is compact. -/
theorem isCompact_twoPlayerActionSet (i : Fin 2) : IsCompact (twoPlayerActionSet i) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have himg : φ '' Set.Icc (0 : ℝ) 1 = twoPlayerActionSet i := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, mem_twoPlayerActionSet_iff, φ]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ by rw [← htx]; exact ht, fun hx ↦ ⟨x 0, hx, ?_⟩⟩
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  rw [← himg]
  exact isCompact_Icc.image
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))

/-- Equal cost function
`J^i(a^1, a^2) = (1/4) * ((a^1)^2 + (a^2)^2) - (1/4) * a^1 * a^2 + 2 * √(1 + a^1) + 2 * √(1 + a^2)`
for each player `i : Fin 2`. -/
noncomputable def twoPlayerCost (_ : Fin 2) (a : Fin 2 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 4 : ℝ) * (a 0 0 ^ 2 + a 1 0 ^ 2) - (1 / 4 : ℝ) * a 0 0 * a 1 0 +
    2 * Real.sqrt (1 + a 0 0) + 2 * Real.sqrt (1 + a 1 0)

/-- Definitional equality for `Papers.arxiv_2304_02355.twoPlayerCost`. -/
theorem twoPlayerCost_def (i : Fin 2) (a : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    twoPlayerCost i a = (1 / 4 : ℝ) * (a 0 0 ^ 2 + a 1 0 ^ 2) - (1 / 4 : ℝ) * a 0 0 * a 1 0 +
      2 * Real.sqrt (1 + a 0 0) + 2 * Real.sqrt (1 + a 1 0) := by rfl

@[simp, grind =]
theorem twoPlayerCost_apply (i : Fin 2) (a : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    twoPlayerCost i a = (1 / 4 : ℝ) * (a 0 0 ^ 2 + a 1 0 ^ 2) - (1 / 4 : ℝ) * a 0 0 * a 1 0 +
      2 * Real.sqrt (1 + a 0 0) + 2 * Real.sqrt (1 + a 1 0) := by rfl

/-- Explicit closed-form pseudo-gradient
`((1/2) * a^1 - (1/4) * a^2 + 1 / √(1 + a^1), (1/2) * a^2 - (1/4) * a^1 + 1 / √(1 + a^2))`
on `JointAction 2 1`. -/
noncomputable def twoPlayerPseudoGradExplicit (a : JointAction 2 1) : JointAction 2 1 :=
  WithLp.toLp 2 ![
    WithLp.toLp 2 (fun _ : Fin 1 ↦
      (1 / 2 : ℝ) * a 0 0 - (1 / 4 : ℝ) * a 1 0 + 1 / Real.sqrt (1 + a 0 0)),
    WithLp.toLp 2 (fun _ : Fin 1 ↦
      (1 / 2 : ℝ) * a 1 0 - (1 / 4 : ℝ) * a 0 0 + 1 / Real.sqrt (1 + a 1 0))]

/-- Definitional equality for `Papers.arxiv_2304_02355.twoPlayerPseudoGradExplicit`. -/
theorem twoPlayerPseudoGradExplicit_def (a : JointAction 2 1) :
    twoPlayerPseudoGradExplicit a = WithLp.toLp 2 ![
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        (1 / 2 : ℝ) * a 0 0 - (1 / 4 : ℝ) * a 1 0 + 1 / Real.sqrt (1 + a 0 0)),
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        (1 / 2 : ℝ) * a 1 0 - (1 / 4 : ℝ) * a 0 0 + 1 / Real.sqrt (1 + a 1 0))] := by rfl

@[simp, grind =]
theorem twoPlayerPseudoGradExplicit_apply_zero (a : JointAction 2 1) :
    twoPlayerPseudoGradExplicit a 0 0 =
      (1 / 2 : ℝ) * a 0 0 - (1 / 4 : ℝ) * a 1 0 + 1 / Real.sqrt (1 + a 0 0) := by rfl

@[simp, grind =]
theorem twoPlayerPseudoGradExplicit_apply_one (a : JointAction 2 1) :
    twoPlayerPseudoGradExplicit a 1 0 =
      (1 / 2 : ℝ) * a 1 0 - (1 / 4 : ℝ) * a 0 0 + 1 / Real.sqrt (1 + a 1 0) := by rfl

end GameDefinition

/-! ### Unilateral Sections: Differentiability, Pseudo-Gradient, and Convexity on `[0, 1]` -/

section DifferentiabilityAndConvexity

private noncomputable def twoPlayerSection (c d t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * t ^ 2 - c * t + 2 * Real.sqrt (1 + t) + d

private noncomputable def twoPlayerSectionDeriv (c t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t - c + 1 / Real.sqrt (1 + t)

private noncomputable def twoPlayerSectionDeriv2 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) - 1 / (2 * (1 + t) * Real.sqrt (1 + t))

private lemma twoPlayerCost_update_zero (x : JointAction 2 1) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      twoPlayerCost 0 (Function.update (WithLp.ofLp x) 0 y)) =
      fun y ↦ twoPlayerSection ((1 / 4 : ℝ) * x 1 0)
        ((1 / 4 : ℝ) * x 1 0 ^ 2 + 2 * Real.sqrt (1 + x 1 0)) (y 0) := by
  ext y
  simp only [twoPlayerCost_apply, twoPlayerSection, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  change (1 / 4 : ℝ) * (y 0 ^ 2 + x 1 0 ^ 2) - (1 / 4 : ℝ) * y 0 * x 1 0 +
      2 * Real.sqrt (1 + y 0) + 2 * Real.sqrt (1 + x 1 0) =
    (1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * x 1 0 * y 0 + 2 * Real.sqrt (1 + y 0) +
      ((1 / 4 : ℝ) * x 1 0 ^ 2 + 2 * Real.sqrt (1 + x 1 0))
  ring

private lemma twoPlayerCost_update_one (x : JointAction 2 1) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      twoPlayerCost 1 (Function.update (WithLp.ofLp x) 1 y)) =
      fun y ↦ twoPlayerSection ((1 / 4 : ℝ) * x 0 0)
        ((1 / 4 : ℝ) * x 0 0 ^ 2 + 2 * Real.sqrt (1 + x 0 0)) (y 0) := by
  ext y
  simp only [twoPlayerCost_apply, twoPlayerSection, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  change (1 / 4 : ℝ) * (x 0 0 ^ 2 + y 0 ^ 2) - (1 / 4 : ℝ) * x 0 0 * y 0 +
      2 * Real.sqrt (1 + x 0 0) + 2 * Real.sqrt (1 + y 0) =
    (1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * x 0 0 * y 0 + 2 * Real.sqrt (1 + y 0) +
      ((1 / 4 : ℝ) * x 0 0 ^ 2 + 2 * Real.sqrt (1 + x 0 0))
  ring

private lemma hasDerivAt_twoPlayerSection (c d : ℝ) {t : ℝ} (ht : (-1 : ℝ) < t) :
    HasDerivAt (twoPlayerSection c d) (twoPlayerSectionDeriv c t) t := by
  have h1t : 0 < 1 + t := by linarith
  have hsq : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2 - c * s)
      ((1 / 4 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) - c * 1) t :=
    ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).sub ((hasDerivAt_id t).const_mul c)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (1 + s))
      (2 * (1 / (2 * Real.sqrt (1 + t)))) t :=
    (hlin.sqrt h1t.ne').const_mul 2
  have htot := (hquad.add hsqrt).add_const d
  refine htot.congr_deriv ?_
  dsimp only [twoPlayerSectionDeriv]
  field_simp [hsq]
  ring

private lemma hasDerivAt_twoPlayerSectionDeriv (c : ℝ) {t : ℝ} (ht : (-1 : ℝ) < t) :
    HasDerivAt (twoPlayerSectionDeriv c) (twoPlayerSectionDeriv2 t) t := by
  have h1t : 0 < 1 + t := by linarith
  have hsq_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr h1t
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s - c) ((1 / 2 : ℝ) * 1) t :=
    ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).sub_const c
  have hsqrt_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s))
      (1 / (2 * Real.sqrt (1 + t))) t :=
    hsqrt_lin.sqrt h1t.ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (1 + s))
      ((0 * Real.sqrt (1 + t) - 1 * (1 / (2 * Real.sqrt (1 + t)))) / Real.sqrt (1 + t) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_div hsqrt hsq_pos.ne'
  refine (hlin.add hdiv).congr_deriv ?_
  dsimp only [twoPlayerSectionDeriv2]
  have hsq2 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1t.le
  rw [hsq2]
  field_simp [h1t.ne', hsq_pos.ne']
  ring

private lemma hasGradientAt_twoPlayerSection (c d : ℝ) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : (-1 : ℝ) < x 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ twoPlayerSection c d (y 0))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ twoPlayerSectionDeriv c (x 0))) x := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hp₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ twoPlayerSection c d (y 0))
      (twoPlayerSectionDeriv c (x 0) • p₀) x := by
    refine ((hasDerivAt_twoPlayerSection c d hx).hasFDerivAt.comp x hp₀).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    ring
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ twoPlayerSectionDeriv c (x 0))) =
      twoPlayerSectionDeriv c (x 0) • p₀ := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [smul_apply, smul_eq_mul, p₀, EuclideanSpace.proj]
    change v 0 * twoPlayerSectionDeriv c (x 0) = twoPlayerSectionDeriv c (x 0) * v 0
    ring
  rwa [hasGradientAt_iff_hasFDerivAt, hdual]

/-- Whenever `∀ j, -1 < a j 0`, each player's unilateral cost section is Fréchet differentiable at
`a i`. -/
theorem differentiableAt_twoPlayerCost_update {a : JointAction 2 1}
    (ha : ∀ j : Fin 2, (-1 : ℝ) < a j 0) (i : Fin 2) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        twoPlayerCost i (Function.update (WithLp.ofLp a) i y))
      (a i) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [twoPlayerCost_update_zero]
    exact (hasGradientAt_twoPlayerSection _ _ (ha 0)).differentiableAt
  · rw [twoPlayerCost_update_one]
    exact (hasGradientAt_twoPlayerSection _ _ (ha 1)).differentiableAt

/-- At every feasible profile `a ∈ piLpStrategySet twoPlayerActionSet`, each player's unilateral
cost section is Fréchet differentiable at `a i`. -/
theorem differentiableAt_twoPlayerCost_update_of_mem {a : JointAction 2 1}
    (ha : a ∈ piLpStrategySet twoPlayerActionSet) (i : Fin 2) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        twoPlayerCost i (Function.update (WithLp.ofLp a) i y))
      (a i) :=
  differentiableAt_twoPlayerCost_update
    (fun j ↦ by linarith [(mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha j)).1]) i

/-- Exact identification of `costPseudoGradient twoPlayerCost` with
`twoPlayerPseudoGradExplicit` whenever `∀ j, -1 < a j 0`. -/
theorem costPseudoGradient_twoPlayerCost_eq {a : JointAction 2 1}
    (ha : ∀ j : Fin 2, (-1 : ℝ) < a j 0) :
    costPseudoGradient twoPlayerCost a = twoPlayerPseudoGradExplicit a := by
  ext i k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [costPseudoGradient_apply]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [twoPlayerCost_update_zero, (hasGradientAt_twoPlayerSection _ _ (ha 0)).gradient]
    simp only [twoPlayerPseudoGradExplicit_apply_zero, twoPlayerSectionDeriv]
  · rw [twoPlayerCost_update_one, (hasGradientAt_twoPlayerSection _ _ (ha 1)).gradient]
    simp only [twoPlayerPseudoGradExplicit_apply_one, twoPlayerSectionDeriv]

/-- Exact identification of `costPseudoGradient twoPlayerCost` with
`twoPlayerPseudoGradExplicit` on `piLpStrategySet twoPlayerActionSet`. -/
theorem costPseudoGradient_twoPlayerCost_eq_of_mem {a : JointAction 2 1}
    (ha : a ∈ piLpStrategySet twoPlayerActionSet) :
    costPseudoGradient twoPlayerCost a = twoPlayerPseudoGradExplicit a :=
  costPseudoGradient_twoPlayerCost_eq
    (fun j ↦ by linarith [(mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha j)).1])

private lemma convexOn_Icc_twoPlayerSection (c d : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (twoPlayerSection c d) := by
  have hcont : ContinuousOn (twoPlayerSection c d) (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous (twoPlayerSection c d) := by
      unfold twoPlayerSection
      fun_prop
    exact hc.continuousOn
  have heqOn : Set.EqOn (deriv (twoPlayerSection c d)) (twoPlayerSectionDeriv c)
      (interior (Set.Icc (0 : ℝ) 1)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_twoPlayerSection c d (by linarith [ht.1])).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc (0 : ℝ) 1) hcont ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_twoPlayerSection c d (by linarith [ht.1])).differentiableAt
      |>.differentiableWithinAt
  · rw [differentiableOn_congr heqOn]
    intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_twoPlayerSectionDeriv c (by linarith [ht.1])).differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have hev : deriv (twoPlayerSection c d) =ᶠ[𝓝 t] twoPlayerSectionDeriv c :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht') fun s hs ↦
        (hasDerivAt_twoPlayerSection c d (by linarith [hs.1])).deriv
    have hd2 : deriv^[2] (twoPlayerSection c d) t = twoPlayerSectionDeriv2 t := by
      change deriv (deriv (twoPlayerSection c d)) t = twoPlayerSectionDeriv2 t
      rw [hev.deriv_eq]
      exact (hasDerivAt_twoPlayerSectionDeriv c (by linarith [ht'.1])).deriv
    rw [hd2]
    dsimp only [twoPlayerSectionDeriv2]
    have h1t : 1 ≤ 1 + t := by linarith [ht'.1]
    have hsq : 1 ≤ Real.sqrt (1 + t) := by
      simpa using Real.sqrt_le_sqrt h1t
    have hden : 2 ≤ 2 * (1 + t) * Real.sqrt (1 + t) := by
      nlinarith
    have hinv : 1 / (2 * (1 + t) * Real.sqrt (1 + t)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith

/-- Each player's unilateral cost section
`y ↦ twoPlayerCost i (Function.update (WithLp.ofLp x) i y)` is convex on
`twoPlayerActionSet i` (`[0, 1]`). -/
theorem convexOn_twoPlayerCost_update (i : Fin 2) (x : JointAction 2 1) :
    ConvexOn ℝ (twoPlayerActionSet i)
      (fun y ↦ twoPlayerCost i (Function.update (WithLp.ofLp x) i y)) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [twoPlayerCost_update_zero]
    exact (convexOn_Icc_twoPlayerSection _ _).comp_linearMap
      (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  · rw [twoPlayerCost_update_one]
    exact (convexOn_Icc_twoPlayerSection _ _).comp_linearMap
      (EuclideanSpace.proj (0 : Fin 1)).toLinearMap

end DifferentiabilityAndConvexity

/-! ### Equilibrium, Global `1 / 4`-SVS, and Uniqueness -/

section EquilibriumAndSVS

/-- On `piLpStrategySet twoPlayerActionSet`, the equal cost functions `twoPlayerCost i` attain
their unique global minimum at `0`. -/
theorem twoPlayerCost_min_on_actionSet (i : Fin 2) {a : JointAction 2 1}
    (ha : a ∈ piLpStrategySet twoPlayerActionSet) :
    twoPlayerCost i 0 ≤ twoPlayerCost i (WithLp.ofLp a) ∧
      (twoPlayerCost i (WithLp.ofLp a) = twoPlayerCost i 0 ↔ a = 0) := by
  have h0_nn : 0 ≤ a 0 0 := (mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha 0)).1
  have h1_nn : 0 ≤ a 1 0 := (mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha 1)).1
  have hval0 : twoPlayerCost i 0 = 4 := by
    simp only [twoPlayerCost_apply, Pi.zero_apply, PiLp.zero_apply]
    norm_num
  have hsq0 : 1 ≤ Real.sqrt (1 + a 0 0) := by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ 1 + a 0 0)
  have hsq1 : 1 ≤ Real.sqrt (1 + a 1 0) := by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ 1 + a 1 0)
  have hquad : 0 ≤ (1 / 4 : ℝ) * (a 0 0 ^ 2 + a 1 0 ^ 2) - (1 / 4 : ℝ) * a 0 0 * a 1 0 := by
    have hsum : 0 ≤ a 0 0 ^ 2 + a 1 0 ^ 2 + (a 0 0 - a 1 0) ^ 2 := by positivity
    linarith
  have hle : twoPlayerCost i 0 ≤ twoPlayerCost i (WithLp.ofLp a) := by
    rw [hval0, twoPlayerCost_apply]
    linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hzero ↦ by simp [hzero]⟩⟩
  rw [hval0, twoPlayerCost_apply] at heq
  have hsqrt0_eq : Real.sqrt (1 + a 0 0) = 1 := by linarith
  have hsqrt1_eq : Real.sqrt (1 + a 1 0) = 1 := by linarith
  have ha0 : a 0 0 = 0 := by
    have hsq := congrArg (· ^ 2) hsqrt0_eq
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  have ha1 : a 1 0 = 0 := by
    have hsq := congrArg (· ^ 2) hsqrt1_eq
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  ext j k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simpa using ha0
  · simpa using ha1

/-- The origin `0` is a cost-minimization Nash equilibrium on `twoPlayerActionSet`. -/
theorem isCostNashEquilibriumOn_twoPlayer_zero :
    IsCostNashEquilibriumOn twoPlayerActionSet twoPlayerCost 0 := by
  rw [isCostNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ by simp [mem_twoPlayerActionSet_iff], fun i y hy ↦ ?_⟩
  let a : JointAction 2 1 :=
    WithLp.toLp 2 (Function.update (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) i y)
  have ha : a ∈ piLpStrategySet twoPlayerActionSet := by
    rw [mem_piLpStrategySet_iff]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa [a] using hy
    · simp [a, hji, mem_twoPlayerActionSet_iff]
  simpa [a] using (twoPlayerCost_min_on_actionSet i ha).1

/-- The origin `0` is globally `(1 / 4)`-strongly variationally stable on `twoPlayerActionSet`. -/
theorem isStronglyVariationallyStableOn_twoPlayer_zero :
    IsStronglyVariationallyStableOn twoPlayerActionSet twoPlayerCost (1 / 4) 0 := by
  rw [isStronglyVariationallyStableOn_iff]
  refine ⟨by norm_num, ?_, fun a ha ↦ ?_⟩
  · simpa only [WithLp.ofLp_zero] using isCostNashEquilibriumOn_twoPlayer_zero
  · have h0_nn : 0 ≤ a 0 0 := (mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha 0)).1
    have h1_nn : 0 ≤ a 1 0 := (mem_twoPlayerActionSet_iff.mp (mem_piLpStrategySet_iff.mp ha 1)).1
    have hsq0_pos : 0 < Real.sqrt (1 + a 0 0) := Real.sqrt_pos.mpr (by linarith)
    have hsq1_pos : 0 < Real.sqrt (1 + a 1 0) := Real.sqrt_pos.mpr (by linarith)
    have hnorm : ‖a - (0 : JointAction 2 1)‖ ^ 2 = a 0 0 ^ 2 + a 1 0 ^ 2 := by
      rw [sub_zero, jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one, Fin.isValue]
    have hinner : inner ℝ (costPseudoGradient twoPlayerCost a) (a - 0) =
        ((1 / 2 : ℝ) * a 0 0 - (1 / 4 : ℝ) * a 1 0 + 1 / Real.sqrt (1 + a 0 0)) * a 0 0 +
          ((1 / 2 : ℝ) * a 1 0 - (1 / 4 : ℝ) * a 0 0 + 1 / Real.sqrt (1 + a 1 0)) * a 1 0 := by
      rw [sub_zero, jointAction_inner_eq_sum_sum, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one, Fin.isValue, costPseudoGradient_twoPlayerCost_eq_of_mem ha,
        twoPlayerPseudoGradExplicit_apply_zero, twoPlayerPseudoGradExplicit_apply_one]
    have hdiff_sq : 0 ≤ (1 / 4 : ℝ) * (a 0 0 - a 1 0) ^ 2 := by positivity
    have hterm0 : 0 ≤ (1 / Real.sqrt (1 + a 0 0)) * a 0 0 := by positivity
    have hterm1 : 0 ≤ (1 / Real.sqrt (1 + a 1 0)) * a 1 0 := by positivity
    rw [hnorm, hinner]
    linarith

/-- Uniqueness of the cost-minimization Nash equilibrium `0` on `twoPlayerActionSet`. -/
theorem existsUnique_isCostNashEquilibriumOn_twoPlayer :
    ∃! a : JointAction 2 1,
      IsCostNashEquilibriumOn twoPlayerActionSet twoPlayerCost (WithLp.ofLp a) :=
  existsUnique_isCostNashEquilibriumOn_of_svs_on
    convex_twoPlayerActionSet
    (fun _ hb i ↦ differentiableAt_twoPlayerCost_update_of_mem hb i)
    isStronglyVariationallyStableOn_twoPlayer_zero

end EquilibriumAndSVS

/-! ### Failure of Restricted Strong Monotonicity -/

section NonRestrictedStronglyMonotone

/-- Action profile `(1, 1)` in `JointAction 2 1`. -/
def twoPlayerPoint11 : JointAction 2 1 :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1))

/-- Definitional equality for `Papers.arxiv_2304_02355.twoPlayerPoint11`. -/
theorem twoPlayerPoint11_def :
    twoPlayerPoint11 = WithLp.toLp 2 (fun _ : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)) := by
  rfl

@[simp, grind =]
theorem twoPlayerPoint11_apply (i : Fin 2) (k : Fin 1) : twoPlayerPoint11 i k = 1 := by rfl

/-- The point `(1, 1)` belongs to `piLpStrategySet twoPlayerActionSet`. -/
theorem twoPlayerPoint11_mem : twoPlayerPoint11 ∈ piLpStrategySet twoPlayerActionSet := by
  rw [mem_piLpStrategySet_iff]
  intro i
  simp [mem_twoPlayerActionSet_iff]

/-- At `a = (1, 1)` and `a^* = 0`, the inner product
`inner ℝ (costPseudoGradient twoPlayerCost twoPlayerPoint11 - costPseudoGradient twoPlayerCost 0)`
`(twoPlayerPoint11 - 0)` is strictly negative (equal to `√2 - 3 / 2 < 0`). -/
theorem inner_twoPlayerPseudoGrad_sub_at_11_lt_zero :
    inner ℝ (costPseudoGradient twoPlayerCost twoPlayerPoint11 -
      costPseudoGradient twoPlayerCost 0) (twoPlayerPoint11 - 0) < 0 := by
  have h0_mem : (0 : JointAction 2 1) ∈ piLpStrategySet twoPlayerActionSet :=
    isStronglyVariationallyStableOn_twoPlayer_zero.mem
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have htwo_inv : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [← div_eq_mul_inv, div_eq_iff hsqrt2_pos.ne', Real.mul_self_sqrt (by norm_num)]
  have hinner : inner ℝ (costPseudoGradient twoPlayerCost twoPlayerPoint11 -
      costPseudoGradient twoPlayerCost 0) (twoPlayerPoint11 - 0) = Real.sqrt 2 - 3 / 2 := by
    rw [sub_zero, jointAction_inner_eq_sum_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply,
      costPseudoGradient_twoPlayerCost_eq_of_mem twoPlayerPoint11_mem,
      costPseudoGradient_twoPlayerCost_eq_of_mem h0_mem,
      twoPlayerPseudoGradExplicit_apply_zero, twoPlayerPseudoGradExplicit_apply_one,
      twoPlayerPoint11_apply, PiLp.zero_apply]
    norm_num
    linarith [htwo_inv]
  rw [hinner]
  linarith

/-- For any `ν ≥ 0`, `costPseudoGradient twoPlayerCost` is not restricted `ν`-strongly monotone at
`0` on `twoPlayerActionSet`. -/
theorem not_isRestrictedStronglyMonotoneOn_twoPlayer {ν : ℝ} (hν : 0 ≤ ν) :
    ¬ IsRestrictedStronglyMonotoneOn twoPlayerActionSet twoPlayerCost ν 0 := by
  intro hrsm
  have h11 := hrsm.mul_norm_sq_le_inner twoPlayerPoint11_mem
  have hpos : 0 ≤ ν * ‖twoPlayerPoint11 - (0 : JointAction 2 1)‖ ^ 2 :=
    mul_nonneg hν (sq_nonneg _)
  have hlt := inner_twoPlayerPseudoGrad_sub_at_11_lt_zero
  linarith

/-- For any `ν ≥ 0` and any `aStar : JointAction 2 1`, `costPseudoGradient twoPlayerCost` is not
restricted `ν`-strongly monotone at `aStar` on `twoPlayerActionSet`. -/
theorem not_exists_isRestrictedStronglyMonotoneOn_twoPlayer {ν : ℝ} (hν : 0 ≤ ν)
    (aStar : JointAction 2 1) :
    ¬ IsRestrictedStronglyMonotoneOn twoPlayerActionSet twoPlayerCost ν aStar := by
  intro hrsm
  have haStar_eq : aStar = 0 :=
    eq_of_isCostNashEquilibriumOn_of_svs_on convex_twoPlayerActionSet
      (fun i ↦ differentiableAt_twoPlayerCost_update_of_mem
        (mem_piLpStrategySet_iff.mpr hrsm.isCostNashEquilibriumOn.1) i)
      isStronglyVariationallyStableOn_twoPlayer_zero hrsm.isCostNashEquilibriumOn
  subst haStar_eq
  exact not_isRestrictedStronglyMonotoneOn_twoPlayer hν hrsm

/-- Separation theorem (Remark 1 and Example 2): there exists a 2-player game on compact convex
action sets `[0, 1]^2` with unilaterally convex and feasible-differentiable costs and a unique
Nash equilibrium that is globally `(1 / 4)`-strongly variationally stable, yet whose pseudo-gradient
is not restricted `ν`-strongly monotone for any `ν` and any `aStar`. -/
theorem exists_svs_game_not_restrictedStronglyMonotone :
    ∃ (A : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (J : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℝ)
      (ν : ℝ) (aStar : JointAction 2 1),
      (∀ i, (A i).Nonempty ∧ Convex ℝ (A i) ∧ IsClosed (A i) ∧ IsCompact (A i)) ∧
      (∀ b ∈ piLpStrategySet A, ∀ i, DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ J i (Function.update (WithLp.ofLp b) i y)) (b i)) ∧
      (∀ i (x : JointAction 2 1),
        ConvexOn ℝ (A i) (fun y : EuclideanSpace ℝ (Fin 1) ↦
          J i (Function.update (WithLp.ofLp x) i y))) ∧
      IsStronglyVariationallyStableOn A J ν aStar ∧
      (∃! a : JointAction 2 1, IsCostNashEquilibriumOn A J (WithLp.ofLp a)) ∧
      ¬ ∃ (ν' : ℝ) (bStar : JointAction 2 1), IsRestrictedStronglyMonotoneOn A J ν' bStar :=
  ⟨twoPlayerActionSet, twoPlayerCost, 1 / 4, 0,
    fun i ↦ ⟨nonempty_twoPlayerActionSet i, convex_twoPlayerActionSet i,
      isClosed_twoPlayerActionSet i, isCompact_twoPlayerActionSet i⟩,
    fun _ hb i ↦ differentiableAt_twoPlayerCost_update_of_mem hb i,
    convexOn_twoPlayerCost_update,
    isStronglyVariationallyStableOn_twoPlayer_zero,
    existsUnique_isCostNashEquilibriumOn_twoPlayer,
    fun ⟨_, bStar, hrsm⟩ ↦
      not_exists_isRestrictedStronglyMonotoneOn_twoPlayer hrsm.pos.le bStar hrsm⟩

end NonRestrictedStronglyMonotone

end Papers.arxiv_2304_02355
