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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2304_02355.GameSetup

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Three-Player Non-Monotone Strongly Variationally Stable Potential Game

Formalization of Example 1, the Section IV potential-game remark,
and the Section V numerical-simulation game setup from Tatarenko and
Kamgarpour (`arXiv:2304.02355v2`), exhibiting a 3-player 1-dimensional convex potential game whose
unique Nash equilibrium `(0, 0, 0)` is globally `1 / 2`-strongly variationally stable on
`[-1, 2]^3`, `[-1, 0]^3`, and `[0, 1]^3`, lies on the boundary for `[-1, 0]^3`, uniquely
minimizes the non-convex potential function `Φ(a) = a₀ a₁ a₂ + a₀^2 + a₁^2 + a₂^2` on `[-1, 2]^3`,
and fails monotonicity on `[-1, 2]^3` with an indefinite symmetric Jacobian at `(2, 1, 2)`.

## Main declarations

- `Papers.arxiv_2304_02355.threePlayerBoxSet`, `Papers.arxiv_2304_02355.threePlayerActionSet`,
  `Papers.arxiv_2304_02355.threePlayerBoundarySet`,
  `Papers.arxiv_2304_02355.threePlayerUnitSet`: box action sets `[lo, hi]` and specializations
  `[-1, 2]`, `[-1, 0]`, `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`.
- `Papers.arxiv_2304_02355.threePlayerCost`,
  `Papers.arxiv_2304_02355.threePlayerPseudoGradExplicit`,
  `Papers.arxiv_2304_02355.costPseudoGradient_threePlayerCost_eq`,
  `Papers.arxiv_2304_02355.costPseudoGradient_threePlayerCost`: cost functions
  $J_i(a_0, a_1, a_2) = a_0 a_1 a_2 + a_i^2$ and exact pseudo-gradient computation.
- `Papers.arxiv_2304_02355.isCompactConvexGame_threePlayerBox`,
  `Papers.arxiv_2304_02355.hasSubGaussianExpGrowth_threePlayerCost`,
  `Papers.arxiv_2304_02355.hasC2PseudoGrad_threePlayerCost`,
  `Papers.arxiv_2304_02355.hasLocallyLipschitzGradPseudoGrad_threePlayerCost`,
  `Papers.arxiv_2304_02355.hasTwiceDiffPseudoGrad_threePlayerCost`: verification of all standing
  assumptions.
- `Papers.arxiv_2304_02355.isCostNashEquilibriumOn_threePlayer_zero`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_threePlayer_zero`,
  `Papers.arxiv_2304_02355.existsUnique_isCostNashEquilibriumOn_threePlayer`,
  `Papers.arxiv_2304_02355.isCostNashEquilibriumOn_threePlayer_iff`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_threePlayerBoundary_zero`,
  `Papers.arxiv_2304_02355.existsUnique_isCostNashEquilibriumOn_threePlayerBoundary`,
  `Papers.arxiv_2304_02355.zero_mem_frontier_threePlayerBoundarySet`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_threePlayerUnit_zero`: equilibrium,
  uniqueness, global `1 / 2`-strong variational stability across all three boxes, and boundary
  placement.
- `Papers.arxiv_2304_02355.not_isMonotoneOperatorOn_threePlayer`,
  `Papers.arxiv_2304_02355.threePlayerJacobian`,
  `Papers.arxiv_2304_02355.threePlayerJacobianAt212`,
  `Papers.arxiv_2304_02355.threePlayerJacobian_threePlayerPoint212`,
  `Papers.arxiv_2304_02355.fderiv_costPseudoGradient_threePlayerCost_apply`,
  `Papers.arxiv_2304_02355.threePlayerJacobian_not_posSemidef_at_212`,
  `Papers.arxiv_2304_02355.exists_neg_eigenvalue_threePlayerJacobianAt212`,
  `Papers.arxiv_2304_02355.not_exists_lipschitzWith_costPseudoGradient_threePlayerCost`: failure
  of operator monotonicity on `[-1, 2]^3`, negative quadratic form / eigenvalue of the Jacobian at
  `(2, 1, 2)`, and failure of global Lipschitz continuity of the pseudo-gradient on
  `JointAction 3 1`.
- `Papers.arxiv_2304_02355.threePlayerJacobian_isSymm`,
  `Papers.arxiv_2304_02355.threePlayerPotential`,
  `Papers.arxiv_2304_02355.threePlayerPotential_def`,
  `Papers.arxiv_2304_02355.threePlayerPotential_apply`,
  `Papers.arxiv_2304_02355.hasGradientAt_threePlayerPotential`,
  `Papers.arxiv_2304_02355.gradient_threePlayerPotential`,
  `Papers.arxiv_2304_02355.half_norm_sq_le_threePlayerPotential`,
  `Papers.arxiv_2304_02355.isMinOn_threePlayerPotential_zero`,
  `Papers.arxiv_2304_02355.isMinOn_threePlayerPotential_iff`,
  `Papers.arxiv_2304_02355.not_convexOn_threePlayerPotential`: Section IV potential-game
  verification (symmetric Jacobian, exact potential whose gradient is the pseudo-gradient,
  unique minimization at `0` on `[-1, 2]^3`, and failure of convexity on `[-1, 2]^3`).

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`):

- Section II, Example 1 (lines 291–298): 3-player game on `[-1, 2]^3`
  and boundary restriction to `[-1, 0]^3`, pseudo-gradient computation, global `1 / 2`-SVS
  equilibrium at `0`, uniqueness, and non-monotonicity via the Jacobian at `(2, 1, 2)`.
- Section IV, potential-game remark (line 490): symmetry of the Jacobian `threePlayerJacobian`,
  potential function `threePlayerPotential`, gradient equality with `costPseudoGradient`, unique
  minimization at `0` on `[-1, 2]^3`, and non-convexity of `threePlayerPotential` on `[-1, 2]^3`.
- Section V (lines 637–638): standing-assumption verification on
  `[-1, 2]^3` and `[0, 1]^3` (`isStronglyVariationallyStableOn_threePlayerUnit_zero`).

## Formalization notes

None.
-/

public section

open Metric Set GameTheory
open scoped Matrix Topology

namespace Papers.arxiv_2304_02355

/-! ### Game Definition and Explicit Pseudo-Gradient -/

section GameDefinition

/-- Box action set assigning the closed interval `[lo, hi]` in coordinate `0` of
`EuclideanSpace ℝ (Fin 1)` to each of the three players. -/
def threePlayerBoxSet (lo hi : ℝ) : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ {x | x 0 ∈ Set.Icc lo hi}

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerBoxSet`. -/
theorem threePlayerBoxSet_def (lo hi : ℝ) :
    threePlayerBoxSet lo hi = fun _ ↦ {x | x 0 ∈ Set.Icc lo hi} := by rfl

@[grind =]
theorem mem_threePlayerBoxSet_iff {lo hi : ℝ} {i : Fin 3} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threePlayerBoxSet lo hi i ↔ lo ≤ x 0 ∧ x 0 ≤ hi := by exact Iff.rfl

/-- Primary action sets `[-1, 2]` for the three-player game. -/
def threePlayerActionSet : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := threePlayerBoxSet (-1) 2

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerActionSet`. -/
theorem threePlayerActionSet_def : threePlayerActionSet = threePlayerBoxSet (-1) 2 := by rfl

@[grind =]
theorem mem_threePlayerActionSet_iff {i : Fin 3} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threePlayerActionSet i ↔ (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 := by exact Iff.rfl

/-- Boundary-equilibrium action sets `[-1, 0]` for the three-player game. -/
def threePlayerBoundarySet : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := threePlayerBoxSet (-1) 0

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerBoundarySet`. -/
theorem threePlayerBoundarySet_def : threePlayerBoundarySet = threePlayerBoxSet (-1) 0 := by rfl

@[grind =]
theorem mem_threePlayerBoundarySet_iff {i : Fin 3} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threePlayerBoundarySet i ↔ (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 0 := by exact Iff.rfl

/-- Unit-cube action sets `[0, 1]` used in the numerical simulation setup. -/
def threePlayerUnitSet : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := threePlayerBoxSet 0 1

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerUnitSet`. -/
theorem threePlayerUnitSet_def : threePlayerUnitSet = threePlayerBoxSet 0 1 := by rfl

@[grind =]
theorem mem_threePlayerUnitSet_iff {i : Fin 3} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threePlayerUnitSet i ↔ (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := by exact Iff.rfl

/-- Cost function `J_i(a) = a_0 a_1 a_2 + a_i^2` of player `i : Fin 3`. -/
def threePlayerCost (i : Fin 3) (a : Fin 3 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a 0 0 * a 1 0 * a 2 0 + a i 0 ^ 2

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerCost`. -/
theorem threePlayerCost_def (i : Fin 3) (a : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    threePlayerCost i a = a 0 0 * a 1 0 * a 2 0 + a i 0 ^ 2 := by rfl

@[simp, grind =]
theorem threePlayerCost_apply (i : Fin 3) (a : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    threePlayerCost i a = a 0 0 * a 1 0 * a 2 0 + a i 0 ^ 2 := by rfl

/-- Explicit closed-form pseudo-gradient vector
`(a_1 a_2 + 2 a_0, a_0 a_2 + 2 a_1, a_0 a_1 + 2 a_2)` on `JointAction 3 1`. -/
def threePlayerPseudoGradExplicit (a : JointAction 3 1) : JointAction 3 1 :=
  WithLp.toLp 2 ![
    WithLp.toLp 2 (fun _ : Fin 1 ↦ a 1 0 * a 2 0 + 2 * a 0 0),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 0 * a 2 0 + 2 * a 1 0),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 0 * a 1 0 + 2 * a 2 0)]

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerPseudoGradExplicit`. -/
theorem threePlayerPseudoGradExplicit_def (a : JointAction 3 1) :
    threePlayerPseudoGradExplicit a = WithLp.toLp 2 ![
      WithLp.toLp 2 (fun _ : Fin 1 ↦ a 1 0 * a 2 0 + 2 * a 0 0),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 0 * a 2 0 + 2 * a 1 0),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ a 0 0 * a 1 0 + 2 * a 2 0)] := by rfl

@[simp, grind =]
theorem threePlayerPseudoGradExplicit_apply_zero (a : JointAction 3 1) :
    threePlayerPseudoGradExplicit a 0 0 = a 1 0 * a 2 0 + 2 * a 0 0 := by rfl

@[simp, grind =]
theorem threePlayerPseudoGradExplicit_apply_one (a : JointAction 3 1) :
    threePlayerPseudoGradExplicit a 1 0 = a 0 0 * a 2 0 + 2 * a 1 0 := by rfl

@[simp, grind =]
theorem threePlayerPseudoGradExplicit_apply_two (a : JointAction 3 1) :
    threePlayerPseudoGradExplicit a 2 0 = a 0 0 * a 1 0 + 2 * a 2 0 := by rfl

private lemma threePlayerCost_update_zero (x : JointAction 3 1) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      threePlayerCost 0 (Function.update (WithLp.ofLp x) 0 y)) =
      fun y ↦ y 0 ^ 2 + (x 1 0 * x 2 0) * y 0 := by
  ext y
  simp only [threePlayerCost_apply, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  change y 0 * x 1 0 * x 2 0 + y 0 ^ 2 = y 0 ^ 2 + x 1 0 * x 2 0 * y 0; ring

private lemma threePlayerCost_update_one (x : JointAction 3 1) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      threePlayerCost 1 (Function.update (WithLp.ofLp x) 1 y)) =
      fun y ↦ y 0 ^ 2 + (x 0 0 * x 2 0) * y 0 := by
  ext y
  simp only [threePlayerCost_apply, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  change x 0 0 * y 0 * x 2 0 + y 0 ^ 2 = y 0 ^ 2 + x 0 0 * x 2 0 * y 0; ring

private lemma threePlayerCost_update_two (x : JointAction 3 1) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      threePlayerCost 2 (Function.update (WithLp.ofLp x) 2 y)) =
      fun y ↦ y 0 ^ 2 + (x 0 0 * x 1 0) * y 0 := by
  ext y
  simp only [threePlayerCost_apply, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  change x 0 0 * x 1 0 * y 0 + y 0 ^ 2 = y 0 ^ 2 + x 0 0 * x 1 0 * y 0; ring

private lemma hasGradientAt_sq_add_mul (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 + c * y 0)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x 0 + c)) x := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hp₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 + c * y 0)
      ((2 * x 0) • p₀ + c • p₀) x := by
    convert (hp₀.pow 2).add (hp₀.const_mul c) using 1
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x 0 + c)) = (2 * x 0) • p₀ + c • p₀ := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, EuclideanSpace.proj]
    change h 0 * (2 * x 0 + c) = 2 * x 0 * h 0 + c * h 0; ring
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hfd

/-- Exact identification of `Papers.arxiv_2304_02355.costPseudoGradient threePlayerCost` with
`Papers.arxiv_2304_02355.threePlayerPseudoGradExplicit`. -/
theorem costPseudoGradient_threePlayerCost_eq (a : JointAction 3 1) :
    costPseudoGradient threePlayerCost a = threePlayerPseudoGradExplicit a := by
  ext i k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [costPseudoGradient_apply]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [threePlayerCost_update_zero, (hasGradientAt_sq_add_mul _ (a 0)).gradient]
    simp only [threePlayerPseudoGradExplicit_apply_zero]; ring
  · rw [threePlayerCost_update_one, (hasGradientAt_sq_add_mul _ (a 1)).gradient]
    simp only [threePlayerPseudoGradExplicit_apply_one]; ring
  · rw [threePlayerCost_update_two, (hasGradientAt_sq_add_mul _ (a 2)).gradient]
    simp only [threePlayerPseudoGradExplicit_apply_two]; ring

/-- Function-level equality `costPseudoGradient threePlayerCost = threePlayerPseudoGradExplicit`. -/
theorem costPseudoGradient_threePlayerCost_fun :
    costPseudoGradient threePlayerCost = threePlayerPseudoGradExplicit :=
  funext costPseudoGradient_threePlayerCost_eq

/-- Coordinate formulas for `Papers.arxiv_2304_02355.costPseudoGradient threePlayerCost` at each
player. -/
theorem costPseudoGradient_threePlayerCost (a : JointAction 3 1) :
    costPseudoGradient threePlayerCost a 0 0 = a 1 0 * a 2 0 + 2 * a 0 0 ∧
      costPseudoGradient threePlayerCost a 1 0 = a 0 0 * a 2 0 + 2 * a 1 0 ∧
      costPseudoGradient threePlayerCost a 2 0 = a 0 0 * a 1 0 + 2 * a 2 0 := by
  simp [costPseudoGradient_threePlayerCost_eq]

end GameDefinition

/-! ### Verification of Standing Assumptions -/

section StandingAssumptions

private lemma convexOn_sq_add_mul (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 + c * y 0) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * (u 0 ^ 2 + c * u 0) + b * (v 0 ^ 2 + c * v 0) -
      ((a * u 0 + b * v 0) ^ 2 + c * (a * u 0 + b * v 0)) = a * b * (u 0 - v 0) ^ 2 := by
    rw [hb_eq]
    ring
  have hnonneg : 0 ≤ a * b * (u 0 - v 0) ^ 2 := by positivity
  linarith

private noncomputable def threePlayerCoordCLM (i : Fin 3) : JointAction 3 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) i)

private lemma threePlayerCoordCLM_apply (i : Fin 3) (x : JointAction 3 1) :
    threePlayerCoordCLM i x = x i 0 :=
  rfl

private lemma contDiff_threePlayerCoord (i : Fin 3) :
    ContDiff ℝ (2 : ℕ∞) (fun x : JointAction 3 1 ↦ x i 0) :=
  (threePlayerCoordCLM i).contDiff

/-- Whenever `lo ≤ hi`, `threePlayerBoxSet lo hi` and `threePlayerCost` form a compact convex
3-player game. -/
theorem isCompactConvexGame_threePlayerBox {lo hi : ℝ} (hle : lo ≤ hi) :
    IsCompactConvexGame (threePlayerBoxSet lo hi) threePlayerCost := by
  rw [isCompactConvexGame_iff, isConvexGame_iff]
  refine ⟨⟨fun i ↦ ⟨?_, ?_, ?_⟩, fun i ↦ ?_, fun i x ↦ ?_⟩, fun i ↦ ?_⟩
  · exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ lo), by simp [mem_threePlayerBoxSet_iff, hle]⟩
  · intro u hu v hv a b ha hb hab
    simp only [mem_threePlayerBoxSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have hlo_eq : lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
    have hhi_eq : hi = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hu.1 ha, mul_le_mul_of_nonneg_left hv.1 hb],
      by linarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb]⟩
  · exact isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  · change ContDiff ℝ 1 (fun x : JointAction 3 1 ↦ x 0 0 * x 1 0 * x 2 0 + x i 0 ^ 2)
    exact ((((contDiff_threePlayerCoord 0).mul (contDiff_threePlayerCoord 1)).mul
      (contDiff_threePlayerCoord 2)).add ((contDiff_threePlayerCoord i).pow 2)).of_le (by norm_num)
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [threePlayerCost_update_zero]; exact convexOn_sq_add_mul _
    · rw [threePlayerCost_update_one]; exact convexOn_sq_add_mul _
    · rw [threePlayerCost_update_two]; exact convexOn_sq_add_mul _
  · let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    have himg : φ '' Set.Icc lo hi = threePlayerBoxSet lo hi i := by
      ext x; simp only [Set.mem_image, Set.mem_Icc, mem_threePlayerBoxSet_iff, φ]
      refine ⟨fun ⟨t, ht, htx⟩ ↦ by rw [← htx]; exact ht, fun hx ↦ ⟨x 0, hx, ?_⟩⟩
      ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; rfl
    rw [← himg]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))

/-- `threePlayerActionSet` and `threePlayerCost` form a compact convex game. -/
theorem isCompactConvexGame_threePlayerActionSet :
    IsCompactConvexGame threePlayerActionSet threePlayerCost :=
  isCompactConvexGame_threePlayerBox (by norm_num)

/-- `threePlayerBoundarySet` and `threePlayerCost` form a compact convex game. -/
theorem isCompactConvexGame_threePlayerBoundarySet :
    IsCompactConvexGame threePlayerBoundarySet threePlayerCost :=
  isCompactConvexGame_threePlayerBox (by norm_num)

/-- `threePlayerUnitSet` and `threePlayerCost` form a compact convex game. -/
theorem isCompactConvexGame_threePlayerUnitSet :
    IsCompactConvexGame threePlayerUnitSet threePlayerCost :=
  isCompactConvexGame_threePlayerBox (by norm_num)

/-- Each player's cost `threePlayerCost i` satisfies sub-Gaussian exponential growth with
exponent `α = 1 < 2`. -/
theorem hasSubGaussianExpGrowth_threePlayerCost :
    ∀ i : Fin 3,
      HasSubGaussianExpGrowth (fun x : JointAction 3 1 ↦ threePlayerCost i (WithLp.ofLp x)) := by
  intro i
  rw [hasSubGaussianExpGrowth_iff]
  refine ⟨1, one_lt_two, Asymptotics.IsBigO.of_bound 8 (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hcoord : ∀ j : Fin 3, |x j 0| ≤ ‖x‖ := fun j ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x j) 0 : |x j 0| ≤ ‖x j‖).trans
      (PiLp.norm_apply_le x j)
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have hi := hcoord i
  have hpow3 : ‖x‖ ^ 3 ≤ 6 * Real.exp ‖x‖ := by
    have hp := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 3
    norm_num [Nat.factorial] at hp; linarith
  have hpow2 : ‖x‖ ^ 2 ≤ 2 * Real.exp ‖x‖ := by
    have hp := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 2
    norm_num [Nat.factorial] at hp; linarith
  have hcost : |threePlayerCost i (WithLp.ofLp x)| ≤ ‖x‖ ^ 3 + ‖x‖ ^ 2 := by
    change |x 0 0 * x 1 0 * x 2 0 + x i 0 ^ 2| ≤ ‖x‖ ^ 3 + ‖x‖ ^ 2
    calc |x 0 0 * x 1 0 * x 2 0 + x i 0 ^ 2|
        ≤ |x 0 0 * x 1 0 * x 2 0| + |x i 0 ^ 2| := abs_add_le _ _
      _ = |x 0 0| * |x 1 0| * |x 2 0| + |x i 0| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ ‖x‖ * ‖x‖ * ‖x‖ + ‖x‖ ^ 2 := by gcongr
      _ = ‖x‖ ^ 3 + ‖x‖ ^ 2 := by ring
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one] using
    hcost.trans (add_le_add hpow3 hpow2 |>.trans_eq (by ring))

/-- `costPseudoGradient threePlayerCost` is `C²` everywhere on `JointAction 3 1`. -/
theorem hasC2PseudoGrad_threePlayerCost : HasC2PseudoGrad threePlayerCost := by
  rw [hasC2PseudoGrad_iff, costPseudoGradient_threePlayerCost_fun]
  refine contDiff_piLp' 2 fun i ↦ contDiff_piLp' 2 fun k ↦ ?_
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · change ContDiff ℝ 2 (fun x : JointAction 3 1 ↦ x 1 0 * x 2 0 + 2 * x 0 0)
    exact (((contDiff_threePlayerCoord 1).mul (contDiff_threePlayerCoord 2)).add
      (contDiff_const.mul (contDiff_threePlayerCoord 0))).of_le (by norm_num)
  · change ContDiff ℝ 2 (fun x : JointAction 3 1 ↦ x 0 0 * x 2 0 + 2 * x 1 0)
    exact (((contDiff_threePlayerCoord 0).mul (contDiff_threePlayerCoord 2)).add
      (contDiff_const.mul (contDiff_threePlayerCoord 1))).of_le (by norm_num)
  · change ContDiff ℝ 2 (fun x : JointAction 3 1 ↦ x 0 0 * x 1 0 + 2 * x 2 0)
    exact (((contDiff_threePlayerCoord 0).mul (contDiff_threePlayerCoord 1)).add
      (contDiff_const.mul (contDiff_threePlayerCoord 2))).of_le (by norm_num)

/-- `costPseudoGradient threePlayerCost` has a locally Lipschitz Fréchet derivative. -/
theorem hasLocallyLipschitzGradPseudoGrad_threePlayerCost :
    HasLocallyLipschitzGradPseudoGrad threePlayerCost :=
  hasC2PseudoGrad_threePlayerCost.hasLocallyLipschitzGradPseudoGrad

/-- `costPseudoGradient threePlayerCost` is twice Fréchet differentiable everywhere. -/
theorem hasTwiceDiffPseudoGrad_threePlayerCost :
    HasTwiceDiffPseudoGrad threePlayerCost :=
  hasC2PseudoGrad_threePlayerCost.hasTwiceDiffPseudoGrad

end StandingAssumptions

/-! ### Nash Equilibrium, Global `1 / 2`-SVS, Uniqueness, and Boundary Equilibrium -/

section EquilibriumAndSVS

/-- Whenever `lo ≤ 0 ≤ hi`, the origin `0` is a cost-minimization Nash equilibrium on
`threePlayerBoxSet lo hi`. -/
theorem isCostNashEquilibriumOn_threePlayerBox_zero {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    IsCostNashEquilibriumOn (threePlayerBoxSet lo hi) threePlayerCost 0 := by
  rw [isCostNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ by simpa [mem_threePlayerBoxSet_iff] using ⟨hlo, hhi⟩, fun i y _ ↦ ?_⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [threePlayerCost_apply, Pi.zero_apply, PiLp.zero_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; nlinarith [sq_nonneg (y 0)]
  · simp only [threePlayerCost_apply, Pi.zero_apply, PiLp.zero_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; nlinarith [sq_nonneg (y 0)]
  · simp only [threePlayerCost_apply, Pi.zero_apply, PiLp.zero_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; nlinarith [sq_nonneg (y 0)]

/-- The origin `0` is a cost-minimization Nash equilibrium on `[-1, 2]^3`. -/
theorem isCostNashEquilibriumOn_threePlayer_zero :
    IsCostNashEquilibriumOn threePlayerActionSet threePlayerCost 0 :=
  isCostNashEquilibriumOn_threePlayerBox_zero (by norm_num) (by norm_num)

/-- The origin `0` is a cost-minimization Nash equilibrium on `[-1, 0]^3`. -/
theorem isCostNashEquilibriumOn_threePlayerBoundary_zero :
    IsCostNashEquilibriumOn threePlayerBoundarySet threePlayerCost 0 :=
  isCostNashEquilibriumOn_threePlayerBox_zero (by norm_num) le_rfl

/-- The origin `0` is a cost-minimization Nash equilibrium on `[0, 1]^3`. -/
theorem isCostNashEquilibriumOn_threePlayerUnit_zero :
    IsCostNashEquilibriumOn threePlayerUnitSet threePlayerCost 0 :=
  isCostNashEquilibriumOn_threePlayerBox_zero le_rfl (by norm_num)

private lemma nonneg_two_mul_prod_add_sq {x₀ x₁ x₂ : ℝ}
    (h₀ : -1 ≤ x₀) (h₁ : -1 ≤ x₁) (h₂ : -1 ≤ x₂) :
    0 ≤ 2 * x₀ * x₁ * x₂ + x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
  have hneg : ∀ a b c : ℝ, -1 ≤ a → a ≤ 0 → 0 ≤ 2 * a * b * c + a ^ 2 + b ^ 2 + c ^ 2 :=
    fun a b c ha1 ha0 ↦ by
      have h1 : 0 ≤ (-a) * (b - c) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ (1 + a) * (b ^ 2 + c ^ 2) := mul_nonneg (by linarith) (by positivity)
      linarith [sq_nonneg a]
  rcases le_or_gt x₀ 0 with hx₀ | hx₀
  · exact hneg x₀ x₁ x₂ h₀ hx₀
  · rcases le_or_gt x₁ 0 with hx₁ | hx₁
    · linarith [hneg x₁ x₀ x₂ h₁ hx₁]
    · rcases le_or_gt x₂ 0 with hx₂ | hx₂
      · linarith [hneg x₂ x₀ x₁ h₂ hx₂]
      · positivity

private lemma svs_cubic_quad_ineq {x₀ x₁ x₂ : ℝ} (h₀ : -1 ≤ x₀) (h₁ : -1 ≤ x₁) (h₂ : -1 ≤ x₂) :
    (1 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) ≤
      3 * (x₀ * x₁ * x₂) + 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) := by
  linarith [nonneg_two_mul_prod_add_sq h₀ h₁ h₂]

/-- Whenever `-1 ≤ lo ≤ 0 ≤ hi`, the origin `0` is globally `1 / 2`-strongly variationally stable
on `threePlayerBoxSet lo hi`. -/
theorem isStronglyVariationallyStableOn_threePlayerBox {lo hi : ℝ}
    (hlo_ge : -1 ≤ lo) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    IsStronglyVariationallyStableOn (threePlayerBoxSet lo hi) threePlayerCost (1 / 2) 0 := by
  rw [isStronglyVariationallyStableOn_iff]
  refine ⟨by norm_num, ?_, fun a ha ↦ ?_⟩
  · simpa only [WithLp.ofLp_zero] using isCostNashEquilibriumOn_threePlayerBox_zero hlo hhi
  · rw [mem_piLpStrategySet_iff] at ha
    have h0 : -1 ≤ a 0 0 := hlo_ge.trans (mem_threePlayerBoxSet_iff.mp (ha 0)).1
    have h1 : -1 ≤ a 1 0 := hlo_ge.trans (mem_threePlayerBoxSet_iff.mp (ha 1)).1
    have h2 : -1 ≤ a 2 0 := hlo_ge.trans (mem_threePlayerBoxSet_iff.mp (ha 2)).1
    have hnorm : ‖a - (0 : JointAction 3 1)‖ ^ 2 = a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2 := by
      rw [sub_zero, jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, Fin.isValue]
    have hinner : inner ℝ (costPseudoGradient threePlayerCost a) (a - 0) =
        3 * (a 0 0 * a 1 0 * a 2 0) + 2 * (a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2) := by
      rw [sub_zero, jointAction_inner_eq_sum_sum, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, Fin.isValue, costPseudoGradient_threePlayerCost_eq,
        threePlayerPseudoGradExplicit_apply_zero, threePlayerPseudoGradExplicit_apply_one,
        threePlayerPseudoGradExplicit_apply_two]
      ring
    rw [hnorm, hinner]
    exact svs_cubic_quad_ineq h0 h1 h2

/-- The origin `0` is globally `1 / 2`-strongly variationally stable on `[-1, 2]^3`. -/
theorem isStronglyVariationallyStableOn_threePlayer_zero :
    IsStronglyVariationallyStableOn threePlayerActionSet threePlayerCost (1 / 2) 0 :=
  isStronglyVariationallyStableOn_threePlayerBox le_rfl (by norm_num) (by norm_num)

/-- Uniqueness of the Nash equilibrium `0` on `[-1, 2]^3`. -/
theorem existsUnique_isCostNashEquilibriumOn_threePlayer :
    ∃! a : JointAction 3 1,
      IsCostNashEquilibriumOn threePlayerActionSet threePlayerCost (WithLp.ofLp a) :=
  existsUnique_isCostNashEquilibriumOn_of_svs
    isCompactConvexGame_threePlayerActionSet.isConvexGame
    isStronglyVariationallyStableOn_threePlayer_zero

/-- Characterization of Nash equilibria on `[-1, 2]^3`: `0` is the unique equilibrium. -/
theorem isCostNashEquilibriumOn_threePlayer_iff (a : JointAction 3 1) :
    IsCostNashEquilibriumOn threePlayerActionSet threePlayerCost (WithLp.ofLp a) ↔ a = 0 :=
  ⟨fun ha ↦ eq_of_isCostNashEquilibriumOn_of_svs
      isCompactConvexGame_threePlayerActionSet.isConvexGame
      isStronglyVariationallyStableOn_threePlayer_zero ha,
    fun h ↦ h ▸ isStronglyVariationallyStableOn_threePlayer_zero.isCostNashEquilibriumOn⟩

/-- The origin `0` is globally `1 / 2`-strongly variationally stable on `[-1, 0]^3`. -/
theorem isStronglyVariationallyStableOn_threePlayerBoundary_zero :
    IsStronglyVariationallyStableOn threePlayerBoundarySet threePlayerCost (1 / 2) 0 :=
  isStronglyVariationallyStableOn_threePlayerBox le_rfl (by norm_num) le_rfl

/-- Uniqueness of the Nash equilibrium `0` on `[-1, 0]^3`. -/
theorem existsUnique_isCostNashEquilibriumOn_threePlayerBoundary :
    ∃! a : JointAction 3 1,
      IsCostNashEquilibriumOn threePlayerBoundarySet threePlayerCost (WithLp.ofLp a) :=
  existsUnique_isCostNashEquilibriumOn_of_svs
    isCompactConvexGame_threePlayerBoundarySet.isConvexGame
    isStronglyVariationallyStableOn_threePlayerBoundary_zero

/-- On `[-1, 0]^3`, the unique Nash equilibrium `0` lies on the topological boundary `frontier`. -/
theorem zero_mem_frontier_threePlayerBoundarySet :
    (0 : JointAction 3 1) ∈ frontier (piLpStrategySet threePlayerBoundarySet) := by
  refine ⟨subset_closure isStronglyVariationallyStableOn_threePlayerBoundary_zero.mem,
    fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let x : JointAction 3 1 := WithLp.toLp 2 (fun _ : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ε / 4))
  have hx_ball : x ∈ Metric.ball (0 : JointAction 3 1) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < ε ^ 2 := by
      rw [jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_three]; simp only [Fin.sum_univ_one, x]
      nlinarith [sq_pos_of_pos hε]
    nlinarith [norm_nonneg x]
  have hx_mem := (hball hx_ball) 0
  simp only [mem_threePlayerBoundarySet_iff, x] at hx_mem; linarith

/-- The origin `0` is globally `1 / 2`-strongly variationally stable on `[0, 1]^3` (Section V). -/
theorem isStronglyVariationallyStableOn_threePlayerUnit_zero :
    IsStronglyVariationallyStableOn threePlayerUnitSet threePlayerCost (1 / 2) 0 :=
  isStronglyVariationallyStableOn_threePlayerBox (by norm_num) le_rfl (by norm_num)

end EquilibriumAndSVS

/-! ### Failure of Monotonicity and Jacobian Indefiniteness at `(2, 1, 2)` -/

section NonMonotonicityAndJacobian

/-- Action profile `(2, 1, 2)` in `JointAction 3 1`. -/
def threePlayerPoint212 : JointAction 3 1 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![2, 1, 2] i))

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerPoint212`. -/
theorem threePlayerPoint212_def :
    threePlayerPoint212 =
      WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![2, 1, 2] i)) := by rfl

@[simp, grind =]
theorem threePlayerPoint212_apply_zero : threePlayerPoint212 0 0 = 2 := by rfl

@[simp, grind =]
theorem threePlayerPoint212_apply_one : threePlayerPoint212 1 0 = 1 := by rfl

@[simp, grind =]
theorem threePlayerPoint212_apply_two : threePlayerPoint212 2 0 = 2 := by rfl

/-- Standard `j`-th unit basis vector in `JointAction 3 1`. -/
noncomputable def threePlayerBasisVec (j : Fin 3) : JointAction 3 1 :=
  WithLp.toLp 2 (Pi.single j (EuclideanSpace.single 0 1))

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerBasisVec`. -/
theorem threePlayerBasisVec_def (j : Fin 3) :
    threePlayerBasisVec j = WithLp.toLp 2 (Pi.single j (EuclideanSpace.single 0 1)) := by rfl

@[simp, grind =]
theorem threePlayerBasisVec_apply (j i : Fin 3) :
    threePlayerBasisVec j i 0 = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | hij <;> simp [threePlayerBasisVec, *]

/-- Analytic Jacobian matrix `∇ M(a)` of `costPseudoGradient threePlayerCost` at `a`. -/
def threePlayerJacobian (a : JointAction 3 1) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i j : Fin 3) ↦ if i = j then 2
    else if (i : ℕ) + (j : ℕ) = 1 then a 2 0
    else if (i : ℕ) + (j : ℕ) = 2 then a 1 0 else a 0 0

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerJacobian`. -/
theorem threePlayerJacobian_def (a : JointAction 3 1) :
    threePlayerJacobian a = Matrix.of fun (i j : Fin 3) ↦ if i = j then 2
      else if (i : ℕ) + (j : ℕ) = 1 then a 2 0
      else if (i : ℕ) + (j : ℕ) = 2 then a 1 0 else a 0 0 := by rfl

@[simp, grind =]
theorem threePlayerJacobian_apply (a : JointAction 3 1) (i j : Fin 3) :
    threePlayerJacobian a i j = if i = j then 2
      else if (i : ℕ) + (j : ℕ) = 1 then a 2 0
      else if (i : ℕ) + (j : ℕ) = 2 then a 1 0 else a 0 0 := by rfl

/-- Explicit Jacobian matrix `∇ M(2, 1, 2)` with entries `[[2, 2, 1], [2, 2, 2], [1, 2, 2]]`. -/
def threePlayerJacobianAt212 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i j : Fin 3) ↦ if i = j then 2 else if (i : ℕ) + (j : ℕ) = 2 then 1 else 2

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerJacobianAt212`. -/
theorem threePlayerJacobianAt212_def :
    threePlayerJacobianAt212 = Matrix.of fun (i j : Fin 3) ↦
      if i = j then 2 else if (i : ℕ) + (j : ℕ) = 2 then 1 else 2 := by rfl

@[simp, grind =]
theorem threePlayerJacobianAt212_apply (i j : Fin 3) :
    threePlayerJacobianAt212 i j =
      if i = j then 2 else if (i : ℕ) + (j : ℕ) = 2 then 1 else 2 := by rfl

/-- Specialization of `threePlayerJacobian` at `(2, 1, 2)` equals `threePlayerJacobianAt212`. -/
theorem threePlayerJacobian_threePlayerPoint212 :
    threePlayerJacobian threePlayerPoint212 = threePlayerJacobianAt212 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private noncomputable def threePlayerJacobianCLM (a : JointAction 3 1) :
    JointAction 3 1 →L[ℝ] JointAction 3 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          ∑ j : Fin 3, threePlayerJacobian a i j • threePlayerCoordCLM j))

private lemma hasFDerivAt_threePlayerPseudoGradExplicit (a : JointAction 3 1) :
    HasFDerivAt threePlayerPseudoGradExplicit (threePlayerJacobianCLM a) a := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i
  rw [hasFDerivWithinAt_piLp]; intro k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [hasFDerivWithinAt_univ]
  have hc : ∀ j : Fin 3, HasFDerivAt (fun x : JointAction 3 1 ↦ x j 0)
      (threePlayerCoordCLM j) a := fun j ↦ (threePlayerCoordCLM j).hasFDerivAt
  have hlin : (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 ∘L
      (PiLp.proj 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1)) i ∘L
        threePlayerJacobianCLM a)) =
      ∑ j : Fin 3, threePlayerJacobian a i j • threePlayerCoordCLM j := by
    ext v; simp [threePlayerJacobianCLM, threePlayerCoordCLM]
  rw [hlin]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · refine (((hc 1).mul (hc 2)).add ((hc 0).const_mul 2)).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, threePlayerCoordCLM_apply]; ring
  · refine (((hc 0).mul (hc 2)).add ((hc 1).const_mul 2)).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, threePlayerCoordCLM_apply]; ring
  · refine (((hc 0).mul (hc 1)).add ((hc 2).const_mul 2)).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, threePlayerCoordCLM_apply]; ring

/-- Exact identification of the Fréchet derivative of `costPseudoGradient threePlayerCost` at any
`a : JointAction 3 1` with `threePlayerJacobian a`. -/
theorem fderiv_costPseudoGradient_threePlayerCost_apply (a v : JointAction 3 1) (i : Fin 3) :
    fderiv ℝ (costPseudoGradient threePlayerCost) a v i 0 =
      ∑ j : Fin 3, threePlayerJacobian a i j * v j 0 := by
  rw [costPseudoGradient_threePlayerCost_fun, (hasFDerivAt_threePlayerPseudoGradExplicit a).fderiv]
  simp [threePlayerJacobianCLM, threePlayerCoordCLM_apply, -threePlayerJacobian_apply]

/-- The pseudo-gradient `costPseudoGradient threePlayerCost` is not monotone on
`piLpStrategySet threePlayerActionSet` (`[-1, 2]^3`). -/
theorem not_isMonotoneOperatorOn_threePlayer :
    ¬ IsMonotoneOperatorOn (piLpStrategySet threePlayerActionSet)
        (costPseudoGradient threePlayerCost) := by
  rw [isMonotoneOperatorOn_iff]
  intro hmono
  let a : JointAction 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![2, 0, 2] i))
  let b : JointAction 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![3 / 2, 1 / 2, 3 / 2] i))
  have ha : a ∈ piLpStrategySet threePlayerActionSet := by
    rw [mem_piLpStrategySet_iff]; intro i
    fin_cases i <;> simp only [mem_threePlayerActionSet_iff, a] <;> norm_num
  have hb : b ∈ piLpStrategySet threePlayerActionSet := by
    rw [mem_piLpStrategySet_iff]; intro i
    fin_cases i <;> simp only [mem_threePlayerActionSet_iff, b] <;> norm_num
  have hpos := hmono a ha b hb
  rw [jointAction_inner_eq_sum_sum, Fin.sum_univ_three] at hpos
  simp only [Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply, costPseudoGradient_threePlayerCost_eq,
    threePlayerPseudoGradExplicit_apply_zero, threePlayerPseudoGradExplicit_apply_one,
    threePlayerPseudoGradExplicit_apply_two, a, b, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hpos
  norm_num at hpos

/-- At `a = (2, 1, 2)`, the Jacobian matrix of `costPseudoGradient threePlayerCost` equals
`threePlayerJacobianAt212`, fails positive semidefiniteness, and has a strictly negative quadratic
form value at `(1, -2, 1)`. -/
theorem threePlayerJacobian_not_posSemidef_at_212 :
    (Matrix.of (fun i j : Fin 3 ↦
      fderiv ℝ (costPseudoGradient threePlayerCost) threePlayerPoint212
        (threePlayerBasisVec j) i 0) = threePlayerJacobianAt212) ∧
      (∃ v : Fin 3 → ℝ, dotProduct v (threePlayerJacobianAt212 *ᵥ v) < 0) ∧
      ¬ threePlayerJacobianAt212.PosSemidef := by
  have hjac : Matrix.of (fun i j : Fin 3 ↦
      fderiv ℝ (costPseudoGradient threePlayerCost) threePlayerPoint212
        (threePlayerBasisVec j) i 0) = threePlayerJacobianAt212 := by
    ext i j
    rw [Matrix.of_apply, fderiv_costPseudoGradient_threePlayerCost_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hneg : ∃ v : Fin 3 → ℝ, dotProduct v (threePlayerJacobianAt212 *ᵥ v) < 0 := by
    refine ⟨![1, -2, 1], ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      threePlayerJacobianAt212_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨hjac, hneg, fun hpsd ↦ ?_⟩
  obtain ⟨v, hv⟩ := hneg
  have hge := hpsd.dotProduct_mulVec_nonneg v; simp only [star_trivial] at hge; linarith

/-- The Jacobian matrix `threePlayerJacobianAt212` admits the explicit negative eigenvalue
`(5 - Real.sqrt 33) / 2 < 0`. -/
theorem exists_neg_eigenvalue_threePlayerJacobianAt212 :
    ∃ (lam : ℝ) (v : Fin 3 → ℝ),
      lam < 0 ∧ v ≠ 0 ∧ threePlayerJacobianAt212 *ᵥ v = lam • v := by
  let lam : ℝ := (5 - Real.sqrt 33) / 2
  let v : Fin 3 → ℝ := ![1, (lam - 3) / 2, 1]
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hlam : lam < 0 := by
    dsimp only [lam]; nlinarith [hsq, Real.sqrt_nonneg 33]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrArg (fun f ↦ f 0) h; norm_num [v] at h0
  refine ⟨lam, v, hlam, hv_ne, ?_⟩
  ext i; fin_cases i <;> dsimp only <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      threePlayerJacobianAt212_apply, Pi.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · norm_num [lam]; ring
  · have hquad : lam ^ 2 - 5 * lam - 2 = 0 := by dsimp only [lam]; nlinarith [hsq]
    norm_num; nlinarith
  · norm_num [lam]; ring

/-- The pseudo-gradient `costPseudoGradient threePlayerCost` is not globally Lipschitz on
`JointAction 3 1`, since `M(t, t, t) = (t^2 + 2 t, t^2 + 2 t, t^2 + 2 t)` grows quadratically. -/
theorem not_exists_lipschitzWith_costPseudoGradient_threePlayerCost :
    ¬ ∃ K : NNReal, LipschitzWith K (costPseudoGradient threePlayerCost) := by
  rintro ⟨K, hK⟩
  let t : ℝ := (K : ℝ) + 1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let a : JointAction 3 1 :=
    WithLp.toLp 2 (fun _ : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  have hlip := hK.norm_sub_le a 0
  have hM0 : costPseudoGradient threePlayerCost 0 = 0 := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    fin_cases i <;> simp [costPseudoGradient_threePlayerCost_eq]
  rw [sub_zero, hM0, sub_zero] at hlip
  have ha_sq : ‖a‖ ^ 2 = 3 * t ^ 2 := by
    rw [jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, a]
    ring
  have hMa_sq : ‖costPseudoGradient threePlayerCost a‖ ^ 2 = 3 * (t ^ 2 + 2 * t) ^ 2 := by
    rw [jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Fin.isValue, costPseudoGradient_threePlayerCost_eq,
      threePlayerPseudoGradExplicit_apply_zero, threePlayerPseudoGradExplicit_apply_one,
      threePlayerPseudoGradExplicit_apply_two, a]
    ring
  have hsq_le : ‖costPseudoGradient threePlayerCost a‖ ^ 2 ≤ ((K : ℝ) * ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow, ha_sq, hMa_sq] at hsq_le
  have ht_gt : (K : ℝ) < t + 2 := by dsimp [t]; linarith
  have hsq_gt : (K : ℝ) ^ 2 < (t + 2) ^ 2 := by nlinarith [K.coe_nonneg]
  have h1 : 3 * (t ^ 2 + 2 * t) ^ 2 = 3 * t ^ 2 * (t + 2) ^ 2 := by ring
  have h2 : (K : ℝ) ^ 2 * (3 * t ^ 2) = 3 * t ^ 2 * (K : ℝ) ^ 2 := by ring
  rw [h1, h2] at hsq_le
  have ht2_pos : 0 < 3 * t ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hsq_gt ht2_pos]

end NonMonotonicityAndJacobian

/-! ### Potential Game Structure and Non-Convex Potential (Section IV Remark) -/

section PotentialGame

/-- The Jacobian matrix `threePlayerJacobian a` is symmetric for every `a : JointAction 3 1`. -/
theorem threePlayerJacobian_isSymm (a : JointAction 3 1) :
    (threePlayerJacobian a).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Potential function `Φ(a) = a₀ a₁ a₂ + a₀^2 + a₁^2 + a₂^2` for Example 1 (`ECC2024_Arxiv.tex`
Section IV remark), whose gradient equals `costPseudoGradient threePlayerCost`. -/
def threePlayerPotential (a : JointAction 3 1) : ℝ :=
  a 0 0 * a 1 0 * a 2 0 + a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2

/-- Definitional equality for `Papers.arxiv_2304_02355.threePlayerPotential`. -/
theorem threePlayerPotential_def :
    threePlayerPotential = fun a : JointAction 3 1 ↦
      a 0 0 * a 1 0 * a 2 0 + a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2 := by rfl

@[simp, grind =]
theorem threePlayerPotential_apply (a : JointAction 3 1) :
    threePlayerPotential a =
      a 0 0 * a 1 0 * a 2 0 + a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2 := by rfl

/-- `costPseudoGradient threePlayerCost a` is the exact gradient of `threePlayerPotential` at
every `a : JointAction 3 1`. -/
theorem hasGradientAt_threePlayerPotential (a : JointAction 3 1) :
    HasGradientAt threePlayerPotential (costPseudoGradient threePlayerCost a) a := by
  have hc : ∀ j : Fin 3, HasFDerivAt (fun x : JointAction 3 1 ↦ x j 0)
      (threePlayerCoordCLM j) a := fun j ↦ (threePlayerCoordCLM j).hasFDerivAt
  have hfd : HasFDerivAt threePlayerPotential
      ((a 1 0 * a 2 0 + 2 * a 0 0) • threePlayerCoordCLM 0 +
        (a 0 0 * a 2 0 + 2 * a 1 0) • threePlayerCoordCLM 1 +
        (a 0 0 * a 1 0 + 2 * a 2 0) • threePlayerCoordCLM 2) a := by
    rw [threePlayerPotential_def]
    refine (((((hc 0).mul (hc 1)).mul (hc 2)).add ((hc 0).pow 2)).add
      ((hc 1).pow 2)).add ((hc 2).pow 2) |>.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, threePlayerCoordCLM_apply]
    ring
  have hdual : InnerProductSpace.toDual ℝ (JointAction 3 1) (costPseudoGradient threePlayerCost a) =
      (a 1 0 * a 2 0 + 2 * a 0 0) • threePlayerCoordCLM 0 +
        (a 0 0 * a 2 0 + 2 * a 1 0) • threePlayerCoordCLM 1 +
        (a 0 0 * a 1 0 + 2 * a 2 0) • threePlayerCoordCLM 2 := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, jointAction_inner_eq_sum_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Fin.isValue, costPseudoGradient_threePlayerCost_eq,
      threePlayerPseudoGradExplicit_apply_zero, threePlayerPseudoGradExplicit_apply_one,
      threePlayerPseudoGradExplicit_apply_two, add_apply, smul_apply, smul_eq_mul,
      threePlayerCoordCLM_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hfd

/-- The gradient of `threePlayerPotential` equals `costPseudoGradient threePlayerCost`
everywhere on `JointAction 3 1`. -/
theorem gradient_threePlayerPotential (a : JointAction 3 1) :
    gradient threePlayerPotential a = costPseudoGradient threePlayerCost a :=
  (hasGradientAt_threePlayerPotential a).gradient

/-- Quadratic growth lower bound `(1 / 2) * ‖a‖^2 ≤ threePlayerPotential a` for every
`a ∈ piLpStrategySet threePlayerActionSet` (`[-1, 2]^3`). -/
theorem half_norm_sq_le_threePlayerPotential {a : JointAction 3 1}
    (ha : a ∈ piLpStrategySet threePlayerActionSet) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 ≤ threePlayerPotential a := by
  rw [mem_piLpStrategySet_iff] at ha
  have h0 : -1 ≤ a 0 0 := (mem_threePlayerActionSet_iff.mp (ha 0)).1
  have h1 : -1 ≤ a 1 0 := (mem_threePlayerActionSet_iff.mp (ha 1)).1
  have h2 : -1 ≤ a 2 0 := (mem_threePlayerActionSet_iff.mp (ha 2)).1
  have hnorm : ‖a‖ ^ 2 = a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2 := by
    rw [jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Fin.isValue]
  rw [hnorm, threePlayerPotential_apply]
  linarith [nonneg_two_mul_prod_add_sq h0 h1 h2]

/-- The origin `0` minimizes `threePlayerPotential` on `piLpStrategySet threePlayerActionSet`
(`[-1, 2]^3`). -/
theorem isMinOn_threePlayerPotential_zero :
    IsMinOn threePlayerPotential (piLpStrategySet threePlayerActionSet) 0 := by
  rw [isMinOn_iff]
  intro a ha
  have h0 : threePlayerPotential 0 = 0 := by simp
  have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 := by positivity
  linarith [half_norm_sq_le_threePlayerPotential ha]

/-- Characterization of minimizers of `threePlayerPotential` on `[-1, 2]^3`: `0` is the unique
minimizer. -/
theorem isMinOn_threePlayerPotential_iff (a : JointAction 3 1)
    (ha : a ∈ piLpStrategySet threePlayerActionSet) :
    IsMinOn threePlayerPotential (piLpStrategySet threePlayerActionSet) a ↔ a = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hzero ↦ hzero ▸ isMinOn_threePlayerPotential_zero⟩
  have h0_mem : (0 : JointAction 3 1) ∈ piLpStrategySet threePlayerActionSet :=
    isStronglyVariationallyStableOn_threePlayer_zero.mem
  have hle : threePlayerPotential a ≤ threePlayerPotential 0 := hmin h0_mem
  have h0 : threePlayerPotential 0 = 0 := by simp
  have hnorm_sq : ‖a‖ ^ 2 ≤ 0 := by
    linarith [half_norm_sq_le_threePlayerPotential ha]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg a])

/-- The potential `threePlayerPotential` is not convex on `piLpStrategySet threePlayerActionSet`
(`[-1, 2]^3`), witnessed by `u = (2, 4/5, 2)` and `v = (9/5, 6/5, 9/5)` with midpoint
`(19/10, 1, 19/10)`. -/
theorem not_convexOn_threePlayerPotential :
    ¬ ConvexOn ℝ (piLpStrategySet threePlayerActionSet) threePlayerPotential := by
  intro hconv
  let u : JointAction 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![2, 4 / 5, 2] i))
  let v : JointAction 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![9 / 5, 6 / 5, 9 / 5] i))
  have hu : u ∈ piLpStrategySet threePlayerActionSet := by
    rw [mem_piLpStrategySet_iff]; intro i
    fin_cases i <;> simp only [mem_threePlayerActionSet_iff, u] <;> norm_num
  have hv : v ∈ piLpStrategySet threePlayerActionSet := by
    rw [mem_piLpStrategySet_iff]; intro i
    fin_cases i <;> simp only [mem_threePlayerActionSet_iff, v] <;> norm_num
  have hle := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [threePlayerPotential_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
  norm_num at hle

end PotentialGame

end Papers.arxiv_2304_02355
