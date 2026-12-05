module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyk Börner, Ryan Deeley, Raphael Römer,
   Tobias Grafke, Valerio Lucarini, Ulrike Feudel, "Saddle avoidance of noise-induced
   transitions in multiscale systems", arXiv:2311.10231, https://arxiv.org/abs/2311.10231v2, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.L042053. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.ActionFunctional.Basic
public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Two Competing Species Model with Multiplicative Noise and Saddle Avoidance

Formalization of the two-species Allee-effect competition model (`COMP`) with demographic
multiplicative noise from Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio
Lucarini, and Ulrike Feudel, *"Saddle avoidance of noise-induced transitions in multiscale
systems"* (`arXiv:2311.10231`).

## Main declarations

- `compDrift`, `compPaperDrift`, `compDispersion`, `compCovariance`, `compNonnegQuadrant`,
  `compPosQuadrant`, `not_isGradientField_compPaperDrift`,
  `exists_isForwardOrbit_compPaperDrift`: Allee-effect drift, demographic covariance, curl
  obstruction, and quadrant semiflow.
- `compExtinctionEq`, `compSpeciesAEq`, `compSpeciesBEq`, `compAxisASaddle`, `compAxisBSaddle`,
  `compRepellerEq`, `compSaddleToA`, `compCoexistenceEq`, `compSaddleToB`,
  `ncard_compNonnegEquilibria`: exact nine-equilibrium classification for all `ε > 0`.
- `compSaddleToBCritEps`, `saddleEigRatio_compSaddleToB_lt_one_iff`,
  `one_lt_saddleEigRatio_compSaddleToA_one`, `one_lt_saddleEigRatio_compSaddleToB_one`,
  `one_lt_saddleEigRatio_compSaddleToA_hundredth`,
  `saddleEigRatio_compSaddleToB_hundredth_lt_one`: exact threshold `ε_crit` and scenario
  asymmetry between `AB → A` and `AB → B` across `ε = 1` and `ε = 1 / 100`.
- `compSqrtMap`, `compSqInv`, `compSqrtPosEquiv`, `compSqrtMap_covariance_flattening`,
  `compTransformedItoDrift`, `multivariateDiffusionGenerator_compSqrtMap_pullback`: Lamperti map
  `(2 √x, 2 √y)`, covariance flattening to `1`, and two-dimensional Itô diffusion generator
  intertwining.

## Source correspondence

Corresponds to the section *"Two Competing Species"* of `arXiv:2311.10231`:
- Drift `b_comp`, parameters `(α_A, α_B, β_A, β_B) = (1/10, 3/10, 9/50, 1/10)`, covariance
  `Q(x, y) = diag(x, y)`, non-gradient curl, and `[0, ∞)²` semiflow: `compDrift`,
  `compPaperDrift`, `compDispersion`, `compCovariance`,
  `diffusionCovariance_compDispersion_eq_compCovariance`, `posDef_compCovariance_iff`,
  `not_isGradientField_compPaperDrift`, `exists_isForwardOrbit_compPaperDrift`,
  `mem_compNonnegQuadrant_of_isForwardOrbit_compPaperDrift`.
- Nine-equilibrium phase portrait (`x_E`, `x_A`, `x_B`, `x_{AB}`, four saddles, one repeller):
  `compExtinctionEq`, `compSpeciesAEq`, `compSpeciesBEq`, `compAxisASaddle`, `compAxisBSaddle`,
  `compInteriorPoly`, `compRepellerEq`, `compSaddleToA`, `compCoexistenceEq`, `compSaddleToB`,
  `compNonnegEquilibria_eq`, `ncard_compNonnegEquilibria`.
- Asymmetry between `AB → A` and `AB → B` at `ε = 1` vs. `ε = 1/100`: `compSaddleToBCritEps`,
  `saddleEigRatio_compSaddleToB_lt_one_iff`, `one_lt_saddleEigRatio_compSaddleToA_one`,
  `one_lt_saddleEigRatio_compSaddleToB_one`, `one_lt_saddleEigRatio_compSaddleToA_hundredth`,
  `saddleEigRatio_compSaddleToB_hundredth_lt_one`.
- Lamperti coordinate transformation `(x, y) ↦ (2 √x, 2 √y)` to additive noise: `compSqrtMap`,
  `compSqInv`, `compSqrtPosEquiv`, `jacobianMatrix_compSqrtMap`,
  `compSqrtMap_covariance_flattening`, `covNormSq_compCovariance_eq_norm_sq`,
  `compTransformedItoDrift`, `multivariateDiffusionGenerator_compSqrtMap_pullback`,
  `multivariateDiffusionGenerator_compSqrtMap_comp`.

## Formalization Notes

None.
-/

public section

open Filter Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2311_10231

/-! ### 1. COMP Drift, Multiplicative Covariance, Non-Gradient Curl, and Quadrant Semiflow -/

section DriftAndCovariance

private lemma ext_fin_two {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption

private lemma contDiff_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (h0 : ContDiff ℝ n (fun x ↦ f x 0)) (h1 : ContDiff ℝ n (fun x ↦ f x 1)) : ContDiff ℝ n f := by
  have heq : f = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘ fun x i ↦ f x i :=
    funext fun _ ↦ ext_fin_two rfl rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma contDiffOn_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} {s : Set E} {n : WithTop ℕ∞}
    (h0 : ContDiffOn ℝ n (fun x ↦ f x 0) s) (h1 : ContDiffOn ℝ n (fun x ↦ f x 1) s) :
    ContDiffOn ℝ n f s := by
  have heq : f = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘ fun x i ↦ f x i :=
    funext fun _ ↦ ext_fin_two rfl rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : HasDerivAt γ v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ γ s i) (v i) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h

/-- The closed non-negative population quadrant `[0, ∞)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def compNonnegQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1}
theorem compNonnegQuadrant_def :
    compNonnegQuadrant = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1} := by rfl
@[simp, grind =] theorem mem_compNonnegQuadrant_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ compNonnegQuadrant ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 := by rfl

/-- The open strictly positive coexistence quadrant `(0, ∞)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def compPosQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
theorem compPosQuadrant_def :
    compPosQuadrant = {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} := by rfl
@[simp, grind =] theorem mem_compPosQuadrant_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ compPosQuadrant ↔ 0 < z 0 ∧ 0 < z 1 := by rfl

/-- `compPosQuadrant` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_compPosQuadrant : IsOpen compPosQuadrant := by
  rw [compPosQuadrant_def]
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))

/-- Every point of `compPosQuadrant` lies in `compNonnegQuadrant`. -/
theorem compPosQuadrant_subset_compNonnegQuadrant : compPosQuadrant ⊆ compNonnegQuadrant :=
  fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

/-- Parametric two-species Allee-effect competition drift `b_comp` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def compDrift (αA αB βA βB ε : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * z 1,
    ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * z 0 * z 1)]
theorem compDrift_def (αA αB βA βB ε : ℝ) : compDrift αA αB βA βB ε = fun z ↦
    !₂[z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * z 1,
      ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * z 0 * z 1)] := by rfl
@[grind =] theorem compDrift_apply (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compDrift αA αB βA βB ε z = !₂[z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * z 1,
      ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * z 0 * z 1)] := by rfl
@[simp, grind =] theorem compDrift_zero (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compDrift αA αB βA βB ε z 0 = z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * z 1 := by rfl
@[simp, grind =] theorem compDrift_one (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compDrift αA αB βA βB ε z 1 = ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * z 0 * z 1) := by rfl

/-- Benchmark competing-species drift with `αA = 1/10`, `αB = 3/10`, `βA = 9/50`, `βB = 1/10`. -/
noncomputable def compPaperDrift (ε : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  compDrift (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε
theorem compPaperDrift_def (ε : ℝ) :
    compPaperDrift ε = compDrift (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε := by rfl
@[grind =] theorem compPaperDrift_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compPaperDrift ε z = compDrift (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε z := by rfl
@[simp, grind =] theorem compPaperDrift_zero (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compPaperDrift ε z 0 = z 0 * (z 0 - 1 / 10) * (1 - z 0) - (9 / 50) * z 0 * z 1 := by rfl
@[simp, grind =] theorem compPaperDrift_one (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    compPaperDrift ε z 1 = ε * (z 1 * (z 1 - 3 / 10) * (1 - z 1) - (1 / 10) * z 0 * z 1) := by rfl

/-- Diagonal demographic-noise dispersion matrix `Σ(x, y) = diag(√x, √y)`. -/
noncomputable def compDispersion (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.sqrt (z 0), Real.sqrt (z 1)]
theorem compDispersion_def : compDispersion = fun z : EuclideanSpace ℝ (Fin 2) ↦
    Matrix.diagonal ![Real.sqrt (z 0), Real.sqrt (z 1)] := by rfl
@[grind =] theorem compDispersion_apply (z : EuclideanSpace ℝ (Fin 2)) :
    compDispersion z = Matrix.diagonal ![Real.sqrt (z 0), Real.sqrt (z 1)] := by rfl

/-- State-dependent demographic covariance matrix `Q(x, y) = diag(x, y)`. -/
def compCovariance (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![z 0, z 1]
theorem compCovariance_def : compCovariance = fun z : EuclideanSpace ℝ (Fin 2) ↦
    Matrix.diagonal ![z 0, z 1] := by rfl
@[grind =] theorem compCovariance_apply (z : EuclideanSpace ℝ (Fin 2)) :
    compCovariance z = Matrix.diagonal ![z 0, z 1] := by rfl

/-- `compCovariance z` is symmetric at every point `z`. -/
theorem isSymm_compCovariance (z : EuclideanSpace ℝ (Fin 2)) : (compCovariance z).IsSymm := by
  simp [compCovariance, Matrix.IsSymm]

/-- Exact determinant `det Q(x, y) = x y` of `compCovariance`. -/
@[simp, grind =] theorem det_compCovariance (z : EuclideanSpace ℝ (Fin 2)) :
    (compCovariance z).det = z 0 * z 1 := by simp [compCovariance, Matrix.det_diagonal]

/-- Boundary degeneracy of `compCovariance`: `det Q(x, y) = 0 ↔ x = 0 ∨ y = 0`. -/
theorem det_compCovariance_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2)) :
    (compCovariance z).det = 0 ↔ z 0 = 0 ∨ z 1 = 0 := by rw [det_compCovariance, mul_eq_zero]

/-- On the non-negative quadrant `compNonnegQuadrant`, `Σ(z) Σ(z)ᵀ = Q(z)`. -/
theorem diffusionCovariance_compDispersion_eq_compCovariance {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ compNonnegQuadrant) : diffusionCovariance compDispersion z = compCovariance z := by
  rw [diffusionCovariance_apply, compDispersion_apply, compCovariance_apply,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> [exact Real.mul_self_sqrt hz.1; exact Real.mul_self_sqrt hz.2]

/-- `compCovariance z` is positive definite if and only if `0 < z 0 ∧ 0 < z 1`. -/
@[simp, grind =] theorem posDef_compCovariance_iff (z : EuclideanSpace ℝ (Fin 2)) :
    (compCovariance z).PosDef ↔ 0 < z 0 ∧ 0 < z 1 := by
  rw [compCovariance_apply, Matrix.posDef_diagonal_iff]; simp [Fin.forall_fin_two]

/-- Smoothness (`ContDiff ℝ n` for all `n : WithTop ℕ∞`, including `n = ⊤`) of `compDrift`. -/
theorem contDiff_compDrift (αA αB βA βB ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (compDrift αA αB βA βB ε) := by
  have hc0 : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  refine contDiff_euc2 ?_ ?_
  · simp only [compDrift_zero]
    exact ((hc0.mul (hc0.sub contDiff_const)).mul (contDiff_const.sub hc0)).sub
      ((contDiff_const.mul hc0).mul hc1)
  · simp only [compDrift_one]
    exact contDiff_const.mul (((hc1.mul (hc1.sub contDiff_const)).mul (contDiff_const.sub hc1)).sub
      ((contDiff_const.mul hc0).mul hc1))

/-- Smoothness (`ContDiff ℝ n` for all `n : WithTop ℕ∞`, including `n = ⊤`) of `compPaperDrift`. -/
theorem contDiff_compPaperDrift (ε : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (compPaperDrift ε) :=
  contDiff_compDrift (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε

private lemma jacobianMatrix_entry_eq_deriv
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hb : DifferentiableAt ℝ b z) (i j : Fin 2) :
    jacobianMatrix b z i j =
      deriv (fun t : ℝ ↦ b (z + t • EuclideanSpace.single j 1) i) 0 := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z + t • EuclideanSpace.single j 1
  have hg : HasDerivAt g (EuclideanSpace.single j 1) 0 := by
    simpa [g] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
  have hg0 : g 0 = z := by simp [g]
  have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt (x := b (g 0))
  have hb' : HasFDerivAt b (fderiv ℝ b z) (g 0) := hg0 ▸ hb.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ b (z + t • EuclideanSpace.single j 1) i) _ 0 :=
    ((hproj.comp (g 0) hb').comp_hasDerivAt 0 hg).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [jacobianMatrix_apply]; exact hcomp.deriv.symm

private lemma deriv_allee_shift (u v α β : ℝ) :
    deriv (fun t : ℝ ↦ (u + t) * (u + t - α) * (1 - (u + t)) - β * (u + t) * v) 0 =
      -3 * u ^ 2 + 2 * (1 + α) * u - α - β * v := by
  have ht : HasDerivAt (fun t : ℝ ↦ u + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add u
  have ht1 : HasDerivAt (fun t : ℝ ↦ 1 - (u + t)) (-1) 0 := by simpa using ht.const_sub 1
  have hd : HasDerivAt (fun t : ℝ ↦ (u + t) * (u + t - α) * (1 - (u + t)) - β * (u + t) * v) _ 0 :=
    (((ht.mul (ht.sub_const α)).mul ht1).sub
      ((ht.const_mul β).mul_const v)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [hd.deriv]; simp only [Pi.mul_apply]; ring

/-- Top-left `(0, 0)` Jacobian entry of `compDrift αA αB βA βB ε` at `z`. -/
@[grind =]
theorem jacobianMatrix_compDrift_zero_zero (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (compDrift αA αB βA βB ε) z 0 0 =
      -3 * z 0 ^ 2 + 2 * (1 + αA) * z 0 - αA - βA * z 1 := by
  rw [jacobianMatrix_entry_eq_deriv _
    ((contDiff_compDrift αA αB βA βB ε (n := 1)).differentiable one_ne_zero z)]
  rw [show (fun t : ℝ ↦ compDrift αA αB βA βB ε (z + t • EuclideanSpace.single 0 1) 0) =
    fun t : ℝ ↦ (z 0 + t) * (z 0 + t - αA) * (1 - (z 0 + t)) - βA * (z 0 + t) * z 1 by
    funext t; simp [compDrift_zero, PiLp.add_apply, PiLp.smul_apply]]
  exact deriv_allee_shift (z 0) (z 1) αA βA

/-- Top-right `(0, 1)` Jacobian entry of `compDrift αA αB βA βB ε` at `z`. -/
@[grind =]
theorem jacobianMatrix_compDrift_zero_one (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (compDrift αA αB βA βB ε) z 0 1 = -βA * z 0 := by
  rw [jacobianMatrix_entry_eq_deriv _
    ((contDiff_compDrift αA αB βA βB ε (n := 1)).differentiable one_ne_zero z)]
  rw [show (fun t : ℝ ↦ compDrift αA αB βA βB ε (z + t • EuclideanSpace.single 1 1) 0) =
    fun t : ℝ ↦ z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * (z 1 + t) by
    funext t; simp [compDrift_zero, PiLp.add_apply, PiLp.smul_apply]]
  have hd : HasDerivAt (fun t : ℝ ↦ z 0 * (z 0 - αA) * (1 - z 0) - βA * z 0 * (z 1 + t)) _ 0 :=
    ((hasDerivAt_const (0 : ℝ) _).sub
      (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).const_mul (βA * z 0))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  rw [hd.deriv]; ring

/-- Bottom-left `(1, 0)` Jacobian entry of `compDrift αA αB βA βB ε` at `z`. -/
@[grind =]
theorem jacobianMatrix_compDrift_one_zero (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (compDrift αA αB βA βB ε) z 1 0 = -ε * βB * z 1 := by
  rw [jacobianMatrix_entry_eq_deriv _
    ((contDiff_compDrift αA αB βA βB ε (n := 1)).differentiable one_ne_zero z)]
  rw [show (fun t : ℝ ↦ compDrift αA αB βA βB ε (z + t • EuclideanSpace.single 0 1) 1) =
    fun t : ℝ ↦ ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * (z 0 + t) * z 1) by
    funext t; simp [compDrift_one, PiLp.add_apply, PiLp.smul_apply]]
  have hd : HasDerivAt
      (fun t : ℝ ↦ ε * (z 1 * (z 1 - αB) * (1 - z 1) - βB * (z 0 + t) * z 1)) _ 0 :=
    (((hasDerivAt_const (0 : ℝ) _).sub
      ((((hasDerivAt_id (0 : ℝ)).const_add (z 0)).const_mul βB).mul_const
        (z 1))).const_mul ε).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [hd.deriv]; ring

/-- Bottom-right `(1, 1)` Jacobian entry of `compDrift αA αB βA βB ε` at `z`. -/
@[grind =]
theorem jacobianMatrix_compDrift_one_one (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (compDrift αA αB βA βB ε) z 1 1 =
      ε * (-3 * z 1 ^ 2 + 2 * (1 + αB) * z 1 - αB - βB * z 0) := by
  rw [jacobianMatrix_entry_eq_deriv _
    ((contDiff_compDrift αA αB βA βB ε (n := 1)).differentiable one_ne_zero z)]
  have hfun : (fun t : ℝ ↦ compDrift αA αB βA βB ε (z + t • EuclideanSpace.single 1 1) 1) =
      fun t : ℝ ↦ ε * ((z 1 + t) * (z 1 + t - αB) * (1 - (z 1 + t)) - βB * (z 1 + t) * z 0) := by
    funext t
    have h0 : (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = z 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have h1 : (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = z 1 + t := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    rw [compDrift_one, h0, h1]; ring
  rw [hfun, deriv_const_mul_field, deriv_allee_shift (z 1) (z 0) αB βB]
/-- Explicit divergence formula for `compDrift αA αB βA βB ε`. -/
theorem vecFieldDiv_compDrift (αA αB βA βB ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv (compDrift αA αB βA βB ε) z =
      (-3 * z 0 ^ 2 + 2 * (1 + αA) * z 0 - αA - βA * z 1) +
        ε * (-3 * z 1 ^ 2 + 2 * (1 + αB) * z 1 - αB - βB * z 0) := by
  rw [← trace_jacobianMatrix_eq_vecFieldDiv, Matrix.trace_fin_two,
    jacobianMatrix_compDrift_zero_zero, jacobianMatrix_compDrift_one_one]

/-- Explicit divergence formula for `compPaperDrift ε`. -/
theorem vecFieldDiv_compPaperDrift (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv (compPaperDrift ε) z =
      (-3 * z 0 ^ 2 + (11 / 5) * z 0 - 1 / 10 - (9 / 50) * z 1) +
        ε * (-3 * z 1 ^ 2 + (13 / 5) * z 1 - 3 / 10 - (1 / 10) * z 0) := by
  rw [compPaperDrift_def, vecFieldDiv_compDrift]; ring

/-- Whenever `βA ≠ 0`, `compDrift αA αB βA βB ε` is not a gradient vector field for any `ε : ℝ`. -/
theorem not_isGradientField_compDrift {αA αB βA βB : ℝ} (hβA : βA ≠ 0) (ε : ℝ) :
    ¬ IsGradientField (compDrift αA αB βA βB ε) := by
  refine not_isGradientField_fin_two_of_ne (contDiff_compDrift αA αB βA βB ε (n := 1))
    (x := !₂[1, 0]) ?_
  rw [jacobianMatrix_compDrift_zero_one, jacobianMatrix_compDrift_one_zero]; simp [hβA]

/-- `compPaperDrift ε` is never a gradient vector field for any `ε : ℝ`. -/
theorem not_isGradientField_compPaperDrift (ε : ℝ) : ¬ IsGradientField (compPaperDrift ε) :=
  not_isGradientField_compDrift (by norm_num) ε

end DriftAndCovariance

section QuadrantSemiflow

private theorem compFlow_axis_sign {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} (hL : LipschitzWith L g) (i j : Fin 2) (hij : i ≠ j)
    (haxis : ∀ s : ℝ, g (s • EuclideanSpace.single j 1) i = 0)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (0 ≤ z₀ i → 0 ≤ TauCeti.flowOfLipschitz g hL t z₀ i) ∧
      (0 < z₀ i → 0 < TauCeti.flowOfLipschitz g hL t z₀ i) := by
  let ψ := TauCeti.flowOfLipschitz g hL
  let e_j : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  let gj : ℝ → ℝ := fun u ↦ g (u • e_j) j
  have hLj : LipschitzWith L gj := LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := PiLp.norm_apply_le (g (u₁ • e_j) - g (u₂ • e_j)) j
    have h2 : ‖g (u₁ • e_j) - g (u₂ • e_j)‖ ≤ (L : ℝ) * ‖u₁ • e_j - u₂ • e_j‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul (u₁ • e_j) (u₂ • e_j)
    have h3 : ‖u₁ • e_j - u₂ • e_j‖ = |u₁ - u₂| := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]; simp [e_j]
    exact h1.trans (h2.trans_eq (by rw [h3]))
  have hψ_j (u₀ s : ℝ) : ψ s (u₀ • e_j) = TauCeti.flowOfLipschitz gj hLj s u₀ • e_j := by
    let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ TauCeti.flowOfLipschitz gj hLj r u₀ • e_j
    have hη (r : ℝ) : HasDerivAt η (g (η r)) r := by
      have hd_r := (TauCeti.hasDerivAt_flowOfLipschitz hLj u₀ r).smul_const e_j
      have hgv : g (η r) = gj (TauCeti.flowOfLipschitz gj hLj r u₀) • e_j := by
        ext k; by_cases hk : k = i
        · subst hk; simpa [η, e_j, PiLp.smul_apply, hij] using haxis _
        · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> trivial
          subst hkj; simp [η, gj, e_j, PiLp.smul_apply]
      rwa [← hgv] at hd_r
    have heq := TauCeti.eq_flowOfLipschitz hL hη s
    have hη0 : η 0 = u₀ • e_j := by simp [η]
    rw [hη0] at heq; exact heq.symm
  have hdecomp {w : EuclideanSpace ℝ (Fin 2)} (hw : w i = 0) : w = w j • e_j := by
    ext k; by_cases hk : k = i
    · subst hk; simpa [e_j, PiLp.smul_apply, hij] using hw
    · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> trivial
      subst hkj; simp [e_j, PiLp.smul_apply]
  have hpos (hz : 0 < z₀ i) : 0 < ψ t z₀ i := by
    by_contra hle; push Not at hle
    have hcont : Continuous (fun s : ℝ ↦ ψ s z₀ i) :=
      (PiLp.continuous_apply 2 _ i).comp (ψ.continuous continuous_id continuous_const)
    obtain ⟨s, hs0⟩ : ∃ s, ψ s z₀ i = 0 := by
      rcases le_total 0 t with ht | ht
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht hcont.continuousOn
          ⟨hle, by simpa using hz.le⟩
        exact ⟨s, hs⟩
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hcont.continuousOn
          ⟨hle, by simpa using hz.le⟩
        exact ⟨s, hs⟩
    have hinv : z₀ = ψ (-s) (ψ s z₀) := by rw [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
    rw [hdecomp hs0, hψ_j (ψ s z₀ j) (-s)] at hinv
    have hzi : z₀ i = 0 := by
      simpa [e_j, PiLp.smul_apply, hij] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hinv
    linarith
  refine ⟨fun hz ↦ hz.eq_or_lt.elim (fun h0 ↦ ?_) (fun hgt ↦ (hpos hgt).le), hpos⟩
  rw [hdecomp h0.symm, hψ_j]; simp [e_j, PiLp.smul_apply, hij]

private lemma le_of_deriv_nonpos_above {u u' : ℝ → ℝ} {R T : ℝ} (hT : 0 ≤ T)
    (hu0 : u 0 ≤ R) (hd : ∀ t, HasDerivAt u (u' t) t)
    (hnonpos : ∀ t ∈ Set.Icc 0 T, R ≤ u t → u' t ≤ 0) : u T ≤ R := by
  by_contra hgt; push Not at hgt
  have hdiff : Differentiable ℝ u := fun t ↦ (hd t).differentiableAt
  let S : Set ℝ := Set.Icc 0 T ∩ {t | u t ≤ R}
  have hbdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁S : t₁ ∈ S := (isClosed_Icc.inter
    (isClosed_le hdiff.continuous continuous_const)).csSup_mem ⟨0, ⟨⟨le_rfl, hT⟩, hu0⟩⟩ hbdd
  have hut₁ : u t₁ ≤ R := ht₁S.2
  have ht₁_lt : t₁ < T := ht₁S.1.2.lt_of_ne fun heq ↦ hgt.not_ge (heq ▸ hut₁)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u ht₁_lt hdiff.continuous.continuousOn
    hdiff.differentiableOn
  have hc_gt : R < u c := by
    by_contra hle; push Not at hle
    exact hc.1.not_ge (le_csSup hbdd ⟨⟨ht₁S.1.1.trans hc.1.le, hc.2.le⟩, hle⟩)
  have hpos_slope : 0 < (u T - u t₁) / (T - t₁) := div_pos (by linarith) (sub_pos.mpr ht₁_lt)
  have hc_le : deriv u c ≤ 0 := by
    rw [(hd c).deriv]; exact hnonpos c ⟨ht₁S.1.1.trans hc.1.le, hc.2.le⟩ hc_gt.le
  rw [hslope] at hc_le; linarith

private theorem exists_flow_orbit_compPaperDrift {ε : ℝ} (hε : 0 < ε)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ compNonnegQuadrant) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsForwardOrbit (compPaperDrift ε) z₀ γ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ compNonnegQuadrant) ∧
        (z₀ ∈ compPosQuadrant → ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ compPosQuadrant) := by
  let R : ℝ := max 2 (max (z₀ 0) (z₀ 1))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hz0R : z₀ 0 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hz1R : z₀ 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨2 * R + 1, 2 * R + 2, by positivity, by linarith⟩
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ χ z • compPaperDrift ε z
  obtain ⟨L, hL⟩ :=
    (χ.contDiff.smul (contDiff_compPaperDrift ε (n := 1))).lipschitzWith_of_hasCompactSupport
      χ.hasCompactSupport.smul_right one_ne_zero
  let ψ := TauCeti.flowOfLipschitz g hL
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ψ t z₀
  have hs0 (t : ℝ) := compFlow_axis_sign hL 0 1 (by decide)
    (fun s ↦ by dsimp [g]; simp [compPaperDrift_zero, PiLp.smul_apply]) z₀ t
  have hs1 (t : ℝ) := compFlow_axis_sign hL 1 0 (by decide)
    (fun s ↦ by dsimp [g]; simp [compPaperDrift_one, PiLp.smul_apply]) z₀ t
  have hnn (t : ℝ) : γ t ∈ compNonnegQuadrant := ⟨(hs0 t).1 hz₀.1, (hs1 t).1 hz₀.2⟩
  have hpos (hzp : z₀ ∈ compPosQuadrant) (t : ℝ) : γ t ∈ compPosQuadrant :=
    ⟨(hs0 t).2 hzp.1, (hs1 t).2 hzp.2⟩
  have hγderiv (t : ℝ) : HasDerivAt γ (g (γ t)) t := TauCeti.hasDerivAt_flowOfLipschitz hL z₀ t
  have hle0 (T : ℝ) (hT : 0 ≤ T) : γ T 0 ≤ R := by
    refine le_of_deriv_nonpos_above (u := fun t ↦ γ t 0) (u' := fun t ↦ g (γ t) 0) hT
      (by simpa [γ] using hz0R) (fun t ↦ hasDerivAt_coord (hγderiv t) 0) fun t _ htR ↦ ?_
    have hx : 2 ≤ γ t 0 := hR2.trans htR; have hy : 0 ≤ γ t 1 := (hnn t).2
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith : 0 ≤ γ t 0) (by linarith : 0 ≤ γ t 0 - 1 / 10))
      (by linarith : 1 - γ t 0 ≤ 0)
    simpa [g, PiLp.smul_apply, compPaperDrift_zero] using mul_nonpos_of_nonneg_of_nonpos χ.nonneg
      (by linarith [show 0 ≤ (9 / 50 : ℝ) * γ t 0 * γ t 1 by positivity])
  have hle1 (T : ℝ) (hT : 0 ≤ T) : γ T 1 ≤ R := by
    refine le_of_deriv_nonpos_above (u := fun t ↦ γ t 1) (u' := fun t ↦ g (γ t) 1) hT
      (by simpa [γ] using hz1R) (fun t ↦ hasDerivAt_coord (hγderiv t) 1) fun t _ htR ↦ ?_
    have hy : 2 ≤ γ t 1 := hR2.trans htR; have hx : 0 ≤ γ t 0 := (hnn t).1
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith : 0 ≤ γ t 1) (by linarith : 0 ≤ γ t 1 - 3 / 10))
      (by linarith : 1 - γ t 1 ≤ 0)
    have h2 : 0 ≤ (1 / 10 : ℝ) * γ t 0 * γ t 1 := by positivity
    simpa [g, PiLp.smul_apply, compPaperDrift_one] using mul_nonpos_of_nonneg_of_nonpos χ.nonneg
      (mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith))
  have hg_eq (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : g (γ t) = compPaperDrift ε (γ t) := by
    have hball : γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [(hnn t).1, hle0 t ht, (hnn t).2, hle1 t ht, hR2]⟩
    simp [g, χ.one_of_mem_closedBall hball]
  refine ⟨γ, (isForwardOrbit_iff (compPaperDrift ε) z₀ γ).mpr
    ⟨Flow.map_zero_apply _ z₀, (ψ.continuous continuous_id continuous_const).continuousOn,
      fun t ht ↦ ?_⟩,
    fun t _ ↦ hnn t, fun hzp t _ ↦ hpos hzp t⟩
  rw [← hg_eq t ht]; exact (hγderiv t).hasDerivWithinAt

/-- Global forward existence and non-negative quadrant invariance for `compPaperDrift ε`
(`ε > 0`). -/
theorem exists_isForwardOrbit_compPaperDrift {ε : ℝ} (hε : 0 < ε)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ compNonnegQuadrant) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsForwardOrbit (compPaperDrift ε) z₀ γ ∧
        ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ compNonnegQuadrant := by
  obtain ⟨γ, hγ, hnn, _⟩ := exists_flow_orbit_compPaperDrift hε hz₀; exact ⟨γ, hγ, hnn⟩
/-- Forward uniqueness on `[0, ∞)` of trajectories of `compPaperDrift ε` from any initial state. -/
theorem eqOn_Ici_of_isForwardOrbit_compPaperDrift (ε : ℝ) {z₀ : EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : IsForwardOrbit (compPaperDrift ε) z₀ γ₁)
    (hγ₂ : IsForwardOrbit (compPaperDrift ε) z₀ γ₂) : Set.EqOn γ₁ γ₂ (Set.Ici 0) :=
  eqOn_Ici_of_isForwardOrbit (contDiff_compPaperDrift ε (n := 1)).locallyLipschitz hγ₁ hγ₂
/-- Every forward orbit of `compPaperDrift ε` (`ε > 0`) starting in `compNonnegQuadrant` remains in
`compNonnegQuadrant` for all `t ≥ 0`. -/
theorem mem_compNonnegQuadrant_of_isForwardOrbit_compPaperDrift {ε : ℝ} (hε : 0 < ε)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ compNonnegQuadrant)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsForwardOrbit (compPaperDrift ε) z₀ γ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) : γ t ∈ compNonnegQuadrant := by
  obtain ⟨η, hη, hnn, _⟩ := exists_flow_orbit_compPaperDrift hε hz₀
  rw [eqOn_Ici_of_isForwardOrbit_compPaperDrift ε hγ hη ht]; exact hnn t ht
/-- Every forward orbit of `compPaperDrift ε` (`ε > 0`) starting in `compPosQuadrant` remains in
`compPosQuadrant` for all `t ≥ 0`. -/
theorem mem_compPosQuadrant_of_isForwardOrbit_compPaperDrift {ε : ℝ} (hε : 0 < ε)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ compPosQuadrant)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsForwardOrbit (compPaperDrift ε) z₀ γ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) : γ t ∈ compPosQuadrant := by
  obtain ⟨η, hη, _, hpos⟩ :=
    exists_flow_orbit_compPaperDrift hε (compPosQuadrant_subset_compNonnegQuadrant hz₀)
  rw [eqOn_Ici_of_isForwardOrbit_compPaperDrift ε hγ hη ht]; exact hpos hz₀ t ht
end QuadrantSemiflow

/-! ### 2. Exact Nine-Equilibrium Classification in the Non-Negative Quadrant -/

section NineEquilibria

/-- Full-extinction boundary equilibrium `x_E = (0, 0)`. -/
noncomputable def compExtinctionEq : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
/-- Single-species-A survival boundary equilibrium `x_A = (1, 0)`. -/
noncomputable def compSpeciesAEq : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
/-- Single-species-B survival boundary equilibrium `x_B = (0, 1)`. -/
noncomputable def compSpeciesBEq : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
/-- Allee-threshold saddle `(1 / 10, 0)` on the species-A axis. -/
noncomputable def compAxisASaddle : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 0]
/-- Allee-threshold saddle `(0, 3 / 10)` on the species-B axis. -/
noncomputable def compAxisBSaddle : EuclideanSpace ℝ (Fin 2) := !₂[0, 3 / 10]

theorem compExtinctionEq_def : compExtinctionEq = !₂[(0 : ℝ), 0] := by rfl
theorem compSpeciesAEq_def : compSpeciesAEq = !₂[(1 : ℝ), 0] := by rfl
theorem compSpeciesBEq_def : compSpeciesBEq = !₂[(0 : ℝ), 1] := by rfl
theorem compAxisASaddle_def : compAxisASaddle = !₂[(1 / 10 : ℝ), 0] := by rfl
theorem compAxisBSaddle_def : compAxisBSaddle = !₂[(0 : ℝ), 3 / 10] := by rfl

@[simp, grind =] theorem compExtinctionEq_zero : compExtinctionEq 0 = 0 := by rfl
@[simp, grind =] theorem compExtinctionEq_one : compExtinctionEq 1 = 0 := by rfl
@[simp, grind =] theorem compSpeciesAEq_zero : compSpeciesAEq 0 = 1 := by rfl
@[simp, grind =] theorem compSpeciesAEq_one : compSpeciesAEq 1 = 0 := by rfl
@[simp, grind =] theorem compSpeciesBEq_zero : compSpeciesBEq 0 = 0 := by rfl
@[simp, grind =] theorem compSpeciesBEq_one : compSpeciesBEq 1 = 1 := by rfl
@[simp, grind =] theorem compAxisASaddle_zero : compAxisASaddle 0 = 1 / 10 := by rfl
@[simp, grind =] theorem compAxisASaddle_one : compAxisASaddle 1 = 0 := by rfl
@[simp, grind =] theorem compAxisBSaddle_zero : compAxisBSaddle 0 = 0 := by rfl
@[simp, grind =] theorem compAxisBSaddle_one : compAxisBSaddle 1 = 3 / 10 := by rfl

@[simp] theorem compPaperDrift_compExtinctionEq (ε : ℝ) : compPaperDrift ε compExtinctionEq = 0 :=
  ext_fin_two (by norm_num [compPaperDrift_zero]) (by norm_num [compPaperDrift_one])
@[simp] theorem compPaperDrift_compSpeciesAEq (ε : ℝ) : compPaperDrift ε compSpeciesAEq = 0 :=
  ext_fin_two (by norm_num [compPaperDrift_zero]) (by norm_num [compPaperDrift_one])
@[simp] theorem compPaperDrift_compSpeciesBEq (ε : ℝ) : compPaperDrift ε compSpeciesBEq = 0 :=
  ext_fin_two (by norm_num [compPaperDrift_zero]) (by norm_num [compPaperDrift_one])
@[simp] theorem compPaperDrift_compAxisASaddle (ε : ℝ) : compPaperDrift ε compAxisASaddle = 0 :=
  ext_fin_two (by norm_num [compPaperDrift_zero]) (by norm_num [compPaperDrift_one])
@[simp] theorem compPaperDrift_compAxisBSaddle (ε : ℝ) : compPaperDrift ε compAxisBSaddle = 0 :=
  ext_fin_two (by norm_num [compPaperDrift_zero]) (by norm_num [compPaperDrift_one])

private lemma trace_det_compPaperDrift (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix (compPaperDrift ε) z).trace =
      (-3 * z 0 ^ 2 + (11 / 5) * z 0 - 1 / 10 - (9 / 50) * z 1) +
        ε * (-3 * z 1 ^ 2 + (13 / 5) * z 1 - 3 / 10 - (1 / 10) * z 0) ∧
    (jacobianMatrix (compPaperDrift ε) z).det =
      (-3 * z 0 ^ 2 + (11 / 5) * z 0 - 1 / 10 - (9 / 50) * z 1) *
        (ε * (-3 * z 1 ^ 2 + (13 / 5) * z 1 - 3 / 10 - (1 / 10) * z 0)) -
      (-(9 / 50) * z 0) * (-ε * (1 / 10) * z 1) :=
  ⟨by rw [Matrix.trace_fin_two, compPaperDrift_def, jacobianMatrix_compDrift_zero_zero,
        jacobianMatrix_compDrift_one_one]; ring,
    by rw [Matrix.det_fin_two, compPaperDrift_def, jacobianMatrix_compDrift_zero_zero,
        jacobianMatrix_compDrift_zero_one, jacobianMatrix_compDrift_one_zero,
        jacobianMatrix_compDrift_one_one]; ring⟩

/-- Linear stability of `compExtinctionEq` for `ε > 0` (`trace < 0`, `0 < det`, and non-negative
discriminant `(-1/10 + (3/10) ε)²`, strictly positive when `ε ≠ 1 / 3`). -/
theorem stability_compExtinctionEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compExtinctionEq).trace < 0 ∧
      0 < (jacobianMatrix (compPaperDrift ε) compExtinctionEq).det ∧
      planarDiscriminant (jacobianMatrix (compPaperDrift ε) compExtinctionEq) =
        (-1 / 10 + (3 / 10) * ε) ^ 2 := by
  obtain ⟨htr, hdet⟩ := trace_det_compPaperDrift ε compExtinctionEq
  simp only [compExtinctionEq_zero, compExtinctionEq_one] at htr hdet
  exact ⟨by linarith, by rw [hdet]; linarith, by rw [planarDiscriminant_apply, htr, hdet]; ring⟩
/-- Linear stability of the species-A survival equilibrium `compSpeciesAEq` for `ε > 0`. -/
theorem stability_compSpeciesAEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compSpeciesAEq).trace < 0 ∧
      0 < (jacobianMatrix (compPaperDrift ε) compSpeciesAEq).det ∧
      planarDiscriminant (jacobianMatrix (compPaperDrift ε) compSpeciesAEq) =
        (-9 / 10 + (2 / 5) * ε) ^ 2 := by
  obtain ⟨htr, hdet⟩ := trace_det_compPaperDrift ε compSpeciesAEq
  simp only [compSpeciesAEq_zero, compSpeciesAEq_one] at htr hdet
  exact ⟨by linarith, by rw [hdet]; linarith, by rw [planarDiscriminant_apply, htr, hdet]; ring⟩
/-- Linear stability of the species-B survival equilibrium `compSpeciesBEq` for `ε > 0`. -/
theorem stability_compSpeciesBEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compSpeciesBEq).trace < 0 ∧
      0 < (jacobianMatrix (compPaperDrift ε) compSpeciesBEq).det ∧
      planarDiscriminant (jacobianMatrix (compPaperDrift ε) compSpeciesBEq) =
        (-7 / 25 + (7 / 10) * ε) ^ 2 := by
  obtain ⟨htr, hdet⟩ := trace_det_compPaperDrift ε compSpeciesBEq
  simp only [compSpeciesBEq_zero, compSpeciesBEq_one] at htr hdet
  exact ⟨by linarith, by rw [hdet]; linarith, by rw [planarDiscriminant_apply, htr, hdet]; ring⟩
/-- `compAxisASaddle` is a hyperbolic saddle (`det < 0`) for every `ε > 0`. -/
theorem det_jacobianMatrix_compAxisASaddle_neg {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compAxisASaddle).det < 0 := by
  rw [(trace_det_compPaperDrift ε compAxisASaddle).2]; simp; linarith
/-- `compAxisBSaddle` is a hyperbolic saddle (`det < 0`) for every `ε > 0`. -/
theorem det_jacobianMatrix_compAxisBSaddle_neg {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compAxisBSaddle).det < 0 := by
  rw [(trace_det_compPaperDrift ε compAxisBSaddle).2]; simp; linarith

/-- Nullcline parameterization `x(y) = 10 (y - 3 / 10) (1 - y)` for interior equilibria. -/
noncomputable def compXOfY (y : ℝ) : ℝ := 10 * (y - 3 / 10) * (1 - y)
theorem compXOfY_def : compXOfY = fun y : ℝ ↦ 10 * (y - 3 / 10) * (1 - y) := by rfl
@[simp, grind =] theorem compXOfY_apply (y : ℝ) : compXOfY y = 10 * (y - 3 / 10) * (1 - y) := by rfl

/-- Degree-4 univariate polynomial `P(y) = y - (50 / 9) (x(y) - 1 / 10) (1 - x(y))` whose real
roots parameterize all interior equilibria of `compPaperDrift ε` (`ε > 0`). -/
noncomputable def compInteriorPoly : Polynomial ℝ :=
  Polynomial.X - Polynomial.C (50 / 9) *
    (Polynomial.C 10 * (Polynomial.X - Polynomial.C (3 / 10)) *
      (Polynomial.C 1 - Polynomial.X) - Polynomial.C (1 / 10)) *
    (Polynomial.C 1 - Polynomial.C 10 * (Polynomial.X - Polynomial.C (3 / 10)) *
      (Polynomial.C 1 - Polynomial.X))

theorem compInteriorPoly_def : compInteriorPoly =
    Polynomial.X - Polynomial.C (50 / 9) *
      (Polynomial.C 10 * (Polynomial.X - Polynomial.C (3 / 10)) *
        (Polynomial.C 1 - Polynomial.X) - Polynomial.C (1 / 10)) *
      (Polynomial.C 1 - Polynomial.C 10 * (Polynomial.X - Polynomial.C (3 / 10)) *
        (Polynomial.C 1 - Polynomial.X)) := by rfl

/-- Pointwise evaluation formula for `compInteriorPoly`. -/
@[simp, grind =] theorem eval_compInteriorPoly (y : ℝ) :
    Polynomial.eval y compInteriorPoly =
      y - (50 / 9) * (compXOfY y - 1 / 10) * (1 - compXOfY y) := by
  simp [compInteriorPoly, compXOfY]

private lemma compInteriorPoly_eq_expanded : compInteriorPoly =
    Polynomial.C (5000 / 9) * Polynomial.X ^ 4 - Polynomial.C (13000 / 9) * Polynomial.X ^ 3 +
      Polynomial.C (4000 / 3) * Polynomial.X ^ 2 - Polynomial.C (4606 / 9) * Polynomial.X +
      Polynomial.C (620 / 9) := by
  apply Polynomial.funext; intro y; rw [eval_compInteriorPoly, compXOfY_apply]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- `compInteriorPoly` has exact degree `4`. -/
@[simp] theorem natDegree_compInteriorPoly : compInteriorPoly.natDegree = 4 := by
  rw [compInteriorPoly_eq_expanded]; compute_degree!

/-- `compInteriorPoly` is a nonzero polynomial. -/
theorem compInteriorPoly_ne_zero : compInteriorPoly ≠ 0 := by
  intro h; have hd := natDegree_compInteriorPoly; simp [h] at hd

/-- Characterization of interior equilibria of `compPaperDrift ε` (`ε > 0`) in `compPosQuadrant`. -/
theorem compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) :
    compPaperDrift ε z = 0 ↔
      z 0 = compXOfY (z 1) ∧ Polynomial.eval (z 1) compInteriorPoly = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx_eq, hy_eq⟩ ↦ ?_⟩
  · have hb0 : compPaperDrift ε z 0 = 0 := by rw [h0]; rfl
    have hb1 : compPaperDrift ε z 1 = 0 := by rw [h0]; rfl
    rw [compPaperDrift_zero] at hb0; rw [compPaperDrift_one] at hb1
    have h1 : (z 1 - 3 / 10) * (1 - z 1) - (1 / 10) * z 0 = 0 :=
      (mul_eq_zero.mp (by linarith : (ε * z 1) * ((z 1 - 3 / 10) * (1 - z 1) - (1 / 10) * z 0) =
        0)).resolve_left (mul_ne_zero hε.ne' hz.2.ne')
    have hx_eq : z 0 = compXOfY (z 1) := by rw [compXOfY_apply]; linarith
    have h2 : (z 0 - 1 / 10) * (1 - z 0) - (9 / 50) * z 1 = 0 :=
      (mul_eq_zero.mp (by linarith : z 0 * ((z 0 - 1 / 10) * (1 - z 0) - (9 / 50) * z 1) =
        0)).resolve_left hz.1.ne'
    exact ⟨hx_eq, by rw [eval_compInteriorPoly, ← hx_eq]; linarith⟩
  · rw [eval_compInteriorPoly] at hy_eq
    have hlin : (compXOfY (z 1) - 1 / 10) * (1 - compXOfY (z 1)) = (9 / 50) * z 1 := by linarith
    refine ext_fin_two ?_ ?_
    · rw [compPaperDrift_zero, hx_eq]
      change compXOfY (z 1) * (compXOfY (z 1) - 1 / 10) * (1 - compXOfY (z 1)) -
        (9 / 50) * compXOfY (z 1) * z 1 = 0
      calc compXOfY (z 1) * (compXOfY (z 1) - 1 / 10) * (1 - compXOfY (z 1)) -
            (9 / 50) * compXOfY (z 1) * z 1
          = compXOfY (z 1) * ((compXOfY (z 1) - 1 / 10) * (1 - compXOfY (z 1))) -
              (9 / 50) * compXOfY (z 1) * z 1 := by ring
        _ = 0 := by rw [hlin]; ring
    · rw [compPaperDrift_one, hx_eq, compXOfY_apply]; change _ = (0 : ℝ); ring

/-- Exact algebraic simplifications for `jacobianMatrix (compPaperDrift ε) z` at any interior
equilibrium `z ∈ compPosQuadrant`. -/
theorem jacobianMatrix_compPaperDrift_of_interior_eq {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) (heq : compPaperDrift ε z = 0) :
    jacobianMatrix (compPaperDrift ε) z 0 0 = z 0 * (11 / 10 - 2 * z 0) ∧
      jacobianMatrix (compPaperDrift ε) z 1 1 = ε * z 1 * (13 / 10 - 2 * z 1) ∧
      (jacobianMatrix (compPaperDrift ε) z).det =
        ε * z 0 * z 1 * ((11 / 10 - 2 * z 0) * (13 / 10 - 2 * z 1) - 9 / 500) ∧
      planarDiscriminant (jacobianMatrix (compPaperDrift ε) z) =
        (jacobianMatrix (compPaperDrift ε) z 0 0 -
          jacobianMatrix (compPaperDrift ε) z 1 1) ^ 2 + (18 / 250) * ε * z 0 * z 1 ∧
      0 < planarDiscriminant (jacobianMatrix (compPaperDrift ε) z) := by
  obtain ⟨hx_eq, hy_eq⟩ := (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε hz).mp heq
  rw [eval_compInteriorPoly, ← hx_eq] at hy_eq; rw [compXOfY_apply] at hx_eq
  have hj00 : jacobianMatrix (compPaperDrift ε) z 0 0 = z 0 * (11 / 10 - 2 * z 0) := by
    rw [compPaperDrift_def, jacobianMatrix_compDrift_zero_zero]; linarith
  have hj11 : jacobianMatrix (compPaperDrift ε) z 1 1 = ε * z 1 * (13 / 10 - 2 * z 1) := by
    rw [compPaperDrift_def, jacobianMatrix_compDrift_one_one]; nlinarith
  have hj01 := jacobianMatrix_compDrift_zero_one (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε z
  have hj10 := jacobianMatrix_compDrift_one_zero (1 / 10) (3 / 10) (9 / 50) (1 / 10) ε z
  rw [← compPaperDrift_def] at hj01 hj10
  have hdet : (jacobianMatrix (compPaperDrift ε) z).det =
      ε * z 0 * z 1 * ((11 / 10 - 2 * z 0) * (13 / 10 - 2 * z 1) - 9 / 500) := by
    rw [Matrix.det_fin_two, hj00, hj01, hj10, hj11]; ring
  have hdisc : planarDiscriminant (jacobianMatrix (compPaperDrift ε) z) =
      (jacobianMatrix (compPaperDrift ε) z 0 0 -
        jacobianMatrix (compPaperDrift ε) z 1 1) ^ 2 + (18 / 250) * ε * z 0 * z 1 := by
    rw [planarDiscriminant_apply, Matrix.trace_fin_two, Matrix.det_fin_two, hj01, hj10]; ring
  refine ⟨hj00, hj11, hdet, hdisc, ?_⟩
  rw [hdisc]
  have h1 : 0 < (18 / 250 : ℝ) * ε * z 0 * z 1 := by have := hz.1; have := hz.2; positivity
  nlinarith [sq_nonneg (jacobianMatrix (compPaperDrift ε) z 0 0 -
    jacobianMatrix (compPaperDrift ε) z 1 1)]

private lemma continuous_eval_compInteriorPoly :
    Continuous (fun y : ℝ ↦ Polynomial.eval y compInteriorPoly) := by
  have heq : (fun y : ℝ ↦ Polynomial.eval y compInteriorPoly) =
      fun y ↦ y - (50 / 9) * (10 * (y - 3 / 10) * (1 - y) - 1 / 10) *
        (1 - 10 * (y - 3 / 10) * (1 - y)) := funext fun y ↦ by simp [eval_compInteriorPoly]
  rw [heq]; fun_prop

private lemma exists_root_I1 :
    ∃ y ∈ Set.Ioo (13 / 40 : ℝ) (163 / 500), Polynomial.eval y compInteriorPoly = 0 :=
  intermediate_value_Ioo' (by norm_num) continuous_eval_compInteriorPoly.continuousOn
    ⟨by norm_num [eval_compInteriorPoly, compXOfY_apply],
      by norm_num [eval_compInteriorPoly, compXOfY_apply]⟩
private lemma exists_root_I2 :
    ∃ y ∈ Set.Ioo (117 / 250 : ℝ) (469 / 1000), Polynomial.eval y compInteriorPoly = 0 :=
  intermediate_value_Ioo (by norm_num) continuous_eval_compInteriorPoly.continuousOn
    ⟨by norm_num [eval_compInteriorPoly, compXOfY_apply],
      by norm_num [eval_compInteriorPoly, compXOfY_apply]⟩
private lemma exists_root_I3 :
    ∃ y ∈ Set.Ioo (108 / 125 : ℝ) (173 / 200), Polynomial.eval y compInteriorPoly = 0 :=
  intermediate_value_Ioo' (by norm_num) continuous_eval_compInteriorPoly.continuousOn
    ⟨by norm_num [eval_compInteriorPoly, compXOfY_apply],
      by norm_num [eval_compInteriorPoly, compXOfY_apply]⟩
private lemma exists_root_I4 :
    ∃ y ∈ Set.Ioo (471 / 500 : ℝ) (943 / 1000), Polynomial.eval y compInteriorPoly = 0 :=
  intermediate_value_Ioo (by norm_num) continuous_eval_compInteriorPoly.continuousOn
    ⟨by norm_num [eval_compInteriorPoly, compXOfY_apply],
      by norm_num [eval_compInteriorPoly, compXOfY_apply]⟩

/-- Interior repeller equilibrium in `(0, ∞)²` with `y ∈ (13 / 40, 163 / 500)`. -/
noncomputable def compRepellerEq : EuclideanSpace ℝ (Fin 2) :=
  !₂[compXOfY exists_root_I1.choose, exists_root_I1.choose]
/-- Interior saddle equilibrium on the `AB → A` basin boundary (`y ∈ (117 / 250, 469 / 1000)`). -/
noncomputable def compSaddleToA : EuclideanSpace ℝ (Fin 2) :=
  !₂[compXOfY exists_root_I2.choose, exists_root_I2.choose]
/-- Coexistence stable node equilibrium `x_{AB}` (`y ∈ (108 / 125, 173 / 200)`). -/
noncomputable def compCoexistenceEq : EuclideanSpace ℝ (Fin 2) :=
  !₂[compXOfY exists_root_I3.choose, exists_root_I3.choose]
/-- Interior saddle equilibrium on the `AB → B` basin boundary (`y ∈ (471 / 500, 943 / 1000)`). -/
noncomputable def compSaddleToB : EuclideanSpace ℝ (Fin 2) :=
  !₂[compXOfY exists_root_I4.choose, exists_root_I4.choose]

private lemma compXOfY_strictMono_Ioo {a b x₀ x₁ y : ℝ} (hy : y ∈ Set.Ioo a b) (hb : b ≤ 13 / 20)
    (ha : compXOfY a = x₀) (hb' : compXOfY b = x₁) : compXOfY y ∈ Set.Ioo x₀ x₁ := by
  have h1 : compXOfY y - compXOfY a = 10 * (y - a) * (13 / 10 - y - a) := by
    simp only [compXOfY_apply]; ring
  have h2 : compXOfY b - compXOfY y = 10 * (b - y) * (13 / 10 - b - y) := by
    simp only [compXOfY_apply]; ring
  have hp1 : 0 < 10 * (y - a) * (13 / 10 - y - a) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy.1)) (by linarith [hy.1, hy.2, hb])
  have hp2 : 0 < 10 * (b - y) * (13 / 10 - b - y) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy.2)) (by linarith [hy.1, hy.2, hb])
  rw [← ha, ← hb']; exact ⟨by linarith, by linarith⟩

private lemma compXOfY_strictAnti_Ioo {a b x₀ x₁ y : ℝ} (hy : y ∈ Set.Ioo a b) (ha : 13 / 20 ≤ a)
    (hb' : compXOfY b = x₀) (ha' : compXOfY a = x₁) : compXOfY y ∈ Set.Ioo x₀ x₁ := by
  have h1 : compXOfY y - compXOfY b = 10 * (b - y) * (y + b - 13 / 10) := by
    simp only [compXOfY_apply]; ring
  have h2 : compXOfY a - compXOfY y = 10 * (y - a) * (y + a - 13 / 10) := by
    simp only [compXOfY_apply]; ring
  have hp1 : 0 < 10 * (b - y) * (y + b - 13 / 10) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy.2)) (by linarith [hy.1, hy.2, ha])
  have hp2 : 0 < 10 * (y - a) * (y + a - 13 / 10) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy.1)) (by linarith [hy.1, hy.2, ha])
  rw [← hb', ← ha']; exact ⟨by linarith, by linarith⟩

/-- Exact enclosing bracket and root specification for `compRepellerEq`. -/
theorem compRepellerEq_spec : compRepellerEq 0 = compXOfY (compRepellerEq 1) ∧
    compRepellerEq 1 ∈ Set.Ioo (13 / 40 : ℝ) (163 / 500) ∧
    compRepellerEq 0 ∈ Set.Ioo (27 / 160 : ℝ) (4381 / 25000) ∧
    Polynomial.eval (compRepellerEq 1) compInteriorPoly = 0 :=
  let ⟨hy, hroot⟩ := exists_root_I1.choose_spec
  ⟨rfl, hy, compXOfY_strictMono_Ioo hy (by norm_num)
    (by norm_num [compXOfY_apply]) (by norm_num [compXOfY_apply]), hroot⟩
/-- Exact enclosing bracket and root specification for `compSaddleToA`. -/
theorem compSaddleToA_spec : compSaddleToA 0 = compXOfY (compSaddleToA 1) ∧
    compSaddleToA 1 ∈ Set.Ioo (117 / 250 : ℝ) (469 / 1000) ∧
    compSaddleToA 0 ∈ Set.Ioo (2793 / 3125 : ℝ) (89739 / 100000) ∧
    Polynomial.eval (compSaddleToA 1) compInteriorPoly = 0 :=
  let ⟨hy, hroot⟩ := exists_root_I2.choose_spec
  ⟨rfl, hy, compXOfY_strictMono_Ioo hy (by norm_num)
    (by norm_num [compXOfY_apply]) (by norm_num [compXOfY_apply]), hroot⟩
/-- Exact enclosing bracket and root specification for `compCoexistenceEq`. -/
theorem compCoexistenceEq_spec : compCoexistenceEq 0 = compXOfY (compCoexistenceEq 1) ∧
    compCoexistenceEq 1 ∈ Set.Ioo (108 / 125 : ℝ) (173 / 200) ∧
    compCoexistenceEq 0 ∈ Set.Ioo (3051 / 4000 : ℝ) (2397 / 3125) ∧
    Polynomial.eval (compCoexistenceEq 1) compInteriorPoly = 0 :=
  let ⟨hy, hroot⟩ := exists_root_I3.choose_spec
  ⟨rfl, hy, compXOfY_strictAnti_Ioo hy (by norm_num)
    (by norm_num [compXOfY_apply]) (by norm_num [compXOfY_apply]), hroot⟩
/-- Exact enclosing bracket and root specification for `compSaddleToB`. -/
theorem compSaddleToB_spec : compSaddleToB 0 = compXOfY (compSaddleToB 1) ∧
    compSaddleToB 1 ∈ Set.Ioo (471 / 500 : ℝ) (943 / 1000) ∧
    compSaddleToB 0 ∈ Set.Ioo (36651 / 100000 : ℝ) (9309 / 25000) ∧
    Polynomial.eval (compSaddleToB 1) compInteriorPoly = 0 :=
  let ⟨hy, hroot⟩ := exists_root_I4.choose_spec
  ⟨rfl, hy, compXOfY_strictAnti_Ioo hy (by norm_num)
    (by norm_num [compXOfY_apply]) (by norm_num [compXOfY_apply]), hroot⟩
/-- The interior repeller `compRepellerEq` lies in `compPosQuadrant`. -/
theorem compRepellerEq_mem_compPosQuadrant : compRepellerEq ∈ compPosQuadrant :=
  ⟨by linarith [compRepellerEq_spec.2.2.1.1], by linarith [compRepellerEq_spec.2.1.1]⟩
/-- The interior saddle `compSaddleToA` lies in `compPosQuadrant`. -/
theorem compSaddleToA_mem_compPosQuadrant : compSaddleToA ∈ compPosQuadrant :=
  ⟨by linarith [compSaddleToA_spec.2.2.1.1], by linarith [compSaddleToA_spec.2.1.1]⟩
/-- The coexistence equilibrium `compCoexistenceEq` lies in `compPosQuadrant`. -/
theorem compCoexistenceEq_mem_compPosQuadrant : compCoexistenceEq ∈ compPosQuadrant :=
  ⟨by linarith [compCoexistenceEq_spec.2.2.1.1], by linarith [compCoexistenceEq_spec.2.1.1]⟩
/-- The interior saddle `compSaddleToB` lies in `compPosQuadrant`. -/
theorem compSaddleToB_mem_compPosQuadrant : compSaddleToB ∈ compPosQuadrant :=
  ⟨by linarith [compSaddleToB_spec.2.2.1.1], by linarith [compSaddleToB_spec.2.1.1]⟩
@[simp] theorem compPaperDrift_compRepellerEq {ε : ℝ} (hε : 0 < ε) :
    compPaperDrift ε compRepellerEq = 0 :=
  (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε compRepellerEq_mem_compPosQuadrant).mpr
    ⟨compRepellerEq_spec.1, compRepellerEq_spec.2.2.2⟩
@[simp] theorem compPaperDrift_compSaddleToA {ε : ℝ} (hε : 0 < ε) :
    compPaperDrift ε compSaddleToA = 0 :=
  (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε compSaddleToA_mem_compPosQuadrant).mpr
    ⟨compSaddleToA_spec.1, compSaddleToA_spec.2.2.2⟩
@[simp] theorem compPaperDrift_compCoexistenceEq {ε : ℝ} (hε : 0 < ε) :
    compPaperDrift ε compCoexistenceEq = 0 :=
  (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε compCoexistenceEq_mem_compPosQuadrant).mpr
    ⟨compCoexistenceEq_spec.1, compCoexistenceEq_spec.2.2.2⟩
@[simp] theorem compPaperDrift_compSaddleToB {ε : ℝ} (hε : 0 < ε) :
    compPaperDrift ε compSaddleToB = 0 :=
  (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε compSaddleToB_mem_compPosQuadrant).mpr
    ⟨compSaddleToB_spec.1, compSaddleToB_spec.2.2.2⟩

/-- Unconditional linear instability (`0 < trace`, `0 < det`, `0 < planarDiscriminant`) of the
interior repeller `compRepellerEq` for every `ε > 0`. -/
theorem stability_compRepellerEq {ε : ℝ} (hε : 0 < ε) :
    0 < (jacobianMatrix (compPaperDrift ε) compRepellerEq).trace ∧
      0 < (jacobianMatrix (compPaperDrift ε) compRepellerEq).det ∧
      0 < planarDiscriminant (jacobianMatrix (compPaperDrift ε) compRepellerEq) := by
  obtain ⟨_, hy, hx, _⟩ := compRepellerEq_spec
  obtain ⟨hj00, hj11, hdet, _, hdisc⟩ := jacobianMatrix_compPaperDrift_of_interior_eq hε
    compRepellerEq_mem_compPosQuadrant (compPaperDrift_compRepellerEq hε)
  have hp1 : 0 < compRepellerEq 0 * (11 / 10 - 2 * compRepellerEq 0) :=
    mul_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hp2 : 0 < ε * compRepellerEq 1 * (13 / 10 - 2 * compRepellerEq 1) :=
    mul_pos (mul_pos hε (by linarith [hy.1])) (by linarith [hy.2])
  refine ⟨by rw [Matrix.trace_fin_two, hj00, hj11]; linarith, ?_, hdisc⟩
  rw [hdet]
  exact mul_pos (mul_pos (mul_pos hε (by linarith [hx.1])) (by linarith [hy.1]))
    (by nlinarith [hx.2, hy.2])

/-- `compSaddleToA` is a hyperbolic saddle (`det < 0`) for every `ε > 0`. -/
theorem det_jacobianMatrix_compSaddleToA_neg {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compSaddleToA).det < 0 := by
  obtain ⟨_, hy, hx, _⟩ := compSaddleToA_spec
  rw [(jacobianMatrix_compPaperDrift_of_interior_eq hε compSaddleToA_mem_compPosQuadrant
    (compPaperDrift_compSaddleToA hε)).2.2.1]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos hε (by linarith [hx.1])) (by linarith [hy.1])) (by nlinarith [hx.1, hy.2])

/-- Unconditional linear stability (`trace < 0`, `0 < det`, `0 < planarDiscriminant`) of the
coexistence equilibrium `compCoexistenceEq` (`x_{AB}`) for every `ε > 0`. -/
theorem stability_compCoexistenceEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compCoexistenceEq).trace < 0 ∧
      0 < (jacobianMatrix (compPaperDrift ε) compCoexistenceEq).det ∧
      0 < planarDiscriminant (jacobianMatrix (compPaperDrift ε) compCoexistenceEq) := by
  obtain ⟨_, hy, hx, _⟩ := compCoexistenceEq_spec
  obtain ⟨hj00, hj11, hdet, _, hdisc⟩ := jacobianMatrix_compPaperDrift_of_interior_eq hε
    compCoexistenceEq_mem_compPosQuadrant (compPaperDrift_compCoexistenceEq hε)
  have hn1 : compCoexistenceEq 0 * (11 / 10 - 2 * compCoexistenceEq 0) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.1])
  have hn2 : ε * compCoexistenceEq 1 * (13 / 10 - 2 * compCoexistenceEq 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hε (by linarith [hy.1])) (by linarith [hy.1])
  refine ⟨by rw [Matrix.trace_fin_two, hj00, hj11]; linarith, ?_, hdisc⟩
  rw [hdet]
  exact mul_pos (mul_pos (mul_pos hε (by linarith [hx.1])) (by linarith [hy.1]))
    (by nlinarith [hx.1, hy.1])

/-- `compSaddleToB` is a hyperbolic saddle (`det < 0`) for every `ε > 0`. -/
theorem det_jacobianMatrix_compSaddleToB_neg {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compSaddleToB).det < 0 := by
  obtain ⟨_, hy, hx, _⟩ := compSaddleToB_spec
  rw [(jacobianMatrix_compPaperDrift_of_interior_eq hε compSaddleToB_mem_compPosQuadrant
    (compPaperDrift_compSaddleToB hε)).2.2.1]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos hε (by linarith [hx.1])) (by linarith [hy.1])) (by nlinarith [hx.2, hy.1])

/-- Exact real-root classification of the degree-4 polynomial `compInteriorPoly`. -/
theorem eval_compInteriorPoly_eq_zero_iff (y : ℝ) :
    Polynomial.eval y compInteriorPoly = 0 ↔
      y = compRepellerEq 1 ∨ y = compSaddleToA 1 ∨
        y = compCoexistenceEq 1 ∨ y = compSaddleToB 1 := by
  classical
  have hy1 := compRepellerEq_spec.2.1; have hy2 := compSaddleToA_spec.2.1
  have hy3 := compCoexistenceEq_spec.2.1; have hy4 := compSaddleToB_spec.2.1
  let F : Finset ℝ := {compRepellerEq 1, compSaddleToA 1, compCoexistenceEq 1, compSaddleToB 1}
  have hcardF : F.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; linarith [hy3.2, hy4.1]
    · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
        ⟨by linarith [hy2.2, hy3.1], by linarith [hy2.2, hy4.1]⟩
    · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
        ⟨by linarith [hy1.2, hy2.1], by linarith [hy1.2, hy3.1], by linarith [hy1.2, hy4.1]⟩
  have hsub : F ⊆ compInteriorPoly.roots.toFinset := fun r hr ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots compInteriorPoly_ne_zero]
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      first | exact compRepellerEq_spec.2.2.2 | exact compSaddleToA_spec.2.2.2
            | exact compCoexistenceEq_spec.2.2.2 | exact compSaddleToB_spec.2.2.2
  have hle := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' compInteriorPoly).trans natDegree_compInteriorPoly.le)
  rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots compInteriorPoly_ne_zero,
    ← Multiset.mem_toFinset, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm]; simp [F]

/-- Exact characterization of the four interior equilibria of `compPaperDrift ε` (`ε > 0`). -/
theorem compPosEquilibria_eq {ε : ℝ} (hε : 0 < ε) :
    {z ∈ compPosQuadrant | compPaperDrift ε z = 0} =
      {compRepellerEq, compSaddleToA, compCoexistenceEq, compSaddleToB} := by
  ext z; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, h0⟩ ↦ ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := (compPaperDrift_eq_zero_iff_of_mem_compPosQuadrant hε hz).mp h0
    rcases (eval_compInteriorPoly_eq_zero_iff (z 1)).mp hy with h1 | h2 | h3 | h4
    · exact Or.inl (ext_fin_two (by rw [hx, h1, compRepellerEq_spec.1]) h1)
    · exact Or.inr (Or.inl (ext_fin_two (by rw [hx, h2, compSaddleToA_spec.1]) h2))
    · exact Or.inr (Or.inr (Or.inl (ext_fin_two (by rw [hx, h3, compCoexistenceEq_spec.1]) h3)))
    · exact Or.inr (Or.inr (Or.inr (ext_fin_two (by rw [hx, h4, compSaddleToB_spec.1]) h4)))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨by first | exact compRepellerEq_mem_compPosQuadrant
                      | exact compSaddleToA_mem_compPosQuadrant
                      | exact compCoexistenceEq_mem_compPosQuadrant
                      | exact compSaddleToB_mem_compPosQuadrant, by simp [hε]⟩

/-- Exact characterization of all nine equilibria of `compPaperDrift ε` (`ε > 0`) in
`compNonnegQuadrant`. -/
theorem compNonnegEquilibria_eq {ε : ℝ} (hε : 0 < ε) :
    {z ∈ compNonnegQuadrant | compPaperDrift ε z = 0} =
      {compExtinctionEq, compSpeciesAEq, compSpeciesBEq, compAxisASaddle, compAxisBSaddle,
        compRepellerEq, compSaddleToA, compCoexistenceEq, compSaddleToB} := by
  ext z; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, h0⟩ ↦ ?_, ?_⟩
  · rcases hz.1.eq_or_lt with hx0 | hxpos
    · have hb1 : compPaperDrift ε z 1 = 0 := by rw [h0]; rfl
      rw [compPaperDrift_one, ← hx0] at hb1
      have hfac : z 1 * (z 1 - 3 / 10) * (1 - z 1) = 0 :=
        (mul_eq_zero.mp (by linarith : ε * (z 1 * (z 1 - 3 / 10) * (1 - z 1)) = 0)).resolve_left
          hε.ne'
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with hy0 | hy3
        · exact Or.inl (ext_fin_two hx0.symm hy0)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (ext_fin_two hx0.symm (by rw [compAxisBSaddle_one]; linarith))))))
      · exact Or.inr (Or.inr (Or.inl
          (ext_fin_two hx0.symm (by rw [compSpeciesBEq_one]; linarith))))
    · rcases hz.2.eq_or_lt with hy0 | hypos
      · have hb0 : compPaperDrift ε z 0 = 0 := by rw [h0]; rfl
        rw [compPaperDrift_zero, ← hy0] at hb0
        have hfac : (z 0 - 1 / 10) * (1 - z 0) = 0 :=
          (mul_eq_zero.mp (by linarith : z 0 * ((z 0 - 1 / 10) * (1 - z 0)) = 0)).resolve_left
            hxpos.ne'
        rcases mul_eq_zero.mp hfac with hx1 | hx2
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (ext_fin_two (by rw [compAxisASaddle_zero]; linarith) hy0.symm))))
        · exact Or.inr (Or.inl (ext_fin_two (by rw [compSpeciesAEq_zero]; linarith) hy0.symm))
      · have hmem : z ∈ {w ∈ compPosQuadrant | compPaperDrift ε w = 0} := ⟨⟨hxpos, hypos⟩, h0⟩
        rw [compPosEquilibria_eq hε] at hmem; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hmem; tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact ⟨by norm_num [mem_compNonnegQuadrant_iff], by simp⟩
      | exact ⟨compPosQuadrant_subset_compNonnegQuadrant
          (by first | exact compRepellerEq_mem_compPosQuadrant
                    | exact compSaddleToA_mem_compPosQuadrant
                    | exact compCoexistenceEq_mem_compPosQuadrant
                    | exact compSaddleToB_mem_compPosQuadrant), by simp [hε]⟩

/-- For every `ε > 0`, `compPaperDrift ε` has exact cardinality `9` of equilibria in
`compNonnegQuadrant`. -/
theorem ncard_compNonnegEquilibria {ε : ℝ} (hε : 0 < ε) :
    {z ∈ compNonnegQuadrant | compPaperDrift ε z = 0}.ncard = 9 := by
  have hy1 := compRepellerEq_spec.2.1; have hy2 := compSaddleToA_spec.2.1
  have hy3 := compCoexistenceEq_spec.2.1; have hy4 := compSaddleToB_spec.2.1
  have hp1 := compRepellerEq_mem_compPosQuadrant; have hp2 := compSaddleToA_mem_compPosQuadrant
  have hp3 := compCoexistenceEq_mem_compPosQuadrant; have hp4 := compSaddleToB_mem_compPosQuadrant
  have h0 {z w : EuclideanSpace ℝ (Fin 2)} (h : z 0 ≠ w 0) : z ≠ w :=
    fun heq ↦ h (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq)
  have h1 {z w : EuclideanSpace ℝ (Fin 2)} (h : z 1 ≠ w 1) : z ≠ w :=
    fun heq ↦ h (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) heq)
  have hpos0 {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 = 0) :
      z ≠ compRepellerEq ∧ z ≠ compSaddleToA ∧ z ≠ compCoexistenceEq ∧ z ≠ compSaddleToB :=
    ⟨h0 (by linarith [hp1.1]), h0 (by linarith [hp2.1]),
      h0 (by linarith [hp3.1]), h0 (by linarith [hp4.1])⟩
  have hpos1 {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 = 0) :
      z ≠ compRepellerEq ∧ z ≠ compSaddleToA ∧ z ≠ compCoexistenceEq ∧ z ≠ compSaddleToB :=
    ⟨h1 (by linarith [hp1.2]), h1 (by linarith [hp2.2]),
      h1 (by linarith [hp3.2]), h1 (by linarith [hp4.2])⟩
  rw [compNonnegEquilibria_eq hε]; repeat rw [Set.ncard_insert_of_notMem]
  · simp
  · exact Set.notMem_singleton_iff.mpr (h1 (by linarith [hy3.2, hy4.1]))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1 (by linarith [hy2.2, hy3.1]), h1 (by linarith [hy2.2, hy4.1])⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1 (by linarith [hy1.2, hy2.1]), h1 (by linarith [hy1.2, hy3.1]),
      h1 (by linarith [hy1.2, hy4.1])⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hpos0 compAxisBSaddle_zero
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      ⟨h0 (by norm_num), hpos1 compAxisASaddle_one⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      ⟨h0 (by norm_num), h1 (by norm_num), hpos0 compSpeciesBEq_zero⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      ⟨h0 (by norm_num), h0 (by norm_num), h0 (by norm_num), hpos1 compSpeciesAEq_one⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      ⟨h0 (by norm_num), h1 (by norm_num), h0 (by norm_num), h1 (by norm_num),
        hpos0 compExtinctionEq_zero⟩

end NineEquilibria

/-! ### 3. Scenario Asymmetry Between `AB → A` and `AB → B` -/

section ScenarioAsymmetry

/-- Exact critical growth-rate ratio `ε_crit` at `compSaddleToB` where the saddle divergence
vanishes and `saddleEigRatio` crosses `1`. -/
noncomputable def compSaddleToBCritEps : ℝ :=
  compSaddleToB 0 * (11 / 10 - 2 * compSaddleToB 0) /
    (compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10))
theorem compSaddleToBCritEps_def : compSaddleToBCritEps =
    compSaddleToB 0 * (11 / 10 - 2 * compSaddleToB 0) /
      (compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10)) := by rfl

/-- Tight rational enclosure `239 / 1000 < compSaddleToBCritEps < 245 / 1000`. -/
theorem compSaddleToBCritEps_bounds :
    239 / 1000 < compSaddleToBCritEps ∧ compSaddleToBCritEps < 245 / 1000 := by
  obtain ⟨_, hy, hx, _⟩ := compSaddleToB_spec
  let N : ℝ := compSaddleToB 0 * (11 / 10 - 2 * compSaddleToB 0)
  let D : ℝ := compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10)
  have hDpos : 0 < D := mul_pos (by linarith [hy.1]) (by linarith [hy.1])
  have hN_lo : 1322 / 10000 < N := by
    have hp := mul_pos (mul_pos two_pos (sub_pos.mpr hx.2))
      (by linarith [hx.1] : 0 < compSaddleToB 0 + 9309 / 25000 - 11 / 20)
    linarith [show N - 9309 / 25000 * (11 / 10 - 2 * (9309 / 25000)) =
      2 * (9309 / 25000 - compSaddleToB 0) * (compSaddleToB 0 + 9309 / 25000 - 11 / 20) by
      dsimp [N]; ring]
  have hN_hi : N < 1346 / 10000 := by
    have hp := mul_pos (mul_pos two_pos (sub_pos.mpr hx.1))
      (by linarith [hx.1] : 0 < compSaddleToB 0 + 36651 / 100000 - 11 / 20)
    linarith [show 36651 / 100000 * (11 / 10 - 2 * (36651 / 100000)) - N =
      2 * (compSaddleToB 0 - 36651 / 100000) * (compSaddleToB 0 + 36651 / 100000 - 11 / 20) by
      dsimp [N]; ring]
  have hD_lo : 5501 / 10000 < D := by
    have hp := mul_pos (sub_pos.mpr hy.1)
      (by linarith [hy.1] : 0 < 2 * compSaddleToB 1 + 2 * (471 / 500) - 13 / 10)
    linarith [show D - 471 / 500 * (2 * (471 / 500) - 13 / 10) =
      (compSaddleToB 1 - 471 / 500) * (2 * compSaddleToB 1 + 2 * (471 / 500) - 13 / 10) by
      dsimp [D]; ring]
  have hD_hi : D < 5526 / 10000 := by
    have hp := mul_pos (sub_pos.mpr hy.2)
      (by linarith [hy.1] : 0 < 2 * compSaddleToB 1 + 2 * (943 / 1000) - 13 / 10)
    linarith [show 943 / 1000 * (2 * (943 / 1000) - 13 / 10) - D =
      (943 / 1000 - compSaddleToB 1) * (2 * compSaddleToB 1 + 2 * (943 / 1000) - 13 / 10) by
      dsimp [D]; ring]
  rw [compSaddleToBCritEps_def]; change 239 / 1000 < N / D ∧ N / D < 245 / 1000
  exact ⟨(div_lt_div_iff₀ (by norm_num) hDpos).mpr (by linarith),
    (div_lt_div_iff₀ hDpos (by norm_num)).mpr (by linarith)⟩

private lemma trace_jacobianMatrix_compSaddleToB {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (compPaperDrift ε) compSaddleToB).trace =
      compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10) * (compSaddleToBCritEps - ε) := by
  obtain ⟨_, hy, _, _⟩ := compSaddleToB_spec
  obtain ⟨hj00, hj11, _, _, _⟩ := jacobianMatrix_compPaperDrift_of_interior_eq hε
    compSaddleToB_mem_compPosQuadrant (compPaperDrift_compSaddleToB hε)
  have hD := (mul_pos (by linarith [hy.1] : 0 < compSaddleToB 1)
    (by linarith [hy.1] : 0 < 2 * compSaddleToB 1 - 13 / 10)).ne'
  have hmul : compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10) * compSaddleToBCritEps =
      compSaddleToB 0 * (11 / 10 - 2 * compSaddleToB 0) := by
    rw [compSaddleToBCritEps_def, mul_div_cancel₀ _ hD]
  rw [Matrix.trace_fin_two, hj00, hj11]; linarith

/-- For `ε > 0`, `0 < vecFieldDiv (compPaperDrift ε) compSaddleToB ↔ ε < compSaddleToBCritEps`. -/
theorem vecFieldDiv_compPaperDrift_compSaddleToB_pos_iff {ε : ℝ} (hε : 0 < ε) :
    0 < vecFieldDiv (compPaperDrift ε) compSaddleToB ↔ ε < compSaddleToBCritEps := by
  obtain ⟨_, hy, _, _⟩ := compSaddleToB_spec
  have hD : 0 < compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10) :=
    mul_pos (by linarith [hy.1]) (by linarith [hy.1])
  rw [← trace_jacobianMatrix_eq_vecFieldDiv, trace_jacobianMatrix_compSaddleToB hε,
    mul_pos_iff_of_pos_left hD, sub_pos]

/-- Exact saddle-avoidance threshold at `compSaddleToB`: for `ε > 0`,
`saddleEigRatio < 1 ↔ ε < compSaddleToBCritEps`. -/
theorem saddleEigRatio_compSaddleToB_lt_one_iff {ε : ℝ} (hε : 0 < ε) :
    saddleEigRatio (jacobianMatrix (compPaperDrift ε) compSaddleToB) < 1 ↔
      ε < compSaddleToBCritEps := by
  rw [saddleEigRatio_lt_one_iff_trace_pos (det_jacobianMatrix_compSaddleToB_neg hε),
    trace_jacobianMatrix_eq_vecFieldDiv, vecFieldDiv_compPaperDrift_compSaddleToB_pos_iff hε]

/-- Exact critical equality at `compSaddleToB`: for `ε > 0`,
`saddleEigRatio = 1 ↔ ε = compSaddleToBCritEps`. -/
theorem saddleEigRatio_compSaddleToB_eq_one_iff {ε : ℝ} (hε : 0 < ε) :
    saddleEigRatio (jacobianMatrix (compPaperDrift ε) compSaddleToB) = 1 ↔
      ε = compSaddleToBCritEps := by
  obtain ⟨_, hy, _, _⟩ := compSaddleToB_spec
  have hD := (mul_pos (by linarith [hy.1] : 0 < compSaddleToB 1)
    (by linarith [hy.1] : 0 < 2 * compSaddleToB 1 - 13 / 10)).ne'
  rw [saddleEigRatio_eq_one_iff_trace_eq_zero (det_jacobianMatrix_compSaddleToB_neg hε),
    trace_jacobianMatrix_compSaddleToB hε, mul_eq_zero_iff_left hD, sub_eq_zero, eq_comm]

/-- Exact saddle-focusing threshold at `compSaddleToB`: for `ε > 0`,
`1 < saddleEigRatio ↔ compSaddleToBCritEps < ε`. -/
theorem one_lt_saddleEigRatio_compSaddleToB_iff {ε : ℝ} (hε : 0 < ε) :
    1 < saddleEigRatio (jacobianMatrix (compPaperDrift ε) compSaddleToB) ↔
      compSaddleToBCritEps < ε := by
  obtain ⟨_, hy, _, _⟩ := compSaddleToB_spec
  have hD : 0 < compSaddleToB 1 * (2 * compSaddleToB 1 - 13 / 10) :=
    mul_pos (by linarith [hy.1]) (by linarith [hy.1])
  rw [one_lt_saddleEigRatio_iff_trace_neg (det_jacobianMatrix_compSaddleToB_neg hε),
    trace_jacobianMatrix_compSaddleToB hε]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hD (sub_neg.mpr h)⟩

/-- For every `0 < ε ≤ 1`, `compSaddleToA` remains in `1 < saddleEigRatio`. -/
theorem one_lt_saddleEigRatio_compSaddleToA_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 < saddleEigRatio (jacobianMatrix (compPaperDrift ε) compSaddleToA) := by
  rw [one_lt_saddleEigRatio_iff_trace_neg (det_jacobianMatrix_compSaddleToA_neg hε)]
  obtain ⟨_, hy, hx, _⟩ := compSaddleToA_spec
  obtain ⟨hj00, hj11, _, _, _⟩ := jacobianMatrix_compPaperDrift_of_interior_eq hε
    compSaddleToA_mem_compPosQuadrant (compPaperDrift_compSaddleToA hε)
  rw [Matrix.trace_fin_two, hj00, hj11]
  have h1 : compSaddleToA 0 * (11 / 10 - 2 * compSaddleToA 0) < -12 / 25 := by
    nlinarith [hx.1, hx.2]
  have hy_prod : compSaddleToA 1 * (13 / 10 - 2 * compSaddleToA 1) < 1 / 5 := by
    nlinarith [hy.1, hy.2]
  have hy_pos : 0 < compSaddleToA 1 * (13 / 10 - 2 * compSaddleToA 1) :=
    mul_pos (by linarith [hy.1]) (by linarith [hy.2])
  nlinarith

/-- At `ε = 1` (similar growth rates), `compSaddleToA` has `1 < saddleEigRatio`. -/
theorem one_lt_saddleEigRatio_compSaddleToA_one :
    1 < saddleEigRatio (jacobianMatrix (compPaperDrift 1) compSaddleToA) :=
  one_lt_saddleEigRatio_compSaddleToA_of_le_one one_pos le_rfl
/-- At `ε = 1` (similar growth rates), `compSaddleToB` also has `1 < saddleEigRatio`. -/
theorem one_lt_saddleEigRatio_compSaddleToB_one :
    1 < saddleEigRatio (jacobianMatrix (compPaperDrift 1) compSaddleToB) :=
  (one_lt_saddleEigRatio_compSaddleToB_iff one_pos).mpr
    (by linarith [compSaddleToBCritEps_bounds.2])
/-- At `ε = 1 / 100` (fast-slow growth rates), `compSaddleToA` still has `1 < saddleEigRatio`. -/
theorem one_lt_saddleEigRatio_compSaddleToA_hundredth :
    1 < saddleEigRatio (jacobianMatrix (compPaperDrift (1 / 100)) compSaddleToA) :=
  one_lt_saddleEigRatio_compSaddleToA_of_le_one (by norm_num) (by norm_num)
/-- At `ε = 1 / 100` (fast-slow growth rates), `compSaddleToB` has `0 < vecFieldDiv`. -/
theorem vecFieldDiv_compPaperDrift_compSaddleToB_hundredth_pos :
    0 < vecFieldDiv (compPaperDrift (1 / 100)) compSaddleToB :=
  (vecFieldDiv_compPaperDrift_compSaddleToB_pos_iff (by norm_num)).mpr
    (by linarith [compSaddleToBCritEps_bounds.1])
/-- At `ε = 1 / 100`, `compSaddleToB` flips to the saddle-avoidance regime `saddleEigRatio < 1`. -/
theorem saddleEigRatio_compSaddleToB_hundredth_lt_one :
    saddleEigRatio (jacobianMatrix (compPaperDrift (1 / 100)) compSaddleToB) < 1 :=
  (saddleEigRatio_compSaddleToB_lt_one_iff (by norm_num)).mpr
    (by linarith [compSaddleToBCritEps_bounds.1])

end ScenarioAsymmetry

/-! ### 4. Square-Root Lamperti Transformation and 2D Itô Generator Intertwining -/

section LampertiTransform

/-- Square-root Lamperti coordinate transformation `(x, y) ↦ (2 √x, 2 √y)` on `(0, ∞)²`. -/
noncomputable def compSqrtMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.sqrt (z 0), 2 * Real.sqrt (z 1)]
theorem compSqrtMap_def : compSqrtMap = fun z : EuclideanSpace ℝ (Fin 2) ↦
    !₂[2 * Real.sqrt (z 0), 2 * Real.sqrt (z 1)] := by rfl
@[grind =] theorem compSqrtMap_apply (z : EuclideanSpace ℝ (Fin 2)) :
    compSqrtMap z = !₂[2 * Real.sqrt (z 0), 2 * Real.sqrt (z 1)] := by rfl
@[simp, grind =] theorem compSqrtMap_zero (z : EuclideanSpace ℝ (Fin 2)) :
    compSqrtMap z 0 = 2 * Real.sqrt (z 0) := by rfl
@[simp, grind =] theorem compSqrtMap_one (z : EuclideanSpace ℝ (Fin 2)) :
    compSqrtMap z 1 = 2 * Real.sqrt (z 1) := by rfl

/-- Quadratic inverse coordinate map `(w₀, w₁) ↦ (w₀² / 4, w₁² / 4)` of `compSqrtMap`. -/
noncomputable def compSqInv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(w 0) ^ 2 / 4, (w 1) ^ 2 / 4]
theorem compSqInv_def :
    compSqInv = fun w : EuclideanSpace ℝ (Fin 2) ↦ !₂[(w 0) ^ 2 / 4, (w 1) ^ 2 / 4] := by rfl
@[grind =] theorem compSqInv_apply (w : EuclideanSpace ℝ (Fin 2)) :
    compSqInv w = !₂[(w 0) ^ 2 / 4, (w 1) ^ 2 / 4] := by rfl
@[simp, grind =] theorem compSqInv_zero (w : EuclideanSpace ℝ (Fin 2)) :
    compSqInv w 0 = (w 0) ^ 2 / 4 := by rfl
@[simp, grind =] theorem compSqInv_one (w : EuclideanSpace ℝ (Fin 2)) :
    compSqInv w 1 = (w 1) ^ 2 / 4 := by rfl

/-- `compSqrtMap` maps `compPosQuadrant` into `compPosQuadrant`. -/
theorem mapsTo_compSqrtMap_compPosQuadrant :
    Set.MapsTo compSqrtMap compPosQuadrant compPosQuadrant := fun _ hz ↦
  ⟨mul_pos two_pos (Real.sqrt_pos.mpr hz.1), mul_pos two_pos (Real.sqrt_pos.mpr hz.2)⟩
/-- `compSqInv` maps `compPosQuadrant` into `compPosQuadrant`. -/
theorem mapsTo_compSqInv_compPosQuadrant :
    Set.MapsTo compSqInv compPosQuadrant compPosQuadrant := fun _ hw ↦
  ⟨div_pos (sq_pos_of_pos hw.1) (by norm_num), div_pos (sq_pos_of_pos hw.2) (by norm_num)⟩
/-- Left-inverse identity `compSqInv (compSqrtMap z) = z` on `compNonnegQuadrant`. -/
theorem compSqInv_compSqrtMap {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compNonnegQuadrant) :
    compSqInv (compSqrtMap z) = z :=
  ext_fin_two (by simp only [compSqInv_zero, compSqrtMap_zero, mul_pow, Real.sq_sqrt hz.1]; ring)
    (by simp only [compSqInv_one, compSqrtMap_one, mul_pow, Real.sq_sqrt hz.2]; ring)
/-- Right-inverse identity `compSqrtMap (compSqInv w) = w` on `compNonnegQuadrant`. -/
theorem compSqrtMap_compSqInv {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ compNonnegQuadrant) :
    compSqrtMap (compSqInv w) = w := by
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  exact ext_fin_two
    (by rw [compSqrtMap_zero, compSqInv_zero, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hw.1, h4]
        ring)
    (by rw [compSqrtMap_one, compSqInv_one, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hw.2, h4]
        ring)
/-- `compSqrtMap` restricts to a bijection of `compPosQuadrant` onto itself. -/
theorem bijOn_compSqrtMap_compPosQuadrant :
    Set.BijOn compSqrtMap compPosQuadrant compPosQuadrant :=
  ⟨mapsTo_compSqrtMap_compPosQuadrant,
    fun _ hz₁ _ hz₂ heq ↦ by
      rw [← compSqInv_compSqrtMap (compPosQuadrant_subset_compNonnegQuadrant hz₁),
        ← compSqInv_compSqrtMap (compPosQuadrant_subset_compNonnegQuadrant hz₂), heq],
    fun w hw ↦ ⟨compSqInv w, mapsTo_compSqInv_compPosQuadrant hw,
      compSqrtMap_compSqInv (compPosQuadrant_subset_compNonnegQuadrant hw)⟩⟩
/-- Bundled bijection `compPosQuadrant ≃ compPosQuadrant` induced by `compSqrtMap` and
`compSqInv`. -/
noncomputable def compSqrtPosEquiv : compPosQuadrant ≃ compPosQuadrant where
  toFun z := ⟨compSqrtMap z.1, mapsTo_compSqrtMap_compPosQuadrant z.2⟩
  invFun w := ⟨compSqInv w.1, mapsTo_compSqInv_compPosQuadrant w.2⟩
  left_inv z := Subtype.ext (compSqInv_compSqrtMap (compPosQuadrant_subset_compNonnegQuadrant z.2))
  right_inv w := Subtype.ext (compSqrtMap_compSqInv (compPosQuadrant_subset_compNonnegQuadrant w.2))
@[simp, grind =] theorem compSqrtPosEquiv_apply (z : compPosQuadrant) :
    (compSqrtPosEquiv z : EuclideanSpace ℝ (Fin 2)) = compSqrtMap z.1 := by rfl
@[simp, grind =] theorem compSqrtPosEquiv_symm_apply (w : compPosQuadrant) :
    (compSqrtPosEquiv.symm w : EuclideanSpace ℝ (Fin 2)) = compSqInv w.1 := by rfl

/-- Smoothness (`ContDiffOn ℝ n` for all `n : WithTop ℕ∞`, including `n = ⊤`) of `compSqrtMap` on
`compPosQuadrant`. -/
theorem contDiffOn_compSqrtMap {n : WithTop ℕ∞} : ContDiffOn ℝ n compSqrtMap compPosQuadrant := by
  have hc0 : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  refine contDiffOn_euc2 (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · simp only [compSqrtMap_zero]
    exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hz.1.ne').comp z
      hc0.contDiffAt)).contDiffWithinAt
  · simp only [compSqrtMap_one]
    exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hz.2.ne').comp z
      hc1.contDiffAt)).contDiffWithinAt

/-- Global smoothness (`ContDiff ℝ n` for all `n : WithTop ℕ∞`) of `compSqInv`. -/
theorem contDiff_compSqInv {n : WithTop ℕ∞} : ContDiff ℝ n compSqInv := by
  have hc0 : ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact contDiff_euc2 ((hc0.pow 2).div_const 4) ((hc1.pow 2).div_const 4)

/-- Explicit diagonal Jacobian `D(compSqrtMap)(z) = diag((√(z₀))⁻¹, (√(z₁))⁻¹)` on
`compPosQuadrant`. -/
theorem jacobianMatrix_compSqrtMap {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) :
    jacobianMatrix compSqrtMap z =
      Matrix.diagonal ![(Real.sqrt (z 0))⁻¹, (Real.sqrt (z 1))⁻¹] := by
  have hdiff : DifferentiableAt ℝ compSqrtMap z :=
    ((contDiffOn_compSqrtMap (n := 1)).contDiffAt
      (isOpen_compPosQuadrant.mem_nhds hz)).differentiableAt one_ne_zero
  have hd_sqrt {a : ℝ} (ha : 0 < a) :
      deriv (fun t : ℝ ↦ 2 * Real.sqrt (a + t)) 0 = (Real.sqrt a)⁻¹ := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (a + t)) _ 0 :=
      (((Real.hasDerivAt_sqrt (by simpa using ha.ne')).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add a)).const_mul 2).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)
    rw [hd.deriv]; simp; field_simp [(Real.sqrt_pos.mpr ha).ne']
  ext i j; rw [jacobianMatrix_entry_eq_deriv _ hdiff]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [show (fun t : ℝ ↦ compSqrtMap (z + t • EuclideanSpace.single 0 1) 0) =
      fun t : ℝ ↦ 2 * Real.sqrt (z 0 + t) by
      funext t; simp [compSqrtMap_zero, PiLp.add_apply, PiLp.smul_apply]]; exact hd_sqrt hz.1
  · simp only [Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.diagonal_apply_ne]
    rw [show (fun t : ℝ ↦ compSqrtMap (z + t • EuclideanSpace.single 1 1) 0) =
      fun _ : ℝ ↦ 2 * Real.sqrt (z 0) by
      funext t; simp [compSqrtMap_zero, PiLp.add_apply, PiLp.smul_apply], deriv_const]
  · simp only [Fin.mk_one, Fin.zero_eta, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.diagonal_apply_ne]
    rw [show (fun t : ℝ ↦ compSqrtMap (z + t • EuclideanSpace.single 0 1) 1) =
      fun _ : ℝ ↦ 2 * Real.sqrt (z 1) by
      funext t; simp [compSqrtMap_one, PiLp.add_apply, PiLp.smul_apply], deriv_const]
  · simp only [Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    rw [show (fun t : ℝ ↦ compSqrtMap (z + t • EuclideanSpace.single 1 1) 1) =
      fun t : ℝ ↦ 2 * Real.sqrt (z 1 + t) by
      funext t; simp [compSqrtMap_one, PiLp.add_apply, PiLp.smul_apply]]; exact hd_sqrt hz.2

/-- Exact covariance flattening on `compPosQuadrant`:
`D(compSqrtMap)(z) * compCovariance(z) * D(compSqrtMap)(z)ᵀ = 1`. -/
theorem compSqrtMap_covariance_flattening {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ compPosQuadrant) :
    jacobianMatrix compSqrtMap z * compCovariance z * (jacobianMatrix compSqrtMap z)ᵀ = 1 := by
  rw [jacobianMatrix_compSqrtMap hz, compCovariance_apply, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hsq {a : ℝ} (ha : 0 < a) : (Real.sqrt a)⁻¹ * a * (Real.sqrt a)⁻¹ = 1 :=
    calc (Real.sqrt a)⁻¹ * a * (Real.sqrt a)⁻¹ = a / (Real.sqrt a ^ 2) := by ring
      _ = 1 := by rw [Real.sq_sqrt ha.le, div_self ha.ne']
  rw [show (fun i : Fin 2 ↦ ![(Real.sqrt (z 0))⁻¹, (Real.sqrt (z 1))⁻¹] i * ![z 0, z 1] i *
      ![(Real.sqrt (z 0))⁻¹, (Real.sqrt (z 1))⁻¹] i) = fun _ ↦ (1 : ℝ) by
    ext i; fin_cases i <;> [exact hsq hz.1; exact hsq hz.2]]
  exact Matrix.diagonal_one

/-- Isometric conversion of the `compCovariance`-weighted action norm into the Euclidean norm. -/
theorem covNormSq_compCovariance_eq_norm_sq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ compPosQuadrant) (v : EuclideanSpace ℝ (Fin 2)) :
    covNormSq compCovariance z v =
      ‖Matrix.toEuclideanLin (jacobianMatrix compSqrtMap z) v‖ ^ 2 :=
  covNormSq_eq_norm_sq_of_mul_transpose_eq_one (compSqrtMap_covariance_flattening hz) v

/-- Transformed Itô drift in Lamperti coordinates `w = (2 √x, 2 √y)` with unit covariance. -/
noncomputable def compTransformedItoDrift (ε σ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 / w 0) * compPaperDrift ε (compSqInv w) 0 - σ ^ 2 / (2 * w 0),
    (2 / w 1) * compPaperDrift ε (compSqInv w) 1 - σ ^ 2 / (2 * w 1)]
theorem compTransformedItoDrift_def (ε σ : ℝ) : compTransformedItoDrift ε σ = fun w ↦
    !₂[(2 / w 0) * compPaperDrift ε (compSqInv w) 0 - σ ^ 2 / (2 * w 0),
      (2 / w 1) * compPaperDrift ε (compSqInv w) 1 - σ ^ 2 / (2 * w 1)] := by rfl
@[grind =] theorem compTransformedItoDrift_apply (ε σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    compTransformedItoDrift ε σ w =
      !₂[(2 / w 0) * compPaperDrift ε (compSqInv w) 0 - σ ^ 2 / (2 * w 0),
        (2 / w 1) * compPaperDrift ε (compSqInv w) 1 - σ ^ 2 / (2 * w 1)] := by rfl
@[simp, grind =] theorem compTransformedItoDrift_zero_coord (ε σ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : compTransformedItoDrift ε σ w 0 =
      (2 / w 0) * compPaperDrift ε (compSqInv w) 0 - σ ^ 2 / (2 * w 0) := by rfl
@[simp, grind =] theorem compTransformedItoDrift_one_coord (ε σ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : compTransformedItoDrift ε σ w 1 =
      (2 / w 1) * compPaperDrift ε (compSqInv w) 1 - σ ^ 2 / (2 * w 1) := by rfl

/-- At vanishing noise `σ = 0`, `compTransformedItoDrift ε 0 w` reduces on `compPosQuadrant` to the
deterministic differential pushforward of `compPaperDrift ε` along `compSqrtMap`. -/
theorem compTransformedItoDrift_zero_sigma_eq_fderiv (ε : ℝ) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ compPosQuadrant) :
    compTransformedItoDrift ε 0 w =
      fderiv ℝ compSqrtMap (compSqInv w) (compPaperDrift ε (compSqInv w)) := by
  let z := compSqInv w
  have hz : z ∈ compPosQuadrant := mapsTo_compSqInv_compPosQuadrant hw
  have hv : compPaperDrift ε z =
      compPaperDrift ε z 0 • EuclideanSpace.single 0 1 +
        compPaperDrift ε z 1 • EuclideanSpace.single 1 1 :=
    ext_fin_two (by simp [PiLp.add_apply, PiLp.smul_apply])
      (by simp [PiLp.add_apply, PiLp.smul_apply])
  have hf0 (i : Fin 2) : fderiv ℝ compSqrtMap z (compPaperDrift ε z) i =
      compPaperDrift ε z 0 * jacobianMatrix compSqrtMap z i 0 +
        compPaperDrift ε z 1 * jacobianMatrix compSqrtMap z i 1 := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, jacobianMatrix_apply, jacobianMatrix_apply]
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hsq {a : ℝ} (ha : 0 < a) : (Real.sqrt (a ^ 2 / 4))⁻¹ = 2 / a := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha.le, h4]; field_simp [ha.ne']
  refine ext_fin_two ?_ ?_
  · rw [compTransformedItoDrift_zero_coord, hf0 0, jacobianMatrix_compSqrtMap hz]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero, add_zero]
    dsimp [z]; rw [compSqInv_zero, hsq hw.1]; ring
  · rw [compTransformedItoDrift_one_coord, hf0 1, jacobianMatrix_compSqrtMap hz]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero,
      zero_add, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    dsimp [z]; rw [compSqInv_one, hsq hw.2]; ring

private lemma coordPartial_compSqrtMap_first_and_second
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1})
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) (i : Fin 2) :
    let g : (Fin 2 → ℝ) → ℝ := fun u ↦ f (compSqrtMap (WithLp.toLp 2 u)).ofLp
    let w : Fin 2 → ℝ := (compSqrtMap z).ofLp
    coordPartial i g z.ofLp = (Real.sqrt (z i))⁻¹ * coordPartial i f w ∧
      coordPartial i (coordPartial i g) z.ofLp =
        (z i)⁻¹ * coordPartial i (coordPartial i f) w -
          (2 * z i * Real.sqrt (z i))⁻¹ * coordPartial i f w := by
  intro g w
  let U : Set (Fin 2 → ℝ) := {u | 0 < u 0 ∧ 0 < u 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have hx_pos (k : Fin 2) : 0 < z.ofLp k := by fin_cases k <;> [exact hz.1; exact hz.2]
  have hw_pos (k : Fin 2) : 0 < w k := by
    have hzp := mapsTo_compSqrtMap_compPosQuadrant hz
    fin_cases k <;> [exact hzp.1; exact hzp.2]
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t
  let ψ : ℝ → ℝ := fun s ↦ f (Function.update w i s)
  have hφw (k : Fin 2) : φ (z.ofLp k) = w k := by fin_cases k <;> rfl
  have hupd_cd : ContDiff ℝ 2 (Function.update w i) := contDiff_pi.mpr fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using contDiff_fun_id
    · simpa [Function.update_of_ne hk] using contDiff_const
  have hψ_cd {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 2 ψ s := by
    have huU : Function.update w i s ∈ U := by
      refine ⟨?_, ?_⟩ <;> [by_cases h0 : (0 : Fin 2) = i; by_cases h1 : (1 : Fin 2) = i]
      · subst h0; simpa using hs
      · simpa [Function.update_of_ne h0] using hw_pos 0
      · subst h1; simpa using hs
      · simpa [Function.update_of_ne h1] using hw_pos 1
    exact (hf.contDiffAt (hU_open.mem_nhds huU)).comp s hupd_cd.contDiffAt
  have hψ_d1 : deriv ψ = fun s ↦ coordPartial i f (Function.update w i s) := funext fun s ↦ by
    rw [coordPartial_eq_deriv_update, Function.update_self]
    congr 1; funext r; rw [Function.update_idem]
  have hψ_d1_w : deriv ψ (w i) = coordPartial i f w := by
    rw [hψ_d1]; exact congrArg (coordPartial i f) (Function.update_eq_self i w)
  have hψ_d2_w : deriv (deriv ψ) (w i) = coordPartial i (coordPartial i f) w := by
    rw [hψ_d1, ← coordPartial_eq_deriv_update]
  have hg_upd (t : ℝ) : g (Function.update z.ofLp i t) = ψ (φ t) := by
    dsimp [g, ψ]; congr 1; ext k; by_cases hk : k = i
    · subst hk; fin_cases k <;> simp [φ, compSqrtMap_zero, compSqrtMap_one]
    · rw [Function.update_of_ne hk, show (compSqrtMap (WithLp.toLp 2
        (Function.update z.ofLp i t))).ofLp k = φ (Function.update z.ofLp i t k) by
        fin_cases k <;> rfl, Function.update_of_ne hk, hφw k]
  have hφ_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt φ ((Real.sqrt t)⁻¹) t := by
    convert (Real.hasDerivAt_sqrt ht.ne').const_mul 2 using 1
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  have hcp1_at {t : ℝ} (ht : 0 < t) :
      coordPartial i g (Function.update z.ofLp i t) = (Real.sqrt t)⁻¹ * deriv ψ (φ t) := by
    have hφ_pos : 0 < φ t := mul_pos two_pos (Real.sqrt_pos.mpr ht)
    rw [coordPartial_eq_deriv_update, Function.update_self,
      show (fun r : ℝ ↦ g (Function.update (Function.update z.ofLp i t) i r)) = ψ ∘ φ by
        funext r; rw [Function.update_idem]; exact hg_upd r,
      (((hψ_cd hφ_pos).differentiableAt two_ne_zero).hasDerivAt.comp t (hφ_deriv ht)).deriv,
      mul_comm]
  refine ⟨by have h := hcp1_at (hx_pos i); rwa [Function.update_eq_self, hφw i, hψ_d1_w] at h, ?_⟩
  rw [coordPartial_eq_deriv_update]
  have hev : (fun t : ℝ ↦ coordPartial i g (Function.update z.ofLp i t)) =ᶠ[nhds (z.ofLp i)]
      fun t : ℝ ↦ (Real.sqrt t)⁻¹ * deriv ψ (φ t) := by
    filter_upwards [Ioi_mem_nhds (hx_pos i)] with t ht using hcp1_at ht
  rw [hev.deriv_eq]
  have ht0 : 0 < z.ofLp i := hx_pos i
  have hs_ne : Real.sqrt (z.ofLp i) ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹) _ (z.ofLp i) :=
    (Real.hasDerivAt_sqrt ht0.ne').inv hs_ne
  have hd2 : DifferentiableAt ℝ (deriv ψ) (φ (z.ofLp i)) :=
    ((hψ_cd (by rw [hφw i]; exact hw_pos i)).derivWithin (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hd_dψ : HasDerivAt (fun t : ℝ ↦ deriv ψ (φ t)) _ (z.ofLp i) :=
    (hd2.hasDerivAt.comp (z.ofLp i) (hφ_deriv ht0)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hd_prod : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * deriv ψ (φ t)) _ (z.ofLp i) :=
    (hd_inv.mul hd_dψ).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [hd_prod.deriv, hφw i, hψ_d1_w, hψ_d2_w, Real.sq_sqrt ht0.le]
  have hx_ne : z.ofLp i ≠ 0 := ht0.ne'
  field_simp [hx_ne, hs_ne]; ring_nf; rw [Real.sq_sqrt ht0.le]

/-- **2D Itô generator intertwining under `compSqrtMap`**: for every `C²` observable `f` on
`{u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1}` and every `z ∈ compPosQuadrant`, pulling `f` back along
`compSqrtMap` intertwines the multiplicative-noise COMP diffusion generator (`A = σ² • Q`) with
the unit-covariance additive-noise diffusion generator (`A = σ² • 1`) and drift
`compTransformedItoDrift ε σ`. -/
theorem multivariateDiffusionGenerator_compSqrtMap_pullback (ε σ : ℝ)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1})
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) :
    multivariateDiffusionGenerator (fun u ↦ (compPaperDrift ε (WithLp.toLp 2 u)).ofLp)
        (fun u ↦ σ ^ 2 • compCovariance (WithLp.toLp 2 u))
        (fun u ↦ f (compSqrtMap (WithLp.toLp 2 u)).ofLp) z.ofLp =
      multivariateDiffusionGenerator (fun u ↦ (compTransformedItoDrift ε σ (WithLp.toLp 2 u)).ofLp)
        (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) f (compSqrtMap z).ofLp := by
  obtain ⟨hc0_1, hc0_2⟩ := coordPartial_compSqrtMap_first_and_second hf hz 0
  obtain ⟨hc1_1, hc1_2⟩ := coordPartial_compSqrtMap_first_and_second hf hz 1
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  simp only [Fin.sum_univ_two, WithLp.toLp_ofLp, Matrix.smul_apply, smul_eq_mul,
    compCovariance_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.diagonal_apply_ne, mul_zero, zero_mul, add_zero, one_ne_zero,
    zero_add, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne]
  rw [hc0_1, hc0_2, hc1_1, hc1_2]
  have hinv := compSqInv_compSqrtMap (compPosQuadrant_subset_compNonnegQuadrant hz)
  change _ = compTransformedItoDrift ε σ (compSqrtMap z) 0 * coordPartial 0 f (compSqrtMap z).ofLp +
    compTransformedItoDrift ε σ (compSqrtMap z) 1 * coordPartial 1 f (compSqrtMap z).ofLp +
    1 / 2 * (σ ^ 2 * 1 * coordPartial 0 (coordPartial 0 f) (compSqrtMap z).ofLp +
      σ ^ 2 * 1 * coordPartial 1 (coordPartial 1 f) (compSqrtMap z).ofLp)
  rw [compTransformedItoDrift_zero_coord, compTransformedItoDrift_one_coord, hinv,
    compSqrtMap_zero, compSqrtMap_one]
  have hs0 : Real.sqrt (z 0) ≠ 0 := (Real.sqrt_pos.mpr hz.1).ne'
  have hs1 : Real.sqrt (z 1) ≠ 0 := (Real.sqrt_pos.mpr hz.2).ne'
  have hz0 : z 0 ≠ 0 := hz.1.ne'; have hz1 : z 1 ≠ 0 := hz.2.ne'
  field_simp [hs0, hs1, hz0, hz1]; ring

/-- Euclidean-observable form of `multivariateDiffusionGenerator_compSqrtMap_pullback` for any
`C²` observable `F : EuclideanSpace ℝ (Fin 2) → ℝ` on `compPosQuadrant`. -/
theorem multivariateDiffusionGenerator_compSqrtMap_comp (ε σ : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F compPosQuadrant)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ compPosQuadrant) :
    multivariateDiffusionGenerator (fun u ↦ (compPaperDrift ε (WithLp.toLp 2 u)).ofLp)
        (fun u ↦ σ ^ 2 • compCovariance (WithLp.toLp 2 u))
        (fun u ↦ (F ∘ compSqrtMap) (WithLp.toLp 2 u)) z.ofLp =
      multivariateDiffusionGenerator (fun u ↦ (compTransformedItoDrift ε σ (WithLp.toLp 2 u)).ofLp)
        (fun _ ↦ σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun u ↦ F (WithLp.toLp 2 u)) (compSqrtMap z).ofLp := by
  have hf : ContDiffOn ℝ 2 (fun u : Fin 2 → ℝ ↦ F (WithLp.toLp 2 u))
      {u : Fin 2 → ℝ | 0 < u 0 ∧ 0 < u 1} :=
    hF.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.contDiffOn
      fun _ hu ↦ hu
  simpa [Function.comp_def, WithLp.toLp_ofLp] using
    multivariateDiffusionGenerator_compSqrtMap_pullback ε σ hf hz

end LampertiTransform

end Papers.arxiv_2311_10231
