module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12162.Defs
public import PaperLib.Analysis.Matrix.LogDetDivergenceExt

import PaperLib.Analysis.Matrix.RuheTrace
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bregman Divergence Preconditioner Optimality (`arxiv-2304.12162`, Section 3)

Formalization of the matrix Bregman divergence optimality results from Section 3 of Andreas Bock
and Martin S. Andersen, *Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`),
covering `preconditioning.tex`, lines 192–402:

1. **Matrix Bregman divergences and convexity properties** (`preconditioning.tex:205-222`):
   indiscernibility, nonnegativity, and left-argument convexity (and strict convexity) for
   `logDetDiv`, `vonNeumannDiv`, and the squared Frobenius divergence `‖X - Y‖ ^ 2`.
2. **Eigenvector-overlap spectral identities (`cor:divergence_scalar_eigs`, `eq:divergence`)**
   and concrete `Fin 2` complex and `Fin 3` real counterexamples showing that literal
   `(vᵢᴴ uⱼ)²` in `eq:divergence` fails both over `ℂ` (non-real/negative overlap squares) and
   over `ℝ` (transposed indices vs `|uᵢᵀ vⱼ|²` for non-symmetric doubly stochastic overlaps).
3. **Congruence invariance (Proposition 1, `prop:bregman_invariance`,
   `eq:scaled_invariance_property`)**: invariance of `logDetDiv` under `Pᴴ * · * P` and
   reduction of `logDetDiv (scaledPrecond Q B r) S` to
   `logDetDiv (1 + (scaledMat Q B).truncatedSVD r) (1 + scaledMat Q B)`.
4. **Optimality of `scaledPrecond` (Theorem 1, `thm:whSS_minimiser`, `eq:whSS`,
   `eq:Bregman:whS`)**: simultaneous diagonalization of positive semidefinite `G` and
   `G.truncatedSVD r`, global minimality over `{X | X.PosSemidef ∧ X.rank ≤ r}`, exact divergence
   value, and generalized eigenvalue multiplicity characterization of `Ŝ_r⁻¹ S`.
5. **Subspace-projected optimality (Proposition 2)** (`preconditioning.tex:324-354`) for
   `vonNeumannDiv` and `logDetDiv`.
6. **Unscaled spectral overlap (Remark 1, `eq:Bregman_tildeS`) and dominance (Corollary 3,
   `corr:BregGeq`)**: `logDetDiv (scaledPrecond Q B r) S ≤ logDetDiv
   (nonscaledPrecond A B r) S`.

## Source correspondence

- `preconditioning.tex:205-222`: `logDetDiv_nonneg`, `logDetDiv_eq_zero_iff`,
  `convexOn_logDetDiv_left`, `vonNeumannDiv_nonneg`, `vonNeumannDiv_eq_zero_iff`,
  `convexOn_vonNeumannDiv_left`, `frobenius_norm_sub_sq_nonneg`,
  `frobenius_norm_sub_sq_eq_zero_iff`, `convexOn_frobenius_norm_sub_sq_left`.
- `preconditioning.tex:224-239` (`cor:divergence_scalar_eigs`, `eq:divergence`):
  `cor_divergence_scalar_eigs_logDet`, `cor_divergence_scalar_eigs_vonNeumann`,
  `cor_divergence_scalar_eigs_frobenius`,
  `finTwo_complex_divergence_overlap_counterexample`,
  `finThree_real_divergence_overlap_counterexample`.
- `preconditioning.tex:241-254` (`prop:bregman_invariance`, `eq:scaled_invariance_property`):
  `prop_bregman_invariance`, `scaled_invariance_property`.
- `preconditioning.tex:257-318` (`thm:whSS_minimiser`, `eq:whSS`, `eq:Bregman:whS`):
  `thm_whSS_minimiser`, `logDetDiv_scaledPrecond_eq`,
  `precondCongruence_scaledPrecond_eigenvalues₀`, `charpoly_scaledPrecond_inv_mul_eq`,
  `roots_count_one_charpoly_scaledPrecond_inv_mul`,
  `roots_count_one_charpoly_scaledPrecond_inv_mul_of_le`.
- `preconditioning.tex:324-354` (Proposition 2): `topEigenvectors`,
  `posDef_topEigenvectors_mul_iff`, `prop_subspace_projected_optimality_vonNeumann`,
  `prop_subspace_projected_optimality_logDet`.
- `preconditioning.tex:359-401` (Remark 1 `eq:Bregman_tildeS`, `corr:BregGeq`):
  `nonscaledPrecond_eq_precondFromFactor`,
  `logDetDiv_nonscaledPrecond_eq_sum_eigenvalues`, `corr_BregGeq`.
-/

public section

noncomputable section

open Matrix PaperLib.Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### 1. Matrix Bregman Divergences and Core Convexity Properties -/

section BregmanProperties

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- The real subspace `hermitianSet n 𝕜` of Hermitian matrices is convex. -/
theorem convex_hermitianSet : Convex ℝ (hermitianSet n 𝕜) := by
  rw [hermitianSet_def]
  intro X hX Y hY a b _ _ _
  simp only [Set.mem_ofPred_eq, IsHermitian] at hX hY ⊢
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
    hX, hY]

/-- The cone `posSemidefSet n 𝕜` of Hermitian positive semidefinite matrices is convex. -/
theorem convex_posSemidefSet : Convex ℝ (posSemidefSet n 𝕜) := by
  rw [posSemidefSet_def]
  exact fun _ hX _ hY _ _ ha hb _ ↦ (hX.smul ha).add (hY.smul hb)

/-- The cone `posDefSet n 𝕜` of Hermitian positive definite matrices is convex. -/
theorem convex_posDefSet : Convex ℝ (posDefSet n 𝕜) := by
  rw [posDefSet_def]
  intro X hX Y hY a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hY
  · rcases hb.eq_or_lt with rfl | hb'
    · simpa [show a = 1 by linarith] using hX
    · exact (hX.smul ha').add (hY.smul hb')

variable [Fintype n] [DecidableEq n]

/-- Nonnegativity of `logDetDiv` on `posDefSet n 𝕜` (`preconditioning.tex:220`). -/
theorem logDetDiv_nonneg {X Y : Matrix n n 𝕜} (hX : X ∈ posDefSet n 𝕜)
    (hY : Y ∈ posDefSet n 𝕜) : 0 ≤ logDetDiv X Y :=
  PaperLib.Matrix.PosDef.logDetDiv_nonneg (mem_posDefSet_iff.mp hX) (mem_posDefSet_iff.mp hY)

/-- Indiscernibility of `logDetDiv` on `posDefSet n 𝕜` (`preconditioning.tex:219`). -/
theorem logDetDiv_eq_zero_iff {X Y : Matrix n n 𝕜} (hX : X ∈ posDefSet n 𝕜)
    (hY : Y ∈ posDefSet n 𝕜) : logDetDiv X Y = 0 ↔ X = Y :=
  PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff (mem_posDefSet_iff.mp hX) (mem_posDefSet_iff.mp hY)

/-- Left-argument strict convexity of `logDetDiv` on `posDefSet n 𝕜`. -/
theorem strictConvexOn_logDetDiv_left {Y : Matrix n n 𝕜} (hY : Y ∈ posDefSet n 𝕜) :
    StrictConvexOn ℝ (posDefSet n 𝕜) (fun X ↦ logDetDiv X Y) := by
  rw [posDefSet_def]
  exact (mem_posDefSet_iff.mp hY).strictConvexOn_logDetDiv_left

/-- Left-argument convexity of `logDetDiv` on `posDefSet n 𝕜`
(`preconditioning.tex:221`). -/
theorem convexOn_logDetDiv_left {Y : Matrix n n 𝕜} (hY : Y ∈ posDefSet n 𝕜) :
    ConvexOn ℝ (posDefSet n 𝕜) (fun X ↦ logDetDiv X Y) :=
  (strictConvexOn_logDetDiv_left hY).convexOn

/-- Nonnegativity of `vonNeumannDiv` for positive semidefinite `X` and positive definite `Y`
(`preconditioning.tex:220`). -/
theorem vonNeumannDiv_nonneg {X Y : Matrix n n 𝕜} (hX : X ∈ posSemidefSet n 𝕜)
    (hY : Y ∈ posDefSet n 𝕜) : 0 ≤ vonNeumannDiv X Y :=
  (mem_posSemidefSet_iff.mp hX).vonNeumannDiv_nonneg (mem_posDefSet_iff.mp hY)

/-- Indiscernibility of `vonNeumannDiv` for positive semidefinite `X` and positive definite `Y`
(`preconditioning.tex:219`). -/
theorem vonNeumannDiv_eq_zero_iff {X Y : Matrix n n 𝕜} (hX : X ∈ posSemidefSet n 𝕜)
    (hY : Y ∈ posDefSet n 𝕜) : vonNeumannDiv X Y = 0 ↔ X = Y :=
  (mem_posSemidefSet_iff.mp hX).vonNeumannDiv_eq_zero_iff (mem_posDefSet_iff.mp hY)

/-- Left-argument convexity of `vonNeumannDiv` on `posSemidefSet n 𝕜`. -/
theorem convexOn_vonNeumannDiv_left_posSemidef (Y : Matrix n n 𝕜) :
    ConvexOn ℝ (posSemidefSet n 𝕜) (fun X ↦ vonNeumannDiv X Y) := by
  rw [posSemidefSet_def]
  refine ⟨fun _ hX _ hY _ _ ha hb _ ↦ (hX.smul ha).add (hY.smul hb), ?_⟩
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hX₁ hX₂
  have hconv := (concaveOn_vonNeumannEntropy (𝕜 := 𝕜) (n := n)).2 hX₁ hX₂ ha hb hab
  have hM : (a • X₁ + b • X₂).PosSemidef := (hX₁.smul ha).add (hX₂.smul hb)
  have hvn {A : Matrix n n 𝕜} (hA : A.PosSemidef) : vonNeumannDiv A Y =
      -A.vonNeumannEntropy - RCLike.re (A * cfc Real.log Y).trace -
        RCLike.re A.trace + RCLike.re Y.trace := by
    rw [vonNeumannDiv_def, hA.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
    simp only [trace_add, trace_sub, map_add, map_sub]
  have hlin1 : RCLike.re ((a • X₁ + b • X₂) * cfc Real.log Y).trace =
      a * RCLike.re (X₁ * cfc Real.log Y).trace + b * RCLike.re (X₂ * cfc Real.log Y).trace := by
    simp only [add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
  have hlin2 : RCLike.re (a • X₁ + b • X₂).trace =
      a * RCLike.re X₁.trace + b * RCLike.re X₂.trace := by
    simp only [trace_add, trace_smul, map_add, RCLike.smul_re]
  have hY_sum : a * RCLike.re Y.trace + b * RCLike.re Y.trace = RCLike.re Y.trace := by
    calc a * RCLike.re Y.trace + b * RCLike.re Y.trace
        = (a + b) * RCLike.re Y.trace := by ring
      _ = RCLike.re Y.trace := by rw [hab, one_mul]
  dsimp only
  rw [hvn hM, hvn hX₁, hvn hX₂, hlin1, hlin2]
  simp only [smul_eq_mul] at hconv ⊢
  linarith

/-- Left-argument convexity of `vonNeumannDiv` on `posDefSet n 𝕜`
(`preconditioning.tex:221`). -/
theorem convexOn_vonNeumannDiv_left (Y : Matrix n n 𝕜) :
    ConvexOn ℝ (posDefSet n 𝕜) (fun X ↦ vonNeumannDiv X Y) :=
  (convexOn_vonNeumannDiv_left_posSemidef Y).subset
    (fun _ hX ↦ mem_posSemidefSet_iff.mpr (mem_posDefSet_iff.mp hX).posSemidef)
    convex_posDefSet

open scoped Matrix.Norms.Frobenius in
/-- Identification of the squared Frobenius norm `‖A‖ ^ 2` with `RCLike.re (Aᴴ * A).trace`. -/
theorem frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self (A : Matrix n n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]; simp only [Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  have htr : RCLike.re (Aᴴ * A).trace = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact hsq.trans htr.symm

open scoped Matrix.Norms.Frobenius in
/-- Nonnegativity of the squared Frobenius divergence (`preconditioning.tex:220`). -/
theorem frobenius_norm_sub_sq_nonneg (X Y : Matrix n n 𝕜) : 0 ≤ ‖X - Y‖ ^ 2 := sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Indiscernibility of the squared Frobenius divergence (`preconditioning.tex:219`). -/
theorem frobenius_norm_sub_sq_eq_zero_iff (X Y : Matrix n n 𝕜) : ‖X - Y‖ ^ 2 = 0 ↔ X = Y := by
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

open scoped Matrix.Norms.Frobenius in
/-- Left-argument convexity of the squared Frobenius divergence on all matrices
(`preconditioning.tex:221`). -/
theorem convexOn_frobenius_norm_sub_sq_left (Y : Matrix n n 𝕜) :
    ConvexOn ℝ Set.univ (fun X : Matrix n n 𝕜 ↦ ‖X - Y‖ ^ 2) := by
  refine ⟨convex_univ, fun X₁ _ X₂ _ a b ha hb hab ↦ ?_⟩
  have hdiff : (a • X₁ + b • X₂) - Y = a • (X₁ - Y) + b • (X₂ - Y) := by
    calc (a • X₁ + b • X₂) - Y = (a • X₁ + b • X₂) - (a + b) • Y := by rw [hab, one_smul]
      _ = a • (X₁ - Y) + b • (X₂ - Y) := by module
  have hnorm : ‖(a • X₁ + b • X₂) - Y‖ ≤ a * ‖X₁ - Y‖ + b * ‖X₂ - Y‖ := by
    rw [hdiff]
    exact (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hquad : (a * ‖X₁ - Y‖ + b * ‖X₂ - Y‖) ^ 2 ≤ a * ‖X₁ - Y‖ ^ 2 + b * ‖X₂ - Y‖ ^ 2 := by
    have hmul : (a * ‖X₁ - Y‖ + b * ‖X₂ - Y‖) ^ 2 =
        (a + b) * (a * ‖X₁ - Y‖ ^ 2 + b * ‖X₂ - Y‖ ^ 2) - a * b * (‖X₁ - Y‖ - ‖X₂ - Y‖) ^ 2 := by
      ring
    rw [hmul, hab, one_mul]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖X₁ - Y‖ - ‖X₂ - Y‖))]
  simpa only [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hquad

open scoped Matrix.Norms.Frobenius in
/-- Left-argument convexity of the squared Frobenius divergence on `hermitianSet n 𝕜`. -/
theorem convexOn_frobenius_norm_sub_sq_left_hermitian (Y : Matrix n n 𝕜) :
    ConvexOn ℝ (hermitianSet n 𝕜) (fun X : Matrix n n 𝕜 ↦ ‖X - Y‖ ^ 2) :=
  (convexOn_frobenius_norm_sub_sq_left Y).subset (Set.subset_univ _) convex_hermitianSet

end BregmanProperties

/-! ### 2. Spectral Overlap Identities (Corollary 2) and Counterexamples -/

section SpectralOverlapAndCounterexamples

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_logDetDiv_eq_sum_eigenvalues {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y =
      ∑ i, ∑ j, ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.1.eigenvalues i / hY.1.eigenvalues j -
          Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j) - 1) := by
  let w : n → n → ℝ := fun i j ↦ ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have htr : RCLike.re (X * Y⁻¹).trace =
      ∑ i, ∑ j, w i j * (hX.1.eigenvalues i / hY.1.eigenvalues j) := by
    have hmul : X * Y⁻¹ = cfc (fun x : ℝ ↦ x) X * cfc (fun y : ℝ ↦ y⁻¹) Y := by
      rw [cfc_id' ℝ X hX.1.isSelfAdjoint, cfc_ringInverse_id Y hY.isUnit hY.1.isSelfAdjoint,
        ← nonsing_inv_eq_ringInverse]
    rw [hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, div_eq_mul_inv]
    ring
  have hlogX : Real.log (RCLike.re X.det) =
      ∑ i, ∑ j, w i j * Real.log (hX.1.eigenvalues i) := by
    have hmul : cfc Real.log X = cfc Real.log X * cfc (fun _ : ℝ ↦ (1 : ℝ)) Y := by
      rw [cfc_const_one ℝ Y hY.1.isSelfAdjoint, mul_one]
    have hre : Real.log (RCLike.re X.det) = RCLike.re (cfc Real.log X).trace := by
      rw [PaperLib.Matrix.PosDef.re_det_eq_prod_eigenvalues hX,
        Real.log_prod fun i _ ↦ (hX.eigenvalues_pos i).ne',
        hX.1.trace_cfc Real.log, map_sum]
      simp only [RCLike.ofReal_re]
    rw [hre, hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, mul_one]
    ring
  have hlogY : Real.log (RCLike.re Y.det) =
      ∑ i, ∑ j, w i j * Real.log (hY.1.eigenvalues j) := by
    have hmul : cfc Real.log Y = cfc (fun _ : ℝ ↦ (1 : ℝ)) X * cfc Real.log Y := by
      rw [cfc_const_one ℝ X hX.1.isSelfAdjoint, one_mul]
    have hre : Real.log (RCLike.re Y.det) = RCLike.re (cfc Real.log Y).trace := by
      rw [PaperLib.Matrix.PosDef.re_det_eq_prod_eigenvalues hY,
        Real.log_prod fun j _ ↦ (hY.eigenvalues_pos j).ne',
        hY.1.trace_cfc Real.log, map_sum]
      simp only [RCLike.ofReal_re]
    rw [hre, hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, one_mul]
    ring
  have hcard : (Fintype.card n : ℝ) = ∑ i : n, ∑ j : n, w i j := by
    have hmul : (1 : Matrix n n 𝕜) =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) X * cfc (fun _ : ℝ ↦ (1 : ℝ)) Y := by
      rw [cfc_const_one ℝ X hX.1.isSelfAdjoint, cfc_const_one ℝ Y hY.1.isSelfAdjoint, mul_one]
    have hre : (Fintype.card n : ℝ) = RCLike.re (1 : Matrix n n 𝕜).trace := by
      rw [trace_one, RCLike.natCast_re]
    rw [hre, hmul, hX.1.re_trace_cfc_mul_cfc hY.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, one_mul, mul_one]
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX hY, htr, hlogX, hlogY, hcard]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_div (hX.eigenvalues_pos i).ne' (hY.eigenvalues_pos j).ne']
  dsimp only [w]
  ring

/-- **Corrected spectral overlap formula (`cor:divergence_scalar_eigs`, `eq:divergence`) for
LogDet**: spectral overlap formula with squared modulus weights `‖⟪uᵢ, vⱼ⟫‖ ^ 2`. -/
theorem cor_divergence_scalar_eigs_logDet {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    logDetDiv X Y =
      ∑ i, ∑ j, ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.1.eigenvalues i / hY.1.eigenvalues j -
          Real.log (hX.1.eigenvalues i / hY.1.eigenvalues j) - 1) :=
  posDef_logDetDiv_eq_sum_eigenvalues hX hY

/-- **Corrected spectral overlap formula (`cor:divergence_scalar_eigs`, `eq:divergence`) for von
Neumann**: spectral overlap formula written in the paper's
`λᵢ log λᵢ - λᵢ log θⱼ - λᵢ + θⱼ` form. -/
theorem cor_divergence_scalar_eigs_vonNeumann {X Y : Matrix n n 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    vonNeumannDiv X Y =
      ∑ i, ∑ j, ‖⟪hX.1.eigenvectorBasis i, hY.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i) -
          hX.1.eigenvalues i * Real.log (hY.1.eigenvalues j) -
          hX.1.eigenvalues i + hY.1.eigenvalues j) := by
  rw [hX.vonNeumannDiv_eq_sum_eigenvalues hY]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [Real.log_div hpos.ne' (hY.eigenvalues_pos j).ne']
    ring

open scoped Matrix.Norms.Frobenius in
/-- **Corrected spectral overlap formula (`cor:divergence_scalar_eigs`, `eq:divergence`) for
Frobenius**: `‖X - Y‖ ^ 2 = ∑ i, ∑ j, ‖⟪uᵢ, vⱼ⟫‖ ^ 2 * (λᵢ(X) - λⱼ(Y)) ^ 2`. -/
theorem cor_divergence_scalar_eigs_frobenius {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ‖X - Y‖ ^ 2 =
      ∑ i, ∑ j, ‖⟪hX.eigenvectorBasis i, hY.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (hX.eigenvalues i - hY.eigenvalues j) ^ 2 := by
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
  exact hX.re_trace_sub_sq_eq_sum_eigenvalues hY

private lemma isUnit_of_conjTranspose_mul_self_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : Uᴴ * U = 1) : IsUnit U :=
  (isUnit_iff_isUnit_det U).mpr (isUnit_det_of_left_inverse hU)

/-- **`Fin 2` complex counterexample to literal `(vᵢᴴ uⱼ)²` in `preconditioning.tex:234-236`**:
there exist positive definite `2 × 2` complex matrices `X = U diag(λ) Uᴴ`, `Y = V diag(θ) Vᴴ` with
unitary `U, V` such that `(v₀ᴴ u₀)²` is non-real (`im ≠ 0`), a second unitary pair has
`(v'₀ᴴ u'₁)²` real and strictly negative, and all three literal complex `eq:divergence` sums
have strictly positive imaginary part and therefore fail to equal the real divergences. -/
theorem finTwo_complex_divergence_overlap_counterexample :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (lam theta : Fin 2 → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 < lam i) ∧ (∀ j, 0 < theta j) ∧
        let X := U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ
        let Y := V * diagonal (fun j ↦ (theta j : ℂ)) * Vᴴ
        X.PosDef ∧ Y.PosDef ∧
          ((star (Matrix.col V 0) ⬝ᵥ Matrix.col U 0) ^ 2).im ≠ 0 ∧
          (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
            ((lam i / theta j - Real.log (lam i / theta j) - 1 : ℝ) : ℂ)) ≠
              (logDetDiv X Y : ℂ) ∧
          (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
            ((lam i * Real.log (lam i) - lam i * Real.log (theta j) -
              lam i + theta j : ℝ) : ℂ)) ≠
              (vonNeumannDiv X Y : ℂ) ∧
          (open scoped Matrix.Norms.Frobenius in
            (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
              (((lam i - theta j) ^ 2 : ℝ) : ℂ)) ≠ (‖X - Y‖ ^ 2 : ℂ)) ∧
          ∃ (U' V' : Matrix (Fin 2) (Fin 2) ℂ), U'ᴴ * U' = 1 ∧ V'ᴴ * V' = 1 ∧
            ((star (Matrix.col V' 0) ⬝ᵥ Matrix.col U' 1) ^ 2).im = 0 ∧
            ((star (Matrix.col V' 0) ⬝ᵥ Matrix.col U' 1) ^ 2).re < 0 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(3 + 4 * Complex.I) / 5, 1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := (1 / 5 : ℂ) • Matrix.of ![![3, 4], ![-4, 3]]
  let lam : Fin 2 → ℝ := ![4, 1]
  let theta : Fin 2 → ℝ := ![2, 1]
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]; norm_num
  have hV : Vᴴ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have htheta : ∀ j, 0 < theta j := fun j ↦ by fin_cases j <;> norm_num [theta]
  have hconj_pd {M : Matrix (Fin 2) (Fin 2) ℂ} {d : Fin 2 → ℝ} (hM : Mᴴ * M = 1)
      (hd : ∀ i, 0 < d i) : (M * diagonal (fun i ↦ (d i : ℂ)) * Mᴴ).PosDef := by
    have hD : (diagonal (fun i ↦ (d i : ℂ))).PosDef :=
      posDef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_pos.mpr (hd i)
    have hM' : IsUnit Mᴴ := (isUnit_iff_isUnit_det _).mpr <| by
      simpa [det_conjTranspose] using
        ((isUnit_iff_isUnit_det M).mp (isUnit_of_conjTranspose_mul_self_eq_one hM)).star
    simpa [conjTranspose_conjTranspose] using
      hD.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hM')
  have hw : (star (Matrix.col V 0) ⬝ᵥ Matrix.col U 0) ^ 2 = (-63 + 216 * Complex.I) / 625 ∧
      (star (Matrix.col V 0) ⬝ᵥ Matrix.col U 1) ^ 2 = (16 / 25 : ℂ) ∧
      (star (Matrix.col V 1) ⬝ᵥ Matrix.col U 0) ^ 2 = (-112 + 384 * Complex.I) / 625 ∧
      (star (Matrix.col V 1) ⬝ᵥ Matrix.col U 1) ^ 2 = (9 / 25 : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp [U, V, dotProduct, Matrix.col, Fin.sum_univ_two, Complex.ext_iff, sq, Complex.mul_re,
        Complex.mul_im, map_inv₀, map_ofNat]; norm_num)
  have him00 : ((star (Matrix.col V 0) ⬝ᵥ Matrix.col U 0) ^ 2).im ≠ 0 := by rw [hw.1]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    rw [Real.exp_neg] at h
    have hexp : Real.exp (1 / 2 : ℝ) < 2 :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have h12 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have him_ld : (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
      ((lam i / theta j - Real.log (lam i / theta j) - 1 : ℝ) : ℂ)).im ≠ 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      lam, theta, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.log ((4 : ℝ) / 2) = Real.log 2 by norm_num, h12]; norm_num; linarith
  have him_vn : (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
      ((lam i * Real.log (lam i) - lam i * Real.log (theta j) -
        lam i + theta j : ℝ) : ℂ)).im ≠ 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      lam, theta, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h4, Real.log_one]; norm_num; linarith
  have him_fr : (∑ i, ∑ j, (star (Matrix.col V i) ⬝ᵥ Matrix.col U j) ^ 2 *
      (((lam i - theta j) ^ 2 : ℝ) : ℂ)).im ≠ 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    simp [lam, theta]; norm_num
  let U' : Matrix (Fin 2) (Fin 2) ℂ := 1
  let V' : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 5 : ℂ) • Matrix.of ![![3, 4 * Complex.I], ![4 * Complex.I, 3]]
  have hU' : U'ᴴ * U' = 1 := by simp [U']
  have hV' : V'ᴴ * V' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V', Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hw01'_eq : (star (Matrix.col V' 0) ⬝ᵥ Matrix.col U' 1) ^ 2 = (-16 / 25 : ℂ) := by
    simp [U', V', dotProduct, Matrix.col, Fin.sum_univ_two, Complex.ext_iff, sq, Complex.mul_re,
      Complex.mul_im, map_inv₀, map_ofNat]; norm_num
  refine ⟨U, V, lam, theta, hU, hV, hlam, htheta, hconj_pd hU hlam, hconj_pd hV htheta, him00,
    fun h ↦ him_ld (by rw [h, Complex.ofReal_im]),
    fun h ↦ him_vn (by rw [h, Complex.ofReal_im]), ?_, U', V', hU', hV',
    by rw [hw01'_eq]; norm_num, by rw [hw01'_eq]; norm_num⟩
  open scoped Matrix.Norms.Frobenius in
  exact fun h ↦ him_fr (by rw [h, ← Complex.ofReal_pow, Complex.ofReal_im])

/-- **`Fin 3` real counterexample to literal `(vᵢᵀ uⱼ)²` in `preconditioning.tex:234-236`**:
for `U = (1/3) • !![2, 2, 1; 1, -2, 2; -2, 1, 2]`, `V = 1`, `λ = ![4, 2, 1]`, `θ = ![1, 1, 4]`,
the squared overlap matrix `Wᵢⱼ = (uᵢᵀ vⱼ)²` is doubly stochastic and non-symmetric (`W ≠ Wᵀ`),
so the literal transposed sums in `eq:divergence` differ strictly from `logDetDiv X Y`,
`vonNeumannDiv X Y`, and squared Frobenius divergence `‖X - Y‖ ^ 2`. -/
theorem finThree_real_divergence_overlap_counterexample :
    ∃ (U V : Matrix (Fin 3) (Fin 3) ℝ) (lam theta : Fin 3 → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ (∀ j, 0 < theta j) ∧
        let X := U * diagonal lam * Uᵀ
        let Y := V * diagonal theta * Vᵀ
        let W : Matrix (Fin 3) (Fin 3) ℝ :=
          Matrix.of fun i j ↦ (Matrix.col U i ⬝ᵥ Matrix.col V j) ^ 2
        X.PosDef ∧ Y.PosDef ∧ W ∈ doublyStochastic ℝ (Fin 3) ∧ W ≠ Wᵀ ∧
          (∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 *
            (lam i / theta j - Real.log (lam i / theta j) - 1)) ≠
              logDetDiv X Y ∧
          (∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 *
            (lam i * Real.log (lam i) - lam i * Real.log (theta j) - lam i + theta j)) ≠
              vonNeumannDiv X Y ∧
          (open scoped Matrix.Norms.Frobenius in
            (∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 * (lam i - theta j) ^ 2) ≠
              ‖X - Y‖ ^ 2) := by
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 3 : ℝ) • Matrix.of ![![2, 2, 1], ![1, -2, 2], ![-2, 1, 2]]
  let V : Matrix (Fin 3) (Fin 3) ℝ := 1
  let lam : Fin 3 → ℝ := ![4, 2, 1]
  let theta : Fin 3 → ℝ := ![1, 1, 4]
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hV : Vᵀ * V = 1 := by simp [V]
  have hUU : U * Uᵀ = 1 := _root_.mul_eq_one_comm.mp hU
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have htheta : ∀ j, 0 < theta j := fun j ↦ by fin_cases j <;> norm_num [theta]
  let X := U * diagonal lam * Uᵀ
  let Y := V * diagonal theta * Vᵀ
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (Matrix.col U i ⬝ᵥ Matrix.col V j) ^ 2
  have hX_pd : X.PosDef := by
    have hD : (diagonal lam).PosDef := posDef_diagonal_iff.mpr hlam
    have hUT : IsUnit Uᵀ := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hU)
    simpa [X, conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hUT)
  have hY_pd : Y.PosDef := by simpa [Y, V] using posDef_diagonal_iff.mpr htheta
  have hW_vals : W = (1 / 9 : ℝ) • Matrix.of ![![4, 1, 4], ![4, 4, 1], ![1, 4, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, U, V, Matrix.col, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum, hW_vals]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  have hW_ne : W ≠ Wᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; rw [hW_vals] at h01; simp at h01
  have hW_sym : ∀ i j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 = W j i := fun i j ↦ by
    simp [W, dotProduct_comm]
  have hX_true : X = (1 / 9 : ℝ) • Matrix.of ![![25, 2, -10], ![2, 16, -8], ![-10, -8, 22]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, U, lam, vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hY_eq : Y = diagonal theta := by simp [Y, V]
  have hYinv : Y⁻¹ = diagonal ![(1 : ℝ), 1, 1 / 4] := by
    rw [hY_eq]; refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [theta, Matrix.mul_apply, Fin.sum_univ_three]
  have hXY_tr : (X * Y⁻¹).trace = 31 / 6 := by
    rw [hX_true, hYinv]; simp [Matrix.trace, vecMul, dotProduct, Fin.sum_univ_three]; norm_num
  have hXY_det : (X * Y⁻¹).det = 2 := by
    have hUdet : U.det * Uᵀ.det = 1 := by rw [← det_mul, hUU, det_one]
    have hXdet : X.det = 8 := by
      rw [show X = U * diagonal lam * Uᵀ from rfl, det_mul, det_mul,
        mul_comm (U.det * (diagonal lam).det), ← mul_assoc, mul_comm Uᵀ.det U.det, hUdet,
        one_mul, det_diagonal, Fin.prod_univ_three]; norm_num [lam]
    have hYdet : Y.det = 4 := by
      rw [hY_eq, det_diagonal, Fin.prod_univ_three]; norm_num [theta]
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hXdet, hYdet]; norm_num
  have hLD_true : logDetDiv X Y = 13 / 6 - Real.log 2 := by
    rw [logDetDiv_def, RCLike.re_to_real, RCLike.re_to_real, hXY_tr, hXY_det,
      Fintype.card_fin]; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hLD_lit : ∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 *
      (lam i / theta j - Real.log (lam i / theta j) - 1) = 8 / 3 - Real.log 2 := by
    simp_rw [hW_sym, hW_vals, Fin.sum_univ_three]
    simp only [lam, theta, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, one_div]; norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_div one_ne_zero (by norm_num),
      Real.log_one, h4]; ring
  have hcfc_diag : ∀ d : Fin 3 → ℝ,
      cfc Real.log (diagonal d) = diagonal (fun i ↦ Real.log (d i)) := fun d ↦ by
    refine toEuclideanLin.injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k ↦ ?_)
    have hdh : (diagonal d).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    have heig (g : Fin 3 → ℝ) :
        toEuclideanLin (diagonal g) (EuclideanSpace.basisFun (Fin 3) ℝ k) =
          g k • EuclideanSpace.basisFun (Fin 3) ℝ k := by
      ext a; simp [toEuclideanLin, toLpLin_apply, mul_ite]
    simpa only [OrthonormalBasis.coe_toBasis, RCLike.ofReal_real_eq_id, id_eq, heig] using
      hdh.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (heig d)
  have hVN_true : vonNeumannDiv X Y = (46 / 9 : ℝ) * Real.log 2 - 1 := by
    have hdh : (diagonal lam).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    have hXU : X * U = U * diagonal lam := by
      rw [show X = U * diagonal lam * Uᵀ from rfl, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hcfcX : cfc Real.log X = U * diagonal (fun i ↦ Real.log (lam i)) * Uᵀ := by
      calc cfc Real.log X = cfc Real.log X * (U * Uᵀ) := by rw [hUU, Matrix.mul_one]
        _ = (cfc Real.log X * U) * Uᵀ := by rw [Matrix.mul_assoc]
        _ = U * cfc Real.log (diagonal lam) * Uᵀ := by
            rw [hX_pd.isHermitian.cfc_mul_eq_mul_cfc hdh hXU Real.log]
        _ = U * diagonal (fun i ↦ Real.log (lam i)) * Uᵀ := by rw [hcfc_diag]
    have hXlogX : (X * cfc Real.log X).trace = 10 * Real.log 2 := by
      rw [hcfcX]
      calc (U * diagonal lam * Uᵀ * (U * diagonal (fun i ↦ Real.log (lam i)) * Uᵀ)).trace
          = (U * (diagonal lam * ((Uᵀ * U) * diagonal (fun i ↦ Real.log (lam i)))) * Uᵀ).trace :=
              by simp only [Matrix.mul_assoc]
        _ = (diagonal lam * diagonal (fun i ↦ Real.log (lam i))).trace := by
            rw [hU, Matrix.one_mul, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        _ = 10 * Real.log 2 := by
            rw [diagonal_mul_diagonal, trace_diagonal]
            simp [Fin.sum_univ_three, lam, h4, Real.log_one]; ring
    have hXlogY : (X * cfc Real.log Y).trace = (44 / 9 : ℝ) * Real.log 2 := by
      rw [hY_eq, hcfc_diag]
      calc (X * diagonal (fun j ↦ Real.log (theta j))).trace
          = ∑ j, X j j * Real.log (theta j) := by
              simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal]
        _ = (44 / 9 : ℝ) * Real.log 2 := by
            rw [hX_true, Fin.sum_univ_three]; simp [theta, Real.log_one, h4]; ring
    have hXtr : X.trace = 7 := by
      calc (U * diagonal lam * Uᵀ).trace = (Uᵀ * U * diagonal lam).trace := by
            rw [trace_mul_comm, ← Matrix.mul_assoc]
        _ = 7 := by
            rw [hU, Matrix.one_mul, trace_diagonal]; simp [Fin.sum_univ_three, lam]; norm_num
    have hYtr : Y.trace = 6 := by
      rw [hY_eq, trace_diagonal, Fin.sum_univ_three]; simp [theta]; norm_num
    rw [vonNeumannDiv_def, RCLike.re_to_real, trace_add, trace_sub, trace_sub,
      hXlogX, hXlogY, hXtr, hYtr]; ring
  have hVN_lit : ∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 *
      (lam i * Real.log (lam i) - lam i * Real.log (theta j) - lam i + theta j) =
      (58 / 9 : ℝ) * Real.log 2 - 1 := by
    simp_rw [hW_sym, hW_vals, Fin.sum_univ_three]; simp [lam, theta, Real.log_one, h4]; ring
  have hF_true : (open scoped Matrix.Norms.Frobenius in ‖X - Y‖ ^ 2) = 31 / 3 := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, RCLike.re_to_real,
      conjTranspose_eq_transpose_of_trivial, hX_true, hY_eq]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, theta]; norm_num
  have hF_lit : ∑ i, ∑ j, (Matrix.col V i ⬝ᵥ Matrix.col U j) ^ 2 * (lam i - theta j) ^ 2 =
      43 / 3 := by
    simp_rw [hW_sym, hW_vals, Fin.sum_univ_three]; simp [lam, theta]; norm_num
  refine ⟨U, V, lam, theta, hU, hV, hlam, htheta, hX_pd, hY_pd, hW_ds, hW_ne, ?_, ?_, ?_⟩
  · rw [hLD_lit, hLD_true]; norm_num
  · intro heq; rw [hVN_lit, hVN_true] at heq
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num); linarith
  · open scoped Matrix.Norms.Frobenius in
    rw [hF_lit, hF_true]; norm_num

end SpectralOverlapAndCounterexamples

/-! ### 3. Congruence Invariance (Proposition 1, `eq:scaled_invariance_property`) -/

section CongruenceInvariance

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Congruence invariance (`prop:bregman_invariance`)**: invariance of `logDetDiv` under
invertible congruence transformations `Z ↦ Pᴴ * Z * P`. -/
theorem prop_bregman_invariance {X Y P : Matrix n n 𝕜} (hY : Y.PosDef) (hP : IsUnit P) :
    logDetDiv X Y = logDetDiv (Pᴴ * X * P) (Pᴴ * Y * P) :=
  (logDetDiv_conjTranspose_mul_mul_of_isUnit hY.isUnit hP).symm

omit [Fintype n] in
/-- If `X.PosSemidef`, then `1 + X` is positive definite. -/
theorem posDef_one_add_of_posSemidef {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    (1 + X).PosDef :=
  PosDef.one.add_posSemidef hX

/-- If `IsUnit Q` and `X.PosSemidef`, then `precondFromFactor Q X` is positive definite. -/
theorem precondFromFactor_posDef {Q X : Matrix n n 𝕜} (hQ : IsUnit Q) (hX : X.PosSemidef) :
    (precondFromFactor Q X).PosDef := by
  rw [precondFromFactor_def, ← star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hQ).mpr (posDef_one_add_of_posSemidef hX)

private lemma isUnit_det_conjTranspose {Q : Matrix n n 𝕜} (hQ : IsUnit Q) : IsUnit Qᴴ.det :=
  (isUnit_iff_isUnit_det Qᴴ).mp (by rw [← star_eq_conjTranspose]; exact hQ.star)

private lemma mul_scaledMat_mul_conjTranspose {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    Q * scaledMat Q B * Qᴴ = B := by
  rw [scaledMat_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul, Matrix.mul_assoc,
    conjTranspose_nonsing_inv, nonsing_inv_mul Qᴴ (isUnit_det_conjTranspose hQ), Matrix.mul_one]

/-- Decomposition `Q * Qᴴ + B = precondFromFactor Q (scaledMat Q B)` for invertible `Q`. -/
theorem add_eq_precondFromFactor_scaledMat {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    Q * Qᴴ + B = precondFromFactor Q (scaledMat Q B) := by
  rw [precondFromFactor_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    mul_scaledMat_mul_conjTranspose hQ]

private lemma inv_add_mul_inv_conjTranspose {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    Q⁻¹ * (Q * Qᴴ + B) * Q⁻¹ᴴ = 1 + scaledMat Q B := by
  rw [add_eq_precondFromFactor_scaledMat hQ, precondFromFactor_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul,
    Matrix.mul_assoc, conjTranspose_nonsing_inv, mul_nonsing_inv Qᴴ (isUnit_det_conjTranspose hQ),
    Matrix.mul_one]

/-- Reduction of `logDetDiv (precondFromFactor Q X) (Q * Qᴴ + B)` to
`logDetDiv (1 + X) (1 + scaledMat Q B)`. -/
theorem logDetDiv_precondFromFactor_eq {Q X B : Matrix n n 𝕜}
    (hQ : IsUnit Q) (hB : B.PosSemidef) :
    logDetDiv (precondFromFactor Q X) (Q * Qᴴ + B) =
      logDetDiv (1 + X) (1 + scaledMat Q B) := by
  rw [add_eq_precondFromFactor_scaledMat hQ, precondFromFactor_def, precondFromFactor_def]
  exact logDetDiv_mul_mul_conjTranspose_of_isUnit
    (posDef_one_add_of_posSemidef (posSemidef_scaledMat Q hB)).isUnit hQ

/-- **Scaled congruence reduction (`eq:scaled_invariance_property`,
`preconditioning.tex:251-253`)**: `logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B)` equals
`logDetDiv (1 + (scaledMat Q B).truncatedSVD r) (1 + scaledMat Q B)`. -/
theorem scaled_invariance_property {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (r : ℕ) :
    logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B) =
      logDetDiv (1 + (scaledMat Q B).truncatedSVD r) (1 + scaledMat Q B) := by
  rw [scaledPrecond_eq_precondFromFactor, logDetDiv_precondFromFactor_eq hQ hB]

end CongruenceInvariance

/-! ### 4. Optimality of `scaledPrecond` (Theorem 1, `eq:whSS`, `eq:Bregman:whS`) -/

section ScaledOptimality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace 𝕜 n) :
    (1 : Matrix n n 𝕜).toEuclideanLin v = v := by simp [toEuclideanLin, toLpLin_one]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [toEuclideanLin, toLpLin_mul_same]

private lemma posSemidef_toEuclideanLin_rightSingularBasis {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    G.toEuclideanLin (G.toEuclideanLin.rightSingularBasis i) =
      ((G.toEuclideanLin.singularValues i : ℝ) : 𝕜) •
        G.toEuclideanLin.rightSingularBasis i := by
  let L := G.toEuclideanLin; let v := L.rightSingularBasis; let μ : ℝ := L.singularValues i
  rcases (L.singularValues_nonneg i).eq_or_lt with hμ0 | hμpos
  · have h0 : L (v i) = 0 := norm_eq_zero.mp (by rw [L.norm_apply_rightSingularBasis i, ← hμ0])
    simp [L, v, h0, ← hμ0]
  · have hadj : LinearMap.adjoint L = L := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, hG.isHermitian.eq]
    have hsq : L (L (v i)) = ((μ ^ 2 : ℝ) : 𝕜) • v i := by
      simpa only [LinearMap.comp_apply, hadj] using L.adjoint_comp_self_rightSingularBasis i
    set w := L (v i) - (μ : 𝕜) • v i
    have hLw : L w + (μ : 𝕜) • w = 0 := by
      simp only [w, map_sub, map_smul, hsq, RCLike.ofReal_pow]; module
    have hre : RCLike.re ⟪w, L w⟫_𝕜 + μ * ‖w‖ ^ 2 = 0 := by
      have h0 : RCLike.re ⟪w, L w + (μ : 𝕜) • w⟫_𝕜 = 0 := by rw [hLw, inner_zero_right, map_zero]
      rwa [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_add,
        RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
    have hw_nn : 0 ≤ RCLike.re ⟪w, L w⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact (RCLike.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg w.ofLp)).1
    have hsq0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

private def rightSingularBasisCard (G : Matrix n n 𝕜) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  G.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)

private lemma rightSingularBasisCard_apply (G : Matrix n n 𝕜) (i : Fin (Fintype.card n)) :
    rightSingularBasisCard G i =
      G.toEuclideanLin.rightSingularBasis ((finCongr finrank_euclideanSpace).symm i) :=
  OrthonormalBasis.reindex_apply _ _ _

private lemma eigenvalues₀_eq_of_orthonormalBasis {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {μ : Fin (Fintype.card n) → ℝ} (hμ : Antitone μ)
    (hb : ∀ i, A.toEuclideanLin (b i) = (μ i : 𝕜) • b i) : hA.eigenvalues₀ = μ := by
  rw [Matrix.IsHermitian.eigenvalues₀]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) b hμ hb

private lemma toEuclideanLin_truncatedSVD_rightSingularBasisCard {G : Matrix n n 𝕜}
    (hG : G.PosSemidef) (r : ℕ) (i : Fin (Fintype.card n)) :
    (G.truncatedSVD r).toEuclideanLin (rightSingularBasisCard G i) =
      ((if (i : ℕ) < r then G.toEuclideanLin.singularValues i else 0 : ℝ) : 𝕜) •
        rightSingularBasisCard G i := by
  let v := G.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < r}
  let j := (finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))).symm i
  have hj_val : (j : ℕ) = (i : ℕ) := rfl
  have htr : toEuclideanLin (G.truncatedSVD r) =
      G.toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[𝕜] _) := by
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  rw [rightSingularBasisCard_apply, htr, LinearMap.comp_apply]
  change G.toEuclideanLin (V.starProjection (v j)) = _
  by_cases hi : (i : ℕ) < r
  · have hmem : v j ∈ V := v.mem_spanIndices_of_mem (show (j : ℕ) < r from hj_val ▸ hi)
    rw [Submodule.starProjection_eq_self_iff.mpr hmem,
      posSemidef_toEuclideanLin_rightSingularBasis hG j, hj_val,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  · have horth : v j ∈ Vᗮ :=
      v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem (show ¬ (j : ℕ) < r from hj_val ▸ hi)
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), RCLike.ofReal_zero, zero_smul]

private lemma eigenvalues₀_posSemidef_eq_singularValues {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hG.isHermitian.eigenvalues₀ i = G.toEuclideanLin.singularValues i := by
  have heq := eigenvalues₀_eq_of_orthonormalBasis hG.isHermitian (rightSingularBasisCard G)
    (fun _ _ h ↦ G.toEuclideanLin.singularValues_antitone h) fun j ↦ by
      rw [rightSingularBasisCard_apply]; exact posSemidef_toEuclideanLin_rightSingularBasis hG _
  exact congrFun heq i

private lemma eigenvalues₀_truncatedSVD {G : Matrix n n 𝕜} (hG : G.PosSemidef) (r : ℕ)
    (i : Fin (Fintype.card n)) :
    (posSemidef_truncatedSVD hG r).isHermitian.eigenvalues₀ i =
      if (i : ℕ) < r then hG.isHermitian.eigenvalues₀ i else 0 := by
  let ν : Fin (Fintype.card n) → ℝ :=
    fun j ↦ if (j : ℕ) < r then G.toEuclideanLin.singularValues j else 0
  have hanti : Antitone ν := fun a b hab ↦ by
    dsimp only [ν]
    split_ifs with hb ha ha
    · exact G.toEuclideanLin.singularValues_antitone hab
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
    · exact G.toEuclideanLin.singularValues_nonneg a
    · exact le_rfl
  have heq := eigenvalues₀_eq_of_orthonormalBasis (posSemidef_truncatedSVD hG r).isHermitian
    (rightSingularBasisCard G) hanti (toEuclideanLin_truncatedSVD_rightSingularBasisCard hG r)
  rw [congrFun heq i]; simp only [ν, eigenvalues₀_posSemidef_eq_singularValues hG]

private lemma eigenvalues₀_one_add {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (posDef_one_add_of_posSemidef hX).isHermitian.eigenvalues₀ i =
      1 + hX.isHermitian.eigenvalues₀ i := by
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))
  have hanti : Antitone (fun j ↦ 1 + hX.isHermitian.eigenvalues₀ j) := fun _ _ hab ↦ by
    dsimp only; linarith [hX.isHermitian.eigenvalues₀_antitone hab]
  have hb : ∀ j, (1 + X).toEuclideanLin (b j) =
      ((1 + hX.isHermitian.eigenvalues₀ j : ℝ) : 𝕜) • b j := fun j ↦ by
    have hXj : X.toEuclideanLin (b j) = (hX.isHermitian.eigenvalues₀ j : 𝕜) • b j := by
      rw [Matrix.IsHermitian.eigenvalues₀]
      exact hsym.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) j
    rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, hXj, RCLike.ofReal_add,
      RCLike.ofReal_one, add_smul, one_smul]
  exact congrFun (eigenvalues₀_eq_of_orthonormalBasis
    (posDef_one_add_of_posSemidef hX).isHermitian b hanti hb) i

private lemma re_trace_of_eigenbasis {M : Matrix n n 𝕜}
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {d : Fin (Fintype.card n) → ℝ} (hb : ∀ i, M.toEuclideanLin (b i) = (d i : 𝕜) • b i) :
    RCLike.re M.trace = ∑ i, d i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  obtain ⟨U, hU, hk⟩ := exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner M (b.reindex e)
  have htr : M.trace = ∑ k, ⟪(b.reindex e) k, M.toEuclideanLin ((b.reindex e) k)⟫_𝕜 := by
    calc M.trace = (star U * U * M).trace := by rw [Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
      _ = (star U * (U * M)).trace := by rw [Matrix.mul_assoc]
      _ = (U * M * star U).trace := trace_mul_comm _ _
      _ = ∑ k, ⟪(b.reindex e) k, M.toEuclideanLin ((b.reindex e) k)⟫_𝕜 :=
          Finset.sum_congr rfl fun k _ ↦ hk k
  rw [htr]; simp only [OrthonormalBasis.reindex_apply]; rw [← Equiv.sum_comp e.symm]
  simp only [hb, inner_smul_right, b.inner_eq_one, mul_one, ← RCLike.ofReal_sum, RCLike.ofReal_re]

private lemma det_one_add_posSemidef {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    RCLike.re (1 + X).det = ∏ i : Fin (Fintype.card n), (1 + hX.isHermitian.eigenvalues₀ i) := by
  have heig (i : Fin (Fintype.card n)) :
      (posDef_one_add_of_posSemidef hX).isHermitian.eigenvalues
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i) =
        1 + hX.isHermitian.eigenvalues₀ i := by
    rw [IsHermitian.eigenvalues_apply_equivOfCardEq, eigenvalues₀_one_add hX]
  rw [(posDef_one_add_of_posSemidef hX).isHermitian.det_eq_prod_eigenvalues,
    ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
  simp only [heig, ← RCLike.ofReal_prod, RCLike.ofReal_re]

private lemma log_det_one_add_sub {A G : Matrix n n 𝕜} (hA : A.PosSemidef) (hG : G.PosSemidef) :
    Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + G).det) =
      ∑ i, Real.log ((1 + hA.isHermitian.eigenvalues₀ i) /
        (1 + hG.isHermitian.eigenvalues₀ i)) := by
  rw [det_one_add_posSemidef hA, det_one_add_posSemidef hG,
    Real.log_prod fun i _ ↦ by linarith [hA.eigenvalues₀_nonneg i],
    Real.log_prod fun i _ ↦ by linarith [hG.eigenvalues₀_nonneg i], ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Real.log_div
    (by linarith [hA.eigenvalues₀_nonneg i]) (by linarith [hG.eigenvalues₀_nonneg i])).symm

private lemma rank_scaledMat_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    (scaledMat Q B).rank = B.rank := by
  refine le_antisymm ?_ ?_
  · rw [scaledMat_def]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · nth_rewrite 1 [← mul_scaledMat_mul_conjTranspose (B := B) hQ]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [DecidableEq n] in
private lemma rank_le_card_of_posSemidef {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    B.rank ≤ Fintype.card n := by
  classical
  rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

private lemma pos_eigenvalues₀_of_lt_rank {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    {i : Fin (Fintype.card n)} (hi : (i : ℕ) < G.rank) : 0 < hG.isHermitian.eigenvalues₀ i := by
  refine lt_of_le_of_ne (hG.eigenvalues₀_nonneg i) fun h0 ↦ ?_
  have hle : G.rank ≤ (i : ℕ) := (hG.rank_le_iff_eigenvalues₀_eq_zero (i : ℕ)).mpr fun j hj ↦
    le_antisymm ((hG.isHermitian.eigenvalues₀_antitone hj).trans h0.symm.le)
      (hG.eigenvalues₀_nonneg j)
  omega

private lemma toEuclideanLin_inv_of_eigenbasis {M : Matrix n n 𝕜} (hM : IsUnit M)
    (b : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    {d : Fin (Fintype.card n) → ℝ} (hb : ∀ i, M.toEuclideanLin (b i) = (d i : 𝕜) • b i)
    (hd : ∀ i, d i ≠ 0) (i : Fin (Fintype.card n)) :
    M⁻¹.toEuclideanLin (b i) = ((d i)⁻¹ : 𝕜) • b i := by
  have h1 : (M⁻¹ * M).toEuclideanLin (b i) = b i := by
    rw [nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM), toEuclideanLin_one_apply]
  rw [toEuclideanLin_mul_apply, hb i, map_smul] at h1
  have hne : (d i : 𝕜) ≠ 0 := by exact_mod_cast hd i
  calc M⁻¹.toEuclideanLin (b i)
      = ((d i : 𝕜)⁻¹ * (d i : 𝕜)) • M⁻¹.toEuclideanLin (b i) := by
          rw [inv_mul_cancel₀ hne, one_smul]
    _ = (d i : 𝕜)⁻¹ • ((d i : 𝕜) • M⁻¹.toEuclideanLin (b i)) := by rw [smul_smul]
    _ = ((d i)⁻¹ : 𝕜) • b i := by rw [h1]

private lemma toEuclideanLin_one_add_rightSingularBasisCard {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (1 + G).toEuclideanLin (rightSingularBasisCard G i) =
      ((1 + hG.isHermitian.eigenvalues₀ i : ℝ) : 𝕜) • rightSingularBasisCard G i := by
  rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, rightSingularBasisCard_apply,
    posSemidef_toEuclideanLin_rightSingularBasis hG,
    show ((finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))).symm i : ℕ) = (i : ℕ) from rfl,
    ← rightSingularBasisCard_apply G i, eigenvalues₀_posSemidef_eq_singularValues hG,
    RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]

private lemma toEuclideanLin_one_add_truncatedSVD_rightSingularBasisCard {G : Matrix n n 𝕜}
    (hG : G.PosSemidef) (r : ℕ) (i : Fin (Fintype.card n)) :
    (1 + G.truncatedSVD r).toEuclideanLin (rightSingularBasisCard G i) =
      ((1 + (if (i : ℕ) < r then hG.isHermitian.eigenvalues₀ i else 0) : ℝ) : 𝕜) •
        rightSingularBasisCard G i := by
  rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply,
    toEuclideanLin_truncatedSVD_rightSingularBasisCard hG r,
    eigenvalues₀_posSemidef_eq_singularValues hG, RCLike.ofReal_add, RCLike.ofReal_one,
    add_smul, one_smul]

/-- **Exact Bregman divergence value (`eq:Bregman:whS`, `preconditioning.tex:311-313`)**:
`logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B)` equals the spectral tail sum over
`r ≤ i < B.rank`. -/
theorem logDetDiv_scaledPrecond_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B) =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
        (1 / (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ i) -
          Real.log (1 / (1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀ i)) - 1) := by
  let G := scaledMat Q B; have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hGr : (G.truncatedSVD r).PosSemidef := posSemidef_truncatedSVD hG r
  let b := rightSingularBasisCard G; let μ := hG.isHermitian.eigenvalues₀
  let ν : Fin (Fintype.card n) → ℝ := fun i ↦ if (i : ℕ) < r then μ i else 0
  have hμ_nn : ∀ i, 0 ≤ μ i := hG.eigenvalues₀_nonneg
  have hG1 : (1 + G).PosDef := posDef_one_add_of_posSemidef hG
  have hGr1 : (1 + G.truncatedSVD r).PosDef := posDef_one_add_of_posSemidef hGr
  have htr : RCLike.re ((1 + G.truncatedSVD r) * (1 + G)⁻¹).trace =
      ∑ i, (1 + ν i) / (1 + μ i) := by
    refine re_trace_of_eigenbasis b fun i ↦ ?_
    rw [toEuclideanLin_mul_apply,
      toEuclideanLin_inv_of_eigenbasis hG1.isUnit b
        (toEuclideanLin_one_add_rightSingularBasisCard hG) (fun j ↦ by linarith [hμ_nn j]),
      map_smul, toEuclideanLin_one_add_truncatedSVD_rightSingularBasisCard hG r i, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_comm, ← div_eq_mul_inv]
  have hlog : Real.log (RCLike.re (1 + G.truncatedSVD r).det) - Real.log (RCLike.re (1 + G).det) =
      ∑ i, Real.log ((1 + ν i) / (1 + μ i)) := by
    simpa only [eigenvalues₀_truncatedSVD hG r] using log_det_one_add_sub hGr hG
  have hcard : (Fintype.card n : ℝ) = ∑ _ : Fin (Fintype.card n), (1 : ℝ) := by simp
  rw [scaled_invariance_property hQ hB r,
    PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hGr1 hG1, htr, hlog, hcard]
  have hsum : (∑ i : Fin (Fintype.card n), (1 + ν i) / (1 + μ i)) -
      (∑ i : Fin (Fintype.card n), Real.log ((1 + ν i) / (1 + μ i))) -
      (∑ _ : Fin (Fintype.card n), (1 : ℝ)) =
      ∑ i : Fin (Fintype.card n),
        ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsum]
  have hrankG : G.rank = B.rank := rank_scaledMat_eq hQ
  have hfilt : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
      ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) =
      ∑ i : Fin (Fintype.card n),
        ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) := by
    refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
    by_cases hir : (i : ℕ) < r
    · exact absurd (by simp [ν, hir, div_self (by linarith [hμ_nn i] : 1 + μ i ≠ 0)]) hne
    · refine ⟨by omega, ?_⟩; by_contra! hib
      have hμ0 : μ i = 0 := hG.eigenvalues₀_eq_zero_of_rank_le (hrankG.symm ▸ hib) i le_rfl
      exact hne (by simp [ν, hir, hμ0])
  rw [← hfilt]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [ν, show ¬ ((i : ℕ) < r) by omega, μ]

/-- **LogDet minimizer (`thm:whSS_minimiser`, `eq:whSS`)**: `G_r = (scaledMat Q B).truncatedSVD r`
minimizes `X ↦ logDetDiv (precondFromFactor Q X) (Q * Qᴴ + B)` over
`{X | X.PosSemidef ∧ X.rank ≤ r}`. -/
theorem thm_whSS_minimiser {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    IsMinOn (fun X ↦ logDetDiv (precondFromFactor Q X) (Q * Qᴴ + B))
      {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) := by
  intro X ⟨hX_psd, hX_rank⟩
  let G := scaledMat Q B; have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let μ := hG.isHermitian.eigenvalues₀; let ν := hX_psd.isHermitian.eigenvalues₀
  have hμ_nn : ∀ i, 0 ≤ μ i := hG.eigenvalues₀_nonneg
  have hν_nn : ∀ i, 0 ≤ ν i := hX_psd.eigenvalues₀_nonneg
  have hX1 : (1 + X).PosDef := posDef_one_add_of_posSemidef hX_psd
  have hG1 : (1 + G).PosDef := posDef_one_add_of_posSemidef hG
  have hruhe : ∑ i : Fin (Fintype.card n), (1 + ν i) / (1 + μ i) ≤
      RCLike.re ((1 + X) * (1 + G)⁻¹).trace := by
    simpa only [eigenvalues₀_one_add hX_psd, eigenvalues₀_one_add hG, ← div_eq_mul_inv] using
      hX1.isHermitian.sum_eigenvalues₀_mul_inv_le_re_trace_mul_inv hG1
  have hlog := log_det_one_add_sub hX_psd hG
  have hcard : (Fintype.card n : ℝ) = ∑ _ : Fin (Fintype.card n), (1 : ℝ) := by simp
  have hlow : ∑ i : Fin (Fintype.card n),
        ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) ≤
      logDetDiv (1 + X) (1 + G) := by
    have hsum : ∑ i : Fin (Fintype.card n),
          ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) =
        (∑ i, (1 + ν i) / (1 + μ i)) - (∑ i, Real.log ((1 + ν i) / (1 + μ i))) -
          ∑ _ : Fin (Fintype.card n), (1 : ℝ) := by simp only [Finset.sum_sub_distrib]
    rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX1 hG1, hlog, hcard, hsum]; linarith
  have hfilt :
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
        (1 / (1 + μ i) - Real.log (1 / (1 + μ i)) - 1) ≤
      ∑ i : Fin (Fintype.card n),
        ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) := by
    have hcongr :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
          (1 / (1 + μ i) - Real.log (1 / (1 + μ i)) - 1) =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank),
          ((1 + ν i) / (1 + μ i) - Real.log ((1 + ν i) / (1 + μ i)) - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hν0 : ν i = 0 := hX_psd.eigenvalues₀_eq_zero_of_rank_le hX_rank i hi.1
      rw [hν0, add_zero, one_div]
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ ?_
    have hpos : 0 < (1 + ν i) / (1 + μ i) :=
      div_pos (by linarith [hν_nn i]) (by linarith [hμ_nn i])
    linarith [Real.log_le_sub_one_of_pos hpos]
  simp only [Set.mem_ofPred_eq]
  rw [← scaledPrecond_eq_precondFromFactor, logDetDiv_scaledPrecond_eq hQ hB r,
    logDetDiv_precondFromFactor_eq hQ hB]
  exact hfilt.trans hlow

/-- Positive definiteness of the congruence-symmetrized preconditioned matrix
`precondCongruence Q ((scaledMat Q B).truncatedSVD r) (Q * Qᴴ + B)`. -/
theorem precondCongruence_scaledPrecond_posDef {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    (precondCongruence Q ((scaledMat Q B).truncatedSVD r) (Q * Qᴴ + B)).PosDef := by
  let G := scaledMat Q B; have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hGr1 : (1 + G.truncatedSVD r).PosDef :=
    posDef_one_add_of_posSemidef (posSemidef_truncatedSVD hG r)
  have hC : IsUnit (CFC.sqrt (1 + G.truncatedSVD r))⁻¹ :=
    isUnit_nonsing_inv_iff.mpr (hGr1.isStrictlyPositive.isUnit_cfcSqrt _)
  have hstar :
      star (CFC.sqrt (1 + G.truncatedSVD r))⁻¹ = (CFC.sqrt (1 + G.truncatedSVD r))⁻¹ := by
    rw [star_eq_conjTranspose, conjTranspose_nonsing_inv, ← star_eq_conjTranspose,
      (CFC.sqrt_nonneg (1 + G.truncatedSVD r)).star_eq]
  rw [precondCongruence_def, inv_add_mul_inv_conjTranspose hQ]
  nth_rewrite 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hC).mpr (posDef_one_add_of_posSemidef hG)

/-- **Scaled preconditioned spectrum (`thm:whSS_minimiser`, `preconditioning.tex:272-274`)**:
sorted eigenvalues of the congruence-symmetrized preconditioned matrix `precondCongruence Q G_r S`:
the first `B.rank - r` eigenvalues are `1 + λ_{r+k}(G)` and the remaining ones are `1`. -/
theorem precondCongruence_scaledPrecond_eigenvalues₀ {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) (k : Fin (Fintype.card n)) :
    (precondCongruence_scaledPrecond_posDef hQ hB r).isHermitian.eigenvalues₀ k =
      if h : (k : ℕ) < B.rank - r then
        1 + (posSemidef_scaledMat Q hB).isHermitian.eigenvalues₀
          ⟨r + k, by have := rank_le_card_of_posSemidef hB; omega⟩
      else 1 := by
  let G := scaledMat Q B; have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hGr1 : (1 + G.truncatedSVD r).PosDef :=
    posDef_one_add_of_posSemidef (posSemidef_truncatedSVD hG r)
  let b := rightSingularBasisCard G; let μ := hG.isHermitian.eigenvalues₀
  let ν : Fin (Fintype.card n) → ℝ := fun i ↦ if (i : ℕ) < r then μ i else 0
  have hμ_nn : ∀ i, 0 ≤ μ i := hG.eigenvalues₀_nonneg
  have hν_nn : ∀ i, 0 ≤ ν i := fun i ↦ by dsimp [ν]; split_ifs <;> [exact hμ_nn i; exact le_rfl]
  have hbSqrt : ∀ i, (CFC.sqrt (1 + G.truncatedSVD r)).toEuclideanLin (b i) =
      (Real.sqrt (1 + ν i) : 𝕜) • b i := fun i ↦ by
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hGr1.posSemidef]
    exact hGr1.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt
      (toEuclideanLin_one_add_truncatedSVD_rightSingularBasisCard hG r i)
  have hbCinv : ∀ i, (CFC.sqrt (1 + G.truncatedSVD r))⁻¹.toEuclideanLin (b i) =
      ((Real.sqrt (1 + ν i))⁻¹ : 𝕜) • b i := fun i ↦
    toEuclideanLin_inv_of_eigenbasis (hGr1.isStrictlyPositive.isUnit_cfcSqrt _) b hbSqrt
      (fun j ↦ (Real.sqrt_pos.mpr (by linarith [hν_nn j])).ne') i
  let M := precondCongruence Q (G.truncatedSVD r) (Q * Qᴴ + B)
  have hbM : ∀ i, M.toEuclideanLin (b i) = (((1 + μ i) / (1 + ν i) : ℝ) : 𝕜) • b i := fun i ↦ by
    have hM : M = (CFC.sqrt (1 + G.truncatedSVD r))⁻¹ * (1 + G) *
        (CFC.sqrt (1 + G.truncatedSVD r))⁻¹ := by
      dsimp only [M]; rw [precondCongruence_def, inv_add_mul_inv_conjTranspose hQ]
    rw [hM, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      hbCinv i, map_smul, toEuclideanLin_one_add_rightSingularBasisCard hG i, smul_smul,
      map_smul, hbCinv i, smul_smul]
    dsimp only [μ]; rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    congr 2
    have hsq : Real.sqrt (1 + ν i) * Real.sqrt (1 + ν i) = 1 + ν i :=
      Real.mul_self_sqrt (by linarith [hν_nn i])
    calc (Real.sqrt (1 + ν i))⁻¹ * (1 + μ i) * (Real.sqrt (1 + ν i))⁻¹
        = (1 + μ i) / (Real.sqrt (1 + ν i) * Real.sqrt (1 + ν i)) := by ring
      _ = (1 + μ i) / (1 + ν i) := by rw [hsq]
  have hBrank_le : B.rank ≤ Fintype.card n := rank_le_card_of_posSemidef hB
  let f : Fin (Fintype.card n) → Fin (Fintype.card n) := fun j ↦
    if hj1 : (j : ℕ) < B.rank - r then ⟨r + j, by omega⟩
    else if hj2 : (j : ℕ) < B.rank then ⟨j - (B.rank - r), by omega⟩ else j
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hval : (f j₁ : ℕ) = (f j₂ : ℕ) := congrArg Fin.val h
    dsimp only [f] at hval
    split_ifs at hval <;> (try dsimp only at hval) <;> exact Fin.ext (by omega)
  let σ : Fin (Fintype.card n) ≃ Fin (Fintype.card n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let target : Fin (Fintype.card n) → ℝ := fun j ↦
    if hj : (j : ℕ) < B.rank - r then 1 + μ ⟨r + j, by omega⟩ else 1
  have hanti : Antitone target := fun a b hab ↦ by
    dsimp only [target]; split_ifs with hb ha ha
    · have hle : (⟨r + a, by omega⟩ : Fin (Fintype.card n)) ≤ ⟨r + b, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      linarith [hG.isHermitian.eigenvalues₀_antitone hle]
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
    · linarith [hμ_nn ⟨r + a, by omega⟩]
    · exact le_rfl
  have hrankG : G.rank = B.rank := rank_scaledMat_eq hQ
  have hb_target : ∀ j, M.toEuclideanLin ((b.reindex σ.symm) j) =
      (target j : 𝕜) • (b.reindex σ.symm) j := fun j ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hbM (σ j)]; congr 2
    rw [show σ j = f j from rfl]; dsimp only [target, f]
    split_ifs with h1 _
    · simp [ν, show ¬ (((⟨r + (j : ℕ), by omega⟩ : Fin (Fintype.card n)) : ℕ) < r) by
        dsimp; omega]
    · let idx : Fin (Fintype.card n) := ⟨(j : ℕ) - (B.rank - r), by omega⟩
      have hlt : (idx : ℕ) < r := by dsimp [idx]; omega
      simp [ν, idx, hlt, div_self (by linarith [hμ_nn idx] : 1 + μ idx ≠ 0)]
    · by_cases hjr : (j : ℕ) < r
      · simp [ν, hjr, div_self (by linarith [hμ_nn j] : 1 + μ j ≠ 0)]
      · have hμ0 : μ j = 0 := hG.eigenvalues₀_eq_zero_of_rank_le hrankG.le j (by omega)
        simp [ν, hjr, hμ0]
  exact congrFun (eigenvalues₀_eq_of_orthonormalBasis
    (precondCongruence_scaledPrecond_posDef hQ hB r).isHermitian (b.reindex σ.symm)
    hanti hb_target) k

/-- Similarity of characteristic polynomials: `(scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)` and
`precondCongruence Q ((scaledMat Q B).truncatedSVD r) (Q * Qᴴ + B)` share the same characteristic
polynomial. -/
theorem charpoly_scaledPrecond_inv_mul_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    ((scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)).charpoly =
      (precondCongruence Q ((scaledMat Q B).truncatedSVD r) (Q * Qᴴ + B)).charpoly := by
  let G := scaledMat Q B; let G_r := G.truncatedSVD r
  have hGr1 : (1 + G_r).PosDef :=
    posDef_one_add_of_posSemidef (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r)
  let C := CFC.sqrt (1 + G_r)
  have hC : IsUnit C := hGr1.isStrictlyPositive.isUnit_cfcSqrt _
  have hCC : C * C = 1 + G_r := CFC.sqrt_mul_sqrt_self _ hGr1.posSemidef.nonneg
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhdet : IsUnit Qᴴ.det := isUnit_det_conjTranspose hQ
  have hSinv : (Q * (1 + G_r) * Qᴴ)⁻¹ = Qᴴ⁻¹ * (1 + G_r)⁻¹ * Q⁻¹ := by
    refine inv_eq_right_inv ?_
    calc (Q * (1 + G_r) * Qᴴ) * (Qᴴ⁻¹ * (1 + G_r)⁻¹ * Q⁻¹)
        = Q * (1 + G_r) * (Qᴴ * Qᴴ⁻¹) * ((1 + G_r)⁻¹ * Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q * ((1 + G_r) * (1 + G_r)⁻¹) * Q⁻¹ := by
          rw [mul_nonsing_inv Qᴴ hQhdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hGr1.isUnit), Matrix.mul_one,
            mul_nonsing_inv Q hQdet]
  have hGr1inv : (1 + G_r)⁻¹ = C⁻¹ * C⁻¹ := by
    have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC
    refine inv_eq_right_inv ?_
    rw [← hCC, Matrix.mul_assoc, ← Matrix.mul_assoc C C⁻¹ C⁻¹, mul_nonsing_inv C hCdet,
      Matrix.one_mul, mul_nonsing_inv C hCdet]
  rw [scaledPrecond_def, precondCongruence_def, inv_add_mul_inv_conjTranspose hQ,
    add_eq_precondFromFactor_scaledMat hQ, precondFromFactor_def, hSinv]
  calc ((Qᴴ⁻¹ * (1 + G_r)⁻¹ * Q⁻¹) * (Q * (1 + G) * Qᴴ)).charpoly
      = ((Qᴴ⁻¹ * ((1 + G_r)⁻¹ * (Q⁻¹ * Q) * (1 + G))) * Qᴴ).charpoly := by
          simp only [Matrix.mul_assoc]
    _ = (Qᴴ * (Qᴴ⁻¹ * ((1 + G_r)⁻¹ * (1 + G)))).charpoly := by
          rw [nonsing_inv_mul Q hQdet, Matrix.mul_one, charpoly_mul_comm]
    _ = ((1 + G_r)⁻¹ * (1 + G)).charpoly := by
          rw [← Matrix.mul_assoc, mul_nonsing_inv Qᴴ hQhdet, Matrix.one_mul]
    _ = (C⁻¹ * (1 + G) * C⁻¹).charpoly := by
          rw [hGr1inv, Matrix.mul_assoc, charpoly_mul_comm]

/-- **Unit eigenvalue multiplicity (`thm:whSS_minimiser`, `preconditioning.tex:273-274`)**:
eigenvalue `1` occurs as a root of `((scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)).charpoly` with
multiplicity `Fintype.card n + min r B.rank - B.rank`. -/
theorem roots_count_one_charpoly_scaledPrecond_inv_mul {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    Multiset.count (1 : 𝕜) (((scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)).charpoly.roots) =
      Fintype.card n + min r B.rank - B.rank := by
  let hM := precondCongruence_scaledPrecond_posDef hQ hB r
  rw [charpoly_scaledPrecond_inv_mul_eq hQ hB r, hM.isHermitian.roots_charpoly_eq_eigenvalues₀,
    Multiset.count_map]
  have hfilt : (Finset.univ.val.filter fun k : Fin (Fintype.card n) ↦
      (1 : 𝕜) = (RCLike.ofReal ∘ hM.isHermitian.eigenvalues₀) k) =
      (Finset.univ.filter fun k : Fin (Fintype.card n) ↦ ¬ ((k : ℕ) < B.rank - r)).val := by
    rw [Finset.filter_val]; congr 1; funext k
    simp only [Function.comp_apply, eq_iff_iff]
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj,
      precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r]
    split_ifs with hk
    · refine ⟨fun h1 ↦ absurd h1 ?_, fun hneg ↦ absurd hk hneg⟩
      have hrankG : (scaledMat Q B).rank = B.rank := rank_scaledMat_eq hQ
      have hBrank_le := rank_le_card_of_posSemidef hB
      let idx : Fin (Fintype.card n) := ⟨r + (k : ℕ), by omega⟩
      have hpos := pos_eigenvalues₀_of_lt_rank (posSemidef_scaledMat Q hB)
        (by dsimp [idx]; omega : (idx : ℕ) < (scaledMat Q B).rank)
      dsimp [idx] at hpos; linarith
    · exact ⟨fun _ ↦ hk, fun _ ↦ rfl⟩
  rw [hfilt, ← Finset.card_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card n)))) (fun k ↦ (k : ℕ) < B.rank - r)
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hsplit
  have hBrank_le := rank_le_card_of_posSemidef hB; omega

/-- Specialization of `roots_count_one_charpoly_scaledPrecond_inv_mul` when `r ≤ B.rank`, giving
exact multiplicity `Fintype.card n + r - B.rank`. -/
theorem roots_count_one_charpoly_scaledPrecond_inv_mul_of_le {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r ≤ B.rank) :
    Multiset.count (1 : 𝕜) (((scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)).charpoly.roots) =
      Fintype.card n + r - B.rank := by
  rw [roots_count_one_charpoly_scaledPrecond_inv_mul hQ hB r, min_eq_left hr]

end ScaledOptimality

/-! ### 5. Subspace-Projected Optimality (Proposition 2) -/

section SubspaceProjectedOptimality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix `V_r : Matrix n (Fin r) 𝕜` whose columns are the first `r` right singular eigenvectors
of `G` (for `G.PosSemidef`, the top `r` orthonormal eigenvectors of `G`). -/
def topEigenvectors (G : Matrix n n 𝕜) (r : ℕ) (hr : r ≤ Fintype.card n) :
    Matrix n (Fin r) 𝕜 :=
  Matrix.of fun i j ↦
    G.toEuclideanLin.rightSingularBasis
      ((finCongr finrank_euclideanSpace).symm (Fin.castLE hr j)) i

theorem topEigenvectors_def (G : Matrix n n 𝕜) (r : ℕ) (hr : r ≤ Fintype.card n) :
    topEigenvectors G r hr = Matrix.of fun i j ↦
      G.toEuclideanLin.rightSingularBasis
        ((finCongr finrank_euclideanSpace).symm (Fin.castLE hr j)) i := by
  rw [topEigenvectors]

@[simp]
theorem topEigenvectors_apply (G : Matrix n n 𝕜) (r : ℕ) (hr : r ≤ Fintype.card n)
    (i : n) (j : Fin r) :
    topEigenvectors G r hr i j =
      G.toEuclideanLin.rightSingularBasis
        ((finCongr finrank_euclideanSpace).symm (Fin.castLE hr j)) i := by
  rw [topEigenvectors_def, Matrix.of_apply]

/-- The columns of `topEigenvectors G r hr` are orthonormal: `V_rᴴ * V_r = 1`. -/
theorem topEigenvectors_conjTranspose_mul_self (G : Matrix n n 𝕜) (r : ℕ)
    (hr : r ≤ Fintype.card n) : (topEigenvectors G r hr)ᴴ * topEigenvectors G r hr = 1 := by
  let b := rightSingularBasisCard G; ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : n, (topEigenvectors G r hr)ᴴ j₁ i * topEigenvectors G r hr i j₂ =
      ⟪b (Fin.castLE hr j₁), b (Fin.castLE hr j₂)⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply, topEigenvectors_apply, topEigenvectors_apply,
      rightSingularBasisCard_apply, rightSingularBasisCard_apply, mul_comm]; rfl
  rw [hinner]
  by_cases h : j₁ = j₂
  · subst h; simp
  · simp [h, b.inner_eq_zero ((Fin.castLE_injective hr).ne h)]

private lemma topEigenvectors_conjTranspose_mul_eq_diagonal {G A : Matrix n n 𝕜} (r : ℕ)
    (hr : r ≤ Fintype.card n) {d : Fin r → ℝ}
    (hA : ∀ j : Fin r, A.toEuclideanLin (rightSingularBasisCard G (Fin.castLE hr j)) =
      (d j : 𝕜) • rightSingularBasisCard G (Fin.castLE hr j)) :
    (topEigenvectors G r hr)ᴴ * A * topEigenvectors G r hr = diagonal (fun j ↦ (d j : 𝕜)) := by
  have hAV (i : n) (j : Fin r) :
      (A * topEigenvectors G r hr) i j = (d j : 𝕜) * topEigenvectors G r hr i j := by
    rw [Matrix.mul_apply]
    have hcol : (∑ k : n, A i k * topEigenvectors G r hr k j) =
        (A.toEuclideanLin (rightSingularBasisCard G (Fin.castLE hr j))).ofLp i := by
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, rightSingularBasisCard_apply]
    rw [hcol, hA j, PiLp.smul_apply, smul_eq_mul, rightSingularBasisCard_apply,
      topEigenvectors_apply]
  ext j₁ j₂; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [hAV]
  have hmul : ∑ x : n,
      (topEigenvectors G r hr)ᴴ j₁ x * ((d j₂ : 𝕜) * topEigenvectors G r hr x j₂) =
      (d j₂ : 𝕜) * ((topEigenvectors G r hr)ᴴ * topEigenvectors G r hr) j₁ j₂ := by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmul, topEigenvectors_conjTranspose_mul_self, Matrix.one_apply, diagonal_apply]
  split_ifs with h <;> simp [h]

/-- Compression of `G.PosSemidef` onto `topEigenvectors G r hr` equals the diagonal matrix of
the top `r` sorted eigenvalues of `G`. -/
theorem topEigenvectors_conjTranspose_mul_posSemidef {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    (topEigenvectors G r hr)ᴴ * G * topEigenvectors G r hr =
      diagonal (fun j : Fin r ↦ (hG.isHermitian.eigenvalues₀ (Fin.castLE hr j) : 𝕜)) :=
  topEigenvectors_conjTranspose_mul_eq_diagonal r hr fun j ↦ by
    rw [rightSingularBasisCard_apply, posSemidef_toEuclideanLin_rightSingularBasis hG,
      show ((finCongr (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))).symm (Fin.castLE hr j) : ℕ) =
        (Fin.castLE hr j : ℕ) from rfl,
      ← eigenvalues₀_posSemidef_eq_singularValues hG,
      ← rightSingularBasisCard_apply G (Fin.castLE hr j)]

/-- Compression of `G.truncatedSVD r` onto `topEigenvectors G r hr` equals the diagonal matrix of
the top `r` sorted eigenvalues of `G`. -/
theorem topEigenvectors_conjTranspose_mul_truncatedSVD {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    (topEigenvectors G r hr)ᴴ * G.truncatedSVD r * topEigenvectors G r hr =
      diagonal (fun j : Fin r ↦ (hG.isHermitian.eigenvalues₀ (Fin.castLE hr j) : 𝕜)) :=
  topEigenvectors_conjTranspose_mul_eq_diagonal r hr fun j ↦ by
    simp only [toEuclideanLin_truncatedSVD_rightSingularBasisCard hG r,
      Fin.val_castLE, Fin.is_lt, ↓reduceIte, eigenvalues₀_posSemidef_eq_singularValues hG]

/-- For `G.PosSemidef`, the compressed matrix `V_rᴴ * G * V_r` is positive definite if and only if
`r ≤ G.rank`. -/
theorem posDef_topEigenvectors_mul_iff {G : Matrix n n 𝕜} (hG : G.PosSemidef) (r : ℕ)
    (hr : r ≤ Fintype.card n) :
    ((topEigenvectors G r hr)ᴴ * G * topEigenvectors G r hr).PosDef ↔ r ≤ G.rank := by
  rw [topEigenvectors_conjTranspose_mul_posSemidef hG r hr, posDef_diagonal_iff]
  simp only [RCLike.ofReal_pos]
  refine ⟨fun h ↦ ?_, fun hrle j ↦ pos_eigenvalues₀_of_lt_rank hG (lt_of_lt_of_le j.isLt hrle)⟩
  by_contra! hlt
  exact (h ⟨G.rank, hlt⟩).ne' (hG.eigenvalues₀_eq_zero_of_rank_le le_rfl _ le_rfl)

/-- **Subspace-projected von Neumann optimality (`preconditioning.tex:324-354`)**:
`G.truncatedSVD r` minimizes `X ↦ vonNeumannDiv (V_rᴴ * X * V_r) (V_rᴴ * G * V_r)` over all
positive semidefinite `X` with `X.rank ≤ r` and `(V_rᴴ * X * V_r).PosDef`, attaining `0`. -/
theorem prop_subspace_projected_optimality_vonNeumann {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    {r : ℕ} (hr : r ≤ Fintype.card n) (hrank : r ≤ G.rank) :
    let V := topEigenvectors G r hr
    G.truncatedSVD r ∈ {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r ∧ (Vᴴ * X * V).PosDef} ∧
      vonNeumannDiv (Vᴴ * G.truncatedSVD r * V) (Vᴴ * G * V) = 0 ∧
      IsMinOn (fun X ↦ vonNeumannDiv (Vᴴ * X * V) (Vᴴ * G * V))
        {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r ∧ (Vᴴ * X * V).PosDef}
        (G.truncatedSVD r) := by
  intro V
  have hVGV : (Vᴴ * G * V).PosDef := (posDef_topEigenvectors_mul_iff hG r hr).mpr hrank
  have hVGrV : Vᴴ * G.truncatedSVD r * V = Vᴴ * G * V := by
    rw [topEigenvectors_conjTranspose_mul_truncatedSVD hG r hr,
      topEigenvectors_conjTranspose_mul_posSemidef hG r hr]
  refine ⟨⟨posSemidef_truncatedSVD hG r, rank_truncatedSVD_le G r, hVGrV ▸ hVGV⟩,
    by rw [hVGrV, vonNeumannDiv_self], fun X ⟨_, _, hVXV⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]; rw [hVGrV, vonNeumannDiv_self]
  exact hVXV.posSemidef.vonNeumannDiv_nonneg hVGV

/-- **Subspace-projected LogDet optimality (`preconditioning.tex:324-354`)**:
`G.truncatedSVD r` minimizes `X ↦ logDetDiv (V_rᴴ * X * V_r) (V_rᴴ * G * V_r)` over all
positive semidefinite `X` with `X.rank ≤ r` and `(V_rᴴ * X * V_r).PosDef`, attaining `0`. -/
theorem prop_subspace_projected_optimality_logDet {G : Matrix n n 𝕜} (hG : G.PosSemidef)
    {r : ℕ} (hr : r ≤ Fintype.card n) (hrank : r ≤ G.rank) :
    let V := topEigenvectors G r hr
    G.truncatedSVD r ∈ {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r ∧ (Vᴴ * X * V).PosDef} ∧
      logDetDiv (Vᴴ * G.truncatedSVD r * V) (Vᴴ * G * V) = 0 ∧
      IsMinOn (fun X ↦ logDetDiv (Vᴴ * X * V) (Vᴴ * G * V))
        {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r ∧ (Vᴴ * X * V).PosDef}
        (G.truncatedSVD r) := by
  intro V
  have hVGV : (Vᴴ * G * V).PosDef := (posDef_topEigenvectors_mul_iff hG r hr).mpr hrank
  have hVGrV : Vᴴ * G.truncatedSVD r * V = Vᴴ * G * V := by
    rw [topEigenvectors_conjTranspose_mul_truncatedSVD hG r hr,
      topEigenvectors_conjTranspose_mul_posSemidef hG r hr]
  refine ⟨⟨posSemidef_truncatedSVD hG r, rank_truncatedSVD_le G r, hVGrV ▸ hVGV⟩,
    by rw [hVGrV, PaperLib.Matrix.PosDef.logDetDiv_self hVGV], fun X ⟨_, _, hVXV⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]; rw [hVGrV, PaperLib.Matrix.PosDef.logDetDiv_self hVGV]
  exact PaperLib.Matrix.PosDef.logDetDiv_nonneg hVXV hVGV

end SubspaceProjectedOptimality

/-! ### 6. Unscaled Spectral Expansion (`eq:Bregman_tildeS`) and Dominance (`corr:BregGeq`) -/

section UnscaledSpectralAndDominance

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Factorization `nonscaledPrecond (Q * Qᴴ) B r = precondFromFactor Q (scaledMat Q (B_r))`. -/
theorem nonscaledPrecond_eq_precondFromFactor {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (r : ℕ) :
    nonscaledPrecond (Q * Qᴴ) B r = precondFromFactor Q (scaledMat Q (B.truncatedSVD r)) := by
  rw [nonscaledPrecond_def, add_eq_precondFromFactor_scaledMat hQ]

/-- **Unscaled spectral overlap expansion (`eq:Bregman_tildeS`, `preconditioning.tex:383-388`)**:
spectral overlap formula for `logDetDiv (nonscaledPrecond (Q * Qᴴ) B r) (Q * Qᴴ + B)` using
squared modulus overlaps `‖⟪ũᵢ, uⱼ⟫‖ ^ 2` (required over `ℂ`). -/
theorem logDetDiv_nonscaledPrecond_eq_sum_eigenvalues {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    let hG := posSemidef_scaledMat Q hB
    let hGt := posSemidef_scaledMat Q (posSemidef_truncatedSVD hB r)
    let hG1 := posDef_one_add_of_posSemidef hG
    let hGt1 := posDef_one_add_of_posSemidef hGt
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    logDetDiv (nonscaledPrecond (Q * Qᴴ) B r) (Q * Qᴴ + B) =
      ∑ i : Fin (Fintype.card n), ∑ j : Fin (Fintype.card n),
        ‖⟪hGt1.isHermitian.eigenvectorBasis (e i),
          hG1.isHermitian.eigenvectorBasis (e j)⟫_𝕜‖ ^ 2 *
          ((1 + hGt.isHermitian.eigenvalues₀ i) / (1 + hG.isHermitian.eigenvalues₀ j) -
            Real.log ((1 + hGt.isHermitian.eigenvalues₀ i) /
              (1 + hG.isHermitian.eigenvalues₀ j)) - 1) := by
  intro hG hGt hG1 hGt1 e
  rw [nonscaledPrecond_eq_precondFromFactor hQ r, logDetDiv_precondFromFactor_eq hQ hB,
    posDef_logDetDiv_eq_sum_eigenvalues hGt1 hG1, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hGt1.isHermitian.eigenvalues_apply_equivOfCardEq i,
    hG1.isHermitian.eigenvalues_apply_equivOfCardEq j, eigenvalues₀_one_add hGt i,
    eigenvalues₀_one_add hG j]

/-- **Scaled vs. unscaled LogDet dominance (`corr:BregGeq`, `preconditioning.tex:399-401`)**:
`logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B)` is at most
`logDetDiv (nonscaledPrecond (Q * Qᴴ) B r) (Q * Qᴴ + B)`. -/
theorem corr_BregGeq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    logDetDiv (scaledPrecond Q B r) (Q * Qᴴ + B) ≤
      logDetDiv (nonscaledPrecond (Q * Qᴴ) B r) (Q * Qᴴ + B) := by
  have hmem : scaledMat Q (B.truncatedSVD r) ∈ {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} :=
    ⟨posSemidef_scaledMat Q (posSemidef_truncatedSVD hB r),
      by rw [rank_scaledMat_eq hQ]; exact rank_truncatedSVD_le B r⟩
  rw [scaledPrecond_eq_precondFromFactor, nonscaledPrecond_eq_precondFromFactor hQ r]
  exact thm_whSS_minimiser hQ hB r hmem

end UnscaledSpectralAndDominance

end Papers.arxiv_2304_12162

end
