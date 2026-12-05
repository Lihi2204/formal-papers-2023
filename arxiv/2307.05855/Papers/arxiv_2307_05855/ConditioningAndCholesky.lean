module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.KernelPositivity
public import Papers.arxiv_2307_05855.AppendixBounds

import TauCeti.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Gershgorin Conditioning Bounds, Stable Cholesky Factorization, and Discrepancy Witnesses

This module establishes the main `O(n_x √d)` preconditioned conditioning bounds and the stable
Cholesky factorization of André L. Marchildon and David W. Zingg, *A Solution to the
Ill-Conditioning of Gradient-Enhanced Covariance Matrices for Gaussian Processes*
(`arXiv:2307.05855v1`), under standard Lean axioms:

1. **Off-diagonal row sums and Propositions `Prop_ura` and `Prop_urb`**:
   - `offDiagRowSum_precondGradKernelMatrix_inl` and
     `offDiagRowSum_precondGradKernelMatrix_inr`: exact off-diagonal `ℓ₁` row-sum formulas on the
     value rows (`Sum.inl a`) and gradient rows (`Sum.inr (p, m)`) of `K̃_∇(X; γ)`.
   - `precondGradKernelMatrix_offDiagRowSum_inl_le` (`Prop_ura`),
     `precondGradKernelMatrix_offDiagRowSum_inr_lt` (`Prop_urb`, strict `<` for `2 ≤ n_x`), and
     `precondGradKernelMatrix_offDiagRowSum_inr_le` (`Prop_urb`, non-strict `≤` for `1 ≤ n_x`).
2. **Main Gershgorin eigenvalue and `O(n_x √d)` condition-number theorems (`Eq_etaKgtil`)**:
   - `l2_opNorm_precondGradKernelMatrix_le`: `‖K̃_∇(X; γ)‖ ≤ 1 + u_G(n_x, d)`.
   - `l2CondNumber_precondGradCovMatrix_le`: for `1 ≤ n_x`, `1 ≤ d`, `σ_K ≠ 0`, `1 < κ_max`, and
     `η ≥ etaKgtil n_x d κ_max`, `κ₂(Σ̃_∇(X; γ, η)) ≤ κ_max` uniformly for all `X` and `γ`.
3. **Stable Cholesky decomposition (`Alg_Stable_Cho`) and algebraic identities**:
   - `gradIdxEquiv`, `IsGradLowerTriangular`, `precondGradRegMatrix_posDef`,
     `precondCholeskyFactor`, `precondCholeskyFactor_spec`, `gradCholeskyFactor`,
     `gradCholeskyFactor_triangular_and_diag_pos`, `gradCholeskyFactor_mul_transpose`, and
     `gradCholeskyFactor_inv_mul_transpose`.
4. **Joint intended-domain witness and compiled-source discrepancy counterexamples**:
   - `intended_domain_joint_witness`, `errata_sec3_outer_inv_counterexample`,
     `errata_sec5_cholesky_inv_counterexample`, `errata_apx_eq_urb_d1_missing_half`, and
     `errata_nx_one_strict_ineq_counterexample`.

## Main declarations

- `Papers.arxiv_2307_05855.offDiagRowSum_precondGradKernelMatrix_inl`,
  `Papers.arxiv_2307_05855.offDiagRowSum_precondGradKernelMatrix_inr`,
  `Papers.arxiv_2307_05855.precondGradKernelMatrix_offDiagRowSum_inl_le`,
  `Papers.arxiv_2307_05855.precondGradKernelMatrix_offDiagRowSum_inr_lt`,
  `Papers.arxiv_2307_05855.precondGradKernelMatrix_offDiagRowSum_inr_le`.
- `Papers.arxiv_2307_05855.l2_opNorm_precondGradKernelMatrix_le`,
  `Papers.arxiv_2307_05855.l2CondNumber_precondGradCovMatrix_le`.
- `Papers.arxiv_2307_05855.gradIdxEquiv`,
  `Papers.arxiv_2307_05855.IsGradLowerTriangular`,
  `Papers.arxiv_2307_05855.precondGradRegMatrix_posDef`,
  `Papers.arxiv_2307_05855.precondCholeskyFactor`,
  `Papers.arxiv_2307_05855.precondCholeskyFactor_spec`,
  `Papers.arxiv_2307_05855.gradCholeskyFactor`,
  `Papers.arxiv_2307_05855.gradCholeskyFactor_triangular_and_diag_pos`,
  `Papers.arxiv_2307_05855.gradCholeskyFactor_mul_transpose`,
  `Papers.arxiv_2307_05855.gradCholeskyFactor_inv_mul_transpose`.
- `Papers.arxiv_2307_05855.intended_domain_joint_witness`,
  `Papers.arxiv_2307_05855.errata_sec3_outer_inv_counterexample`,
  `Papers.arxiv_2307_05855.errata_sec5_cholesky_inv_counterexample`,
  `Papers.arxiv_2307_05855.errata_apx_eq_urb_d1_missing_half`,
  `Papers.arxiv_2307_05855.errata_nx_one_strict_ineq_counterexample`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Prop_ura` (l. 398–439), `Prop_urb` (l. 441–447, proof l. 740–765, 994),
    Gershgorin and `Eq_etaKgtil` condition-number bound (l. 449–453).
  - `Alg_Stable_Cho` (l. 478–487) and algebraic Cholesky inverse relation (l. 491–495).

## Formalization Notes

- In `Sections/paper_core.tex`, l. 229–231 writes an extra outer inverse on `(1 / σ_K) P⁻¹`;
  l. 491–495 omits the inverse exponent on `L Lᵀ`; l. 771 (`Eq_urb_d1`) omits the factor `1 / 2`;
  and at `n_x = 1` the strict inequalities in `Prop_urb`, `Lem_trend_etaKgtil`, `Lem_g3_geq_g2`,
  and `Lem_g4_geq_g2` hold with equality (and `g₁` attains `uGFactor 1` at `d = 1`). See
  `README.md#formalization-notes`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace Papers.arxiv_2307_05855

/-! ### Off-diagonal row-sum bounds (`Prop_ura`, `Prop_urb`) and `O(n_x √d)` conditioning -/

section MainConditioningTheorem

/-- Exact formula for the off-diagonal `ℓ₁` row sum of `K̃_∇(X; γ)` on any of the first `n_x`
function-value rows (`Sum.inl a`). -/
theorem offDiagRowSum_precondGradKernelMatrix_inl {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (a : Fin n_x) :
    (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inl a) =
      ∑ i ∈ Finset.univ.erase a,
        (1 + ∑ j : Fin d, |scaledPoints X γ a j - scaledPoints X γ i j|) *
          gaussianKernel γ (X a) (X i) := by
  rw [Matrix.offDiagRowSum_def]
  have hsum_all :
      (∑ v : GradIdx n_x d, ‖precondGradKernelMatrix X γ (Sum.inl a) v‖) =
        ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl a)‖ +
          ∑ v ∈ (Finset.univ : Finset (GradIdx n_x d)).erase (Sum.inl a),
            ‖precondGradKernelMatrix X γ (Sum.inl a) v‖ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl a : GradIdx n_x d))).symm
  have hsplit_all :
      (∑ v : GradIdx n_x d, ‖precondGradKernelMatrix X γ (Sum.inl a) v‖) =
        (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl i)‖) +
          ∑ j : Fin d, ∑ i : Fin n_x,
            ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, i))‖ := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl i)‖) =
      ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl a)‖ +
        ∑ i ∈ Finset.univ.erase a, ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl i)‖ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
  have h2 : ∀ j : Fin d,
      (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, i))‖) =
        ∑ i ∈ Finset.univ.erase a,
          ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, i))‖ := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp
  have hoff :
      (∑ v ∈ (Finset.univ : Finset (GradIdx n_x d)).erase (Sum.inl a),
          ‖precondGradKernelMatrix X γ (Sum.inl a) v‖) =
        (∑ i ∈ Finset.univ.erase a, ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inl i)‖) +
          ∑ j : Fin d, ∑ i ∈ Finset.univ.erase a,
            ‖precondGradKernelMatrix X γ (Sum.inl a) (Sum.inr (j, i))‖ := by
    simp_rw [h2] at hsplit_all
    linarith
  rw [hoff, Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk_pos : 0 < gaussianKernel γ (X a) (X i) := gaussianKernel_pos γ (X a) (X i)
  simp only [Real.norm_eq_abs, precondGradKernelMatrix_inl_inl, precondGradKernelMatrix_inl_inr,
    abs_mul, abs_of_pos hk_pos]
  rw [← Finset.sum_mul]
  ring

/-- Exact formula for the off-diagonal `ℓ₁` row sum of `K̃_∇(X; γ)` on any of the last `n_x d`
gradient rows (`Sum.inr (p, m)`). -/
theorem offDiagRowSum_precondGradKernelMatrix_inr {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (p : Fin d) (m : Fin n_x) :
    (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inr (p, m)) =
      ∑ i ∈ Finset.univ.erase m,
        (|scaledPoints X γ m p - scaledPoints X γ i p| +
          |1 - (scaledPoints X γ m p - scaledPoints X γ i p) ^ 2| +
          |scaledPoints X γ m p - scaledPoints X γ i p| *
            ∑ j ∈ Finset.univ.erase p, |scaledPoints X γ m j - scaledPoints X γ i j|) *
          gaussianKernel γ (X m) (X i) := by
  rw [Matrix.offDiagRowSum_def]
  have hsum_all :
      (∑ v : GradIdx n_x d, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) v‖) =
        ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, m))‖ +
          ∑ v ∈ (Finset.univ : Finset (GradIdx n_x d)).erase (Sum.inr (p, m)),
            ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) v‖ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inr (p, m) : GradIdx n_x d))).symm
  have hsplit_all :
      (∑ v : GradIdx n_x d, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) v‖) =
        (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inl i)‖) +
          ∑ j : Fin d, ∑ i : Fin n_x,
            ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖ := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl :
      (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inl i)‖) =
        ∑ i ∈ Finset.univ.erase m,
          ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inl i)‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp
  have hinr_p :
      (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, i))‖) =
        ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, m))‖ +
          ∑ i ∈ Finset.univ.erase m,
            ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, i))‖ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)).symm
  have hinr_ne : ∀ j ∈ Finset.univ.erase p,
      (∑ i : Fin n_x, ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖) =
        ∑ i ∈ Finset.univ.erase m,
          ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖ := fun j hj ↦ by
    have hjp : p ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp [hjp]
  have hsplit_j :
      (∑ j : Fin d, ∑ i : Fin n_x,
          ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖) =
        ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, m))‖ +
          (∑ i ∈ Finset.univ.erase m,
              ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, i))‖) +
            ∑ j ∈ Finset.univ.erase p, ∑ i ∈ Finset.univ.erase m,
              ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hinr_p,
      Finset.sum_congr rfl hinr_ne]
  have hoff :
      (∑ v ∈ (Finset.univ : Finset (GradIdx n_x d)).erase (Sum.inr (p, m)),
          ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) v‖) =
        (∑ i ∈ Finset.univ.erase m,
            ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inl i)‖) +
          (∑ i ∈ Finset.univ.erase m,
              ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, i))‖) +
            ∑ j ∈ Finset.univ.erase p, ∑ i ∈ Finset.univ.erase m,
              ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖ := by
    linarith
  rw [hoff, Finset.sum_comm (s := Finset.univ.erase p) (t := Finset.univ.erase m)]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk_pos : 0 < gaussianKernel γ (X m) (X i) := gaussianKernel_pos γ (X m) (X i)
  have h1 : ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inl i)‖ =
      |scaledPoints X γ m p - scaledPoints X γ i p| * gaussianKernel γ (X m) (X i) := by
    simp only [Real.norm_eq_abs, precondGradKernelMatrix_inr_inl, abs_mul, abs_neg,
      abs_of_pos hk_pos]
  have h2 : ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (p, i))‖ =
      |1 - (scaledPoints X γ m p - scaledPoints X γ i p) ^ 2| * gaussianKernel γ (X m) (X i) := by
    simp only [Real.norm_eq_abs, precondGradKernelMatrix_inr_inr, ↓reduceIte, sq, abs_mul,
      abs_of_pos hk_pos]
  have h3 : (∑ j ∈ Finset.univ.erase p,
      ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖) =
      (|scaledPoints X γ m p - scaledPoints X γ i p| *
        ∑ j ∈ Finset.univ.erase p, |scaledPoints X γ m j - scaledPoints X γ i j|) *
        gaussianKernel γ (X m) (X i) := by
    have hterm : ∀ j ∈ Finset.univ.erase p,
        ‖precondGradKernelMatrix X γ (Sum.inr (p, m)) (Sum.inr (j, i))‖ =
          (|scaledPoints X γ m p - scaledPoints X γ i p| *
            |scaledPoints X γ m j - scaledPoints X γ i j|) * gaussianKernel γ (X m) (X i) := by
      intro j hj
      have hpj : p ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [Real.norm_eq_abs, precondGradKernelMatrix_inr_inr, hpj, ↓reduceIte, zero_sub,
        abs_mul, abs_neg, abs_of_pos hk_pos]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, h2, h3]
  ring

/-- **Proposition `Prop_ura`**: for `1 ≤ n_x`, `1 ≤ d`, any evaluation points `X`, any
hyperparameters `γ`, and any of the first `n_x` rows (`Sum.inl a`), the off-diagonal `ℓ₁` row sum
of `K̃_∇(X; γ)` is at most `u_G(n_x, d)`. -/
theorem precondGradKernelMatrix_offDiagRowSum_inl_le {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 1 ≤ d)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (a : Fin n_x) :
    (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inl a) ≤ uG n_x d := by
  rw [offDiagRowSum_precondGradKernelMatrix_inl, uG_def]
  have hterm : ∀ i ∈ Finset.univ.erase a,
      (1 + ∑ j : Fin d, |scaledPoints X γ a j - scaledPoints X γ i j|) *
        gaussianKernel γ (X a) (X i) ≤ uGFactor d := by
    intro i _
    let w : Fin d → ℝ := fun j ↦ |scaledPoints X γ a j - scaledPoints X γ i j|
    have hw : ∀ j, 0 ≤ w j := fun j ↦ abs_nonneg _
    have hk_eq : gaussianKernel γ (X a) (X i) =
        Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) := by
      rw [gaussianKernel_eq_unit_scaled, gaussianKernel_def]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, sq_abs]
    rw [hk_eq]
    exact one_add_sum_mul_exp_le_uGFactor hd hw
  calc
    ∑ i ∈ Finset.univ.erase a,
        (1 + ∑ j : Fin d, |scaledPoints X γ a j - scaledPoints X γ i j|) *
          gaussianKernel γ (X a) (X i)
      ≤ ∑ _i ∈ Finset.univ.erase a, uGFactor d := Finset.sum_le_sum hterm
    _ = ((n_x : ℝ) - 1) * uGFactor d := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

/-- **Proposition `Prop_urb` (strict inequality for `2 ≤ n_x`, `1 ≤ d`)**: for any of the last
`n_x d` gradient rows (`Sum.inr (p, m)`), the off-diagonal `ℓ₁` row sum of `K̃_∇(X; γ)` is strictly
smaller than `u_G(n_x, d)`. -/
theorem precondGradKernelMatrix_offDiagRowSum_inr_lt {n_x d : ℕ} (hn : 2 ≤ n_x) (hd : 1 ≤ d)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (p : Fin d) (m : Fin n_x) :
    (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inr (p, m)) < uG n_x d := by
  rw [offDiagRowSum_precondGradKernelMatrix_inr, uG_def]
  have hterm : ∀ i ∈ Finset.univ.erase m,
      (|scaledPoints X γ m p - scaledPoints X γ i p| +
        |1 - (scaledPoints X γ m p - scaledPoints X γ i p) ^ 2| +
        |scaledPoints X γ m p - scaledPoints X γ i p| *
          ∑ j ∈ Finset.univ.erase p, |scaledPoints X γ m j - scaledPoints X γ i j|) *
        gaussianKernel γ (X m) (X i) < uGFactor d := by
    intro i _
    let w : Fin d → ℝ := fun j ↦ |scaledPoints X γ m j - scaledPoints X γ i j|
    have hw : ∀ j, 0 ≤ w j := fun j ↦ abs_nonneg _
    have hk_eq : gaussianKernel γ (X m) (X i) =
        Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (w j) ^ 2) := by
      rw [gaussianKernel_eq_unit_scaled, gaussianKernel_def]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, sq_abs]
    rw [hk_eq]
    have hgrad := grad_row_term_lt_uGFactor hd p hw
    dsimp only [w] at hgrad
    rwa [sq_abs] at hgrad
  have hne : (Finset.univ.erase m : Finset (Fin n_x)).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    omega
  calc
    ∑ i ∈ Finset.univ.erase m,
        (|scaledPoints X γ m p - scaledPoints X γ i p| +
          |1 - (scaledPoints X γ m p - scaledPoints X γ i p) ^ 2| +
          |scaledPoints X γ m p - scaledPoints X γ i p| *
            ∑ j ∈ Finset.univ.erase p, |scaledPoints X γ m j - scaledPoints X γ i j|) *
          gaussianKernel γ (X m) (X i)
      < ∑ _i ∈ Finset.univ.erase m, uGFactor d := Finset.sum_lt_sum_of_nonempty hne hterm
    _ = ((n_x : ℝ) - 1) * uGFactor d := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n_x), Nat.cast_one]

/-- **Proposition `Prop_urb` (non-strict inequality for all `1 ≤ n_x`, `1 ≤ d`)**: for any of the
last `n_x d` gradient rows (`Sum.inr (p, m)`), the off-diagonal `ℓ₁` row sum of `K̃_∇(X; γ)` is at
most `u_G(n_x, d)` (with both sides equal to `0` when `n_x = 1`). -/
theorem precondGradKernelMatrix_offDiagRowSum_inr_le {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 1 ≤ d)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) (p : Fin d) (m : Fin n_x) :
    (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inr (p, m)) ≤ uG n_x d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hm : (Finset.univ.erase m : Finset (Fin 1)) = ∅ := by
      ext i; fin_cases m; fin_cases i; simp
    rw [offDiagRowSum_precondGradKernelMatrix_inr, hm, Finset.sum_empty, uG_def]
    norm_num
  · exact (precondGradKernelMatrix_offDiagRowSum_inr_lt hn2 hd X γ p m).le

/-- **Gershgorin operator-norm bound**: for `1 ≤ n_x`, `1 ≤ d`, any evaluation points `X`, and any
hyperparameters `γ`, `‖K̃_∇(X; γ)‖ ≤ 1 + u_G(n_x, d)`. -/
theorem l2_opNorm_precondGradKernelMatrix_le {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 1 ≤ d)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    ‖precondGradKernelMatrix X γ‖ ≤ 1 + uG n_x d := by
  have hM : 0 ≤ 1 + uG n_x d := by linarith [uG_nonneg hn d]
  refine l2_opNorm_le_of_gershgorin_psd (posSemidef_precondGradKernelMatrix X γ) hM fun u ↦ ?_
  rw [isStandardized_precondGradKernelMatrix X γ u]
  rcases u with a | ⟨p, m⟩
  · linarith [precondGradKernelMatrix_offDiagRowSum_inl_le hn hd X γ a]
  · linarith [precondGradKernelMatrix_offDiagRowSum_inr_le hn hd X γ p m]

/-- **Main `O(n_x √d)` preconditioned condition-number bound (`Eq_etaKgtil`)**: for `1 ≤ n_x`,
`1 ≤ d`, `σ_K ≠ 0`, `1 < κ_max`, and any nugget `η ≥ etaKgtil n_x d κ_max`, the preconditioned
gradient-enhanced covariance matrix satisfies `κ₂(Σ̃_∇(X; γ, η)) ≤ κ_max` uniformly for all
evaluation points `X` and all hyperparameters `γ : Fin d → ℝ`. -/
theorem l2CondNumber_precondGradCovMatrix_le {n_x d : ℕ} (hn : 1 ≤ n_x) (hd : 1 ≤ d)
    {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaKgtil n_x d κ_max ≤ η)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (precondGradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max := by
  rw [precondGradCovMatrix_def]
  have hηpos : 0 < η := lt_of_lt_of_le (etaKgtil_pos hn d hκ) hη
  have hU : ‖precondGradKernelMatrix X γ‖ / (κ_max - 1) ≤ η := by
    have hop := l2_opNorm_precondGradKernelMatrix_le hn hd X γ
    have hdiv : ‖precondGradKernelMatrix X γ‖ / (κ_max - 1) ≤ etaKgtil n_x d κ_max := by
      rw [etaKgtil_def]
      exact div_le_div_of_nonneg_right hop (sub_pos.mpr hκ).le
    exact hdiv.trans hη
  exact l2CondNumber_sq_smul_add_smul_one_le_opNorm
    (posSemidef_precondGradKernelMatrix X γ) hσ hκ hηpos hU

end MainConditioningTheorem

/-! ### Stable Cholesky decomposition (`Alg_Stable_Cho`) and algebraic inverse identities -/

section StableCholesky

/-- Canonical equivalence `GradIdx n_x d ≃ Fin (n_x + d * n_x)` ordering the `n_x` function-value
rows first and the `d` gradient blocks of length `n_x` in lexicographic block order (`Eq_Kg_form`,
`Sec_ApxProof_Prop_urb`). -/
def gradIdxEquiv (n_x d : ℕ) : GradIdx n_x d ≃ Fin (n_x + d * n_x) :=
  (Equiv.sumCongr (Equiv.refl (Fin n_x)) finProdFinEquiv).trans finSumFinEquiv

/-- Definitional expansion of `gradIdxEquiv`. -/
theorem gradIdxEquiv_def (n_x d : ℕ) :
    gradIdxEquiv n_x d =
      (Equiv.sumCongr (Equiv.refl (Fin n_x)) finProdFinEquiv).trans finSumFinEquiv := by
  rfl

/-- Lower-triangularity on `GradIdx n_x d` with respect to the canonical block-row ordering
`gradIdxEquiv n_x d` (`M u v = 0` whenever `gradIdxEquiv n_x d u < gradIdxEquiv n_x d v`). -/
def IsGradLowerTriangular {n_x d : ℕ} (M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ) : Prop :=
  M.BlockTriangular (OrderDual.toDual ∘ gradIdxEquiv n_x d)

/-- Definitional expansion of `IsGradLowerTriangular`. -/
theorem isGradLowerTriangular_def {n_x d : ℕ} (M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ) :
    IsGradLowerTriangular M ↔ M.BlockTriangular (OrderDual.toDual ∘ gradIdxEquiv n_x d) := by
  rfl

/-- Entrywise characterization of `IsGradLowerTriangular`. -/
@[simp, grind =]
theorem isGradLowerTriangular_iff {n_x d : ℕ} {M : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ} :
    IsGradLowerTriangular M ↔
      ∀ u v : GradIdx n_x d, gradIdxEquiv n_x d u < gradIdxEquiv n_x d v → M u v = 0 := by
  exact ⟨fun h u v huv ↦ @h u v huv, fun h u v huv ↦ h u v huv⟩

/-- For any positive nugget `0 < η`, `K̃_∇(X; γ) + η I` is strictly positive definite. -/
theorem precondGradRegMatrix_posDef {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) :
    (precondGradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_precondGradKernelMatrix X γ)
    (Matrix.PosDef.one.smul hη)

/-- Canonical lower-triangular Cholesky factor `L̃` of `K̃_∇(X; γ) + η I` (`Alg_Stable_Cho`),
satisfying `L̃ * L̃ᵀ = K̃_∇ + η I` with strictly positive diagonal entries, obtained by transporting
the positive-definite Cholesky factorization on `Fin (n_x + d * n_x)` along `gradIdxEquiv n_x d`. -/
noncomputable def precondCholeskyFactor {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  let e := gradIdxEquiv n_x d
  let A_fin : Matrix (Fin (n_x + d * n_x)) (Fin (n_x + d * n_x)) ℝ :=
    (precondGradKernelMatrix X γ +
      η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)).submatrix e.symm e.symm
  have hA_fin : A_fin.PosDef := (precondGradRegMatrix_posDef X γ hη).submatrix e.symm.injective
  (Classical.choose
    (Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq hA_fin))ᵀ.submatrix e e

/-- Specification of `precondCholeskyFactor` (`Alg_Stable_Cho`): `L̃` is lower triangular with
respect to `gradIdxEquiv n_x d`, has strictly positive diagonal entries, and satisfies
`L̃ * L̃ᵀ = K̃_∇ + η I`. -/
theorem precondCholeskyFactor_spec {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) :
    let Ltil := precondCholeskyFactor X γ hη
    IsGradLowerTriangular Ltil ∧
      (∀ u, 0 < Ltil u u) ∧
      Ltil * Ltilᵀ = precondGradKernelMatrix X γ +
        η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ) := by
  let e := gradIdxEquiv n_x d
  let A_fin : Matrix (Fin (n_x + d * n_x)) (Fin (n_x + d * n_x)) ℝ :=
    (precondGradKernelMatrix X γ +
      η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)).submatrix e.symm e.symm
  have hA_fin : A_fin.PosDef := (precondGradRegMatrix_posDef X γ hη).submatrix e.symm.injective
  have hB := Classical.choose_spec
    (Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq hA_fin)
  rcases hB with ⟨hB_tri, hB_pos, hBB⟩
  dsimp only [precondCholeskyFactor]
  refine ⟨?_, fun u ↦ hB_pos (e u), ?_⟩
  · rw [isGradLowerTriangular_def]
    exact hB_tri.transpose.submatrix
  · set B := Classical.choose
      (Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq hA_fin)
    have hmul : Bᵀ.submatrix e e * (Bᵀ.submatrix e e)ᵀ = (Bᵀ * B).submatrix e e := by
      have htr : (Bᵀ.submatrix e e)ᵀ = B.submatrix e e := by ext u v; simp
      rw [htr, ← Matrix.submatrix_mul_equiv Bᵀ B e e e]
    have hBB_real : Bᵀ * B = A_fin := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBB
    rw [hmul, hBB_real]
    ext u v
    simp [A_fin, e]

/-- Unpreconditioned Cholesky factor `L = P * L̃` (`Alg_Stable_Cho`). -/
noncomputable def gradCholeskyFactor {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  precondMatrix (n_x := n_x) γ * precondCholeskyFactor X γ hη

/-- Definitional expansion of `gradCholeskyFactor`. -/
theorem gradCholeskyFactor_def {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) :
    gradCholeskyFactor X γ hη =
      precondMatrix (n_x := n_x) γ * precondCholeskyFactor X γ hη := by
  rfl

/-- When `∀ j, 0 < γ j` and `0 < η`, `L = P * L̃` is lower triangular with respect to
`gradIdxEquiv n_x d` and has strictly positive diagonal entries. -/
theorem gradCholeskyFactor_triangular_and_diag_pos {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) {η : ℝ} (hη : 0 < η) :
    IsGradLowerTriangular (gradCholeskyFactor X γ hη) ∧
      ∀ u, 0 < gradCholeskyFactor X γ hη u u := by
  have ⟨hLtil_tri, hLtil_pos, _⟩ := precondCholeskyFactor_spec X γ hη
  have hP_tri : (precondMatrix (n_x := n_x) γ).BlockTriangular
      (OrderDual.toDual ∘ gradIdxEquiv n_x d) := by
    rw [precondMatrix_def]
    exact Matrix.blockTriangular_diagonal _
  have htri : IsGradLowerTriangular (gradCholeskyFactor X γ hη) := by
    rw [isGradLowerTriangular_def, gradCholeskyFactor_def]
    exact Matrix.BlockTriangular.mul hP_tri ((isGradLowerTriangular_def _).mp hLtil_tri)
  refine ⟨htri, fun u ↦ ?_⟩
  rw [gradCholeskyFactor_def, precondMatrix_def, Matrix.diagonal_mul]
  rcases u with a | ⟨j, a⟩
  · simpa using hLtil_pos (Sum.inl a)
  · exact mul_pos (hγ j) (hLtil_pos (Sum.inr (j, a)))

/-- **Cholesky factorization identity (`Alg_Stable_Cho`)**: `L * Lᵀ = K_∇ + η • (P * P)` holds
unconditionally for all `X`, all `γ`, and `0 < η`. -/
theorem gradCholeskyFactor_mul_transpose {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) :
    let L := gradCholeskyFactor X γ hη
    let P := precondMatrix (n_x := n_x) γ
    L * Lᵀ = gradKernelMatrix X γ + η • (P * P) := by
  have ⟨_, _, hLtil⟩ := precondCholeskyFactor_spec X γ hη
  have hP_symm : (precondMatrix (n_x := n_x) γ)ᵀ = precondMatrix (n_x := n_x) γ := by
    simp [precondMatrix_def]
  calc
    gradCholeskyFactor X γ hη * (gradCholeskyFactor X γ hη)ᵀ
      = precondMatrix (n_x := n_x) γ *
          (precondCholeskyFactor X γ hη * (precondCholeskyFactor X γ hη)ᵀ) *
          precondMatrix (n_x := n_x) γ := by
        rw [gradCholeskyFactor_def, Matrix.transpose_mul, hP_symm, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc]
    _ = precondMatrix (n_x := n_x) γ *
          (precondGradKernelMatrix X γ +
            η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)) *
          precondMatrix (n_x := n_x) γ := by
        rw [hLtil]
    _ = precondMatrix (n_x := n_x) γ * precondGradKernelMatrix X γ *
            precondMatrix (n_x := n_x) γ +
          η • (precondMatrix (n_x := n_x) γ * precondMatrix (n_x := n_x) γ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = gradKernelMatrix X γ +
          η • (precondMatrix (n_x := n_x) γ * precondMatrix (n_x := n_x) γ) := by
        rw [← gradKernelMatrix_eq_precond_mul X γ]

/-- **Repaired Cholesky inverse identity (`Alg_Stable_Cho`)**: when `∀ j, γ j ≠ 0` and `0 < η`,
`(L * Lᵀ)⁻¹ = (K_∇ + η • (P * P))⁻¹` and
`(K_∇ + η • (P * P))⁻¹ = P⁻¹ * (K̃_∇ + η • 1)⁻¹ * P⁻¹`. -/
theorem gradCholeskyFactor_inv_mul_transpose {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) {η : ℝ} (hη : 0 < η) :
    let L := gradCholeskyFactor X γ hη
    let P := precondMatrix (n_x := n_x) γ
    (L * Lᵀ)⁻¹ = (gradKernelMatrix X γ + η • (P * P))⁻¹ ∧
      (gradKernelMatrix X γ + η • (P * P))⁻¹ =
        P⁻¹ * (precondGradKernelMatrix X γ +
          η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))⁻¹ * P⁻¹ := by
  have h1 := gradCholeskyFactor_mul_transpose X γ hη
  refine ⟨congrArg Inv.inv h1, ?_⟩
  set P := precondMatrix (n_x := n_x) γ
  set A := precondGradKernelMatrix X γ + η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ)
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_precondMatrix hγ)
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (precondGradRegMatrix_posDef X γ hη).isUnit
  have hPAP : gradKernelMatrix X γ + η • (P * P) = P * A * P := by
    calc
      gradKernelMatrix X γ + η • (P * P)
        = P * precondGradKernelMatrix X γ * P + η • (P * 1 * P) := by
          rw [← gradKernelMatrix_eq_precond_mul X γ, Matrix.mul_one]
      _ = P * (precondGradKernelMatrix X γ + η • 1) * P := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hPAP]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (P * A * P) * (P⁻¹ * A⁻¹ * P⁻¹)
      = P * A * ((P * P⁻¹) * (A⁻¹ * P⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = P * (A * A⁻¹) * P⁻¹ := by
        rw [Matrix.mul_nonsing_inv P hP_det, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = P * P⁻¹ := by rw [Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv P hP_det

end StableCholesky

/-! ### Joint intended-domain witness and compiled-source discrepancy counterexamples -/

section JointWitnessAndErrata

/-- **Joint intended-domain inhabitation witness**: exhibits a concrete non-degenerate
gradient-enhanced Gaussian process dataset (`n_x = 2`, `d = 2`, distinct evaluation points
`X = ![![0, 0], ![1, 2]]`, anisotropic positive hyperparameters `γ = ![2, 5]`, threshold
`κ_max = 10`, variance `σ_K = 1`) satisfying simultaneously:
1. `K_∇(X; γ)` is not a correlation matrix (`γ ≠ 1`).
2. `K̃_∇(X; γ)` is a correlation matrix.
3. With `η = etaKgtil 2 2 10`, `0 < η` and `κ₂(Σ̃_∇(X; γ, η)) ≤ 10`.
4. `L = gradCholeskyFactor X γ _` satisfies both `L * Lᵀ = K_∇ + η • (P * P)` and
   `(L * Lᵀ)⁻¹ = P⁻¹ * (K̃_∇ + η • 1)⁻¹ * P⁻¹`.
5. `etaKgtil 2 2 10` strictly satisfies the `O(n_x √d)` upper bound of `Lem_trend_etaKgtil`. -/
theorem intended_domain_joint_witness :
    let X : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 2]]
    let γ : Fin 2 → ℝ := ![2, 5]
    let η := etaKgtil 2 2 10
    let hη := etaKgtil_pos (by decide : 1 ≤ 2) 2 (by norm_num : (1 : ℝ) < 10)
    let P := precondMatrix (n_x := 2) γ
    let L := gradCholeskyFactor X γ hη
    ¬ IsCorrelationMatrix (gradKernelMatrix X γ) ∧
    IsCorrelationMatrix (precondGradKernelMatrix X γ) ∧
    0 < η ∧
    (precondGradCovMatrix 1 X γ η).l2CondNumber ≤ 10 ∧
    L * Lᵀ = gradKernelMatrix X γ + η • (P * P) ∧
    (L * Lᵀ)⁻¹ = P⁻¹ *
      (precondGradKernelMatrix X γ + η • (1 : Matrix (GradIdx 2 2) (GradIdx 2 2) ℝ))⁻¹ * P⁻¹ ∧
    etaKgtil 2 2 10 <
      (1 + ((2 : ℝ) - 1) * (1 + Real.sqrt 2) * Real.exp (-(3 - Real.sqrt 5) / 4)) / (10 - 1) := by
  intro X γ η hη P L
  have hγ_pos : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hγ_ne : ∀ j : Fin 2, γ j ≠ 0 := fun j ↦ (hγ_pos j).ne'
  have hinv := gradCholeskyFactor_inv_mul_transpose X hγ_ne hη
  refine ⟨?_, ?_, hη, ?_, ?_, hinv.1.trans hinv.2, ?_⟩
  · rw [isCorrelationMatrix_gradKernelMatrix_iff (by decide : 0 < 2) X hγ_pos]
    intro h
    have h0 := h 0
    norm_num [γ] at h0
  · exact isCorrelationMatrix_precondGradKernelMatrix X γ
  · exact l2CondNumber_precondGradCovMatrix_le (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      one_ne_zero (by norm_num : (1 : ℝ) < 10) le_rfl X γ
  · exact gradCholeskyFactor_mul_transpose X γ hη
  · exact etaKgtil_lt_sqrt_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 2)
      (by norm_num : (1 : ℝ) < 10)

/-- Counterexample witness for the extra outer inverse on `(1 / σ_K) • P⁻¹` at `n_x = 1, d = 1`,
`X = ![![0]]`, `γ = ![2]`, and `σ_K = 1`:
`((1 / 1) • P⁻¹)⁻¹ * Σ_∇(X; γ, 0) * ((1 / 1) • P⁻¹)⁻¹ ≠ K̃_∇(X; γ)`. -/
theorem errata_sec3_outer_inv_counterexample :
    let X : Fin 1 → Fin 1 → ℝ := ![![0]]
    let γ : Fin 1 → ℝ := ![2]
    let P := precondMatrix (n_x := 1) γ
    ((1 / (1 : ℝ)) • P⁻¹)⁻¹ * gradCovMatrix 1 X γ 0 * ((1 / (1 : ℝ)) • P⁻¹)⁻¹ ≠
      precondGradKernelMatrix X γ := by
  dsimp only
  set X : Fin 1 → Fin 1 → ℝ := ![![0]]
  set γ : Fin 1 → ℝ := ![2]
  intro h
  have hγ : ∀ j : Fin 1, γ j ≠ 0 := fun j ↦ by fin_cases j; norm_num [γ]
  have hPinv := precondMatrix_inv (n_x := 1) hγ
  have hPinv_inv : ((precondMatrix (n_x := 1) γ)⁻¹)⁻¹ = precondMatrix (n_x := 1) γ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hPinv, precondMatrix_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := GradIdx 1 1) (α := ℝ) using 1
    congr 1; ext u; rcases u with a | ⟨i, a⟩
    · simp
    · simp [inv_mul_cancel₀ (hγ i)]
  simp only [one_div, inv_one, one_smul, hPinv_inv, gradCovMatrix_def, one_pow,
    zero_smul, add_zero] at h
  rw [precondMatrix_def] at h
  have h_entry := Matrix.ext_iff.mpr h (Sum.inr (0, 0)) (Sum.inr (0, 0))
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h_entry
  have hdiag_kg : gradKernelMatrix X γ (Sum.inr (0, 0)) (Sum.inr (0, 0)) = 4 := by
    rw [gradKernelMatrix_diag]
    norm_num [γ]
  have hdiag_kgtil : precondGradKernelMatrix X γ (Sum.inr (0, 0)) (Sum.inr (0, 0)) = 1 :=
    isStandardized_precondGradKernelMatrix X γ (Sum.inr (0, 0))
  rw [hdiag_kg, hdiag_kgtil] at h_entry
  norm_num [γ] at h_entry

/-- Counterexample witness for the omitted inverse exponent on `L * Lᵀ` after `Alg_Stable_Cho` at
`n_x = 1, d = 1`, `X = ![![0]]`, `γ = ![2]`, and `η = 1`:
`L * Lᵀ ≠ (K_∇ + 1 • (P * P))⁻¹`. -/
theorem errata_sec5_cholesky_inv_counterexample :
    let X : Fin 1 → Fin 1 → ℝ := ![![0]]
    let γ : Fin 1 → ℝ := ![2]
    let P := precondMatrix (n_x := 1) γ
    let L := gradCholeskyFactor X γ zero_lt_one
    L * Lᵀ ≠ (gradKernelMatrix X γ + (1 : ℝ) • (P * P))⁻¹ := by
  intro X γ P L h
  have hLL := gradCholeskyFactor_mul_transpose X γ zero_lt_one
  change L * Lᵀ = gradKernelMatrix X γ + (1 : ℝ) • (P * P) at hLL
  set M := gradKernelMatrix X γ + (1 : ℝ) • (P * P)
  have hM_diag : M = Matrix.diagonal (fun u : GradIdx 1 1 ↦
      match u with | Sum.inl _ => (2 : ℝ) | Sum.inr _ => 8) := by
    ext u v
    rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
    · fin_cases a; fin_cases b
      simp [M, P, precondMatrix_def, gradKernelMatrix_diag]
      norm_num
    · fin_cases a; fin_cases j; fin_cases b
      simp [M, P, precondMatrix_def, gaussianKernelDerivRight_def, X]
    · fin_cases i; fin_cases a; fin_cases b
      simp [M, P, precondMatrix_def, gaussianKernelDerivLeft_def, X]
    · fin_cases i; fin_cases a; fin_cases j; fin_cases b
      simp [M, P, precondMatrix_def, gaussianKernelMixedDeriv_def, X, γ]
      norm_num
  have hMinv : M⁻¹ = Matrix.diagonal (fun u : GradIdx 1 1 ↦
      match u with | Sum.inl _ => (1 / 2 : ℝ) | Sum.inr _ => 1 / 8) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_diag, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := GradIdx 1 1) (α := ℝ) using 1
    congr 1; ext u; rcases u with a | ⟨i, a⟩ <;> norm_num
  have heq : M = M⁻¹ := hLL.symm.trans h
  rw [hMinv, hM_diag] at heq
  have h00 := congrArg (fun N ↦ N (Sum.inl 0) (Sum.inl 0)) heq
  simp only [Matrix.diagonal_apply_eq] at h00
  norm_num at h00

/-- Counterexample witness for the omitted factor `1 / 2` in `Eq_urb_d1` (`Lem_g1_max_d1`) at
`n_x = 2, d = 1`: `u_G(2, 1) ≠ (2 - 1) * (1 + √5) * exp (-(3 - √5) / 4)`. -/
theorem errata_apx_eq_urb_d1_missing_half :
    uG 2 1 ≠ ((2 : ℝ) - 1) * (1 + Real.sqrt 5) * Real.exp (-(3 - Real.sqrt 5) / 4) := by
  rw [uG_def, uGFactor_one]
  intro h
  have hepos : 0 < Real.exp (-(3 - Real.sqrt 5) / 4) := Real.exp_pos _
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Counterexample witness refuting strict `<` at `n_x = 1` in `Prop_urb` (`d = 1`),
`Lem_trend_etaKgtil` (`d = 1, κ_max = 10`), `Lem_g3_geq_g2` (`ν = 1 / 2, d = 2`), and
`Lem_g4_geq_g2` (`ν = 1, d = 2`), as well as refuting `g₁(ν*, 0; 1) < uGFactor 1` at
`ν* = (-1 + √5) / 2`. -/
theorem errata_nx_one_strict_ineq_counterexample (X : Fin 1 → Fin 1 → ℝ) (γ : Fin 1 → ℝ) :
    ¬ ((precondGradKernelMatrix X γ).offDiagRowSum (Sum.inr (0, 0)) < uG 1 1) ∧
    ¬ (etaKgtil 1 1 10 <
        (1 + ((1 : ℝ) - 1) * (1 + Real.sqrt (1 : ℝ)) * Real.exp (-(3 - Real.sqrt 5) / 4)) /
          (10 - 1)) ∧
    ¬ (((1 : ℝ) - 1) * g2 (1 / 2) 2 < uG 1 2) ∧
    ¬ (((1 : ℝ) - 1) * g2 1 2 < uG 1 2) ∧
    ¬ (g1 ((-1 + Real.sqrt 5) / 2) 0 1 < uGFactor 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hrow : (precondGradKernelMatrix X γ).offDiagRowSum (Sum.inr (0, 0)) = 0 := by
      rw [offDiagRowSum_precondGradKernelMatrix_inr]
      have hempty : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext i; fin_cases i; simp
      rw [hempty, Finset.sum_empty]
    have huG : uG 1 1 = 0 := by simp [uG_def]
    rw [hrow, huG]
    exact lt_irrefl 0
  · simp [etaKgtil_def, uG_def]
  · simp [uG_def]
  · simp [uG_def]
  · rw [g1_d1_eq_uGFactor_at_opt 0]
    exact lt_irrefl _

end JointWitnessAndErrata

end Papers.arxiv_2307_05855
