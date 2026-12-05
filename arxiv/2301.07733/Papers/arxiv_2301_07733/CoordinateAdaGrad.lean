module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v1),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2301_07733.CoreTheory

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# D-Adapted AdaGrad in the Coordinate-Wise Setting

Formalization of D-Adapted AdaGrad (`alg:dadapt-adagrad`), its asymptotic convergence rate
(`thm:thm-adagrad`), and the coordinate-wise dual-averaging theory in Section 3 and Appendix C of
`opt2022.tex` (`arXiv:2301.07733v1`), proved under standard Lean
axioms.

## Main declarations

- **Coordinate norms, diagonal scaling & Loewner order on `EuclideanSpace ℝ (Fin p)`**:
  `Papers.arxiv_2301_07733.vecL1Norm`, `Papers.arxiv_2301_07733.vecLInfNorm`,
  `Papers.arxiv_2301_07733.inner_le_vecL1Norm_mul_vecLInfNorm`,
  `Papers.arxiv_2301_07733.diagInvApply`, `Papers.arxiv_2301_07733.diagInvNormSq`,
  `Papers.arxiv_2301_07733.diagonal_mulVec_diagInvApply`,
  `Papers.arxiv_2301_07733.inv_diagonal_mulVec_eq_diagInvApply`,
  `Papers.arxiv_2301_07733.posSemidef_sub_diagonal_iff`.
- **Matrix-weighted inner product & coordinate-wise gradient sum bounds**:
  `Papers.arxiv_2301_07733.coord_inner_sum_le`,
  `Papers.arxiv_2301_07733.coord_inner_sum_le_of_posSemidef`,
  `Papers.arxiv_2301_07733.coord_sum_sq_div_sqrt_le`,
  `Papers.arxiv_2301_07733.coord_sum_sq_div_sqrt_le_succ`,
  `Papers.arxiv_2301_07733.exists_counterexample_coord_bound_one_sided`.
- **General coordinate-wise regret & distance lower bound**:
  `Papers.arxiv_2301_07733.coordDistCand`,
  `Papers.arxiv_2301_07733.coord_weighted_suboptimality_le`,
  `Papers.arxiv_2301_07733.coordDistCand_le_vecLInfNorm`.
- **D-Adapted AdaGrad sequences, direction bound & asymptotic convergence**:
  `Papers.arxiv_2301_07733.adaGradIterate`, `Papers.arxiv_2301_07733.adaGradGrad`,
  `Papers.arxiv_2301_07733.adaGradDir`, `Papers.arxiv_2301_07733.adaGradScale`,
  `Papers.arxiv_2301_07733.adaGradDiagMatrix`, `Papers.arxiv_2301_07733.adaGradDistCand`,
  `Papers.arxiv_2301_07733.adaGradDistBound`, `Papers.arxiv_2301_07733.adaGradAvgIterate`,
  `Papers.arxiv_2301_07733.adaGradDiagMatrix_posDef`,
  `Papers.arxiv_2301_07733.adaGradDiagMatrix_sub_posSemidef`,
  `Papers.arxiv_2301_07733.adaGradDistBound_le_vecLInfNorm`,
  `Papers.arxiv_2301_07733.vecL1Norm_adaGradDir_succ_le`,
  `Papers.arxiv_2301_07733.sum_adaGradDistBound_mul_suboptimality_le`,
  `Papers.arxiv_2301_07733.exists_adaGradAvgIterate_suboptimality_le`,
  `Papers.arxiv_2301_07733.adaGradAvgIterate_suboptimality_isBigO_scale`,
  `Papers.arxiv_2301_07733.adaGradAvgIterate_suboptimality_isBigO`,
  `Papers.arxiv_2301_07733.exists_convex_adagrad_instance`.

## Source correspondence

- `alg:dadapt-adagrad` (`opt2022.tex:249-271, 1099-1112`): `adaGradIterate`, `adaGradGrad`,
  `adaGradDir`, `adaGradScale`, `adaGradDiagMatrix`, `adaGradDistCand`, `adaGradDistBound`,
  `adaGradAvgIterate`.
- `lem:ip-expansion-mat` (`opt2022.tex:1115-1139`): `coord_inner_sum_le`,
  `coord_inner_sum_le_of_posSemidef`.
- `prop:gradient-bound-coord` (`eq:duchi_coord`, `opt2022.tex:1141-1148`):
  `coord_sum_sq_div_sqrt_le`, `coord_sum_sq_div_sqrt_le_succ`,
  `exists_counterexample_coord_bound_one_sided`.
- `lem:key-coord` (`opt2022.tex:1150-1170`): `coord_weighted_suboptimality_le`.
- `thm:d-bound-coord` (`opt2022.tex:1172-1192`): `coordDistCand_le_vecLInfNorm`,
  `adaGradDistBound_le_vecLInfNorm`.
- `lem:s_bound_coord` (`opt2022.tex:1193-1233`): `vecL1Norm_adaGradDir_succ_le`.
- `thm:thm-adagrad` (`opt2022.tex:236-244, 1235-1283`):
  `sum_adaGradDistBound_mul_suboptimality_le`, `exists_adaGradAvgIterate_suboptimality_le`,
  `adaGradAvgIterate_suboptimality_isBigO_scale`, `adaGradAvgIterate_suboptimality_isBigO`.

## Formalization Notes

- In `prop:gradient-bound-coord` (`opt2022.tex:1147`, `arXiv:2301.07733v1`), the coordinate bound
  is printed as one-sided `G ≥ g_{ij}` rather than two-sided `|g_{ij}| ≤ G` (equivalently
  `‖g_i‖_∞ ≤ G`). Under one-sided `g_{ij} ≤ G`, negative coordinates make `g_{ij}^2` arbitrarily
  large (`exists_counterexample_coord_bound_one_sided`); `coord_sum_sq_div_sqrt_le` proves the
  exact inequality under `|(g k).ofLp j| ≤ G` (consistent with `G_∞ = max_x ‖∇f(x)‖_∞` in
  `thm:thm-adagrad`).
- In the final line of the proof of `thm:thm-adagrad` (`opt2022.tex:1279-1281`,
  `arXiv:2301.07733v1`), `G_∞^2 + ∑_{k=0}^n g_{kj}^2 ≤ (n + 2) G_∞^2 ≤ 2 (n + 1) G_∞^2` introduces
  a factor of `√2` in the explicit finite-`n` constant (`16 √2`), leaving the stated asymptotic
  `O(p G_∞ D_∞ / √(n + 1))` conclusion of `thm:thm-adagrad` unchanged.
-/

public section

open Finset Filter Asymptotics
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2301_07733

/-! ### Coordinate norms, diagonal matrix scaling, and Loewner order -/

section CoordNormsAndScaling

/-- Coordinate `ℓ₁` norm on `EuclideanSpace ℝ (Fin p)`, bridged to Mathlib's `PiLp 1`. -/
noncomputable def vecL1Norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖WithLp.toLp 1 (WithLp.ofLp v)‖

/-- Definitional unfolding of `vecL1Norm`. -/
theorem vecL1Norm_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    vecL1Norm v = ‖WithLp.toLp 1 (WithLp.ofLp v)‖ := by
  rfl

/-- Coordinate sum formula for `vecL1Norm`. -/
@[simp]
theorem vecL1Norm_eq_sum {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    vecL1Norm v = ∑ i : Fin p, |v.ofLp i| := by
  rw [vecL1Norm_def, PiLp.norm_eq_sum (by simp)]
  simp [Real.norm_eq_abs]

/-- The `ℓ₁` norm of zero vanishes. -/
theorem vecL1Norm_zero (p : ℕ) : vecL1Norm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ vecL1Norm v :=
  norm_nonneg _

/-- For a coordinatewise nonnegative vector `a : Fin p → ℝ`, `vecL1Norm (WithLp.toLp 2 a)` equals
the sum of its coordinates. -/
theorem vecL1Norm_toLp_of_nonneg {p : ℕ} {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    vecL1Norm (WithLp.toLp 2 a) = ∑ i : Fin p, a i := by
  rw [vecL1Norm_eq_sum]
  exact sum_congr rfl fun i _ ↦ abs_of_nonneg (ha i)

/-- Coordinate `ℓ_∞` norm on `EuclideanSpace ℝ (Fin p)`, bridged to Mathlib's `Pi` sup norm. -/
noncomputable def vecLInfNorm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖WithLp.ofLp v‖

/-- Definitional unfolding of `vecLInfNorm`. -/
theorem vecLInfNorm_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    vecLInfNorm v = ‖WithLp.ofLp v‖ := by
  rfl

/-- The `ℓ_∞` norm of zero vanishes. -/
@[simp]
theorem vecLInfNorm_zero (p : ℕ) : vecLInfNorm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  rw [vecLInfNorm_def]
  simp

/-- Nonnegativity of `vecLInfNorm`. -/
theorem vecLInfNorm_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ vecLInfNorm v :=
  norm_nonneg _

/-- Every coordinate magnitude is bounded above by `vecLInfNorm`. -/
theorem abs_ofLp_le_vecLInfNorm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    |v.ofLp i| ≤ vecLInfNorm v := by
  rw [vecLInfNorm_def, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (WithLp.ofLp v) i

/-- Characterization of `vecLInfNorm v ≤ C` for `0 ≤ C` via coordinatewise bounds. -/
theorem vecLInfNorm_le_iff {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} {C : ℝ} (hC : 0 ≤ C) :
    vecLInfNorm v ≤ C ↔ ∀ i : Fin p, |v.ofLp i| ≤ C := by
  rw [vecLInfNorm_def, pi_norm_le_iff_of_nonneg hC]
  simp [Real.norm_eq_abs]

/-- Coordinatewise Hölder inequality pairing `vecL1Norm` and `vecLInfNorm` against the standard
Euclidean inner product. -/
theorem inner_le_vecL1Norm_mul_vecLInfNorm {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫_ℝ ≤ vecL1Norm u * vecLInfNorm v := by
  rw [PiLp.inner_apply, vecL1Norm_eq_sum, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have h1 : ⟪u.ofLp i, v.ofLp i⟫_ℝ = u.ofLp i * v.ofLp i := by
    simp [mul_comm]
  rw [h1]
  calc u.ofLp i * v.ofLp i
      ≤ |u.ofLp i * v.ofLp i| := le_abs_self _
    _ = |u.ofLp i| * |v.ofLp i| := abs_mul _ _
    _ ≤ |u.ofLp i| * vecLInfNorm v :=
        mul_le_mul_of_nonneg_left (abs_ofLp_le_vecLInfNorm v i) (abs_nonneg _)

/-- Action of the inverse diagonal matrix `(\mathrm{diag}(a))⁻¹` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def diagInvApply {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ (a i)⁻¹ * v.ofLp i)

/-- Definitional unfolding of `diagInvApply`. -/
theorem diagInvApply_def {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    diagInvApply a v = WithLp.toLp 2 (fun i ↦ (a i)⁻¹ * v.ofLp i) := by
  rfl

/-- Coordinate access for `diagInvApply`. -/
@[simp]
theorem diagInvApply_ofLp {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (diagInvApply a v).ofLp i = (a i)⁻¹ * v.ofLp i := by
  rfl

/-- `diagInvApply` maps zero to zero. -/
@[simp]
theorem diagInvApply_zero {p : ℕ} (a : Fin p → ℝ) :
    diagInvApply a (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i
  simp

/-- Bridge to `Matrix.diagonal`: when `a` has nonzero coordinates, `Matrix.diagonal a` is the left
inverse of `diagInvApply a`. -/
theorem diagonal_mulVec_diagInvApply {p : ℕ} {a : Fin p → ℝ} (ha : ∀ i, a i ≠ 0)
    (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.diagonal a *ᵥ WithLp.ofLp (diagInvApply a v) = WithLp.ofLp v := by
  ext i
  rw [Matrix.mulVec_diagonal, diagInvApply_ofLp, ← mul_assoc, mul_inv_cancel₀ (ha i), one_mul]

/-- Bridge to `(Matrix.diagonal a)⁻¹`: when `a` has nonzero coordinates, the nonsingular matrix
inverse of `Matrix.diagonal a` agrees with `diagInvApply a`. -/
theorem inv_diagonal_mulVec_eq_diagInvApply {p : ℕ} {a : Fin p → ℝ} (ha : ∀ i, a i ≠ 0)
    (v : EuclideanSpace ℝ (Fin p)) :
    (Matrix.diagonal a)⁻¹ *ᵥ WithLp.ofLp v = WithLp.ofLp (diagInvApply a v) := by
  have hdet : IsUnit (Matrix.diagonal a).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun i _ ↦ ha i
  calc (Matrix.diagonal a)⁻¹ *ᵥ WithLp.ofLp v
      = (Matrix.diagonal a)⁻¹ *ᵥ (Matrix.diagonal a *ᵥ WithLp.ofLp (diagInvApply a v)) := by
          rw [diagonal_mulVec_diagInvApply ha v]
    _ = ((Matrix.diagonal a)⁻¹ * Matrix.diagonal a) *ᵥ WithLp.ofLp (diagInvApply a v) := by
          rw [Matrix.mulVec_mulVec]
    _ = WithLp.ofLp (diagInvApply a v) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Loewner order `Matrix.diagonal a ≼ Matrix.diagonal b` (expressed as positive semidefiniteness
of `Matrix.diagonal b - Matrix.diagonal a`) is equivalent to coordinatewise `a i ≤ b i`. -/
theorem posSemidef_sub_diagonal_iff {p : ℕ} (a b : Fin p → ℝ) :
    (Matrix.diagonal b - Matrix.diagonal a).PosSemidef ↔ ∀ i, a i ≤ b i := by
  rw [Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ sub_nonneg

/-- Squared inverse-diagonal Mahalanobis norm `‖v‖_{A⁻¹}^2 = ⟪v, A⁻¹ v⟫`. -/
noncomputable def diagInvNormSq {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪v, diagInvApply a v⟫_ℝ

/-- Definitional unfolding of `diagInvNormSq`. -/
theorem diagInvNormSq_def {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    diagInvNormSq a v = ⟪v, diagInvApply a v⟫_ℝ := by
  rfl

/-- Coordinate sum formula for `diagInvNormSq`. -/
@[simp]
theorem diagInvNormSq_eq_sum {p : ℕ} (a : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    diagInvNormSq a v = ∑ i : Fin p, (v.ofLp i) ^ 2 / a i := by
  rw [diagInvNormSq_def, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [diagInvApply_ofLp, RCLike.inner_apply, conj_trivial]
  ring

/-- `diagInvNormSq` at zero vanishes. -/
theorem diagInvNormSq_zero {p : ℕ} (a : Fin p → ℝ) :
    diagInvNormSq a (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp

/-- Nonnegativity of `diagInvNormSq` for nonnegative diagonal scales. -/
theorem diagInvNormSq_nonneg {p : ℕ} {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ diagInvNormSq a v := by
  rw [diagInvNormSq_eq_sum]
  exact sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (ha i)

/-- Antitonicity of `diagInvNormSq` in positive diagonal scales: if `0 < a i ≤ b i` for all `i`,
then `diagInvNormSq b v ≤ diagInvNormSq a v`. -/
theorem diagInvNormSq_anti {p : ℕ} {a b : Fin p → ℝ} (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) (v : EuclideanSpace ℝ (Fin p)) :
    diagInvNormSq b v ≤ diagInvNormSq a v := by
  rw [diagInvNormSq_eq_sum, diagInvNormSq_eq_sum]
  exact sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) (ha i) (hab i)

private lemma half_diagInvNormSq_add_smul {p : ℕ} (a : Fin p → ℝ) (lam : ℝ)
    (u w : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * diagInvNormSq a (u + lam • w) =
      (1 / 2 : ℝ) * diagInvNormSq a u + lam * ⟪w, diagInvApply a u⟫_ℝ +
        (1 / 2 : ℝ) * lam ^ 2 * diagInvNormSq a w := by
  simp only [diagInvNormSq_eq_sum, PiLp.inner_apply, diagInvApply_ofLp, RCLike.inner_apply,
    conj_trivial, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hcoord : (u + lam • w).ofLp i = u.ofLp i + lam * w.ofLp i := rfl
  rw [hcoord, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

end CoordNormsAndScaling

/-! ### Matrix-weighted inner product expansion and coordinate gradient sum bounds -/

section MatrixInnerAndGradBounds

/-- **Matrix-weighted inner product expansion**: for `s 0 = 0`, `s (k + 1) = s k + lam k • g k`,
and positive coordinatewise nondecreasing diagonal scales `a`,
`-∑ k ≤ n, lam k * ⟪g k, A_k⁻¹ s k⟫ ≤ -(1 / 2) * ‖s (n + 1)‖_{A_{n+1}⁻¹}^2
  + (1 / 2) * ∑ k ≤ n, lam k ^ 2 * ‖g k‖_{A_k⁻¹}^2`. -/
theorem coord_inner_sum_le {p : ℕ} {s g : ℕ → EuclideanSpace ℝ (Fin p)}
    {a : ℕ → Fin p → ℝ} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (ha_pos : ∀ k i, 0 < a k i) (ha_mono : ∀ k i, a k i ≤ a (k + 1) i) (n : ℕ) :
    -(∑ k ∈ range (n + 1), lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ) ≤
      -(1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) +
        (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k) := by
  have hstep : ∀ k,
      -(lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ) ≤
        ((1 / 2 : ℝ) * diagInvNormSq (a k) (s k) -
            (1 / 2 : ℝ) * diagInvNormSq (a (k + 1)) (s (k + 1))) +
          (1 / 2 : ℝ) * (lam k ^ 2 * diagInvNormSq (a k) (g k)) := by
    intro k
    have hanti :
        (1 / 2 : ℝ) * diagInvNormSq (a (k + 1)) (s (k + 1)) ≤
          (1 / 2 : ℝ) * diagInvNormSq (a k) (s (k + 1)) :=
      mul_le_mul_of_nonneg_left (diagInvNormSq_anti (ha_pos k) (ha_mono k) (s (k + 1)))
        (by norm_num)
    have hexp := half_diagInvNormSq_add_smul (a k) (lam k) (s k) (g k)
    rw [← hs k] at hexp
    linarith
  have hsum_le :
      -(∑ k ∈ range (n + 1), lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ) ≤
        (∑ k ∈ range (n + 1),
            ((1 / 2 : ℝ) * diagInvNormSq (a k) (s k) -
              (1 / 2 : ℝ) * diagInvNormSq (a (k + 1)) (s (k + 1)))) +
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k) := by
    rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ ↦ hstep k
  have htel :
      ∑ k ∈ range (n + 1),
          ((1 / 2 : ℝ) * diagInvNormSq (a k) (s k) -
            (1 / 2 : ℝ) * diagInvNormSq (a (k + 1)) (s (k + 1))) =
        -(1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) := by
    rw [sum_range_sub' (fun k ↦ (1 / 2 : ℝ) * diagInvNormSq (a k) (s k)) (n + 1)]
    simp [hs0]
  rw [htel] at hsum_le
  exact hsum_le

/-- Loewner-order formulation of `coord_inner_sum_le` when `Matrix.diagonal (a k)` is positive
definite and `Matrix.diagonal (a (k + 1)) - Matrix.diagonal (a k)` is positive semidefinite. -/
theorem coord_inner_sum_le_of_posSemidef {p : ℕ} {s g : ℕ → EuclideanSpace ℝ (Fin p)}
    {a : ℕ → Fin p → ℝ} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hA_pos : ∀ k, (Matrix.diagonal (a k)).PosDef)
    (hA_mono : ∀ k, (Matrix.diagonal (a (k + 1)) - Matrix.diagonal (a k)).PosSemidef) (n : ℕ) :
    -(∑ k ∈ range (n + 1), lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ) ≤
      -(1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) +
        (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k) :=
  coord_inner_sum_le hs0 hs
    (fun k ↦ Matrix.posDef_diagonal_iff.mp (hA_pos k))
    (fun k ↦ (posSemidef_sub_diagonal_iff (a k) (a (k + 1))).mp (hA_mono k)) n

/-- **Coordinate-wise AdaGrad gradient sum bound**: if `|(g k).ofLp j| ≤ G` for all `k` and `j`,
then
`∑ j, ∑ k ≤ n, g_{kj}^2 / √(G^2 + ∑ i < k, g_{ij}^2) ≤ 2 * ∑ j, √(G^2 + ∑ k < n, g_{kj}^2)`. -/
theorem coord_sum_sq_div_sqrt_le {p : ℕ} {g : ℕ → EuclideanSpace ℝ (Fin p)} {G : ℝ}
    (hg : ∀ k j, |(g k).ofLp j| ≤ G) (n : ℕ) :
    ∑ j : Fin p, ∑ k ∈ range (n + 1),
        ((g k).ofLp j) ^ 2 / Real.sqrt (G ^ 2 + ∑ i ∈ range k, ((g i).ofLp j) ^ 2) ≤
      2 * ∑ j : Fin p, Real.sqrt (G ^ 2 + ∑ k ∈ range n, ((g k).ofLp j) ^ 2) := by
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have h1 := sum_norm_sq_div_sqrt_add_le (E := ℝ) (g := fun k ↦ (g k).ofLp j)
    (G := G) (fun k ↦ by simpa [Real.norm_eq_abs] using hg k j) n
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hgn_sq : ((g n).ofLp j) ^ 2 ≤ G ^ 2 := by
    nlinarith [abs_nonneg ((g n).ofLp j), sq_abs ((g n).ofLp j), hg n j]
  have hsum_le :
      ∑ k ∈ range (n + 1), ((g k).ofLp j) ^ 2 ≤
        G ^ 2 + ∑ k ∈ range n, ((g k).ofLp j) ^ 2 := by
    rw [sum_range_succ]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) zero_le_two)

/-- Corollary of `coord_sum_sq_div_sqrt_le` extending the right-hand sum through index `n`. -/
theorem coord_sum_sq_div_sqrt_le_succ {p : ℕ} {g : ℕ → EuclideanSpace ℝ (Fin p)} {G : ℝ}
    (hg : ∀ k j, |(g k).ofLp j| ≤ G) (n : ℕ) :
    ∑ j : Fin p, ∑ k ∈ range (n + 1),
        ((g k).ofLp j) ^ 2 / Real.sqrt (G ^ 2 + ∑ i ∈ range k, ((g i).ofLp j) ^ 2) ≤
      2 * ∑ j : Fin p, Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ((g k).ofLp j) ^ 2) := by
  refine (coord_sum_sq_div_sqrt_le hg n).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
  rw [sum_range_succ]
  linarith [sq_nonneg ((g n).ofLp j)]

/-- Counterexample showing that weakening `|(g k).ofLp j| ≤ G` to the one-sided inequality
`(g k).ofLp j ≤ G` invalidates the coordinate-wise gradient sum bound (`p = 1`, `n = 0`, `G = 1`,
`g_0 = (-2)`). -/
theorem exists_counterexample_coord_bound_one_sided :
    ∃ (p n : ℕ) (G : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin p)),
      0 < p ∧ 0 < G ∧ (∀ k j, (g k).ofLp j ≤ G) ∧
        2 * ∑ j : Fin p, Real.sqrt (G ^ 2 + ∑ k ∈ range n, ((g k).ofLp j) ^ 2) <
          ∑ j : Fin p, ∑ k ∈ range (n + 1),
            ((g k).ofLp j) ^ 2 / Real.sqrt (G ^ 2 + ∑ i ∈ range k, ((g i).ofLp j) ^ 2) := by
  refine ⟨1, 0, 1, fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-2 : ℝ)), Nat.one_pos, zero_lt_one,
    fun _ _ ↦ by norm_num, ?_⟩
  simp
  norm_num

end MatrixInnerAndGradBounds

/-! ### General coordinate-wise regret and initial `ℓ_∞`-distance lower bound -/

section GeneralCoordRegret

/-- Candidate `ℓ_∞`-distance lower bound `dHat_{n+1}` in the coordinate-wise setting. -/
noncomputable def coordDistCand {p : ℕ} (s g : ℕ → EuclideanSpace ℝ (Fin p))
    (a : ℕ → Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (diagInvNormSq (a (n + 1)) (s (n + 1)) -
      ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k)) /
    (2 * vecL1Norm (s (n + 1)))

/-- Definitional unfolding of `coordDistCand`. -/
theorem coordDistCand_def {p : ℕ} (s g : ℕ → EuclideanSpace ℝ (Fin p))
    (a : ℕ → Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    coordDistCand s g a lam n =
      (diagInvNormSq (a (n + 1)) (s (n + 1)) -
          ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k)) /
        (2 * vecL1Norm (s (n + 1))) := by
  rfl

private lemma coord_dir_eq_sum_smul {p : ℕ} {s g : ℕ → EuclideanSpace ℝ (Fin p)} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    s (n + 1) = ∑ k ∈ range (n + 1), lam k • g k := by
  induction n with
  | zero => simp [hs 0, hs0]
  | succ k ih => rw [hs (k + 1), sum_range_succ, ih]

/-- **Coordinate-wise weighted suboptimality inequality**: for nonnegative weights `lam` and
positive coordinatewise nondecreasing diagonal scales `a`,
`∑ k ≤ n, lam k * (f (x k) - f xStar) ≤ ‖s (n + 1)‖₁ * ‖x₀ - xStar‖_∞
  - (1 / 2) * ‖s (n + 1)‖_{A_{n+1}⁻¹}^2 + (1 / 2) * ∑ k ≤ n, lam k ^ 2 * ‖g k‖_{A_k⁻¹}^2`. -/
theorem coord_weighted_suboptimality_le {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x s g : ℕ → EuclideanSpace ℝ (Fin p)} {a : ℕ → Fin p → ℝ} {lam : ℕ → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx : ∀ k, x k = x₀ - diagInvApply (a k) (s k))
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k)
    (ha_pos : ∀ k i, 0 < a k i) (ha_mono : ∀ k i, a k i ≤ a (k + 1) i) (n : ℕ) :
    ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
      vecL1Norm (s (n + 1)) * vecLInfNorm (x₀ - xStar) -
        (1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) +
        (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), lam k ^ 2 * diagInvNormSq (a k) (g k) := by
  have hsub :
      ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
        ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ := by
    refine sum_le_sum fun k _ ↦ ?_
    have hk := Optimization.mem_hilbertSubdiff_iff.mp (hg k) xStar
    have hneg : f (x k) - f xStar ≤ ⟪g k, x k - xStar⟫_ℝ := by
      have hsub_inner : ⟪g k, xStar - x k⟫_ℝ = -⟪g k, x k - xStar⟫_ℝ := by
        rw [← neg_sub (x k) xStar, inner_neg_right]
      linarith
    exact mul_le_mul_of_nonneg_left hneg (hlam k)
  have hsplit :
      ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ =
        ⟪s (n + 1), x₀ - xStar⟫_ℝ -
          ∑ k ∈ range (n + 1), lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ := by
    rw [coord_dir_eq_sum_smul hs0 hs n, sum_inner]
    have hterm :
        ∀ k ∈ range (n + 1),
          lam k * ⟪g k, x k - xStar⟫_ℝ =
            ⟪lam k • g k, x₀ - xStar⟫_ℝ - lam k * ⟪g k, diagInvApply (a k) (s k)⟫_ℝ := by
      intro k _
      rw [hx k,
        show x₀ - diagInvApply (a k) (s k) - xStar = (x₀ - xStar) - diagInvApply (a k) (s k) by
          abel,
        inner_sub_right, real_inner_smul_left]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib]
  have hholder := inner_le_vecL1Norm_mul_vecLInfNorm (s (n + 1)) (x₀ - xStar)
  have hip := coord_inner_sum_le hs0 hs ha_pos ha_mono n
  linarith

/-- **Coordinate-wise initial `ℓ_∞`-distance lower bound**: whenever `xStar` globally minimizes
`f`, `coordDistCand s g a lam n ≤ vecLInfNorm (x₀ - xStar)`. -/
theorem coordDistCand_le_vecLInfNorm {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x s g : ℕ → EuclideanSpace ℝ (Fin p)} {a : ℕ → Fin p → ℝ} {lam : ℕ → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn f Set.univ xStar)
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx : ∀ k, x k = x₀ - diagInvApply (a k) (s k))
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k)
    (ha_pos : ∀ k i, 0 < a k i) (ha_mono : ∀ k i, a k i ≤ a (k + 1) i) (n : ℕ) :
    coordDistCand s g a lam n ≤ vecLInfNorm (x₀ - xStar) := by
  rw [coordDistCand_def]
  by_cases hsZero : vecL1Norm (s (n + 1)) = 0
  · rw [hsZero, mul_zero, div_zero]
    exact vecLInfNorm_nonneg _
  · have hsPos : 0 < 2 * vecL1Norm (s (n + 1)) :=
      mul_pos two_pos (lt_of_le_of_ne (vecL1Norm_nonneg _) (Ne.symm hsZero))
    rw [div_le_iff₀ hsPos]
    have hkey := coord_weighted_suboptimality_le (xStar := xStar) hs0 hs hx hg hlam ha_pos
      ha_mono n
    have hnonneg : 0 ≤ ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) :=
      sum_nonneg fun k _ ↦
        mul_nonneg (hlam k) (sub_nonneg.mpr (isMinOn_iff.mp hmin (x k) (Set.mem_univ _)))
    linarith

end GeneralCoordRegret

/-! ### D-Adapted AdaGrad recurrence, direction bound, and asymptotic convergence -/

section DAdaptedAdaGrad

/-- Internal recurrence state for D-Adapted AdaGrad on `EuclideanSpace ℝ (Fin p)`. -/
private structure AdaGradRecState (p : ℕ) where
  x : EuclideanSpace ℝ (Fin p)
  s : EuclideanSpace ℝ (Fin p)
  d : ℝ
  a : Fin p → ℝ
  sumGradSq : Fin p → ℝ
  sumWeightedSq : ℝ

private noncomputable def adaGradRec {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) : ℕ → AdaGradRecState p
  | 0 =>
    let g₀ := g x₀
    let a₀ : Fin p → ℝ := fun _ ↦ GInf
    ⟨x₀, 0, d₀, a₀, fun i ↦ (g₀.ofLp i) ^ 2, d₀ ^ 2 * diagInvNormSq a₀ g₀⟩
  | k + 1 =>
    let st := adaGradRec g GInf x₀ d₀ k
    let gₖ := g st.x
    let sNext := st.s + st.d • gₖ
    let aNext : Fin p → ℝ := fun i ↦ Real.sqrt (GInf ^ 2 + st.sumGradSq i)
    let dHat := (diagInvNormSq aNext sNext - st.sumWeightedSq) / (2 * vecL1Norm sNext)
    let dNext := max st.d dHat
    let xNext := x₀ - diagInvApply aNext sNext
    let gNext := g xNext
    ⟨xNext, sNext, dNext, aNext, fun i ↦ st.sumGradSq i + (gNext.ofLp i) ^ 2,
      st.sumWeightedSq + dNext ^ 2 * diagInvNormSq aNext gNext⟩

private lemma adaGradRec_zero {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    adaGradRec g GInf x₀ d₀ 0 =
      let g₀ := g x₀
      let a₀ : Fin p → ℝ := fun _ ↦ GInf
      ⟨x₀, 0, d₀, a₀, fun i ↦ (g₀.ofLp i) ^ 2, d₀ ^ 2 * diagInvNormSq a₀ g₀⟩ :=
  rfl

private lemma adaGradRec_succ {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradRec g GInf x₀ d₀ (k + 1) =
      let st := adaGradRec g GInf x₀ d₀ k
      let gₖ := g st.x
      let sNext := st.s + st.d • gₖ
      let aNext : Fin p → ℝ := fun i ↦ Real.sqrt (GInf ^ 2 + st.sumGradSq i)
      let dHat := (diagInvNormSq aNext sNext - st.sumWeightedSq) / (2 * vecL1Norm sNext)
      let dNext := max st.d dHat
      let xNext := x₀ - diagInvApply aNext sNext
      let gNext := g xNext
      ⟨xNext, sNext, dNext, aNext, fun i ↦ st.sumGradSq i + (gNext.ofLp i) ^ 2,
        st.sumWeightedSq + dNext ^ 2 * diagInvNormSq aNext gNext⟩ :=
  rfl

private lemma adaGradRec_sumGradSq {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) (i : Fin p) :
    (adaGradRec g GInf x₀ d₀ k).sumGradSq i =
      ∑ m ∈ range (k + 1), ((g (adaGradRec g GInf x₀ d₀ m).x).ofLp i) ^ 2 := by
  induction k with
  | zero => simp [adaGradRec_zero]
  | succ m ih =>
    change (adaGradRec g GInf x₀ d₀ m).sumGradSq i +
      ((g (adaGradRec g GInf x₀ d₀ (m + 1)).x).ofLp i) ^ 2 = _
    rw [ih, sum_range_succ (n := m + 1)]

private lemma adaGradRec_sumWeightedSq {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    (adaGradRec g GInf x₀ d₀ k).sumWeightedSq =
      ∑ m ∈ range (k + 1),
        (adaGradRec g GInf x₀ d₀ m).d ^ 2 *
          diagInvNormSq (adaGradRec g GInf x₀ d₀ m).a (g (adaGradRec g GInf x₀ d₀ m).x) := by
  induction k with
  | zero => simp [adaGradRec_zero]
  | succ m ih =>
    change (adaGradRec g GInf x₀ d₀ m).sumWeightedSq +
      (adaGradRec g GInf x₀ d₀ (m + 1)).d ^ 2 *
        diagInvNormSq (adaGradRec g GInf x₀ d₀ (m + 1)).a
          (g (adaGradRec g GInf x₀ d₀ (m + 1)).x) = _
    rw [ih, sum_range_succ (n := m + 1)]

/-- Iterate sequence `x_k` of D-Adapted AdaGrad. -/
noncomputable def adaGradIterate {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (adaGradRec g GInf x₀ d₀ k).x

/-- Subgradient sequence `g_k = g (x_k)` evaluated along D-Adapted AdaGrad. -/
noncomputable def adaGradGrad {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  g (adaGradIterate g GInf x₀ d₀ k)

/-- Accumulated direction sequence `s_k` of D-Adapted AdaGrad. -/
noncomputable def adaGradDir {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (adaGradRec g GInf x₀ d₀ k).s

/-- Coordinatewise denominator vector `a_k : Fin p → ℝ` of D-Adapted AdaGrad. -/
noncomputable def adaGradScale {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : Fin p → ℝ :=
  (adaGradRec g GInf x₀ d₀ k).a

/-- Diagonal preconditioner matrix `A_k = \mathrm{diag}(a_k)` of D-Adapted AdaGrad. -/
noncomputable def adaGradDiagMatrix {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (adaGradScale g GInf x₀ d₀ k)

/-- Distance lower-bound sequence `d_k` of D-Adapted AdaGrad. -/
noncomputable def adaGradDistBound {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (adaGradRec g GInf x₀ d₀ k).d

/-- Candidate distance lower bound `dHat_{k+1}` of D-Adapted AdaGrad. -/
noncomputable def adaGradDistCand {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) : ℝ :=
  coordDistCand (adaGradDir g GInf x₀ d₀) (adaGradGrad g GInf x₀ d₀)
    (adaGradScale g GInf x₀ d₀) (adaGradDistBound g GInf x₀ d₀) k

/-- Weighted iterate average `xHat_n = (∑ k ≤ n, d_k)⁻¹ • ∑ k ≤ n, d_k • x_k` returned by
D-Adapted AdaGrad. -/
noncomputable def adaGradAvgIterate {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (∑ k ∈ range (n + 1), adaGradDistBound g GInf x₀ d₀ k)⁻¹ •
    ∑ k ∈ range (n + 1), adaGradDistBound g GInf x₀ d₀ k • adaGradIterate g GInf x₀ d₀ k

/-- Definitional unfolding of `adaGradGrad`. -/
theorem adaGradGrad_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradGrad g GInf x₀ d₀ k = g (adaGradIterate g GInf x₀ d₀ k) := by
  rfl

/-- Definitional unfolding of `adaGradDiagMatrix`. -/
theorem adaGradDiagMatrix_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradDiagMatrix g GInf x₀ d₀ k = Matrix.diagonal (adaGradScale g GInf x₀ d₀ k) := by
  rfl

/-- Definitional unfolding of `adaGradDistCand`. -/
theorem adaGradDistCand_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradDistCand g GInf x₀ d₀ k =
      coordDistCand (adaGradDir g GInf x₀ d₀) (adaGradGrad g GInf x₀ d₀)
        (adaGradScale g GInf x₀ d₀) (adaGradDistBound g GInf x₀ d₀) k := by
  rfl

/-- Definitional unfolding of `adaGradAvgIterate`. -/
theorem adaGradAvgIterate_def {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (n : ℕ) :
    adaGradAvgIterate g GInf x₀ d₀ n =
      (∑ k ∈ range (n + 1), adaGradDistBound g GInf x₀ d₀ k)⁻¹ •
        ∑ k ∈ range (n + 1), adaGradDistBound g GInf x₀ d₀ k • adaGradIterate g GInf x₀ d₀ k := by
  rfl

/-- Initial iterate `x_0 = x₀` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradIterate_zero {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    adaGradIterate g GInf x₀ d₀ 0 = x₀ := by
  rfl

/-- Initial accumulated direction `s_0 = 0` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradDir_zero {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    adaGradDir g GInf x₀ d₀ 0 = 0 := by
  rfl

/-- Direction update `s_{k+1} = s_k + d_k • g_k` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradDir_succ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradDir g GInf x₀ d₀ (k + 1) =
      adaGradDir g GInf x₀ d₀ k +
        adaGradDistBound g GInf x₀ d₀ k • adaGradGrad g GInf x₀ d₀ k := by
  rfl

/-- Initial coordinate scale `a_0 i = GInf` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradScale_zero {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (i : Fin p) :
    adaGradScale g GInf x₀ d₀ 0 i = GInf := by
  rfl

/-- Coordinate scale formula `a_{k+1} i = √(GInf^2 + ∑ m ≤ k, g_{mi}^2)` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradScale_succ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) (i : Fin p) :
    adaGradScale g GInf x₀ d₀ (k + 1) i =
      Real.sqrt (GInf ^ 2 + ∑ m ∈ range (k + 1), ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2) := by
  change Real.sqrt (GInf ^ 2 + (adaGradRec g GInf x₀ d₀ k).sumGradSq i) = _
  rw [adaGradRec_sumGradSq]
  rfl

/-- Uniform square-root formula for `adaGradScale` across all step indices `k` when `0 ≤ GInf`. -/
theorem adaGradScale_eq_sqrt {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {GInf : ℝ} (hGInf : 0 ≤ GInf) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) (i : Fin p) :
    adaGradScale g GInf x₀ d₀ k i =
      Real.sqrt (GInf ^ 2 + ∑ m ∈ range k, ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2) := by
  cases k with
  | zero => simp [Real.sqrt_sq hGInf]
  | succ m => simp

/-- Squared recurrence `(a_{k+1} i)^2 = (a_k i)^2 + (g_k i)^2` of D-Adapted AdaGrad. -/
theorem adaGradScale_sq_succ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) (i : Fin p) :
    (adaGradScale g GInf x₀ d₀ (k + 1) i) ^ 2 =
      (adaGradScale g GInf x₀ d₀ k i) ^ 2 + ((adaGradGrad g GInf x₀ d₀ k).ofLp i) ^ 2 := by
  rw [adaGradScale_succ,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))]
  cases k with
  | zero => simp
  | succ m =>
    rw [adaGradScale_succ,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)),
      sum_range_succ (n := m + 1), add_assoc]

/-- Iterate update `x_{k+1} = x₀ - A_{k+1}⁻¹ s_{k+1}` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradIterate_succ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradIterate g GInf x₀ d₀ (k + 1) =
      x₀ -
        diagInvApply (adaGradScale g GInf x₀ d₀ (k + 1)) (adaGradDir g GInf x₀ d₀ (k + 1)) := by
  rfl

/-- Uniform iterate formula `x_k = x₀ - A_k⁻¹ s_k` valid for all `k ≥ 0`. -/
theorem adaGradIterate_eq {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradIterate g GInf x₀ d₀ k =
      x₀ - diagInvApply (adaGradScale g GInf x₀ d₀ k) (adaGradDir g GInf x₀ d₀ k) := by
  cases k with
  | zero => simp
  | succ m => simp

/-- Initial distance bound `d_0 = d₀` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradDistBound_zero {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    adaGradDistBound g GInf x₀ d₀ 0 = d₀ := by
  rfl

/-- Distance lower-bound update `d_{k+1} = max d_k dHat_{k+1}` of D-Adapted AdaGrad. -/
@[simp]
theorem adaGradDistBound_succ {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradDistBound g GInf x₀ d₀ (k + 1) =
      max (adaGradDistBound g GInf x₀ d₀ k) (adaGradDistCand g GInf x₀ d₀ k) := by
  rw [adaGradDistBound, adaGradRec_succ]
  simp [adaGradDistCand_def, coordDistCand_def, adaGradRec_sumWeightedSq, adaGradScale,
    adaGradDir, adaGradGrad, adaGradIterate, adaGradDistBound]
  rfl

/-- One-step monotonicity `d_k ≤ d_{k+1}` of `adaGradDistBound`. -/
theorem adaGradDistBound_le_succ {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    adaGradDistBound g GInf x₀ d₀ k ≤ adaGradDistBound g GInf x₀ d₀ (k + 1) := by
  rw [adaGradDistBound_succ]
  exact le_max_left _ _

/-- Monotonicity of `adaGradDistBound` across all step indices. -/
theorem adaGradDistBound_mono {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    Monotone (adaGradDistBound g GInf x₀ d₀) :=
  monotone_nat_of_le_succ (adaGradDistBound_le_succ g GInf x₀ d₀)

/-- Strict positivity of `adaGradDistBound` whenever `0 < d₀`. -/
theorem adaGradDistBound_pos {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) {d₀ : ℝ} (hd₀ : 0 < d₀) (k : ℕ) :
    0 < adaGradDistBound g GInf x₀ d₀ k :=
  lt_of_lt_of_le hd₀ (adaGradDistBound_mono g GInf x₀ d₀ (Nat.zero_le k))

/-- Strict positivity of `adaGradScale` whenever `0 < GInf`. -/
theorem adaGradScale_pos {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {GInf : ℝ} (hGInf : 0 < GInf) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ)
    (i : Fin p) :
    0 < adaGradScale g GInf x₀ d₀ k i := by
  rw [adaGradScale_eq_sqrt g hGInf.le x₀ d₀ k i]
  refine Real.sqrt_pos.mpr ?_
  have hsum_nn : 0 ≤ ∑ m ∈ range k, ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Coordinatewise monotonicity `a_k i ≤ a_{k+1} i` of `adaGradScale` when `0 ≤ GInf`. -/
theorem adaGradScale_le_succ {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {GInf : ℝ} (hGInf : 0 ≤ GInf) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ)
    (i : Fin p) :
    adaGradScale g GInf x₀ d₀ k i ≤ adaGradScale g GInf x₀ d₀ (k + 1) i := by
  rw [adaGradScale_eq_sqrt g hGInf x₀ d₀ k i, adaGradScale_eq_sqrt g hGInf x₀ d₀ (k + 1) i]
  refine Real.sqrt_le_sqrt ?_
  rw [sum_range_succ]
  linarith [sq_nonneg ((adaGradGrad g GInf x₀ d₀ k).ofLp i)]

/-- Positive definiteness `A_k ≻ 0` of `adaGradDiagMatrix` whenever `0 < GInf`. -/
theorem adaGradDiagMatrix_posDef {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {GInf : ℝ} (hGInf : 0 < GInf) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    (adaGradDiagMatrix g GInf x₀ d₀ k).PosDef := by
  rw [adaGradDiagMatrix_def, Matrix.posDef_diagonal_iff]
  exact adaGradScale_pos g hGInf x₀ d₀ k

/-- Loewner monotonicity `A_{k+1} ⪰ A_k` of `adaGradDiagMatrix` whenever `0 ≤ GInf`. -/
theorem adaGradDiagMatrix_sub_posSemidef {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {GInf : ℝ} (hGInf : 0 ≤ GInf) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    (adaGradDiagMatrix g GInf x₀ d₀ (k + 1) - adaGradDiagMatrix g GInf x₀ d₀ k).PosSemidef := by
  rw [adaGradDiagMatrix_def, adaGradDiagMatrix_def, posSemidef_sub_diagonal_iff]
  exact adaGradScale_le_succ g hGInf x₀ d₀ k

/-- Because `adaGradScale` at step `k + 1` is nonnegative, its `ℓ₁` norm equals the sum of its
coordinates. -/
theorem vecL1Norm_adaGradScale_succ {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (GInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    vecL1Norm (WithLp.toLp 2 (adaGradScale g GInf x₀ d₀ (k + 1))) =
      ∑ i : Fin p, adaGradScale g GInf x₀ d₀ (k + 1) i :=
  vecL1Norm_toLp_of_nonneg fun i ↦ by rw [adaGradScale_succ]; exact Real.sqrt_nonneg _

/-- **Distance lower bound for D-Adapted AdaGrad**: if `0 < GInf`, `xStar` globally minimizes `f`,
`g` selects Hilbert subgradients of `f`, `0 < d₀`, and `d₀ ≤ vecLInfNorm (x₀ - xStar)`, then
`adaGradDistBound g GInf x₀ d₀ k ≤ vecLInfNorm (x₀ - xStar)` for all `k`. -/
theorem adaGradDistBound_le_vecLInfNorm {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hGInf : 0 < GInf) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ vecLInfNorm (x₀ - xStar)) (k : ℕ) :
    adaGradDistBound g GInf x₀ d₀ k ≤ vecLInfNorm (x₀ - xStar) := by
  induction k with
  | zero => rw [adaGradDistBound_zero]; exact hd₀
  | succ m ih =>
    rw [adaGradDistBound_succ]
    refine max_le ih ?_
    exact coordDistCand_le_vecLInfNorm hmin
      (adaGradDir_zero g GInf x₀ d₀) (adaGradDir_succ g GInf x₀ d₀)
      (adaGradIterate_eq g GInf x₀ d₀) (fun j ↦ hg _)
      (fun j ↦ (adaGradDistBound_pos g GInf x₀ hd₀_pos j).le)
      (adaGradScale_pos g hGInf x₀ d₀) (adaGradScale_le_succ g hGInf.le x₀ d₀) m

private lemma half_sum_adaGradDistBound_sq_mul_diagInvNormSq_le {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (hGInf : 0 < GInf) (hd₀_pos : 0 < d₀)
    (hg_bdd : ∀ k, vecLInfNorm (adaGradGrad g GInf x₀ d₀ k) ≤ GInf) (n : ℕ) :
    (1 / 2 : ℝ) *
        ∑ k ∈ range (n + 1),
          (adaGradDistBound g GInf x₀ d₀ k) ^ 2 *
            diagInvNormSq (adaGradScale g GInf x₀ d₀ k) (adaGradGrad g GInf x₀ d₀ k) ≤
      (adaGradDistBound g GInf x₀ d₀ (n + 1)) ^ 2 *
        ∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i := by
  set d := adaGradDistBound g GInf x₀ d₀
  set a := adaGradScale g GInf x₀ d₀
  set gk := adaGradGrad g GInf x₀ d₀
  have h1 :
      ∑ k ∈ range (n + 1), d k ^ 2 * diagInvNormSq (a k) (gk k) ≤
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), diagInvNormSq (a k) (gk k) := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_le : d k ≤ d (n + 1) :=
      adaGradDistBound_mono g GInf x₀ d₀ (Nat.le_of_lt (mem_range.mp hk))
    have hdk_nn : 0 ≤ d k := (adaGradDistBound_pos g GInf x₀ hd₀_pos k).le
    have hdk_sq : d k ^ 2 ≤ d (n + 1) ^ 2 := by nlinarith
    have hdiag_nn : 0 ≤ diagInvNormSq (a k) (gk k) :=
      diagInvNormSq_nonneg (fun i ↦ (adaGradScale_pos g hGInf x₀ d₀ k i).le) (gk k)
    exact mul_le_mul_of_nonneg_right hdk_sq hdiag_nn
  have h2 :
      ∑ k ∈ range (n + 1), diagInvNormSq (a k) (gk k) ≤
        2 * ∑ i : Fin p, a (n + 1) i := by
    have hrew :
        ∑ k ∈ range (n + 1), diagInvNormSq (a k) (gk k) =
          ∑ i : Fin p, ∑ k ∈ range (n + 1),
            ((gk k).ofLp i) ^ 2 /
              Real.sqrt (GInf ^ 2 + ∑ m ∈ range k, ((gk m).ofLp i) ^ 2) := by
      have hterm : ∀ k ∈ range (n + 1),
          diagInvNormSq (a k) (gk k) =
            ∑ i : Fin p, ((gk k).ofLp i) ^ 2 /
              Real.sqrt (GInf ^ 2 + ∑ m ∈ range k, ((gk m).ofLp i) ^ 2) := by
        intro k _
        rw [diagInvNormSq_eq_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        change ((gk k).ofLp i) ^ 2 / adaGradScale g GInf x₀ d₀ k i = _
        rw [adaGradScale_eq_sqrt g hGInf.le x₀ d₀ k i]
      rw [sum_congr rfl hterm, sum_comm]
    rw [hrew]
    have hcoord_bdd : ∀ k i, |(gk k).ofLp i| ≤ GInf := fun k i ↦
      (abs_ofLp_le_vecLInfNorm (gk k) i).trans (hg_bdd k)
    have hgrad := coord_sum_sq_div_sqrt_le_succ hcoord_bdd n
    refine hgrad.trans_eq ?_
    congr 1
    exact sum_congr rfl fun i _ ↦ (adaGradScale_succ g GInf x₀ d₀ n i).symm
  nlinarith

/-- **Coordinate-wise accumulated direction `ℓ₁` bound**: when `0 < GInf`, `0 < d₀`, and
`vecLInfNorm g_k ≤ GInf` for all `k`,
`vecL1Norm s_{n+1} ≤ 3 * d_{n+1} * ∑ i, a_{n+1,i}`. -/
theorem vecL1Norm_adaGradDir_succ_le {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (hGInf : 0 < GInf) (hd₀_pos : 0 < d₀)
    (hg_bdd : ∀ k, vecLInfNorm (adaGradGrad g GInf x₀ d₀ k) ≤ GInf) (n : ℕ) :
    vecL1Norm (adaGradDir g GInf x₀ d₀ (n + 1)) ≤
      3 * adaGradDistBound g GInf x₀ d₀ (n + 1) *
        ∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i := by
  set d := adaGradDistBound g GInf x₀ d₀
  set a := adaGradScale g GInf x₀ d₀
  set s := adaGradDir g GInf x₀ d₀
  set gk := adaGradGrad g GInf x₀ d₀
  have hd_pos : 0 < d (n + 1) := adaGradDistBound_pos g GInf x₀ hd₀_pos (n + 1)
  have hdHat_le : coordDistCand s gk a d n ≤ d (n + 1) := by
    have hsucc := adaGradDistBound_succ g GInf x₀ d₀ n
    change d (n + 1) = max (d n) (coordDistCand s gk a d n) at hsucc
    rw [hsucc]
    exact le_max_right _ _
  have hnorm_s :
      (1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) ≤
        d (n + 1) * vecL1Norm (s (n + 1)) +
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), d k ^ 2 * diagInvNormSq (a k) (gk k) := by
    by_cases hsZero : vecL1Norm (s (n + 1)) = 0
    · have hcoord_zero : ∀ i : Fin p, (s (n + 1)).ofLp i = 0 := by
        intro i
        have hi_le : |(s (n + 1)).ofLp i| ≤ vecL1Norm (s (n + 1)) := by
          rw [vecL1Norm_eq_sum]
          exact single_le_sum (f := fun j : Fin p ↦ |(s (n + 1)).ofLp j|)
            (fun j _ ↦ abs_nonneg _) (mem_univ i)
        rw [hsZero] at hi_le
        exact abs_eq_zero.mp (le_antisymm hi_le (abs_nonneg _))
      have hdiag_zero : diagInvNormSq (a (n + 1)) (s (n + 1)) = 0 := by
        rw [diagInvNormSq_eq_sum]
        exact sum_eq_zero fun i _ ↦ by simp [hcoord_zero i]
      have hsum_nn :
          0 ≤ ∑ k ∈ range (n + 1), d k ^ 2 * diagInvNormSq (a k) (gk k) :=
        sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _)
          (diagInvNormSq_nonneg (fun i ↦ (adaGradScale_pos g hGInf x₀ d₀ k i).le) (gk k))
      rw [hsZero, hdiag_zero]
      linarith
    · have hsPos : 0 < 2 * vecL1Norm (s (n + 1)) :=
        mul_pos two_pos (lt_of_le_of_ne (vecL1Norm_nonneg _) (Ne.symm hsZero))
      rw [coordDistCand_def] at hdHat_le
      have hdiv := (div_le_iff₀ hsPos).mp hdHat_le
      linarith
  have hgrad_sum :=
    half_sum_adaGradDistBound_sq_mul_diagInvNormSq_le hGInf hd₀_pos hg_bdd n
  have hamgm :
      2 * d (n + 1) * vecL1Norm (s (n + 1)) ≤
        2 * d (n + 1) ^ 2 * (∑ i : Fin p, a (n + 1) i) +
          (1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) := by
    rw [vecL1Norm_eq_sum, diagInvNormSq_eq_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hai_pos : 0 < a (n + 1) i := adaGradScale_pos g hGInf x₀ d₀ (n + 1) i
    have hsq : 0 ≤ (2 * d (n + 1) * a (n + 1) i - |(s (n + 1)).ofLp i|) ^ 2 := sq_nonneg _
    have hexp :
        (2 * d (n + 1) * a (n + 1) i - |(s (n + 1)).ofLp i|) ^ 2 =
          4 * d (n + 1) ^ 2 * (a (n + 1) i) ^ 2 -
            4 * d (n + 1) * a (n + 1) i * |(s (n + 1)).ofLp i| +
            ((s (n + 1)).ofLp i) ^ 2 := by
      calc (2 * d (n + 1) * a (n + 1) i - |(s (n + 1)).ofLp i|) ^ 2
          = 4 * d (n + 1) ^ 2 * (a (n + 1) i) ^ 2 -
              4 * d (n + 1) * a (n + 1) i * |(s (n + 1)).ofLp i| +
              |(s (n + 1)).ofLp i| ^ 2 := by ring
        _ = 4 * d (n + 1) ^ 2 * (a (n + 1) i) ^ 2 -
              4 * d (n + 1) * a (n + 1) i * |(s (n + 1)).ofLp i| +
              ((s (n + 1)).ofLp i) ^ 2 := by rw [sq_abs]
    have hmul_le :
        (2 * d (n + 1) * |(s (n + 1)).ofLp i|) * (2 * a (n + 1) i) ≤
          2 * d (n + 1) ^ 2 * a (n + 1) i * (2 * a (n + 1) i) +
            ((s (n + 1)).ofLp i) ^ 2 := by
      linarith
    have hdiv := (le_div_iff₀ (mul_pos two_pos hai_pos)).mpr hmul_le
    refine hdiv.trans_eq ?_
    field_simp [hai_pos.ne']
  have hcomb :
      d (n + 1) * vecL1Norm (s (n + 1)) ≤
        d (n + 1) * (3 * d (n + 1) * ∑ i : Fin p, a (n + 1) i) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hd_pos

/-- **Non-asymptotic weighted suboptimality sum bound for D-Adapted AdaGrad**: for every `n`,
`∑ k ≤ n, d_k * (f (x_k) - f xStar) ≤ 4 * d_{n+1} * (∑ i, a_{n+1,i}) * ‖x₀ - xStar‖_∞`. -/
theorem sum_adaGradDistBound_mul_suboptimality_le {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hGInf_pos : 0 < GInf) (hg_bdd : ∀ x, vecLInfNorm (g x) ≤ GInf)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ vecLInfNorm (x₀ - xStar)) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        adaGradDistBound g GInf x₀ d₀ k * (f (adaGradIterate g GInf x₀ d₀ k) - f xStar) ≤
      4 * adaGradDistBound g GInf x₀ d₀ (n + 1) *
        (∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i) * vecLInfNorm (x₀ - xStar) := by
  set d := adaGradDistBound g GInf x₀ d₀
  set a := adaGradScale g GInf x₀ d₀
  set s := adaGradDir g GInf x₀ d₀
  set gk := adaGradGrad g GInf x₀ d₀
  set DInf := vecLInfNorm (x₀ - xStar)
  have hkey := coord_weighted_suboptimality_le (f := f) (x₀ := x₀) (xStar := xStar)
    (adaGradDir_zero g GInf x₀ d₀) (adaGradDir_succ g GInf x₀ d₀)
    (adaGradIterate_eq g GInf x₀ d₀) (fun k ↦ hg _)
    (fun k ↦ (adaGradDistBound_pos g GInf x₀ hd₀_pos k).le)
    (adaGradScale_pos g hGInf_pos x₀ d₀) (adaGradScale_le_succ g hGInf_pos.le x₀ d₀) n
  change ∑ k ∈ range (n + 1), d k * (f (adaGradIterate g GInf x₀ d₀ k) - f xStar) ≤
    vecL1Norm (s (n + 1)) * DInf - (1 / 2 : ℝ) * diagInvNormSq (a (n + 1)) (s (n + 1)) +
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), d k ^ 2 * diagInvNormSq (a k) (gk k) at hkey
  have hdiag_nn : 0 ≤ diagInvNormSq (a (n + 1)) (s (n + 1)) :=
    diagInvNormSq_nonneg (fun i ↦ (adaGradScale_pos g hGInf_pos x₀ d₀ (n + 1) i).le) (s (n + 1))
  have hs_le := vecL1Norm_adaGradDir_succ_le (g := g) (d₀ := d₀) (x₀ := x₀) hGInf_pos hd₀_pos
    (fun k ↦ hg_bdd _) n
  have hgrad_le := half_sum_adaGradDistBound_sq_mul_diagInvNormSq_le (g := g) (d₀ := d₀)
    (x₀ := x₀) hGInf_pos hd₀_pos (fun k ↦ hg_bdd _) n
  have hd_le_D : d (n + 1) ≤ DInf :=
    adaGradDistBound_le_vecLInfNorm hGInf_pos hmin hg hd₀_pos hd₀ (n + 1)
  have hD_nn : 0 ≤ DInf := vecLInfNorm_nonneg _
  have hd_pos : 0 < d (n + 1) := adaGradDistBound_pos g GInf x₀ hd₀_pos (n + 1)
  have ha_sum_nn : 0 ≤ ∑ i : Fin p, a (n + 1) i :=
    sum_nonneg fun i _ ↦ (adaGradScale_pos g hGInf_pos x₀ d₀ (n + 1) i).le
  have hs_mul :
      vecL1Norm (s (n + 1)) * DInf ≤ 3 * d (n + 1) * (∑ i : Fin p, a (n + 1) i) * DInf := by
    calc vecL1Norm (s (n + 1)) * DInf
        ≤ (3 * d (n + 1) * ∑ i : Fin p, a (n + 1) i) * DInf :=
          mul_le_mul_of_nonneg_right hs_le hD_nn
      _ = 3 * d (n + 1) * (∑ i : Fin p, a (n + 1) i) * DInf := by ring
  have hd_mul :
      d (n + 1) ^ 2 * (∑ i : Fin p, a (n + 1) i) ≤
        d (n + 1) * (∑ i : Fin p, a (n + 1) i) * DInf := by
    calc d (n + 1) ^ 2 * (∑ i : Fin p, a (n + 1) i)
        = (d (n + 1) * (∑ i : Fin p, a (n + 1) i)) * d (n + 1) := by ring
      _ ≤ (d (n + 1) * (∑ i : Fin p, a (n + 1) i)) * DInf :=
          mul_le_mul_of_nonneg_left hd_le_D (mul_nonneg hd_pos.le ha_sum_nn)
  linarith

private lemma exists_quarter_mul_le_sum_of_monotone_bdd {d : ℕ → ℝ} {D : ℝ}
    (hd_pos : ∀ k, 0 < d k) (hd_mono : Monotone d) (hd_bdd : ∀ k, d k ≤ D) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k := by
  have hbdd : BddAbove (Set.range d) := ⟨D, by rintro _ ⟨k, rfl⟩; exact hd_bdd k⟩
  have hL_pos : 0 < ⨆ k, d k := lt_of_lt_of_le (hd_pos 0) (le_ciSup hbdd 0)
  have hhalf_lt : (1 / 2 : ℝ) * (⨆ k, d k) < ⨆ k, d k := by linarith
  obtain ⟨nHat, hnHat⟩ := (lt_ciSup_iff hbdd).mp hhalf_lt
  refine ⟨2 * nHat, fun n hn ↦ ?_⟩
  have hsub : Ico nHat (n + 1) ⊆ range (n + 1) := fun k hk ↦
    mem_range.mpr (mem_Ico.mp hk).2
  have hsum_ge :
      ∑ k ∈ Ico nHat (n + 1), ((1 / 2 : ℝ) * d (n + 1)) ≤ ∑ k ∈ range (n + 1), d k := by
    refine le_trans (sum_le_sum fun k hk ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hd_pos k).le)
    have hk_ge : nHat ≤ k := (mem_Ico.mp hk).1
    have hd_le_sup : d (n + 1) ≤ ⨆ m, d m := le_ciSup hbdd (n + 1)
    have hdk_ge : d nHat ≤ d k := hd_mono hk_ge
    linarith
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
  have hnat : n + 1 ≤ 2 * (n + 1 - nHat) := by omega
  have hreal : ((n : ℝ) + 1) ≤ 2 * ((n + 1 - nHat : ℕ) : ℝ) := by exact_mod_cast hnat
  have hd_n1_pos : 0 < d (n + 1) := hd_pos (n + 1)
  nlinarith

private lemma sum_adaGradScale_succ_le {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (hGInf_pos : 0 < GInf)
    (hg_bdd : ∀ k, vecLInfNorm (adaGradGrad g GInf x₀ d₀ k) ≤ GInf) (n : ℕ) :
    ∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i ≤
      Real.sqrt 2 * (p : ℝ) * GInf * Real.sqrt ((n : ℝ) + 1) := by
  have hterm : ∀ i : Fin p,
      adaGradScale g GInf x₀ d₀ (n + 1) i ≤ Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1) := by
    intro i
    rw [adaGradScale_succ]
    have hsum_le :
        ∑ m ∈ range (n + 1), ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2 ≤
          ((n : ℝ) + 1) * GInf ^ 2 := by
      calc ∑ m ∈ range (n + 1), ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2
          ≤ ∑ _m ∈ range (n + 1), GInf ^ 2 := by
            refine sum_le_sum fun m _ ↦ ?_
            have hm : |(adaGradGrad g GInf x₀ d₀ m).ofLp i| ≤ GInf :=
              (abs_ofLp_le_vecLInfNorm _ i).trans (hg_bdd m)
            nlinarith [abs_nonneg ((adaGradGrad g GInf x₀ d₀ m).ofLp i),
              sq_abs ((adaGradGrad g GInf x₀ d₀ m).ofLp i)]
        _ = ((n : ℝ) + 1) * GInf ^ 2 := by
            simp [Nat.cast_add, Nat.cast_one]
    have hrad_le :
        GInf ^ 2 + ∑ m ∈ range (n + 1), ((adaGradGrad g GInf x₀ d₀ m).ofLp i) ^ 2 ≤
          (Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      have hn1_nn : 0 ≤ (n : ℝ) + 1 := by positivity
      have hrhs_sq :
          (Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1)) ^ 2 =
            2 * ((n : ℝ) + 1) * GInf ^ 2 := by
        calc (Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1)) ^ 2
            = Real.sqrt 2 ^ 2 * GInf ^ 2 * Real.sqrt ((n : ℝ) + 1) ^ 2 := by ring
          _ = 2 * GInf ^ 2 * ((n : ℝ) + 1) := by
              rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hn1_nn]
          _ = 2 * ((n : ℝ) + 1) * GInf ^ 2 := by ring
      rw [hrhs_sq]
      nlinarith [sq_nonneg GInf]
    have hrhs_nn : 0 ≤ Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1) := by positivity
    exact (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq hrhs_nn)
  calc ∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i
      ≤ ∑ _i : Fin p, (Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1)) :=
        sum_le_sum fun i _ ↦ hterm i
    _ = (p : ℝ) * (Real.sqrt 2 * GInf * Real.sqrt ((n : ℝ) + 1)) := by simp
    _ = Real.sqrt 2 * (p : ℝ) * GInf * Real.sqrt ((n : ℝ) + 1) := by ring

/-- **Quantitative tail suboptimality bounds for D-Adapted AdaGrad**: for globally convex `f`
with global minimizer `xStar`, subgradient selector `g` bounded by `GInf` in `ℓ_∞`, and
`0 < d₀ ≤ ‖x₀ - xStar‖_∞`, there exists `N₀` such that for all `n ≥ N₀` both the adaptive
`‖a_{n+1}‖₁ / (n + 1)` bound and the worst-case `p * GInf / √(n + 1)` bound hold
simultaneously. -/
theorem exists_adaGradAvgIterate_suboptimality_le {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hf : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hGInf_pos : 0 < GInf) (hg_bdd : ∀ x, vecLInfNorm (g x) ≤ GInf)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ vecLInfNorm (x₀ - xStar)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar ≤
          16 * (∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i) *
            vecLInfNorm (x₀ - xStar) / ((n : ℝ) + 1) ∧
        f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar ≤
          16 * Real.sqrt 2 * (p : ℝ) * GInf * vecLInfNorm (x₀ - xStar) /
            Real.sqrt ((n : ℝ) + 1) := by
  set d := adaGradDistBound g GInf x₀ d₀
  set a := adaGradScale g GInf x₀ d₀
  set DInf := vecLInfNorm (x₀ - xStar)
  obtain ⟨N₀, hN₀⟩ := exists_quarter_mul_le_sum_of_monotone_bdd
    (adaGradDistBound_pos g GInf x₀ hd₀_pos)
    (adaGradDistBound_mono g GInf x₀ d₀)
    (adaGradDistBound_le_vecLInfNorm hGInf_pos hmin hg hd₀_pos hd₀)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hd_pos : 0 < d (n + 1) := adaGradDistBound_pos g GInf x₀ hd₀_pos (n + 1)
  have hquarter : (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k := hN₀ n hn
  have hsum_d_pos : 0 < ∑ k ∈ range (n + 1), d k := lt_of_lt_of_le (by positivity) hquarter
  have hjensen := f_weightedAvg_sub_le hf (x := adaGradIterate g GInf x₀ d₀) (w := d)
    (fStar := f xStar) (n := n)
    (fun k _ ↦ (adaGradDistBound_pos g GInf x₀ hd₀_pos k).le) hsum_d_pos
  rw [← adaGradAvgIterate_def] at hjensen
  have hsum_sub_nn :
      0 ≤ ∑ k ∈ range (n + 1), d k * (f (adaGradIterate g GInf x₀ d₀ k) - f xStar) :=
    sum_nonneg fun k _ ↦ mul_nonneg (adaGradDistBound_pos g GInf x₀ hd₀_pos k).le
      (sub_nonneg.mpr (isMinOn_iff.mp hmin _ (Set.mem_univ _)))
  have hinv_le : (∑ k ∈ range (n + 1), d k)⁻¹ ≤ 4 / (((n : ℝ) + 1) * d (n + 1)) := by
    have hq_pos : 0 < (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) := by positivity
    calc (∑ k ∈ range (n + 1), d k)⁻¹
        ≤ ((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1))⁻¹ := inv_anti₀ hq_pos hquarter
      _ = 4 / (((n : ℝ) + 1) * d (n + 1)) := by field_simp [hn1_pos.ne', hd_pos.ne']
  have hreg := sum_adaGradDistBound_mul_suboptimality_le hmin hg hGInf_pos hg_bdd hd₀_pos hd₀ n
  have hbound1 :
      f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar ≤
        16 * (∑ i : Fin p, a (n + 1) i) * DInf / ((n : ℝ) + 1) := by
    calc f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar
        ≤ (∑ k ∈ range (n + 1), d k)⁻¹ *
            ∑ k ∈ range (n + 1), d k * (f (adaGradIterate g GInf x₀ d₀ k) - f xStar) := hjensen
      _ ≤ (4 / (((n : ℝ) + 1) * d (n + 1))) *
            (4 * d (n + 1) * (∑ i : Fin p, a (n + 1) i) * DInf) :=
          mul_le_mul hinv_le hreg hsum_sub_nn (by positivity)
      _ = 16 * (∑ i : Fin p, a (n + 1) i) * DInf / ((n : ℝ) + 1) := by
          field_simp [hn1_pos.ne', hd_pos.ne']
          ring
  refine ⟨hbound1, ?_⟩
  have ha_le := sum_adaGradScale_succ_le (g := g) (d₀ := d₀) (x₀ := x₀) hGInf_pos
    (fun k ↦ hg_bdd _) n
  have hD_nn : 0 ≤ DInf := vecLInfNorm_nonneg _
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  calc f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar
      ≤ 16 * (∑ i : Fin p, a (n + 1) i) * DInf / ((n : ℝ) + 1) := hbound1
    _ ≤ 16 * (Real.sqrt 2 * (p : ℝ) * GInf * Real.sqrt ((n : ℝ) + 1)) * DInf / ((n : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hn1_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_le (by norm_num)) hD_nn
    _ = 16 * Real.sqrt 2 * (p : ℝ) * GInf * DInf / Real.sqrt ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hn1_pos.le]

/-- **Adaptive asymptotic convergence of D-Adapted AdaGrad**:
`f (xHat_n) - f xStar = O((∑ i, a_{n+1,i}) * ‖x₀ - xStar‖_∞ / (n + 1))` as `n → ∞`. -/
theorem adaGradAvgIterate_suboptimality_isBigO_scale {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hf : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hGInf_pos : 0 < GInf) (hg_bdd : ∀ x, vecLInfNorm (g x) ≤ GInf)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ vecLInfNorm (x₀ - xStar)) :
    (fun n : ℕ ↦ f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar) =O[atTop]
      (fun n : ℕ ↦
        (∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i) * vecLInfNorm (x₀ - xStar) /
          ((n : ℝ) + 1)) := by
  obtain ⟨N₀, hN₀⟩ := exists_adaGradAvgIterate_suboptimality_le hf hmin hg hGInf_pos hg_bdd
    hd₀_pos hd₀
  refine IsBigO.of_bound 16 (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hsub_nn : 0 ≤ f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar :=
    sub_nonneg.mpr (isMinOn_iff.mp hmin _ (Set.mem_univ _))
  have hrhs_nn :
      0 ≤ (∑ i : Fin p, adaGradScale g GInf x₀ d₀ (n + 1) i) * vecLInfNorm (x₀ - xStar) /
        ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg (sum_nonneg fun i _ ↦
      (adaGradScale_pos g hGInf_pos x₀ d₀ (n + 1) i).le) (vecLInfNorm_nonneg _)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hsub_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact (hN₀ n hn).1.trans_eq (by ring)

/-- **Worst-case asymptotic convergence of D-Adapted AdaGrad**:
`f (xHat_n) - f xStar = O(p * GInf * ‖x₀ - xStar‖_∞ / √(n + 1))` as `n → ∞`. -/
theorem adaGradAvgIterate_suboptimality_isBigO {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {GInf d₀ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin p)}
    (hf : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hGInf_pos : 0 < GInf) (hg_bdd : ∀ x, vecLInfNorm (g x) ≤ GInf)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ vecLInfNorm (x₀ - xStar)) :
    (fun n : ℕ ↦ f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar) =O[atTop]
      (fun n : ℕ ↦
        (p : ℝ) * GInf * vecLInfNorm (x₀ - xStar) / Real.sqrt ((n : ℝ) + 1)) := by
  obtain ⟨N₀, hN₀⟩ := exists_adaGradAvgIterate_suboptimality_le hf hmin hg hGInf_pos hg_bdd
    hd₀_pos hd₀
  refine IsBigO.of_bound (16 * Real.sqrt 2) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hsub_nn : 0 ≤ f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar :=
    sub_nonneg.mpr (isMinOn_iff.mp hmin _ (Set.mem_univ _))
  have hrhs_nn :
      0 ≤ (p : ℝ) * GInf * vecLInfNorm (x₀ - xStar) / Real.sqrt ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hGInf_pos.le) (vecLInfNorm_nonneg _))
      (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hsub_nn, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact (hN₀ n hn).2.trans_eq (by ring)

/-- Joint satisfiability witness for the D-Adapted AdaGrad convergence hypotheses across every
positive dimension `p > 0`, realized by the `ℓ₁` objective `f x = vecL1Norm x` with initial point
`x₀ = (1, …, 1)`, global minimizer `xStar = 0`, `GInf = 1`, and `d₀ = 1 / 10`. -/
theorem exists_convex_adagrad_instance {p : ℕ} (hp : 0 < p) :
    ∃ (f : EuclideanSpace ℝ (Fin p) → ℝ)
      (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (GInf d₀ : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin p)),
      ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ xStar ∧
        (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
        0 < GInf ∧ (∀ x, vecLInfNorm (g x) ≤ GInf) ∧
        0 < d₀ ∧ d₀ ≤ vecLInfNorm (x₀ - xStar) ∧
        ((fun n : ℕ ↦ f (adaGradAvgIterate g GInf x₀ d₀ n) - f xStar) =O[atTop]
          (fun n : ℕ ↦ (p : ℝ) * GInf * vecLInfNorm (x₀ - xStar) / Real.sqrt ((n : ℝ) + 1))) := by
  classical
  let f : EuclideanSpace ℝ (Fin p) → ℝ := vecL1Norm
  let g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if 0 ≤ x.ofLp i then (1 : ℝ) else -1)
  let x₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hf : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, vecL1Norm_eq_sum, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hcoord : (a • x + b • y).ofLp i = a * x.ofLp i + b * y.ofLp i := rfl
    rw [hcoord]
    calc |a * x.ofLp i + b * y.ofLp i|
        ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
      _ = a * |x.ofLp i| + b * |y.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmin : IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin p)) := fun x _ ↦ by
    dsimp [f]
    rw [vecL1Norm_zero]
    exact vecL1Norm_nonneg x
  have hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x := by
    intro x
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    simp only [f, vecL1Norm_eq_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hgx : (g x).ofLp i = if 0 ≤ x.ofLp i then (1 : ℝ) else -1 := rfl
    have hyx : (y - x).ofLp i = y.ofLp i - x.ofLp i := rfl
    rw [hgx, hyx]
    split_ifs with hxi
    · rw [abs_of_nonneg hxi]
      linarith [le_abs_self (y.ofLp i)]
    · push Not at hxi
      rw [abs_of_neg hxi]
      linarith [neg_le_abs (y.ofLp i)]
  have hg_bdd : ∀ x, vecLInfNorm (g x) ≤ (1 : ℝ) := by
    intro x
    rw [vecLInfNorm_le_iff zero_le_one]
    intro i
    have hgx : (g x).ofLp i = if 0 ≤ x.ofLp i then (1 : ℝ) else -1 := rfl
    rw [hgx]
    split_ifs <;> norm_num
  have hd₀_le : (1 / 10 : ℝ) ≤ vecLInfNorm (x₀ - 0) := by
    let i₀ : Fin p := ⟨0, hp⟩
    have hi₀ : |(x₀ - 0).ofLp i₀| ≤ vecLInfNorm (x₀ - 0) := abs_ofLp_le_vecLInfNorm _ i₀
    have hx₀_val : |(x₀ - 0).ofLp i₀| = 1 := by simp [x₀]
    linarith
  refine ⟨f, g, 1, 1 / 10, x₀, 0, hf, hmin, hg, zero_lt_one, hg_bdd, by norm_num, hd₀_le, ?_⟩
  exact adaGradAvgIterate_suboptimality_isBigO hf hmin hg zero_lt_one hg_bdd (by norm_num) hd₀_le

end DAdaptedAdaGrad

end Papers.arxiv_2301_07733
