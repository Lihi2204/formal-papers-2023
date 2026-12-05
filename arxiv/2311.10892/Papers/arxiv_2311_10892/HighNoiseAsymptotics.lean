module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Papers.arxiv_2311_10892.Defs
public import Papers.arxiv_2311_10892.GaussianScoreODE

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# High-Noise Asymptotic Equivalence Between Point-Cloud and Gaussian Scores

Formalizes the multipole-style high-noise asymptotic equivalence between the delta point-cloud
score and the matching-moment Gaussian score from Binxu Wang and John J. Vastola, *The Hidden
Linear Structure in Score-Based Models and its Application* (`arXiv:2311.10892v1`, Section 4 line
192 and Appendix A.6 `\label{apd:gauss_pointcloud_equiv}`, lines 870–1034):

* Neumann/geometric expansions and convergent series for `gaussianScore`
  (`woodburyEigenFilter_eq_sum_add_rem`, `pow_compactEigendecomp`,
  `gaussianScore_eq_partialSum_add_rem`, `gaussianScore_secondOrder_eq`,
  `norm_gaussianScore_sub_secondOrder_le`, `hasSum_gaussianScore_series`);
* finite point-cloud centered moment, trace, and positive-semidefiniteness identities
  (`sum_empiricalMean_sub`, `empiricalCov_eq_centered`, `empiricalCov_posSemidef`,
  `sum_norm_sq_sub_empiricalMean`, `sum_inner_sub_smul`, `sum_norm_sq_smul`);
* centering, trace-shifted softmax, and linearized weight identities with the missing `1 / N`
  factor in Eqs. 1017 and 1024 restored (`pointCloudScore_eq_isotropic_add`,
  `pointCloudWeight_centered_eq`, `pointCloudWeight_trace_centered_eq`, `linearizedWeightNum`,
  `sum_linearizedWeight_eq`, `sum_linearizedWeight_smul_sub_eq`);
* quantitative $O(\sigma^{-6})$ and $O(\sigma^{-4})$ bounds in both fixed-`x` and scaled
  $\|x - \mu\| \le C \sigma$ regimes (`pointCloudScore_sub_secondOrder_bound`,
  `pointCloudScore_sub_gaussianScore_isBigO`, `pointCloudScore_sub_gaussianScore_scaled_bound`,
  `isotropicScore_sub_gaussianScore_scaled_bound`).
-/

public section

namespace Papers.arxiv_2311_10892

open scoped Matrix InnerProductSpace

section GaussianNeumannExpansion

/-- Exact finite geometric/Neumann expansion of the Woodbury spectral filter
`woodburyEigenFilter lam σ k = lam k / (lam k + σ ^ 2)` up to order `n` with explicit remainder
(Appendix A.6, Eqs. 888–892). -/
theorem woodburyEigenFilter_eq_sum_add_rem {κ : Type*} (lam : κ → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {k : κ} (hk : lam k + σ ^ 2 ≠ 0) (n : ℕ) :
    woodburyEigenFilter lam σ k =
      (∑ m ∈ Finset.range n, (-1 : ℝ) ^ m * lam k ^ (m + 1) / σ ^ (2 * (m + 1))) +
        (-1 : ℝ) ^ n * lam k ^ (n + 1) / (σ ^ (2 * n) * (lam k + σ ^ 2)) := by
  induction n with
  | zero => simp [woodburyEigenFilter_apply]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hσ2n : σ ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hσ
    have hσ2n1 : σ ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero (2 * (n + 1)) hσ
    have hpow : σ ^ (2 * (n + 1)) = σ ^ (2 * n) * σ ^ 2 := by rw [mul_add, mul_one, pow_add]
    field_simp [hσ2n, hσ2n1, hk]
    rw [hpow, pow_succ (-1 : ℝ) n, pow_succ (lam k) (n + 1)]; ring

/-- Powers `S ^ m` (`1 ≤ m`) under a compact eigendecomposition `S = U * diagonal lam * Uᵀ`
with `Uᵀ * U = 1`. -/
theorem pow_compactEigendecomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {m : ℕ} (hm : 1 ≤ m) :
    S ^ m = U * Matrix.diagonal (fun k ↦ lam k ^ m) * Uᵀ := by
  obtain ⟨hU, hSU⟩ := isCompactEigendecomp_iff.mp hS
  have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
  induction m, hm using Nat.le_induction with
  | base => simpa only [pow_one] using hSU
  | succ m _ ih =>
    rw [pow_succ, ih, hSU]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    simp_rw [← pow_succ]

private lemma toEuclideanLin_sum_finset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (A : α → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (∑ a ∈ s, A a).toEuclideanLin v = ∑ a ∈ s, (A a).toEuclideanLin v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma sum_mul_diagonal_mul_transpose {ι κ α : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset α) (U : Matrix ι κ ℝ) (f : α → κ → ℝ) :
    (∑ a ∈ s, U * Matrix.diagonal (f a) * Uᵀ) =
      U * Matrix.diagonal (fun k ↦ ∑ a ∈ s, f a k) * Uᵀ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_comm

private lemma smul_mul_diagonal_mul_transpose_toEuclideanLin {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (c : ℝ) (U : Matrix ι κ ℝ) (w : κ → ℝ)
    (v : EuclideanSpace ℝ ι) :
    c • (U * Matrix.diagonal w * Uᵀ).toEuclideanLin v =
      (U * Matrix.diagonal (fun k ↦ c * w k) * Uᵀ).toEuclideanLin v := by
  have hmat :
      c • (U * Matrix.diagonal w * Uᵀ) = U * Matrix.diagonal (fun k ↦ c * w k) * Uᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, mul_left_comm, mul_assoc]
  rw [← hmat, map_smul, LinearMap.smul_apply]

/-- Partial-sum expansion of `gaussianScore μ S σ x` in powers of `S` up to `S ^ n` with explicit
Woodbury spectral remainder (Appendix A.6, Eqs. 898–901). -/
theorem gaussianScore_eq_partialSum_add_rem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) (n : ℕ) :
    gaussianScore μ S σ x =
      (∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x)) +
      ((-1 : ℝ) ^ (n + 1) / σ ^ (2 * (n + 1))) •
        (U * Matrix.diagonal (fun k ↦ lam k ^ (n + 1) / (lam k + σ ^ 2)) * Uᵀ).toEuclideanLin
          (μ - x) := by
  rw [gaussianScore_eq_isotropic_sub hS hσ hlam, isotropicScore_apply, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, zero_add, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [add_right_comm, add_comm _ ((1 / σ ^ 2) • (μ - x)), sub_eq_add_neg ((1 / σ ^ 2) • (μ - x))]
  congr 1
  have hsum_terms :
      (∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ (m + 1) / σ ^ (2 * (m + 1 + 1))) •
            (S ^ (m + 1)).toEuclideanLin (μ - x)) =
        (U * Matrix.diagonal (fun k ↦ ∑ m ∈ Finset.range n,
            ((-1 : ℝ) ^ (m + 1) / σ ^ (2 * (m + 2))) * lam k ^ (m + 1)) *
          Uᵀ).toEuclideanLin (μ - x) := by
    have hterm : ∀ m ∈ Finset.range n,
        ((-1 : ℝ) ^ (m + 1) / σ ^ (2 * (m + 1 + 1))) • (S ^ (m + 1)).toEuclideanLin (μ - x) =
          (U * Matrix.diagonal (fun k ↦
              ((-1 : ℝ) ^ (m + 1) / σ ^ (2 * (m + 2))) * lam k ^ (m + 1)) *
            Uᵀ).toEuclideanLin (μ - x) := fun m _ ↦ by
      rw [pow_compactEigendecomp hS (by omega : 1 ≤ m + 1),
        smul_mul_diagonal_mul_transpose_toEuclideanLin]
    rw [Finset.sum_congr rfl hterm, ← toEuclideanLin_sum_finset, sum_mul_diagonal_mul_transpose]
  have hrem := smul_mul_diagonal_mul_transpose_toEuclideanLin
    ((-1 : ℝ) ^ (n + 1) / σ ^ (2 * (n + 1))) U (fun k ↦ lam k ^ (n + 1) / (lam k + σ ^ 2)) (μ - x)
  have hlhs :
      -((1 / σ ^ 2) • (U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ).toEuclideanLin
          (μ - x)) =
        (U * Matrix.diagonal (fun k ↦ -(1 / σ ^ 2) * woodburyEigenFilter lam σ k) *
          Uᵀ).toEuclideanLin (μ - x) := by
    rw [← neg_smul, smul_mul_diagonal_mul_transpose_toEuclideanLin]
  rw [hsum_terms, hrem, hlhs, ← LinearMap.add_apply, ← map_add, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 4; ext j k; simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with hjk
  · subst hjk
    rw [woodburyEigenFilter_eq_sum_add_rem lam hσ (hlam j) n, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ (-1 : ℝ) m, show σ ^ (2 * (m + 2)) = σ ^ 2 * σ ^ (2 * (m + 1)) by
        rw [show 2 * (m + 2) = 2 + 2 * (m + 1) by omega, pow_add]]; ring
    · have hσ2n : σ ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hσ
      rw [pow_succ (-1 : ℝ) n, show σ ^ (2 * (n + 1)) = σ ^ (2 * n) * σ ^ 2 by
        rw [mul_add, mul_one, pow_add]]
      field_simp [hσ, hσ2n, hlam j]
  · simp

private lemma gaussianScore_partialSum_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (σ : ℝ) (μ x : EuclideanSpace ℝ ι) :
    (∑ m ∈ Finset.range 2,
        ((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x)) =
      (1 / σ ^ 2) • (μ - x) - (1 / σ ^ 4) • S.toEuclideanLin (μ - x) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [show (2 * (0 + 1) : ℕ) = 2 by rfl, show (2 * (1 + 1) : ℕ) = 4 by rfl,
    neg_div, neg_smul, sub_eq_add_neg ((1 / σ ^ 2) • (μ - x))]

/-- Second-order Gaussian score identity with explicit third-order remainder
(Appendix A.6, Eqs. 899–902). -/
theorem gaussianScore_secondOrder_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    gaussianScore μ S σ x =
      (1 / σ ^ 2) • (μ - x) - (1 / σ ^ 4) • S.toEuclideanLin (μ - x) +
        (1 / σ ^ 6) •
          (U * Matrix.diagonal (fun k ↦ lam k ^ 2 * σ ^ 2 / (lam k + σ ^ 2)) *
            Uᵀ).toEuclideanLin (μ - x) := by
  rw [gaussianScore_eq_partialSum_add_rem hS hσ hlam μ x 1, gaussianScore_partialSum_two]
  congr 1
  rw [show ((-1 : ℝ) ^ (1 + 1) / σ ^ (2 * (1 + 1))) = 1 / σ ^ 4 by norm_num,
    smul_mul_diagonal_mul_transpose_toEuclideanLin, smul_mul_diagonal_mul_transpose_toEuclideanLin]
  have hdiag : Matrix.diagonal (fun k ↦ (1 / σ ^ 4) * (lam k ^ (1 + 1) / (lam k + σ ^ 2))) =
      Matrix.diagonal (fun k ↦ (1 / σ ^ 6) * (lam k ^ 2 * σ ^ 2 / (lam k + σ ^ 2))) := by
    ext j k; simp only [Matrix.diagonal_apply]
    split_ifs with hjk
    · subst hjk; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp [hlam j, hσ2]
    · rfl
  rw [hdiag]

private lemma inner_eigenColumn_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (j k : κ) :
    ⟪eigenColumn U j, eigenColumn U k⟫_ℝ = if j = k then 1 else 0 := by
  have h_entry : (Uᵀ * U) j k = (1 : Matrix κ κ ℝ) j k :=
    congrFun (congrFun (isSemiOrthogonal_iff.mp hU) j) k
  simpa [PiLp.inner_apply, eigenColumn_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, mul_comm] using h_entry

private lemma norm_sum_smul_eigenColumn_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (c : κ → ℝ) :
    ‖∑ k : κ, c k • eigenColumn U k‖ ^ 2 = ∑ k : κ, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_eigenColumn_eq hU j j,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, sq]
  · intro k _ hkj
    rw [real_inner_smul_left, real_inner_smul_right, inner_eigenColumn_eq hU j k,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.symm), mul_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_eigenModeCoeff_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (v : EuclideanSpace ℝ ι) :
    ∑ k : κ, eigenModeCoeff U 0 v k ^ 2 ≤ ‖v‖ ^ 2 := by
  classical
  have hdecomp := orthogonal_decomp_of_isSemiOrthogonal hU 0 v
  rw [sub_zero] at hdecomp
  have h_orth :
      ⟪offManifoldProj U 0 v, ∑ k : κ, eigenModeCoeff U 0 v k • eigenColumn U k⟫_ℝ = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : ⟪offManifoldProj U 0 v, eigenColumn U k⟫_ℝ =
        (Uᵀ.mulVec (offManifoldProj U 0 v).ofLp) k := by
      simp [PiLp.inner_apply, eigenColumn_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [real_inner_smul_right, hinner, hdecomp.2, Pi.zero_apply, mul_zero]
  have hnorm : ‖v‖ ^ 2 =
      ‖offManifoldProj U 0 v‖ ^ 2 + ‖∑ k : κ, eigenModeCoeff U 0 v k • eigenColumn U k‖ ^ 2 := by
    conv_lhs => rw [hdecomp.1]
    rw [norm_add_sq_real, h_orth, mul_zero, add_zero]
  rw [hnorm, norm_sum_smul_eigenColumn_sq hU]; exact le_add_of_nonneg_left (sq_nonneg _)

private lemma norm_mul_diagonal_mul_transpose_toEuclideanLin_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (w : κ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ k, |w k| ≤ M) (v : EuclideanSpace ℝ ι) :
    ‖(U * Matrix.diagonal w * Uᵀ).toEuclideanLin v‖ ≤ M * ‖v‖ := by
  have h_eq : (U * Matrix.diagonal w * Uᵀ).toEuclideanLin v =
      ∑ k : κ, (w k * eigenModeCoeff U 0 v k) • eigenColumn U k := by
    ext i
    change ((U * Matrix.diagonal w * Uᵀ).mulVec v.ofLp) i =
      (∑ k : κ, (w k * eigenModeCoeff U 0 v k) • eigenColumn U k) i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, eigenModeCoeff_apply,
      sub_zero, eigenColumn_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_eq]
  have hsq : ‖∑ k : κ, (w k * eigenModeCoeff U 0 v k) • eigenColumn U k‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [norm_sum_smul_eigenColumn_sq hU]
    have hsum1 : ∑ k : κ, (w k * eigenModeCoeff U 0 v k) ^ 2 ≤
        ∑ k : κ, M ^ 2 * eigenModeCoeff U 0 v k ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (w k)]; exact sq_le_sq' (by linarith [abs_nonneg (w k), hw k]) (hw k)
    rw [← Finset.mul_sum] at hsum1
    exact hsum1.trans ((mul_le_mul_of_nonneg_left (sum_eigenModeCoeff_sq_le hU v)
      (sq_nonneg M)).trans_eq (by ring))
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg v))

/-- Quantitative spectral remainder bound for the `n`-th partial sum of the Gaussian score
Neumann series when `∀ k, 0 ≤ lam k`. -/
theorem norm_gaussianScore_sub_partialSum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ} (hσ : σ ≠ 0) (μ x : EuclideanSpace ℝ ι) (n : ℕ) :
    ‖gaussianScore μ S σ x -
        ∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x)‖ ≤
      (‖lam‖ ^ (n + 1) / σ ^ (2 * (n + 2))) * ‖x - μ‖ := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdenom : ∀ k, lam k + σ ^ 2 ≠ 0 := fun k ↦ (add_pos_of_nonneg_of_pos (hlam k) hσ2).ne'
  have hσpow : 0 ≤ σ ^ (2 * (n + 1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg σ) (n + 1)
  rw [gaussianScore_eq_partialSum_add_rem hS hσ hdenom μ x n, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg hσpow]
  have hw : ∀ k : κ, |lam k ^ (n + 1) / (lam k + σ ^ 2)| ≤ ‖lam‖ ^ (n + 1) / σ ^ 2 := fun k ↦ by
    have hden_pos : 0 < lam k + σ ^ 2 := add_pos_of_nonneg_of_pos (hlam k) hσ2
    have hnum_nn : 0 ≤ lam k ^ (n + 1) := pow_nonneg (hlam k) (n + 1)
    have hlam_le : lam k ≤ ‖lam‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hlam k)] using norm_le_pi_norm lam k
    rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    exact (div_le_div_of_nonneg_left hnum_nn hσ2 (by linarith [hlam k])).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hlam k) hlam_le (n + 1)) hσ2.le)
  have hbound := norm_mul_diagonal_mul_transpose_toEuclideanLin_le hU
    (fun k ↦ lam k ^ (n + 1) / (lam k + σ ^ 2))
    (div_nonneg (pow_nonneg (norm_nonneg lam) (n + 1)) hσ2.le) hw (μ - x)
  refine (mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hσpow)).trans_eq ?_
  rw [norm_sub_rev μ x, show σ ^ (2 * (n + 2)) = σ ^ (2 * (n + 1)) * σ ^ 2 by
    rw [show 2 * (n + 2) = 2 * (n + 1) + 2 by omega, pow_add]]; ring

/-- Quantitative $O(\sigma^{-6}) \|x - \mu\|$ remainder bound for the second-order Gaussian score
expansion when `∀ k, 0 ≤ lam k` (Appendix A.6, Eqs. 899–902). -/
theorem norm_gaussianScore_sub_secondOrder_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ} (hσ : σ ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    ‖gaussianScore μ S σ x -
        ((1 / σ ^ 2) • (μ - x) - (1 / σ ^ 4) • S.toEuclideanLin (μ - x))‖ ≤
      (‖lam‖ ^ 2 / σ ^ 6) * ‖x - μ‖ := by
  have h := norm_gaussianScore_sub_partialSum_le hS hlam hσ μ x 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, gaussianScore_partialSum_two] at h
  simpa only [show 2 * (1 + 2) = 6 by rfl] using h

/-- Convergent geometric/Neumann power series for `gaussianScore μ S σ x` when `0 ≤ lam k < σ ^ 2`
for all `k` (Appendix A.6, Eq. 902). -/
theorem hasSum_gaussianScore_series {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam_nonneg : ∀ k, 0 ≤ lam k)
    {σ : ℝ} (hσ : σ ≠ 0) (hlam_lt : ∀ k, lam k < σ ^ 2) (μ x : EuclideanSpace ℝ ι) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x))
      (gaussianScore μ S σ x) := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let r : ℝ := ‖lam‖ / σ ^ 2
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg lam) hσ2.le
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hσ2, Pi.norm_def, ← NNReal.coe_mk (σ ^ 2) hσ2.le, NNReal.coe_lt_coe]
    refine (Finset.sup_lt_iff (by exact hσ2 : (0 : NNReal) < ⟨σ ^ 2, hσ2.le⟩)).mpr fun k _ ↦ ?_
    change ‖lam k‖ < σ ^ 2; rw [Real.norm_eq_abs, abs_of_nonneg (hlam_nonneg k)]; exact hlam_lt k
  have hterm_bound : ∀ m : ℕ,
      ‖((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x)‖ ≤
        ((1 / σ ^ 2) * ‖x - μ‖) * r ^ m := fun m ↦ by
    have hσpow : 0 ≤ σ ^ (2 * (m + 1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg σ) (m + 1)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg hσpow]
    cases m with
    | zero =>
      simp only [mul_one, pow_zero, Matrix.toLpLin_one, LinearMap.id_apply, norm_sub_rev]
      ring_nf; exact le_rfl
    | succ m =>
      rw [pow_compactEigendecomp hS (by omega : 1 ≤ m + 1)]
      have hlam_bound := norm_mul_diagonal_mul_transpose_toEuclideanLin_le hU
        (fun k ↦ lam k ^ (m + 1)) (pow_nonneg (norm_nonneg lam) (m + 1)) (fun k ↦ by
          rw [abs_of_nonneg (pow_nonneg (hlam_nonneg k) (m + 1))]
          have hk : lam k ≤ ‖lam‖ := by
            simpa only [Real.norm_eq_abs, abs_of_nonneg (hlam_nonneg k)] using
              norm_le_pi_norm lam k
          exact pow_le_pow_left₀ (hlam_nonneg k) hk (m + 1)) (μ - x)
      refine (mul_le_mul_of_nonneg_left hlam_bound (div_nonneg zero_le_one hσpow)).trans_eq ?_
      rw [norm_sub_rev, show σ ^ (2 * (m + 1 + 1)) = σ ^ 2 * (σ ^ 2) ^ (m + 1) by
        rw [mul_add, mul_one, pow_add, pow_mul, mul_comm], div_pow]; ring
  have hsumm : Summable (fun m : ℕ ↦
      ‖((-1 : ℝ) ^ m / σ ^ (2 * (m + 1))) • (S ^ m).toEuclideanLin (μ - x)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound
      ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm, tendsto_iff_norm_sub_tendsto_zero]
  have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ ((1 / σ ^ 2) * ‖x - μ‖) * r ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul ((1 / σ ^ 2) * ‖x - μ‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [norm_sub_rev]
  refine (norm_gaussianScore_sub_partialSum_le hS hlam_nonneg hσ μ x m).trans_eq ?_
  rw [show σ ^ (2 * (m + 2)) = σ ^ 2 * (σ ^ 2) ^ (m + 1) by
    rw [show 2 * (m + 2) = 2 + 2 * (m + 1) by omega, pow_add, pow_mul], div_pow]; dsimp [r]; ring

end GaussianNeumannExpansion

section EmpiricalMoments

/-- Centered point-cloud residuals sum to zero: `∑ i, (empiricalMean y - y i) = 0` (Eq. 943). -/
theorem sum_empiricalMean_sub {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    ∑ i : κ, (empiricalMean y - y i) = 0 := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card κ) (empiricalMean y), empiricalMean_def,
    smul_smul, mul_one_div_cancel hcard, one_smul, sub_self]

/-- Centered point-cloud differences sum to zero: `∑ i, (y i - empiricalMean y) = 0`. -/
theorem sum_sub_empiricalMean {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    ∑ i : κ, (y i - empiricalMean y) = 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub, neg_zero] using
    congrArg Neg.neg (sum_empiricalMean_sub y)

/-- Centered representation `(1 / N) ∑ i, (y_i - μ)(y_i - μ)ᵀ` of `empiricalCov y`. -/
theorem empiricalCov_eq_centered {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    empiricalCov y =
      (1 / (Fintype.card κ : ℝ)) •
        ∑ i : κ, Matrix.vecMulVec (y i - empiricalMean y).ofLp (y i - empiricalMean y).ofLp := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext a b; set μ := empiricalMean y
  have hμ : ∀ c : ι, ∑ i : κ, y i c = (Fintype.card κ : ℝ) * μ c := fun c ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ ι ↦ (Fintype.card κ : ℝ) * v c)
      (empiricalMean_def y)
    dsimp only at hc
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_one_div_cancel hcard,
      one_mul] at hc
    simpa [μ, WithLp.ofLp_sum] using hc.symm
  rw [empiricalCov_def]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, WithLp.ofLp_sub, Pi.sub_apply, smul_eq_mul]
  have hexpand : ∀ i : κ, (y i a - μ a) * (y i b - μ b) =
      y i a * y i b - μ b * y i a - μ a * y i b + μ a * μ b := fun _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ a, hμ b]
  field_simp [hcard]; ring

private lemma posSemidef_vecMulVec_self {ι : Type*} (u : ι → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef where
  left := by rw [Matrix.isHermitian_iff_isSymm]; exact Matrix.transpose_vecMulVec u u
  right x := by
    have heq : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec u u i j * xj) =
        (∑ i ∈ x.support, x i * u i) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact sq_nonneg _

/-- Positive semidefiniteness of the empirical covariance matrix `empiricalCov y`. -/
theorem empiricalCov_posSemidef {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    (empiricalCov y).PosSemidef := by
  rw [empiricalCov_eq_centered]
  have hsum : (∑ i : κ,
      Matrix.vecMulVec (y i - empiricalMean y).ofLp (y i - empiricalMean y).ofLp).PosSemidef := by
    classical
    induction (Finset.univ : Finset κ) using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact Matrix.PosSemidef.zero
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (posSemidef_vecMulVec_self _).add ih
  exact hsum.smul (by positivity)

/-- Trace identity `∑ i, ‖empiricalMean y - y i‖ ^ 2 = N * trace (empiricalCov y)`
(Appendix A.6, Eq. 944 / Eq. 1030). -/
theorem sum_norm_sq_sub_empiricalMean {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    ∑ i : κ, ‖empiricalMean y - y i‖ ^ 2 =
      (Fintype.card κ : ℝ) * Matrix.trace (empiricalCov y) := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empiricalCov_eq_centered, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    ← mul_assoc, mul_one_div_cancel hcard, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Matrix.trace]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.diag_apply, Matrix.vecMulVec_apply, sq]

/-- Nonnegativity of `Matrix.trace (empiricalCov y)`. -/
theorem trace_empiricalCov_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    0 ≤ Matrix.trace (empiricalCov y) := by
  have hsum : 0 ≤ ∑ i : κ, ‖empiricalMean y - y i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_norm_sq_sub_empiricalMean] at hsum
  exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr Fintype.card_pos)

/-- Centered inner-product covariance identity
`∑ i, ⟪x - μ, μ - y i⟫ • (y i - μ) = -N • (empiricalCov y) (x - μ)` (Eq. 958–959). -/
theorem sum_inner_sub_smul_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∑ i : κ, ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ • (y i - empiricalMean y) =
      -((Fintype.card κ : ℝ)) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext a
  rw [empiricalCov_eq_centered, neg_smul, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, mul_one_div_cancel hcard, one_mul]
  change (∑ i : κ, ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ • (y i - empiricalMean y)) a =
    -((∑ i : κ, Matrix.vecMulVec (y i - empiricalMean y).ofLp
      (y i - empiricalMean y).ofLp).mulVec (x - empiricalMean y).ofLp) a
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.sum_apply, Matrix.vecMulVec_apply, WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Inner-product covariance identity
`∑ i, ⟪x - μ, μ - y i⟫ • y i = -N • (empiricalCov y) (x - μ)` (Eqs. 956–959). -/
theorem sum_inner_sub_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∑ i : κ, ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ • y i =
      -((Fintype.card κ : ℝ)) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) := by
  have hzero : ∑ i : κ, ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ • empiricalMean y = 0 := by
    rw [← Finset.sum_smul, ← inner_sum, sum_empiricalMean_sub, inner_zero_right, zero_smul]
  rw [← sum_inner_sub_smul_sub y x]; simp_rw [smul_sub, Finset.sum_sub_distrib, hzero, sub_zero]

/-- Explicit action of `(empiricalCov y).toEuclideanLin` on any vector `v`. -/
theorem empiricalCov_toEuclideanLin_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] (y : κ → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    (empiricalCov y).toEuclideanLin v =
      (1 / (Fintype.card κ : ℝ)) •
        ∑ i : κ, ⟪y i - empiricalMean y, v⟫_ℝ • (y i - empiricalMean y) := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := sum_inner_sub_smul_sub y (empiricalMean y + v); rw [add_sub_cancel_left] at h
  have hneg : ∀ i : κ, ⟪v, empiricalMean y - y i⟫_ℝ = -⟪y i - empiricalMean y, v⟫_ℝ := fun i ↦ by
    rw [real_inner_comm, ← neg_sub (y i) (empiricalMean y), inner_neg_left]
  simp_rw [hneg, neg_smul, Finset.sum_neg_distrib] at h; rw [neg_inj] at h
  have hsmul := congrArg (fun z : EuclideanSpace ℝ ι ↦ (1 / (Fintype.card κ : ℝ)) • z) h
  rw [smul_smul, one_div_mul_cancel hcard, one_smul] at hsmul; exact hsmul.symm

/-- Operator-norm bound `‖(empiricalCov y).toEuclideanLin v‖ ≤ trace (empiricalCov y) * ‖v‖`. -/
theorem norm_empiricalCov_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (y : κ → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    ‖(empiricalCov y).toEuclideanLin v‖ ≤ Matrix.trace (empiricalCov y) * ‖v‖ := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [empiricalCov_toEuclideanLin_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖∑ i : κ, ⟪y i - empiricalMean y, v⟫_ℝ • (y i - empiricalMean y)‖ ≤
      ∑ i : κ, (‖y i - empiricalMean y‖ * ‖v‖) * ‖y i - empiricalMean y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
  have h2 : ∑ i : κ, (‖y i - empiricalMean y‖ * ‖v‖) * ‖y i - empiricalMean y‖ =
      ((Fintype.card κ : ℝ) * Matrix.trace (empiricalCov y)) * ‖v‖ := by
    rw [← sum_norm_sq_sub_empiricalMean, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_sub_rev]; ring
  refine (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)).trans_eq ?_
  field_simp [hcard_pos.ne']

/-- Third-moment decomposition `∑ i, ‖μ - y i‖ ^ 2 • y i = N • γ + (N * tr Σ) • μ`
(Appendix A.6, Eqs. 963–965). -/
theorem sum_norm_sq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) :
    ∑ i : κ, ‖empiricalMean y - y i‖ ^ 2 • y i =
      (Fintype.card κ : ℝ) • empiricalThirdMoment y +
        ((Fintype.card κ : ℝ) * Matrix.trace (empiricalCov y)) • empiricalMean y := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∀ i : κ, ‖empiricalMean y - y i‖ ^ 2 • y i =
      ‖y i - empiricalMean y‖ ^ 2 • (y i - empiricalMean y) +
        ‖empiricalMean y - y i‖ ^ 2 • empiricalMean y := fun i ↦ by
    rw [norm_sub_rev (empiricalMean y) (y i), ← smul_add, sub_add_cancel]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_smul, sum_norm_sq_sub_empiricalMean]
  congr 1; rw [empiricalThirdMoment_def, smul_smul, mul_one_div_cancel hcard, one_smul]

end EmpiricalMoments

section CenteringAndLinearization

/-- Decomposition of `pointCloudScore` into `isotropicScore` plus the centered residual average
`(1 / σ ^ 2) • ∑ i, w_i(x) • (y i - μ)` (Appendix A.6, Eq. 913 / Eq. 1023). -/
theorem pointCloudScore_eq_isotropic_add {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudScore y σ x =
      isotropicScore (empiricalMean y) σ x +
        (1 / σ ^ 2) • ∑ i : κ, pointCloudWeight y σ x i • (y i - empiricalMean y) := by
  have hsum_w : ∑ i : κ, pointCloudWeight y σ x i = 1 := by
    simp only [pointCloudWeight_apply]; exact Finset.sum_softmax Finset.univ_nonempty _
  rw [pointCloudScore_apply, isotropicScore_apply, ← smul_add]
  congr 1; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]; abel

/-- Centered softmax formula for `pointCloudWeight` canceling `‖x - μ‖ ^ 2` (Eq. 927). -/
theorem pointCloudWeight_centered_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudWeight y σ x =
      Finset.univ.softmax (fun j ↦
        -(1 / (2 * σ ^ 2)) *
          (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ)) := by
  rw [pointCloudWeight_def]
  have h_arg : (fun j ↦ -(1 / (2 * σ ^ 2)) * ‖y j - x‖ ^ 2) = fun j ↦
      (-(1 / (2 * σ ^ 2)) *
        (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ)) +
        (-(1 / (2 * σ ^ 2)) * ‖x - empiricalMean y‖ ^ 2) := by
    ext j
    have hnorm : ‖y j - x‖ ^ 2 = ‖x - empiricalMean y‖ ^ 2 +
        2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ + ‖empiricalMean y - y j‖ ^ 2 := by
      rw [norm_sub_rev (y j) x,
        show x - y j = (x - empiricalMean y) + (empiricalMean y - y j) by abel, norm_add_sq_real]
    rw [hnorm]; ring
  rw [h_arg, Finset.softmax_add_const]

/-- Trace-centered softmax formula for `pointCloudWeight` (corrected Eq. 999). -/
theorem pointCloudWeight_trace_centered_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudWeight y σ x =
      Finset.univ.softmax (fun j ↦
        -(1 / (2 * σ ^ 2)) *
          (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
            Matrix.trace (empiricalCov y))) := by
  rw [pointCloudWeight_centered_eq]
  have h_arg :
      (fun j ↦ -(1 / (2 * σ ^ 2)) *
        (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
          Matrix.trace (empiricalCov y))) =
      fun j ↦ (-(1 / (2 * σ ^ 2)) *
        (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ)) +
        ((1 / (2 * σ ^ 2)) * Matrix.trace (empiricalCov y)) := by ext j; ring
  rw [h_arg, Finset.softmax_add_const]

/-- Unnormalized first-order linearized weight numerator
`σ ^ 2 - ⟪x - μ, μ - y i⟫ - (1 / 2) * ‖μ - y i‖ ^ 2 + (1 / 2) * trace (empiricalCov y)`
(Appendix A.6, Eq. 1012). -/
noncomputable def linearizedWeightNum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) (i : κ) : ℝ :=
  σ ^ 2 - ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ -
    (1 / 2) * ‖empiricalMean y - y i‖ ^ 2 + (1 / 2) * Matrix.trace (empiricalCov y)

lemma linearizedWeightNum_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    linearizedWeightNum y σ x = fun i ↦
      σ ^ 2 - ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ -
        (1 / 2) * ‖empiricalMean y - y i‖ ^ 2 + (1 / 2) * Matrix.trace (empiricalCov y) := by
  unfold linearizedWeightNum; rfl

@[simp]
lemma linearizedWeightNum_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    linearizedWeightNum y σ x i =
      σ ^ 2 - ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ -
        (1 / 2) * ‖empiricalMean y - y i‖ ^ 2 + (1 / 2) * Matrix.trace (empiricalCov y) := by
  unfold linearizedWeightNum; rfl

/-- Normalization identity `∑ i, linearizedWeightNum y σ x i = N * σ ^ 2` (Eq. 1011). -/
theorem sum_linearizedWeight_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : κ, linearizedWeightNum y σ x i = (Fintype.card κ : ℝ) * σ ^ 2 := by
  have hinner : ∑ i : κ, ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ = 0 := by
    rw [← inner_sum, sum_empiricalMean_sub, inner_zero_right]
  simp only [linearizedWeightNum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hinner, ← Finset.mul_sum,
    sum_norm_sq_sub_empiricalMean]
  ring

/-- Unscaled first-order linearized weight moment identity. -/
theorem sum_linearizedWeight_smul_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : κ, linearizedWeightNum y σ x i • (y i - empiricalMean y) =
      (Fintype.card κ : ℝ) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
        ((Fintype.card κ : ℝ) / 2) • empiricalThirdMoment y := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ i : κ, linearizedWeightNum y σ x i • (y i - empiricalMean y) =
      (σ ^ 2 + (1 / 2) * Matrix.trace (empiricalCov y)) • (y i - empiricalMean y) -
        ⟪x - empiricalMean y, empiricalMean y - y i⟫_ℝ • (y i - empiricalMean y) -
        (1 / 2 : ℝ) • (‖y i - empiricalMean y‖ ^ 2 • (y i - empiricalMean y)) := fun i ↦ by
    rw [linearizedWeightNum_apply, norm_sub_rev (empiricalMean y) (y i), smul_smul, add_smul,
      sub_smul, sub_smul]; module
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_sub_empiricalMean, smul_zero,
    zero_sub, sum_inner_sub_smul_sub, neg_smul, neg_neg]
  rw [empiricalThirdMoment_def, smul_smul,
    show ((Fintype.card κ : ℝ) / 2) * (1 / (Fintype.card κ : ℝ)) = 1 / 2 by field_simp [hcard]]

/-- Normalized first-order linearized weight moment identity (Eq. 1017 / Eq. 1024 with the missing
`1 / N` factor restored). -/
theorem sum_linearizedWeight_smul_sub_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    (1 / ((Fintype.card κ : ℝ) * σ ^ 2)) •
        ∑ i : κ, linearizedWeightNum y σ x i • (y i - empiricalMean y) =
      (1 / σ ^ 2) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
        (1 / (2 * σ ^ 2)) • empiricalThirdMoment y := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [sum_linearizedWeight_smul_sub, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hcard, hσ2]

/-- Second-order high-noise point-cloud score approximation
`(1 / σ ^ 2) • (μ - x) + (1 / σ ^ 4) • Σ (x - μ) - (1 / (2 * σ ^ 4)) • γ` (Eq. 979 / Eq. 1024). -/
noncomputable def pointCloudScoreApprox {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / σ ^ 2) • (empiricalMean y - x) +
    (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
    (1 / (2 * σ ^ 4)) • empiricalThirdMoment y

lemma pointCloudScoreApprox_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) :
    pointCloudScoreApprox y σ = fun x ↦
      (1 / σ ^ 2) • (empiricalMean y - x) +
        (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
        (1 / (2 * σ ^ 4)) • empiricalThirdMoment y := by
  unfold pointCloudScoreApprox; rfl

@[simp]
lemma pointCloudScoreApprox_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudScoreApprox y σ x =
      (1 / σ ^ 2) • (empiricalMean y - x) +
        (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
        (1 / (2 * σ ^ 4)) • empiricalThirdMoment y := by
  unfold pointCloudScoreApprox; rfl

end CenteringAndLinearization

section HighNoiseAsymptotics

/-- Resolvent identity `(σ ^ 2 • 1 + S)⁻¹ = (1 / σ ^ 2) • 1 - (1 / σ ^ 4) • S +
(1 / σ ^ 4) • ((σ ^ 2 • 1 + S)⁻¹ * (S * S))` for any positive-semidefinite matrix `S` and `σ ≠ 0`.
-/
theorem gaussianScore_posSemidef_resolvent_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹ =
      (1 / σ ^ 2) • (1 : Matrix ι ι ℝ) - (1 / σ ^ 4) • S +
        (1 / σ ^ 4) • (((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹ * (S * S)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ
  set A : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ) + S
  have hA_posDef : A.PosDef := (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).add_posSemidef hS
  have hA_inv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_posDef.det_pos.ne')
  have hmul : A * ((1 / σ ^ 2) • (1 : Matrix ι ι ℝ) - (1 / σ ^ 4) • S) =
      1 - (1 / σ ^ 4) • (S * S) := by
    dsimp [A]
    simp only [mul_sub, mul_smul_comm, Matrix.mul_one, add_mul, smul_mul_assoc, Matrix.one_mul,
      smul_add, smul_smul]
    rw [one_div_mul_cancel hσ2, one_smul,
      show (1 / σ ^ 4) * σ ^ 2 = 1 / σ ^ 2 by field_simp [hσ2, hσ4]]; abel
  have hleft := congrArg (fun M ↦ A⁻¹ * M) hmul
  rw [← Matrix.mul_assoc, hA_inv_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul] at hleft
  exact eq_add_of_sub_eq hleft.symm

/-- Operator bound `‖((σ ^ 2) • 1 + S)⁻¹ v‖ ≤ (1 / σ ^ 2) * ‖v‖` when `S.PosSemidef` and `σ ≠ 0`.
-/
theorem norm_gaussianScore_posSemidef_inv_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) (v : EuclideanSpace ℝ ι) :
    ‖((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin v‖ ≤ (1 / σ ^ 2) * ‖v‖ := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set A : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ) + S
  have hA_posDef : A.PosDef := (Matrix.PosDef.one.smul hσ2).add_posSemidef hS
  have hA_mul_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_posDef.det_pos.ne')
  set w : EuclideanSpace ℝ ι := A⁻¹.toEuclideanLin v
  have hAw : A.toEuclideanLin w = v := by
    have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = (A * A⁻¹).toEuclideanLin v := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hmul, hA_mul_inv, Matrix.toLpLin_one, LinearMap.id_apply]
  have hS_nn : 0 ≤ ⟪w, S.toEuclideanLin w⟫_ℝ := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hS.dotProduct_mulVec_nonneg w.ofLp
  have hquad : σ ^ 2 * ‖w‖ ^ 2 ≤ ⟪w, v⟫_ℝ := by
    have hinner : ⟪w, A.toEuclideanLin w⟫_ℝ = σ ^ 2 * ‖w‖ ^ 2 + ⟪w, S.toEuclideanLin w⟫_ℝ := by
      dsimp [A]
      rw [map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hAw] at hinner; linarith
  have hcs : σ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := hquad.trans (real_inner_le_norm w v)
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact mul_nonneg (div_nonneg zero_le_one hσ2.le) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    rw [one_div, le_inv_mul_iff₀ hσ2]; nlinarith

/-- Second-order remainder bound for `gaussianScore μ S σ x` for any positive-semidefinite `S`. -/
theorem norm_gaussianScore_posSemidef_sub_secondOrder_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    ‖gaussianScore μ S σ x -
        ((1 / σ ^ 2) • (μ - x) - (1 / σ ^ 4) • S.toEuclideanLin (μ - x))‖ ≤
      (1 / σ ^ 6) * ‖S.toEuclideanLin (S.toEuclideanLin (μ - x))‖ := by
  rw [gaussianScore_apply, gaussianScore_posSemidef_resolvent_eq hS hσ]
  have hmul : ((((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹ * (S * S)).toEuclideanLin (μ - x)) =
      ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin
        (S.toEuclideanLin (S.toEuclideanLin (μ - x))) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hlin : (((1 / σ ^ 2) • (1 : Matrix ι ι ℝ) - (1 / σ ^ 4) • S +
        (1 / σ ^ 4) • (((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹ * (S * S))).toEuclideanLin (μ - x)) -
      ((1 / σ ^ 2) • (μ - x) - (1 / σ ^ 4) • S.toEuclideanLin (μ - x)) =
      (1 / σ ^ 4) • (((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin
        (S.toEuclideanLin (S.toEuclideanLin (μ - x)))) := by
    rw [map_add Matrix.toEuclideanLin, map_sub Matrix.toEuclideanLin,
      map_smul Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
      map_smul Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, hmul]; abel
  have hσ4_nn : 0 ≤ (1 / σ ^ 4) := by
    have : 0 ≤ σ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) 2
    positivity
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ4_nn]
  have hinv := norm_gaussianScore_posSemidef_inv_toEuclideanLin_le hS hσ
    (S.toEuclideanLin (S.toEuclideanLin (μ - x)))
  refine (mul_le_mul_of_nonneg_left hinv hσ4_nn).trans_eq ?_
  rw [← mul_assoc, div_mul_div_comm, one_mul, show σ ^ 4 * σ ^ 2 = σ ^ 6 by ring]

private lemma norm_pointCloudScore_sub_secondOrder_of_exp_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι)
    {B R : ℝ} (hR : ∀ i, ‖y i - empiricalMean y‖ ≤ R)
    (hB : ∀ j, |-(1 / (2 * σ ^ 2)) *
        (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
          Matrix.trace (empiricalCov y))| ≤ B)
    (hB_half : B ≤ 1 / 2) :
    ‖pointCloudScore y σ x - pointCloudScoreApprox y σ x‖ ≤ (4 * R / σ ^ 2) * B ^ 2 := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  set μ := empiricalMean y
  let θ : κ → ℝ := fun j ↦ -(1 / (2 * σ ^ 2)) *
      (‖μ - y j‖ ^ 2 + 2 * ⟪x - μ, μ - y j⟫_ℝ - Matrix.trace (empiricalCov y))
  have hθ_sum : ∑ j : κ, θ j = 0 := by
    have hi : ∑ j : κ, ⟪x - μ, μ - y j⟫_ℝ = 0 := by
      rw [← inner_sum, sum_empiricalMean_sub, inner_zero_right]
    have hnorm : ∑ j : κ, ‖μ - y j‖ ^ 2 = (Fintype.card κ : ℝ) * Matrix.trace (empiricalCov y) :=
      sum_norm_sq_sub_empiricalMean y
    simp only [θ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hnorm, hi,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hB_nn : 0 ≤ B := (abs_nonneg (θ (Classical.arbitrary κ))).trans (hB _)
  have hR_nn : 0 ≤ R := (norm_nonneg (y (Classical.arbitrary κ) - μ)).trans (hR _)
  have hexp_rem : ∀ j : κ, |Real.exp (θ j) - (1 + θ j)| ≤ B ^ 2 := fun j ↦ by
    have h := Real.abs_exp_sub_one_sub_id_le ((hB j).trans (hB_half.trans (by norm_num)))
    rw [sub_sub] at h
    exact h.trans (sq_le_sq' (by linarith [(abs_le.mp (hB j)).1]) (abs_le.mp (hB j)).2)
  set D : ℝ := ∑ j : κ, Real.exp (θ j)
  have hD_diff : |D - (Fintype.card κ : ℝ)| ≤ (Fintype.card κ : ℝ) * B ^ 2 := by
    have hdiff_eq : D - (Fintype.card κ : ℝ) = ∑ j : κ, (Real.exp (θ j) - (1 + θ j)) := by
      dsimp [D]; simp_rw [sub_add_eq_sub_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hθ_sum, sub_zero]
    exact hdiff_eq ▸ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      hexp_rem j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hB2_le : B ^ 2 ≤ 1 / 4 := by
    have : B ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) hB_half; linarith
  have hNB : (Fintype.card κ : ℝ) * B ^ 2 ≤ (Fintype.card κ : ℝ) / 4 := by nlinarith
  have hD_low : (3 / 4 : ℝ) * (Fintype.card κ : ℝ) ≤ D := by linarith [(abs_le.mp hD_diff).1]
  have hD_pos : 0 < D := by linarith
  have hw_eq : ∀ i : κ, pointCloudWeight y σ x i = Real.exp (θ i) / D := fun i ↦ by
    rw [pointCloudWeight_trace_centered_eq, Finset.softmax_apply]
  have hlin_approx : pointCloudScoreApprox y σ x =
      isotropicScore μ σ x +
        (1 / σ ^ 2) • ∑ i : κ, ((1 + θ i) / (Fintype.card κ : ℝ)) • (y i - μ) := by
    have h1θ' : ∀ i : κ, ((1 + θ i) / (Fintype.card κ : ℝ)) • (y i - μ) =
        (1 / ((Fintype.card κ : ℝ) * σ ^ 2)) • (linearizedWeightNum y σ x i • (y i - μ)) :=
      fun i ↦ by
        dsimp [θ]; rw [linearizedWeightNum_apply, smul_smul]
        congr 1; field_simp [hcard_ne, hσ2_pos.ne']; ring
    have hsum_lin : (∑ i : κ, ((1 + θ i) / (Fintype.card κ : ℝ)) • (y i - μ)) =
        (1 / ((Fintype.card κ : ℝ) * σ ^ 2)) •
          ∑ i : κ, linearizedWeightNum y σ x i • (y i - μ) := by simp_rw [h1θ', ← Finset.smul_sum]
    rw [hsum_lin, sum_linearizedWeight_smul_sub_eq y hσ x, smul_sub, smul_smul, smul_smul,
      isotropicScore_apply, pointCloudScoreApprox_apply,
      show (1 / σ ^ 2) * (1 / σ ^ 2) = 1 / σ ^ 4 by ring,
      show (1 / σ ^ 2) * (1 / (2 * σ ^ 2)) = 1 / (2 * σ ^ 4) by ring, ← add_sub_assoc]
  dsimp only [μ] at hlin_approx hR ⊢
  rw [pointCloudScore_eq_isotropic_add, hlin_approx, add_sub_add_left_eq_sub, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hw_err : ∀ i : κ,
      |pointCloudWeight y σ x i - (1 + θ i) / (Fintype.card κ : ℝ)| ≤
        (4 / (Fintype.card κ : ℝ)) * B ^ 2 := fun i ↦ by
    rw [hw_eq]
    have hfrac : Real.exp (θ i) / D - (1 + θ i) / (Fintype.card κ : ℝ) =
        ((Real.exp (θ i) - (1 + θ i)) * (Fintype.card κ : ℝ) +
          (1 + θ i) * ((Fintype.card κ : ℝ) - D)) / (D * (Fintype.card κ : ℝ)) := by
      field_simp [hD_pos.ne', hcard_ne]; ring
    have h1θ_abs : |1 + θ i| ≤ 3 / 2 :=
      (abs_add_le 1 (θ i)).trans (by rw [abs_one]; linarith [hB i])
    have hnum : |(Real.exp (θ i) - (1 + θ i)) * (Fintype.card κ : ℝ) +
        (1 + θ i) * ((Fintype.card κ : ℝ) - D)| ≤ (5 / 2 : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 := by
      have htri : |(Real.exp (θ i) - (1 + θ i)) * (Fintype.card κ : ℝ) +
            (1 + θ i) * ((Fintype.card κ : ℝ) - D)| ≤
          |Real.exp (θ i) - (1 + θ i)| * (Fintype.card κ : ℝ) +
            |1 + θ i| * |D - (Fintype.card κ : ℝ)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hcard_pos.le, abs_sub_comm (Fintype.card κ : ℝ) D]
      have hb1 := mul_le_mul_of_nonneg_right (hexp_rem i) hcard_pos.le
      have hb2 := mul_le_mul h1θ_abs hD_diff (abs_nonneg _) (by norm_num)
      rw [mul_comm (B ^ 2)] at hb1; linarith
    have hden_low : (3 / 4 : ℝ) * (Fintype.card κ : ℝ) ^ 2 ≤ D * (Fintype.card κ : ℝ) := by
      nlinarith
    have hden_pos : 0 < D * (Fintype.card κ : ℝ) := mul_pos hD_pos hcard_pos
    rw [hfrac, abs_div, abs_of_pos hden_pos]
    have h1 := (div_le_div_of_nonneg_right hnum hden_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_low)
    refine h1.trans (le_trans (by rw [show ((5 / 2 : ℝ) * (Fintype.card κ : ℝ) * B ^ 2) /
        ((3 / 4 : ℝ) * (Fintype.card κ : ℝ) ^ 2) = (10 / 3 : ℝ) / (Fintype.card κ : ℝ) * B ^ 2 by
      field_simp [hcard_ne]; ring]) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)))
    rw [div_le_div_iff_of_pos_right hcard_pos]; norm_num
  have hsum_norm : ‖∑ i : κ, (pointCloudWeight y σ x i • (y i - empiricalMean y) -
      ((1 + θ i) / (Fintype.card κ : ℝ)) • (y i - empiricalMean y))‖ ≤ 4 * R * B ^ 2 := by
    simp_rw [← sub_smul]
    have h1 : ‖∑ i : κ, (pointCloudWeight y σ x i - (1 + θ i) / (Fintype.card κ : ℝ)) •
          (y i - empiricalMean y)‖ ≤
        ∑ i : κ, |pointCloudWeight y σ x i - (1 + θ i) / (Fintype.card κ : ℝ)| *
          ‖y i - empiricalMean y‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])
    have h2 : ∑ i : κ, |pointCloudWeight y σ x i - (1 + θ i) / (Fintype.card κ : ℝ)| *
        ‖y i - empiricalMean y‖ ≤ ∑ _i : κ, ((4 / (Fintype.card κ : ℝ)) * B ^ 2) * R :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (hw_err i) (hR i) (norm_nonneg _) (by positivity)
    exact (h1.trans h2).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_ne])
  exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity : 0 ≤ 1 / σ ^ 2)).trans_eq (by ring)

private lemma trace_empiricalCov_le_sq_of_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {R : ℝ} (hR : ∀ i, ‖y i - empiricalMean y‖ ≤ R) :
    Matrix.trace (empiricalCov y) ≤ R ^ 2 := by
  have hsum : (Fintype.card κ : ℝ) * Matrix.trace (empiricalCov y) ≤
      (Fintype.card κ : ℝ) * R ^ 2 := by
    rw [← sum_norm_sq_sub_empiricalMean]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [norm_sub_rev]
    exact sq_le_sq' (by linarith [norm_nonneg (y i - empiricalMean y), hR i]) (hR i)
  exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr Fintype.card_pos)

private lemma abs_trace_centered_exp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) {R : ℝ}
    (hR : ∀ i, ‖y i - empiricalMean y‖ ≤ R) (σ : ℝ) (j : κ) :
    |-(1 / (2 * σ ^ 2)) *
      (‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
        Matrix.trace (empiricalCov y))| ≤
      (R ^ 2 / 2 + ‖x - empiricalMean y‖ * R) / σ ^ 2 := by
  have hR_nn : 0 ≤ R := (norm_nonneg (y (Classical.arbitrary κ) - empiricalMean y)).trans (hR _)
  have htr_nn : 0 ≤ Matrix.trace (empiricalCov y) := trace_empiricalCov_nonneg y
  have htr_le : Matrix.trace (empiricalCov y) ≤ R ^ 2 := trace_empiricalCov_le_sq_of_bound y hR
  have hj_sq : ‖empiricalMean y - y j‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_sub_rev]
    exact sq_le_sq' (by linarith [norm_nonneg (y j - empiricalMean y), hR j]) (hR j)
  have hdiff_tr : |‖empiricalMean y - y j‖ ^ 2 - Matrix.trace (empiricalCov y)| ≤ R ^ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg ‖empiricalMean y - y j‖]
  have hinner_le : |2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ| ≤
      2 * ‖x - empiricalMean y‖ * R := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - empiricalMean y)
      (empiricalMean y - y j)) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : ‖empiricalMean y - y j‖ ≤ R := by rw [norm_sub_rev]; exact hR j
    nlinarith [norm_nonneg (x - empiricalMean y)]
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * σ ^ 2))]
  have hsum : |‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
      Matrix.trace (empiricalCov y)| ≤ R ^ 2 + 2 * ‖x - empiricalMean y‖ * R := by
    rw [show ‖empiricalMean y - y j‖ ^ 2 + 2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ -
        Matrix.trace (empiricalCov y) =
        (‖empiricalMean y - y j‖ ^ 2 - Matrix.trace (empiricalCov y)) +
          2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ by ring]
    exact (abs_add_le _ _).trans (add_le_add hdiff_tr hinner_le)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * σ ^ 2))).trans_eq (by ring)

/-- Quantitative $O(\sigma^{-6})$ bound between `pointCloudScore y σ x` and
`pointCloudScoreApprox y σ x` for fixed `x` (Appendix A.6, Eq. 979 / Eq. 1024). -/
theorem pointCloudScore_sub_secondOrder_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∃ σ₀ > 0, ∃ C ≥ 0, ∀ {σ : ℝ}, σ₀ ≤ σ →
      ‖pointCloudScore y σ x - pointCloudScoreApprox y σ x‖ ≤ C / σ ^ 6 := by
  let R : ℝ := ‖fun j ↦ y j - empiricalMean y‖
  have hR : ∀ i, ‖y i - empiricalMean y‖ ≤ R :=
    fun i ↦ norm_le_pi_norm (fun j ↦ y j - empiricalMean y) i
  let A : ℝ := R ^ 2 / 2 + ‖x - empiricalMean y‖ * R
  have hA_nn : 0 ≤ A := by positivity
  refine ⟨max 1 (Real.sqrt (2 * A)), by positivity, 4 * R * A ^ 2, by positivity, fun {σ} hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have h2A_le : 2 * A ≤ σ ^ 2 := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ 2 * A)]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * A)]) ((le_max_right _ _).trans hσ)
  have hB_half : A / σ ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero hσ_pos.ne') (by norm_num)]; linarith
  exact (norm_pointCloudScore_sub_secondOrder_of_exp_bound y hσ_pos.ne' x hR
    (abs_trace_centered_exp_le y x hR σ) hB_half).trans_eq (by ring)

private lemma norm_rpow_neg_nat {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ‖σ ^ (-(n : ℝ))‖ = 1 / σ ^ n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hσ.le _), Real.rpow_neg hσ.le,
    Real.rpow_natCast, inv_eq_one_div]

/-- Fixed-`x` asymptotic expansion: `pointCloudScore y σ x - pointCloudScoreApprox y σ x` is
`O(σ ^ (-6 : ℝ))` as `σ → ∞` (Section 4 & Appendix A.6, Eq. 979 / Eq. 1024). -/
theorem pointCloudScore_sub_secondOrder_isBigO
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (fun σ : ℝ ↦ pointCloudScore y σ x - pointCloudScoreApprox y σ x) =O[Filter.atTop]
      (fun σ : ℝ ↦ σ ^ (-6 : ℝ)) := by
  obtain ⟨σ₀, hσ₀_pos, C, _, hbound⟩ := pointCloudScore_sub_secondOrder_bound y x
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop σ₀] with σ hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₀_pos hσ
  have hrpow : ‖σ ^ (-6 : ℝ)‖ = 1 / σ ^ 6 := by
    simpa only [Nat.cast_ofNat] using norm_rpow_neg_nat hσ_pos 6
  rw [hrpow, mul_one_div]; exact hbound hσ

private lemma pointCloudScore_sub_gaussianScore_split
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    pointCloudScore y σ x - gaussianScore (empiricalMean y) (empiricalCov y) σ x =
      (pointCloudScore y σ x - pointCloudScoreApprox y σ x) -
        (1 / (2 * σ ^ 4)) • empiricalThirdMoment y -
        (gaussianScore (empiricalMean y) (empiricalCov y) σ x -
          ((1 / σ ^ 2) • (empiricalMean y - x) -
            (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (empiricalMean y - x))) := by
  have hlin : (empiricalCov y).toEuclideanLin (x - empiricalMean y) =
      -((empiricalCov y).toEuclideanLin (empiricalMean y - x)) := by
    rw [← neg_sub (empiricalMean y) x, map_neg]
  simp only [pointCloudScoreApprox_apply]; rw [hlin]; module

private lemma isBigO_gaussianScore_empiricalCov_sub_secondOrder
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (fun σ : ℝ ↦ gaussianScore (empiricalMean y) (empiricalCov y) σ x -
      ((1 / σ ^ 2) • (empiricalMean y - x) -
        (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (empiricalMean y - x))) =O[Filter.atTop]
      (fun σ : ℝ ↦ σ ^ (-6 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    ‖(empiricalCov y).toEuclideanLin ((empiricalCov y).toEuclideanLin (empiricalMean y - x))‖ ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hrpow : ‖σ ^ (-6 : ℝ)‖ = 1 / σ ^ 6 := by
    simpa only [Nat.cast_ofNat] using norm_rpow_neg_nat hσ 6
  rw [hrpow, mul_comm]
  exact norm_gaussianScore_posSemidef_sub_secondOrder_le
    (empiricalCov_posSemidef y) hσ.ne' (empiricalMean y) x

private lemma isBigO_rpow_neg_six_neg_four :
    (fun σ : ℝ ↦ σ ^ (-6 : ℝ)) =O[Filter.atTop] (fun σ : ℝ ↦ σ ^ (-4 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with σ hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hσ_pos.le _),
    abs_of_nonneg (Real.rpow_nonneg hσ_pos.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hσ (by norm_num)

/-- Fixed-`x` asymptotic equivalence: `pointCloudScore y σ x` agrees with the matching Gaussian
score `gaussianScore (empiricalMean y) (empiricalCov y) σ x` up to `O(σ ^ (-4 : ℝ))` as `σ → ∞`
(Section 4, line 192 & Appendix A.6). -/
theorem pointCloudScore_sub_gaussianScore_isBigO
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (fun σ : ℝ ↦
        pointCloudScore y σ x - gaussianScore (empiricalMean y) (empiricalCov y) σ x) =O[
        Filter.atTop]
      (fun σ : ℝ ↦ σ ^ (-4 : ℝ)) := by
  have h1 := (pointCloudScore_sub_secondOrder_isBigO y x).trans isBigO_rpow_neg_six_neg_four
  have h2 : (fun σ : ℝ ↦ (1 / (2 * σ ^ 4)) • empiricalThirdMoment y) =O[Filter.atTop]
      (fun σ : ℝ ↦ σ ^ (-4 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (‖empiricalThirdMoment y‖ / 2) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hrpow : ‖σ ^ (-4 : ℝ)‖ = 1 / σ ^ 4 := by
      simpa only [Nat.cast_ofNat] using norm_rpow_neg_nat hσ 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * σ ^ 4)), hrpow]
    ring_nf; exact le_rfl
  have h3 := (isBigO_gaussianScore_empiricalCov_sub_secondOrder y x).trans
    isBigO_rpow_neg_six_neg_four
  simp_rw [pointCloudScore_sub_gaussianScore_split]
  exact (h1.sub h2).sub h3

/-- If the empirical third central moment vanishes (`empiricalThirdMoment y = 0`), then
`pointCloudScore y σ x` agrees with `gaussianScore (empiricalMean y) (empiricalCov y) σ x` up to
`O(σ ^ (-6 : ℝ))` for fixed `x`. -/
theorem pointCloudScore_sub_gaussianScore_isBigO_of_thirdMoment_eq_zero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (hγ : empiricalThirdMoment y = 0)
    (x : EuclideanSpace ℝ ι) :
    (fun σ : ℝ ↦
        pointCloudScore y σ x - gaussianScore (empiricalMean y) (empiricalCov y) σ x) =O[
        Filter.atTop]
      (fun σ : ℝ ↦ σ ^ (-6 : ℝ)) := by
  simp_rw [pointCloudScore_sub_gaussianScore_split, hγ, smul_zero, sub_zero]
  exact (pointCloudScore_sub_secondOrder_isBigO y x).sub
    (isBigO_gaussianScore_empiricalCov_sub_secondOrder y x)

/-- Explicit $O(\sigma^{-4})$ equivalence between `pointCloudScore` and `gaussianScore` in the
diffusion scaling regime `‖x - empiricalMean y‖ ≤ C * σ` (Appendix A.6, lines 929–932, 1029–1032).
-/
theorem pointCloudScore_sub_gaussianScore_scaled_bound_of_radius
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {R C : ℝ} (hR : ∀ i, ‖y i - empiricalMean y‖ ≤ R)
    (hC : 0 ≤ C) {σ : ℝ} (hσ : max 1 (max (4 * C * R) (2 * R)) ≤ σ)
    {x : EuclideanSpace ℝ ι} (hx : ‖x - empiricalMean y‖ ≤ C * σ) :
    ‖pointCloudScore y σ x - gaussianScore (empiricalMean y) (empiricalCov y) σ x‖ ≤
      (4 * R * (R ^ 2 / 2 + C * R) ^ 2 + R ^ 3 / 2 + R ^ 4 * C) / σ ^ 4 := by
  have hR_nn : 0 ≤ R := (norm_nonneg (y (Classical.arbitrary κ) - empiricalMean y)).trans (hR _)
  have h1_le_σ : 1 ≤ σ := (le_max_left _ _).trans hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one h1_le_σ
  have h4CR : 4 * C * R ≤ σ := (le_max_left _ _).trans ((le_max_right _ _).trans hσ)
  have h2R : 2 * R ≤ σ := (le_max_right _ _).trans ((le_max_right _ _).trans hσ)
  let B : ℝ := R ^ 2 / (2 * σ ^ 2) + C * R / σ
  have hB_half : B ≤ 1 / 2 := by
    have h1 : R ^ 2 / (2 * σ ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : C * R / σ ≤ 1 / 4 := by rw [div_le_div_iff₀ hσ_pos (by norm_num)]; linarith
    dsimp [B]; linarith
  have hθ_scaled : ∀ j : κ, |-(1 / (2 * σ ^ 2)) * (‖empiricalMean y - y j‖ ^ 2 +
      2 * ⟪x - empiricalMean y, empiricalMean y - y j⟫_ℝ - Matrix.trace (empiricalCov y))| ≤ B :=
    fun j ↦ (abs_trace_centered_exp_le y x hR σ j).trans (by
      have hnum : R ^ 2 / 2 + ‖x - empiricalMean y‖ * R ≤ R ^ 2 / 2 + C * R * σ := by
        linarith [mul_le_mul_of_nonneg_right hx hR_nn]
      refine (div_le_div_of_nonneg_right hnum (sq_nonneg σ)).trans_eq ?_
      dsimp [B]; field_simp [hσ_pos.ne'])
  have hB_le : B ≤ (R ^ 2 / 2 + C * R) / σ := by
    have hR2 : R ^ 2 / (2 * σ ^ 2) ≤ (R ^ 2 / 2) / σ := by
      rw [div_le_div_iff₀ (by positivity) hσ_pos]
      nlinarith [sq_nonneg R, mul_le_mul_of_nonneg_left h1_le_σ (by positivity : 0 ≤ R ^ 2 * σ)]
    dsimp [B]; linarith [add_div (R ^ 2 / 2) (C * R) σ]
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hpc : ‖pointCloudScore y σ x - pointCloudScoreApprox y σ x‖ ≤
      (4 * R * (R ^ 2 / 2 + C * R) ^ 2) / σ ^ 4 :=
    (norm_pointCloudScore_sub_secondOrder_of_exp_bound y hσ_pos.ne' x hR hθ_scaled hB_half).trans
      ((mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hB_le)
        (by positivity)).trans_eq (by ring))
  have hγ_norm : ‖empiricalThirdMoment y‖ ≤ R ^ 3 := by
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [empiricalThirdMoment_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖∑ i : κ, ‖y i - empiricalMean y‖ ^ 2 • (y i - empiricalMean y)‖ ≤
        ∑ _i : κ, R ^ 3 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_succ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i) 3)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hcard_pos.ne', one_mul]
  have hγ_term : ‖(1 / (2 * σ ^ 4)) • empiricalThirdMoment y‖ ≤ (R ^ 3 / 2) / σ ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * σ ^ 4))]
    exact (mul_le_mul_of_nonneg_left hγ_norm (by positivity : 0 ≤ 1 / (2 * σ ^ 4))).trans_eq
      (by ring)
  have htr_le : Matrix.trace (empiricalCov y) ≤ R ^ 2 := trace_empiricalCov_le_sq_of_bound y hR
  have htr_nn : 0 ≤ Matrix.trace (empiricalCov y) := trace_empiricalCov_nonneg y
  have hcov2 : ‖(empiricalCov y).toEuclideanLin
      ((empiricalCov y).toEuclideanLin (empiricalMean y - x))‖ ≤ R ^ 4 * (C * σ) := by
    have h1 := norm_empiricalCov_toEuclideanLin_le y
      ((empiricalCov y).toEuclideanLin (empiricalMean y - x))
    have h2 := norm_empiricalCov_toEuclideanLin_le y (empiricalMean y - x)
    have h3 : Matrix.trace (empiricalCov y) *
        (Matrix.trace (empiricalCov y) * ‖empiricalMean y - x‖) ≤ R ^ 2 * (R ^ 2 * (C * σ)) := by
      rw [norm_sub_rev]
      exact mul_le_mul htr_le (mul_le_mul htr_le hx (norm_nonneg _) (sq_nonneg R))
        (mul_nonneg htr_nn (norm_nonneg _)) (sq_nonneg R)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 htr_nn)).trans (h3.trans_eq (by ring))
  have hg_term : ‖gaussianScore (empiricalMean y) (empiricalCov y) σ x -
      ((1 / σ ^ 2) • (empiricalMean y - x) -
        (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (empiricalMean y - x))‖ ≤
      (R ^ 4 * C) / σ ^ 4 := by
    have hres := norm_gaussianScore_posSemidef_sub_secondOrder_le
      (empiricalCov_posSemidef y) hσ_pos.ne' (empiricalMean y) x
    have h1 : (1 / σ ^ 6) * ‖(empiricalCov y).toEuclideanLin
        ((empiricalCov y).toEuclideanLin (empiricalMean y - x))‖ ≤ (R ^ 4 * C) / σ ^ 5 :=
      (mul_le_mul_of_nonneg_left hcov2 (by positivity)).trans_eq (by field_simp [hσ_pos.ne'])
    have hσ4_le_σ5 : σ ^ 4 ≤ σ ^ 5 := by nlinarith [pow_pos hσ_pos 4]
    exact hres.trans (h1.trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hσ_pos 4) hσ4_le_σ5))
  rw [pointCloudScore_sub_gaussianScore_split]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hpc hγ_term) hg_term).trans_eq (by ring))

/-- In the diffusion scaling regime `‖x - empiricalMean y‖ ≤ C * σ`, `pointCloudScore y σ x`
matches `gaussianScore (empiricalMean y) (empiricalCov y) σ x` to `O(σ ^ (-4))` (Section 4 &
Appendix A.6). -/
theorem pointCloudScore_sub_gaussianScore_scaled_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {C : ℝ} (hC : 0 ≤ C) :
    ∃ σ₀ > 0, ∃ K ≥ 0, ∀ {σ : ℝ} {x : EuclideanSpace ℝ ι},
      σ₀ ≤ σ → ‖x - empiricalMean y‖ ≤ C * σ →
      ‖pointCloudScore y σ x - gaussianScore (empiricalMean y) (empiricalCov y) σ x‖ ≤
        K / σ ^ 4 := by
  let R : ℝ := ‖fun j ↦ y j - empiricalMean y‖
  refine ⟨max 1 (max (4 * C * R) (2 * R)), by positivity,
    4 * R * (R ^ 2 / 2 + C * R) ^ 2 + R ^ 3 / 2 + R ^ 4 * C, by positivity, fun hσ hx ↦ ?_⟩
  exact pointCloudScore_sub_gaussianScore_scaled_bound_of_radius y
    (fun i ↦ norm_le_pi_norm (fun j ↦ y j - empiricalMean y) i) hC hσ hx

/-- Contrast bound for the isotropic score: under `‖x - empiricalMean y‖ ≤ C * σ` (`σ > 0`),
`isotropicScore (empiricalMean y) σ x` differs from `gaussianScore (empiricalMean y)
(empiricalCov y) σ x` at order `O(σ ^ (-3))` (`Matrix.trace (empiricalCov y) * C / σ ^ 3`),
one order looser in `1 / σ` than `pointCloudScore`. -/
theorem isotropicScore_sub_gaussianScore_scaled_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {C : ℝ} {σ : ℝ} (hσ : 0 < σ)
    {x : EuclideanSpace ℝ ι} (hx : ‖x - empiricalMean y‖ ≤ C * σ) :
    ‖isotropicScore (empiricalMean y) σ x -
        gaussianScore (empiricalMean y) (empiricalCov y) σ x‖ ≤
      (Matrix.trace (empiricalCov y) * C) / σ ^ 3 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  set μ := empiricalMean y; set cov := empiricalCov y
  set A : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ) + cov
  have hA_posDef : A.PosDef :=
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ.ne')).add_posSemidef (empiricalCov_posSemidef y)
  have hA_inv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_posDef.det_pos.ne')
  have hmat : (1 / σ ^ 2) • (1 : Matrix ι ι ℝ) - A⁻¹ = (1 / σ ^ 2) • (A⁻¹ * cov) := by
    have h1 : A * ((1 / σ ^ 2) • (1 : Matrix ι ι ℝ)) = 1 + (1 / σ ^ 2) • cov := by
      dsimp [A]; rw [Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul,
        one_div_mul_cancel hσ2, one_smul]
    have h2 := congrArg (fun M ↦ A⁻¹ * M) h1
    rw [← Matrix.mul_assoc, hA_inv_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul] at h2; rw [h2]; abel
  have hdiff : isotropicScore μ σ x - gaussianScore μ cov σ x =
      (1 / σ ^ 2) • A⁻¹.toEuclideanLin (cov.toEuclideanLin (μ - x)) := by
    rw [isotropicScore_apply, gaussianScore_apply]
    have hleft : (1 / σ ^ 2) • (μ - x) - A⁻¹.toEuclideanLin (μ - x) =
        ((1 / σ ^ 2) • (1 : Matrix ι ι ℝ) - A⁻¹).toEuclideanLin (μ - x) := by
      rw [map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.sub_apply,
        LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hleft, hmat, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply]
    congr 1; ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / σ ^ 2)]
  have hinv := norm_gaussianScore_posSemidef_inv_toEuclideanLin_le (empiricalCov_posSemidef y)
    hσ.ne' (cov.toEuclideanLin (μ - x))
  have hcov := norm_empiricalCov_toEuclideanLin_le y (μ - x)
  have htr_nn : 0 ≤ Matrix.trace cov := trace_empiricalCov_nonneg y
  have hnorm_le : ‖μ - x‖ ≤ C * σ := by rw [norm_sub_rev]; exact hx
  have hbound : ‖A⁻¹.toEuclideanLin (cov.toEuclideanLin (μ - x))‖ ≤
      (1 / σ ^ 2) * (Matrix.trace cov * (C * σ)) :=
    hinv.trans (mul_le_mul_of_nonneg_left
      (hcov.trans (mul_le_mul_of_nonneg_left hnorm_le htr_nn)) (by positivity))
  exact (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / σ ^ 2)).trans_eq
    (by field_simp [hσ.ne'])

end HighNoiseAsymptotics

end Papers.arxiv_2311_10892

end
