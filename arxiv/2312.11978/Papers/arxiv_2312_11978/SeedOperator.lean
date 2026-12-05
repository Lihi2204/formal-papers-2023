module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.DynamicalFrameEquivalence

/-!
# Carleson Frames: Diagonal Operator and Seed Vector API

Supporting operator-theoretic and `ℓ²`-summability lemmas for `carlesonDiagCLM`,
`carlesonSeedVector`, and `diagMultiplierCLE` (`main.tex:688-695, 750-758`), culminating in
`isHilbertFrame_pow_carlesonSeedVector_unit_of_isUniformlySeparatedSeq`.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp

/-! ### 1. Basis Diagonal Operators and Iterates -/

section BasisOperators

/-- Two bounded linear operators on `H` agree whenever they agree on every vector of a
`HilbertBasis ℕ+ ℂ H`. -/
theorem clm_eq_of_apply_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {T₁ T₂ : H →L[ℂ] H}
    (h : ∀ k : ℕ+, T₁ (e k) = T₂ (e k)) : T₁ = T₂ := by
  ext x
  have h₁ : HasSum (fun k : ℕ+ ↦ e.repr x k • T₁ (e k)) (T₁ x) := by
    simpa only [map_smul] using T₁.hasSum (e.hasSum_repr x)
  have h₂ : HasSum (fun k : ℕ+ ↦ e.repr x k • T₂ (e k)) (T₂ x) := by
    simpa only [map_smul] using T₂.hasSum (e.hasSum_repr x)
  simp_rw [h] at h₁
  exact h₁.unique h₂

/-- Iteration of a bounded linear operator diagonalized by a `HilbertBasis ℕ+ ℂ H` scales each
basis vector by `Λ k ^ m`. -/
theorem pow_apply_basis_of_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (m : ℕ) (k : ℕ+) :
    (T ^ m) (e k) = (Λ k ^ m) • e k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT k, smul_smul, pow_succ', mul_comm]

/-- Coordinate formula in `e.repr` for iterates `(T ^ m) x` when `T (e k) = Λ k • e k`. -/
theorem repr_pow_apply_of_basis_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (m : ℕ) (x : H) (k : ℕ+) :
    e.repr ((T ^ m) x) k = Λ k ^ m * e.repr x k := by
  rw [HilbertBasis.repr_apply_apply]
  have hsum : HasSum (fun j : ℕ+ ↦ e.repr x j • (T ^ m) (e j)) ((T ^ m) x) := by
    simpa only [map_smul] using (T ^ m).hasSum (e.hasSum_repr x)
  have hinner := (innerSL ℂ (e k)).hasSum hsum
  have hterm : (fun j : ℕ+ ↦ innerSL ℂ (e k) (e.repr x j • (T ^ m) (e j))) =
      fun j : ℕ+ ↦ if j = k then Λ k ^ m * e.repr x k else 0 := by
    funext j
    rw [innerSL_apply_apply, pow_apply_basis_of_eigen e hT m j, inner_smul_right,
      inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k j]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk, Ne.symm hjk]
  rw [hterm] at hinner
  exact hinner.unique (hasSum_ite_eq k (Λ k ^ m * e.repr x k))

/-- Parseval `HasSum` identity for `e.repr x` in `ℓ²(ℕ+, ℂ)`. -/
theorem hasSum_norm_sq_repr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) (x : H) :
    HasSum (fun k : ℕ+ ↦ ‖e.repr x k‖ ^ 2) (‖x‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (e.repr x)
  rw [h2, e.repr.norm_map x] at hn
  simpa only [Real.rpow_two] using hn

/-- Parseval `tsum` norm-squared identity for `e.repr x`. -/
theorem norm_sq_eq_tsum_repr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) (x : H) :
    ‖x‖ ^ 2 = ∑' k : ℕ+, ‖e.repr x k‖ ^ 2 :=
  (hasSum_norm_sq_repr e x).tsum_eq.symm

/-- Any bounded linear operator `T` with `T (e k) = Λ k • e k` equals `carlesonDiagCLM e hΛ`. -/
theorem eq_carlesonDiagCLM_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ}
    (hΛ : ∀ k : ℕ+, Λ k ∈ Metric.ball (0 : ℂ) 1) {T : H →L[ℂ] H}
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) :
    T = carlesonDiagCLM e hΛ :=
  clm_eq_of_apply_basis e fun k ↦ by rw [hT k, carlesonDiagCLM_apply_basis]

/-- Surjectivity of all operator powers `T ^ m` when `T (e k) = Λ k • e k` and eigenvalues are
uniformly bounded away from zero (`0 < c ≤ ‖Λ k‖`). -/
theorem surjective_pow_of_basis_eigen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (hc : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ+, c ≤ ‖Λ k‖)
    (m : ℕ) : Function.Surjective (T ^ m) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hc
  have hinv_bd : ∀ k : ℕ+, ‖(Λ k ^ m)⁻¹‖ ≤ (c ^ m)⁻¹ := fun k ↦ by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos hc_pos m) (pow_le_pow_left₀ hc_pos.le (hc_le k) m)
  let S : H →L[ℂ] H := InnerProductSpace.basisDiagonalCLM e (memℓp_infty_of_bound hinv_bd)
  have hcomp : (T ^ m).comp S = ContinuousLinearMap.id ℂ H := by
    refine clm_eq_of_apply_basis e fun k ↦ ?_
    have hΛk_ne : Λ k ≠ 0 := norm_ne_zero_iff.mp (hc_pos.trans_le (hc_le k)).ne'
    have hpow_ne : Λ k ^ m ≠ 0 := pow_ne_zero m hΛk_ne
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    dsimp only [S]
    rw [InnerProductSpace.basisDiagonalCLM_apply_basis, map_smul,
      pow_apply_basis_of_eigen e hT m k, smul_smul, inv_mul_cancel₀ hpow_ne, one_smul]
  intro y
  refine ⟨S y, ?_⟩
  exact DFunLike.congr_fun hcomp y

end BasisOperators

/-! ### 2. Seed Vector Summability and Multiplier Equivalence API -/

section SeedAndMultiplier

private lemma memℓp_two_carlesonSeedCoeff_of_memℓp {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : Memℓp m ∞) :
    Memℓp (fun k : ℕ+ ↦ m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hΛ_nat : Complex.IsUniformlySeparatedSeq (fun n : ℕ ↦ Λ n.succPNat) :=
    hΛ.comp_injective Equiv.pnatEquivNat.symm.injective
  have hℓ2_nat : Memℓp (fun n : ℕ ↦ √(1 - ‖Λ n.succPNat‖ ^ 2)) 2 :=
    TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hΛ_nat
  have hsum_nat : Summable (fun n : ℕ ↦ ‖√(1 - ‖Λ n.succPNat‖ ^ 2)‖ ^ 2) := by
    simpa only [h2, Real.rpow_two] using hℓ2_nat.summable (by rw [h2]; positivity)
  have hsum_pnat : Summable (fun k : ℕ+ ↦ ‖√(1 - ‖Λ k‖ ^ 2)‖ ^ 2) := by
    rw [← Equiv.summable_iff Equiv.pnatEquivNat.symm]
    exact hsum_nat
  obtain ⟨C, hC⟩ := hm.bddAbove
  have hC0 : 0 ≤ C := (norm_nonneg (m 1)).trans (hC ⟨1, rfl⟩)
  refine memℓp_gen ?_
  rw [h2]
  simp only [Real.rpow_two]
  refine (hsum_pnat.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hmk : ‖m k‖ ≤ C := hC ⟨k, rfl⟩
  rw [norm_mul, Complex.norm_real, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hmk 2) (sq_nonneg _)

private lemma memℓp_two_carlesonSeedCoeff {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    Memℓp (fun k : ℕ+ ↦ m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) 2 :=
  let ⟨_, hC₂⟩ := hm
  memℓp_two_carlesonSeedCoeff_of_memℓp hΛ (memℓp_infty_of_bound hC₂)

private lemma repr_symm_pnat_single_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) (k : ℕ+) (c : ℂ) :
    e.repr.symm (lp.single 2 k c) = c • e k := by
  apply e.repr.injective
  refine lp.ext (funext fun j ↦ ?_)
  simp only [e.repr.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    e.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hjk : j = k <;> simp [hjk]

private lemma hasSum_seed_of_memℓp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {c : ℕ+ → ℂ} (hc : Memℓp c 2) :
    HasSum (fun k : ℕ+ ↦ c k • e k) (e.repr.symm ⟨c, hc⟩) :=
  (e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ⟨c, hc⟩)).congr_fun
    fun k ↦ (repr_symm_pnat_single_smul e k (c k)).symm

/-- Unconditional `HasSum` expansion of `carlesonSeedVector e Λ m` when `Λ` is uniformly
separated and `m ∈ ℓ^∞(ℕ+, ℂ)`. -/
theorem hasSum_carlesonSeedVector_of_memℓp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : Memℓp m ∞) :
    HasSum (fun k : ℕ+ ↦ (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k) (carlesonSeedVector e Λ m) := by
  have hh := hasSum_seed_of_memℓp e (memℓp_two_carlesonSeedCoeff_of_memℓp hΛ hm)
  rwa [carlesonSeedVector_def, hh.tsum_eq]

/-- Unconditional `HasSum` expansion of `carlesonSeedVector e Λ m` when `Λ` is uniformly
separated and `m` is bounded. -/
theorem hasSum_carlesonSeedVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    HasSum (fun k : ℕ+ ↦ (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k) (carlesonSeedVector e Λ m) :=
  let ⟨_, hC₂⟩ := hm
  hasSum_carlesonSeedVector_of_memℓp e hΛ (memℓp_infty_of_bound hC₂)

/-- Summability of the series defining `carlesonSeedVector e Λ m` when `Λ` is uniformly separated
and `m ∈ ℓ^∞(ℕ+, ℂ)`. -/
theorem summable_carlesonSeedVector_of_memℓp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : Memℓp m ∞) :
    Summable (fun k : ℕ+ ↦ (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k) :=
  (hasSum_carlesonSeedVector_of_memℓp e hΛ hm).summable

/-- Summability of the series defining `carlesonSeedVector e Λ m` when `Λ` is uniformly separated
and `m` is bounded. -/
theorem summable_carlesonSeedVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    Summable (fun k : ℕ+ ↦ (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k) :=
  (hasSum_carlesonSeedVector e hΛ hm).summable

/-- Coordinate formula in `e.repr` for `carlesonSeedVector e Λ m`. -/
theorem repr_carlesonSeedVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (k : ℕ+) :
    e.repr (carlesonSeedVector e Λ m) k = m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ) := by
  have hh := hasSum_seed_of_memℓp e (memℓp_two_carlesonSeedCoeff hΛ hm)
  have hvec : carlesonSeedVector e Λ m =
      e.repr.symm ⟨_, memℓp_two_carlesonSeedCoeff hΛ hm⟩ := by
    rw [carlesonSeedVector_def, hh.tsum_eq]
  rw [hvec, e.repr.apply_symm_apply]

/-- Unconditional `HasSum` expansion for `(T ^ n) (carlesonSeedVector e Λ m)`. -/
theorem hasSum_pow_carlesonSeedVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (n : ℕ) :
    HasSum (fun k : ℕ+ ↦ (Λ k ^ n * (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ))) • e k)
      ((T ^ n) (carlesonSeedVector e Λ m)) := by
  refine ((T ^ n).hasSum (hasSum_carlesonSeedVector e hΛ hm)).congr_fun fun k ↦ ?_
  rw [map_smul, pow_apply_basis_of_eigen e hT n k, smul_smul, mul_comm]

/-- Series representation for `(T ^ n) (carlesonSeedVector e Λ m)`. -/
theorem pow_carlesonSeedVector_eq_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (n : ℕ) :
    (T ^ n) (carlesonSeedVector e Λ m) =
      ∑' k : ℕ+, (Λ k ^ n * (m k * (√(1 - ‖Λ k‖ ^ 2) : ℂ))) • e k :=
  (hasSum_pow_carlesonSeedVector e hΛ hm hT n).tsum_eq.symm

/-- `HasSum` formula for `‖carlesonSeedVector e Λ m‖ ^ 2`. -/
theorem hasSum_norm_sq_carlesonSeedVector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    HasSum (fun k : ℕ+ ↦ ‖m k‖ ^ 2 * (1 - ‖Λ k‖ ^ 2))
      (‖carlesonSeedVector e Λ m‖ ^ 2) := by
  refine (hasSum_norm_sq_repr e (carlesonSeedVector e Λ m)).congr_fun fun k ↦ ?_
  have hball : ‖Λ k‖ < 1 := mem_ball_zero_iff.mp ((Complex.isUniformlySeparatedSeq_iff.mp hΛ).1 k)
  rw [repr_carlesonSeedVector e hΛ hm k, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith [norm_nonneg (Λ k)])]

/-- Exact `tsum` formula for `‖carlesonSeedVector e Λ m‖ ^ 2`. -/
theorem norm_carlesonSeedVector_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hm : ∃ C₂ : ℝ, ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    ‖carlesonSeedVector e Λ m‖ ^ 2 = ∑' k : ℕ+, ‖m k‖ ^ 2 * (1 - ‖Λ k‖ ^ 2) :=
  (hasSum_norm_sq_carlesonSeedVector e hΛ hm).tsum_eq.symm

/-- Coordinate action of `diagMultiplierCLE` in `e.repr`. -/
@[simp]
theorem repr_diagMultiplierCLE_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (x : H) (k : ℕ+) :
    e.repr (diagMultiplierCLE e hC₁ hlo hhi x) k = m k * e.repr x k := by
  rw [diagMultiplierCLE_def, InnerProductSpace.repr_basisDiagonalCLM_apply]

/-- Action of `diagMultiplierCLE` on basis vectors `e k`. -/
@[simp]
theorem diagMultiplierCLE_apply_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) (k : ℕ+) :
    diagMultiplierCLE e hC₁ hlo hhi (e k) = m k • e k := by
  rw [diagMultiplierCLE_def, InnerProductSpace.basisDiagonalCLM_apply_basis]

/-- Action of `(diagMultiplierCLE ...).symm` on basis vectors `e k`. -/
@[simp]
theorem diagMultiplierCLE_symm_apply_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) (k : ℕ+) :
    (diagMultiplierCLE e hC₁ hlo hhi).symm (e k) = (m k)⁻¹ • e k := by
  apply (diagMultiplierCLE e hC₁ hlo hhi).injective
  have hm_ne : m k ≠ 0 := norm_ne_zero_iff.mp (hC₁.trans_le (hlo k)).ne'
  rw [(diagMultiplierCLE e hC₁ hlo hhi).apply_symm_apply, map_smul,
    diagMultiplierCLE_apply_basis, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- Coordinate action of `(diagMultiplierCLE ...).symm` in `e.repr`. -/
@[simp]
theorem repr_diagMultiplierCLE_symm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (x : H) (k : ℕ+) :
    e.repr ((diagMultiplierCLE e hC₁ hlo hhi).symm x) k = (m k)⁻¹ * e.repr x k := by
  have hm_ne : m k ≠ 0 := norm_ne_zero_iff.mp (hC₁.trans_le (hlo k)).ne'
  have h :=
    repr_diagMultiplierCLE_apply e hC₁ hlo hhi ((diagMultiplierCLE e hC₁ hlo hhi).symm x) k
  rw [(diagMultiplierCLE e hC₁ hlo hhi).apply_symm_apply] at h
  calc e.repr ((diagMultiplierCLE e hC₁ hlo hhi).symm x) k
      = (m k)⁻¹ * (m k * e.repr ((diagMultiplierCLE e hC₁ hlo hhi).symm x) k) := by
          rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    _ = (m k)⁻¹ * e.repr x k := by rw [← h]

/-- `diagMultiplierCLE` maps `carlesonSeedVector e Λ g` to `carlesonSeedVector e Λ (m * g)`. -/
theorem diagMultiplierCLE_carlesonSeedVector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m g : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hC₁ : 0 < C₁)
    (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    (hg : ∃ C : ℝ, ∀ k : ℕ+, ‖g k‖ ≤ C) :
    diagMultiplierCLE e hC₁ hlo hhi (carlesonSeedVector e Λ g) =
      carlesonSeedVector e Λ (fun k ↦ m k * g k) := by
  obtain ⟨Cg, hCg⟩ := hg
  have hmg : ∃ C : ℝ, ∀ k : ℕ+, ‖m k * g k‖ ≤ C := ⟨max C₂ 0 * max Cg 0, fun k ↦ by
    rw [norm_mul]
    exact mul_le_mul ((hhi k).trans (le_max_left _ _)) ((hCg k).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩
  have hsum : HasSum (fun k : ℕ+ ↦ ((m k * g k) * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k)
      (diagMultiplierCLE e hC₁ hlo hhi (carlesonSeedVector e Λ g)) := by
    refine ((diagMultiplierCLE e hC₁ hlo hhi).toContinuousLinearMap.hasSum
      (hasSum_carlesonSeedVector e hΛ ⟨Cg, hCg⟩)).congr_fun fun k ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, map_smul, diagMultiplierCLE_apply_basis, smul_smul,
      mul_assoc, mul_comm (g k * _), ← mul_assoc]
  exact hsum.unique (hasSum_carlesonSeedVector e hΛ hmg)

/-- `diagMultiplierCLE` sends the unit-multiplier seed vector `carlesonSeedVector e Λ (fun _ ↦ 1)`
to `carlesonSeedVector e Λ m`. -/
theorem diagMultiplierCLE_carlesonSeedVector_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hC₁ : 0 < C₁)
    (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂) :
    diagMultiplierCLE e hC₁ hlo hhi (carlesonSeedVector e Λ (fun _ ↦ 1)) =
      carlesonSeedVector e Λ m := by
  simpa only [mul_one] using
    diagMultiplierCLE_carlesonSeedVector (g := fun _ ↦ 1) e hΛ hC₁ hlo hhi
      ⟨1, fun _ ↦ by simp⟩

/-- `diagMultiplierCLE` commutes with any bounded operator `T` diagonalized by `e`. -/
theorem diagMultiplierCLE_comm_of_basis_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (x : H) :
    T (diagMultiplierCLE e hC₁ hlo hhi x) = diagMultiplierCLE e hC₁ hlo hhi (T x) := by
  have hcomp : T.comp (diagMultiplierCLE e hC₁ hlo hhi : H →L[ℂ] H) =
      (diagMultiplierCLE e hC₁ hlo hhi : H →L[ℂ] H).comp T := by
    refine clm_eq_of_apply_basis e fun k ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      diagMultiplierCLE_apply_basis, map_smul, hT k, smul_smul, mul_comm]
  exact DFunLike.congr_fun hcomp x

/-- All powers `T ^ n` commute with `diagMultiplierCLE` when `T` is diagonalized by `e`. -/
theorem pow_diagMultiplierCLE_comm_of_basis_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ+ ℂ H) {Λ m : ℕ+ → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hlo : ∀ k : ℕ+, C₁ ≤ ‖m k‖) (hhi : ∀ k : ℕ+, ‖m k‖ ≤ C₂)
    {T : H →L[ℂ] H} (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) (n : ℕ) (x : H) :
    (T ^ n) (diagMultiplierCLE e hC₁ hlo hhi x) = diagMultiplierCLE e hC₁ hlo hhi ((T ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      diagMultiplierCLE_comm_of_basis_eigen e hC₁ hlo hhi hT, ← mul_apply_eq_comp, ← pow_succ']

/-- For any uniformly separated sequence `Λ : ℕ+ → ℂ` and `T` satisfying `T (e k) = Λ k • e k`,
the orbit of the unit-multiplier seed vector `carlesonSeedVector e Λ (fun _ ↦ 1)` forms a Hilbert
frame for `H`. -/
theorem isHilbertFrame_pow_carlesonSeedVector_unit_of_isUniformlySeparatedSeq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ+ ℂ H) {Λ : ℕ+ → ℂ} {T : H →L[ℂ] H}
    (hΛ : Complex.IsUniformlySeparatedSeq Λ) (hT : ∀ k : ℕ+, T (e k) = Λ k • e k) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun k : ℕ ↦ (T ^ k) (carlesonSeedVector e Λ (fun _ ↦ 1))) A B := by
  let eNat : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (e.orthonormal.comp _ Equiv.pnatEquivNat.symm.injective) (by
      rw [Set.range_comp, Equiv.pnatEquivNat.symm.surjective.range_eq, Set.image_univ]
      exact e.dense_span.ge)
  have heNat : ∀ n : ℕ, eNat n = e n.succPNat := fun n ↦ by
    dsimp [eNat]
    rw [HilbertBasis.coe_mk]
    rfl
  let α : ℕ → ℂ := fun n ↦ Λ n.succPNat
  have hα_sep : Complex.IsUniformlySeparatedSeq α :=
    hΛ.comp_injective Equiv.pnatEquivNat.symm.injective
  have hα_ball : ∀ n : ℕ, α n ∈ Metric.ball (0 : ℂ) 1 :=
    (Complex.isUniformlySeparatedSeq_iff.mp hα_sep).1
  have hℓ2 : Memℓp (fun n : ℕ ↦ √(1 - ‖α n‖ ^ 2)) 2 :=
    TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hα_sep
  have hT_nat : ∀ n : ℕ, T (eNat n) = α n • eNat n := fun n ↦ by
    rw [heNat n, hT n.succPNat]
  have hframe :=
    (InnerProductSpace.exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq
      eNat hα_ball hℓ2 hT_nat).mpr hα_sep
  have hseed : (∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • eNat k) =
      carlesonSeedVector e Λ (fun _ ↦ 1) := by
    rw [carlesonSeedVector_def]
    have heq : (fun k : ℕ ↦ (√(1 - ‖α k‖ ^ 2) : ℂ) • eNat k) =
        fun k : ℕ ↦ ((1 : ℂ) * (√(1 - ‖Λ (Equiv.pnatEquivNat.symm k)‖ ^ 2) : ℂ)) •
          e (Equiv.pnatEquivNat.symm k) := by
      ext k
      simp [α, heNat k]
    rw [heq]
    exact Equiv.tsum_eq Equiv.pnatEquivNat.symm
      (fun k : ℕ+ ↦ ((1 : ℂ) * (√(1 - ‖Λ k‖ ^ 2) : ℂ)) • e k)
  simpa only [hseed] using hframe

end SeedAndMultiplier

end Papers.arxiv_2312_11978
