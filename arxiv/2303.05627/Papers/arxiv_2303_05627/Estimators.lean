module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_05627.Defs

/-!
# Multivariate Copula Wavelet Estimators and Empirical Coefficient Decompositions

This module defines the coordinate marginal empirical CDFs, the rank-based and known-margin linear
wavelet copula density estimators (`hatEstimatorZ`, `tildeEstimatorZ`, `hatEstimatorFin`,
`tildeEstimatorFin`, `hatEstimatorLit`), empirical wavelet scaling coefficients (`tildeAlpha`,
`hatAlpha`), series expansions on the closed unit cube, the exact algebraic decomposition
`hatEstimatorZ - c = estRn + estDn + estBn`, and the normalization sequence `rateSeq`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2303_05627

/-! ### 3. Marginal Empirical CDFs, Estimators, and Decomposition -/

/-- The `m`-th coordinate marginal empirical CDF `F_{mn}(t)` of sample `(X_0, ..., X_{n-1})`. -/
def marginalEmpCdf {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) : ℝ :=
  if hn : 0 < n then let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ X i m) t
  else 0

/-- Definitional unfolding of `marginalEmpCdf`. -/
theorem marginalEmpCdf_def {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) :
    marginalEmpCdf n X m = fun t ↦ if hn : 0 < n then
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ X i m) t else 0 := (rfl)

/-- Pointwise evaluation of `marginalEmpCdf` as a normalized indicator sum. -/
@[simp] theorem marginalEmpCdf_apply {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) :
    marginalEmpCdf n X m t =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i m) := by
  by_cases hn : 0 < n
  · have h : marginalEmpCdf n X m t = let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ X i m) t := by
      rw [marginalEmpCdf_def]; dsimp only; split_ifs; rfl
    rw [h]; let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin]
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    have h : marginalEmpCdf 0 X m t = 0 := by
      rw [marginalEmpCdf_def]; exact dite_eq_right_iff.mpr fun hlt ↦ (Nat.not_lt_zero 0 hlt).elim
    simp [h]

/-- Exact identification of `marginalEmpCdf` with `empiricalCdfOfFintype` when `[NeZero n]`. -/
theorem marginalEmpCdf_eq_empiricalCdfOfFintype {d : ℕ} (n : ℕ) [NeZero n]
    (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) : marginalEmpCdf n X m t =
      ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ X i m) t := by
  simp only [marginalEmpCdf_apply, ProbabilityTheory.empiricalCdfOfFintype_apply,
    Fintype.card_fin]

/-- `marginalEmpCdf` is always nonnegative. -/
theorem marginalEmpCdf_nonneg {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) :
    0 ≤ marginalEmpCdf n X m t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  let _ : NeZero n := ⟨hn.ne'⟩; rw [marginalEmpCdf_eq_empiricalCdfOfFintype]
  exact ProbabilityTheory.empiricalCdfOfFintype_nonneg _ t

/-- `marginalEmpCdf` is always bounded above by `1`. -/
theorem marginalEmpCdf_le_one {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) :
    marginalEmpCdf n X m t ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  let _ : NeZero n := ⟨hn.ne'⟩; rw [marginalEmpCdf_eq_empiricalCdfOfFintype]
  exact ProbabilityTheory.empiricalCdfOfFintype_le_one _ t

/-- Unnormalized empirical indicator sum `∑_{i=0}^{n-1} 1_{X_{i,m} ≤ t}`. -/
def marginalEmpSumLit {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i m)

/-- Definitional unfolding of `marginalEmpSumLit`. -/
theorem marginalEmpSumLit_def {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) :
    marginalEmpSumLit n X m = fun t ↦
      ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i m) := (rfl)

/-- Pointwise evaluation of `marginalEmpSumLit`. -/
@[simp] theorem marginalEmpSumLit_apply {d : ℕ} (n : ℕ) (X : ℕ → Fin d → ℝ) (m : Fin d) (t : ℝ) :
    marginalEmpSumLit n X m t = ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i m) := (rfl)

/-- Rank-based linear wavelet copula density estimator using the `ℤ`-sum kernel. -/
def hatEstimatorZ (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    tensorKernelZRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u

/-- Definitional unfolding of `hatEstimatorZ`. -/
theorem hatEstimatorZ_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) :
    hatEstimatorZ d φ j n X = fun u ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelZRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u := (rfl)

/-- Pointwise evaluation of `hatEstimatorZ`. -/
theorem hatEstimatorZ_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :
    hatEstimatorZ d φ j n X u = ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelZRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u := (rfl)

/-- Auxiliary known-margin linear wavelet estimator using the `ℤ`-sum kernel. -/
def tildeEstimatorZ (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelZRescaled d φ j (fun m ↦ F m (X i m)) u

/-- Definitional unfolding of `tildeEstimatorZ`. -/
theorem tildeEstimatorZ_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) : tildeEstimatorZ d φ j n F X = fun u ↦
      ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelZRescaled d φ j (fun m ↦ F m (X i m)) u := (rfl)

/-- Pointwise evaluation of `tildeEstimatorZ`. -/
theorem tildeEstimatorZ_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : tildeEstimatorZ d φ j n F X u =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelZRescaled d φ j (fun m ↦ F m (X i m)) u := (rfl)

/-- Rank-based linear wavelet estimator using the truncated finite-sum kernel. -/
def hatEstimatorFin (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u

/-- Definitional unfolding of `hatEstimatorFin`. -/
theorem hatEstimatorFin_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) :
    hatEstimatorFin d φ j n X = fun u ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u := (rfl)

/-- Pointwise evaluation of `hatEstimatorFin`. -/
theorem hatEstimatorFin_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :
    hatEstimatorFin d φ j n X u = ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpCdf n X m (X i m)) u := (rfl)

/-- Auxiliary known-margin linear wavelet estimator using the truncated finite-sum kernel. -/
def tildeEstimatorFin (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelFinRescaled d φ j (fun m ↦ F m (X i m)) u

/-- Definitional unfolding of `tildeEstimatorFin`. -/
theorem tildeEstimatorFin_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) : tildeEstimatorFin d φ j n F X = fun u ↦
      ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelFinRescaled d φ j (fun m ↦ F m (X i m)) u := (rfl)

/-- Pointwise evaluation of `tildeEstimatorFin`. -/
theorem tildeEstimatorFin_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : tildeEstimatorFin d φ j n F X u =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelFinRescaled d φ j (fun m ↦ F m (X i m)) u := (rfl)

/-- Literal finite-sum estimator using unnormalized `marginalEmpSumLit` pseudo-observations. -/
def hatEstimatorLit (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpSumLit n X m (X i m)) u

/-- Definitional unfolding of `hatEstimatorLit`. -/
theorem hatEstimatorLit_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) :
    hatEstimatorLit d φ j n X = fun u ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpSumLit n X m (X i m)) u := (rfl)

/-- Pointwise evaluation of `hatEstimatorLit`. -/
theorem hatEstimatorLit_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :
    hatEstimatorLit d φ j n X u = ((n : ℝ)⁻¹) * ∑ i : Fin n,
      tensorKernelFinRescaled d φ j (fun m ↦ marginalEmpSumLit n X m (X i m)) u := (rfl)

/-- Empirical wavelet scaling coefficient `α̃_{j,k}` for known marginal CDFs `F`. -/
def tildeAlpha (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Fin d → ℝ)
    (k : Fin d → ℤ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (fun m ↦ F m (X i m))

/-- Definitional unfolding of `tildeAlpha`. -/
theorem tildeAlpha_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) : tildeAlpha d φ j n F X = fun k ↦
      ((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (fun m ↦ F m (X i m)) := (rfl)

/-- Pointwise evaluation of `tildeAlpha`. -/
theorem tildeAlpha_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Fin d → ℝ) (k : Fin d → ℤ) : tildeAlpha d φ j n F X k =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (fun m ↦ F m (X i m)) := (rfl)

/-- Rank-based empirical wavelet scaling coefficient `α̂_{j,k}`. -/
def hatAlpha (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (fun m ↦ marginalEmpCdf n X m (X i m))

/-- Definitional unfolding of `hatAlpha`. -/
theorem hatAlpha_def (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) : hatAlpha d φ j n X =
    fun k ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n,
      phiTensorScaled d φ j k (fun m ↦ marginalEmpCdf n X m (X i m)) := (rfl)

/-- Pointwise evaluation of `hatAlpha`. -/
theorem hatAlpha_apply (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (X : ℕ → Fin d → ℝ) (k : Fin d → ℤ) :
    hatAlpha d φ j n X k = ((n : ℝ)⁻¹) * ∑ i : Fin n,
      phiTensorScaled d φ j k (fun m ↦ marginalEmpCdf n X m (X i m)) := (rfl)

/-- Factorization `2^j φ(2^j x - l) φ(2^j y - l) = φ_{j,l}(x) φ_{j,l}(y)`. -/
theorem rescaled_prod_eq_phiScaled (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) (l : ℤ) :
    (2 : ℝ) ^ j * (φ ((2 : ℝ) ^ j * x - (l : ℝ)) * φ ((2 : ℝ) ^ j * y - (l : ℝ))) =
      phiScaled φ j l x * phiScaled φ j l y := by
  rw [phiScaled_apply, phiScaled_apply, show (2 : ℝ) ^ j * (φ ((2 : ℝ) ^ j * x - (l : ℝ)) *
      φ ((2 : ℝ) ^ j * y - (l : ℝ))) = (Real.sqrt ((2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ j)) *
        (φ ((2 : ℝ) ^ j * x - (l : ℝ)) * φ ((2 : ℝ) ^ j * y - (l : ℝ))) by
      rw [Real.mul_self_sqrt (by positivity)]]
  ring

/-- Expansion of `waveletKernelZRescaled φ j x y` as a finite sum over `S` containing the
active integer translates for `2^j y`. -/
theorem waveletKernelZRescaled_eq_sum_phiScaled {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (j : ℕ) (x y : ℝ)
    {S : Finset ℤ} (hS : Finset.Icc (⌈(2 : ℝ) ^ j * y⌉ - (B : ℤ)) ⌊(2 : ℝ) ^ j * y⌋ ⊆ S) :
    waveletKernelZRescaled φ j x y = ∑ l ∈ S, phiScaled φ j l x * phiScaled φ j l y := by
  rw [waveletKernelZRescaled_apply, waveletKernelZ_eq_sum_Icc hsupp,
    Finset.sum_subset hS fun l _ hl ↦ by simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ rescaled_prod_eq_phiScaled φ j x y l

/-- Containment of the active integer translate window `[⌈2^j y⌉ - B, ⌊2^j y⌋]` inside
`[-B, 2^j]` whenever `y ∈ [0, 1]`. -/
theorem Icc_rescaled_subset_of_mem_Icc {B : ℕ} (j : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Finset.Icc (⌈(2 : ℝ) ^ j * y⌉ - (B : ℤ)) ⌊(2 : ℝ) ^ j * y⌋ ⊆
      Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j) := by
  intro l hl; rw [Finset.mem_Icc] at hl ⊢
  have hceil : 0 ≤ ⌈(2 : ℝ) ^ j * y⌉ := Int.ceil_nonneg (mul_nonneg (by positivity) hy0)
  have h1 : (2 : ℝ) ^ j * y ≤ (((2 : ℤ) ^ j : ℤ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
  exact ⟨by omega,
    hl.2.trans (Int.floor_le_iff.mpr (by exact_mod_cast lt_of_le_of_lt h1 (lt_add_one _)))⟩

/-- Tensor-product expansion of `tensorKernelZRescaled` in terms of `phiTensorScaled` over any
product box `Fintype.piFinset S` covering the active coordinate translates. -/
theorem tensorKernelZRescaled_eq_sum_phiTensorScaled {d : ℕ} {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (j : ℕ)
    (S : Fin d → Finset ℤ) (x y : Fin d → ℝ)
    (hS : ∀ m, Finset.Icc (⌈(2 : ℝ) ^ j * y m⌉ - (B : ℤ)) ⌊(2 : ℝ) ^ j * y m⌋ ⊆ S m) :
    tensorKernelZRescaled d φ j x y =
      ∑ k ∈ Fintype.piFinset S, phiTensorScaled d φ j k x * phiTensorScaled d φ j k y := by
  rw [tensorKernelZRescaled_apply, show (∏ m : Fin d, waveletKernelZRescaled φ j (x m) (y m)) =
      ∏ m : Fin d, ∑ l ∈ S m, phiScaled φ j l (x m) * phiScaled φ j l (y m) from
    Finset.prod_congr rfl fun m _ ↦ waveletKernelZRescaled_eq_sum_phiScaled hsupp j _ _ (hS m),
    Finset.prod_univ_sum S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phiTensorScaled_eq_prod, phiTensorScaled_eq_prod, Finset.prod_mul_distrib]

private lemma sum_avg_kernel_eq_sum_alpha {d n j : ℕ} (φ : ℝ → ℝ) (S : Fin d → Finset ℤ)
    (Kfn : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin d → ℝ) (u : Fin d → ℝ)
    (hK : ∀ i : Fin n, Kfn (Y i) u =
      ∑ k ∈ Fintype.piFinset S, phiTensorScaled d φ j k (Y i) * phiTensorScaled d φ j k u) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, Kfn (Y i) u = ∑ k ∈ Fintype.piFinset S,
      (((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (Y i)) * phiTensorScaled d φ j k u := by
  rw [Finset.sum_congr rfl fun i _ ↦ hK i, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_mul]; ring

/-- Average of `tensorKernelZRescaled d φ j (Y i) u` rewritten as a finite linear combination of
`phiTensorScaled d φ j k u` over `[-B, 2^j]^d` for `u ∈ [0, 1]ᵈ`. -/
theorem avg_tensorKernelZRescaled_eq_sum_alpha {d n : ℕ} {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (j : ℕ) (Y : Fin n → Fin d → ℝ)
    {u : Fin d → ℝ} (hu : u ∈ unitClosedCube d) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, tensorKernelZRescaled d φ j (Y i) u =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j)),
        (((n : ℝ)⁻¹) * ∑ i : Fin n, phiTensorScaled d φ j k (Y i)) * phiTensorScaled d φ j k u :=
  sum_avg_kernel_eq_sum_alpha φ _ _ _ u fun _ ↦
    tensorKernelZRescaled_eq_sum_phiTensorScaled hsupp j _ _ u fun m ↦
      Icc_rescaled_subset_of_mem_Icc j (mem_unitClosedCube.mp hu m).1
        (mem_unitClosedCube.mp hu m).2

/-- Series expansion of `tildeEstimatorZ` in terms of `tildeAlpha` and `phiTensorScaled` on
`[0, 1]ᵈ`. -/
theorem tildeEstimatorZ_eq_sum_alpha {d : ℕ} {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0)
    (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Fin d → ℝ)
    {u : Fin d → ℝ} (hu : u ∈ unitClosedCube d) : tildeEstimatorZ d φ j n F X u =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j)),
        tildeAlpha d φ j n F X k * phiTensorScaled d φ j k u :=
  (tildeEstimatorZ_apply d φ j n F X u).symm ▸
    avg_tensorKernelZRescaled_eq_sum_alpha hsupp j (fun i m ↦ F m (X i m)) hu

/-- Series expansion of `hatEstimatorZ` in terms of `hatAlpha` and `phiTensorScaled` on
`[0, 1]ᵈ`. -/
theorem hatEstimatorZ_eq_sum_alpha {d : ℕ} {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0)
    (j n : ℕ) (X : ℕ → Fin d → ℝ) {u : Fin d → ℝ} (hu : u ∈ unitClosedCube d) :
    hatEstimatorZ d φ j n X u =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j)),
        hatAlpha d φ j n X k * phiTensorScaled d φ j k u :=
  (hatEstimatorZ_apply d φ j n X u).symm ▸
    avg_tensorKernelZRescaled_eq_sum_alpha hsupp j (fun i m ↦ marginalEmpCdf n X m (X i m)) hu

/-- Series expansion of `tildeEstimatorFin` in terms of `tildeAlpha` over `{1, ..., 2^j}^d`. -/
theorem tildeEstimatorFin_eq_sum_alpha (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ)
    (F : Fin d → ℝ → ℝ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ) :
    tildeEstimatorFin d φ j n F X u =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ j)),
        tildeAlpha d φ j n F X k * phiTensorScaled d φ j k u := by
  let S : Fin d → Finset ℤ := fun _ ↦ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ j)
  rw [tildeEstimatorFin_apply]; refine sum_avg_kernel_eq_sum_alpha φ S _ _ u fun i ↦ ?_
  rw [tensorKernelFinRescaled_apply,
    show (∏ m : Fin d, waveletKernelFinRescaled φ j (F m (X i m)) (u m)) =
      ∏ m : Fin d, ∑ l ∈ S m, phiScaled φ j l (F m (X i m)) * phiScaled φ j l (u m) from
    Finset.prod_congr rfl fun m _ ↦ by
      rw [waveletKernelFinRescaled_apply, waveletKernelFin_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ rescaled_prod_eq_phiScaled φ j _ _ l,
    Finset.prod_univ_sum S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phiTensorScaled_eq_prod, phiTensorScaled_eq_prod, Finset.prod_mul_distrib]

/-- Rank remainder `R_n(u) = ĉ_{j_n}(u) - c̃_{j_n}(u)`. -/
def estRn {Ω : Type*} (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) (u : Fin d → ℝ) : ℝ :=
  hatEstimatorZ d φ j n (fun i ↦ X i ω) u - tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u

/-- Definitional unfolding of `estRn`. -/
theorem estRn_def {Ω : Type*} (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) : estRn d φ j n F X ω = fun u ↦
      hatEstimatorZ d φ j n (fun i ↦ X i ω) u -
        tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u := (rfl)

/-- Pointwise evaluation of `estRn`. -/
@[simp] theorem estRn_apply {Ω : Type*} (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) (u : Fin d → ℝ) : estRn d φ j n F X ω u =
      hatEstimatorZ d φ j n (fun i ↦ X i ω) u -
        tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u := (rfl)

/-- Centered empirical deviation `D_n(u) = c̃_{j_n}(u) - E[c̃_{j_n}(u)]`. -/
def estDn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ)
    (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) (u : Fin d → ℝ) : ℝ :=
  tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u -
    ∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P

/-- Definitional unfolding of `estDn`. -/
theorem estDn_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) (φ : ℝ → ℝ)
    (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    estDn P d φ j n F X ω = fun u ↦ tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u -
      ∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P := (rfl)

/-- Pointwise evaluation of `estDn`. -/
@[simp] theorem estDn_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ)
    (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (ω : Ω)
    (u : Fin d → ℝ) : estDn P d φ j n F X ω u =
      tildeEstimatorZ d φ j n F (fun i ↦ X i ω) u -
        ∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P := (rfl)

/-- Deterministic approximation bias `B_n(u) = E[c̃_{j_n}(u)] - c(u)`. -/
def estBn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) (φ : ℝ → ℝ) (j n : ℕ)
    (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (c : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  (∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P) - c u

/-- Definitional unfolding of `estBn`. -/
theorem estBn_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) (φ : ℝ → ℝ)
    (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (c : (Fin d → ℝ) → ℝ) :
    estBn P d φ j n F X c = fun u ↦
      (∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P) - c u := (rfl)

/-- Pointwise evaluation of `estBn`. -/
@[simp] theorem estBn_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ)
    (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ) (c : (Fin d → ℝ) → ℝ)
    (u : Fin d → ℝ) : estBn P d φ j n F X c u =
      (∫ ω', tildeEstimatorZ d φ j n F (fun i ↦ X i ω') u ∂P) - c u := (rfl)

/-- Exact algebraic decomposition `ĉ_{j_n}(u) - c(u) = R_n(u) + D_n(u) + B_n(u)`. -/
theorem hatEstimatorZ_sub_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ)
    (φ : ℝ → ℝ) (j n : ℕ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (c : (Fin d → ℝ) → ℝ) (ω : Ω) (u : Fin d → ℝ) :
    hatEstimatorZ d φ j n (fun i ↦ X i ω) u - c u =
      estRn d φ j n F X ω u + estDn P d φ j n F X ω u + estBn P d φ j n F X c u := by
  simp only [estRn_apply, estDn_apply, estBn_apply]; ring

/-- Normalization sequence `r_n = √(n / (2 d (log 2) j_n 2^{d j_n}))`. -/
def rateSeq (d : ℕ) (j : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j n : ℝ) * (2 : ℝ) ^ (d * j n)))

/-- Definitional unfolding of `rateSeq`. -/
theorem rateSeq_def (d : ℕ) (j : ℕ → ℕ) : rateSeq d j = fun (k : ℕ) ↦
    Real.sqrt ((k : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j k : ℝ) * (2 : ℝ) ^ (d * j k))) := (rfl)

/-- Pointwise evaluation of `rateSeq`. -/
@[simp] theorem rateSeq_apply (d : ℕ) (j : ℕ → ℕ) (n : ℕ) : rateSeq d j n =
    Real.sqrt ((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j n : ℝ) * (2 : ℝ) ^ (d * j n))) := (rfl)

end Papers.arxiv_2303_05627
