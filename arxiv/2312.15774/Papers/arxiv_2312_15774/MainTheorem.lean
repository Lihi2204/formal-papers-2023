module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.MomentsST
public import Papers.arxiv_2312_15774.PeelOffTkSk
public import Papers.arxiv_2312_15774.PeelOffTkl

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Main Overlap Central Limit Theorem and General Basis Moment Matching

This module assembles the final results of Sheng–Wu (`arXiv:2312.15774v1`):

- **`lem_general_formal`** (`\label{lem: general formal}`, Section 4 & Section 4.4):
  combining `thm_general_T12`, `thm_peel_off_TkSk`, and `thm_ST_moments` yields quantitative
  $O_N(H + 1)$ Gaussian moment matching for all mixed monomials of the Talagrand basis
  `{T_{k, l}, T_k, S_k, T, S}` in the high-temperature regime `0 ≤ β < betaPrime S`.
- **`lem_general`** (`\label{lem:general}`, Section 2):
  distributional convergence (`TendstoInDistribution`) of the $\sqrt{N}$-rescaled Talagrand basis
  vector under `jointGibbsMeasure` to `multivariateGaussian 0 (basisCovMatrix S n β D h)`.
- **`thm_main_betaPrime` and `thm_main`** (`\label{thm:main}`, Section 1.1):
  quantitative $O(N^{-1/2})$ joint Gaussian moment convergence for all mixed moments of the
  rescaled centered (self-)overlap array `√N (R_{k, l} - Q_{k, l})` indexed by `ReplicaPairs n`,
  with the repaired signed covariance `covC0` in `overlapCovMatrix`.
- **`thm_main_clt`**:
  distributional convergence (`TendstoInDistribution`) of the $\sqrt{N}$-rescaled centered
  (self-)overlap vector under `annealedMeasure` to
  `multivariateGaussian 0 (overlapCovMatrix S n β D h)`.
- **`nonvacuity_thm_main`**:
  explicit spin-$1$, $2$-replica high-temperature witness verifying joint satisfiability of the
  standing hypotheses and strict positivity of the limiting variance `varA2`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 1.1 (`\label{thm:main}`, lines 214–226): `thm_main_betaPrime`, `thm_main`,
    `thm_main_clt`.
  - Section 2 (`\label{lem:general}`, lines 371–389): `rescaledBasisVec`, `lem_general`,
    `lem_general_exists`.
  - Section 4 (`\label{lem: general formal}`, lines 1279–1298) and Section 4.4
    (`\label{ssec:pf-main-lem}`, lines 2234–2238): `lem_general_formal`,
    `lem_general_formal_rescaled`.

## Formalization notes

- As formalized in `ErrataMoments.lean` (`counterexample_covC0_missing_half`,
  `counterexample_covC0_sq_mismatch`), the off-diagonal `(T, S)` covariance entry written as
  `C_0^2` in `\label{thm:main}` (line 221) and `\label{lem: general formal}` (line 1292) is
  repaired to the signed covariance `covC0` from `thm_var_ST`.
- In `\label{lem:general}` (line 374), the informal text writes `β' ∈ (0, β]` and `0 ≤ β' ≤ β`;
  the formal statement uses `β' ∈ (0, betaTilde S]` and `0 ≤ β < β'`, matching `\label{thm:main}`
  and `\label{lem: general formal}`.
-/

public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Rescaled Basis and Overlap Random Vectors -/

/-- The $\sqrt{N}$-rescaled Talagrand basis vector on `JointSpace N S n` taking values in
`EuclideanSpace ℝ (BasisIdx n)`. -/
noncomputable def rescaledBasisVec (N S n : ℕ) (β D h : ℝ) :
    JointSpace N S n → EuclideanSpace ℝ (BasisIdx n) :=
  fun z ↦ WithLp.toLp 2 fun idx ↦
    Real.sqrt (N : ℝ) *
      basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx z.1 z.2

theorem rescaledBasisVec_def (N S n : ℕ) (β D h : ℝ) :
    rescaledBasisVec N S n β D h = fun z ↦ WithLp.toLp 2 fun idx ↦
      Real.sqrt (N : ℝ) *
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx z.1 z.2 := by rfl

@[simp]
theorem rescaledBasisVec_apply (N S n : ℕ) (β D h : ℝ) (z : JointSpace N S n)
    (idx : BasisIdx n) :
    rescaledBasisVec N S n β D h z idx =
      Real.sqrt (N : ℝ) *
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx z.1 z.2 := by rfl

/-- The $\sqrt{N}$-rescaled centered overlap and self-overlap vector on `Fin n → Config N S`
taking values in `EuclideanSpace ℝ (ReplicaPairs n)`. -/
noncomputable def rescaledOverlapVec (N S n : ℕ) (β D h : ℝ) :
    (Fin n → Config N S) → EuclideanSpace ℝ (ReplicaPairs n) :=
  fun σ ↦ WithLp.toLp 2 fun pair ↦
    Real.sqrt (N : ℝ) *
      (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd)

theorem rescaledOverlapVec_def (N S n : ℕ) (β D h : ℝ) :
    rescaledOverlapVec N S n β D h = fun σ ↦ WithLp.toLp 2 fun pair ↦
      Real.sqrt (N : ℝ) *
        (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd) := by rfl

@[simp]
theorem rescaledOverlapVec_apply (N S n : ℕ) (β D h : ℝ) (σ : Fin n → Config N S)
    (pair : ReplicaPairs n) :
    rescaledOverlapVec N S n β D h σ pair =
      Real.sqrt (N : ℝ) *
        (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd) := by rfl

/-! ### 2. Scaling of Centered Multivariate Gaussian Monomial Moments -/

private lemma nuDisorderReplica_const_mul' {N S n : ℕ} (β D h : ℝ) (c : ℝ)
    (F : Disorder N → (Fin n → Config N S) → ℝ) :
    nuDisorderReplica (N := N) (S := S) (n := n) β D h (fun g σ ↦ c * F g σ) =
      c * nuDisorderReplica (N := N) (S := S) (n := n) β D h F := by
  rw [nuDisorderReplica_def, nuDisorderReplica_def]
  simp_rw [quenchedExpect_const_mul]
  exact integral_const_mul c _

private lemma map_smul_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    (multivariateGaussian 0 M).map (fun x : EuclideanSpace ℝ ι ↦ c • x) =
      multivariateGaussian 0 (c ^ 2 • M) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hM (c • (1 : Matrix ι ι ℝ)) 0
  simp only [map_zero, add_zero] at hmap
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ (c • (1 : Matrix ι ι ℝ)).toEuclideanLin x) =
      fun x : EuclideanSpace ℝ ι ↦ c • x := by
    ext x i
    change ((c • (1 : Matrix ι ι ℝ)).mulVec x.ofLp) i = c * x i
    simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmat : (c • (1 : Matrix ι ι ℝ)) * M * (c • (1 : Matrix ι ι ℝ)).transpose = c ^ 2 • M := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  rw [hfun, hmat] at hmap
  exact hmap

private lemma integral_prod_pow_multivariateGaussian_inv_smul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {N : ℕ} (hN : 1 ≤ N) (m : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, x i ^ m i)
        ∂(multivariateGaussian 0 ((1 / (N : ℝ)) • M)) =
      (N : ℝ) ^ (-((∑ i : ι, m i : ℕ) : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, x i ^ m i) ∂(multivariateGaussian 0 M) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hsq : (1 / Real.sqrt (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
  rw [← hsq, ← map_smul_multivariateGaussian hM (1 / Real.sqrt (N : ℝ))]
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ (1 / Real.sqrt (N : ℝ)) • x)
      (multivariateGaussian 0 M) :=
    (continuous_const_smul (1 / Real.sqrt (N : ℝ))).measurable.aemeasurable
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ i : ι, x i ^ m i) :=
    continuous_finsetProd _ fun i _ ↦ (EuclideanSpace.proj i).continuous.pow (m i)
  rw [integral_map hmeas hcont.aestronglyMeasurable]
  have hpull : ∀ x : EuclideanSpace ℝ ι,
      (∏ i : ι, ((1 / Real.sqrt (N : ℝ)) • x) i ^ m i) =
        (N : ℝ) ^ (-((∑ i : ι, m i : ℕ) : ℝ) / 2) * ∏ i : ι, x i ^ m i := fun x ↦ by
    have h1 : ∀ i : ι, ((1 / Real.sqrt (N : ℝ)) • x) i ^ m i =
        (1 / Real.sqrt (N : ℝ)) ^ m i * x i ^ m i := fun i ↦ by
      change ((1 / Real.sqrt (N : ℝ)) * x i) ^ m i = _
      rw [mul_pow]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  simp_rw [hpull]
  exact integral_const_mul _ _

private lemma norm_euclideanSpace_le_of_coord_le {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i : ι, |x i| ≤ C) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * C := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : ι, ‖x i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
    calc
      ∑ i : ι, ‖x i‖ ^ 2 ≤ ∑ _i : ι, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp [Finset.sum_const]
  calc
    Real.sqrt (∑ i : ι, ‖x i‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι : ℝ) * C := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC]

/-! ### 3. General Basis Moment Matching (`\label{lem: general formal}`) -/

private def basisIdxSplitEquiv (n : ℕ) :
    BasisIdx n ≃ {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Unit where
  toFun
    | .tkl p => Sum.inl p
    | .tk k => Sum.inr (Sum.inl k)
    | .t => Sum.inr (Sum.inr (Sum.inl ()))
    | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl p => .tkl p
    | Sum.inr (Sum.inl k) => .tk k
    | Sum.inr (Sum.inr (Sum.inl ())) => .t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl

private lemma sum_basisIdx_eq_split {n : ℕ} (m : BasisIdx n → ℕ) :
    (∑ idx : BasisIdx n, m idx) =
      (∑ pair : {p : Fin n × Fin n // p.1 < p.2}, m (.tkl pair)) +
        (∑ k : Fin n, (m (.tk k) + m (.sk k))) + (m .t + m .s) := by
  rw [← Equiv.sum_comp (basisIdxSplitEquiv n).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, basisIdxSplitEquiv,
    Equiv.coe_fn_symm_mk, Finset.sum_add_distrib]
  omega

private lemma isOrderNO_prod_tkl_gauss {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ) :
    isOrderNO ((∑ pair : {p : Fin n × Fin n // p.1 < p.2}, m (.tkl pair) : ℕ) : ℝ) (fun N ↦
      if 1 ≤ N then
        ∏ pair : {p : Fin n × Fin n // p.1 < p.2},
          stdGaussianMoment (m (.tkl pair)) * Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair)
      else 0) := by
  have hgen : ∀ U : Finset {p : Fin n × Fin n // p.1 < p.2},
      isOrderNO ((∑ pair ∈ U, m (.tkl pair) : ℕ) : ℝ) (fun N ↦
        if 1 ≤ N then
          ∏ pair ∈ U,
            stdGaussianMoment (m (.tkl pair)) * Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair)
        else 0) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Nat.cast_zero]
      exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mpr (isOrderNO_const 1)
    | @insert x U hx ih =>
      have h1 : isOrderNO (m (.tkl x) : ℝ) (fun N ↦
          if 1 ≤ N then
            stdGaussianMoment (m (.tkl x)) * Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl x)
          else 0) := by
        have hsqrt : isOrderNO (m (.tkl x) : ℝ) (fun N ↦
            if 1 ≤ N then Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl x) else 0) := by
          refine ⟨Real.sqrt (varA2 S β D h) ^ m (.tkl x), by positivity, fun N hN ↦ ?_⟩
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
          have hA2_nn : 0 ≤ varA2 S β D h := varA2_nonneg S D h hβ0 hβ
          simp only [hN, ↓reduceIte, scaledVarA2_def, Real.sqrt_div hA2_nn, div_pow,
            abs_div, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [div_eq_mul_inv]
          have hNpow : (Real.sqrt (N : ℝ) ^ m (.tkl x))⁻¹ =
              (N : ℝ) ^ (-(m (.tkl x) : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_neg hN_pos.le]
            congr 1; ring
          rw [hNpow]
        have hcm := isOrderNO_const_mul (stdGaussianMoment (m (.tkl x))) hsqrt
        exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mp hcm
      have hmul := isOrderNO_mul h1 ih
      have hdeg : (m (.tkl x) : ℝ) + ((∑ pair ∈ U, m (.tkl pair) : ℕ) : ℝ) =
          ((∑ pair ∈ insert x U, m (.tkl pair) : ℕ) : ℝ) := by
        rw [Finset.sum_insert hx]; push_cast; ring
      rw [hdeg] at hmul
      exact (isOrderNO_congr fun N hN ↦ by simp [hN, Finset.prod_insert hx]).mp hmul
  exact hgen Finset.univ

private lemma isOrderNO_prod_tksk_gauss {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ) :
    isOrderNO ((∑ k : Fin n, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) (fun N ↦
      if 1 ≤ N then
        ∏ k : Fin n,
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (m (.tk k), m (.sk k))
      else 0) := by
  have hgen : ∀ U : Finset (Fin n),
      isOrderNO ((∑ k ∈ U, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) (fun N ↦
        if 1 ≤ N then
          ∏ k ∈ U,
            bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (m (.tk k), m (.sk k))
        else 0) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Nat.cast_zero]
      exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mpr (isOrderNO_const 1)
    | @insert k U hk ih =>
      have hmul := isOrderNO_mul
        (isOrderNO_bivarGaussianMoment_one_div_smul (posSemidef_sigma1Matrix S D h hβ0 hβ)
          (m (.tk k)) (m (.sk k))) ih
      have hdeg : (m (.tk k) : ℝ) + (m (.sk k) : ℝ) +
          ((∑ j ∈ U, (m (.tk j) + m (.sk j)) : ℕ) : ℝ) =
          ((∑ j ∈ insert k U, (m (.tk j) + m (.sk j)) : ℕ) : ℝ) := by
        rw [Finset.sum_insert hk]; push_cast; ring
      rw [hdeg] at hmul
      exact (isOrderNO_congr fun N hN ↦ by simp [hN, Finset.prod_insert hk]).mp hmul
  exact hgen Finset.univ

/-- **Formal general basis moment matching** (`\label{lem: general formal}`, Section 4,
lines 1279–1298 & Section 4.4, lines 2234–2238): for `0 ≤ β < betaPrime S` and any exponent
multi-index `m : BasisIdx n → ℕ` of total order `H = ∑ idx, m idx`, the joint moment of the
Talagrand basis variables matches the corresponding moment of
`multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N)` up to `O_N(H + 1)`. -/
theorem lem_general_formal {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (m : BasisIdx n → ℕ) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx) -
          ∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
            ∂(multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N))
      else 0) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hS0 : (sigma0Matrix S β D h).PosSemidef := posSemidef_sigma0Matrix D h hβ0 hβ'
  let m₁ : BasisIdx n → ℕ := fun idx ↦ match idx with
    | .tkl _ => 0
    | _ => m idx
  have hm₁_tkl : ∀ pair, m₁ (.tkl pair) = 0 := fun _ ↦ rfl
  have hm₁_sum : (∑ idx : BasisIdx n, m₁ idx) =
      (∑ k : Fin n, (m (.tk k) + m (.sk k))) + (m .t + m .s) := by
    rw [sum_basisIdx_eq_split m₁]
    simp [m₁]
  have hsum_all := sum_basisIdx_eq_split m
  have hstep1 := thm_general_T12 D h hβ0 hβ m
  have hstep2_raw := thm_peel_off_TkSk D h hβ0 hβ' m₁ hm₁_tkl
  have hprod_tkl := isOrderNO_prod_tkl_gauss D h hβ0 hβ' m
  have hprod_tksk := isOrderNO_prod_tksk_gauss D h hβ0 hβ' m
  have hstep2 := isOrderNO_mul hprod_tkl hstep2_raw
  have hdeg2 : ((∑ pair : {p : Fin n × Fin n // p.1 < p.2}, m (.tkl pair) : ℕ) : ℝ) +
      ((∑ idx : BasisIdx n, m₁ idx : ℕ) + 1 : ℝ) =
      ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
    rw [hsum_all, hm₁_sum]; push_cast; ring
  rw [hdeg2] at hstep2
  have hstep3_raw := thm_ST_moments D h hβ0 hβ' (m .t) (m .s)
  have hprod_both := isOrderNO_mul hprod_tkl hprod_tksk
  have hstep3 := isOrderNO_mul hprod_both hstep3_raw
  have hdeg3 : ((∑ pair : {p : Fin n × Fin n // p.1 < p.2}, m (.tkl pair) : ℕ) : ℝ) +
      ((∑ k : Fin n, (m (.tk k) + m (.sk k)) : ℕ) : ℝ) +
      ((m .t : ℝ) + (m .s : ℝ) + 1) =
      ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
    rw [hsum_all]; push_cast; ring
  rw [hdeg3] at hstep3
  have htot := isOrderNO_add (isOrderNO_add hstep1 hstep2) hstep3
  refine (isOrderNO_congr fun N hN ↦ ?_).mp htot
  simp only [hN, ↓reduceIte]
  rw [integral_prod_pow_multivariateGaussian_scaledBasisCovMatrix hβ0 hβ hS0 hN m]
  have hEq1 : (fun g (σ : Fin n → Config N S) ↦
      ∏ idx : BasisIdx n,
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ ^ m₁ idx) =
      fun g (σ : Fin n → Config N S) ↦
        (∏ k : Fin n,
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.tk k) g σ ^
              m (.tk k)) *
          (∏ k : Fin n,
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.sk k) g σ ^
              m (.sk k)) *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m .t *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m .s := by
    ext g σ
    rw [← basisProdEval_def, basisProdEval_nonTkl β D h _ _ hm₁_tkl]
  have hEq2 : nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m₁ .t *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m₁ .s) =
      nuST N S β D h (m .t) (m .s) := by
    rw [nuST_eq_nuDisorderReplica_const (n := n)]
    congr 1; ext g σ
    simp [m₁, basisEvalGen_t, basisEvalGen_s]
  rw [hEq1, hEq2]
  dsimp only [m₁]
  ring

/-- $N^{H/2}$-rescaled form of `lem_general_formal`: the mixed moments of `rescaledBasisVec`
match those of `multivariateGaussian 0 (basisCovMatrix S n β D h)` up to `O_N(1) = O(N^{-1/2})`. -/
theorem lem_general_formal_rescaled {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (m : BasisIdx n → ℕ) :
    isOrderNO 1 (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        (N : ℝ) ^ (((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2) *
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx) -
          ∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
            ∂(multivariateGaussian 0 (basisCovMatrix S n β D h))
      else 0) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hS0 : (sigma0Matrix S β D h).PosSemidef := posSemidef_sigma0Matrix D h hβ0 hβ'
  have hSb : (basisCovMatrix S n β D h).PosSemidef :=
    posSemidef_basisCovMatrix_of_sigma0 n hβ0 hβ hS0
  have hmul := isOrderNO_one_of_rpow_mul (lem_general_formal D h hβ0 hβ m)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hmul
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  simp only [hN, ↓reduceIte]
  rw [scaledBasisCovMatrix_def, integral_prod_pow_multivariateGaussian_inv_smul hSb hN m,
    mul_sub, ← mul_assoc, ← Real.rpow_add hN_pos]
  have hexp : ((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2 +
      -((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

/-! ### 4. Distributional Convergence of the Talagrand Basis (`\label{lem:general}`) -/

private lemma measurable_rescaledBasisVec (N S n : ℕ) (β D h : ℝ) :
    Measurable (rescaledBasisVec N S n β D h) := by
  have hcomp : rescaledBasisVec N S n β D h =
      (WithLp.equiv 2 (BasisIdx n → ℝ)).symm ∘
        (fun z : JointSpace N S n ↦ fun idx : BasisIdx n ↦
          Real.sqrt (N : ℝ) *
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx z.1 z.2) := rfl
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 (fun _ : BasisIdx n ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  refine measurable_const.mul ?_
  exact (continuous_prod_of_discrete_right.mpr fun σ ↦
    continuous_basisEvalGen (N := N) (S := S) (n := n) β D h _ _ idx σ).measurable

private lemma bdd_rescaledBasisVec (N S n : ℕ) (β D h : ℝ) :
    ∃ B : ℝ, ∀ z : JointSpace N S n, ‖rescaledBasisVec N S n β D h z‖ ≤ B := by
  let C : ℝ := Real.sqrt (N : ℝ) * (4 * (S : ℝ) ^ 2 + |fixedPointP S β D h| + |fixedPointQ S β D h|)
  refine ⟨Real.sqrt (Fintype.card (BasisIdx n) : ℝ) * C, fun z ↦ ?_⟩
  refine norm_euclideanSpace_le_of_coord_le _ (by positivity) fun idx ↦ ?_
  rw [rescaledBasisVec_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_basisEvalGen_le _ _ _ _ _ idx z.1 z.2) (Real.sqrt_nonneg _)

/-- **Distributional CLT for the Talagrand basis** (`\label{lem:general}`, Section 2,
lines 371–383): for `0 ≤ β < betaPrime S`, the $\sqrt{N}$-rescaled Talagrand basis vector
`rescaledBasisVec N S n β D h` converges in distribution under `jointGibbsMeasure N S n β D h`
to `multivariateGaussian 0 (basisCovMatrix S n β D h)`. -/
theorem lem_general {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    TendstoInDistribution (fun N ↦ rescaledBasisVec N S n β D h) atTop
      (id : EuclideanSpace ℝ (BasisIdx n) → EuclideanSpace ℝ (BasisIdx n))
      (fun N ↦ jointGibbsMeasure N S n β D h)
      (multivariateGaussian 0 (basisCovMatrix S n β D h)) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hS0 : (sigma0Matrix S β D h).PosSemidef := posSemidef_sigma0Matrix D h hβ0 hβ'
  have hSb : (basisCovMatrix S n β D h).PosSemidef :=
    posSemidef_basisCovMatrix_of_sigma0 n hβ0 hβ hS0
  refine tendstoInDistribution_multivariateGaussian_of_moments_of_bdd hSb
    (fun N ↦ (measurable_rescaledBasisVec N S n β D h).aemeasurable)
    (fun N ↦ bdd_rescaledBasisVec N S n β D h) fun m ↦ ?_
  have hlim0 := tendsto_zero_of_isOrderNO (H := 1) zero_lt_one
    (lem_general_formal_rescaled D h hβ0 hβ m)
  have hlim := hlim0.add_const
    (∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
      ∂(multivariateGaussian 0 (basisCovMatrix S n β D h)))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  simp only [hN, ↓reduceIte, sub_add_cancel]
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have hcont : ∀ σ : Fin n → Config N S, Continuous (fun g : Disorder N ↦
      ∏ idx : BasisIdx n, (Real.sqrt (N : ℝ) * basisEvalGen β D h p q idx g σ) ^ m idx) :=
    fun σ ↦ continuous_finsetProd _ fun idx _ ↦
      (continuous_const.mul (continuous_basisEvalGen β D h p q idx σ)).pow (m idx)
  have hbdd : ∃ C : ℝ, ∀ g (σ : Fin n → Config N S),
      |∏ idx : BasisIdx n, (Real.sqrt (N : ℝ) * basisEvalGen β D h p q idx g σ) ^ m idx| ≤ C := by
    let B : ℝ := Real.sqrt (N : ℝ) * (4 * (S : ℝ) ^ 2 + |p| + |q|)
    refine ⟨∏ idx : BasisIdx n, B ^ m idx, fun g σ ↦ ?_⟩
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun idx _ ↦ by
      rw [abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_basisEvalGen_le β D h p q idx g σ) (Real.sqrt_nonneg _)) _
  have hint := integral_jointGibbsMeasure_eq_nuDisorderReplica (N := N) (S := S) (n := n)
    β D h hcont hbdd
  have hpow : (Real.sqrt (N : ℝ)) ^ (∑ idx : BasisIdx n, m idx) =
      (N : ℝ) ^ (((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hfun : (fun g (σ : Fin n → Config N S) ↦
      ∏ idx : BasisIdx n, (Real.sqrt (N : ℝ) * basisEvalGen β D h p q idx g σ) ^ m idx) =
      fun g (σ : Fin n → Config N S) ↦
        (N : ℝ) ^ (((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2) *
          ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx := by
    ext g σ
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hpow]
  have hgoal : (∫ ω : JointSpace N S n,
      (∏ i : BasisIdx n, (rescaledBasisVec N S n β D h ω) i ^ m i)
        ∂(jointGibbsMeasure N S n β D h)) =
      (N : ℝ) ^ (((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) / 2) *
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦
            ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx) := by
    simp_rw [rescaledBasisVec_apply]
    rw [hint, hfun, nuDisorderReplica_const_mul']
  exact hgoal.symm

/-- Existential high-temperature threshold formulation of `lem_general` (`\label{lem:general}`):
there exists `β' ∈ (0, betaTilde S]` such that for all `n`, `0 ≤ β < β'`, and `D, h : ℝ`,
`rescaledBasisVec N S n β D h` converges in distribution to
`multivariateGaussian 0 (basisCovMatrix S n β D h)`. -/
theorem lem_general_exists (S : ℕ) :
    ∃ β' : ℝ, 0 < β' ∧ β' ≤ betaTilde S ∧
      ∀ (n : ℕ) (β D h : ℝ), 0 ≤ β → β < β' →
        TendstoInDistribution (fun N ↦ rescaledBasisVec N S n β D h) atTop
          (id : EuclideanSpace ℝ (BasisIdx n) → EuclideanSpace ℝ (BasisIdx n))
          (fun N ↦ jointGibbsMeasure N S n β D h)
          (multivariateGaussian 0 (basisCovMatrix S n β D h)) :=
  ⟨betaPrime S, betaPrime_pos S, betaPrime_le_betaTilde S,
    fun _ _ D h hβ0 hβ ↦ lem_general D h hβ0 hβ⟩

/-! ### 5. Main Overlap Moment Theorem and CLT (`\label{thm:main}`) -/

private def homogMonomialSpan (n M : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (BasisIdx n) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : BasisIdx n → ℕ, (∑ idx, α idx) = M ∧
    f = fun x : EuclideanSpace ℝ (BasisIdx n) ↦ ∏ idx : BasisIdx n, x idx ^ α idx}

private lemma coord_mul_mem_homogMonomialSpan {n M : ℕ} (idx₀ : BasisIdx n)
    {f : EuclideanSpace ℝ (BasisIdx n) → ℝ} (hf : f ∈ homogMonomialSpan n M) :
    (fun x ↦ x idx₀ * f x) ∈ homogMonomialSpan n (M + 1) := by
  refine Submodule.span_induction
    (p := fun g _ ↦ (fun x ↦ x idx₀ * g x) ∈ homogMonomialSpan n (M + 1)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    refine Submodule.subset_span ⟨fun j ↦ if j = idx₀ then α idx₀ + 1 else α j, ?_, ?_⟩
    · have hsum : (∑ j : BasisIdx n, if j = idx₀ then α idx₀ + 1 else α j) =
          (∑ j : BasisIdx n, α j) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx₀),
          ← Finset.add_sum_erase _ α (Finset.mem_univ idx₀)]
        simp only [↓reduceIte]
        have hcongr : (∑ j ∈ Finset.univ.erase idx₀, if j = idx₀ then α idx₀ + 1 else α j) =
            ∑ j ∈ Finset.univ.erase idx₀, α j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [hcongr]; omega
      rw [hsum, hα]
    · ext x
      have heq : ∀ j : BasisIdx n,
          x j ^ (if j = idx₀ then α idx₀ + 1 else α j) =
            (if j = idx₀ then x idx₀ else 1) * x j ^ α j := fun j ↦ by
        by_cases hj : j = idx₀
        · subst hj; simp [pow_succ']
        · simp [hj]
      simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
  · convert (homogMonomialSpan n (M + 1)).zero_mem using 1
    ext x; simp
  · intro g₁ g₂ _ _ hg₁ hg₂
    have heq : (fun x ↦ x idx₀ * (g₁ + g₂) x) =
        (fun x ↦ x idx₀ * g₁ x) + fun x ↦ x idx₀ * g₂ x := by
      ext x; simp [mul_add]
    rw [heq]
    exact (homogMonomialSpan n (M + 1)).add_mem hg₁ hg₂
  · intro c g _ hg
    have heq : (fun x ↦ x idx₀ * (c • g) x) = c • (fun x ↦ x idx₀ * g x) := by
      ext x; simp [smul_eq_mul]; ring
    rw [heq]
    exact (homogMonomialSpan n (M + 1)).smul_mem c hg

private lemma linear_mul_mem_homogMonomialSpan {n M : ℕ}
    (L : EuclideanSpace ℝ (BasisIdx n) →ₗ[ℝ] ℝ)
    {f : EuclideanSpace ℝ (BasisIdx n) → ℝ} (hf : f ∈ homogMonomialSpan n M) :
    (fun x ↦ L x * f x) ∈ homogMonomialSpan n (M + 1) := by
  have heq : (fun x : EuclideanSpace ℝ (BasisIdx n) ↦ L x * f x) =
      ∑ idx : BasisIdx n, (L (EuclideanSpace.single idx (1 : ℝ))) •
        (fun x ↦ x idx * f x) := by
    ext x
    have hx : x = ∑ idx : BasisIdx n, (x idx) • EuclideanSpace.single idx (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hLx : L x = ∑ idx : BasisIdx n, x idx * L (EuclideanSpace.single idx (1 : ℝ)) := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hLx, Finset.sum_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [heq]
  exact (homogMonomialSpan n (M + 1)).sum_mem fun idx _ ↦
    (homogMonomialSpan n (M + 1)).smul_mem _ (coord_mul_mem_homogMonomialSpan idx hf)

private lemma overlap_prod_mem_homogMonomialSpan {n : ℕ} (m : ReplicaPairs n → ℕ) :
    (fun x : EuclideanSpace ℝ (BasisIdx n) ↦
      ∏ pair : ReplicaPairs n, (basisToOverlapCLM n x pair) ^ m pair) ∈
      homogMonomialSpan n (∑ pair : ReplicaPairs n, m pair) := by
  have hgen : ∀ s : Finset (ReplicaPairs n),
      (fun x : EuclideanSpace ℝ (BasisIdx n) ↦
        ∏ pair ∈ s, (basisToOverlapCLM n x pair) ^ m pair) ∈
        homogMonomialSpan n (∑ pair ∈ s, m pair) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine Submodule.subset_span ⟨fun _ ↦ 0, by simp, ?_⟩
      ext x; simp
    | @insert pair s hp ih =>
      rw [Finset.sum_insert hp]
      have hpow : ∀ k : ℕ,
          (fun x : EuclideanSpace ℝ (BasisIdx n) ↦
            (basisToOverlapCLM n x pair) ^ k *
              ∏ q ∈ s, (basisToOverlapCLM n x q) ^ m q) ∈
            homogMonomialSpan n (k + ∑ q ∈ s, m q) := by
        intro k
        induction k with
        | zero =>
          simpa using ih
        | succ k ihk =>
          have hL : (fun x : EuclideanSpace ℝ (BasisIdx n) ↦
              (basisToOverlapCLM n x pair) ^ (k + 1) *
                ∏ q ∈ s, (basisToOverlapCLM n x q) ^ m q) =
              fun x ↦ ((EuclideanSpace.proj pair).comp (basisToOverlapCLM n)).toLinearMap x *
                ((basisToOverlapCLM n x pair) ^ k * ∏ q ∈ s, (basisToOverlapCLM n x q) ^ m q) := by
            ext x
            change (basisToOverlapCLM n x pair) ^ (k + 1) * _ =
              (basisToOverlapCLM n x pair) * _
            rw [pow_succ', mul_assoc]
          rw [hL, show k + 1 + ∑ q ∈ s, m q = (k + ∑ q ∈ s, m q) + 1 by omega]
          exact linear_mul_mem_homogMonomialSpan _ ihk
      convert hpow (m pair) using 1
      ext x; rw [Finset.prod_insert hp]
  exact hgen Finset.univ

private lemma isOrderNO_of_mem_homogMonomialSpan {S n M : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) {f : EuclideanSpace ℝ (BasisIdx n) → ℝ}
    (hf : f ∈ homogMonomialSpan n M) :
    (∀ N (σ : Fin n → Config N S), Continuous (fun g : Disorder N ↦
        f (WithLp.toLp 2 fun idx ↦
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ))) ∧
      (∀ N, ∃ C : ℝ, ∀ g (σ : Fin n → Config N S),
        |f (WithLp.toLp 2 fun idx ↦
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ)| ≤ C) ∧
      Integrable f (multivariateGaussian 0 (basisCovMatrix S n β D h)) ∧
      isOrderNO 1 (fun N ↦
        if 1 ≤ N then
          (N : ℝ) ^ ((M : ℝ) / 2) *
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              f (WithLp.toLp 2 fun idx ↦
                basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ)) -
            ∫ x : EuclideanSpace ℝ (BasisIdx n), f x
              ∂(multivariateGaussian 0 (basisCovMatrix S n β D h))
        else 0) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let Bvec : ∀ N, Disorder N → (Fin n → Config N S) → EuclideanSpace ℝ (BasisIdx n) :=
    fun N g σ ↦ WithLp.toLp 2 fun idx ↦ basisEvalGen β D h p q idx g σ
  refine Submodule.span_induction
    (p := fun f _ ↦
      (∀ N (σ : Fin n → Config N S), Continuous (fun g ↦ f (Bvec N g σ))) ∧
        (∀ N, ∃ C : ℝ, ∀ g σ, |f (Bvec N g σ)| ≤ C) ∧
        Integrable f (multivariateGaussian 0 (basisCovMatrix S n β D h)) ∧
        isOrderNO 1 (fun N ↦
          if 1 ≤ N then
            (N : ℝ) ^ ((M : ℝ) / 2) *
              nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦ f (Bvec N g σ)) -
              ∫ x, f x ∂(multivariateGaussian 0 (basisCovMatrix S n β D h))
          else 0)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro N σ
      exact continuous_finsetProd _ fun idx _ ↦
        (continuous_basisEvalGen β D h p q idx σ).pow (α idx)
    · intro N
      let B : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
      refine ⟨∏ idx : BasisIdx n, B ^ α idx, fun g σ ↦ ?_⟩
      change |∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ α idx| ≤ _
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun idx _ ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_basisEvalGen_le β D h p q idx g σ) _
    · have hpow : (fun x : EuclideanSpace ℝ (BasisIdx n) ↦ ∏ idx : BasisIdx n, x idx ^ α idx) =
          fun x ↦ ∏ u ∈ (Finset.univ : Finset (BasisIdx n)).sigma
            (fun idx ↦ Finset.range (α idx)), x u.1 := by
        ext x; rw [Finset.prod_sigma]; exact Finset.prod_congr rfl fun idx _ ↦ by simp
      change Integrable (fun x : EuclideanSpace ℝ (BasisIdx n) ↦ ∏ idx : BasisIdx n, x idx ^ α idx)
        (multivariateGaussian 0 (basisCovMatrix S n β D h))
      rw [hpow]
      exact integrable_prod_eval_multivariateGaussian_zero _ _ _
    · have hres := lem_general_formal_rescaled D h hβ0 hβ α
      rw [hα] at hres
      exact hres
  · refine ⟨fun _ _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩,
      integrable_zero _ _ _, ?_⟩
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero 1)
    simp [hN, nuDisorderReplica_def]
  · rintro f₁ f₂ _ _ ⟨hc₁, hb₁, hi₁, ho₁⟩ ⟨hc₂, hb₂, hi₂, ho₂⟩
    have hc12 : ∀ N (σ : Fin n → Config N S),
        Continuous (fun g ↦ f₁ (Bvec N g σ) + f₂ (Bvec N g σ)) :=
      fun N σ ↦ (hc₁ N σ).add (hc₂ N σ)
    have hb12 : ∀ N, ∃ C : ℝ, ∀ g (σ : Fin n → Config N S),
        |f₁ (Bvec N g σ) + f₂ (Bvec N g σ)| ≤ C := fun N ↦ by
      obtain ⟨C₁, hC₁⟩ := hb₁ N
      obtain ⟨C₂, hC₂⟩ := hb₂ N
      exact ⟨C₁ + C₂, fun g σ ↦ (abs_add_le _ _).trans (add_le_add (hC₁ g σ) (hC₂ g σ))⟩
    refine ⟨hc12, hb12, hi₁.add hi₂, ?_⟩
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add ho₁ ho₂)
    simp only [hN, ↓reduceIte, Pi.add_apply]
    rw [← integral_jointGibbsMeasure_eq_nuDisorderReplica β D h (hc₁ N) (hb₁ N),
      ← integral_jointGibbsMeasure_eq_nuDisorderReplica β D h (hc₂ N) (hb₂ N),
      ← integral_jointGibbsMeasure_eq_nuDisorderReplica β D h (hc12 N) (hb12 N),
      integral_add
        (integrable_jointGibbsMeasure_of_bdd β D h (hc₁ N) (hb₁ N))
        (integrable_jointGibbsMeasure_of_bdd β D h (hc₂ N) (hb₂ N)),
      integral_add hi₁ hi₂]
    ring
  · rintro c f _ ⟨hc, hb, hi, ho⟩
    refine ⟨fun N σ ↦ continuous_const.mul (hc N σ), ?_, hi.const_mul c, ?_⟩
    · intro N
      obtain ⟨C, hC⟩ := hb N
      exact ⟨|c| * C, fun g σ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC g σ) (abs_nonneg c)⟩
    · refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul c ho)
      simp only [hN, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [nuDisorderReplica_const_mul', integral_const_mul]
      ring

/-- **Main overlap moment theorem for explicit threshold `betaPrime S`** (`\label{thm:main}`,
Section 1.1, lines 214–225): for `0 ≤ β < betaPrime S` and any exponent array
`m : ReplicaPairs n → ℕ` of total order `M = ∑ pair, m pair`, the rescaled mixed moment
`N^{M/2} ν(∏ (R_{k, l} - Q_{k, l})^{m(k, l)})` matches the corresponding moment of
`multivariateGaussian 0 (overlapCovMatrix S n β D h)` up to `O_N(1) = O(N^{-1/2})`. -/
theorem thm_main_betaPrime {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (m : ReplicaPairs n → ℕ) :
    isOrderNO 1 (fun N ↦
      if 1 ≤ N then
        (N : ℝ) ^ (((∑ pair : ReplicaPairs n, m pair : ℕ) : ℝ) / 2) *
          nu (N := N) (S := S) (n := n) β D h
            (fun σ ↦ ∏ pair : ReplicaPairs n,
              (overlap pair.fst pair.snd σ -
                targetOverlap S β D h pair.fst pair.snd) ^ m pair) -
        ∫ η : EuclideanSpace ℝ (ReplicaPairs n),
          (∏ pair : ReplicaPairs n, η pair ^ m pair)
            ∂(multivariateGaussian 0 (overlapCovMatrix S n β D h))
      else 0) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hS0 : (sigma0Matrix S β D h).PosSemidef := posSemidef_sigma0Matrix D h hβ0 hβ'
  have hmem := overlap_prod_mem_homogMonomialSpan m
  have hord := (isOrderNO_of_mem_homogMonomialSpan D h hβ0 hβ hmem).2.2.2
  have hmap := map_basisToOverlapCLM_multivariateGaussian n hβ0 hβ hS0
  have hcont : Continuous (fun η : EuclideanSpace ℝ (ReplicaPairs n) ↦
      ∏ pair : ReplicaPairs n, η pair ^ m pair) :=
    continuous_finsetProd _ fun pair _ ↦ (EuclideanSpace.proj pair).continuous.pow (m pair)
  have hint_eq : (∫ x : EuclideanSpace ℝ (BasisIdx n),
      (∏ pair : ReplicaPairs n, (basisToOverlapCLM n x pair) ^ m pair)
        ∂(multivariateGaussian 0 (basisCovMatrix S n β D h))) =
      ∫ η : EuclideanSpace ℝ (ReplicaPairs n),
        (∏ pair : ReplicaPairs n, η pair ^ m pair)
          ∂(multivariateGaussian 0 (overlapCovMatrix S n β D h)) := by
    rw [← hmap, integral_map (basisToOverlapCLM n).continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable]
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hord
  simp only [hN, ↓reduceIte, hint_eq]
  have hnu_eq : nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
      ∏ pair : ReplicaPairs n,
        (basisToOverlapCLM n (WithLp.toLp 2 fun idx ↦
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ) pair) ^
            m pair) =
      nu (N := N) (S := S) (n := n) β D h (fun σ ↦ ∏ pair : ReplicaPairs n,
        (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd) ^ m pair) := by
    have hpt : ∀ g (σ : Fin n → Config N S),
        (∏ pair : ReplicaPairs n,
          (basisToOverlapCLM n (WithLp.toLp 2 fun idx ↦
            basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ) pair) ^
              m pair) =
          ∏ pair : ReplicaPairs n,
            (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd) ^ m pair :=
      fun g σ ↦ Finset.prod_congr rfl fun pair _ ↦ by
        rw [basisToOverlapCLM_basisEvalGen, targetOverlap_def]
    simp_rw [hpt]
    rw [nuDisorderReplica_def, nu_def]
  rw [hnu_eq]

/-- **Main Theorem** (`\label{thm:main}`, Section 1.1, lines 214–225): for every spin bound `S`,
there exists a high-temperature threshold `β' ∈ (0, betaTilde S]` such that for all replica
counts `n`, inverse temperatures `0 ≤ β < β'`, crystal and external fields `D, h : ℝ`, and
exponent arrays `m : ReplicaPairs n → ℕ`, the rescaled centered (self-)overlap mixed moments
converge at quantitative rate `O(N^{-1/2})` to the mixed moments of the centered Gaussian vector
with covariance `overlapCovMatrix S n β D h`. -/
theorem thm_main (S : ℕ) :
    ∃ β' : ℝ, 0 < β' ∧ β' ≤ betaTilde S ∧
      ∀ (n : ℕ) (β D h : ℝ), 0 ≤ β → β < β' →
        ∀ (m : ReplicaPairs n → ℕ),
          isOrderNO 1 (fun N ↦
            if 1 ≤ N then
              (N : ℝ) ^ (((∑ pair : ReplicaPairs n, m pair : ℕ) : ℝ) / 2) *
                nu (N := N) (S := S) (n := n) β D h
                  (fun σ ↦ ∏ pair : ReplicaPairs n,
                    (overlap pair.fst pair.snd σ -
                      targetOverlap S β D h pair.fst pair.snd) ^ m pair) -
              ∫ η : EuclideanSpace ℝ (ReplicaPairs n),
                (∏ pair : ReplicaPairs n, η pair ^ m pair)
                  ∂(multivariateGaussian 0 (overlapCovMatrix S n β D h))
            else 0) :=
  ⟨betaPrime S, betaPrime_pos S, betaPrime_le_betaTilde S,
    fun _ _ D h hβ0 hβ m ↦ thm_main_betaPrime D h hβ0 hβ m⟩

/-- **Joint Central Limit Theorem for the overlap and self-overlap array** (`\label{thm:main}`,
distributional consequence): for `0 ≤ β < betaPrime S`, the $\sqrt{N}$-rescaled centered
(self-)overlap array `rescaledOverlapVec N S n β D h` converges in distribution under
`annealedMeasure N S n β D h` to `multivariateGaussian 0 (overlapCovMatrix S n β D h)`. -/
theorem thm_main_clt {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    TendstoInDistribution (fun N ↦ rescaledOverlapVec N S n β D h) atTop
      (id : EuclideanSpace ℝ (ReplicaPairs n) → EuclideanSpace ℝ (ReplicaPairs n))
      (fun N ↦ annealedMeasure N S n β D h)
      (multivariateGaussian 0 (overlapCovMatrix S n β D h)) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hS0 : (sigma0Matrix S β D h).PosSemidef := posSemidef_sigma0Matrix D h hβ0 hβ'
  have hSov : (overlapCovMatrix S n β D h).PosSemidef :=
    posSemidef_overlapCovMatrix_of_sigma0 n hβ0 hβ hS0
  refine tendstoInDistribution_multivariateGaussian_of_moments_of_bdd hSov
    (fun N ↦ (measurable_of_finite _).aemeasurable)
    (fun N ↦ by
      let C : ℝ := Real.sqrt (N : ℝ) *
        ((S : ℝ) ^ 2 + max |fixedPointP S β D h| |fixedPointQ S β D h|)
      refine ⟨Real.sqrt (Fintype.card (ReplicaPairs n) : ℝ) * C, fun σ ↦ ?_⟩
      refine norm_euclideanSpace_le_of_coord_le _ (by positivity) fun pair ↦ ?_
      rw [rescaledOverlapVec_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h1 : |overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd| ≤
          |overlap pair.fst pair.snd σ| + |targetOverlap S β D h pair.fst pair.snd| :=
        abs_sub _ _
      have h2 : |overlap pair.fst pair.snd σ| ≤ (S : ℝ) ^ 2 :=
        abs_overlap_le pair.fst pair.snd σ
      have h3 : |targetOverlap S β D h pair.fst pair.snd| ≤
          max |fixedPointP S β D h| |fixedPointQ S β D h| := by
        rw [targetOverlap_def, targetOverlapGen_def]
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      linarith)
    fun m ↦ ?_
  have hlim0 := tendsto_zero_of_isOrderNO (H := 1) zero_lt_one
    (thm_main_betaPrime D h hβ0 hβ m)
  have hlim := hlim0.add_const
    (∫ η : EuclideanSpace ℝ (ReplicaPairs n), (∏ pair : ReplicaPairs n, η pair ^ m pair)
      ∂(multivariateGaussian 0 (overlapCovMatrix S n β D h)))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  simp only [hN, ↓reduceIte, sub_add_cancel]
  have hpow : (Real.sqrt (N : ℝ)) ^ (∑ pair : ReplicaPairs n, m pair) =
      (N : ℝ) ^ (((∑ pair : ReplicaPairs n, m pair : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hfun : (fun σ : Fin n → Config N S ↦
      ∏ pair : ReplicaPairs n, (rescaledOverlapVec N S n β D h σ pair) ^ m pair) =
      fun σ : Fin n → Config N S ↦
        (N : ℝ) ^ (((∑ pair : ReplicaPairs n, m pair : ℕ) : ℝ) / 2) *
          ∏ pair : ReplicaPairs n,
            (overlap pair.fst pair.snd σ - targetOverlap S β D h pair.fst pair.snd) ^ m pair := by
    ext σ
    simp only [rescaledOverlapVec_apply, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hpow]
  rw [hfun, integral_annealedMeasure_eq_nu, nu_const_mul]

/-! ### 6. Non-Vacuity Witness on Spin-1 Ghatak–Sherrington Model -/

private lemma singleSpinQuenched_spin1_var_pos (β D h p q η : ℝ) :
    0 < singleSpinQuenched (S := 1) (n := 1) β D h p q η
        (fun s ↦ (Spin.toReal (s 0) -
          singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s' ↦ Spin.toReal (s' 0))) ^ 2) := by
  let μ := singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s' ↦ Spin.toReal (s' 0))
  rw [singleSpinQuenched_def]
  refine div_pos ?_ (pow_pos (singleSpinPart_pos (S := 1) β D h p q η) 1)
  let s0 : Fin 1 → Spin 1 := fun _ ↦ ⟨(0 : ℤ), by simp⟩
  let s1 : Fin 1 → Spin 1 := fun _ ↦ ⟨(1 : ℤ), by simp⟩
  have hne : s0 ≠ s1 := by
    intro heq
    have := congrArg (fun f ↦ (f 0).1) heq
    norm_num [s0, s1] at this
  have hpair_sub : ({s0, s1} : Finset (Fin 1 → Spin 1)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun s : Fin 1 → Spin 1 ↦
      (Spin.toReal (s 0) - μ) ^ 2 * ∏ k : Fin 1, singleSpinWeight β D h p q η (s k))
    hpair_sub fun s _ _ ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ ↦ singleSpinWeight_nonneg _ _ _ _ _ _ _)
  have hw0 : 0 < ∏ k : Fin 1, singleSpinWeight β D h p q η (s0 k) :=
    Finset.prod_pos fun k _ ↦ singleSpinWeight_pos _ _ _ _ _ _ _
  have hw1 : 0 < ∏ k : Fin 1, singleSpinWeight β D h p q η (s1 k) :=
    Finset.prod_pos fun k _ ↦ singleSpinWeight_pos _ _ _ _ _ _ _
  have h01 : 0 < (Spin.toReal (s0 0) - μ) ^ 2 *
        (∏ k : Fin 1, singleSpinWeight β D h p q η (s0 k)) +
      (Spin.toReal (s1 0) - μ) ^ 2 *
        (∏ k : Fin 1, singleSpinWeight β D h p q η (s1 k)) := by
    have hs0 : Spin.toReal (s0 0) = 0 := by simp [s0, Spin.toReal_mk]
    have hs1 : Spin.toReal (s1 0) = 1 := by simp [s1, Spin.toReal_mk]
    rw [hs0, hs1]
    by_cases hμ : μ = 0
    · rw [hμ]; positivity
    · have h1 : 0 < (0 - μ) ^ 2 * (∏ k : Fin 1, singleSpinWeight β D h p q η (s0 k)) :=
        mul_pos (sq_pos_of_ne_zero (fun h0 ↦ hμ (by linarith))) hw0
      have h2 : 0 ≤ (1 - μ) ^ 2 * (∏ k : Fin 1, singleSpinWeight β D h p q η (s1 k)) :=
        mul_nonneg (sq_nonneg _) hw1.le
      linarith
  rw [Finset.sum_pair hne] at hsum_le
  exact lt_of_lt_of_le h01 hsum_le

private lemma constA_spin1_pos (β D h : ℝ) : 0 < constA 1 β D h := by
  rw [constA_def, nu0Fixed_def, nu0Single_def]
  let p := fixedPointP 1 β D h
  let q := fixedPointQ 1 β D h
  let f : ℝ → ℝ := fun η ↦
    (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
      (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2) ^ 2
  have hfun : (fun η : ℝ ↦ singleSpinQuenched (S := 1) (n := 4) β D h p q η
      (fun s ↦ (Spin.toReal (s 0) - Spin.toReal (s 2)) * (Spin.toReal (s 1) - Spin.toReal (s 3)) *
        (Spin.toReal (s 0) * Spin.toReal (s 1)))) = f := by
    ext η
    let e₁ : Fin 2 ↪ Fin 4 := ⟨![0, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let e₂ : Fin 2 ↪ Fin 4 := ⟨![1, 3], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    have hdisj : ∀ i j : Fin 2, e₁ i ≠ e₂ j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide
    have he10 : e₁ 0 = 0 := rfl
    have he11 : e₁ 1 = 2 := rfl
    have he20 : e₂ 0 = 1 := rfl
    have he21 : e₂ 1 = 3 := rfl
    let F2 : (Fin 2 → Spin 1) → ℝ := fun s ↦ (Spin.toReal (s 0) - Spin.toReal (s 1)) *
      Spin.toReal (s 0)
    have hrew : (fun s : Fin 4 → Spin 1 ↦
        (Spin.toReal (s 0) - Spin.toReal (s 2)) * (Spin.toReal (s 1) - Spin.toReal (s 3)) *
          (Spin.toReal (s 0) * Spin.toReal (s 1))) =
        fun s ↦ F2 (s ∘ e₁) * F2 (s ∘ e₂) := by
      ext s
      simp only [F2, Function.comp_apply, he10, he11, he20, he21]
      ring
    rw [hrew, singleSpinQuenched_mul_of_disjoint (S := 1) β D h p q η e₁ e₂ hdisj F2 F2]
    have hpair : singleSpinQuenched (S := 1) (n := 2) β D h p q η F2 =
        singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
          (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2 := by
      have hsub : F2 = fun s : Fin 2 → Spin 1 ↦
          (Spin.toReal (s 0)) ^ 2 - Spin.toReal (s 0) * Spin.toReal (s 1) :=
        funext fun s ↦ by dsimp only [F2]; ring
      rw [hsub, singleSpinQuenched_sub]
      let i0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      let i1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      have hsq1 : singleSpinQuenched (S := 1) (n := 2) β D h p q η
          (fun s ↦ (Spin.toReal (s 0)) ^ 2) =
          singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) :=
        singleSpinQuenched_reindex β D h p q η i0 (fun s ↦ (Spin.toReal (s 0)) ^ 2)
      have hmul1 : singleSpinQuenched (S := 1) (n := 2) β D h p q η
          (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) =
          singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0)) *
            singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0)) :=
        singleSpinQuenched_mul_of_disjoint β D h p q η i0 i1
          (fun _ _ ↦ by change (0 : Fin 2) ≠ 1; decide)
          (fun s ↦ Spin.toReal (s 0)) (fun s ↦ Spin.toReal (s 0))
      rw [hsq1, hmul1, sq]
    rw [hpair, ← sq]
  rw [hfun]
  have hf_cont : Continuous f := by
    have h1 := continuous_singleSpinQuenched (S := 1) (n := 1) β D h p q
      (fun s ↦ (Spin.toReal (s 0)) ^ 2)
    have h2 := continuous_singleSpinQuenched (S := 1) (n := 1) β D h p q
      (fun s ↦ Spin.toReal (s 0))
    exact (h1.sub (h2.pow 2)).pow 2
  have hf_pos : ∀ η : ℝ, 0 < f η := fun η ↦ by
    have hvar : singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
        (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2 =
        singleSpinQuenched (S := 1) (n := 1) β D h p q η
          (fun s ↦ (Spin.toReal (s 0) -
            singleSpinQuenched (S := 1) (n := 1) β D h p q η
              (fun s' ↦ Spin.toReal (s' 0))) ^ 2) := by
      let μ := singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s' ↦ Spin.toReal (s' 0))
      have hexp : (fun s : Fin 1 → Spin 1 ↦ (Spin.toReal (s 0) - μ) ^ 2) =
          fun s ↦ (Spin.toReal (s 0)) ^ 2 - 2 * μ * Spin.toReal (s 0) + μ ^ 2 :=
        funext fun s ↦ by ring
      rw [hexp, singleSpinQuenched_add, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
        singleSpinQuenched_const]
      dsimp only [μ]; ring
    exact sq_pos_of_pos (hvar ▸ singleSpinQuenched_spin1_var_pos β D h p q η)
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable 4 (Eventually.of_forall fun η ↦ ?_)
    have hb1 : |singleSpinQuenched (S := 1) (n := 1) β D h p q η
        (fun s ↦ Spin.toReal (s 0))| ≤ 1 := by
      refine abs_singleSpinQuenched_le_of_bdd _ _ _ _ _ _ fun s ↦ ?_
      simpa using Spin.abs_toReal_le (s 0)
    have hb2 : |singleSpinQuenched (S := 1) (n := 1) β D h p q η
        (fun s ↦ (Spin.toReal (s 0)) ^ 2)| ≤ 1 := by
      refine abs_singleSpinQuenched_le_of_bdd _ _ _ _ _ _ fun s ↦ ?_
      rw [abs_pow]
      have hs : |Spin.toReal (s 0)| ≤ 1 := by simpa using Spin.abs_toReal_le (s 0)
      nlinarith [abs_nonneg (Spin.toReal (s 0))]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hdiff : |singleSpinQuenched (S := 1) (n := 1) β D h p q η
        (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
        (singleSpinQuenched (S := 1) (n := 1) β D h p q η
          (fun s ↦ Spin.toReal (s 0))) ^ 2| ≤ 2 := by
      have hsq : |(singleSpinQuenched (S := 1) (n := 1) β D h p q η
          (fun s ↦ Spin.toReal (s 0))) ^ 2| ≤ 1 := by
        rw [abs_pow]
        nlinarith [abs_nonneg (singleSpinQuenched (S := 1) (n := 1) β D h p q η
          (fun s ↦ Spin.toReal (s 0)))]
      linarith [abs_sub (singleSpinQuenched (S := 1) (n := 1) β D h p q η
          (fun s ↦ (Spin.toReal (s 0)) ^ 2))
        ((singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2)]
    dsimp only [f]
    calc
      (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
          (singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ Spin.toReal (s 0))) ^ 2) ^ 2
          = |singleSpinQuenched (S := 1) (n := 1) β D h p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2) -
              (singleSpinQuenched (S := 1) (n := 1) β D h p q η
                (fun s ↦ Spin.toReal (s 0))) ^ 2| ^ 2 := (sq_abs _).symm
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = 4 := by norm_num
  exact (integral_pos_iff_support_of_nonneg (fun η ↦ sq_nonneg _) hf_int).mpr <| by
    have hsupp : Function.support f = Set.univ :=
      Set.eq_univ_of_forall fun η ↦ (hf_pos η).ne'
    rw [hsupp]
    simp

/-- **Non-vacuity witness** on the spin-$1$ ($S = 1$), $2$-replica ($n = 2$) Ghatak–Sherrington
model at positive high temperature $\beta = \beta'(1) / 2 \in (0, \beta'(1))$, $D = 0$, $h = 1$:
jointly satisfies the standing hypotheses, has strictly positive limiting overlap variance
`varA2 1 β 0 1 > 0`, and instantiates `lem_general`, `thm_main_betaPrime`, and `thm_main_clt`. -/
theorem nonvacuity_thm_main :
    ∃ β : ℝ, 0 < β ∧ β < betaPrime 1 ∧ 0 < varA2 1 β 0 1 ∧
      TendstoInDistribution (fun N ↦ rescaledBasisVec N 1 2 β 0 1) atTop
        (id : EuclideanSpace ℝ (BasisIdx 2) → EuclideanSpace ℝ (BasisIdx 2))
        (fun N ↦ jointGibbsMeasure N 1 2 β 0 1)
        (multivariateGaussian 0 (basisCovMatrix 1 2 β 0 1)) ∧
      TendstoInDistribution (fun N ↦ rescaledOverlapVec N 1 2 β 0 1) atTop
        (id : EuclideanSpace ℝ (ReplicaPairs 2) → EuclideanSpace ℝ (ReplicaPairs 2))
        (fun N ↦ annealedMeasure N 1 2 β 0 1)
        (multivariateGaussian 0 (overlapCovMatrix 1 2 β 0 1)) := by
  let β : ℝ := betaPrime 1 / 2
  have hβ_pos : 0 < β := half_pos (betaPrime_pos 1)
  have hβ_lt : β < betaPrime 1 := half_lt_self (betaPrime_pos 1)
  have hβ' : β < betaTilde 1 := hβ_lt.trans_le (betaPrime_le_betaTilde 1)
  have hvar : 0 < varA2 1 β 0 1 := by
    rw [varA2_def]
    have hden : 1 - β ^ 2 * constA 1 β 0 1 = constM3 1 β 0 1 := by
      rw [constM3_def, ← constA_eq_constF_sub_constG]
    rw [hden]
    exact div_pos (constA_spin1_pos β 0 1) (constM3_pos 1 0 1 hβ_pos.le hβ')
  exact ⟨β, hβ_pos, hβ_lt, hvar, lem_general 0 1 hβ_pos.le hβ_lt, thm_main_clt 0 1 hβ_pos.le hβ_lt⟩

end Papers.arxiv_2312_15774
