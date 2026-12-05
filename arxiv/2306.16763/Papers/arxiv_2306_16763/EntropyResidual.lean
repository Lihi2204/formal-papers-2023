module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.TransportPolytope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Entropy, KL Divergence, Diameter Bounds, Smoothness, and Stationarity Residual

Negative entropy, extended-valued Kullback–Leibler divergence, entropy-regularization error bounds,
transport polytope diameter bounds, block Lipschitz gradient smoothness with the block descent
lemma, and the stationarity residual function with its Lipschitz continuity bound.

## Main declarations

* `negEntropy`, `klDiv`, `klDiv_self`, `klDiv_eq_zero_iff`, `negEntropy_le_neg_one`,
  `negEntropy_outerProd_le`, `matInner_add_mul_negEntropy_eq_sparseEntropicObj`: negative entropy,
  extended-valued KL divergence, entropy bounds, and bridge to `Matrix.sparseEntropicObj`.
* `entropy_error_bounds`, `lemma_entropy_error_counterexample_nonunit`: entropy-regularization
  error bounds under unit marginal mass and counterexample without unit marginal mass.
* `diamBound`, `matNorm_le_diamBound`, `matNorm_sub_le_two_mul_diamBound`:
  transport polytope diameter bound on canonical `‖·‖` (`ℓ∞` sup-norm on `Fin k → ℝ`).
* `HasBlockLipschitzGrad`, `block_descent_lemma`, `blockResidual`, `totalResidual`,
  `totalResidual_eq_zero_iff`, `abs_blockResidual_sub_le`: block Lipschitz smoothness, block
  descent lemma, KKT stationarity residual, and Lipschitz bound for the residual function.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 2.2, Definition 1:
  `negEntropy`, `klDiv`, `klDiv_self`, `klDiv_eq_zero_iff`.
* Section 4, Assumption 1:
  `blockResidual`, `totalResidual`, `totalResidual_eq_zero_iff`, `HasBlockLipschitzGrad`,
  `block_descent_lemma`.
* Appendix A, Lemmas 1–3: `entropy_error_bounds`,
  `lemma_entropy_error_counterexample_nonunit`, `diamBound`, `matNorm_le_diamBound`,
  `matNorm_sub_le_two_mul_diamBound`, `abs_blockResidual_sub_le`.

## Formalization Notes

* In Appendix A, Lemma 1, the upper bound
  `0 ≤ ⟨W, T'' - T'⟩ ≤ -λ h(a bᵀ)` is stated without explicitly requiring unit marginal mass
  `∑ j, a j = ∑ k, b k = 1` (introduced later in Assumption 2). Without unit total mass, `-λ h(a
  bᵀ)` can be strictly
  negative; see `lemma_entropy_error_counterexample_nonunit`.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-! ### Negative entropy, KL divergence, and entropy bounds -/

section EntropyAndKL

variable {m n : ℕ}

/-- Negative entropy `h(T) = ∑ j, ∑ k, T j k * (log (T j k) - 1)` with `0 * log 0 = 0`. -/
noncomputable def negEntropy (T : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, ∑ k, T j k * (Real.log (T j k) - 1)

theorem negEntropy_def (T : Matrix (Fin m) (Fin n) ℝ) :
    negEntropy T = ∑ j, ∑ k, T j k * (Real.log (T j k) - 1) := rfl

@[simp, grind =]
theorem negEntropy_zero : negEntropy (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [negEntropy_def]

/-- Continuity of `negEntropy` on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem continuous_negEntropy : Continuous (negEntropy (m := m) (n := n)) := by
  have hfun : (negEntropy (m := m) (n := n)) =
      fun T ↦ ∑ j, ∑ k, (T j k * Real.log (T j k) - T j k) := by
    ext T; simp only [negEntropy_def]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]; fun_prop

/-- Exact bridge relating `⟨W, T⟩ + lam * negEntropy T` to `Matrix.sparseEntropicObj` for any
feasible sparse transport plan `T ∈ Matrix.sparseTransportPolytope S a b`. -/
theorem matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub
    {S : Finset (Fin m × Fin n)} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b)
    (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    matInner W T + lam * negEntropy T = Matrix.sparseEntropicObj S lam W T - lam * ∑ j, a j := by
  rw [Matrix.sparseEntropicObj_eq_add, matInner_def, negEntropy_def]
  have hW : ∑ j, ∑ k, W j k * T j k = ∑ p ∈ S, W p.1 p.2 * T p.1 p.2 := by
    simpa only [mul_comm] using
      (Matrix.sum_eq_sum_sum_of_support hT.2.2 (fun p : Fin m × Fin n ↦ W p.1 p.2)).symm
  have hlog : ∑ j, ∑ k, T j k * Real.log (T j k) = ∑ p ∈ S, T p.1 p.2 * Real.log (T p.1 p.2) :=
    (Matrix.sum_eq_sum_sum_of_support hT.2.2 (fun p : Fin m × Fin n ↦ Real.log (T p.1 p.2))).symm
  have hneg : ∑ j, ∑ k, T j k * (Real.log (T j k) - 1) =
      (∑ j, ∑ k, T j k * Real.log (T j k)) - ∑ j, ∑ k, T j k := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hW, hneg, hlog, hT.2.1.sum_sum_eq]; ring

/-- Exact bridge relating `⟨W, T⟩ + lam * negEntropy T` to
`Matrix.sparseEntropicObj S lam W T - lam` for unit-mass marginals `∑ j, a j = 1`. -/
theorem matInner_add_mul_negEntropy_eq_sparseEntropicObj
    {S : Finset (Fin m × Fin n)} {a : Fin m → ℝ} {b : Fin n → ℝ} (ha1 : ∑ j, a j = 1)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ Matrix.sparseTransportPolytope S a b)
    (W : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    matInner W T + lam * negEntropy T = Matrix.sparseEntropicObj S lam W T - lam := by
  rw [matInner_add_mul_negEntropy_eq_sparseEntropicObj_sub hT W lam, ha1, mul_one]

/-- Extended-valued Kullback–Leibler divergence `KL(T; T')` between `m × n` matrices: `⊤` if some
entry has `T j k > 0` and `T' j k = 0`, and otherwise
`ENNReal.ofReal (∑ j, ∑ k, (T j k * (log (T j k) - log (T' j k)) - (T j k - T' j k)))`. -/
noncomputable def klDiv (T T' : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ j k, 0 < T j k ∧ T' j k = 0 then ⊤
  else ENNReal.ofReal
    (∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (T' j k)) - (T j k - T' j k)))

theorem klDiv_def (T T' : Matrix (Fin m) (Fin n) ℝ) :
    klDiv T T' = (by
      classical
      exact if ∃ j k, 0 < T j k ∧ T' j k = 0 then ⊤
      else ENNReal.ofReal
        (∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (T' j k)) - (T j k - T' j k)))) := rfl

@[simp, grind =]
theorem klDiv_self (T : Matrix (Fin m) (Fin n) ℝ) : klDiv T T = 0 := by
  classical
  have hno : ¬ ∃ j k, 0 < T j k ∧ T j k = 0 := by rintro ⟨j, k, hpos, h0⟩; linarith
  simp [klDiv_def, hno]

/-- Characterization of when `klDiv T T' = ⊤`. -/
theorem klDiv_eq_top_iff (T T' : Matrix (Fin m) (Fin n) ℝ) :
    klDiv T T' = ⊤ ↔ ∃ j k, 0 < T j k ∧ T' j k = 0 := by
  classical
  by_cases h : ∃ j k, 0 < T j k ∧ T' j k = 0 <;> simp [klDiv_def, h]

/-- For nonnegative `T`, `klDiv T T'` is finite iff `T` vanishes wherever `T'` vanishes. -/
theorem klDiv_ne_top_iff {T T' : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ j k, 0 ≤ T j k) :
    klDiv T T' ≠ ⊤ ↔ ∀ j k, T' j k = 0 → T j k = 0 := by
  rw [ne_eq, klDiv_eq_top_iff]
  push Not
  refine ⟨fun h j k h0 ↦ le_antisymm ?_ (hT j k), fun h j k hpos h0 ↦ by linarith [h j k h0]⟩
  by_contra hlt
  exact (h j k (not_le.1 hlt)) h0

private lemma kl_term_ge_sq_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsupp : y = 0 → x = 0) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ x * (Real.log x - Real.log y) - (x - y) := by
  rcases hy.eq_or_lt with rfl | hypos
  · simp [hsupp rfl]
  · linarith [TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hypos hx]

/-- Explicit `ENNReal.ofReal` formula for `klDiv T T'` when `T` vanishes wherever `T'` vanishes. -/
theorem klDiv_eq_ofReal_of_support {T T' : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : ∀ j k, T' j k = 0 → T j k ≤ 0) :
    klDiv T T' = ENNReal.ofReal
      (∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (T' j k)) - (T j k - T' j k))) := by
  classical
  have hno : ¬ ∃ j k, 0 < T j k ∧ T' j k = 0 := by
    rintro ⟨j, k, hpos, h0⟩; linarith [hsupp j k h0]
  simp [klDiv_def, hno]

/-- Explicit real-value evaluation of `(klDiv T T').toReal` for nonnegative matrices with
support containment `T' j k = 0 → T j k = 0`. -/
theorem klDiv_toReal_eq_of_support {T T' : Matrix (Fin m) (Fin n) ℝ}
    (hT : ∀ j k, 0 ≤ T j k) (hT' : ∀ j k, 0 ≤ T' j k)
    (hsupp : ∀ j k, T' j k = 0 → T j k = 0) :
    (klDiv T T').toReal =
      ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (T' j k)) - (T j k - T' j k)) := by
  rw [klDiv_eq_ofReal_of_support (fun j k h0 ↦ (hsupp j k h0).le), ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    (sq_nonneg _).trans (kl_term_ge_sq_sqrt (hT j k) (hT' j k) (hsupp j k))

/-- For nonnegative matrices `T, T'`, `klDiv T T' = 0` iff `T = T'`. -/
theorem klDiv_eq_zero_iff {T T' : Matrix (Fin m) (Fin n) ℝ}
    (hT : ∀ j k, 0 ≤ T j k) (hT' : ∀ j k, 0 ≤ T' j k) :
    klDiv T T' = 0 ↔ T = T' := by
  constructor
  · intro h0
    have hfin : klDiv T T' ≠ ⊤ := by rw [h0]; exact ENNReal.zero_ne_top
    have hsupp : ∀ j k, T' j k = 0 → T j k = 0 := (klDiv_ne_top_iff hT).1 hfin
    have hsum_zero :
        ∑ j, ∑ k, (T j k * (Real.log (T j k) - Real.log (T' j k)) - (T j k - T' j k)) = 0 := by
      rw [← klDiv_toReal_eq_of_support hT hT' hsupp, h0, ENNReal.toReal_zero]
    have hsq_le : ∑ j, ∑ k, (Real.sqrt (T j k) - Real.sqrt (T' j k)) ^ 2 ≤ 0 := by
      rw [← hsum_zero]
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        kl_term_ge_sq_sqrt (hT j k) (hT' j k) (hsupp j k)
    have hsq_eq : ∑ j, ∑ k, (Real.sqrt (T j k) - Real.sqrt (T' j k)) ^ 2 = 0 :=
      le_antisymm hsq_le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (Real.sqrt (T j k) - Real.sqrt (T' j k))).1 hsq_eq
    ext j k
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sq_nonneg (Real.sqrt (T j k') - Real.sqrt (T' j k'))).1
      (hrow j (Finset.mem_univ j)) k (Finset.mem_univ k)
    have hsqrt : Real.sqrt (T j k) = Real.sqrt (T' j k) := sub_eq_zero.1 (sq_eq_zero_iff.1 hjk)
    rw [← Real.sq_sqrt (hT j k), ← Real.sq_sqrt (hT' j k), hsqrt]
  · rintro rfl; exact klDiv_self T

/-- For any unit-mass transport plan `T ∈ transportPolytope a b` (`∑ j, a j = 1`),
`negEntropy T ≤ -1`. -/
theorem negEntropy_le_neg_one {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha1 : ∑ j, a j = 1) {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ transportPolytope a b) :
    negEntropy T ≤ -1 := by
  have hTnn := (mem_transportPolytope_iff.1 hT).1
  have hTm := (mem_transportPolytope_iff.1 hT).2
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    rw [← ((Matrix.hasMarginals_def T a b).1 hTm).1 j]
    exact Finset.sum_nonneg fun k _ ↦ hTnn j k
  have hle_one : ∀ j k, T j k ≤ 1 := fun j k ↦
    ((hTm.apply_le hTnn j k).1).trans
      ((Finset.single_le_sum (fun j' _ ↦ ha_nn j') (Finset.mem_univ j)).trans_eq ha1)
  have hterm : ∀ j k, T j k * (Real.log (T j k) - 1) ≤ -T j k := fun j k ↦ by
    rcases (hTnn j k).eq_or_lt with h0 | hpos
    · simp [← h0]
    · nlinarith [Real.log_nonpos hpos.le (hle_one j k)]
  calc negEntropy T = ∑ j, ∑ k, T j k * (Real.log (T j k) - 1) := negEntropy_def T
    _ ≤ ∑ j, ∑ k, (-T j k) := Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
    _ = -∑ j, ∑ k, T j k := by simp only [Finset.sum_neg_distrib]
    _ = -1 := by rw [hTm.sum_sum_eq, ha1]

/-- For any unit-mass transport plan `T ∈ transportPolytope a b`, `negEntropy T ≤ 0`. -/
theorem negEntropy_nonpos {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha1 : ∑ j, a j = 1) {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ transportPolytope a b) :
    negEntropy T ≤ 0 :=
  (negEntropy_le_neg_one ha1 hT).trans (by norm_num)

/-- Additive decomposition of `negEntropy (outerProd a b)` for unit-mass marginals. -/
theorem negEntropy_outerProd_eq {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1) :
    negEntropy (outerProd a b) =
      (∑ j, a j * Real.log (a j)) + (∑ k, b k * Real.log (b k)) - 1 := by
  have hprod : ∑ j, ∑ k, a j * b k * Real.log (a j * b k) =
      (∑ j, a j * Real.log (a j)) + (∑ k, b k * Real.log (b k)) := by
    have hcell : ∀ j k, a j * b k * Real.log (a j * b k) =
        (a j * Real.log (a j)) * b k + a j * (b k * Real.log (b k)) := fun j k ↦ by
      by_cases haj : a j = 0
      · simp [haj]
      · by_cases hbk : b k = 0
        · simp [hbk]
        · rw [Real.log_mul haj hbk]; ring
    simp_rw [hcell, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.mul_sum, hb1, mul_one]
    · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ha1, one_mul]
  have hsum : ∑ j, ∑ k, a j * b k = 1 := by simp_rw [← Finset.mul_sum, hb1, mul_one, ha1]
  rw [negEntropy_def]
  simp only [outerProd_apply, mul_sub, mul_one, Finset.sum_sub_distrib, hprod, hsum]

/-- Product-plan lower bound on negative entropy: for nonnegative unit-mass marginals `a, b` and
any `T ∈ transportPolytope a b`, `negEntropy (outerProd a b) ≤ negEntropy T`. -/
theorem negEntropy_outerProd_le {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k) (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ transportPolytope a b) :
    negEntropy (outerProd a b) ≤ negEntropy T := by
  have hTnn := (mem_transportPolytope_iff.1 hT).1
  have hTm := (mem_transportPolytope_iff.1 hT).2
  have hP := outerProd_mem_transportPolytope ha hb ha1 hb1
  have hPnn := (mem_transportPolytope_iff.1 hP).1
  have hPm := (mem_transportPolytope_iff.1 hP).2
  have hsupp : ∀ j k, outerProd a b j k = 0 → T j k = 0 := fun j k h0 ↦ by
    rw [outerProd_apply, mul_eq_zero] at h0
    rcases h0 with haj | hbk
    · exact le_antisymm ((hTm.apply_le hTnn j k).1.trans_eq haj) (hTnn j k)
    · exact le_antisymm ((hTm.apply_le hTnn j k).2.trans_eq hbk) (hTnn j k)
  have hmass : ∑ j, ∑ k, T j k = ∑ j, ∑ k, outerProd a b j k := by
    rw [hTm.sum_sum_eq, hPm.sum_sum_eq]
  have hrel_nn : 0 ≤ Matrix.relEntropy T (outerProd a b) :=
    Matrix.relEntropy_nonneg_of_nonneg hTnn hPnn hsupp hmass
  have hlogT : ∑ j, ∑ k, T j k * Real.log (outerProd a b j k) =
      (∑ j, a j * Real.log (a j)) + (∑ k, b k * Real.log (b k)) := by
    have hcell : ∀ j k, T j k * Real.log (outerProd a b j k) =
        T j k * (Real.log (a j) + Real.log (b k)) := fun j k ↦ by
      by_cases h0 : outerProd a b j k = 0
      · simp [hsupp j k h0]
      · rw [outerProd_apply] at h0 ⊢
        rw [Real.log_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    simp_rw [hcell]
    exact hTm.sum_sum_mul_add (fun j ↦ Real.log (a j)) (fun k ↦ Real.log (b k))
  have hdiff : negEntropy T - negEntropy (outerProd a b) = Matrix.relEntropy T (outerProd a b) := by
    rw [negEntropy_def, negEntropy_outerProd_eq ha1 hb1, Matrix.relEntropy_def]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hTm.sum_sum_eq, ha1, hlogT]; ring
  linarith

/-- **Entropy-regularization error bounds**: for `0 < lam`, nonnegative unit-mass marginals `a, b`,
and sparse support `S`, if `T'` minimizes `matInner W` and `T''` minimizes
`T ↦ matInner W T + lam * negEntropy T` over `Matrix.sparseTransportPolytope S a b`, then
`0 ≤ matInner W (T'' - T') ≤ -lam * negEntropy (outerProd a b)`. -/
theorem entropy_error_bounds {S : Finset (Fin m × Fin n)} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k)
    (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1) (W : Matrix (Fin m) (Fin n) ℝ)
    {T' T'' : Matrix (Fin m) (Fin n) ℝ}
    (hT'mem : T' ∈ Matrix.sparseTransportPolytope S a b)
    (hT'min : IsMinOn (matInner W) (Matrix.sparseTransportPolytope S a b) T')
    (hT''mem : T'' ∈ Matrix.sparseTransportPolytope S a b)
    (hT''min : IsMinOn (fun T ↦ matInner W T + lam * negEntropy T)
      (Matrix.sparseTransportPolytope S a b) T'') :
    0 ≤ matInner W (T'' - T') ∧ matInner W (T'' - T') ≤ -lam * negEntropy (outerProd a b) := by
  have hlow : matInner W T' ≤ matInner W T'' := isMinOn_iff.1 hT'min T'' hT''mem
  have hreg : matInner W T'' + lam * negEntropy T'' ≤ matInner W T' + lam * negEntropy T' :=
    isMinOn_iff.1 hT''min T' hT'mem
  have hT'ent : negEntropy T' ≤ 0 :=
    negEntropy_nonpos ha1 (sparseTransportPolytope_subset_transportPolytope S a b hT'mem)
  have hT''ent : negEntropy (outerProd a b) ≤ negEntropy T'' :=
    negEntropy_outerProd_le ha hb ha1 hb1
      (sparseTransportPolytope_subset_transportPolytope S a b hT''mem)
  rw [matInner_sub_right]
  exact ⟨by linarith, by nlinarith⟩

/-- **Counterexample without unit marginal mass**: for `a = b = ![2, 2]`, `W = 0`, `lam = 1`,
`S = Finset.univ`, the uniform matrix `T' = T'' = 1` minimizes both the unregularized and
entropy-regularized problems on `Matrix.sparseTransportPolytope S a b`, yet
`-lam * negEntropy (outerProd a b) < 0`, so `matInner W (T'' - T') ≤ -lam * negEntropy ...`
fails. -/
theorem lemma_entropy_error_counterexample_nonunit :
    let a : Fin 2 → ℝ := ![2, 2]
    let b : Fin 2 → ℝ := ![2, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0
    let lam : ℝ := 1
    let S : Finset (Fin 2 × Fin 2) := Finset.univ
    let T0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    0 < lam ∧ (∀ j, 0 ≤ a j) ∧ (∀ k, 0 ≤ b k) ∧ (∑ j, a j = ∑ k, b k) ∧
      T0 ∈ Matrix.sparseTransportPolytope S a b ∧
      IsMinOn (matInner W) (Matrix.sparseTransportPolytope S a b) T0 ∧
      IsMinOn (fun T ↦ matInner W T + lam * negEntropy T)
        (Matrix.sparseTransportPolytope S a b) T0 ∧
      -lam * negEntropy (outerProd a b) < 0 ∧
      ¬ (matInner W (T0 - T0) ≤ -lam * negEntropy (outerProd a b)) := by
  intro a b W lam S T0
  have hT0mem : T0 ∈ Matrix.sparseTransportPolytope S a b := by
    refine Matrix.mem_sparseTransportPolytope_iff.2 ⟨fun _ _ ↦ by norm_num [T0],
      (Matrix.hasMarginals_def T0 a b).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩,
      fun _ _ h ↦ absurd (Finset.mem_univ _) h⟩
    · fin_cases j <;> simp [T0, a]
    · fin_cases k <;> simp [T0, b]
  have hT0min_reg : IsMinOn (fun T ↦ matInner W T + lam * negEntropy T)
      (Matrix.sparseTransportPolytope S a b) T0 := isMinOn_iff.2 fun T hT ↦ by
    simp only [W, lam, matInner_zero_left, zero_add, one_mul, negEntropy_def]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hge := Real.mul_log_sub_mul_log_ge zero_lt_one (hT.1 j k)
    simp only [T0, Matrix.of_apply, Real.log_one, mul_zero, sub_zero, zero_add, mul_one] at hge ⊢
    linarith
  have hexp_lt : Real.exp 1 < 4 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have hexp_half_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hlt2 : Real.exp (1 / 2) < 2 := by
      have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      rw [hinv] at hhalf
      have hmul := mul_lt_mul_of_pos_right hhalf hexp_half_pos
      rw [inv_mul_cancel₀ hexp_half_pos.ne'] at hmul; linarith
    calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
      _ < 2 * 2 := mul_lt_mul'' hlt2 hlt2 hexp_half_pos.le hexp_half_pos.le
      _ = 4 := by norm_num
  have hlog4 : 1 < Real.log 4 := Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hneg_lt : -lam * negEntropy (outerProd a b) < 0 := by
    have hval : negEntropy (outerProd a b) = 16 * (Real.log 4 - 1) := by
      simp only [negEntropy_def, outerProd_apply, Fin.sum_univ_two, a, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring
    rw [hval]; dsimp only [lam]; linarith
  refine ⟨by norm_num [lam], fun j ↦ by fin_cases j <;> norm_num [a],
    fun k ↦ by fin_cases k <;> norm_num [b], by simp [a, b, Fin.sum_univ_two], hT0mem,
    isMinOn_iff.2 fun _ _ ↦ by simp [W], hT0min_reg, hneg_lt, ?_⟩
  simp only [W, sub_self, matInner_zero_left]; linarith

end EntropyAndKL

/-! ### Transport polytope diameter bound -/

section DiameterBound

/-- Sum-of-squares bound `∑ j, (v j) ^ 2 ≤ k * ‖v‖ ^ 2` for the `ℓ∞` norm on `Fin k → ℝ`. -/
theorem sum_sq_le_card_mul_norm_sq {k : ℕ} (v : Fin k → ℝ) :
    ∑ j : Fin k, (v j) ^ 2 ≤ (k : ℝ) * ‖v‖ ^ 2 := by
  calc ∑ j : Fin k, (v j) ^ 2
      = ∑ j : Fin k, ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _j : Fin k, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = (k : ℝ) * ‖v‖ ^ 2 := by simp

/-- Left multiplication by a diagonal matrix scales Frobenius norm by at most `‖d‖`. -/
theorem matNorm_diagonal_mul_le {m n : ℕ} (d : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm (Matrix.diagonal d * A) ≤ ‖d‖ * matNorm A := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg d) (matNorm_nonneg A))
  rw [mul_pow, matNorm_sq, matNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdj : (d j) ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [← sq_abs (d j), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d j) 2
  rw [Matrix.diagonal_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hdj (sq_nonneg _)

/-- Radius bound `d(a, b) = min (√m * ‖a‖) (√n * ‖b‖)` for the transport polytope `U(a, b)`. -/
noncomputable def diamBound {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  min (Real.sqrt m * ‖a‖) (Real.sqrt n * ‖b‖)

theorem diamBound_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    diamBound a b = min (Real.sqrt m * ‖a‖) (Real.sqrt n * ‖b‖) := rfl

/-- Nonnegativity of `diamBound`. -/
theorem diamBound_nonneg {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : 0 ≤ diamBound a b :=
  le_min (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b))

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

/-- Every matrix `T ∈ transportPolytope a b` has Frobenius norm at most `diamBound a b`. -/
theorem matNorm_le_diamBound {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ transportPolytope a b) :
    matNorm T ≤ diamBound a b := by
  have hTnn := (mem_transportPolytope_iff.1 hT).1
  have hTm' := (Matrix.hasMarginals_def T a b).1 (mem_transportPolytope_iff.1 hT).2
  rw [diamBound_def, le_min_iff]
  constructor
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg a))
    rw [matNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ j, ∑ k, (T j k) ^ 2
        ≤ ∑ j, (∑ k, T j k) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sum_sq_le_sq_sum_of_nonneg fun k _ ↦ hTnn j k
      _ = ∑ j, (a j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hTm'.1 j]
      _ ≤ (m : ℝ) * ‖a‖ ^ 2 := sum_sq_le_card_mul_norm_sq a
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg b))
    rw [matNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_comm]
    calc ∑ k, ∑ j, (T j k) ^ 2
        ≤ ∑ k, (∑ j, T j k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hTnn j k
      _ = ∑ k, (b k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by rw [hTm'.2 k]
      _ ≤ (n : ℝ) * ‖b‖ ^ 2 := sum_sq_le_card_mul_norm_sq b

/-- **Transport polytope diameter bound**: for any `T, T' ∈ transportPolytope a b`,
`matNorm (T - T') ≤ 2 * diamBound a b`. -/
theorem matNorm_sub_le_two_mul_diamBound {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {T T' : Matrix (Fin m) (Fin n) ℝ} (hT : T ∈ transportPolytope a b)
    (hT' : T' ∈ transportPolytope a b) :
    matNorm (T - T') ≤ 2 * diamBound a b := by
  linarith [matNorm_sub_le T T', matNorm_le_diamBound hT, matNorm_le_diamBound hT']

end DiameterBound

/-! ### Block Lipschitz smoothness, descent lemma, and stationarity residual -/

section SmoothnessAndResidual

variable {N : ℕ} {m n : Fin N → ℕ}

/-- Block Lipschitz smoothness over `multiTransportPolytope a b`: `0 ≤ L`, Fréchet
differentiability of `f ∘ blockEquivEuclidean.symm` on `multiTransportPolytope a b` with gradient
`grad`, and block gradient Lipschitz bound `matNorm (grad i X - grad i X') ≤ L * blockNorm (X - X')`
for all `i` and all `X, X' ∈ multiTransportPolytope a b`. -/
def HasBlockLipschitzGrad (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (L : ℝ)
    (f : BlockMatrix m n → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ) : Prop :=
  0 ≤ L ∧
  (∀ X ∈ multiTransportPolytope a b,
    HasFDerivAt (f ∘ blockEquivEuclidean.symm)
      (innerSL ℝ (blockEquivEuclidean (fun i ↦ grad i X)))
      (blockEquivEuclidean X)) ∧
  ∀ i, ∀ X ∈ multiTransportPolytope a b, ∀ X' ∈ multiTransportPolytope a b,
    matNorm (grad i X - grad i X') ≤ L * blockNorm (X - X')

theorem hasBlockLipschitzGrad_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (L : ℝ)
    (f : BlockMatrix m n → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ) :
    HasBlockLipschitzGrad a b L f grad =
      (0 ≤ L ∧
      (∀ X ∈ multiTransportPolytope a b,
        HasFDerivAt (f ∘ blockEquivEuclidean.symm)
          (innerSL ℝ (blockEquivEuclidean (fun i ↦ grad i X)))
          (blockEquivEuclidean X)) ∧
      ∀ i, ∀ X ∈ multiTransportPolytope a b, ∀ X' ∈ multiTransportPolytope a b,
        matNorm (grad i X - grad i X') ≤ L * blockNorm (X - X')) := rfl

@[simp, grind =]
theorem hasBlockLipschitzGrad_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {L : ℝ}
    {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ} :
    HasBlockLipschitzGrad a b L f grad ↔
      0 ≤ L ∧
      (∀ X ∈ multiTransportPolytope a b,
        HasFDerivAt (f ∘ blockEquivEuclidean.symm)
          (innerSL ℝ (blockEquivEuclidean (fun i ↦ grad i X)))
          (blockEquivEuclidean X)) ∧
      ∀ i, ∀ X ∈ multiTransportPolytope a b, ∀ X' ∈ multiTransportPolytope a b,
        matNorm (grad i X - grad i X') ≤ L * blockNorm (X - X') := Iff.rfl

/-- **Block Descent Lemma**: under `HasBlockLipschitzGrad a b L f grad`, for feasible `X, X'`
differing only in block `i`,
`f X' ≤ f X + matInner (grad i X) (X' i - X i) + (L / 2) * (matNorm (X' i - X i)) ^ 2`. -/
theorem block_descent_lemma {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {L : ℝ}
    {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {X X' : BlockMatrix m n}
    (hX : X ∈ multiTransportPolytope a b) (hX' : X' ∈ multiTransportPolytope a b)
    {i : Fin N} (hdiff : ∀ j, j ≠ i → X' j = X j) :
    f X' ≤ f X + matInner (grad i X) (X' i - X i) + (L / 2) * (matNorm (X' i - X i)) ^ 2 := by
  let seg : ℝ → BlockMatrix m n := fun s ↦ (1 - s) • X + s • X'
  let γ : ℝ → BlockEuclidean m n := fun s ↦ blockEquivEuclidean (seg s)
  let φ : ℝ → ℝ := fun s ↦ (f ∘ blockEquivEuclidean.symm) (γ s)
  let φ' : ℝ → ℝ := fun s ↦ matInner (grad i (seg s)) (X' i - X i)
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ multiTransportPolytope a b := fun s hs ↦
    convex_multiTransportPolytope a b hX hX' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg_eq : ∀ s : ℝ, seg s = X + s • (X' - X) := fun s ↦ by
    dsimp only [seg]; rw [sub_smul, one_smul, smul_sub]; abel
  have hγ_eq : γ = fun s ↦ blockEquivEuclidean X + s • blockEquivEuclidean (X' - X) := by
    ext s; simp only [γ, hseg_eq, map_add, map_smul]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (blockEquivEuclidean (X' - X)) s := fun s ↦ by
    rw [hγ_eq]
    simpa using ((hasDerivAt_id s).smul_const (blockEquivEuclidean (X' - X))).const_add
      (blockEquivEuclidean X)
  have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    refine ((hL.2.1 (seg s) (hseg_mem s hs)).comp_hasDerivAt s (hγ_deriv s)).congr_deriv ?_
    simp only [innerSL_apply_apply, inner_blockEquivEuclidean]
    rw [blockInner_def]; simp only [Pi.sub_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hdiff j hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hnorm_diff : blockNorm (X' - X) = matNorm (X' i - X i) :=
    blockNorm_eq_matNorm_of_single fun j hj ↦ by simp [hdiff j hj]
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one, Metric.continuousOn_iff]
    intro s hs ε hε
    let K : ℝ := L * (matNorm (X' i - X i)) ^ 2
    have hK_nn : 0 ≤ K := mul_nonneg hL.1 (sq_nonneg _)
    refine ⟨ε / (K + 1), div_pos hε (by linarith), fun t ht hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hseg_sub : seg t - seg s = (t - s) • (X' - X) := by
      rw [hseg_eq t, hseg_eq s]; simp only [add_sub_add_left_eq_sub, sub_smul]
    have hlip := hL.2.2 i (seg t) (hseg_mem t ht) (seg s) (hseg_mem s hs)
    rw [hseg_sub, blockNorm_smul, hnorm_diff] at hlip
    have hbound : |φ' t - φ' s| ≤ K * |t - s| := by
      dsimp only [φ', K]; rw [← matInner_sub_left]
      calc |matInner (grad i (seg t) - grad i (seg s)) (X' i - X i)|
          ≤ matNorm (grad i (seg t) - grad i (seg s)) * matNorm (X' i - X i) :=
            abs_matInner_le_matNorm_mul _ _
        _ ≤ (L * (|t - s| * matNorm (X' i - X i))) * matNorm (X' i - X i) :=
            mul_le_mul_of_nonneg_right hlip (matNorm_nonneg _)
        _ = L * (matNorm (X' i - X i)) ^ 2 * |t - s| := by ring
    have h1 : K * |t - s| ≤ (K + 1) * |t - s| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (K + 1) * |t - s| < (K + 1) * (ε / (K + 1)) :=
      mul_lt_mul_of_pos_left hst (by linarith)
    rw [mul_div_cancel₀ _ (by linarith)] at h2
    exact hbound.trans_lt (h1.trans_lt h2)
  have hftc : ∫ s in (0 : ℝ)..1, φ' s = f X' - f X := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_cont.intervalIntegrable
    have h0 : φ 0 = f X := by dsimp only [φ, γ, seg]; simp
    have h1 : φ 1 = f X' := by dsimp only [φ, γ, seg]; simp
    rw [h, h1, h0]
  let g : ℝ → ℝ := fun s ↦ matInner (grad i X) (X' i - X i) + s * (L * (matNorm (X' i - X i)) ^ 2)
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ' s ≤ g s := fun s hs ↦ by
    have hlip := hL.2.2 i (seg s) (hseg_mem s hs) X hX
    have hsub : seg s - X = s • (X' - X) := by rw [hseg_eq s, add_sub_cancel_left]
    rw [hsub, blockNorm_smul, abs_of_nonneg hs.1, hnorm_diff] at hlip
    have hinner : matInner (grad i (seg s) - grad i X) (X' i - X i) ≤
        s * (L * (matNorm (X' i - X i)) ^ 2) := by
      calc matInner (grad i (seg s) - grad i X) (X' i - X i)
          ≤ matNorm (grad i (seg s) - grad i X) * matNorm (X' i - X i) :=
            matInner_le_matNorm_mul _ _
        _ ≤ (L * (s * matNorm (X' i - X i))) * matNorm (X' i - X i) :=
            mul_le_mul_of_nonneg_right hlip (matNorm_nonneg _)
        _ = s * (L * (matNorm (X' i - X i)) ^ 2) := by ring
    dsimp only [φ', g]; rw [matInner_sub_left] at hinner; linarith
  have hint_le : ∫ s in (0 : ℝ)..1, φ' s ≤ ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_mono_on zero_le_one hφ'_cont.intervalIntegrable
      ((by fun_prop : Continuous g).intervalIntegrable 0 1) hmono
  have hg_val : ∫ s in (0 : ℝ)..1, g s =
      matInner (grad i X) (X' i - X i) + (L / 2) * (matNorm (X' i - X i)) ^ 2 := by
    have hderiv_G : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * matInner (grad i X) (X' i - X i) +
          (t ^ 2 / 2) * (L * (matNorm (X' i - X i)) ^ 2)) (g s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * matInner (grad i X) (X' i - X i))
          (matInner (grad i X) (X' i - X i)) s := by
        simpa using (hasDerivAt_id s).mul_const (matInner (grad i X) (X' i - X i))
      have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * (L * (matNorm (X' i - X i)) ^ 2))
          (s * (L * (matNorm (X' i - X i)) ^ 2)) s :=
        (((hasDerivAt_pow 2 s).div_const 2).mul_const
          (L * (matNorm (X' i - X i)) ^ 2)).congr_deriv (by ring)
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G
      ((by fun_prop : Continuous g).intervalIntegrable 0 1)]
    ring
  linarith

/-- Attainment of the minimum of a linear functional `T ↦ matInner W T` on any nonempty sparse
transport polytope. -/
theorem exists_isMinOn_linear_sparseTransportPolytope {m' n' : ℕ}
    {S : Finset (Fin m' × Fin n')} {a : Fin m' → ℝ} {b : Fin n' → ℝ}
    (hne : (Matrix.sparseTransportPolytope S a b).Nonempty)
    (W : Matrix (Fin m') (Fin n') ℝ) :
    ∃ T ∈ Matrix.sparseTransportPolytope S a b,
      IsMinOn (matInner W) (Matrix.sparseTransportPolytope S a b) T :=
  (Matrix.isCompact_sparseTransportPolytope S a b).exists_isMinOn hne
    (continuous_matInner_right W).continuousOn

/-- Attainment of the minimum of `T ↦ matInner W T` on any nonempty transport polytope. -/
theorem exists_isMinOn_linear_transportPolytope {m' n' : ℕ}
    {a : Fin m' → ℝ} {b : Fin n' → ℝ} (hne : (transportPolytope a b).Nonempty)
    (W : Matrix (Fin m') (Fin n') ℝ) :
    ∃ T ∈ transportPolytope a b, IsMinOn (matInner W) (transportPolytope a b) T :=
  (isCompact_transportPolytope a b).exists_isMinOn hne (continuous_matInner_right W).continuousOn

/-- Block stationarity residual `R_i(X) = sup_{T ∈ U(a_i, b_i)} ⟨∇_i f(X), X_i - T⟩`. -/
noncomputable def blockResidual (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (i : Fin N) (X : BlockMatrix m n) : ℝ :=
  sSup ((fun T ↦ matInner (grad i X) (X i - T)) '' transportPolytope (a i) (b i))

theorem blockResidual_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (i : Fin N) (X : BlockMatrix m n) :
    blockResidual a b grad i X =
      sSup ((fun T ↦ matInner (grad i X) (X i - T)) '' transportPolytope (a i) (b i)) := rfl

/-- Total stationarity residual `R(X) = ∑ i, R_i(X)`. -/
noncomputable def totalResidual (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (X : BlockMatrix m n) : ℝ :=
  ∑ i, blockResidual a b grad i X

theorem totalResidual_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (X : BlockMatrix m n) :
    totalResidual a b grad X = ∑ i, blockResidual a b grad i X := rfl

/-- Evaluation of `blockResidual` at any linear minimizer `Tbar` over
`transportPolytope (a i) (b i)`. -/
theorem blockResidual_eq_of_isMinOn {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {i : Fin N} {X : BlockMatrix m n} {Tbar : Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hmem : Tbar ∈ transportPolytope (a i) (b i))
    (hmin : IsMinOn (matInner (grad i X)) (transportPolytope (a i) (b i)) Tbar) :
    blockResidual a b grad i X = matInner (grad i X) (X i - Tbar) := by
  rw [blockResidual_def]
  refine IsGreatest.csSup_eq ⟨⟨Tbar, hmem, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  dsimp only; rw [matInner_sub_right, matInner_sub_right]
  linarith [isMinOn_iff.1 hmin T hT]

/-- Decomposition of `blockResidual` as `⟨grad i X, X i⟩ - inf_{T ∈ U(a_i, b_i)} ⟨grad i X, T⟩`. -/
theorem blockResidual_eq_sub_min {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    {i : Fin N} (hne : (transportPolytope (a i) (b i)).Nonempty) (X : BlockMatrix m n) :
    blockResidual a b grad i X =
      matInner (grad i X) (X i) - sInf (matInner (grad i X) '' transportPolytope (a i) (b i)) := by
  obtain ⟨Tbar, hmem, hmin⟩ := exists_isMinOn_linear_transportPolytope hne (grad i X)
  have hinf : sInf (matInner (grad i X) '' transportPolytope (a i) (b i)) =
      matInner (grad i X) Tbar :=
    IsLeast.csInf_eq ⟨⟨Tbar, hmem, rfl⟩, fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸ isMinOn_iff.1 hmin T hT⟩
  rw [blockResidual_eq_of_isMinOn hmem hmin, hinf, matInner_sub_right]

/-- Every feasible `T ∈ transportPolytope (a i) (b i)` lower-bounds `blockResidual`. -/
theorem le_blockResidual {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {i : Fin N} {X : BlockMatrix m n} {T : Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hT : T ∈ transportPolytope (a i) (b i)) :
    matInner (grad i X) (X i - T) ≤ blockResidual a b grad i X := by
  obtain ⟨Tbar, hmem, hmin⟩ := exists_isMinOn_linear_transportPolytope ⟨T, hT⟩ (grad i X)
  rw [blockResidual_eq_of_isMinOn hmem hmin, matInner_sub_right, matInner_sub_right]
  linarith [isMinOn_iff.1 hmin T hT]

/-- Nonnegativity of `blockResidual` at feasible points. -/
theorem blockResidual_nonneg {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (i : Fin N) {X : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b) :
    0 ≤ blockResidual a b grad i X := by
  simpa using le_blockResidual (grad := grad) (i := i) (X := X) (hX i)

/-- Nonnegativity of `totalResidual` at feasible points. -/
theorem totalResidual_nonneg {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    {X : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b) :
    0 ≤ totalResidual a b grad X :=
  Finset.sum_nonneg fun i _ ↦ blockResidual_nonneg grad i hX

/-- Block first-order stationarity characterization: for feasible `X`, `blockResidual i X = 0`
iff `⟨grad i X, T - X i⟩ ≥ 0` for all `T ∈ transportPolytope (a i) (b i)`. -/
theorem blockResidual_eq_zero_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (i : Fin N) {X : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b) :
    blockResidual a b grad i X = 0 ↔
      ∀ T ∈ transportPolytope (a i) (b i), 0 ≤ matInner (grad i X) (T - X i) := by
  constructor
  · intro h0 T hT
    have hle := le_blockResidual (grad := grad) (i := i) (X := X) hT
    rw [h0, matInner_sub_right] at hle; rw [matInner_sub_right]; linarith
  · intro hstat
    obtain ⟨Tbar, hmem, hmin⟩ := exists_isMinOn_linear_transportPolytope ⟨X i, hX i⟩ (grad i X)
    refine le_antisymm ?_ (blockResidual_nonneg grad i hX)
    rw [blockResidual_eq_of_isMinOn hmem hmin, matInner_sub_right]
    have hbar := hstat Tbar hmem; rw [matInner_sub_right] at hbar; linarith

/-- **KKT / stationarity equivalence**: for feasible `X ∈ multiTransportPolytope a b`,
`totalResidual a b grad X = 0` iff `X` satisfies the block first-order variational inequality
`⟨grad i X, T - X i⟩ ≥ 0` for every block `i` and every `T ∈ transportPolytope (a i) (b i)`. -/
theorem totalResidual_eq_zero_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    {X : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b) :
    totalResidual a b grad X = 0 ↔
      ∀ i, ∀ T ∈ transportPolytope (a i) (b i), 0 ≤ matInner (grad i X) (T - X i) := by
  rw [totalResidual_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ blockResidual_nonneg grad i hX]
  simp only [Finset.mem_univ, forall_true_left, blockResidual_eq_zero_iff grad _ hX]

private lemma blockResidual_sub_le_of_eq {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {L : ℝ} {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {X' X'' : BlockMatrix m n}
    (hX' : X' ∈ multiTransportPolytope a b) (hX'' : X'' ∈ multiTransportPolytope a b)
    {i : Fin N} (hXi : X' i = X'' i) :
    blockResidual a b grad i X' - blockResidual a b grad i X'' ≤
      2 * diamBound (a i) (b i) * L * blockNorm (X' - X'') := by
  obtain ⟨T', hT'mem, hT'min⟩ :=
    exists_isMinOn_linear_transportPolytope ⟨X' i, hX' i⟩ (grad i X')
  have hR' : blockResidual a b grad i X' = matInner (grad i X') (X' i - T') :=
    blockResidual_eq_of_isMinOn hT'mem hT'min
  have hR'' : matInner (grad i X'') (X'' i - T') ≤ blockResidual a b grad i X'' :=
    le_blockResidual hT'mem
  have hsplit : matInner (grad i X') (X' i - T') =
      matInner (grad i X'') (X'' i - T') +
        matInner (grad i X' - grad i X'') (X' i - T') := by
    rw [hXi, matInner_sub_left]; ring
  have h1 := matInner_le_matNorm_mul (grad i X' - grad i X'') (X' i - T')
  have hprod : matNorm (grad i X' - grad i X'') * matNorm (X' i - T') ≤
      (L * blockNorm (X' - X'')) * (2 * diamBound (a i) (b i)) :=
    mul_le_mul (hL.2.2 i X' hX' X'' hX'') (matNorm_sub_le_two_mul_diamBound (hX' i) hT'mem)
      (matNorm_nonneg _) (mul_nonneg hL.1 (blockNorm_nonneg _))
  linarith

/-- **Lipschitz continuity of the block residual**: under `HasBlockLipschitzGrad a b L f grad`,
for feasible `X', X''` agreeing on block `i`, the residual is `2 * d_i * L`-Lipschitz. -/
theorem abs_blockResidual_sub_le {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {L : ℝ}
    {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad) {X' X'' : BlockMatrix m n}
    (hX' : X' ∈ multiTransportPolytope a b) (hX'' : X'' ∈ multiTransportPolytope a b)
    {i : Fin N} (hXi : X' i = X'' i) :
    |blockResidual a b grad i X' - blockResidual a b grad i X''| ≤
      2 * diamBound (a i) (b i) * L * blockNorm (X' - X'') := by
  refine abs_sub_le_iff.2 ⟨blockResidual_sub_le_of_eq hL hX' hX'' hXi, ?_⟩
  rw [blockNorm_sub_comm]
  exact blockResidual_sub_le_of_eq hL hX'' hX' hXi.symm

end SmoothnessAndResidual

end Papers.arxiv_2306_16763
