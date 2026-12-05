module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.PietschFactorization

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Counterexample to the Pietsch Factorization Infimum Equality

Refutes the infimum-equality clause of Theorem 1.6 (`\label{Pietsch2}`, `main.tex` lines 448–462,
line 461 in `arXiv:2308.03491v2`) under standard Lean axioms even when restricted to mappings that
satisfy `(ii)` (`IsPietschBlochFactorizable 2 f`).

Using finite-coordinate truncations `lacunaryTruncMap N` of `lacunaryLpMap 1` into
`ℓ_1(ℕ)`, we show that every truncation admits an explicit Pietsch factorization through a finite
uniform probability measure on `WeakStarBlochUnitBall` via Lagrange interpolation on
`z = 1/2`, has `2`-summing Bloch constant bounded uniformly by `64 * √3`, and satisfies
`√K / 4 ≤ ‖T‖ * ‖h‖` for every Pietsch factorization `(μ, T, h)` when `N = 10 * K`. Taking
`K = 250000` yields `π_2^B(f) ≤ 64 * √3 < 125 ≤ inf {‖T‖ * p_B(h)}`.

## Main declarations

* `not_pSummingBlochConst_eq_sInf_pietschFactorization`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 1.5,
Theorem 1.6 (`\label{Pietsch2}`, lines 448–462, line 461).
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter Metric MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Real

private lemma one_sub_sq_pos_ce {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma one_sub_mul_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    (1 - r) * ((m : ℝ) + 1) * r ^ m ≤ 1 := by
  have htel : ∀ n : ℕ, (1 - r) * ∑ j ∈ Finset.range (n + 1), r ^ j = 1 - r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h1 : (m : ℝ) + 1 = ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := by simp
  have h2 : ((m : ℝ) + 1) * r ^ m ≤ ∑ j ∈ Finset.range (m + 1), r ^ j := by
    rw [h1, Finset.sum_mul, one_mul]
    exact Finset.sum_le_sum fun j hj ↦
      pow_le_pow_of_le_one hr0 hr1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hle : (1 - r) * ((m : ℝ) + 1) * r ^ m ≤ (1 - r) * ∑ j ∈ Finset.range (m + 1), r ^ j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr1)
  linarith [htel m, pow_nonneg hr0 (m + 1)]

private lemma summable_lacunary_deriv_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * (1 - r)⁻¹))
  have hstep1 : (1 - r) * ((2 : ℝ) ^ k * r ^ (2 ^ k - 1)) ≤ 1 := by
    have h := one_sub_mul_succ_mul_pow_le hr0 hr1.le (2 ^ k - 1)
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hcast] at h
    linarith
  have hstep2 : (2 : ℝ) ^ k * r ^ (2 ^ k - 1) ≤ (1 - r)⁻¹ :=
    ((le_div_iff₀' h1r).mpr hstep1).trans_eq (one_div (1 - r))
  have hpow_split : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hrk : r ^ (2 ^ k) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le Nat.lt_two_pow_self.le
  calc
    (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)
        = 2 * ((2 : ℝ) ^ k * r ^ (2 ^ k - 1)) * r ^ (2 ^ k) := by
          rw [hpow_split, pow_add, pow_succ']; ring
    _ ≤ 2 * (1 - r)⁻¹ * r ^ k := by gcongr

private noncomputable def projLpOne (N : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  ∑ k ∈ Finset.range N,
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 1 k).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k)

private lemma projLpOne_apply_vec (N : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) 1) :
    projLpOne N y = ∑ k ∈ Finset.range N, lp.single 1 k (y k) := by
  simp only [projLpOne, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rfl

private lemma projLpOne_apply (N : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) 1) (j : ℕ) :
    projLpOne N y j = if j < N then y j else 0 := by
  rw [projLpOne_apply_vec]
  have h := map_sum (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 j)
    (fun k ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 1 k (y k)) (Finset.range N)
  change (∑ k ∈ Finset.range N, lp.single 1 k (y k)) j = _ at h
  rw [h]
  have hterm (k : ℕ) : (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 j) (lp.single 1 k (y k)) =
      if k = j then y j else 0 := by
    by_cases hkj : k = j
    · subst hkj; simp [lp.evalCLM]
    · simp [lp.evalCLM, hkj, Ne.symm hkj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]

private lemma norm_projLpOne_le (N : ℕ) : ‖projLpOne N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, projLpOne_apply_vec]
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hfin := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) hp1 (fun k ↦ y k) (Finset.range N)
  have htot := lp.norm_rpow_eq_tsum hp1 y
  simp only [ENNReal.toReal_one, Real.rpow_one] at hfin htot
  rw [hfin, htot]
  have hsum : Summable fun k : ℕ ↦ ‖y k‖ := by simpa using (lp.memℓp y).summable hp1
  exact hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _

private noncomputable def lacunaryLpOne : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1) :=
  ⟨⟨lacunaryLpMap 1, differentiableOn_lacunaryLpMap 1,
    fun _ hz ↦ lacunaryLpMap_of_notMem 1 hz,
    (isPSummingBloch_one_lacunaryLpMap 1).1.satisfiesVectorBlochBound⟩,
    lacunaryLpMap_zero 1⟩

private noncomputable def lacunaryTruncMap (N : ℕ) :
    NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1) :=
  NormBlochSpace.postcompCLM (projLpOne N) lacunaryLpOne

private lemma norm_lacunaryTruncMap_le (N : ℕ) : ‖lacunaryTruncMap N‖ ≤ 4 := by
  have hraw : (lacunaryLpOne : ℂ → lp (fun _ : ℕ ↦ ℂ) 1) = lacunaryLpMap 1 := rfl
  have h4 : ‖lacunaryLpOne‖ ≤ 4 := (lacunaryLpOne.norm_le_iff).mpr fun z hz ↦ by
    rw [hraw]
    exact one_sub_sq_mul_norm_deriv_lacunaryLpMap_le 1 hz
  calc
    ‖lacunaryTruncMap N‖
        ≤ ‖projLpOne N‖ * ‖lacunaryLpOne‖ :=
          NormBlochSpace.norm_postcompCLM_apply_le (projLpOne N) lacunaryLpOne
    _ ≤ 1 * 4 := mul_le_mul (norm_projLpOne_le N) h4 (norm_nonneg _) zero_le_one
    _ = 4 := one_mul 4

private lemma deriv_lacunaryTruncMap_of_mem (N : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (lacunaryTruncMap N) z =
      ∑ k ∈ Finset.range N, ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) • lp.single 1 k 1 := by
  rw [lacunaryTruncMap, NormBlochSpace.deriv_postcompCLM_of_mem _ _ hz]
  change projLpOne N (deriv (lacunaryLpMap 1) z) = _
  rw [deriv_lacunaryLpMap_of_mem 1 hz]
  let g (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 :=
    ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) • lp.single 1 k 1
  have hsum : Summable g := .of_norm <| by
    have hnorm (k : ℕ) : ‖g k‖ = (2 : ℝ) ^ (k + 1) * ‖z‖ ^ (2 ^ (k + 1) - 1) := by
      rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one,
        norm_mul, norm_pow, Complex.norm_pow, Complex.norm_ofNat]
    simp_rw [hnorm]
    exact summable_lacunary_deriv_norm (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  rw [(projLpOne N).map_tsum hsum]
  have hterm (k : ℕ) : projLpOne N (g k) = if k ∈ Finset.range N then g k else 0 := by
    ext j
    rw [projLpOne_apply]
    by_cases hk : k ∈ Finset.range N
    · have hkN : k < N := Finset.mem_range.mp hk
      by_cases hkj : k = j
      · subst hkj; simp [g, hk, hkN]
      · by_cases hj : j < N <;> simp [g, hk, hj, Ne.symm hkj]
    · have hkN : ¬ k < N := fun h ↦ hk (Finset.mem_range.mpr h)
      by_cases hj : j < N
      · have hne : j ≠ k := fun h ↦ hkN (h ▸ hj)
        simp [g, hk, hj, hne]
      · simp [hk, hj]
  simp_rw [hterm]
  exact (tsum_eq_sum (s := Finset.range N) fun k hk ↦ by simp [hk]).trans
    (Finset.sum_congr rfl fun k hk ↦ by simp [hk]; rfl)

private lemma deriv_lacunaryTruncMap_apply_of_lt (N : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {k : ℕ} (hk : k < N) :
    deriv (lacunaryTruncMap N) z k = (2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1) := by
  rw [deriv_lacunaryTruncMap_of_mem N hz]
  have heval := map_sum (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k)
    (fun j ↦ ((2 ^ (j + 1) : ℂ) * z ^ (2 ^ (j + 1) - 1)) • lp.single 1 j (1 : ℂ))
    (Finset.range N)
  change (∑ j ∈ Finset.range N, ((2 ^ (j + 1) : ℂ) * z ^ (2 ^ (j + 1) - 1)) •
    lp.single 1 j (1 : ℂ)) k = _ at heval
  rw [heval]
  have hcoord (j : ℕ) :
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k)
        (((2 ^ (j + 1) : ℂ) * z ^ (2 ^ (j + 1) - 1)) • lp.single 1 j (1 : ℂ)) =
        if j = k then (2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1) else 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [lp.evalCLM]
    · simp [lp.evalCLM, hjk]
  simp_rw [hcoord, Finset.sum_ite_eq', Finset.mem_range.mpr hk]
  rfl

private lemma one_sub_sq_mul_norm_lacunaryMonomial_deriv_le (k : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) *
      ‖(2 : ℂ)⁻¹ * ((2 ^ (k + 1) : ℂ) * w ^ (2 ^ (k + 1) - 1))‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_ofNat, norm_mul, norm_pow, Complex.norm_pow,
    Complex.norm_ofNat]
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hr1 : r < 1 := mem_ball_zero_iff.mp hw
  have hm := one_sub_mul_succ_mul_pow_le hr0 hr1.le (2 ^ (k + 1) - 1)
  have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (k + 1) := by
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hcast] at hm
  calc
    (1 - r ^ 2) * (2⁻¹ * ((2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)))
        = ((1 + r) / 2) * ((1 - r) * (2 : ℝ) ^ (k + 1) * r ^ (2 ^ (k + 1) - 1)) := by ring
    _ ≤ 1 * 1 := mul_le_mul (by linarith) hm (by positivity) zero_le_one
    _ = 1 := one_mul 1

private noncomputable def lacunaryMonomial (k : ℕ) : NormBlochSpace ℂ :=
  NormBlochSpace.mkOfDifferentiableOn (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ (2 ^ (k + 1)))
    ((differentiable_pow (2 ^ (k + 1))).const_mul _).differentiableOn
    (by simp [zero_pow (pow_ne_zero (k + 1) two_ne_zero)])
    (satisfiesVectorBlochBound_iff.mpr ⟨1, fun w hw ↦ by
      have hd : HasDerivAt (fun x : ℂ ↦ (2 : ℂ)⁻¹ * x ^ (2 ^ (k + 1)))
          ((2 : ℂ)⁻¹ * ((2 ^ (k + 1) : ℂ) * w ^ (2 ^ (k + 1) - 1))) w := by
        simpa [Nat.cast_pow] using (hasDerivAt_pow (2 ^ (k + 1)) w).const_mul (2 : ℂ)⁻¹
      rw [hd.deriv]
      exact one_sub_sq_mul_norm_lacunaryMonomial_deriv_le k hw⟩)

private lemma deriv_lacunaryMonomial_of_mem (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (lacunaryMonomial k) z =
      (2 : ℂ)⁻¹ * ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1)) := by
  have hd : HasDerivAt (fun x : ℂ ↦ (2 : ℂ)⁻¹ * x ^ (2 ^ (k + 1)))
      ((2 : ℂ)⁻¹ * ((2 ^ (k + 1) : ℂ) * z ^ (2 ^ (k + 1) - 1))) z := by
    simpa [Nat.cast_pow] using (hasDerivAt_pow (2 ^ (k + 1)) z).const_mul (2 : ℂ)⁻¹
  rw [lacunaryMonomial, NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz, hd.deriv]

private lemma norm_lacunaryMonomial_le (k : ℕ) : ‖lacunaryMonomial k‖ ≤ 1 :=
  ((lacunaryMonomial k).norm_le_iff).mpr fun w hw ↦ by
    rw [deriv_lacunaryMonomial_of_mem k hw]
    exact one_sub_sq_mul_norm_lacunaryMonomial_deriv_le k hw

private lemma strictAnti_lacunaryMonomial_half :
    StrictAnti (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1 - k)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hlt_exp : 2 ^ (k + 1) - 1 - k < 2 ^ (k + 2) - 1 - (k + 1) := by
    have hk : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega
  exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num : (1 / 2 : ℝ) < 1) hlt_exp

private lemma lacunaryHalfPointMem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num

private noncomputable def lacunaryHalfVal (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1 - k)

private noncomputable def lacunaryNode (k : ℕ) : WeakStarBlochUnitBall :=
  ⟨lacunaryMonomial k, norm_lacunaryMonomial_le k⟩

private lemma eval_lacunaryNode_half (k : ℕ) :
    evalContinuousMap lacunaryHalfPointMem (lacunaryNode k) = (lacunaryHalfVal k : ℂ) := by
  rw [lacunaryNode, evalContinuousMap_apply,
    deriv_lacunaryMonomial_of_mem k lacunaryHalfPointMem]
  have hle : k ≤ 2 ^ (k + 1) - 1 := by have := Nat.lt_two_pow_self (n := k + 1); omega
  have hsplit : 2 ^ (k + 1) - 1 = k + (2 ^ (k + 1) - 1 - k) := by omega
  have hreal : (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1)) =
      lacunaryHalfVal k := by
    have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1))
          = (2 : ℝ)⁻¹ * (((2 : ℝ) ^ k * 2) *
              ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1 - k))) := by
            rw [pow_succ (2 : ℝ)]
            conv_lhs => rw [hsplit, pow_add (1 / 2 : ℝ)]
      _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1 - k) := by ring
      _ = lacunaryHalfVal k := by rw [hmul, one_mul]; rfl
  simpa [lacunaryHalfVal] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal

private noncomputable def lacunaryRieszFun (N : ℕ) : (WeakStarBlochUnitBall →C_c ℝ) →ₚ[ℝ] ℝ where
  toFun φ := (N : ℝ)⁻¹ * ∑ k : Fin N, φ (lacunaryNode k.1)
  map_add' _ _ := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]
  monotone' _ _ h :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h (lacunaryNode k.1)) (by positivity)

private noncomputable def lacunaryDiscreteMeas (N : ℕ) : Measure WeakStarBlochUnitBall :=
  RealRMK.rieszMeasure (lacunaryRieszFun N)

private lemma regular_lacunaryDiscreteMeas (N : ℕ) : (lacunaryDiscreteMeas N).Regular := by
  rw [lacunaryDiscreteMeas]
  infer_instance

private lemma isProbabilityMeasure_lacunaryDiscreteMeas (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (lacunaryDiscreteMeas N) := by
  refine ⟨?_⟩
  let oneC : WeakStarBlochUnitBall →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hint1 : ∫ x : WeakStarBlochUnitBall, oneC x ∂lacunaryDiscreteMeas N = 1 := by
    rw [lacunaryDiscreteMeas, RealRMK.integral_rieszMeasure (lacunaryRieszFun N) oneC]
    change (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 : ℝ) = 1
    simp [inv_mul_cancel₀ hN_ne]
  have hmeas : ∫ x : WeakStarBlochUnitBall, oneC x ∂lacunaryDiscreteMeas N =
      (lacunaryDiscreteMeas N).real Set.univ := by simp [oneC]
  rw [hmeas, measureReal_def] at hint1
  exact (ENNReal.toReal_eq_one_iff _).mp hint1

private lemma integral_lacunaryDiscreteMeas (N : ℕ) (hN : 0 < N)
    (φ : C(WeakStarBlochUnitBall, ℂ)) :
    ∫ x, φ x ∂lacunaryDiscreteMeas N = (N : ℂ)⁻¹ * ∑ k : Fin N, φ (lacunaryNode k.1) := by
  have : IsProbabilityMeasure (lacunaryDiscreteMeas N) :=
    isProbabilityMeasure_lacunaryDiscreteMeas N hN
  let φre : WeakStarBlochUnitBall →C_c ℝ :=
    ⟨⟨fun x ↦ (φ x).re, Complex.continuous_re.comp φ.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  let φim : WeakStarBlochUnitBall →C_c ℝ :=
    ⟨⟨fun x ↦ (φ x).im, Complex.continuous_im.comp φ.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  have hre_int : Integrable (fun x ↦ φre x) (lacunaryDiscreteMeas N) :=
    integrableOn_univ.mp (φre.continuous.continuousOn.integrableOn_compact isCompact_univ)
  have him_int : Integrable (fun x ↦ φim x) (lacunaryDiscreteMeas N) :=
    integrableOn_univ.mp (φim.continuous.continuousOn.integrableOn_compact isCompact_univ)
  have hsplit : (fun x : WeakStarBlochUnitBall ↦ φ x) =
      fun x ↦ Complex.ofRealCLM (φre x) + Complex.I * Complex.ofRealCLM (φim x) := by
    ext x
    have hreim := Complex.re_add_im (φ x)
    dsimp [φre, φim]
    linear_combination -hreim
  rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul _),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int,
    lacunaryDiscreteMeas, RealRMK.integral_rieszMeasure (lacunaryRieszFun N) φre,
    RealRMK.integral_rieszMeasure (lacunaryRieszFun N) φim]
  change ((((N : ℝ)⁻¹ * ∑ k : Fin N, (φ (lacunaryNode k.1)).re : ℝ) : ℂ) +
    Complex.I * (((N : ℝ)⁻¹ * ∑ k : Fin N, (φ (lacunaryNode k.1)).im : ℝ) : ℂ)) = _
  push_cast
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := Complex.re_add_im (φ (lacunaryNode k.1))
  calc
    (N : ℂ)⁻¹ * (φ (lacunaryNode k.1)).re +
        Complex.I * ((N : ℂ)⁻¹ * (φ (lacunaryNode k.1)).im)
        = (N : ℂ)⁻¹ * ((φ (lacunaryNode k.1)).re + (φ (lacunaryNode k.1)).im * Complex.I) := by
          ring
    _ = (N : ℂ)⁻¹ * φ (lacunaryNode k.1) := by rw [hk]

private noncomputable def lacunaryLagrange (N : ℕ) (k : Fin N) :
    C(WeakStarBlochUnitBall, ℂ) :=
  ∏ j ∈ Finset.univ.erase k,
    (((lacunaryHalfVal k.1 : ℂ) - (lacunaryHalfVal j.1 : ℂ))⁻¹ •
      (evalContinuousMap lacunaryHalfPointMem -
        ContinuousMap.const _ (lacunaryHalfVal j.1 : ℂ)))

private lemma lacunaryLagrange_self (N : ℕ) (k : Fin N) :
    lacunaryLagrange N k (lacunaryNode k.1) = 1 := by
  simp only [lacunaryLagrange, ContinuousMap.coe_prod, Finset.prod_apply]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hjk : k.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj).symm
  have hne : (lacunaryHalfVal k.1 : ℂ) - (lacunaryHalfVal j.1 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr
      (Complex.ofReal_injective.ne (strictAnti_lacunaryMonomial_half.injective.ne hjk))
  have hgk := eval_lacunaryNode_half k.1
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.coe_sub, Pi.sub_apply,
    ContinuousMap.const_apply, smul_eq_mul, hgk]
  exact inv_mul_cancel₀ hne

private lemma lacunaryLagrange_ne {N : ℕ} {k i : Fin N} (hik : i ≠ k) :
    lacunaryLagrange N k (lacunaryNode i.1) = 0 := by
  simp only [lacunaryLagrange, ContinuousMap.coe_prod, Finset.prod_apply]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) ?_
  have hgi := eval_lacunaryNode_half i.1
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.coe_sub, Pi.sub_apply,
    ContinuousMap.const_apply, smul_eq_mul, hgi, sub_self, mul_zero]

private noncomputable def lacunaryCoordCLM (N : ℕ) (hN : 0 < N) (k : Fin N) :
    Lp ℂ 2 (lacunaryDiscreteMeas N) →L[ℂ] ℂ :=
  have : IsProbabilityMeasure (lacunaryDiscreteMeas N) :=
    isProbabilityMeasure_lacunaryDiscreteMeas N hN
  let ψ := lacunaryLagrange N k
  let Φₗ : Lp ℂ 2 (lacunaryDiscreteMeas N) →ₗ[ℂ] ℂ :=
    { toFun := fun F ↦ (N : ℂ) * ∫ x, ψ x * F x ∂lacunaryDiscreteMeas N
      map_add' := fun F₁ F₂ ↦ by
        have h1 : Integrable (fun x ↦ ψ x * F₁ x) (lacunaryDiscreteMeas N) :=
          ((Lp.memLp F₁).integrable one_le_two).bdd_mul ψ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ ψ.norm_coe_le_norm x)
        have h2 : Integrable (fun x ↦ ψ x * F₂ x) (lacunaryDiscreteMeas N) :=
          ((Lp.memLp F₂).integrable one_le_two).bdd_mul ψ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ ψ.norm_coe_le_norm x)
        have hae : (fun x ↦ ψ x * (F₁ + F₂ : Lp ℂ 2 (lacunaryDiscreteMeas N)) x) =ᵐ[
            lacunaryDiscreteMeas N] fun x ↦ ψ x * F₁ x + ψ x * F₂ x := by
          filter_upwards [Lp.coeFn_add F₁ F₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add h1 h2, mul_add]
      map_smul' := fun c F ↦ by
        have hae : (fun x ↦ ψ x * (c • F : Lp ℂ 2 (lacunaryDiscreteMeas N)) x) =ᵐ[
            lacunaryDiscreteMeas N] fun x ↦ c * (ψ x * F x) := by
          filter_upwards [Lp.coeFn_smul c F] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
  Φₗ.mkContinuous ((N : ℝ) * ‖ψ‖) fun F ↦ by
    change ‖(N : ℂ) * ∫ x, ψ x * F x ∂lacunaryDiscreteMeas N‖ ≤ (N : ℝ) * ‖ψ‖ * ‖F‖
    have hint_le : ‖∫ x, ψ x * F x ∂lacunaryDiscreteMeas N‖ ≤ ‖ψ‖ * ∫ x, ‖F x‖ ∂
        lacunaryDiscreteMeas N := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (((Lp.memLp F).integrable one_le_two).norm.const_mul _)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _)
    have hL1_le_L2 : ∫ x, ‖F x‖ ∂lacunaryDiscreteMeas N ≤ ‖F‖ := by
      rw [integral_norm_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable, Lp.norm_def]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := (F : WeakStarBlochUnitBall → ℂ)) (p := 1) (q := 2) one_le_two
        (Lp.memLp F).aestronglyMeasurable
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top F).ne hle
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hint_le.trans ?_) (Nat.cast_nonneg N)
    exact mul_le_mul_of_nonneg_left hL1_le_L2 (norm_nonneg _)

private lemma lacunaryCoordCLM_apply (N : ℕ) (hN : 0 < N) (k : Fin N)
    (F : Lp ℂ 2 (lacunaryDiscreteMeas N)) :
    lacunaryCoordCLM N hN k F =
      (N : ℂ) * ∫ x, lacunaryLagrange N k x * F x ∂lacunaryDiscreteMeas N := rfl

private noncomputable def lacunaryFactorOp (N : ℕ) (hN : 0 < N) :
    Lp ℂ 2 (lacunaryDiscreteMeas N) →L[ℂ]
      lp (fun _ : closedBall (0 : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) 1 ↦ ℂ) ∞ :=
  (iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)).toContinuousLinearMap.comp
    (∑ k : Fin N, (lacunaryCoordCLM N hN k).smulRight ((2 : ℂ) • lp.single 1 k.1 (1 : ℂ)))

private lemma lacunaryFactorOp_apply (N : ℕ) (hN : 0 < N)
    (F : Lp ℂ 2 (lacunaryDiscreteMeas N)) :
    lacunaryFactorOp N hN F =
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)
        (∑ k : Fin N,
          lacunaryCoordCLM N hN k F • ((2 : ℂ) • lp.single 1 k.1 (1 : ℂ))) := by
  rw [lacunaryFactorOp, ContinuousLinearMap.comp_apply, sum_apply]
  refine congrArg (iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)) ?_
  refine Finset.sum_congr rfl fun k _ ↦ by simp only [ContinuousLinearMap.smulRight_apply]

private lemma isPietschBlochFactorizable_lacunaryTruncMap (N : ℕ) (hN : 0 < N) :
    IsPietschBlochFactorizable 2 (lacunaryTruncMap N) := by
  let μ : Measure WeakStarBlochUnitBall := lacunaryDiscreteMeas N
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_lacunaryDiscreteMeas N hN
  obtain ⟨h, hderiv, _, _, _, _⟩ := exists_bloch_primitive_Lp_top μ
  refine (isPietschBlochFactorizable_iff 2 (lacunaryTruncMap N)).mpr
    ⟨μ, hμ_prob, regular_lacunaryDiscreteMeas N, lacunaryFactorOp N hN, h, fun z hz ↦ ?_⟩
  have hΦ (k : Fin N) :
      lacunaryCoordCLM N hN k (lpTopToLpCLM μ 2 (deriv h z)) =
        deriv (lacunaryMonomial k.1) z := by
    have hae : (fun x ↦ lacunaryLagrange N k x * (lpTopToLpCLM μ 2 (deriv h z)) x) =ᵐ[μ]
        fun x ↦ (evalContinuousMap hz * lacunaryLagrange N k) x := by
      have hae1 : ⇑(lpTopToLpCLM μ 2 (deriv h z)) =ᵐ[μ] ⇑(deriv h z) :=
        lpTopToLpCLM_coeFn_ae μ 2 (deriv h z)
      have hae2 : ⇑(deriv h z) =ᵐ[μ] ⇑(evalContinuousMap hz) := by
        rw [hderiv hz]; exact MemLp.coeFn_toLp _
      filter_upwards [hae1.trans hae2] with x hx
      rw [hx, ContinuousMap.mul_apply, mul_comm]
    rw [lacunaryCoordCLM_apply, integral_congr_ae hae,
      integral_lacunaryDiscreteMeas N hN (evalContinuousMap hz * lacunaryLagrange N k),
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    have hsum_k :
        (∑ j : Fin N, (evalContinuousMap hz * lacunaryLagrange N k) (lacunaryNode j.1)) =
          evalContinuousMap hz (lacunaryNode k.1) := by
      refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
      · simp [lacunaryLagrange_ne hj]
      · simp [lacunaryLagrange_self N k]
    rw [hsum_k, lacunaryNode, evalContinuousMap_apply]
  have hsum_deriv :
      (∑ k : Fin N,
          lacunaryCoordCLM N hN k (lpTopToLpCLM μ 2 (deriv h z)) •
            ((2 : ℂ) • lp.single 1 k.1 (1 : ℂ))) =
        deriv (lacunaryTruncMap N) z := by
    rw [deriv_lacunaryTruncMap_of_mem N hz, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hΦ k, deriv_lacunaryMonomial_of_mem k.1 hz, smul_smul]
    congr 1
    calc
      (2 : ℂ)⁻¹ * ((2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1)) * 2
          = ((2 : ℂ)⁻¹ * 2) * ((2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1)) := by ring
      _ = (2 ^ (k.1 + 1) : ℂ) * z ^ (2 ^ (k.1 + 1) - 1) := by norm_num
  rw [lacunaryFactorOp_apply, hsum_deriv]

private lemma norm_lpTwo_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Lp ℂ 2 μ) : ‖φ‖ ^ 2 = ∫ ω, ‖φ ω‖ ^ 2 ∂μ := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2to : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖φ ω‖ ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable (Lp.memLp φ).aestronglyMeasurable.norm
  rw [← Real.rpow_two, Lp.norm_def, ← h2to,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2top (Lp.memLp φ).aestronglyMeasurable,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul, h2to, one_div_mul_cancel (by norm_num),
    ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hmeas]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]

private lemma parallelogram_lpTwo {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Lp ℂ 2 μ) :
    ‖F + G‖ ^ 2 + ‖F - G‖ ^ 2 = 2 * (‖F‖ ^ 2 + ‖G‖ ^ 2) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2to : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hint (φ : Lp ℂ 2 μ) : Integrable (fun ω ↦ ‖φ ω‖ ^ 2) μ := by
    simpa [h2to, Real.rpow_two] using (Lp.memLp φ).integrable_norm_rpow h20 h2ne
  have hadd_ae : (fun ω ↦ ‖(F + G : Lp ℂ 2 μ) ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖F ω + G ω‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add F G] with ω hω; rw [hω, Pi.add_apply]
  have hsub_ae : (fun ω ↦ ‖(F - G : Lp ℂ 2 μ) ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖F ω - G ω‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub F G] with ω hω; rw [hω, Pi.sub_apply]
  have hint_add : Integrable (fun ω ↦ ‖F ω + G ω‖ ^ 2) μ := (hint (F + G)).congr hadd_ae
  have hint_sub : Integrable (fun ω ↦ ‖F ω - G ω‖ ^ 2) μ := (hint (F - G)).congr hsub_ae
  have hpt (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]; ring
  rw [norm_lpTwo_sq_eq_integral μ (F + G), norm_lpTwo_sq_eq_integral μ (F - G),
    norm_lpTwo_sq_eq_integral μ F, norm_lpTwo_sq_eq_integral μ G,
    integral_congr_ae hadd_ae, integral_congr_ae hsub_ae, ← integral_add hint_add hint_sub]
  simp_rw [hpt, integral_const_mul, integral_add (hint F) (hint G)]

private lemma exists_rademacher_lpTwo_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : ℕ) (w : Fin m → Lp ℂ 2 μ) :
    ∃ ε : Fin m → Bool,
      ‖∑ j : Fin m, rademacherSign (ε j) • w j‖ ^ 2 ≤ ∑ j : Fin m, ‖w j‖ ^ 2 := by
  induction m with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, by simp⟩
  | succ m ih =>
    obtain ⟨ε', hε'⟩ := ih (fun j : Fin m ↦ w j.castSucc)
    let S : Lp ℂ 2 μ := ∑ j : Fin m, rademacherSign (ε' j) • w j.castSucc
    let x : Lp ℂ 2 μ := w (Fin.last m)
    have hpar := parallelogram_lpTwo μ S x
    by_cases hplus : ‖S + x‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖x‖ ^ 2
    · let ε : Fin (m + 1) → Bool := @Fin.snoc m (fun _ ↦ Bool) ε' true
      refine ⟨ε, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hlast : ε (Fin.last m) = true := by dsimp [ε]; exact Fin.snoc_last _ _
      have heq : (∑ j : Fin m, rademacherSign (ε j.castSucc) • w j.castSucc) = S :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hj : ε j.castSucc = ε' j := by dsimp [ε]; exact Fin.snoc_castSucc _ _ j
          rw [hj]
      rw [heq, hlast, rademacherSign_true, one_smul, Fin.sum_univ_castSucc]
      exact hplus.trans (add_le_add hε' le_rfl)
    · have hminus : ‖S - x‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖x‖ ^ 2 := by linarith
      let ε : Fin (m + 1) → Bool := @Fin.snoc m (fun _ ↦ Bool) ε' false
      refine ⟨ε, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hlast : ε (Fin.last m) = false := by dsimp [ε]; exact Fin.snoc_last _ _
      have heq : (∑ j : Fin m, rademacherSign (ε j.castSucc) • w j.castSucc) = S :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hj : ε j.castSucc = ε' j := by dsimp [ε]; exact Fin.snoc_castSucc _ _ j
          rw [hj]
      rw [heq, hlast, rademacherSign_false,
        show S + (-1 : ℂ) • x = S - x by rw [neg_one_smul, sub_eq_add_neg],
        Fin.sum_univ_castSucc]
      exact hminus.trans (add_le_add hε' le_rfl)

private noncomputable def truncRadius (m : ℕ) : ℝ :=
  Real.sqrt (1 - (1 / 2 : ℝ) ^ (m + 1))

private lemma truncRadius_nonneg (m : ℕ) : 0 ≤ truncRadius m := Real.sqrt_nonneg _

private lemma truncRadius_lt_one (m : ℕ) : truncRadius m < 1 := by
  rw [truncRadius, Real.sqrt_lt' zero_lt_one]
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity]

private lemma truncRadius_mem_ball (m : ℕ) : (truncRadius m : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (truncRadius_nonneg m)]
  exact truncRadius_lt_one m

private lemma one_sub_truncRadius_sq (m : ℕ) :
    1 - ‖(truncRadius m : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ (m + 1) := by
  have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (truncRadius_nonneg m), truncRadius, Real.sq_sqrt h1]
  ring

private lemma half_le_one_sub_half_pow_two_pow_ce (k : ℕ) :
    (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (2 ^ k) := by
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hb := one_add_mul_sub_le_pow (a := 1 - (1 / 2 : ℝ) ^ (k + 1)) (by linarith) (2 ^ k)
  have hprod : ((2 ^ k : ℕ) : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1) - 1) = -(1 / 2 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    linarith
  linarith

private lemma lacunary_diag_half_le (m : ℕ) :
    (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) *
      truncRadius m ^ (2 ^ (m + 1) - 1) := by
  have hcancel : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [hcancel, one_mul]
  have hpow : (truncRadius m ^ 2) ^ (2 ^ m) ≤ truncRadius m ^ (2 ^ (m + 1) - 1) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one (truncRadius_nonneg m) (truncRadius_lt_one m).le (Nat.sub_le _ _)
  have hsq : truncRadius m ^ 2 = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact Real.sq_sqrt (by linarith)
  exact (hsq ▸ half_le_one_sub_half_pow_two_pow_ce m).trans hpow

private lemma pow_two_add_le_two_pow_ten_sub_two (t : ℕ) (ht : 1 ≤ t) :
    10 * t + (t + 9) ≤ 2 ^ (10 * t - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ihk := ih (Nat.le_add_left 1 k)
    have hmul : 2 ^ (10 * (k + 1 + 1) - 2) = 1024 * 2 ^ (10 * (k + 1) - 2) := by
      have h1 : 10 * (k + 1 + 1) - 2 = 10 * (k + 1) - 2 + 10 := by omega
      rw [h1, pow_add]; norm_num; ring
    omega

private lemma lacunary_offdiag_sum_le (K : ℕ) (j : Fin K) :
    ∑ i ∈ Finset.univ.erase j,
      (1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) *
        truncRadius (10 * j.1) ^ (2 ^ (10 * i.1 + 1) - 1) ≤ 1 / 4 := by
  let A (i : Fin K) : ℝ := (1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) *
    truncRadius (10 * j.1) ^ (2 ^ (10 * i.1 + 1) - 1)
  have hA_lt {i : Fin K} (hij : i < j) :
      A i ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ (j.1 - i.1) := by
    have hpow1 : truncRadius (10 * j.1) ^ (2 ^ (10 * i.1 + 1) - 1) ≤ 1 :=
      pow_le_one₀ (truncRadius_nonneg _) (truncRadius_lt_one _).le
    have h1 : A i ≤ (1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) := by
      dsimp only [A]; exact mul_le_of_le_one_right (by positivity) hpow1
    have hd1 : 1 ≤ j.1 - i.1 := Nat.sub_pos_of_lt hij
    have hsplit : 10 * j.1 + 1 = (10 * i.1 + 1) + 10 * (j.1 - i.1) := by omega
    have h2 : (1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) =
        (1 / 2 : ℝ) ^ (10 * (j.1 - i.1)) := by
      rw [hsplit, pow_add, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (10 * (j.1 - i.1))) _,
        ← mul_assoc, ← mul_pow]
      norm_num
    have h3 : (1 / 2 : ℝ) ^ (10 * (j.1 - i.1)) ≤ (1 / 2 : ℝ) ^ (9 + (j.1 - i.1)) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact h1.trans (h2 ▸ h3.trans_eq (pow_add _ _ _))
  have hA_gt {i : Fin K} (hji : j < i) :
      A i ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ (i.1 - j.1) := by
    let m : ℕ := 10 * j.1
    let n : ℕ := 10 * i.1
    let t : ℕ := i.1 - j.1
    have ht1 : 1 ≤ t := Nat.sub_pos_of_lt hji
    have hn_eq : n = m + 10 * t := by dsimp [m, n, t]; omega
    let d : ℕ := n - m - 2
    have hpow_le : 2 * 2 ^ (n - 1) ≤ 2 ^ (n + 1) - 1 := by
      have h1 : 1 ≤ n := by omega
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
      have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hr_sq : truncRadius m ^ 2 = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
      have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      exact Real.sq_sqrt (by linarith)
    have hr_pow : truncRadius m ^ (2 ^ (n + 1) - 1) ≤
        (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (2 ^ (n - 1)) := by
      calc
        truncRadius m ^ (2 ^ (n + 1) - 1)
            ≤ truncRadius m ^ (2 * 2 ^ (n - 1)) :=
              pow_le_pow_of_le_one (truncRadius_nonneg m) (truncRadius_lt_one m).le hpow_le
        _ = (truncRadius m ^ 2) ^ (2 ^ (n - 1)) := by rw [pow_mul]
        _ = (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (2 ^ (n - 1)) := by rw [hr_sq]
    have h1m_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by
      have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hexp_base : 1 - (1 / 2 : ℝ) ^ (m + 1) ≤ Real.exp (-(1 / 2 : ℝ) ^ (m + 1)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (m + 1))
    have hexp_pow : (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (2 ^ (n - 1)) ≤ Real.exp (-((2 : ℝ) ^ d)) := by
      refine (pow_le_pow_left₀ h1m_nn hexp_base _).trans ?_
      rw [← Real.exp_nat_mul]
      have hnd : n - 1 = (m + 1) + d := by dsimp [d]; omega
      have hcancel : ((2 ^ (n - 1) : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (m + 1)) = -((2 : ℝ) ^ d) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, hnd, pow_add]
        have h1 : (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
        calc
          ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ d) * (-(1 / 2 : ℝ) ^ (m + 1))
              = -(((2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ d) := by ring
          _ = -((2 : ℝ) ^ d) := by rw [h1, one_mul]
      rw [hcancel]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_inv : Real.exp (-((2 : ℝ) ^ d)) ≤ (1 / 2 : ℝ) ^ (2 ^ d) := by
      rw [Real.exp_neg, ← one_div]
      have hden : (2 : ℝ) ^ (2 ^ d) ≤ Real.exp ((2 : ℝ) ^ d) := by
        have h := pow_le_pow_left₀ (by positivity) hexp1 (2 ^ d)
        rwa [← Real.exp_nat_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h
      exact (one_div_le_one_div_of_le (by positivity) hden).trans_eq (by rw [one_div_pow])
    have hpre : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (10 * t) := by
      have hn1 : n + 1 = (m + 1) + 10 * t := by omega
      have hcancel : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n + 1)
            = (1 / 2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (10 * t)) := by
              rw [hn1, pow_add (2 : ℝ)]
        _ = ((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (10 * t) := by ring
        _ = (2 : ℝ) ^ (10 * t) := by rw [hcancel, one_mul]
    have hcomb : (2 : ℝ) ^ (10 * t) * (1 / 2 : ℝ) ^ (2 ^ d) ≤ (1 / 2 : ℝ) ^ (9 + t) := by
      have hd_eq : d = 10 * t - 2 := by dsimp [d]; omega
      have hexp := pow_two_add_le_two_pow_ten_sub_two t ht1
      rw [← hd_eq] at hexp
      have hsplit_b : 2 ^ d = 10 * t + (9 + t) + (2 ^ d - (10 * t + (9 + t))) := by omega
      rw [hsplit_b, pow_add, pow_add, ← mul_assoc, ← mul_assoc,
        ← mul_pow (2 : ℝ) (1 / 2 : ℝ) (10 * t), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        one_pow, one_mul]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    calc
      A i = ((1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n + 1)) *
              truncRadius m ^ (2 ^ (n + 1) - 1) := rfl
      _ ≤ (2 : ℝ) ^ (10 * t) * Real.exp (-((2 : ℝ) ^ d)) := by
            rw [hpre]; exact mul_le_mul_of_nonneg_left (hr_pow.trans hexp_pow) (by positivity)
      _ ≤ (2 : ℝ) ^ (10 * t) * (1 / 2 : ℝ) ^ (2 ^ d) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (9 + t) := hcomb
      _ = (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ t := pow_add _ _ _
  have hpart :
      ∑ i ∈ Finset.univ.erase j, A i =
        (∑ i ∈ Finset.univ.filter (· < j), A i) + (∑ i ∈ Finset.univ.filter (j < ·), A i) := by
    have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : Finset.univ.erase j =
        Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.sum_union hdisj]
  have hgeom : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
    have hsum_id (n : ℕ) :
        ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hsum_id K]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) K]
  have hsum_lt : ∑ i ∈ Finset.univ.filter (· < j), A i ≤ (1 / 2 : ℝ) ^ 9 := by
    calc
      ∑ i ∈ Finset.univ.filter (· < j), A i
          ≤ ∑ i ∈ Finset.univ.filter (· < j), (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ (j.1 - i.1) :=
            Finset.sum_le_sum fun i hi ↦ hA_lt (Finset.mem_filter.mp hi).2
      _ = (1 / 2 : ℝ) ^ 9 * ∑ i ∈ Finset.univ.filter (· < j), (1 / 2 : ℝ) ^ (j.1 - i.1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ 9 * ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let f : Fin K → ℕ := fun i ↦ j.1 - i.1 - 1
            have hf_inj : Set.InjOn f ↑(Finset.univ.filter (· < j)) := by
              intro a ha b hb hab
              have ha' : a.1 < j.1 := (Finset.mem_filter.mp ha).2
              have hb' : b.1 < j.1 := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by dsimp [f] at hab; omega)
            have hsub : (Finset.univ.filter (· < j)).image f ⊆ Finset.range K := by
              intro m hm
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
              have hi' : i.1 < j.1 := (Finset.mem_filter.mp hi).2
              exact Finset.mem_range.mpr (by dsimp [f]; omega)
            have hrew : ∑ i ∈ Finset.univ.filter (· < j), (1 / 2 : ℝ) ^ (j.1 - i.1) =
                ∑ i ∈ Finset.univ.filter (· < j), (1 / 2 : ℝ) ^ (f i + 1) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hi' : i.1 < j.1 := (Finset.mem_filter.mp hi).2
                rw [show j.1 - i.1 = f i + 1 by dsimp [f]; omega]
            rw [hrew, ← Finset.sum_image (f := fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) hf_inj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / 2 : ℝ) ^ 9 * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (1 / 2 : ℝ) ^ 9 := mul_one _
  have hsum_gt : ∑ i ∈ Finset.univ.filter (j < ·), A i ≤ (1 / 2 : ℝ) ^ 9 := by
    calc
      ∑ i ∈ Finset.univ.filter (j < ·), A i
          ≤ ∑ i ∈ Finset.univ.filter (j < ·), (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ (i.1 - j.1) :=
            Finset.sum_le_sum fun i hi ↦ hA_gt (Finset.mem_filter.mp hi).2
      _ = (1 / 2 : ℝ) ^ 9 * ∑ i ∈ Finset.univ.filter (j < ·), (1 / 2 : ℝ) ^ (i.1 - j.1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ 9 * ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let f : Fin K → ℕ := fun i ↦ i.1 - j.1 - 1
            have hf_inj : Set.InjOn f ↑(Finset.univ.filter (j < ·)) := by
              intro a ha b hb hab
              have ha' : j.1 < a.1 := (Finset.mem_filter.mp ha).2
              have hb' : j.1 < b.1 := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by dsimp [f] at hab; omega)
            have hsub : (Finset.univ.filter (j < ·)).image f ⊆ Finset.range K := by
              intro m hm
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
              have hi' : j.1 < i.1 := (Finset.mem_filter.mp hi).2
              exact Finset.mem_range.mpr (by dsimp [f]; omega)
            have hrew : ∑ i ∈ Finset.univ.filter (j < ·), (1 / 2 : ℝ) ^ (i.1 - j.1) =
                ∑ i ∈ Finset.univ.filter (j < ·), (1 / 2 : ℝ) ^ (f i + 1) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hi' : j.1 < i.1 := (Finset.mem_filter.mp hi).2
                rw [show i.1 - j.1 = f i + 1 by dsimp [f]; omega]
            rw [hrew, ← Finset.sum_image (f := fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) hf_inj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / 2 : ℝ) ^ 9 * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (1 / 2 : ℝ) ^ 9 := mul_one _
  rw [hpart]
  linarith [show (1 / 2 : ℝ) ^ 9 + (1 / 2 : ℝ) ^ 9 ≤ 1 / 4 by norm_num]

private lemma sqrt_div_four_le_of_pietschFactorization_lacunaryTruncMap (K : ℕ) (hK : 0 < K)
    {μ : Measure WeakStarBlochUnitBall} [IsProbabilityMeasure μ]
    (T : Lp ℂ 2 μ →L[ℂ]
      lp (fun _ : closedBall (0 : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) 1 ↦ ℂ) ∞)
    (h : NormBlochSpace (Lp ℂ ∞ μ))
    (hfac : ∀ z ∈ ball (0 : ℂ) 1,
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) (deriv (lacunaryTruncMap (10 * K)) z) =
        T (lpTopToLpCLM μ 2 (deriv h z))) :
    Real.sqrt K / 4 ≤ ‖T‖ * ‖h‖ := by
  let z (j : Fin K) : ℂ := (truncRadius (10 * j.1) : ℂ)
  have hz_mem (j : Fin K) : z j ∈ ball (0 : ℂ) 1 := truncRadius_mem_ball (10 * j.1)
  let w (j : Fin K) : Lp ℂ 2 μ :=
    lpTopToLpCLM μ 2 (((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv h (z j))
  let v (j : Fin K) : lp (fun _ : ℕ ↦ ℂ) 1 :=
    ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv (lacunaryTruncMap (10 * K)) (z j)
  have hw_norm (j : Fin K) : ‖w j‖ ≤ ‖h‖ := by
    calc
      ‖w j‖ ≤ ‖lpTopToLpCLM μ 2‖ * ‖((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv h (z j)‖ :=
        (lpTopToLpCLM μ 2).le_opNorm _
      _ ≤ 1 * ‖((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv h (z j)‖ :=
        mul_le_mul_of_nonneg_right (norm_lpTopToLpCLM_le μ 2) (norm_nonneg _)
      _ = (1 - ‖z j‖ ^ 2) * ‖deriv h (z j)‖ := by
        rw [one_mul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (one_sub_sq_pos_ce (hz_mem j)).le]
      _ ≤ ‖h‖ := h.one_sub_sq_mul_norm_deriv_le_norm (hz_mem j)
  obtain ⟨ε, hε⟩ := exists_rademacher_lpTwo_norm_sq_le μ K w
  have hrad_norm : ‖∑ j : Fin K, rademacherSign (ε j) • w j‖ ≤ Real.sqrt K * ‖h‖ := by
    have hsq : ‖∑ j : Fin K, rademacherSign (ε j) • w j‖ ^ 2 ≤ (Real.sqrt K * ‖h‖) ^ 2 := by
      calc
        ‖∑ j : Fin K, rademacherSign (ε j) • w j‖ ^ 2 ≤ ∑ j : Fin K, ‖w j‖ ^ 2 := hε
        _ ≤ ∑ _j : Fin K, ‖h‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw_norm j) 2
        _ = (K : ℝ) * ‖h‖ ^ 2 := by simp [nsmul_eq_mul]
        _ = (Real.sqrt K * ‖h‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hTv_eq : T (∑ j : Fin K, rademacherSign (ε j) • w j) =
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) (∑ j : Fin K, rademacherSign (ε j) • v j) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    change T (lpTopToLpCLM μ 2 (((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv h (z j))) =
      iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)
        (((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) • deriv (lacunaryTruncMap (10 * K)) (z j))
    rw [map_smul, map_smul, map_smul, hfac (z j) (hz_mem j)]
  let ψₗ : lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ ∑ i : Fin K, rademacherSign (ε i) * y (10 * i.1)
      map_add' := fun y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hψ_inj : Function.Injective (fun i : Fin K ↦ 10 * i.1) := fun a b hab ↦
    Fin.ext (Nat.mul_left_cancel (by decide : 0 < 10) hab)
  let ψ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := ψₗ.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    change ‖∑ i : Fin K, rademacherSign (ε i) * y (10 * i.1)‖ ≤ ‖y‖
    calc
      ‖∑ i : Fin K, rademacherSign (ε i) * y (10 * i.1)‖
          ≤ ∑ i : Fin K, ‖rademacherSign (ε i) * y (10 * i.1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin K, ‖y (10 * i.1)‖ := by simp [norm_rademacherSign]
      _ = ∑ k ∈ Finset.univ.image (fun i : Fin K ↦ 10 * i.1), ‖y k‖ :=
          (Finset.sum_image (f := fun k : ℕ ↦ ‖y k‖) (g := fun i : Fin K ↦ 10 * i.1)
            fun a _ b _ hab ↦ hψ_inj hab).symm
      _ ≤ ∑' k : ℕ, ‖y k‖ :=
          (by simpa using (lp.memℓp y).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) :
            Summable fun k : ℕ ↦ ‖y k‖).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      _ = ‖y‖ := by
          have htot := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y
          simpa using htot.symm
  have hv_coord (j i : Fin K) :
      v j (10 * i.1) =
        (((1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) *
          truncRadius (10 * j.1) ^ (2 ^ (10 * i.1 + 1) - 1) : ℝ) : ℂ) := by
    have hiN : 10 * i.1 < 10 * K := Nat.mul_lt_mul_of_pos_left i.isLt (by decide)
    change ((1 - ‖(truncRadius (10 * j.1) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
      deriv (lacunaryTruncMap (10 * K)) (truncRadius (10 * j.1) : ℂ) (10 * i.1) = _
    rw [one_sub_truncRadius_sq (10 * j.1),
      deriv_lacunaryTruncMap_apply_of_lt (10 * K) (hz_mem j) hiN]
    push_cast; ring
  let val (j i : Fin K) : ℝ :=
    (1 / 2 : ℝ) ^ (10 * j.1 + 1) * (2 : ℝ) ^ (10 * i.1 + 1) *
      truncRadius (10 * j.1) ^ (2 ^ (10 * i.1 + 1) - 1)
  have hval_nn (j i : Fin K) : 0 ≤ val j i := by
    have := truncRadius_nonneg (10 * j.1)
    dsimp only [val]; positivity
  have hψ_re :
      ((K : ℝ) / 4) ≤ (ψ (∑ j : Fin K, rademacherSign (ε j) • v j)).re := by
    have hψ_eval (j : Fin K) :
        ψ (rademacherSign (ε j) • v j) =
          ∑ i : Fin K, rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1) := by
      rw [map_smul, smul_eq_mul]
      change rademacherSign (ε j) * ∑ i : Fin K, rademacherSign (ε i) * v j (10 * i.1) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [map_sum]
    simp_rw [hψ_eval]
    rw [Complex.re_sum]
    have hterm (j : Fin K) :
        (1 / 4 : ℝ) ≤ (∑ i : Fin K,
          rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Complex.add_re]
      have hdiag : (1 / 2 : ℝ) ≤
          (rademacherSign (ε j) * rademacherSign (ε j) * v j (10 * j.1)).re := by
        have hsq : rademacherSign (ε j) * rademacherSign (ε j) = 1 := by
          cases ε j <;> simp [rademacherSign_true, rademacherSign_false]
        rw [hsq, one_mul, hv_coord j j, Complex.ofReal_re]
        exact lacunary_diag_half_le (10 * j.1)
      have hoff_abs :
          |(∑ i ∈ Finset.univ.erase j,
            rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)).re| ≤ 1 / 4 := by
        calc
          |(∑ i ∈ Finset.univ.erase j,
              rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)).re|
              ≤ ‖∑ i ∈ Finset.univ.erase j,
                  rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)‖ :=
                Complex.abs_re_le_norm _
          _ ≤ ∑ i ∈ Finset.univ.erase j,
                ‖rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)‖ :=
              norm_sum_le _ _
          _ = ∑ i ∈ Finset.univ.erase j, val j i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_mul, norm_mul, norm_rademacherSign, norm_rademacherSign, one_mul,
                one_mul, hv_coord j i, Complex.norm_real, Real.norm_of_nonneg (hval_nn j i)]
          _ ≤ 1 / 4 := lacunary_offdiag_sum_le K j
      linarith [neg_abs_le ((∑ i ∈ Finset.univ.erase j,
        rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)).re)]
    calc
      (K : ℝ) / 4 = ∑ _j : Fin K, (1 / 4 : ℝ) := by simp; ring
      _ ≤ ∑ j : Fin K, (∑ i : Fin K,
            rademacherSign (ε j) * rademacherSign (ε i) * v j (10 * i.1)).re :=
          Finset.sum_le_sum fun j _ ↦ hterm j
  have hK_bd : (K : ℝ) / 4 ≤ ‖T‖ * (Real.sqrt K * ‖h‖) := by
    have hψ_le : ‖ψ (∑ j : Fin K, rademacherSign (ε j) • v j)‖ ≤
        ‖∑ j : Fin K, rademacherSign (ε j) • v j‖ :=
      (ψ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (LinearMap.mkContinuous_norm_le _ zero_le_one _))
    have hT_le : ‖∑ j : Fin K, rademacherSign (ε j) • v j‖ ≤ ‖T‖ * (Real.sqrt K * ‖h‖) := by
      calc
        ‖∑ j : Fin K, rademacherSign (ε j) • v j‖
            = ‖iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1)
                (∑ j : Fin K, rademacherSign (ε j) • v j)‖ :=
              (LinearIsometry.norm_map _ _).symm
        _ = ‖T (∑ j : Fin K, rademacherSign (ε j) • w j)‖ := by rw [hTv_eq]
        _ ≤ ‖T‖ * ‖∑ j : Fin K, rademacherSign (ε j) • w j‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (Real.sqrt K * ‖h‖) := mul_le_mul_of_nonneg_left hrad_norm (norm_nonneg T)
    exact hψ_re.trans ((Complex.re_le_norm _).trans (hψ_le.trans hT_le))
  have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4)]
  refine le_of_mul_le_mul_left ?_ hsqrt_pos
  calc
    Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)
    _ ≤ 4 * (‖T‖ * (Real.sqrt K * ‖h‖)) := by linarith
    _ = Real.sqrt K * (‖T‖ * ‖h‖ * 4) := by ring

/-- For `p = 2` and `X = ℓ_1(ℕ)`, there exists a Pietsch-factorizable normalized Bloch mapping
`f` (`IsPietschBlochFactorizable 2 f`) whose `2`-summing Bloch constant `pSummingBlochConst 2 f`
differs from (and is strictly smaller than) the infimum of `‖T‖ * ‖h‖` over all Pietsch
factorizations of `f`. -/
theorem not_pSummingBlochConst_eq_sInf_pietschFactorization :
    ∃ f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1),
      IsPietschBlochFactorizable 2 f ∧
      pSummingBlochConst 2 f ≠
        sInf {r : ℝ | ∃ (μ : Measure WeakStarBlochUnitBall)
          (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
          (T : Lp ℂ 2 μ →L[ℂ]
            lp (fun _ : closedBall (0 : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) 1 ↦ ℂ) ∞)
          (h : NormBlochSpace (Lp ℂ ∞ μ)),
          (∀ z ∈ ball (0 : ℂ) 1,
            iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) (deriv f z) =
              T (lpTopToLpCLM μ 2 (deriv h z))) ∧
          r = ‖T‖ * ‖h‖} := by
  let K : ℕ := 250000
  have hK : 0 < K := by norm_num [K]
  have hN : 0 < 10 * K := by norm_num [K]
  let f : NormBlochSpace (lp (fun _ : ℕ ↦ ℂ) 1) := lacunaryTruncMap (10 * K)
  refine ⟨f, isPietschBlochFactorizable_lacunaryTruncMap (10 * K) hN, ?_⟩
  let S : Set ℝ := {r : ℝ | ∃ (μ : Measure WeakStarBlochUnitBall)
      (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
      (T : Lp ℂ 2 μ →L[ℂ]
        lp (fun _ : closedBall (0 : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) 1 ↦ ℂ) ∞)
      (h : NormBlochSpace (Lp ℂ ∞ μ)),
      (∀ z ∈ ball (0 : ℂ) 1,
        iotaDualBall (lp (fun _ : ℕ ↦ ℂ) 1) (deriv f z) =
          T (lpTopToLpCLM μ 2 (deriv h z))) ∧
      r = ‖T‖ * ‖h‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨μ, hprob, hreg, T, h, hfac⟩ :=
      (isPietschBlochFactorizable_iff 2 f).mp
        (isPietschBlochFactorizable_lacunaryTruncMap (10 * K) hN)
    exact ⟨‖T‖ * ‖h‖, μ, hprob, hreg, T, h, hfac, rfl⟩
  have hsqrt_le : Real.sqrt K / 4 ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨μ, _, _, T, h, hfac, rfl⟩
    exact sqrt_div_four_le_of_pietschFactorization_lacunaryTruncMap K hK T h hfac
  have hpi_le : pSummingBlochConst 2 (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 1) ≤ 64 * Real.sqrt 3 :=
    (isPSummingBloch_of_normBlochSpace 2 f).2.trans (by
      nlinarith [norm_lacunaryTruncMap_le (10 * K), Real.sqrt_nonneg 3])
  have hstrict : 64 * Real.sqrt 3 < Real.sqrt K / 4 := by
    have h25 : Real.sqrt K = 500 := by
      rw [show (K : ℝ) = 500 ^ 2 by norm_num [K], Real.sqrt_sq (by norm_num)]
    rw [h25]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact ne_of_lt ((hpi_le.trans_lt hstrict).trans_le hsqrt_le)

end Papers.arxiv_2308_03491
