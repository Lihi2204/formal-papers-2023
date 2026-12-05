/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.Delta3

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# The $\Delta^2$-Condition for Weight Sequences

Formalization of Section 7.3 (`\label{Deltasquaresection}`, lines 1485–1642) of Gerhard Schindl,
*On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

## Main declarations

* **Predicates and `\eqref{deltasquareforFM1}`**: `HasDeltaSqOmega`, `HasDeltaSqSeq`,
  `satisfiesDeltaSqCond_phiAssocWeight_iff_hasDeltaSqOmega`,
  `satisfiesDeltaSqCond_assocNFunction_iff_hasDeltaSqOmega`.
* **`Lemma \ref{Delta2lemma}`**: `hasDeltaSqSeq_iff_quotCount_exp_same_param`,
  `satisfiesDeltaSqCond_quotCount_exp_iff_pos_param`,
  `satisfiesDeltaSqCond_quotCount_exp_iff_hasDeltaSqSeq`.
* **`Theorem \ref{assoNfctDeltasquare}` & `Corollary \ref{assoNfctDeltasquarecor}`**:
  `IsNFunction.satisfiesDeltaSqCond_iff_nRightDeriv`, `deltaSq_charact_tfae`,
  `deltaSq_assocWeightSeq_tfae`.
* **`Remark \ref{Deltasquarermark}`**: `hasDeltaSqSeq_iff_nat_ge_two`,
  `HasDeltaSqSeq.of_quotCong`, `satisfiesDeltaSqCond_of_monotoneOn_log_div_rpow`,
  `satisfiesDeltaSqCond_of_monotoneOn_log_assocWeight_div_rpow`.
* **`Example \ref{Deltasquareexample}` & `\eqref{counterexamplesequ}`**:
  `hasDeltaSqSeq_gevreySeq`, `satisfiesDeltaSqCond_assocNFunction_gevreySeq`,
  `HasDeltaSqSeq.weightMul`, `satisfiesDeltaSqCond_weightMul`, `not_hasDeltaSqSeq_qPowSeq_two`,
  `not_satisfiesDeltaSqCond_assocNFunction_qPowSeq`, `not_hasDeltaSqSeq_qPowSeq`,
  `exists_isNFunction_delta2_nabla2_not_deltaSq`, `exists_isNFunction_deltaSq_not_delta2`,
  `exists_isNFunction_nabla2_not_delta2`.
* **`Lemma \ref{sufficienDeltasquarelemma}` and remarks**:
  `hasModerateGrowth_iff_weightQuot_double`, `hasDeltaSqSeq_of_hasModerateGrowth_of_one_lt_liminf`,
  `one_lt_liminf_weightQuot_pow_two_of_zero_lt_liminf_div`,
  `tendsto_weightQuot_gevreySeq_pow_two_rpow`, `one_lt_liminf_weightQuot_gevreySeq_pow_two`,
  `tendsto_weightQuot_gevreySeq_div_zero`.

## Formalization Notes

None.
-/

open Filter Finset MeasureTheory Set Topology intervalIntegral
open Ultradifferentiable (assocWeight weightQuot quotCount HasModerateGrowth)

namespace Papers.arxiv_2301_11594

public noncomputable section

/-! ### Weight-function and quotient-sequence $\Delta^2$ predicates -/

section DeltaSqPredicates
/-- Weight-function $\Delta^2$ condition (`\eqref{deltasquareforFM1}`):
`∃ k > 1, ∃ s₀ > 1, ∀ s ≥ s₀, (ω s) ^ 2 ≤ ω (s ^ k)`. -/
def HasDeltaSqOmega (ω : ℝ → ℝ) : Prop :=
  ∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, (ω s) ^ 2 ≤ ω (s ^ k)
theorem hasDeltaSqOmega_def (ω : ℝ → ℝ) :
    HasDeltaSqOmega ω = (∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, (ω s) ^ 2 ≤ ω (s ^ k)) := by rfl
@[simp, grind =] theorem hasDeltaSqOmega_iff {ω : ℝ → ℝ} :
    HasDeltaSqOmega ω ↔ ∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀, (ω s) ^ 2 ≤ ω (s ^ k) := by rfl
/-- Quotient-sequence $\Delta^2$ condition (`\eqref{Delta2lemmaequ1}`):
`∃ A > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, μ (j ^ 2) ≤ (μ j) ^ A`. -/
def HasDeltaSqSeq (M : ℕ → ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A
theorem hasDeltaSqSeq_def (M : ℕ → ℝ) :
    HasDeltaSqSeq M =
      (∃ A > (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A) := by rfl
@[simp, grind =] theorem hasDeltaSqSeq_iff {M : ℕ → ℝ} :
    HasDeltaSqSeq M ↔
      ∃ A > (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A := by rfl
/-- Exponential reparametrization of $\Delta^2$ for `phiAssocWeight M`
(`\eqref{deltasquareforFM1}`):
`SatisfiesDeltaSqCond (phiAssocWeight M) ↔ HasDeltaSqOmega (assocWeight M)`. -/
theorem satisfiesDeltaSqCond_phiAssocWeight_iff_hasDeltaSqOmega (M : ℕ → ℝ) :
    SatisfiesDeltaSqCond (phiAssocWeight M) ↔ HasDeltaSqOmega (assocWeight M) := by
  rw [satisfiesDeltaSqCond_iff, hasDeltaSqOmega_iff]; constructor
  · rintro ⟨k, hk, t₀, ht₀, hle⟩
    refine ⟨k, hk, Real.exp t₀, Real.one_lt_exp_iff.mpr ht₀, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := (Real.exp_pos t₀).trans_le hs
    have hlog : t₀ ≤ Real.log s := (Real.le_log_iff_exp_le hs_pos).mpr hs
    have h1 := hle (Real.log s) hlog
    rw [phiAssocWeight_of_nonneg M (ht₀.le.trans hlog),
      phiAssocWeight_of_nonneg M (mul_nonneg (zero_le_one.trans hk.le) (ht₀.le.trans hlog)),
      Real.exp_log hs_pos] at h1
    rwa [Real.rpow_def_of_pos hs_pos, mul_comm (Real.log s) k]
  · rintro ⟨k, hk, s₀, hs₀, hle⟩
    refine ⟨k, hk, Real.log s₀, Real.log_pos hs₀, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (Real.log_pos hs₀).le.trans ht
    have h1 := hle (Real.exp t) ((Real.log_le_iff_le_exp (zero_lt_one.trans hs₀)).mp ht)
    rw [phiAssocWeight_of_nonneg M ht_nn,
      phiAssocWeight_of_nonneg M (mul_nonneg (zero_le_one.trans hk.le) ht_nn)]
    rwa [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm t k] at h1
/-- Equivalence of $\Delta^2$ for `assocNFunction M` with `\eqref{deltasquareforFM1}`. -/
theorem satisfiesDeltaSqCond_assocNFunction_iff_hasDeltaSqOmega {M : ℕ → ℝ} (hM : IsLCWeight M) :
    SatisfiesDeltaSqCond (assocNFunction M) ↔ HasDeltaSqOmega (assocWeight M) :=
  ⟨fun h ↦ (satisfiesDeltaSqCond_phiAssocWeight_iff_hasDeltaSqOmega M).mp
      (h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm),
    fun h ↦ ((satisfiesDeltaSqCond_phiAssocWeight_iff_hasDeltaSqOmega M).mpr h).of_isPrincipalPart
      (isPrincipalPart_phiAssocWeight_assocNFunction hM)⟩
end DeltaSqPredicates

/-! ### Counting-function equivalence (`Lemma \ref{Delta2lemma}`) -/

section DeltaSqLemma
/-- Same-parameter equivalence (`A = K`) in `Lemma \ref{Delta2lemma}` between
`\eqref{Delta2lemmaequ}` and `\eqref{Delta2lemmaequ1}` for any `A > 0`. -/
theorem hasDeltaSqSeq_iff_quotCount_exp_same_param {M : ℕ → ℝ} (hM : IsLCWeight M) {A : ℝ}
    (hA : 0 < A) :
    (∃ t₀ > (0 : ℝ), ∀ t ≥ t₀,
        ((quotCount M (Real.exp t) : ℝ)) ^ 2 ≤ (quotCount M (Real.exp (t * A)) : ℝ)) ↔
      (∃ j₀ : ℕ, ∀ j ≥ j₀, weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A) := by
  constructor
  · rintro ⟨t₀, ht₀, hle⟩
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp
      (hM.tendsto_weightQuot.eventually_ge_atTop (Real.exp t₀))
    refine ⟨max j₁ 1, fun j hj ↦ ?_⟩
    have hj1 : 1 ≤ j := (le_max_right j₁ 1).trans hj
    have hqj_ge : Real.exp t₀ ≤ weightQuot M j := hj₁ j ((le_max_left j₁ 1).trans hj)
    have hqj_pos : 0 < weightQuot M j := (Real.exp_pos t₀).trans_le hqj_ge
    let t : ℝ := Real.log (weightQuot M j)
    have hexp_tA : Real.exp (t * A) = (weightQuot M j) ^ A := by rw [Real.rpow_def_of_pos hqj_pos]
    have hj_le_cnt : j ≤ quotCount M (Real.exp t) :=
      (hM.1.le_quotCount_iff hM.2 (Real.exp t) hj1).mpr (Real.exp_log hqj_pos).symm.le
    have hsq_le : ((j ^ 2 : ℕ) : ℝ) ≤ (quotCount M (Real.exp (t * A)) : ℝ) := by
      push_cast; exact (pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hj_le_cnt) 2).trans
        (hle t ((Real.le_log_iff_exp_le hqj_pos).mpr hqj_ge))
    exact (hM.1.le_quotCount_iff hM.2 ((weightQuot M j) ^ A) (by nlinarith)).mp
      (by rw [← hexp_tA]; exact_mod_cast hsq_le)
  · rintro ⟨j₀, hj₀⟩
    obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (hM.tendsto_weightQuot.eventually_ge_atTop (2 : ℝ))
    let J : ℕ := max (max j₀ j₁) 1
    have hJ2 : (2 : ℝ) ≤ weightQuot M J := hj₁ J ((le_max_right j₀ j₁).trans (le_max_left _ _))
    refine ⟨Real.log (weightQuot M J), Real.log_pos (by linarith), fun t ht ↦ ?_⟩
    let j : ℕ := quotCount M (Real.exp t)
    have hj_geJ : J ≤ j := (hM.1.le_quotCount_iff hM.2 (Real.exp t) (le_max_right _ _)).mpr
      ((Real.log_le_iff_le_exp (by linarith)).mp ht)
    have hj1 : 1 ≤ j := (le_max_right _ _).trans hj_geJ
    have hqsq_le : weightQuot M (j ^ 2) ≤ Real.exp (t * A) := calc
      weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A :=
        hj₀ j (((le_max_left j₀ j₁).trans (le_max_left _ _)).trans hj_geJ)
      _ ≤ (Real.exp t) ^ A := Real.rpow_le_rpow (hM.weightQuot_pos j).le
        ((hM.1.le_quotCount_iff hM.2 (Real.exp t) hj1).mp le_rfl) hA.le
      _ = Real.exp (t * A) := by rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
    exact_mod_cast (hM.1.le_quotCount_iff hM.2 (Real.exp (t * A)) (by nlinarith)).mpr hqsq_le
/-- For `M ∈ \mathcal{LC}`, condition `\eqref{Delta2lemmaequ}` with `K > 0` automatically forces
`K > 1` and coincides with `SatisfiesDeltaSqCond (fun t ↦ (quotCount M (Real.exp t) : ℝ))`. -/
theorem satisfiesDeltaSqCond_quotCount_exp_iff_pos_param {M : ℕ → ℝ} (hM : IsLCWeight M) :
    SatisfiesDeltaSqCond (fun t ↦ (quotCount M (Real.exp t) : ℝ)) ↔
      ∃ K > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀,
        ((quotCount M (Real.exp t) : ℝ)) ^ 2 ≤ (quotCount M (Real.exp (t * K)) : ℝ) := by
  rw [satisfiesDeltaSqCond_iff]; constructor
  · rintro ⟨K, hK, t₀, ht₀, hle⟩
    exact ⟨K, zero_lt_one.trans hK, t₀, ht₀, fun t ht ↦ by rw [mul_comm]; exact hle t ht⟩
  · rintro ⟨K, hK, t₀, ht₀, hle⟩
    have hK1 : 1 < K := by
      by_contra hnot; push Not at hnot
      obtain ⟨t, ht1, ht2⟩ := (((quotCount_exp_tendsto_atTop hM).eventually_ge_atTop (2 : ℝ)).and
        (eventually_ge_atTop t₀)).exists
      have hsq := (hle t ht2).trans
        (quotCount_exp_monotone hM (mul_le_of_le_one_right (ht₀.le.trans ht2) hnot))
      nlinarith
    exact ⟨K, hK1, t₀, ht₀, fun t ht ↦ by rw [mul_comm]; exact hle t ht⟩
/-- **`Lemma \ref{Delta2lemma}`**: for `M ∈ \mathcal{LC}`, `Σ_M ∘ exp` satisfies the
$\Delta^2$-condition if and only if `HasDeltaSqSeq M` holds. -/
theorem satisfiesDeltaSqCond_quotCount_exp_iff_hasDeltaSqSeq {M : ℕ → ℝ} (hM : IsLCWeight M) :
    SatisfiesDeltaSqCond (fun t ↦ (quotCount M (Real.exp t) : ℝ)) ↔ HasDeltaSqSeq M := by
  rw [satisfiesDeltaSqCond_quotCount_exp_iff_pos_param hM, hasDeltaSqSeq_iff]
  exact exists_congr fun A ↦ and_congr_right fun hA ↦
    hasDeltaSqSeq_iff_quotCount_exp_same_param hM hA
end DeltaSqLemma

/-! ### Characterization of $\Delta^2$ for $N$-functions and weight sequences
(`Theorem \ref{assoNfctDeltasquare}`, `Corollary \ref{assoNfctDeltasquarecor}`) -/

section DeltaSqCharacterization
private lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ 2 m]; nlinarith
private lemma iterate_sq_of_deltaSq {f : ℝ → ℝ} {k t₀ : ℝ} (hk : 1 < k) (ht₀ : 0 < t₀)
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ f t) (hle : ∀ t ≥ t₀, (f t) ^ 2 ≤ f (k * t)) (n : ℕ) :
    ∀ t ≥ t₀, (f t) ^ (2 ^ n) ≤ f (k ^ n * t) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    calc (f t) ^ (2 ^ (n + 1)) = ((f t) ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (f (k ^ n * t)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (hnn t (ht₀.le.trans ht)) _) (ih t ht) 2
      _ ≤ f (k * (k ^ n * t)) := hle _ (by nlinarith [one_le_pow₀ hk.le (n := n)])
      _ = f (k ^ (n + 1) * t) := by congr 1; ring
private lemma id_le_of_deltaSq {f : ℝ → ℝ} (hmono : MonotoneOn f (Ici 0))
    (hnn : ∀ t ≥ (0 : ℝ), 0 ≤ f t) (htop : Tendsto f atTop atTop)
    (hΔ : SatisfiesDeltaSqCond f) : ∃ T > (0 : ℝ), ∀ t ≥ T, t ≤ f t := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔ
  have hk_pos : 0 < k := zero_lt_one.trans hk; have hlogk : 0 < Real.log k := Real.log_pos hk
  obtain ⟨t₁, ht₁_ge, ht₁_t0, ht₁_1⟩ := ((htop.eventually_ge_atTop (2 : ℝ)).and
    ((eventually_ge_atTop t₀).and (eventually_ge_atTop (1 : ℝ)))).exists
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁_1
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop k).exists
  obtain ⟨n₀, hn₀⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (k * t₁)).exists
  let N : ℕ := max 4 (m + n₀)
  refine ⟨k ^ N * t₁, mul_pos (pow_pos hk_pos N) ht₁_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (mul_pos (pow_pos hk_pos N) ht₁_pos).trans_le ht
  have hlog_ge : (N : ℝ) ≤ Real.log (t / t₁) / Real.log k := by
    rw [le_div_iff₀ hlogk, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hk_pos N) ((le_div_iff₀ ht₁_pos).mpr ht)
  let n : ℕ := Nat.floor (Real.log (t / t₁) / Real.log k)
  have hn_geN : N ≤ n := Nat.le_floor hlog_ge
  have hkn_le : k ^ n * t₁ ≤ t := (le_div_iff₀ ht₁_pos).mp
    ((Real.log_le_log_iff (pow_pos hk_pos n) (div_pos ht_pos ht₁_pos)).mp (by
      rw [Real.log_pow]
      exact (le_div_iff₀ hlogk).mp (Nat.floor_le ((Nat.cast_nonneg N).trans hlog_ge))))
  have ht_lt : t < k ^ (n + 1) * t₁ := (div_lt_iff₀ ht₁_pos).mp
    ((Real.log_lt_log_iff (div_pos ht_pos ht₁_pos) (pow_pos hk_pos (n + 1))).mp (by
      rw [Real.log_pow]; push_cast; exact (div_lt_iff₀ hlogk).mp (Nat.lt_floor_add_one _)))
  have h4n : 4 ≤ n := (le_max_left 4 (m + n₀)).trans hn_geN
  have hmn : m + n₀ ≤ n := (le_max_right 4 (m + n₀)).trans hn_geN
  calc t ≤ k ^ (n + 1) * t₁ := ht_lt.le
    _ = k ^ n * (k * t₁) := by rw [pow_succ]; ring
    _ ≤ ((2 : ℝ) ^ m) ^ n * (2 : ℝ) ^ n₀ :=
      mul_le_mul (pow_le_pow_left₀ hk_pos.le hm n) hn₀ (mul_pos hk_pos ht₁_pos).le (by positivity)
    _ = (2 : ℝ) ^ (m * n + n₀) := by rw [← pow_mul, ← pow_add]
    _ ≤ (2 : ℝ) ^ (2 ^ n) :=
      pow_le_pow_right₀ one_le_two ((by nlinarith : m * n + n₀ ≤ n ^ 2).trans (sq_le_two_pow h4n))
    _ ≤ (f t₁) ^ (2 ^ n) := pow_le_pow_left₀ zero_le_two ht₁_ge (2 ^ n)
    _ ≤ f (k ^ n * t₁) := iterate_sq_of_deltaSq hk ht₀ hnn hle n t₁ ht₁_t0
    _ ≤ f t := hmono (mul_nonneg (pow_nonneg hk_pos.le n) ht₁_pos.le) ht_pos.le hkn_le
private lemma nFunction_bounds_nRightDeriv {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    {x : ℝ} (hx : 0 ≤ x) :
    F x ≤ x * nRightDeriv F x ∧ x * nRightDeriv F x ≤ F (2 * x) := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  have hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ nRightDeriv F t := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ hf.map_zero.ge) fun h ↦ (hf.pos h).le
  refine ⟨?_, ?_⟩
  · rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF x,
      nFunctionOfRightDensity_of_nonneg _ hx]
    exact (integral_mono_on hx (hf.intervalIntegrable le_rfl hx) intervalIntegrable_const
      fun _ ht ↦ hf.monotoneOn ht.1 hx ht.2).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
  · rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF (2 * x),
      nFunctionOfRightDensity_of_nonneg _ (by linarith),
      ← integral_add_adjacent_intervals (hf.intervalIntegrable le_rfl hx)
        (hf.intervalIntegrable hx (by linarith))]
    have h1 := integral_nonneg (μ := volume) hx fun t ht ↦ hf_nn t ht.1
    have h2 := (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      x * nRightDeriv F x = ∫ _ in x..(2 * x), nRightDeriv F x).trans_le
      (integral_mono_on (by linarith) intervalIntegrable_const
        (hf.intervalIntegrable hx (by linarith)) fun t ht ↦ hf.monotoneOn hx (hx.trans ht.1) ht.1)
    linarith
/-- Equivalence of the $\Delta^2$-condition between an $N$-function `F` and its right derivative
`nRightDeriv F` (Krasnosel'skii–Rutickii Lemma 6.1, Thm. 6.4 and Rao–Ren Sect. 2.5, Thm. 8). -/
theorem IsNFunction.satisfiesDeltaSqCond_iff_nRightDeriv {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) :
    SatisfiesDeltaSqCond F ↔ SatisfiesDeltaSqCond (nRightDeriv F) := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  have hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ nRightDeriv F t := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ hf.map_zero.ge) fun h ↦ (hf.pos h).le
  constructor
  · intro hΔF
    obtain ⟨k₁, hk₁, t₁, _, hle₁⟩ := satisfiesDelta3Cond_iff.mp
      (((IsNFunction.delta3_tfae hF).out 1 3).mp
        (hΔF.satisfiesDelta3Cond (fun t _ ↦ hF.nonneg t) hF.tendsto_div_atTop))
    obtain ⟨k₂, hk₂, t₂, _, hle₂⟩ := satisfiesDeltaSqCond_iff.mp hΔF
    let k : ℝ := max k₁ k₂; have hk : 1 < k := lt_of_lt_of_le hk₁ (le_max_left _ _)
    refine satisfiesDeltaSqCond_iff.mpr ⟨2 * k ^ 2, by nlinarith, max (max t₁ t₂) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx; have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hx_t1 : t₁ ≤ x := ((le_max_left t₁ t₂).trans (le_max_left _ _)).trans hx
    have hx_t2 : t₂ ≤ x := ((le_max_right t₁ t₂).trans (le_max_left _ _)).trans hx
    have hk₁0 : 0 ≤ k₁ := zero_le_one.trans hk₁.le; have hk₂0 : 0 ≤ k₂ := zero_le_one.trans hk₂.le
    have h2kx_nn : 0 ≤ 2 * k * x := by positivity
    calc (nRightDeriv F x) ^ 2 ≤ (x * nRightDeriv F x) ^ 2 := by
          rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      _ ≤ (F (2 * x)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hx0 (hf_nn x hx0)) (nFunction_bounds_nRightDeriv hF hx0).2 2
      _ ≤ F (k₂ * (2 * x)) := hle₂ (2 * x) (by linarith)
      _ ≤ F (2 * k * x) := hF.strictMonoOn_Ici.monotoneOn
          (Set.mem_Ici.mpr (by positivity)) h2kx_nn (by nlinarith [le_max_right k₁ k₂])
      _ ≤ (2 * k * x) * nRightDeriv F (2 * k * x) := (nFunction_bounds_nRightDeriv hF h2kx_nn).1
      _ ≤ nRightDeriv F (k₁ * (2 * k * x)) := hle₁ (2 * k * x) (by nlinarith)
      _ ≤ nRightDeriv F (2 * k ^ 2 * x) := hf.monotoneOn
          (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
          (by nlinarith [le_max_left k₁ k₂])
  · intro hΔf
    obtain ⟨k, hk, t₀, _, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔf
    obtain ⟨T₁, _, hid⟩ := id_le_of_deltaSq hf.monotoneOn hf_nn hf.tendsto_atTop hΔf
    refine satisfiesDeltaSqCond_iff.mpr ⟨2 * k ^ 2, by nlinarith, max (max t₀ T₁) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht; have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have ht_t0 : t₀ ≤ t := ((le_max_left t₀ T₁).trans (le_max_left _ _)).trans ht
    have hF_le : F t ≤ nRightDeriv F (k * t) := calc
      F t ≤ t * nRightDeriv F t := (nFunction_bounds_nRightDeriv hF ht0).1
      _ ≤ (nRightDeriv F t) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right
          (hid t (((le_max_right t₀ T₁).trans (le_max_left _ _)).trans ht)) (hf_nn t ht0)
      _ ≤ nRightDeriv F (k * t) := hle t ht_t0
    have hksq_ge1 : 1 ≤ k ^ 2 * t := by nlinarith
    calc (F t) ^ 2 ≤ (nRightDeriv F (k * t)) ^ 2 := pow_le_pow_left₀ (hF.nonneg t) hF_le 2
      _ ≤ nRightDeriv F (k ^ 2 * t) := by simpa [sq, mul_assoc] using hle (k * t) (by nlinarith)
      _ ≤ (k ^ 2 * t) * nRightDeriv F (k ^ 2 * t) :=
        le_mul_of_one_le_left (hf_nn _ (zero_le_one.trans hksq_ge1)) hksq_ge1
      _ ≤ F (2 * k ^ 2 * t) := by
        simpa [mul_assoc] using (nFunction_bounds_nRightDeriv hF (zero_le_one.trans hksq_ge1)).2
/-- **`Theorem \ref{assoNfctDeltasquare}`**: six-way characterization of the $\Delta^2$-condition
for a log-convex proper weight sequence `M`. -/
theorem deltaSq_charact_tfae {M : ℕ → ℝ} (hM : IsLCWeight M) :
    [SatisfiesDeltaSqCond (fun t ↦ (quotCount M (Real.exp t) : ℝ)),
      SatisfiesDeltaSqCond (nRightDeriv (assocNFunction M)),
      HasDeltaSqSeq M,
      SatisfiesDeltaSqCond (assocNFunction M),
      SatisfiesDeltaSqCond (phiAssocWeight M),
      HasDeltaSqOmega (assocWeight M)].TFAE := by
  have hprinc_deriv : IsPrincipalPart (fun t ↦ (quotCount M (Real.exp t) : ℝ))
      (nRightDeriv (assocNFunction M)) := by
    obtain ⟨t₀, ht₀, heq⟩ := assocNFunction_rightDeriv_eq_quotCount hM
    exact isPrincipalPart_iff.mpr ⟨t₀, ht₀, fun t ht ↦ (heq t ht).symm⟩
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.of_isPrincipalPart hprinc_deriv, fun h ↦ h.of_isPrincipalPart hprinc_deriv.symm⟩
  tfae_have 1 ↔ 3 := satisfiesDeltaSqCond_quotCount_exp_iff_hasDeltaSqSeq hM
  tfae_have 2 ↔ 4 :=
    (IsNFunction.satisfiesDeltaSqCond_iff_nRightDeriv (assocNFunction_isNFunction hM)).symm
  tfae_have 4 ↔ 5 :=
    ⟨fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm,
      fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM)⟩
  tfae_have 5 ↔ 6 := satisfiesDeltaSqCond_phiAssocWeight_iff_hasDeltaSqOmega M
  tfae_finish
/-- **`Corollary \ref{assoNfctDeltasquarecor}`**: four-way characterization of the
$\Delta^2$-condition for an $N$-function `G` via its associated sequence `assocWeightSeq G` and
integral profile `phiFromN tseq`. -/
theorem deltaSq_assocWeightSeq_tfae {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j : ℕ, IsWeightFromNMaxPoint G j (tseq j)) :
    [HasDeltaSqSeq (assocWeightSeq G),
      SatisfiesDeltaSqCond G,
      SatisfiesDeltaSqCond (assocNFunction (assocWeightSeq G)),
      SatisfiesDeltaSqCond (phiFromN tseq)].TFAE := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG; have hFM := assocNFunction_isNFunction hMG
  have hchain := phiFromN_equiv_chain hG
    (IsNFunction.le_one_of_isWeightFromNMaxPoint_zero hG (ht 0)) (fun j _ ↦ ht j)
  have hcnt_mono : Monotone (fun u : ℝ ↦ (countingFromN tseq (Real.exp u) : ℝ)) := fun x y hxy ↦ by
    dsimp only; exact_mod_cast (Nat.eq_zero_or_pos (countingFromN tseq (Real.exp x))).elim
      (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦
        (le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp y) hpos).mpr
          (((le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp x) hpos).mp le_rfl).trans
            (Real.exp_le_exp.mpr hxy))
  have hphi_nn : ∀ t ≥ (0 : ℝ), 0 ≤ phiFromN tseq t := fun t ht_nn ↦ by
    rw [phiFromN_of_nonneg tseq ht_nn]; exact integral_nonneg ht_nn fun _ _ ↦ Nat.cast_nonneg _
  have hphi_mono : MonotoneOn (phiFromN tseq) (Ici 0) := fun a ha b hb hab ↦ by
    rw [phiFromN_of_nonneg tseq ha, phiFromN_of_nonneg tseq hb]
    linarith [integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := a) (c := b)
      ((hcnt_mono.monotoneOn _).intervalIntegrable) ((hcnt_mono.monotoneOn _).intervalIntegrable),
      integral_nonneg (μ := volume) hab (f := fun u ↦ (countingFromN tseq (Real.exp u) : ℝ))
        fun _ _ ↦ Nat.cast_nonneg _]
  have heq_FM_phi := hchain.2.1.trans hchain.2.2.1
  tfae_have 1 ↔ 3 := (deltaSq_charact_tfae hMG).out 3 4
  tfae_have 2 ↔ 3 :=
    ⟨fun h ↦ h.of_orliczEquivC hFM.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hFM.nonneg t) hchain.1,
      fun h ↦ h.of_orliczEquivC hG.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hG.nonneg t)
        hchain.1.symm⟩
  tfae_have 3 ↔ 4 :=
    ⟨fun h ↦ h.of_orliczEquivC hphi_mono hphi_nn heq_FM_phi,
      fun h ↦ h.of_orliczEquivC hFM.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hFM.nonneg t)
        heq_FM_phi.symm⟩
  tfae_finish
end DeltaSqCharacterization

/-! ### Remarks and sufficiency criterion (`Remark \ref{Deltasquarermark}`) -/

section DeltaSqRemarks
/-- **`Remark \ref{Deltasquarermark}` `(i)`**: in `HasDeltaSqSeq M` one may assume without loss of
generality that the exponent `A` is a natural number with `A ≥ 2`. -/
theorem hasDeltaSqSeq_iff_nat_ge_two {M : ℕ → ℝ} (hM : IsLCWeight M) :
    HasDeltaSqSeq M ↔
      ∃ A : ℕ, 2 ≤ A ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀, weightQuot M (j ^ 2) ≤ (weightQuot M j) ^ A := by
  rw [hasDeltaSqSeq_iff]; constructor
  · rintro ⟨A, _, j₀, hj₀⟩
    refine ⟨max 2 (Nat.ceil A), le_max_left 2 _, j₀, fun j hj ↦ (hj₀ j hj).trans (by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
        (hM.one_le_weightQuot j) ((Nat.le_ceil A).trans (Nat.cast_le.mpr (le_max_right 2 _))))⟩
  · rintro ⟨A, hA2, j₀, hj₀⟩
    refine ⟨(A : ℝ), by exact_mod_cast (by omega : 0 < A), j₀, fun j hj ↦ ?_⟩
    simpa only [Real.rpow_natCast] using hj₀ j hj
/-- **`Remark \ref{Deltasquarermark}` `(ii)`**: `HasDeltaSqSeq` is preserved under quotient
congruence `QuotCong`. -/
theorem HasDeltaSqSeq.of_quotCong {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hcong : QuotCong M L) (hΔ : HasDeltaSqSeq M) : HasDeltaSqSeq L := by
  obtain ⟨c, C, hc, hC⟩ := (quotCong_iff M L).mp hcong
  obtain ⟨A, hA, j₀, hj₀⟩ := hasDeltaSqSeq_iff.mp hΔ
  let B : ℝ := max (max C c⁻¹) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right (max C c⁻¹) 1)
  have hquot : ∀ j : ℕ, weightQuot L j ≤ B * weightQuot M j ∧
      weightQuot M j ≤ B * weightQuot L j := fun j ↦ by
    have hqL := hL.weightQuot_pos j
    have h1 : weightQuot M j ≤ B * weightQuot L j := (div_le_iff₀ hqL).mp
      ((hC j).2.trans ((le_max_left C c⁻¹).trans (le_max_left (max C c⁻¹) 1)))
    have h2 : B⁻¹ * weightQuot L j ≤ weightQuot M j := (le_div_iff₀ hqL).mp
      ((inv_le_of_inv_le₀ hc
        ((le_max_right C c⁻¹).trans (le_max_left (max C c⁻¹) 1))).trans (hC j).1)
    have h3 := mul_le_mul_of_nonneg_left h2 hB_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at h3; exact ⟨h3, h1⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp
    (hL.tendsto_weightQuot.eventually_ge_atTop (B ^ (A + 1)))
  refine hasDeltaSqSeq_iff.mpr ⟨A + 1, by linarith, max j₀ j₁, fun j hj ↦ ?_⟩
  have hqL_pos : 0 < weightQuot L j := hL.weightQuot_pos j
  calc weightQuot L (j ^ 2) ≤ B * weightQuot M (j ^ 2) := (hquot (j ^ 2)).1
    _ ≤ B * (weightQuot M j) ^ A :=
      mul_le_mul_of_nonneg_left (hj₀ j ((le_max_left j₀ j₁).trans hj)) hB_pos.le
    _ ≤ B * (B * weightQuot L j) ^ A := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hM.weightQuot_pos j).le (hquot j).2 hA.le) hB_pos.le
    _ = (B * B ^ A) * (weightQuot L j) ^ A := by rw [Real.mul_rpow hB_pos.le hqL_pos.le]; ring
    _ = B ^ (A + 1) * (weightQuot L j) ^ A := by
      congr 1; nth_rw 1 [← Real.rpow_one B]; rw [← Real.rpow_add hB_pos, add_comm]
    _ ≤ weightQuot L j * (weightQuot L j) ^ A := mul_le_mul_of_nonneg_right
      (hj₁ j ((le_max_right j₀ j₁).trans hj)) (Real.rpow_nonneg hqL_pos.le A)
    _ = (weightQuot L j) ^ (A + 1) := by
      nth_rw 1 [← Real.rpow_one (weightQuot L j)]; rw [← Real.rpow_add hqL_pos, add_comm]
/-- **`Remark \ref{Deltasquarermark}` `(iii)`**: Krasnosel'skii–Rutickii sufficiency criterion for
$\Delta^2$: if `F t → +∞` and `t ↦ log (F t) / t ^ α` is nondecreasing on `[t₀, ∞)` for some
`α > 0`, `t₀ > 0`, then `F` satisfies `SatisfiesDeltaSqCond`. -/
theorem satisfiesDeltaSqCond_of_monotoneOn_log_div_rpow {F : ℝ → ℝ}
    (htop : Tendsto F atTop atTop) {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 0 < t₀)
    (hmono : MonotoneOn (fun t ↦ Real.log (F t) / t ^ α) (Ici t₀)) :
    SatisfiesDeltaSqCond F := by
  let k : ℝ := (2 : ℝ) ^ α⁻¹
  have hk : 1 < k := Real.one_lt_rpow one_lt_two (inv_pos.mpr hα)
  have hk_pow : k ^ α = 2 := by
    dsimp only [k]; rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (htop.eventually_gt_atTop (0 : ℝ))
  refine satisfiesDeltaSqCond_iff.mpr ⟨k, hk, max t₀ t₁, lt_of_lt_of_le ht₀ (le_max_left _ _),
    fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (lt_of_lt_of_le ht₀ (le_max_left _ _)).trans_le ht
  have hkt_ge : t ≤ k * t := le_mul_of_one_le_left ht_pos.le hk.le
  have hstep := hmono ((le_max_left t₀ t₁).trans ht)
    (((le_max_left t₀ t₁).trans ht).trans hkt_ge) hkt_ge
  dsimp only at hstep; rw [Real.mul_rpow (zero_lt_one.trans hk).le ht_pos.le, hk_pow] at hstep
  have hta_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
  have hlog_le : Real.log ((F t) ^ 2) ≤ Real.log (F (k * t)) := by
    rw [Real.log_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hstep (mul_pos zero_lt_two hta_pos).le
    rwa [div_mul_cancel₀ _ (mul_pos zero_lt_two hta_pos).ne',
      show Real.log (F t) / t ^ α * (2 * t ^ α) = 2 * Real.log (F t) by field_simp [hta_pos.ne']]
      at hmul
  exact (Real.log_le_log_iff (sq_pos_of_pos (ht₁ t ((le_max_right t₀ t₁).trans ht)))
    (ht₁ (k * t) (((le_max_right t₀ t₁).trans ht).trans hkt_ge))).mp hlog_le
/-- **`Remark \ref{Deltasquarermark}` `(iii)` (weight-sequence specialization)**: if
`s ↦ log (assocWeight M s) / (log s) ^ α` is nondecreasing on `[s₀, ∞)` for some `α > 0`,
`s₀ > 1`, then both `phiAssocWeight M` and `assocNFunction M` satisfy $\Delta^2$. -/
theorem satisfiesDeltaSqCond_of_monotoneOn_log_assocWeight_div_rpow {M : ℕ → ℝ} (hM : IsLCWeight M)
    {α s₀ : ℝ} (hα : 0 < α) (hs₀ : 1 < s₀)
    (hmono : MonotoneOn (fun s ↦ Real.log (assocWeight M s) / (Real.log s) ^ α) (Ici s₀)) :
    SatisfiesDeltaSqCond (phiAssocWeight M) ∧ SatisfiesDeltaSqCond (assocNFunction M) := by
  have hphi : SatisfiesDeltaSqCond (phiAssocWeight M) :=
    satisfiesDeltaSqCond_of_monotoneOn_log_div_rpow (phiAssocWeight_tendsto_atTop hM) hα
      (Real.log_pos hs₀) fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
        have hstep := hmono ((Real.log_le_iff_le_exp (zero_lt_one.trans hs₀)).mp ht₁)
          ((Real.log_le_iff_le_exp (zero_lt_one.trans hs₀)).mp ht₂) (Real.exp_le_exp.mpr ht₁₂)
        dsimp only at hstep ⊢
        rwa [Real.log_exp, Real.log_exp,
          ← phiAssocWeight_of_nonneg M ((Real.log_pos hs₀).le.trans ht₁),
          ← phiAssocWeight_of_nonneg M ((Real.log_pos hs₀).le.trans ht₂)] at hstep
  exact ⟨hphi, ((deltaSq_charact_tfae hM).out 5 4).mp hphi⟩
end DeltaSqRemarks

/-! ### Examples and growth-condition separations
(`Example \ref{Deltasquareexample}`, `\eqref{counterexamplesequ}`) -/

section DeltaSqExamples
/-- **`Example \ref{Deltasquareexample}` (first bullet)**: every Gevrey sequence `gevreySeq s`
(`s > 0`) satisfies `HasDeltaSqSeq` (with `A = 2` and `j₀ = 0`). -/
theorem hasDeltaSqSeq_gevreySeq {s : ℝ} (hs : 0 < s) : HasDeltaSqSeq (gevreySeq s) := by
  refine hasDeltaSqSeq_iff.mpr ⟨2, zero_lt_two, 0, fun j _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_pow two_ne_zero,
      weightQuot_zero_of_ne_zero ((isLCWeight_gevreySeq hs).ne_zero 0), Real.one_rpow]
  · rw [weightQuot_gevreySeq s (by nlinarith : 1 ≤ j ^ 2), weightQuot_gevreySeq s hj,
      Nat.cast_pow, Real.rpow_two, sq (j : ℝ),
      Real.mul_rpow (Nat.cast_nonneg j) (Nat.cast_nonneg j), ← sq]
/-- **`Example \ref{Deltasquareexample}` (first bullet)**: `assocNFunction (gevreySeq s)` (`s > 0`)
satisfies the $\Delta^2$-condition. -/
theorem satisfiesDeltaSqCond_assocNFunction_gevreySeq {s : ℝ} (hs : 0 < s) :
    SatisfiesDeltaSqCond (assocNFunction (gevreySeq s)) :=
  ((deltaSq_charact_tfae (isLCWeight_gevreySeq hs)).out 3 4).mp (hasDeltaSqSeq_gevreySeq hs)
/-- **`Example \ref{Deltasquareexample}` (second bullet)**: `HasDeltaSqSeq` is closed under
pointwise products `weightMul M L`. -/
theorem HasDeltaSqSeq.weightMul {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hΔM : HasDeltaSqSeq M) (hΔL : HasDeltaSqSeq L) : HasDeltaSqSeq (weightMul M L) := by
  obtain ⟨AM, hAM, jM, hjM⟩ := hasDeltaSqSeq_iff.mp hΔM
  obtain ⟨AL, hAL, jL, hjL⟩ := hasDeltaSqSeq_iff.mp hΔL
  refine hasDeltaSqSeq_iff.mpr ⟨max AM AL, lt_of_lt_of_le hAM (le_max_left _ _), max jM jL,
    fun j hj ↦ ?_⟩
  rw [weightQuot_weightMul, weightQuot_weightMul,
    Real.mul_rpow (hM.weightQuot_pos j).le (hL.weightQuot_pos j).le]
  exact mul_le_mul
    ((hjM j ((le_max_left jM jL).trans hj)).trans
      (Real.rpow_le_rpow_of_exponent_le (hM.one_le_weightQuot j) (le_max_left AM AL)))
    ((hjL j ((le_max_right jM jL).trans hj)).trans
      (Real.rpow_le_rpow_of_exponent_le (hL.one_le_weightQuot j) (le_max_right AM AL)))
    (hL.weightQuot_pos _).le (Real.rpow_nonneg (hM.weightQuot_pos j).le _)
/-- **`Example \ref{Deltasquareexample}` (second bullet)**: if `assocNFunction M` and
`assocNFunction L` satisfy $\Delta^2$, then so does `assocNFunction (weightMul M L)`. -/
theorem satisfiesDeltaSqCond_weightMul {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hΔM : SatisfiesDeltaSqCond (assocNFunction M))
    (hΔL : SatisfiesDeltaSqCond (assocNFunction L)) :
    SatisfiesDeltaSqCond (assocNFunction (weightMul M L)) :=
  ((deltaSq_charact_tfae (isLCWeight_weightMul hM hL)).out 3 4).mp
    (HasDeltaSqSeq.weightMul hM hL (((deltaSq_charact_tfae hM).out 4 3).mp hΔM)
      (((deltaSq_charact_tfae hL).out 4 3).mp hΔL))
/-- **`Example \ref{Deltasquareexample}` (third bullet)**: direct quotient proof that
`qPowSeq q 2` (`q > 1`) fails `HasDeltaSqSeq`. -/
theorem not_hasDeltaSqSeq_qPowSeq_two {q : ℝ} (hq : 1 < q) : ¬ HasDeltaSqSeq (qPowSeq q 2) := by
  rintro ⟨A, hA, j₀, hj₀⟩; have hq0 : 0 < q := zero_lt_one.trans hq
  let j : ℕ := max (max j₀ 1) (Nat.ceil A + 1)
  have hj1 : 1 ≤ j := (le_max_right j₀ 1).trans (le_max_left _ _)
  have hjA : A + 1 ≤ (j : ℝ) := by
    have h2 : ((Nat.ceil A : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast le_max_right (max j₀ 1) _
    linarith [Nat.le_ceil A]
  have hbound := hj₀ j ((le_max_left j₀ 1).trans (le_max_left _ _))
  rw [weightQuot_qPowSeq hq0 2 (by nlinarith : 1 ≤ j ^ 2), weightQuot_qPowSeq hq0 2 hj1,
    ← Real.rpow_mul hq0.le] at hbound
  have hexp := (Real.rpow_le_rpow_left_iff hq).mp hbound
  rw [Nat.cast_pow, Nat.cast_sub (by nlinarith : 1 ≤ j ^ 2), Nat.cast_pow, Nat.cast_one,
    Nat.cast_sub hj1, Nat.cast_one, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    Real.rpow_two] at hexp; nlinarith
/-- For every `q > 1` and `n > 1`, `assocNFunction (qPowSeq q n)` does not satisfy $\Delta^2$. -/
theorem not_satisfiesDeltaSqCond_assocNFunction_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    ¬ SatisfiesDeltaSqCond (assocNFunction (qPowSeq q n)) := fun hΔ ↦
  let hF := assocNFunction_isNFunction (isLCWeight_qPowSeq hq hn)
  not_satisfiesDelta3Cond_assocNFunction_qPowSeq hq hn
    (hΔ.satisfiesDelta3Cond (fun t _ ↦ hF.nonneg t) hF.tendsto_div_atTop)
/-- For every `q > 1` and `n > 1`, `qPowSeq q n` does not satisfy `HasDeltaSqSeq`. -/
theorem not_hasDeltaSqSeq_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    ¬ HasDeltaSqSeq (qPowSeq q n) := fun hΔ ↦
  not_satisfiesDeltaSqCond_assocNFunction_qPowSeq hq hn
    (((deltaSq_charact_tfae (isLCWeight_qPowSeq hq hn)).out 3 4).mp hΔ)
/-- **`\eqref{counterexamplesequ}` (first separation)**: there exists an $N$-function satisfying
both $\Delta_2$ and $\nabla_2$ but failing $\Delta^2$ (`assocNFunction (qPowSeq 2 2)`). -/
theorem exists_isNFunction_delta2_nabla2_not_deltaSq :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ SatisfiesDelta2Cond F ∧
      SatisfiesNabla2Cond F ∧ ¬ SatisfiesDeltaSqCond F :=
  ⟨assocNFunction (qPowSeq 2 2),
    assocNFunction_isNFunction (isLCWeight_qPowSeq one_lt_two one_lt_two),
    satisfiesDelta2Cond_assocNFunction_qPowSeq one_lt_two one_lt_two,
    satisfiesNabla2Cond_assocNFunction_qPowSeq one_lt_two one_lt_two,
    not_satisfiesDeltaSqCond_assocNFunction_qPowSeq one_lt_two one_lt_two⟩
/-- **`\eqref{counterexamplesequ}` (second separation)**: there exists an $N$-function satisfying
$\Delta^2$ but failing $\Delta_2$ (`assocNFunction (gevreySeq 1)`). -/
theorem exists_isNFunction_deltaSq_not_delta2 :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ SatisfiesDeltaSqCond F ∧
      ¬ SatisfiesDelta2Cond F :=
  ⟨assocNFunction (gevreySeq 1), assocNFunction_isNFunction (isLCWeight_gevreySeq zero_lt_one),
    satisfiesDeltaSqCond_assocNFunction_gevreySeq zero_lt_one,
    not_satisfiesDelta2Cond_assocNFunction_gevreySeq zero_lt_one⟩
/-- **`\eqref{counterexamplesequ}` (third separation)**: there exists an $N$-function satisfying
$\nabla_2$ but failing $\Delta_2$ (`assocNFunction (gevreySeq 1)`). -/
theorem exists_isNFunction_nabla2_not_delta2 :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ SatisfiesNabla2Cond F ∧
      ¬ SatisfiesDelta2Cond F :=
  ⟨assocNFunction (gevreySeq 1), assocNFunction_isNFunction (isLCWeight_gevreySeq zero_lt_one),
    satisfiesNabla2Cond_assocNFunction_gevreySeq zero_lt_one,
    not_satisfiesDelta2Cond_assocNFunction_gevreySeq zero_lt_one⟩
end DeltaSqExamples

/-! ### Moderate-growth sufficiency criterion (`Lemma \ref{sufficienDeltasquarelemma}`) -/

section SufficientDeltaSqLemma
private lemma prod_Icc_weightQuot_eq_div {M : ℕ → ℝ} (hM : IsLCWeight M) {a b : ℕ} (hab : a ≤ b) :
    M b = M a * ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i := by
  have hu : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [← hM.1.prod_weightQuot b, ← hM.1.prod_weightQuot a, hu,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
/-- Quotient characterization of moderate growth (`Lemma \ref{sufficienDeltasquarelemma}` proof):
for `M ∈ \mathcal{LC}`, `HasModerateGrowth M` holds if and only if
`∃ A ≥ 1, ∀ j, weightQuot M (2 * j) ≤ A * weightQuot M j`. -/
theorem hasModerateGrowth_iff_weightQuot_double {M : ℕ → ℝ} (hM : IsLCWeight M) :
    HasModerateGrowth M ↔ ∃ A ≥ (1 : ℝ), ∀ j : ℕ, weightQuot M (2 * j) ≤ A * weightQuot M j := by
  rw [hasModerateGrowth_iff_diag hM]; constructor
  · rintro ⟨B, hB1, hB⟩; refine ⟨B ^ 2, one_le_pow₀ hB1, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [mul_zero, weightQuot_zero_of_ne_zero (hM.ne_zero 0), mul_one]; exact one_le_pow₀ hB1
    · have hprod_ge : (weightQuot M (2 * j)) ^ (2 * j) * M (2 * j) ≤ M (4 * j) := by
        rw [prod_Icc_weightQuot_eq_div hM (by omega : 2 * j ≤ 4 * j), mul_comm (M (2 * j))]
        refine mul_le_mul_of_nonneg_right ((by rw [Finset.prod_const, Nat.card_Icc,
            show 4 * j + 1 - (2 * j + 1) = 2 * j by omega] :
          (weightQuot M (2 * j)) ^ (2 * j) =
            ∏ _i ∈ Finset.Icc (2 * j + 1) (4 * j), weightQuot M (2 * j)).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ (hM.weightQuot_pos _).le) fun i hi ↦
            hM.weightQuot_mono (by omega) (by simp only [Finset.mem_Icc] at hi; omega)))
          (hM.pos _).le
      have hstep1 : (weightQuot M (2 * j)) ^ (2 * j) ≤ B ^ (2 * j) * M (2 * j) :=
        le_of_mul_le_mul_right ((hprod_ge.trans (by
          simpa [show 2 * (2 * j) = 4 * j by omega] using hB (2 * j))).trans_eq (by ring))
          (hM.pos (2 * j))
      have hMj_le : M j ≤ (weightQuot M j) ^ j := by
        rw [← hM.1.prod_weightQuot j]
        exact (Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) fun i hi ↦
          hM.weightQuot_mono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans_eq
          (by rw [Finset.prod_const, Nat.card_Icc]; simp)
      have hB_pow : B ^ (2 * j) * B ^ j ≤ (B ^ 2) ^ (2 * j) := by
        rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hB1 (by omega : 2 * j + j ≤ 2 * (2 * j))
      exact (pow_le_pow_iff_left₀ (hM.weightQuot_pos _).le
        (mul_nonneg (pow_nonneg (zero_le_one.trans hB1) 2) (hM.weightQuot_pos j).le)
        (by omega : 2 * j ≠ 0)).mp (calc
          (weightQuot M (2 * j)) ^ (2 * j) ≤ B ^ (2 * j) * M (2 * j) := hstep1
          _ ≤ (B ^ (2 * j) * B ^ j) * (M j) ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB j) (by positivity)
          _ ≤ (B ^ 2) ^ (2 * j) * ((weightQuot M j) ^ j) ^ 2 := mul_le_mul hB_pow
            (pow_le_pow_left₀ (hM.pos j).le hMj_le 2) (sq_nonneg _) (by positivity)
          _ = (B ^ 2 * weightQuot M j) ^ (2 * j) := by
            rw [mul_pow, ← pow_mul (weightQuot M j), mul_comm j 2])
  · rintro ⟨A, hA1, hA⟩; refine ⟨A ^ 2, one_le_pow₀ hA1, fun j ↦ ?_⟩
    have hsplit : M (2 * j) =
        ∏ k ∈ Finset.Icc 1 j, (weightQuot M (2 * k - 1) * weightQuot M (2 * k)) := by
      induction j with
      | zero => simp [hM.zero_eq]
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), ← ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Ultradifferentiable.weightQuot_succ,
          Ultradifferentiable.weightQuot_succ]
        field_simp [hM.ne_zero (2 * m), hM.ne_zero (2 * m + 1)]
    rw [hsplit]
    calc ∏ k ∈ Finset.Icc 1 j, (weightQuot M (2 * k - 1) * weightQuot M (2 * k))
        ≤ ∏ k ∈ Finset.Icc 1 j, (A * weightQuot M k) ^ 2 :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (hM.weightQuot_pos _).le
            (hM.weightQuot_pos _).le) fun k hk ↦ by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; rw [sq]
            exact mul_le_mul ((hM.weightQuot_mono (by omega) (by omega)).trans (hA k)) (hA k)
              (hM.weightQuot_pos _).le (mul_nonneg (zero_le_one.trans hA1) (hM.weightQuot_pos k).le)
      _ = (A ^ 2) ^ j * (M j) ^ 2 := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
            Nat.card_Icc, Nat.add_sub_cancel_right, hM.1.prod_weightQuot j, pow_right_comm]
private lemma weightQuot_two_pow_mul_le {M : ℕ → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ j : ℕ, weightQuot M (2 * j) ≤ A * weightQuot M j) (k : ℕ) :
    ∀ j : ℕ, weightQuot M (2 ^ k * j) ≤ A ^ k * weightQuot M j := by
  induction k with
  | zero => intro j; simp
  | succ m ih =>
    intro j
    calc weightQuot M (2 ^ (m + 1) * j) = weightQuot M (2 * (2 ^ m * j)) := by ring_nf
      _ ≤ A * weightQuot M (2 ^ m * j) := hA (2 ^ m * j)
      _ ≤ A * (A ^ m * weightQuot M j) := mul_le_mul_of_nonneg_left (ih j) hA0
      _ = A ^ (m + 1) * weightQuot M j := by rw [pow_succ']; ring
private lemma exists_gt_lt_liminf {f : ℕ → ℝ} {a : ℝ}
    (h : (a : EReal) < Filter.liminf (fun n : ℕ ↦ (f n : EReal)) atTop) :
    ∃ b : ℝ, a < b ∧ (b : EReal) < Filter.liminf (fun n : ℕ ↦ (f n : EReal)) atTop := by
  cases hL : Filter.liminf (fun n : ℕ ↦ (f n : EReal)) atTop using EReal.rec
  · exact absurd (hL ▸ h) not_lt_bot
  · rename_i r; have hr : a < r := EReal.coe_lt_coe_iff.mp (hL ▸ h)
    exact ⟨(a + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · exact ⟨a + 1, by linarith, EReal.coe_lt_top (a + 1)⟩
private lemma tendsto_nat_div_add_two :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))
  rw [sub_zero] at h1
  exact h1.congr fun n ↦ by
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    push_cast; field_simp [hpos.ne']; ring
/-- **`Lemma \ref{sufficienDeltasquarelemma}`**: if `M ∈ \mathcal{LC}` has moderate growth and
satisfies `\eqref{sufficienDeltasquarelemmaequ}`, then `HasDeltaSqSeq M` holds, and consequently
both `assocNFunction M` and `phiAssocWeight M` satisfy $\Delta^2$. -/
theorem hasDeltaSqSeq_of_hasModerateGrowth_of_one_lt_liminf {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hmg : HasModerateGrowth M)
    (hlim : (1 : EReal) < Filter.liminf
      (fun n : ℕ ↦ (((weightQuot M (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : EReal)) atTop) :
    HasDeltaSqSeq M ∧ SatisfiesDeltaSqCond (assocNFunction M) ∧
      SatisfiesDeltaSqCond (phiAssocWeight M) := by
  obtain ⟨A', _, hA'⟩ := (hasModerateGrowth_iff_weightQuot_double hM).mp hmg
  let A : ℝ := max A' 2; have hA_gt1 : 1 < A := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt1
  have hA_step : ∀ j : ℕ, weightQuot M (2 * j) ≤ A * weightQuot M j := fun j ↦
    (hA' j).trans (mul_le_mul_of_nonneg_right (le_max_left A' 2) (hM.weightQuot_pos j).le)
  obtain ⟨δ, hδ1, hδ_lt⟩ := exists_gt_lt_liminf hlim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hδ_lt)
  let B : ℝ := Real.log A / Real.log δ + 1
  have hB1 : 1 < B := by linarith [div_pos (Real.log_pos hA_gt1) (Real.log_pos hδ1)]
  have hδ_pow : δ ^ (B - 1) = A := by
    rw [show B - 1 = Real.log A / Real.log δ by dsimp only [B]; ring,
      Real.rpow_def_of_pos (zero_lt_one.trans hδ1),
      mul_div_cancel₀ _ (Real.log_pos hδ1).ne', Real.exp_log hA_pos]
  have hseq : HasDeltaSqSeq M := by
    refine hasDeltaSqSeq_iff.mpr ⟨B, zero_lt_one.trans hB1, 2 ^ n₀, fun j hj ↦ ?_⟩
    have hj_pos : 0 < j := lt_of_lt_of_le (pow_pos zero_lt_two n₀) hj
    let n : ℕ := Nat.log 2 j
    have hjsq_le : j ^ 2 ≤ 2 ^ (n + 2) * 2 ^ n :=
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two j).le 2).trans_eq
        (by rw [← pow_mul, ← pow_add]; congr 1; omega)
    have hδ_n2 : δ ^ (n + 2) ≤ weightQuot M (2 ^ n) := by
      have hr := Real.rpow_le_rpow (zero_lt_one.trans hδ1).le
        (EReal.coe_lt_coe_iff.mp (hn₀ n (Nat.le_log_of_pow_le one_lt_two hj))).le
        (Nat.cast_nonneg (n + 2))
      rwa [← Real.rpow_mul (hM.weightQuot_pos _).le, one_div,
        inv_mul_cancel₀ (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one,
        Real.rpow_natCast] at hr
    have hAn2_le : A ^ (n + 2) ≤ (weightQuot M (2 ^ n)) ^ (B - 1) := by
      rw [← hδ_pow, ← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hδ1).le, mul_comm,
        Real.rpow_mul (zero_lt_one.trans hδ1).le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (pow_nonneg (zero_lt_one.trans hδ1).le _) hδ_n2 (sub_pos.mpr hB1).le
    calc weightQuot M (j ^ 2) ≤ weightQuot M (2 ^ (n + 2) * 2 ^ n) :=
          hM.weightQuot_mono (by nlinarith) hjsq_le
      _ ≤ A ^ (n + 2) * weightQuot M (2 ^ n) := weightQuot_two_pow_mul_le hA_pos.le hA_step _ _
      _ ≤ (weightQuot M (2 ^ n)) ^ (B - 1) * weightQuot M (2 ^ n) :=
          mul_le_mul_of_nonneg_right hAn2_le (hM.weightQuot_pos _).le
      _ = (weightQuot M (2 ^ n)) ^ B := by
          nth_rw 2 [← Real.rpow_one (weightQuot M (2 ^ n))]
          rw [← Real.rpow_add (hM.weightQuot_pos _), sub_add_cancel]
      _ ≤ (weightQuot M j) ^ B := Real.rpow_le_rpow (hM.weightQuot_pos _).le
          (hM.weightQuot_mono Nat.one_le_two_pow (Nat.pow_log_le_self 2 hj_pos.ne'))
          (zero_lt_one.trans hB1).le
  exact ⟨hseq, ((deltaSq_charact_tfae hM).out 3 4).mp hseq,
    ((deltaSq_charact_tfae hM).out 3 5).mp hseq⟩
/-- First remark after `Lemma \ref{sufficienDeltasquarelemma}` (line 1638):
`0 < liminf (μ_j / j)` implies `\eqref{sufficienDeltasquarelemmaequ}`. -/
theorem one_lt_liminf_weightQuot_pow_two_of_zero_lt_liminf_div {M : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf
      (fun j : ℕ ↦ ((weightQuot M j / (j : ℝ) : ℝ) : EReal)) atTop) :
    (1 : EReal) < Filter.liminf
      (fun n : ℕ ↦ (((weightQuot M (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : EReal)) atTop := by
  obtain ⟨ε, hε, hε_lt⟩ := exists_gt_lt_liminf hlim
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hε_lt)
  have hprod_two : Tendsto
      (fun n : ℕ ↦ ε ^ (1 / ((n + 2 : ℕ) : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / ((n + 2 : ℕ) : ℝ)))
      atTop (𝓝 2) := by
    simpa [Real.rpow_zero, Real.rpow_one] using
      ((Real.continuousAt_const_rpow hε.ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))).mul
        ((Real.continuousAt_const_rpow two_ne_zero).tendsto.comp tendsto_nat_div_add_two)
  have hev_ge : ∀ᶠ n : ℕ in atTop, ((3 / 2 : ℝ) : EReal) ≤
      (((weightQuot M (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : EReal) := by
    filter_upwards [hprod_two.eventually (Ici_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)),
      eventually_ge_atTop J] with n hn hnJ
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hμ_ge : ε * ((2 ^ n : ℕ) : ℝ) ≤ weightQuot M (2 ^ n) :=
      ((lt_div_iff₀ h2n_pos).mp (EReal.coe_lt_coe_iff.mp
        (hJ (2 ^ n) (hnJ.trans Nat.lt_two_pow_self.le)))).le
    have hr := Real.rpow_le_rpow (mul_nonneg hε.le h2n_pos.le) hμ_ge
      (by positivity : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ))
    rw [Real.mul_rpow hε.le h2n_pos.le, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul zero_le_two, mul_one_div] at hr
    exact EReal.coe_le_coe_iff.mpr (hn.trans hr)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    (Filter.le_liminf_of_le (by isBoundedDefault) hev_ge)
/-- Second remark after `Lemma \ref{sufficienDeltasquarelemma}` (line 1640): for every `s : ℝ`,
`(weightQuot (gevreySeq s) (2 ^ n)) ^ (1 / (n + 2)) → 2 ^ s`. -/
theorem tendsto_weightQuot_gevreySeq_pow_two_rpow (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (weightQuot (gevreySeq s) (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ s)) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) * s / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 s) :=
    (by simpa [one_mul] using tendsto_nat_div_add_two.mul_const s :
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 2 : ℕ) : ℝ) * s) atTop (𝓝 s)).congr fun n ↦ by ring
  refine ((Real.continuousAt_const_rpow two_ne_zero).tendsto.comp hratio).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [weightQuot_gevreySeq s Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
    mul_one_div]
/-- Second remark after `Lemma \ref{sufficienDeltasquarelemma}` (line 1640): every Gevrey sequence
`gevreySeq s` (`s > 0`) satisfies `\eqref{sufficienDeltasquarelemmaequ}`. -/
theorem one_lt_liminf_weightQuot_gevreySeq_pow_two {s : ℝ} (hs : 0 < s) :
    (1 : EReal) < Filter.liminf
      (fun n : ℕ ↦ (((weightQuot (gevreySeq s) (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : EReal))
      atTop := by
  have htend : Tendsto
      (fun n : ℕ ↦ (((weightQuot (gevreySeq s) (2 ^ n)) ^ (1 / ((n + 2 : ℕ) : ℝ)) : ℝ) : EReal))
      atTop (𝓝 (((2 : ℝ) ^ s : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (tendsto_weightQuot_gevreySeq_pow_two_rpow s)
  rw [htend.liminf_eq]; exact EReal.coe_lt_coe_iff.mpr (Real.one_lt_rpow one_lt_two hs)
/-- Second remark after `Lemma \ref{sufficienDeltasquarelemma}` (line 1640): for `s < 1`,
`weightQuot (gevreySeq s) j / j → 0`. -/
theorem tendsto_weightQuot_gevreySeq_div_zero {s : ℝ} (hs1 : s < 1) :
    Tendsto (fun j : ℕ ↦ weightQuot (gevreySeq s) j / (j : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hs1)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [Function.comp_apply, weightQuot_gevreySeq s hj, div_eq_mul_inv, ← Real.rpow_neg_one (j : ℝ),
    ← Real.rpow_add (Nat.cast_pos.mpr hj), show -(1 - s) = s + -1 by ring]
end SufficientDeltaSqLemma
end
end Papers.arxiv_2301_11594
