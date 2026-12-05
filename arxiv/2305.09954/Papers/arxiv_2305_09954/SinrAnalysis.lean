module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Papers.arxiv_2305_09954.MatchedFilter
public import Papers.arxiv_2305_09954.SinrDeterministic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Gaussian Pilot Expected SINR Analysis (`arXiv:2305.09954`)

Formalizes the i.i.d. circularly symmetric complex Gaussian pilot model
$p^l_k \sim \mathcal{CN}(0, 1)$, exact expected effective interference power (`\eqref{proof}`),
strict Cauchy–Schwarz interference variance suppression (`< 1`), and Proposition 1 proving
$\mathbb{E}[\mathrm{SINR}^{\mathrm{syn}}_k] <
\mathbb{E}[\mathrm{SINR}^{\mathrm{asy}}_k]$ from Section III-E (`\label{SINRana}`, lines 489–491,
517–527) of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and Chongwen Huang,
*"Asynchronous Grant-Free Random Access: Receiver Design with Partially Uni-Directional Message
Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.gaussianPilotMeasure`, `gaussianPilotMeasure_def`,
  `integral_normSq_pilot_eq_one`: i.i.d. $\mathcal{CN}(0, 1)$ pilot measure and unit power.
* `Papers.arxiv_2305_09954.integral_normSq_effPilot_eq`, `integral_normSq_effPilot_lt_one`:
  exact expected interference power and strict Cauchy–Schwarz suppression `< 1` (`\eqref{proof}`).
* `Papers.arxiv_2305_09954.integrable_sinrSyn`, `integrable_sinrAsy`,
  `expected_sinrSyn_le_expected_sinrAsy`, `expected_sinrSyn_lt_expected_sinrAsy`,
  `expected_sinrSyn_lt_expected_sinrAsy_of_strictMono`, `sinrAnalysis_concrete_witness`:
  integrability, weak dominance, Proposition 1, and concrete witness.

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-E (`\label{SINRana}`, lines 489–500, 517–527):
    * i.i.d. $\mathcal{CN}(0, 1)$ pilot model (line 517): `gaussianPilotMeasure`,
      `gaussianPilotMeasure_def`, `integral_normSq_pilot_eq_one`.
    * Eq. `\eqref{proof}` (lines 518–525): `integral_normSq_effPilot_eq`,
      `integral_normSq_effPilot_lt_one`.
    * Proposition 1 (`\label{prop}`, lines 489–491, `\eqref{aSINR}`, `\eqref{sSINR}`, line 525):
      `integrable_sinrSyn`, `integrable_sinrAsy`, `expected_sinrSyn_le_expected_sinrAsy`,
      `expected_sinrSyn_lt_expected_sinrAsy`, `expected_sinrSyn_lt_expected_sinrAsy_of_strictMono`,
      `sinrAnalysis_concrete_witness`.

## Formalization Notes

None (uses the repaired effective pilot definition `effPilot` from `MatchedFilter.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

/-! ### Gaussian Pilot Expected SINR Analysis and Proposition 1 -/

/-- Standard i.i.d. proper complex Gaussian pilot distribution
`p^l_k ~ CN(0, 1)` across `(k, l) : Fin K × Fin L_p`. -/
noncomputable def gaussianPilotMeasure (K L_p : ℕ) : Measure (Fin K × Fin L_p → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin L_p → ℂ) 1

/-- Definitional unfolding of `gaussianPilotMeasure`. -/
theorem gaussianPilotMeasure_def (K L_p : ℕ) :
    gaussianPilotMeasure K L_p =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin L_p → ℂ) 1 :=
  rfl

private def effPilotShift {K L_p : ℕ} (k k' : Fin K) (l : Fin L_p) : ℤ :=
  if k < k' then (l : ℤ) - 1 else (l : ℤ)

private noncomputable def effPilotCoeffA {K : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) : ℝ :=
  if k' = k then 1 else if k' < k then w.autocorr (τ k - τ k') else w.autocorr (T_s - (τ k' - τ k))

private noncomputable def effPilotCoeffB {K : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) : ℝ :=
  if k' = k then 0 else if k' < k then w.autocorr (T_s - (τ k - τ k')) else w.autocorr (τ k' - τ k)

private noncomputable def effPilotCoeff {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l l'' : Fin L_p) : ℂ :=
  (if (l'' : ℤ) = effPilotShift k k' l then (effPilotCoeffA w τ k k' : ℂ) else 0) +
    (if (l'' : ℤ) = effPilotShift k k' l + 1 then (effPilotCoeffB w τ k k' : ℂ) else 0)

private lemma sum_fin_ite_int_eq {α : Type*} [AddCommMonoid α] {L_p : ℕ}
    (s : ℤ) (f : Fin L_p → α) :
    (∑ l' : Fin L_p, if (l' : ℤ) = s then f l' else 0) =
      if h : 0 ≤ s ∧ s < L_p then f ⟨s.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0 := by
  split_ifs with hs
  · have hcongr : (∑ l' : Fin L_p, if (l' : ℤ) = s then f l' else 0) =
        ∑ l' : Fin L_p, if l' = ⟨s.toNat, (Int.toNat_lt hs.1).mpr hs.2⟩ then f l' else 0 :=
      Finset.sum_congr rfl fun l' _ ↦ by
        simp only [Fin.ext_iff]; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hcongr, Finset.sum_ite_eq' Finset.univ _ f]
    simp
  · exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hs (by omega))

private lemma sum_fin_eq_int_shift_sinr {L_p : ℕ} (q : Fin L_p → ℂ) (s : ℤ) (a : ℂ) :
    (∑ l' : Fin L_p, if (l' : ℤ) = s then q l' * a else 0) = pilotExt q s * a := by
  rw [sum_fin_ite_int_eq, pilotExt_def]
  split_ifs <;> simp

private lemma sum_fin_shift_add_sinr {L_p : ℕ} (q : Fin L_p → ℂ) (s : ℤ) (a b : ℂ) :
    (∑ l' : Fin L_p, q l' *
      ((if (l' : ℤ) = s then a else 0) + (if (l' : ℤ) = s + 1 then b else 0))) =
      pilotExt q s * a + pilotExt q (s + 1) * b := by
  rw [← sum_fin_eq_int_shift_sinr, ← sum_fin_eq_int_shift_sinr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rcases eq_or_ne (l' : ℤ) s with h1 | h1
  · simp [h1]
  · by_cases h2 : (l' : ℤ) = s + 1 <;> simp [h1, h2]

private lemma sum_mul_effPilotCoeff_eq_effPilot {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (k k' : Fin K) (l : Fin L_p) :
    (∑ l'' : Fin L_p, p k' l'' * effPilotCoeff w τ k k' l l'') = effPilot w p τ k k' l := by
  simp only [effPilotCoeff, sum_fin_shift_add_sinr]
  rcases lt_trichotomy k' k with hk | rfl | hk
  · rw [effPilot_of_lt w p τ hk l]
    simp [effPilotShift, effPilotCoeffA, effPilotCoeffB, hk.ne, hk, not_lt_of_gt hk]
  · rw [effPilot_self]
    simp [effPilotShift, effPilotCoeffA, effPilotCoeffB, pilotExt_natCast (p k') l.isLt]
  · rw [effPilot_of_gt w p τ hk l]
    have hidx : (l : ℤ) - 1 + 1 = (l : ℤ) := by ring
    simp [effPilotShift, effPilotCoeffA, effPilotCoeffB, hk.ne', hk, not_lt_of_gt hk, hidx]

private noncomputable def effPilotVar {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) : ℝ :=
  ∑ l'' : Fin L_p, Complex.normSq (effPilotCoeff w τ k k' l l'')

private lemma effPilotVar_nonneg {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) : 0 ≤ effPilotVar w τ k k' l :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma sum_ite_eq_int_ofReal_normSq {L_p : ℕ} (s : ℤ) (a : ℝ) :
    (∑ l'' : Fin L_p, Complex.normSq (if (l'' : ℤ) = s then (a : ℂ) else 0)) =
      if 0 ≤ s ∧ s < L_p then a ^ 2 else 0 := by
  have hcongr : (∑ l'' : Fin L_p, Complex.normSq (if (l'' : ℤ) = s then (a : ℂ) else 0)) =
      ∑ l'' : Fin L_p, if (l'' : ℤ) = s then a ^ 2 else 0 :=
    Finset.sum_congr rfl fun l'' _ ↦ by by_cases h : (l'' : ℤ) = s <;> simp [h, sq]
  rw [hcongr, sum_fin_ite_int_eq]
  split_ifs <;> rfl

private lemma effPilotVar_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) :
    effPilotVar w τ k k' l =
      (if 0 ≤ effPilotShift k k' l ∧ effPilotShift k k' l < L_p then
        (effPilotCoeffA w τ k k') ^ 2 else 0) +
        (if 0 ≤ effPilotShift k k' l + 1 ∧ effPilotShift k k' l + 1 < L_p then
          (effPilotCoeffB w τ k k') ^ 2 else 0) := by
  rw [← sum_ite_eq_int_ofReal_normSq (effPilotShift k k' l) (effPilotCoeffA w τ k k'),
    ← sum_ite_eq_int_ofReal_normSq (effPilotShift k k' l + 1) (effPilotCoeffB w τ k k'),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l'' _ ↦ ?_
  by_cases h1 : (l'' : ℤ) = effPilotShift k k' l
  · have h2 : (l'' : ℤ) ≠ effPilotShift k k' l + 1 := by omega
    simp [effPilotCoeff, h1]
  · by_cases h2 : (l'' : ℤ) = effPilotShift k k' l + 1 <;> simp [effPilotCoeff, h1]

private lemma effPilotVar_self {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) : effPilotVar w τ k k l = 1 := by
  rw [effPilotVar_eq]
  simp [effPilotShift, effPilotCoeffA, effPilotCoeffB, Int.ofNat_lt.mpr l.isLt]

private lemma effPilotVar_lt_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {k k' : Fin K} (hk : k' < k) (l : Fin L_p) :
    effPilotVar w τ k k' l =
      (w.autocorr (τ k - τ k')) ^ 2 +
        (if (l : ℕ) + 1 < L_p then (w.autocorr (T_s - (τ k - τ k'))) ^ 2 else 0) := by
  rw [effPilotVar_eq]
  have hl0 : (0 : ℤ) ≤ (l : ℤ) ∧ (l : ℤ) < L_p :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr l.isLt⟩
  have hiff : ((0 : ℤ) ≤ (l : ℤ) + 1 ∧ (l : ℤ) + 1 < L_p) ↔ (l : ℕ) + 1 < L_p := by omega
  simp only [effPilotShift, effPilotCoeffA, effPilotCoeffB, hk.ne, hk, not_lt_of_gt hk, ↓reduceIte,
    and_self, hl0, hiff]

private lemma effPilotVar_gt_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {k k' : Fin K} (hk : k < k') (l : Fin L_p) :
    effPilotVar w τ k k' l =
      (if 0 < (l : ℕ) then (w.autocorr (T_s - (τ k' - τ k))) ^ 2 else 0) +
        (w.autocorr (τ k' - τ k)) ^ 2 := by
  rw [effPilotVar_eq]
  have hl1 : (0 : ℤ) ≤ (l : ℤ) - 1 + 1 ∧ (l : ℤ) - 1 + 1 < L_p := by omega
  have hiff : ((0 : ℤ) ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < L_p) ↔ 0 < (l : ℕ) := by omega
  simp only [effPilotShift, effPilotCoeffA, effPilotCoeffB, hk.ne', hk, not_lt_of_gt hk, ↓reduceIte,
    and_self, hl1, hiff]

private lemma autocorr_sq_add_le_abs {T_s : ℝ} (w : PulseWaveform T_s) (δ : ℝ) :
    (w.autocorr δ) ^ 2 + (w.autocorr (T_s - δ)) ^ 2 ≤
      (w.autocorr |δ|) ^ 2 + (w.autocorr (T_s - |δ|)) ^ 2 := by
  rcases le_total 0 δ with h0 | h0
  · rw [abs_of_nonneg h0]
  · have hvan : w.autocorr (T_s - δ) = 0 :=
      w.autocorr_eq_zero_of_abs_ge ((by linarith : T_s ≤ T_s - δ).trans (le_abs_self _))
    rw [hvan, zero_pow two_ne_zero, add_zero, abs_of_nonpos h0, w.autocorr_neg]
    exact le_add_of_nonneg_right (sq_nonneg _)

private lemma effPilotVar_le_autocorr_sq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k) (l : Fin L_p) :
    effPilotVar w τ k k' l ≤
      (w.autocorr |τ k - τ k'|) ^ 2 + (w.autocorr (T_s - |τ k - τ k'|)) ^ 2 := by
  rw [effPilotVar_eq]
  have hle : ∀ {P : Prop} [Decidable P] (x : ℝ), (if P then x ^ 2 else 0) ≤ x ^ 2 :=
    fun _ ↦ by split_ifs <;> simp [sq_nonneg]
  refine (add_le_add (hle _) (hle _)).trans ?_
  rcases lt_or_gt_of_ne hne with hk | hk
  · simp only [effPilotCoeffA, effPilotCoeffB, hk.ne, hk, ↓reduceIte]
    exact autocorr_sq_add_le_abs w (τ k - τ k')
  · simp only [effPilotCoeffA, effPilotCoeffB, hk.ne', not_lt_of_gt hk, ↓reduceIte]
    rw [add_comm, abs_sub_comm]
    exact autocorr_sq_add_le_abs w (τ k' - τ k)

private lemma effPilotVar_le_one {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) : effPilotVar w τ k k' l ≤ 1 := by
  rcases eq_or_ne k' k with rfl | hne
  · rw [effPilotVar_self]
  · exact (effPilotVar_le_autocorr_sq w τ hne l).trans
      (w.autocorr_sq_add_autocorr_sub_sq_le_one |τ k - τ k'|)

private lemma effPilotVar_lt_one {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k)
    (hpos : 0 < |τ k - τ k'|) (hlt : |τ k - τ k'| < T_s) (l : Fin L_p) :
    effPilotVar w τ k k' l < 1 :=
  (effPilotVar_le_autocorr_sq w τ hne l).trans_lt
    (w.autocorr_sq_add_autocorr_sub_sq_lt_one hpos hlt)

private noncomputable def effPilotMatrixMap {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) : Matrix (Fin K) (Fin K × Fin L_p) ℂ :=
  Matrix.of fun k' kl'' ↦ if kl''.1 = k' then effPilotCoeff w τ k k' l kl''.2 else 0

private lemma effPilotMatrixMap_mulVec {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) (p : Fin K × Fin L_p → ℂ) (k' : Fin K) :
    (effPilotMatrixMap w τ k l *ᵥ p) k' = effPilot w (fun a b ↦ p (a, b)) τ k k' l := by
  simp only [effPilotMatrixMap, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  have hcongr : (∑ x : Fin K, ∑ y : Fin L_p,
      (if x = k' then effPilotCoeff w τ k k' l y else 0) * p (x, y)) =
      ∑ x : Fin K, if x = k' then ∑ y : Fin L_p, p (x, y) * effPilotCoeff w τ k k' l y else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x = k'
      · subst hx; simp only [↓reduceIte, mul_comm]
      · simp [hx]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ k'
    (fun x ↦ ∑ y : Fin L_p, p (x, y) * effPilotCoeff w τ k k' l y),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ k')))]
  exact sum_mul_effPilotCoeff_eq_effPilot w (fun a b ↦ p (a, b)) τ k k' l

private lemma effPilotMatrixMap_mul_one_mul_conjTranspose {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    effPilotMatrixMap w τ k l * (1 : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ) *
        (effPilotMatrixMap w τ k l)ᴴ =
      Matrix.diagonal fun k' : Fin K ↦ (effPilotVar w τ k k' l : ℂ) := by
  rw [Matrix.mul_one]
  ext k₁ k₂
  simp only [Matrix.mul_apply, effPilotMatrixMap, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  by_cases h12 : k₁ = k₂
  · subst h12
    have hcongr : (∑ x : Fin K, ∑ y : Fin L_p,
        (if x = k₁ then effPilotCoeff w τ k k₁ l y else 0) *
          star (if x = k₁ then effPilotCoeff w τ k k₁ l y else 0)) =
        ∑ x : Fin K, if x = k₁ then (effPilotVar w τ k k₁ l : ℂ) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x = k₁ <;> simp [hx, effPilotVar, Complex.ofReal_sum, Complex.mul_conj]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ k₁]
    simp
  · simp only [h12, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      by_cases hx : x = k₁ <;> simp [hx, h12]

private lemma map_effPilot_gaussianPilotMeasure {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    (gaussianPilotMeasure K L_p).map (fun p k' ↦ effPilot w (fun a b ↦ p (a, b)) τ k k' l) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
        (Matrix.diagonal fun k' : Fin K ↦ (effPilotVar w τ k k' l : ℂ)) := by
  have hfun : (fun p : Fin K × Fin L_p → ℂ ↦
      fun k' ↦ effPilot w (fun a b ↦ p (a, b)) τ k k' l) =
      fun p ↦ effPilotMatrixMap w τ k l *ᵥ p + 0 :=
    funext fun p ↦ funext fun k' ↦ by simp [effPilotMatrixMap_mulVec]
  rw [gaussianPilotMeasure_def, hfun,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
      Matrix.PosSemidef.one (effPilotMatrixMap w τ k l) 0,
    Matrix.mulVec_zero, add_zero, effPilotMatrixMap_mul_one_mul_conjTranspose]

/-- Under `gaussianPilotMeasure K L_p` (`p^l_k ~ CN(0, 1)`), every raw pilot symbol has unit
expected squared modulus `E[|p^l_k|^2] = 1`. -/
theorem integral_normSq_pilot_eq_one (K L_p : ℕ) (k : Fin K) (l : Fin L_p) :
    ∫ p : Fin K × Fin L_p → ℂ, Complex.normSq (p (k, l))
      ∂gaussianPilotMeasure K L_p = 1 := by
  simp_rw [Complex.normSq_eq_norm_sq]
  simpa [gaussianPilotMeasure_def] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin K × Fin L_p → ℂ) Matrix.PosSemidef.one (k, l)

/-- Exact expected interference power `E[|p̄^l_{k,k'}|^2]` under i.i.d. `CN(0, 1)` pilots: equals
`1` for `k' = k` and equals the truncated sum of squared waveform auto-correlations for `k' ≠ k`
(Eq. `\eqref{proof}`). -/
theorem integral_normSq_effPilot_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) :
    ∫ p : Fin K × Fin L_p → ℂ,
        Complex.normSq (effPilot w (fun a b ↦ p (a, b)) τ k k' l)
        ∂gaussianPilotMeasure K L_p =
      if k' = k then 1
      else if k' < k then
        (w.autocorr (τ k - τ k')) ^ 2 +
          (if (l : ℕ) + 1 < L_p then (w.autocorr (T_s - (τ k - τ k'))) ^ 2 else 0)
      else
        (if 0 < (l : ℕ) then (w.autocorr (T_s - (τ k' - τ k))) ^ 2 else 0) +
          (w.autocorr (τ k' - τ k)) ^ 2 := by
  have hf_meas : Measurable (fun p : Fin K × Fin L_p → ℂ ↦
      fun a ↦ effPilot w (fun c e ↦ p (c, e)) τ k a l) := by
    have hfun : (fun p : Fin K × Fin L_p → ℂ ↦
        fun a ↦ effPilot w (fun c e ↦ p (c, e)) τ k a l) =
        fun p ↦ effPilotMatrixMap w τ k l *ᵥ p :=
      funext fun p ↦ funext fun a ↦ (effPilotMatrixMap_mulVec w τ k l p a).symm
    exact hfun ▸ Continuous.measurable (by fun_prop)
  have hint := integral_map (μ := gaussianPilotMeasure K L_p) hf_meas.aemeasurable
    (by fun_prop : Continuous (fun z : Fin K → ℂ ↦ ‖z k' - 0‖ ^ 2)).aestronglyMeasurable
  simp_rw [sub_zero, ← Complex.normSq_eq_norm_sq] at hint
  rw [← hint, map_effPilot_gaussianPilotMeasure]
  simp_rw [Complex.normSq_eq_norm_sq]
  have hcov : (Matrix.diagonal fun a : Fin K ↦ (effPilotVar w τ k a l : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun a ↦
      Complex.nonneg_iff.mpr ⟨effPilotVar_nonneg w τ k a l, rfl⟩
  have hint0 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin K → ℂ) hcov k'
  simp only [Pi.zero_apply, sub_zero, Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_re] at hint0
  rw [hint0]
  rcases lt_trichotomy k' k with hk | rfl | hk
  · rw [effPilotVar_lt_eq w τ hk l]; simp [hk.ne, hk]
  · rw [effPilotVar_self]; simp
  · rw [effPilotVar_gt_eq w τ hk l]; simp [hk.ne', not_lt_of_gt hk]

/-- Strict Cauchy–Schwarz suppression of expected cross-user interference power
`E[|p̄^l_{k,k'}|^2] < 1` under i.i.d. `CN(0, 1)` pilots whenever `0 < |τ k - τ k'| < T_s`
(Eq. `\eqref{proof}`). -/
theorem integral_normSq_effPilot_lt_one {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {k k' : Fin K} (hne : k' ≠ k)
    (hpos : 0 < |τ k - τ k'|) (hlt : |τ k - τ k'| < T_s) (l : Fin L_p) :
    ∫ p : Fin K × Fin L_p → ℂ,
        Complex.normSq (effPilot w (fun a b ↦ p (a, b)) τ k k' l)
        ∂gaussianPilotMeasure K L_p < 1 := by
  have hvar := effPilotVar_lt_one w τ hne hpos hlt l
  rw [integral_normSq_effPilot_eq w τ k k' l]
  rcases lt_or_gt_of_ne hne with hk | hk
  · simpa [hk.ne, hk, ← effPilotVar_lt_eq w τ hk l] using hvar
  · simpa [hk.ne', not_lt_of_gt hk, ← effPilotVar_gt_eq w τ hk l] using hvar

private noncomputable def sinrVec {K : ℕ} (d : Fin K → ℝ) (lamHat : ℝ) (vBwd : Fin K → ℝ)
    (k : Fin K) (z : Fin K → ℂ) : ℝ :=
  Complex.normSq (z k) /
    (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, vBwd k' * (d k' * Complex.normSq (z k')))

private lemma sinrVec_den_le {K : ℕ} (d : Fin K → ℝ) (hd : ∀ k', 0 ≤ d k')
    (lamHat : ℝ) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (z : Fin K → ℂ) :
    lamHat⁻¹ ≤ lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, vBwd k' * (d k' * Complex.normSq (z k')) :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k' hk' ↦
    mul_nonneg (hv k' hk') (mul_nonneg (hd k') (Complex.normSq_nonneg _)))

private lemma sinrVec_continuous {K : ℕ} (d : Fin K → ℝ) (hd : ∀ k', 0 ≤ d k')
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') :
    Continuous (sinrVec d lamHat vBwd k) :=
  Continuous.div (by fun_prop) (by fun_prop) fun z ↦
    ((inv_pos.mpr hlam).trans_le (sinrVec_den_le d hd lamHat k hv z)).ne'

private lemma integrable_sinrVec_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} (d : Fin K → ℝ) (hd : ∀ k', 0 ≤ d k')
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k')
    (g : Ω → Fin K → ℂ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun ω ↦ ‖g ω k - 0‖ ^ 2) μ) :
    Integrable (fun ω ↦ sinrVec d lamHat vBwd k (g ω)) μ := by
  refine Integrable.mono' (hg_int.const_mul lamHat)
    ((sinrVec_continuous d hd hlam k hv).comp_aestronglyMeasurable hg_meas)
    (ae_of_all _ fun ω ↦ ?_)
  have hden := sinrVec_den_le d hd lamHat k hv (g ω)
  have hnonneg : 0 ≤ sinrVec d lamHat vBwd k (g ω) :=
    div_nonneg (Complex.normSq_nonneg _) ((inv_pos.mpr hlam).trans_le hden).le
  rw [Real.norm_of_nonneg hnonneg]
  have hdiv : sinrVec d lamHat vBwd k (g ω) ≤ lamHat * Complex.normSq (g ω k) := by
    simpa only [sinrVec, div_inv_eq_mul, mul_comm] using
      div_le_div_of_nonneg_left (Complex.normSq_nonneg (g ω k)) (inv_pos.mpr hlam) hden
  simpa only [sub_zero, ← Complex.normSq_eq_norm_sq] using hdiv

private lemma integrable_sinrVec {K : ℕ} (d : Fin K → ℝ) (hd : ∀ k', 0 ≤ d k')
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') :
    Integrable (sinrVec d lamHat vBwd k)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1) :=
  integrable_sinrVec_of_integrable d hd hlam k hv id aestronglyMeasurable_id
    (by simpa only [Pi.zero_apply, id_eq] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 1 k)

private lemma integrable_sinrVec_one_comp {K L_p : ℕ}
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k')
    (l : Fin L_p) (f : (Fin K × Fin L_p → ℂ) → (Fin K → ℂ))
    (hf_cont : Continuous f) (hf_k : ∀ p, f p k = p (k, l)) :
    Integrable (fun p ↦ sinrVec (fun _ ↦ 1) lamHat vBwd k (f p))
      (gaussianPilotMeasure K L_p) :=
  integrable_sinrVec_of_integrable (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv f
    hf_cont.aestronglyMeasurable
    (by simpa only [gaussianPilotMeasure_def, Pi.zero_apply, hf_k] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 1 (k, l))

private lemma sinrVec_le_sinrVec_of_le {K : ℕ} (k : Fin K) (d : Fin K → ℝ) (hd0 : ∀ k', 0 ≤ d k')
    (hd1 : ∀ k' ∈ Finset.univ.erase k, d k' ≤ 1)
    {lamHat : ℝ} (hlam : 0 < lamHat)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (z : Fin K → ℂ) :
    sinrVec (fun _ ↦ 1) lamHat vBwd k z ≤ sinrVec d lamHat vBwd k z :=
  div_le_div_of_nonneg_left (Complex.normSq_nonneg _)
    ((inv_pos.mpr hlam).trans_le (sinrVec_den_le d hd0 lamHat k hv z))
    (add_le_add le_rfl (Finset.sum_le_sum fun k' hk' ↦ mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul_of_nonneg_right (hd1 k' hk') (Complex.normSq_nonneg (z k')))
      (hv k' hk')))

private lemma sinrVec_lt_sinrVec_at_one {K : ℕ} (k : Fin K) (d : Fin K → ℝ) (hd0 : ∀ k', 0 ≤ d k')
    (hd1 : ∀ k' ∈ Finset.univ.erase k, d k' ≤ 1)
    {lamHat : ℝ} (hlam : 0 < lamHat)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k')
    {k₀ : Fin K} (hk₀ : k₀ ∈ Finset.univ.erase k)
    (hv₀ : 0 < vBwd k₀) (hd₀ : d k₀ < 1) :
    sinrVec (fun _ ↦ 1) lamHat vBwd k (fun _ ↦ 1) <
      sinrVec d lamHat vBwd k (fun _ ↦ 1) := by
  unfold sinrVec
  simp only [Complex.normSq_one, mul_one]
  have h2 : 0 ≤ ∑ k' ∈ Finset.univ.erase k, vBwd k' * d k' :=
    Finset.sum_nonneg fun k' hk' ↦ mul_nonneg (hv k' hk') (hd0 k')
  refine div_lt_div_of_pos_left zero_lt_one (by linarith [inv_pos.mpr hlam]) ?_
  have hsum : ∑ k' ∈ Finset.univ.erase k, vBwd k' * d k' <
      ∑ k' ∈ Finset.univ.erase k, vBwd k' := by
    simpa only [mul_one] using
      Finset.sum_lt_sum (fun k' hk' ↦ mul_le_mul_of_nonneg_left (hd1 k' hk') (hv k' hk'))
        ⟨k₀, hk₀, mul_lt_mul_of_pos_left hd₀ hv₀⟩
  linarith

private lemma measure_pos_of_open_properComplexGaussian_one {K : ℕ} (U : Set (Fin K → ℂ))
    (hopen : IsOpen U) (hne : U.Nonempty) :
    0 < TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 U := by
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    withDensity_apply _ hopen.measurableSet]
  by_contra hle
  have hz : ∫⁻ z in U, TauCeti.Probability.properComplexGaussianPDF (0 : Fin K → ℂ) 1 z = 0 :=
    le_zero_iff.mp (not_lt.mp hle)
  have hae : ∀ᵐ z ∂(volume.restrict U),
      TauCeti.Probability.properComplexGaussianPDF (0 : Fin K → ℂ) 1 z = 0 :=
    (lintegral_eq_zero_iff (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1)).mp hz
  have hfalse : ∀ᵐ z ∂(volume.restrict U), False :=
    hae.mono fun z hfz ↦
      (TauCeti.Probability.properComplexGaussianPDF_pos (0 : Fin K → ℂ) z
        Matrix.PosDef.one).ne' hfz
  have hzero : volume U = 0 := by
    simpa [ae_iff] using hfalse
  exact (hopen.measure_pos volume hne).ne' hzero

private lemma integral_sinrSyn_eq {K L_p : ℕ}
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (l : Fin L_p) :
    (∫ p : Fin K × Fin L_p → ℂ, sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p) =
      ∫ z : Fin K → ℂ, sinrVec (fun _ ↦ 1) lamHat vBwd k z
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
  let f : Fin K → Fin K × Fin L_p := fun k' ↦ (k', l)
  have hmap : (gaussianPilotMeasure K L_p).map (fun p ↦ p ∘ f) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
    rw [gaussianPilotMeasure_def,
      TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one f]
    congr 1; ext k₁ k₂; simp [f, Matrix.submatrix_apply, Matrix.one_apply]
  have hint := integral_map (μ := gaussianPilotMeasure K L_p)
    (Continuous.measurable (by fun_prop : Continuous fun p : Fin K × Fin L_p →
      ℂ ↦ p ∘ f)).aemeasurable
    (sinrVec_continuous (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv).aestronglyMeasurable
  have hcomp : (fun p : Fin K × Fin L_p → ℂ ↦ sinrVec (fun _ ↦ 1) lamHat vBwd k (p ∘ f)) =
      fun p ↦ sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l :=
    funext fun p ↦ by simp [sinrVec, sinrSyn_def, f]
  rw [hcomp, hmap] at hint
  exact hint.symm

private lemma integral_sinrAsy_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (l : Fin L_p) :
    (∫ p : Fin K × Fin L_p → ℂ, sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p) =
      ∫ z : Fin K → ℂ, sinrVec (fun k' ↦ effPilotVar w τ k k' l) lamHat vBwd k z
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
  let d : Fin K → ℝ := fun k' ↦ effPilotVar w τ k k' l
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun k' ↦ ((Real.sqrt (d k') : ℝ) : ℂ)
  have hDcov : D * (1 : Matrix (Fin K) (Fin K) ℂ) * Dᴴ =
      Matrix.diagonal fun k' : Fin K ↦ (d k' : ℂ) := by
    rw [Matrix.mul_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun k' ↦ ?_)
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (effPilotVar_nonneg w τ k k' l)]
  have hg1_cont := sinrVec_continuous (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv
  have hfP_meas : Measurable (fun p : Fin K × Fin L_p → ℂ ↦
      fun a ↦ effPilot w (fun c e ↦ p (c, e)) τ k a l) := by
    have hfun : (fun p : Fin K × Fin L_p → ℂ ↦
        fun a ↦ effPilot w (fun c e ↦ p (c, e)) τ k a l) =
        fun p ↦ effPilotMatrixMap w τ k l *ᵥ p :=
      funext fun p ↦ funext fun a ↦ (effPilotMatrixMap_mulVec w τ k l p a).symm
    exact hfun ▸ Continuous.measurable (by fun_prop)
  have hint1 := integral_map (μ := gaussianPilotMeasure K L_p)
    hfP_meas.aemeasurable hg1_cont.aestronglyMeasurable
  have hint2 := integral_map
    (μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1)
    (Continuous.measurable (by fun_prop : Continuous fun z : Fin K → ℂ ↦ D *ᵥ z + 0)).aemeasurable
    hg1_cont.aestronglyMeasurable
  have hcomp1 : (fun p : Fin K × Fin L_p → ℂ ↦
      sinrVec (fun _ ↦ 1) lamHat vBwd k (fun a ↦ effPilot w (fun c e ↦ p (c, e)) τ k a l)) =
      fun p ↦ sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l :=
    funext fun p ↦ by simp [sinrVec, sinrAsy_def]
  have hcomp2 : (fun z : Fin K → ℂ ↦ sinrVec (fun _ ↦ 1) lamHat vBwd k (D *ᵥ z + 0)) =
      sinrVec d lamHat vBwd k := by
    ext z
    simp only [sinrVec, Pi.add_apply, Pi.zero_apply, add_zero, D, Matrix.mulVec_diagonal, one_mul]
    have hns : ∀ a, Complex.normSq (((Real.sqrt (d a) : ℝ) : ℂ) * z a) =
        d a * Complex.normSq (z a) := fun a ↦ by
      rw [Complex.normSq_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt (effPilotVar_nonneg w τ k a l)]
    simp_rw [hns, d, effPilotVar_self, one_mul]
  rw [hcomp1, map_effPilot_gaussianPilotMeasure w τ k l] at hint1
  rw [hcomp2, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    Matrix.PosSemidef.one D 0, hDcov] at hint2
  simp only [Matrix.mulVec_zero, add_zero] at hint2
  exact hint1.symm.trans hint2

/-- Integrability of `sinrSyn` under i.i.d. `CN(0, 1)` pilots when `0 < lamHat` and
`∀ k' ≠ k, 0 ≤ vBwd k'`. -/
theorem integrable_sinrSyn {K L_p : ℕ}
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (l : Fin L_p) :
    Integrable (fun p : Fin K × Fin L_p → ℂ ↦ sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l)
      (gaussianPilotMeasure K L_p) := by
  have hfun : (fun p : Fin K × Fin L_p → ℂ ↦ sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l) =
      fun p ↦ sinrVec (fun _ ↦ 1) lamHat vBwd k (fun k' ↦ p (k', l)) :=
    funext fun p ↦ by simp [sinrVec, sinrSyn_def]
  rw [hfun]
  exact integrable_sinrVec_one_comp hlam k hv l (fun p k' ↦ p (k', l)) (by fun_prop) (fun _ ↦ rfl)

/-- Integrability of `sinrAsy` under i.i.d. `CN(0, 1)` pilots when `0 < lamHat` and
`∀ k' ≠ k, 0 ≤ vBwd k'`. -/
theorem integrable_sinrAsy {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (l : Fin L_p) :
    Integrable (fun p : Fin K × Fin L_p → ℂ ↦ sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l)
      (gaussianPilotMeasure K L_p) := by
  have hfun : (fun p : Fin K × Fin L_p → ℂ ↦
      sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l) =
      fun p ↦ sinrVec (fun _ ↦ 1) lamHat vBwd k (effPilotMatrixMap w τ k l *ᵥ p) :=
    funext fun p ↦ by simp [sinrVec, sinrAsy_def, effPilotMatrixMap_mulVec]
  rw [hfun]
  exact integrable_sinrVec_one_comp hlam k hv l (fun p ↦ effPilotMatrixMap w τ k l *ᵥ p)
    (by fun_prop) fun p ↦ by rw [effPilotMatrixMap_mulVec, effPilot_self]

/-- Weak expected SINR inequality $\mathbb{E}[\mathrm{SINR}^{\mathrm{syn}}_k] \le
\mathbb{E}[\mathrm{SINR}^{\mathrm{asy}}_k]$ under i.i.d. `CN(0, 1)` pilots for any delay profile.
-/
theorem expected_sinrSyn_le_expected_sinrAsy {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (k : Fin K)
    {lamHat : ℝ} (hlam : 0 < lamHat)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k') (l : Fin L_p) :
    (∫ p : Fin K × Fin L_p → ℂ, sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p) ≤
    ∫ p : Fin K × Fin L_p → ℂ, sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p := by
  rw [integral_sinrSyn_eq hlam k hv l, integral_sinrAsy_eq w τ hlam k hv l]
  let d : Fin K → ℝ := fun k' ↦ effPilotVar w τ k k' l
  have hd0 : ∀ k', 0 ≤ d k' := fun k' ↦ effPilotVar_nonneg w τ k k' l
  exact integral_mono (integrable_sinrVec (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv)
    (integrable_sinrVec d hd0 hlam k hv)
    (sinrVec_le_sinrVec_of_le k d hd0 (fun k' _ ↦ effPilotVar_le_one w τ k k' l) hlam hv)

/-- **Proposition 1** of `arXiv:2305.09954`: assuming the synchronous and
asynchronous receivers share the same estimated noise precision `lamHat > 0` and backward
message variances `vBwd k' ≥ 0` (`k' ≠ k`) with at least one active interferer `k₀ ≠ k` having
`vBwd k₀ > 0`, and distinct user delays `0 < |τ k - τ k'| < T_s`, the expected forward-message
SINR is strictly higher in the asynchronous case:
$$\mathbb{E}\big[\mathrm{SINR}^{\mathrm{syn}}_k\big] <
\mathbb{E}\big[\mathrm{SINR}^{\mathrm{asy}}_k\big].$$ -/
theorem expected_sinrSyn_lt_expected_sinrAsy {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (k : Fin K)
    (hdiff : ∀ k' ∈ Finset.univ.erase k, 0 < |τ k - τ k'| ∧ |τ k - τ k'| < T_s)
    {lamHat : ℝ} (hlam : 0 < lamHat)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k')
    (hk₀ : ∃ k₀ ∈ Finset.univ.erase k, 0 < vBwd k₀) (l : Fin L_p) :
    (∫ p : Fin K × Fin L_p → ℂ, sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p) <
    ∫ p : Fin K × Fin L_p → ℂ, sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p := by
  rw [integral_sinrSyn_eq hlam k hv l, integral_sinrAsy_eq w τ hlam k hv l]
  let d : Fin K → ℝ := fun k' ↦ effPilotVar w τ k k' l
  let Q := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1
  have hd0 : ∀ k', 0 ≤ d k' := fun k' ↦ effPilotVar_nonneg w τ k k' l
  have hd_lt : ∀ k' ∈ Finset.univ.erase k, d k' < 1 := fun k' hk' ↦
    effPilotVar_lt_one w τ (Finset.ne_of_mem_erase hk') (hdiff k' hk').1 (hdiff k' hk').2 l
  have hd1 : ∀ k' ∈ Finset.univ.erase k, d k' ≤ 1 := fun k' hk' ↦ (hd_lt k' hk').le
  obtain ⟨k₀, hk₀_mem, hv₀⟩ := hk₀
  let g : (Fin K → ℂ) → ℝ := fun z ↦
    sinrVec d lamHat vBwd k z - sinrVec (fun _ ↦ 1) lamHat vBwd k z
  have h1_int := integrable_sinrVec (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv
  have hd_int := integrable_sinrVec d hd0 hlam k hv
  have hg_cont : Continuous g :=
    (sinrVec_continuous d hd0 hlam k hv).sub
      (sinrVec_continuous (fun _ ↦ 1) (fun _ ↦ zero_le_one) hlam k hv)
  have hg_one : 0 < g (fun _ ↦ 1) :=
    sub_pos.mpr (sinrVec_lt_sinrVec_at_one k d hd0 hd1 hlam hv hk₀_mem hv₀ (hd_lt k₀ hk₀_mem))
  let c : ℝ := g (fun _ ↦ 1) / 2
  have hQ_ge_pos : 0 < Q {z : Fin K → ℂ | c ≤ g z} :=
    lt_of_lt_of_le (measure_pos_of_open_properComplexGaussian_one _ (isOpen_Ioi.preimage hg_cont)
      ⟨fun _ ↦ 1, half_lt_self hg_one⟩) (measure_mono fun _ hz ↦ le_of_lt hz)
  have hint_g_pos : 0 < ∫ z, g z ∂Q := lt_of_lt_of_le
    (mul_pos (half_pos hg_one) (ENNReal.toReal_pos hQ_ge_pos.ne' (measure_ne_top Q _)))
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun z ↦ sub_nonneg.mpr (sinrVec_le_sinrVec_of_le k d hd0 hd1 hlam hv z))
      (hd_int.sub h1_int) c)
  rwa [integral_sub hd_int h1_int, sub_pos] at hint_g_pos

/-- **Proposition 1** under the standing strictly ordered delay profile
`StrictMono τ` with relative delay spread `< T_s`, for `2 ≤ K` users and strictly positive
backward message variances `vBwd k' > 0`. -/
theorem expected_sinrSyn_lt_expected_sinrAsy_of_strictMono {K L_p : ℕ} (hK : 2 ≤ K)
    {T_s : ℝ} (w : PulseWaveform T_s) (τ : Fin K → ℝ) (hmono : StrictMono τ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    {lamHat : ℝ} (hlam : 0 < lamHat)
    {vBwd : Fin K → ℝ} (hv : ∀ k' : Fin K, 0 < vBwd k') (k : Fin K) (l : Fin L_p) :
    (∫ p : Fin K × Fin L_p → ℂ, sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p) <
    ∫ p : Fin K × Fin L_p → ℂ, sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l
      ∂gaussianPilotMeasure K L_p := by
  have hdiff : ∀ k' ∈ Finset.univ.erase k, 0 < |τ k - τ k'| ∧ |τ k - τ k'| < T_s :=
    fun k' hk' ↦ ⟨abs_sub_pos.mpr (hmono.injective.ne (Finset.ne_of_mem_erase hk').symm),
      hspread k k'⟩
  have hk₀ : ∃ k₀ ∈ Finset.univ.erase k, 0 < vBwd k₀ := by
    rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk0
    · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩,
        hv _⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ _⟩, hv _⟩
  exact expected_sinrSyn_lt_expected_sinrAsy w τ k hdiff hlam (fun k' _ ↦ (hv k').le) hk₀ l

/-- Unconditional non-degenerate concrete witness (`K = 3`, `L_p = 4`, `T_s = 1`,
`rectWaveform 1 one_pos`, strictly increasing delays `τ = ![0, 1 / 4, 1 / 2]`, positive noise
precision `lamHat = 1`, and positive backward variances `vBwd = ![1 / 2, 1 / 3, 1 / 4]`)
verifying both strict expected cross-user interference suppression (`\eqref{proof}`) and strict
expected forward-message SINR improvement (Proposition 1). -/
theorem sinrAnalysis_concrete_witness :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    let lamHat : ℝ := 1
    let vBwd : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
    (∀ k k' : Fin 3, k' ≠ k → ∀ l : Fin 4,
      ∫ p : Fin 3 × Fin 4 → ℂ,
          Complex.normSq (effPilot w (fun a b ↦ p (a, b)) τ k k' l)
          ∂gaussianPilotMeasure 3 4 < 1) ∧
    (∀ (k : Fin 3) (l : Fin 4),
      (∫ p : Fin 3 × Fin 4 → ℂ, sinrSyn (fun a b ↦ p (a, b)) lamHat vBwd k l
        ∂gaussianPilotMeasure 3 4) <
      ∫ p : Fin 3 × Fin 4 → ℂ, sinrAsy w (fun a b ↦ p (a, b)) τ lamHat vBwd k l
        ∂gaussianPilotMeasure 3 4) := by
  intro w τ lamHat vBwd
  have hmono : StrictMono τ := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [τ]); norm_num
  have hspread : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hv : ∀ k' : Fin 3, 0 < vBwd k' := fun k' ↦ by
    fin_cases k' <;> simp [vBwd]
  refine ⟨fun k k' hne l ↦ ?_, fun k l ↦ ?_⟩
  · exact integral_normSq_effPilot_lt_one w τ hne
      (abs_sub_pos.mpr (hmono.injective.ne hne.symm)) (hspread k k') l
  · exact expected_sinrSyn_lt_expected_sinrAsy_of_strictMono (by decide : 2 ≤ 3) w τ hmono
      hspread one_pos hv k l

end Papers.arxiv_2305_09954
