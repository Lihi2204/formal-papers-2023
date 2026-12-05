module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import Papers.arxiv_2304_05599.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2304_05599.CapacityOutage
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Fairness Analysis and Receiver Complexity Comparisons

Multiuser fairness (Section IV, Eqs. (37)–(42), Propositions 1–5, Corollaries 1–2) and receiver
complexity/latency comparisons (Section VI, Eqs. (43)–(48), Table III) for BIMA and conv. NOMA.
Includes discrepancy witnesses for Eqs. (38)–(39) (omitted $1/L$ factor) and Table III row `(4, 4)`.
-/

public section

namespace Papers.arxiv_2304_05599

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators Topology

private lemma logb_two_bimaModOrder_pos {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ i, 2 ≤ M i) : 0 < logb 2 (bimaModulationOrder M : ℝ) := by
  have hge : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ 0)]
    exact (hM 0).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  exact logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < bimaModulationOrder M))
private lemma bimaBitShare_pos {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j) (i : Fin L) :
    0 < logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ) :=
  div_pos (logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i)))
    (@logb_two_bimaModOrder_pos L ⟨Nat.ne_of_gt i.pos⟩ M hM)
private lemma sum_sq_logb_two_ne_zero {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ i, 2 ≤ M i) : ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2 ≠ 0 :=
  (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (logb_pos one_lt_two
    (by exact_mod_cast (by have := hM i; omega : 1 < M i)))) Finset.univ_nonempty).ne'

/-! ### Jain's Fairness Index -/

/-- For `L ≥ 1` devices with `∑ i, x i ^ 2 ≠ 0`, Jain's fairness index is nonnegative. -/
theorem jainFairness_nonneg {L : ℕ} [NeZero L] {x : Fin L → ℝ}
    (hx : ∑ i : Fin L, x i ^ 2 ≠ 0) : 0 ≤ jainFairness x := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hsq : 0 < ∑ i : Fin L, x i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hx.symm
  change 0 ≤ (∑ i : Fin L, x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, x i ^ 2)
  exact div_nonneg (sq_nonneg _) (mul_pos hL hsq).le
/-- For `L ≥ 1` devices with `∑ i, x i ^ 2 ≠ 0`, `jainFairness x ≤ 1` by Cauchy–Schwarz. -/
theorem jainFairness_le_one {L : ℕ} [NeZero L] {x : Fin L → ℝ}
    (hx : ∑ i : Fin L, x i ^ 2 ≠ 0) : jainFairness x ≤ 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hsq : 0 < ∑ i : Fin L, x i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hx.symm
  change (∑ i : Fin L, x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, x i ^ 2) ≤ 1
  exact div_le_one_of_le₀ ((sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin L))) (f := x)).trans_eq (by simp)) (mul_pos hL hsq).le
/-- Scaling every device metric in a nonzero allocation across `L ≥ 1` devices by a nonzero
constant preserves Jain's fairness index. -/
theorem jainFairness_scale {L : ℕ} [NeZero L] (x : Fin L → ℝ)
    (hx : ∑ i : Fin L, x i ^ 2 ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    jainFairness (fun i ↦ c * x i) = jainFairness x := by
  have hden : (L : ℝ) * ∑ i : Fin L, x i ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)) hx
  change (∑ i : Fin L, c * x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, (c * x i) ^ 2) =
    (∑ i : Fin L, x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, x i ^ 2)
  rw [← Finset.mul_sum, mul_pow]
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [div_eq_div_iff (by
    rw [← mul_assoc, mul_comm (L : ℝ), mul_assoc]
    exact mul_ne_zero (pow_ne_zero 2 hc) hden) hden]
  ring
/-- A nonzero uniform allocation across `L ≥ 1` devices achieves Jain fairness `1`. -/
theorem jainFairness_const {L : ℕ} [NeZero L] {c : ℝ} (hc : c ≠ 0) :
    jainFairness (fun _ : Fin L ↦ c) = 1 := by
  change (∑ _ : Fin L, c) ^ 2 / ((L : ℝ) * ∑ _ : Fin L, c ^ 2) = 1
  simp; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne L), hc]
/-- When `∑ i, x i ^ 2 ≠ 0` across `L ≥ 1` devices, `jainFairness x = 1` iff all entries agree. -/
theorem jainFairness_eq_one_iff {L : ℕ} [NeZero L] {x : Fin L → ℝ}
    (hx : ∑ i : Fin L, x i ^ 2 ≠ 0) : jainFairness x = 1 ↔ ∀ i j : Fin L, x i = x j := by
  refine ⟨fun hj i j ↦ ?_, fun heq ↦ ?_⟩
  · have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    change (∑ i : Fin L, x i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, x i ^ 2) = 1 at hj
    rw [div_eq_one_iff_eq (mul_ne_zero hL.ne' hx)] at hj
    have hid : ∑ k : Fin L, ((L : ℝ) * x k - ∑ m, x m) ^ 2 = 0 := by
      simp_rw [sub_sq, mul_pow, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; linear_combination -(L : ℝ) * hj
    have hz := fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp hid k (Finset.mem_univ k)))
    exact mul_left_cancel₀ hL.ne' ((hz i).trans (hz j).symm)
  · have hx_eq : x = fun _ : Fin L ↦ x 0 := funext fun i ↦ heq i 0
    rw [hx_eq]; exact jainFairness_const (fun h0 ↦ hx (by rw [hx_eq]; simp [h0]))
/-- Concentrating all nonzero utility on a single device `i₀` yields Jain fairness `1 / L`. -/
theorem jainFairness_single {L : ℕ} [NeZero L] (i₀ : Fin L) {c : ℝ} (hc : c ≠ 0) :
    jainFairness (Pi.single i₀ c) = 1 / (L : ℝ) := by
  change (∑ i : Fin L, Pi.single i₀ c i) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, (Pi.single i₀ c i) ^ 2) = 1 / (L : ℝ)
  simp [Pi.single_apply]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne L), hc]
/-- At common `snr > 0` with `L ≥ 1` and `Mᵢ ≥ 2`, Jain fairness of BIMA achievable rates equals
that of `log₂ Mᵢ`. -/
theorem jainFairness_bimaAchievableRate_common_snr {L : ℕ} [NeZero L] {M : Fin L → ℕ}
    (hM : ∀ i, 2 ≤ M i) {snr : ℝ} (hsnr : 0 < snr) :
    jainFairness (bimaAchievableRate M snr) = jainFairness (fun i ↦ logb 2 (M i : ℝ)) := by
  rw [show bimaAchievableRate M snr = fun i ↦ (logb 2 (1 + snr) /
      logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (M i : ℝ)
    from funext fun i ↦ by
      change (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (1 + snr) = _
      ring]
  exact jainFairness_scale _ (sum_sq_logb_two_ne_zero hM)
    (div_pos (logb_pos one_lt_two (by linarith)) (logb_two_bimaModOrder_pos hM)).ne'
/-- Under uniform `Mᵢ = m ≥ 2` and common `snr > 0`, BIMA achieves unit Jain fairness `1`. -/
theorem jainFairness_bimaAchievableRate_uniform {L : ℕ} [NeZero L] {m : ℕ} (hm : 2 ≤ m)
    {snr : ℝ} (hsnr : 0 < snr) :
    jainFairness (bimaAchievableRate (fun _ : Fin L ↦ m) snr) = 1 :=
  (jainFairness_bimaAchievableRate_common_snr (fun _ ↦ hm) hsnr).trans
    (jainFairness_const (logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne')
/-- Under uniform `Mᵢ = m ≥ 2`, `L ≥ 1`, `ρ ≥ 0`, `γᵢ ≥ 0` with some `ρ * γᵢ > 0`, BIMA Jain
fairness matches `log₂(1 + ρ γᵢ)`. -/
theorem jainFairness_bimaAchievableRate_uniform_channel {L : ℕ} [NeZero L] {m : ℕ} (hm : 2 ≤ m)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : Fin L → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hpos : ∃ i, 0 < ρ * γ i) :
    jainFairness (fun i : Fin L ↦ bimaAchievableRate (fun _ : Fin L ↦ m) (bimaSNR ρ (γ i)) i) =
      jainFairness (fun i : Fin L ↦ logb 2 (1 + ρ * γ i)) := by
  rw [show (fun i : Fin L ↦ bimaAchievableRate (fun _ : Fin L ↦ m) (bimaSNR ρ (γ i)) i) =
      fun i ↦ (logb 2 (m : ℝ) / logb 2 (bimaModulationOrder (fun _ : Fin L ↦ m) : ℝ)) *
        logb 2 (1 + ρ * γ i) from funext fun _ ↦ rfl]
  have hnn : ∀ i : Fin L, 0 ≤ logb 2 (1 + ρ * γ i) := fun i ↦
    logb_nonneg one_lt_two (by linarith [mul_nonneg hρ (hγ i)])
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpos_i₀ : 0 < logb 2 (1 + ρ * γ i₀) ^ 2 :=
    sq_pos_of_pos (logb_pos one_lt_two (by linarith))
  have hne : ∑ i : Fin L, logb 2 (1 + ρ * γ i) ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hpos_i₀ (Finset.single_le_sum
      (fun i _ ↦ pow_nonneg (hnn i) 2) (Finset.mem_univ i₀)))
  exact jainFairness_scale _ hne (bimaBitShare_pos (fun _ ↦ hm) 0).ne'
/-- For conv. NOMA with nonnegative SINRs, Jain rate fairness is `1` (when nonzero) iff equal. -/
theorem jainFairness_convAchievableRate_eq_one_iff {L : ℕ} [NeZero L] (ρ : ℝ)
    (α γ δ : Fin L → ℝ) (hsinr : ∀ i, 0 ≤ convSINR ρ α (γ i) δ i)
    (hne : ∑ i : Fin L, convAchievableRate ρ α (γ i) δ i ^ 2 ≠ 0) :
    jainFairness (fun i ↦ convAchievableRate ρ α (γ i) δ i) = 1 ↔
      ∀ i j : Fin L, convSINR ρ α (γ i) δ i = convSINR ρ α (γ j) δ j := by
  rw [jainFairness_eq_one_iff hne]
  refine ⟨fun heq i j ↦ ?_, fun heq i j ↦ by
    change logb 2 (1 + convSINR ρ α (γ i) δ i) = logb 2 (1 + convSINR ρ α (γ j) δ j)
    rw [heq i j]⟩
  have hij := heq i j
  change logb 2 (1 + convSINR ρ α (γ i) δ i) = logb 2 (1 + convSINR ρ α (γ j) δ j) at hij
  linarith [(strictMonoOn_logb one_lt_two).injOn (mem_Ioi.mpr (by linarith [hsinr i]))
    (mem_Ioi.mpr (by linarith [hsinr j])) hij]

/-! ### Propositions 1 & 2: Outage and BER Jain Fairness and Unnormalized Discrepancies -/

private lemma weighted_jain_le_one {L : ℕ} [NeZero L] {p w : Fin L → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hw : ∀ i, 0 ≤ w i) (hw_ne : ∑ i : Fin L, w i ^ 2 ≠ 0) :
    (∑ i : Fin L, (1 - p i) * w i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, w i ^ 2) ≤ 1 := by
  have hcs : (∑ i : Fin L, w i) ^ 2 ≤ (L : ℝ) * ∑ i : Fin L, w i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L))) (f := w)
  have hden : 0 < (L : ℝ) * ∑ i : Fin L, w i ^ 2 := mul_pos
    (Nat.cast_pos.mpr (NeZero.pos L))
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_ne.symm)
  exact div_le_one_of_le₀ ((pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (sub_nonneg.mpr (hp i).2) (hw i)) (Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_left (hw i) (by linarith [(hp i).1])) 2).trans hcs) hden.le
private lemma weighted_jain_antitone {L : ℕ} [NeZero L] {p₁ p₂ w : Fin L → ℝ}
    (hp : ∀ i, p₁ i ≤ p₂ i) (hp₂ : ∀ i, p₂ i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hw_ne : ∑ i : Fin L, w i ^ 2 ≠ 0) :
    (∑ i : Fin L, (1 - p₂ i) * w i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, w i ^ 2) ≤
      (∑ i : Fin L, (1 - p₁ i) * w i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, w i ^ 2) := by
  have hden : 0 < (L : ℝ) * ∑ i : Fin L, w i ^ 2 := mul_pos
    (Nat.cast_pos.mpr (NeZero.pos L))
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_ne.symm)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (sub_nonneg.mpr (hp₂ i)) (hw i)) (Finset.sum_le_sum fun i _ ↦ by
      nlinarith [hp i, hw i]) 2) hden.le
private lemma sum_sq_div_sum_sq_zero_const {L : ℕ} [NeZero L] {c : ℝ} (hc : c ≠ 0) :
    (∑ _ : Fin L, (1 - (0 : ℝ)) * c) ^ 2 / ∑ _ : Fin L, c ^ 2 = (L : ℝ) := by
  simp; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne L), hc]

/-- Exact `1 / L` normalization link between `jainFairnessOP` and `unnormalizedJainOP` for
`L ≥ 1` and `∑ i, Rtarget i ^ 2 ≠ 0`. -/
theorem jainFairnessOP_eq_div_mul_unnormalized {L : ℕ} [NeZero L] (Pout : Fin L → ℝ)
    {Rtarget : Fin L → ℝ} (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) :
    jainFairnessOP Pout Rtarget = unnormalizedJainOP Pout Rtarget / (L : ℝ) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  change (∑ i : Fin L, (1 - Pout i) * Rtarget i) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2) =
    ((∑ i : Fin L, (1 - Pout i) * Rtarget i) ^ 2 / ∑ i : Fin L, Rtarget i ^ 2) / (L : ℝ)
  field_simp [hL, hR_ne]
/-- Exact `1 / L` normalization link between `jainFairnessBER` and `unnormalizedJainBER` for
`L ≥ 1` and `Mᵢ ≥ 2`. -/
theorem jainFairnessBER_eq_div_mul_unnormalized {L : ℕ} [NeZero L] (Pe : Fin L → ℝ)
    {M : Fin L → ℕ} (hM : ∀ i, 2 ≤ M i) :
    jainFairnessBER Pe M = unnormalizedJainBER Pe M / (L : ℝ) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  change (∑ i : Fin L, (1 - Pe i) * logb 2 (M i : ℝ)) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2) =
    ((∑ i : Fin L, (1 - Pe i) * logb 2 (M i : ℝ)) ^ 2 /
      ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2) / (L : ℝ)
  field_simp [hL, sum_sq_logb_two_ne_zero hM]
/-- For `L ≥ 1` and `∑ i, Rtarget i ^ 2 ≠ 0`, `jainFairnessOP` is nonnegative. -/
theorem jainFairnessOP_nonneg {L : ℕ} [NeZero L] (Pout : Fin L → ℝ) {Rtarget : Fin L → ℝ}
    (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) : 0 ≤ jainFairnessOP Pout Rtarget := by
  have hden : 0 < (L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2 := mul_pos
    (Nat.cast_pos.mpr (NeZero.pos L))
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hR_ne.symm)
  change 0 ≤ (∑ i : Fin L, (1 - Pout i) * Rtarget i) ^ 2 /
    ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2)
  exact div_nonneg (sq_nonneg _) hden.le
/-- Proposition 1: for `L ≥ 1`, `0 ≤ Pout i ≤ 1`, `0 ≤ Rtarget i`, and `∑ i, Rtarget i ^ 2 ≠ 0`,
`jainFairnessOP ≤ 1`. -/
theorem jainFairnessOP_le_one {L : ℕ} [NeZero L] {Pout Rtarget : Fin L → ℝ}
    (hP : ∀ i, 0 ≤ Pout i ∧ Pout i ≤ 1) (hR : ∀ i, 0 ≤ Rtarget i)
    (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) : jainFairnessOP Pout Rtarget ≤ 1 :=
  weighted_jain_le_one hP hR hR_ne
/-- For `L ≥ 1` and `Mᵢ ≥ 2`, `jainFairnessBER` is nonnegative. -/
theorem jainFairnessBER_nonneg {L : ℕ} [NeZero L] (Pe : Fin L → ℝ) {M : Fin L → ℕ}
    (hM : ∀ i, 2 ≤ M i) : 0 ≤ jainFairnessBER Pe M := by
  have hden : 0 < (L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2 := mul_pos
    (Nat.cast_pos.mpr (NeZero.pos L))
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_sq_logb_two_ne_zero hM).symm)
  change 0 ≤ (∑ i : Fin L, (1 - Pe i) * logb 2 (M i : ℝ)) ^ 2 /
    ((L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2)
  exact div_nonneg (sq_nonneg _) hden.le
/-- Proposition 2: for `L ≥ 1`, `Mᵢ ≥ 2`, and `0 ≤ Pe i ≤ 1`, `jainFairnessBER ≤ 1`. -/
theorem jainFairnessBER_le_one {L : ℕ} [NeZero L] {Pe : Fin L → ℝ} (M : Fin L → ℕ)
    (hM : ∀ i, 2 ≤ M i) (hPe : ∀ i, 0 ≤ Pe i ∧ Pe i ≤ 1) : jainFairnessBER Pe M ≤ 1 :=
  weighted_jain_le_one hPe
    (fun i ↦ logb_nonneg one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 ≤ M i)))
    (sum_sq_logb_two_ne_zero hM)
/-- When `L ≥ 1`, `∑ i, Rtarget i ^ 2 ≠ 0`, and all outage probabilities vanish,
`jainFairnessOP` reduces to `jainFairness Rtarget`. -/
theorem jainFairnessOP_zero {L : ℕ} [NeZero L] {Rtarget : Fin L → ℝ}
    (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) :
    jainFairnessOP (fun _ : Fin L ↦ 0) Rtarget = jainFairness Rtarget := by
  have hden : (L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)) hR_ne
  change (∑ i : Fin L, (1 - (0 : ℝ)) * Rtarget i) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2) =
    (∑ i : Fin L, Rtarget i) ^ 2 / ((L : ℝ) * ∑ i : Fin L, Rtarget i ^ 2)
  rw [div_eq_div_iff hden hden]
  simp only [sub_zero, one_mul]
/-- For `L ≥ 1`, zero outage probabilities, and uniform nonzero `r`, `jainFairnessOP = 1`. -/
theorem jainFairnessOP_zero_const {L : ℕ} [NeZero L] {r : ℝ} (hr : r ≠ 0) :
    jainFairnessOP (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ r) = 1 :=
  (jainFairnessOP_zero (Finset.sum_pos (fun _ _ ↦ sq_pos_iff.mpr hr)
    Finset.univ_nonempty).ne').trans (jainFairness_const hr)
/-- Discrepancy witness for the unnormalized outage Jain index: `unnormalizedJainOP = L > 1`. -/
theorem unnormalizedJainOP_gt_one {L : ℕ} (hL : 2 ≤ L) {r : ℝ} (hr : 0 < r) :
    unnormalizedJainOP (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ r) = (L : ℝ) ∧
      1 < unnormalizedJainOP (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ r) := by
  rw [show unnormalizedJainOP (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ r) = (L : ℝ) from
    @sum_sq_div_sum_sq_zero_const L ⟨by omega⟩ r hr.ne']
  exact ⟨rfl, by exact_mod_cast (by omega : 1 < L)⟩
/-- When `L ≥ 1`, `Mᵢ ≥ 2`, and all BERs vanish, `jainFairnessBER` reduces to `jainFairness` on
`log₂ Mᵢ`. -/
theorem jainFairnessBER_zero {L : ℕ} [NeZero L] {M : Fin L → ℕ} (hM : ∀ i, 2 ≤ M i) :
    jainFairnessBER (fun _ : Fin L ↦ 0) M = jainFairness (fun i ↦ logb 2 (M i : ℝ)) := by
  have hden : (L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)) (sum_sq_logb_two_ne_zero hM)
  change (∑ i : Fin L, (1 - (0 : ℝ)) * logb 2 (M i : ℝ)) ^ 2 /
      ((L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2) =
    (∑ i : Fin L, logb 2 (M i : ℝ)) ^ 2 / ((L : ℝ) * ∑ i : Fin L, logb 2 (M i : ℝ) ^ 2)
  rw [div_eq_div_iff hden hden]
  simp only [sub_zero, one_mul]
/-- For `L ≥ 1`, zero BER, and uniform `m ≥ 2`, `jainFairnessBER = 1`. -/
theorem jainFairnessBER_zero_const {L : ℕ} [NeZero L] {m : ℕ} (hm : 2 ≤ m) :
    jainFairnessBER (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ m) = 1 :=
  (jainFairnessBER_zero (fun _ ↦ hm)).trans
    (jainFairness_const (logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))).ne')
/-- Discrepancy witness for the unnormalized BER Jain index: `unnormalizedJainBER = L > 1`. -/
theorem unnormalizedJainBER_gt_one {L : ℕ} (hL : 2 ≤ L) :
    unnormalizedJainBER (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ 4) = (L : ℝ) ∧
      1 < unnormalizedJainBER (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ 4) := by
  rw [show unnormalizedJainBER (fun _ : Fin L ↦ 0) (fun _ : Fin L ↦ 4) = (L : ℝ) from
    @sum_sq_div_sum_sq_zero_const L ⟨by omega⟩ _
      (logb_pos one_lt_two (by norm_num : (1 : ℝ) < ((4 : ℕ) : ℝ))).ne']
  exact ⟨rfl, by exact_mod_cast (by omega : 1 < L)⟩
/-- For `L ≥ 1`, `0 ≤ Rtarget i`, and `∑ i, Rtarget i ^ 2 ≠ 0`, `jainFairnessOP` is antitone in
`Pout` on `(-∞, 1]`. -/
theorem jainFairnessOP_antitone {L : ℕ} [NeZero L] {P₁ P₂ Rtarget : Fin L → ℝ}
    (hP : ∀ i, P₁ i ≤ P₂ i) (hP₂ : ∀ i, P₂ i ≤ 1) (hR : ∀ i, 0 ≤ Rtarget i)
    (hR_ne : ∑ i : Fin L, Rtarget i ^ 2 ≠ 0) :
    jainFairnessOP P₂ Rtarget ≤ jainFairnessOP P₁ Rtarget :=
  weighted_jain_antitone hP hP₂ hR hR_ne
/-- For `L ≥ 1` and `Mᵢ ≥ 2`, `jainFairnessBER` is antitone in `Pe` on `(-∞, 1]`. -/
theorem jainFairnessBER_antitone {L : ℕ} [NeZero L] {Pe₁ Pe₂ : Fin L → ℝ} (M : Fin L → ℕ)
    (hM : ∀ i, 2 ≤ M i) (hPe : ∀ i, Pe₁ i ≤ Pe₂ i) (hPe₂ : ∀ i, Pe₂ i ≤ 1) :
    jainFairnessBER Pe₂ M ≤ jainFairnessBER Pe₁ M :=
  weighted_jain_antitone hPe hPe₂
    (fun i ↦ logb_nonneg one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 ≤ M i)))
    (sum_sq_logb_two_ne_zero hM)

/-! ### Propositions 3–5 & Corollaries 1–2: Proportional Fairness & SNR Monotonicity -/

private lemma inf_nonneg_and_le_sup {L : ℕ} [NeZero L] {x : Fin L → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ Finset.univ.inf' Finset.univ_nonempty x ∧
      Finset.univ.inf' Finset.univ_nonempty x ≤ Finset.univ.sup' Finset.univ_nonempty x :=
  ⟨Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ hx i,
    (Finset.inf'_le x (Finset.mem_univ 0)).trans (Finset.le_sup' x (Finset.mem_univ 0))⟩
private lemma sum_sup_inf_pos {L : ℕ} [NeZero L] {x : Fin L → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : ∃ i, 0 < x i) :
    0 < Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hmin_nn := Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ hx i
  have hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty x :=
    lt_of_lt_of_le hi₀ (Finset.le_sup' x (Finset.mem_univ i₀))
  linarith

/-- When `sup + inf ≠ 0`, `propFairness x = 2 * xmin / (xmax + xmin)`. -/
theorem propFairness_eq_two_mul_inf_div {L : ℕ} [NeZero L] {x : Fin L → ℝ}
    (hsum : Finset.univ.sup' Finset.univ_nonempty x +
      Finset.univ.inf' Finset.univ_nonempty x ≠ 0) :
    propFairness x = 2 * Finset.univ.inf' Finset.univ_nonempty x /
      (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) := by
  change 1 - (Finset.univ.sup' Finset.univ_nonempty x -
      Finset.univ.inf' Finset.univ_nonempty x) /
    (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) = _
  field_simp [hsum]; ring
/-- Proposition 3 (lower bound): for nonnegative `x` with some `x i > 0`, `0 ≤ propFairness x`. -/
theorem propFairness_nonneg {L : ℕ} [NeZero L] {x : Fin L → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hpos : ∃ i, 0 < x i) : 0 ≤ propFairness x := by
  obtain ⟨hmin_nn, _⟩ := inf_nonneg_and_le_sup hx
  have hsum := sum_sup_inf_pos hx hpos
  rw [propFairness_eq_two_mul_inf_div hsum.ne']
  exact div_nonneg (by linarith) hsum.le
/-- Proposition 3 (upper bound): for nonnegative `x` with some `x i > 0`, `propFairness x ≤ 1`. -/
theorem propFairness_le_one {L : ℕ} [NeZero L] {x : Fin L → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hpos : ∃ i, 0 < x i) : propFairness x ≤ 1 := by
  obtain ⟨_, hle⟩ := inf_nonneg_and_le_sup hx
  have hsum := sum_sup_inf_pos hx hpos
  change 1 - (Finset.univ.sup' Finset.univ_nonempty x -
      Finset.univ.inf' Finset.univ_nonempty x) /
    (Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.inf' Finset.univ_nonempty x) ≤ 1
  linarith [div_nonneg (sub_nonneg.mpr hle) hsum.le]
/-- Corollary 1 (part 1): for nonnegative `x` with some `x i > 0`, `propFairness x = 1` iff all
entries agree. -/
theorem propFairness_eq_one_iff {L : ℕ} [NeZero L] {x : Fin L → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hpos : ∃ i, 0 < x i) : propFairness x = 1 ↔ ∀ i j : Fin L, x i = x j := by
  set xmax := Finset.univ.sup' Finset.univ_nonempty x
  set xmin := Finset.univ.inf' Finset.univ_nonempty x
  have hsum : 0 < xmax + xmin := sum_sup_inf_pos hx hpos
  refine ⟨fun hp i j ↦ ?_, fun heq ↦ ?_⟩
  · have hdiv : (xmax - xmin) / (xmax + xmin) = 0 := by
      change 1 - (xmax - xmin) / (xmax + xmin) = 1 at hp
      linarith
    have hmm : xmax = xmin := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hsum.ne')
    linarith [Finset.le_sup' x (Finset.mem_univ i), Finset.inf'_le x (Finset.mem_univ i),
      Finset.le_sup' x (Finset.mem_univ j), Finset.inf'_le x (Finset.mem_univ j)]
  · have hmax : xmax = x 0 := le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ (heq i 0).le) (Finset.le_sup' x (Finset.mem_univ 0))
    have hmin : xmin = x 0 := le_antisymm
      (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun i _ ↦ (heq 0 i).le)
    rw [propFairness_eq_two_mul_inf_div hsum.ne']
    change 2 * xmin / (xmax + xmin) = 1
    rw [div_eq_one_iff_eq hsum.ne']; linarith
/-- Corollary 1 (part 2): the best/worst pair minimizes proportional fairness across all pairs. -/
theorem propFairness_le_pairwise {L : ℕ} [NeZero L] {x : Fin L → ℝ} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin L} (hij : 0 < x i + x j) : propFairness x ≤ 1 - |x i - x j| / (x i + x j) := by
  set xmax := Finset.univ.sup' Finset.univ_nonempty x
  set xmin := Finset.univ.inf' Finset.univ_nonempty x
  let a := min (x i) (x j); let b := max (x i) (x j)
  obtain ⟨hmin_nn, hmin_le⟩ := inf_nonneg_and_le_sup hx
  have hmul : b * xmin ≤ a * xmax := (mul_le_mul_of_nonneg_right (max_le
    (Finset.le_sup' x (Finset.mem_univ i)) (Finset.le_sup' x (Finset.mem_univ j)))
    hmin_nn).trans ((mul_le_mul_of_nonneg_left (le_min (Finset.inf'_le x (Finset.mem_univ i))
      (Finset.inf'_le x (Finset.mem_univ j))) (hmin_nn.trans hmin_le)).trans_eq (mul_comm xmax _))
  have hfrac : (b - a) / (a + b) ≤ (xmax - xmin) / (xmax + xmin) := by
    rw [div_le_div_iff₀ (by linarith [min_add_max (x i) (x j)])
      (by linarith [Finset.le_sup' x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ j)])]
    nlinarith
  change 1 - (xmax - xmin) / (xmax + xmin) ≤ 1 - |x i - x j| / (x i + x j)
  rw [(abs_sub_comm _ _).trans (max_sub_min_eq_abs (x i) (x j)).symm,
    ← min_add_max (x i) (x j)]; linarith

private lemma propFairness_tendsto_of_ratio {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {x : α → Fin L → ℝ} {r : ℝ} (hr1 : 1 + r ≠ 0)
    (hmax : ∀ᶠ a in l, Finset.univ.sup' Finset.univ_nonempty (x a) ≠ 0)
    (hlim : Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (x a) /
      Finset.univ.sup' Finset.univ_nonempty (x a)) l (𝓝 r)) :
    Tendsto (fun a ↦ propFairness (x a)) l (𝓝 (2 * r / (1 + r))) := by
  refine ((tendsto_const_nhds.mul hlim).div (tendsto_const_nhds.add hlim) hr1).congr' ?_
  filter_upwards [hmax, (tendsto_const_nhds.add hlim).eventually_ne hr1] with a hm hden
  have hne : Finset.univ.sup' Finset.univ_nonempty (x a) +
      Finset.univ.inf' Finset.univ_nonempty (x a) ≠ 0 :=
    fun h ↦ hden (by field_simp [hm]; linarith)
  simp only [Pi.div_apply, propFairness_eq_two_mul_inf_div hne]; field_simp [hm, hden, hne]
/-- Corollary 1 (similarity limit): if `minᵢ xᵢ / maxᵢ xᵢ → 1`, then `propFairness x → 1`. -/
theorem propFairness_tendsto_one_of_ratio_tendsto_one {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {x : α → Fin L → ℝ}
    (hlim : Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (x a) /
      Finset.univ.sup' Finset.univ_nonempty (x a)) l (𝓝 1)) :
    Tendsto (fun a ↦ propFairness (x a)) l (𝓝 1) := by
  have h := propFairness_tendsto_of_ratio (by norm_num : (1 : ℝ) + 1 ≠ 0) (by
    filter_upwards [hlim.eventually_ne one_ne_zero] with a hr h0; exact hr (by simp [h0])) hlim
  norm_num at h; exact h
/-- Corollary 1 (divergence limit): if `maxᵢ xᵢ ≠ 0` eventually and `minᵢ/maxᵢ → 0`, `PFI → 0`. -/
theorem propFairness_tendsto_zero_of_ratio_tendsto_zero {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {x : α → Fin L → ℝ}
    (hmax : ∀ᶠ a in l, Finset.univ.sup' Finset.univ_nonempty (x a) ≠ 0)
    (hlim : Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (x a) /
      Finset.univ.sup' Finset.univ_nonempty (x a)) l (𝓝 0)) :
    Tendsto (fun a ↦ propFairness (x a)) l (𝓝 0) := by
  simpa using propFairness_tendsto_of_ratio (by norm_num : (1 : ℝ) + 0 ≠ 0) hmax hlim

/-- Proposition 4 (lower bound): for `Pout i ≤ 1` with some `Pout i < 1`,
`0 ≤ propFairnessOP Pout`. -/
theorem propFairnessOP_nonneg {L : ℕ} [NeZero L] {Pout : Fin L → ℝ} (hP : ∀ i, Pout i ≤ 1)
    (hPlt : ∃ i, Pout i < 1) : 0 ≤ propFairnessOP Pout :=
  let ⟨i₀, hi₀⟩ := hPlt
  propFairness_nonneg (fun i ↦ sub_nonneg.mpr (hP i)) ⟨i₀, sub_pos.mpr hi₀⟩
/-- Proposition 4 (upper bound): for `Pout i ≤ 1` with some `Pout i < 1`,
`propFairnessOP Pout ≤ 1`. -/
theorem propFairnessOP_le_one {L : ℕ} [NeZero L] {Pout : Fin L → ℝ} (hP : ∀ i, Pout i ≤ 1)
    (hPlt : ∃ i, Pout i < 1) : propFairnessOP Pout ≤ 1 :=
  let ⟨i₀, hi₀⟩ := hPlt
  propFairness_le_one (fun i ↦ sub_nonneg.mpr (hP i)) ⟨i₀, sub_pos.mpr hi₀⟩
/-- Proposition 4 (equality): for `Pout i ≤ 1` with some `Pout i < 1`,
`propFairnessOP Pout = 1` iff `Pout i` agree. -/
theorem propFairnessOP_eq_one_iff {L : ℕ} [NeZero L] {Pout : Fin L → ℝ} (hP : ∀ i, Pout i ≤ 1)
    (hPlt : ∃ i, Pout i < 1) : propFairnessOP Pout = 1 ↔ ∀ i j : Fin L, Pout i = Pout j := by
  obtain ⟨i₀, hi₀⟩ := hPlt
  refine (propFairness_eq_one_iff (fun i ↦ sub_nonneg.mpr (hP i))
    ⟨i₀, sub_pos.mpr hi₀⟩).trans ⟨fun h i j ↦ by linarith [h i j], fun h i j ↦ by rw [h i j]⟩
/-- Proposition 5 (lower bound): for `Pe i ≤ 1` with some `Pe i < 1`,
`0 ≤ propFairnessBER Pe`. -/
theorem propFairnessBER_nonneg {L : ℕ} [NeZero L] {Pe : Fin L → ℝ} (hPe : ∀ i, Pe i ≤ 1)
    (hPelt : ∃ i, Pe i < 1) : 0 ≤ propFairnessBER Pe :=
  let ⟨i₀, hi₀⟩ := hPelt
  propFairness_nonneg (fun i ↦ sub_nonneg.mpr (hPe i)) ⟨i₀, sub_pos.mpr hi₀⟩
/-- Proposition 5 (upper bound): for `Pe i ≤ 1` with some `Pe i < 1`,
`propFairnessBER Pe ≤ 1`. -/
theorem propFairnessBER_le_one {L : ℕ} [NeZero L] {Pe : Fin L → ℝ} (hPe : ∀ i, Pe i ≤ 1)
    (hPelt : ∃ i, Pe i < 1) : propFairnessBER Pe ≤ 1 :=
  let ⟨i₀, hi₀⟩ := hPelt
  propFairness_le_one (fun i ↦ sub_nonneg.mpr (hPe i)) ⟨i₀, sub_pos.mpr hi₀⟩
/-- Proposition 5 (equality): for `Pe i ≤ 1` with some `Pe i < 1`, `propFairnessBER Pe = 1` iff
all `Pe i` agree. -/
theorem propFairnessBER_eq_one_iff {L : ℕ} [NeZero L] {Pe : Fin L → ℝ} (hPe : ∀ i, Pe i ≤ 1)
    (hPelt : ∃ i, Pe i < 1) : propFairnessBER Pe = 1 ↔ ∀ i j : Fin L, Pe i = Pe j :=
  propFairnessOP_eq_one_iff hPe hPelt

private lemma integrableOn_logb_mul_exp_Ioi' {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 < lam) :
    IntegrableOn (fun γ ↦ logb 2 (1 + ρ * γ) * (lam * exp (-(lam * γ)))) (Ioi 0) := by
  have hpow1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
    (fun γ : ℝ ↦ γ)).mp (by simpa using TauCeti.Probability.integrable_pow_expMeasure hlam 1)
  refine (hpow1.const_mul (ρ / Real.log 2)).mono' ((Measurable.div_const (measurable_log.comp
    (by fun_prop)) _).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
  have h2 := log_le_log (by linarith [mul_nonneg hρ hγ.le]) (add_one_le_exp (ρ * γ))
  rw [log_exp, add_comm] at h2
  rw [Real.norm_of_nonneg (mul_nonneg (logb_nonneg one_lt_two
    (by linarith [mul_nonneg hρ hγ.le])) (by positivity)), logb]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2
    (Real.log_pos one_lt_two).le) (by positivity)).trans_eq (by ring)

private lemma setIntegral_logb_mul_strictMono {w : ℝ → ℝ}
    (hw_int : ∀ ρ, 0 < ρ → IntegrableOn (fun γ ↦ logb 2 (1 + ρ * γ) * w γ) (Ioi 0))
    (hw_nn : ∀ γ ∈ Ioi (0 : ℝ), 0 ≤ w γ) {c : ℝ} (hc : 0 < c)
    (hw_lb : ∀ γ ∈ Icc (1 : ℝ) 2, c ≤ w γ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    ∫ γ in Ioi 0, logb 2 (1 + ρ₁ * γ) * w γ < ∫ γ in Ioi 0, logb 2 (1 + ρ₂ * γ) * w γ := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ
  have hint : IntegrableOn (fun γ ↦ logb 2 (1 + ρ₂ * γ) * w γ -
      logb 2 (1 + ρ₁ * γ) * w γ) (Ioi 0) := (hw_int ρ₂ hρ₂).sub (hw_int ρ₁ hρ₁)
  let δ := logb 2 (1 + (ρ₂ - ρ₁) / (1 + 2 * ρ₂))
  have hδ : 0 < δ := logb_pos one_lt_two (lt_add_of_pos_right 1
    (div_pos (sub_pos.mpr hρ) (by positivity)))
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le zero_lt_one h.1
  have h1 := setIntegral_mono_on (integrableOn_const (C := δ * c) (hs := measure_Icc_lt_top.ne))
    (hint.mono_set hsub) measurableSet_Icc fun γ hγ ↦ by
      have h1p : 0 < 1 + ρ₁ * γ := by nlinarith [hγ.1]
      have hdiv : (ρ₂ - ρ₁) / (1 + 2 * ρ₂) ≤ (ρ₂ - ρ₁) * γ / (1 + ρ₁ * γ) := div_le_div₀
        (mul_nonneg (sub_nonneg.mpr hρ.le) (by linarith [hγ.1]))
        (le_mul_of_one_le_right (sub_nonneg.mpr hρ.le) hγ.1) h1p (by nlinarith [hγ.2])
      have hlog : δ ≤ logb 2 (1 + ρ₂ * γ) - logb 2 (1 + ρ₁ * γ) := by
        rw [← logb_div (by nlinarith [hγ.1] : (0 : ℝ) < 1 + ρ₂ * γ).ne' h1p.ne',
          show (1 + ρ₂ * γ) / (1 + ρ₁ * γ) = 1 + (ρ₂ - ρ₁) * γ / (1 + ρ₁ * γ) by
            rw [div_eq_iff h1p.ne', add_mul, one_mul, div_mul_cancel₀ _ h1p.ne']; ring]
        exact logb_le_logb_of_le one_lt_two (zero_lt_one.trans (lt_add_of_pos_right 1
          (div_pos (sub_pos.mpr hρ) (by positivity)))) (by linarith)
      rw [← sub_mul]; exact mul_le_mul hlog (hw_lb γ hγ) hc.le (hδ.le.trans hlog)
  have h2 := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi
    fun γ (hγ : 0 < γ) ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)) (hw_nn γ hγ)))
    (Eventually.of_forall hsub)
  rw [setIntegral_const, Measure.real_def, volume_Icc] at h1; norm_num at h1
  rw [← sub_pos, ← integral_sub (hw_int ρ₂ hρ₂) (hw_int ρ₁ hρ₁)]; linarith [mul_pos hδ hc]
private lemma icoGainMeasure_isProb (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    IsProbabilityMeasure (icoGainMeasure L σSq i) :=
  have := isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
private lemma icoGainMeasure_supp (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i (Iio 0) = 0 := by
  rw [icoGainMeasure_eq_withDensity L hσ i, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ by simp [icoGainPDF_of_neg L σSq i hγ]
private lemma scoGainMeasure_isProb {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    IsProbabilityMeasure (scoGainMeasure σSq i) :=
  isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
private lemma scoGainMeasure_supp {L : ℕ} {σSq : Fin L → ℝ} (i : Fin L) :
    scoGainMeasure σSq i (Iio 0) = 0 := by
  change expMeasure (1 / σSq i) (Iio 0) = 0
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl
/-- Corollary 2 (rate): for `M j ≥ 2`, `bimaAchievableRate M snr i` increases on `(-1, ∞)`. -/
theorem bimaAchievableRate_strictMono_snr {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    (i : Fin L) : StrictMonoOn (fun snr : ℝ ↦ bimaAchievableRate M snr i) (Ioi (-1)) := by
  intro snr₁ h₁ snr₂ h₂ hlt; simp only [mem_Ioi] at h₁ h₂
  change (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (1 + snr₁) <
    (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (1 + snr₂)
  exact mul_lt_mul_of_pos_left (strictMonoOn_logb one_lt_two (mem_Ioi.mpr (by linarith))
    (mem_Ioi.mpr (by linarith)) (by linarith)) (bimaBitShare_pos hM i)
/-- Corollary 2 (ICO capacity): BIMA ICO ergodic capacity strictly increases in `ρ > 0`. -/
theorem bimaErgodicCapacity_strictMono_rho_ico {L : ℕ} {M : Fin L → ℕ}
    (hM : ∀ j, 2 ≤ M j) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    StrictMonoOn (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hlt; dsimp only
  rw [(bimaErgodicCapacity_ico_eq_integral_pdf M hM hρ₁.le hσ i).2,
    (bimaErgodicCapacity_ico_eq_integral_pdf M hM (hρ₁.trans hlt).le hσ i).2]
  refine mul_lt_mul_of_pos_left ?_ (bimaBitShare_pos hM i)
  let C : ℝ := (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ)
  have hC : 0 < C :=
    mul_pos (Nat.cast_pos.mpr i.pos) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have h1me : 0 < 1 - exp (-(1 / σSq)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hσ)))
  have hmeas : Measurable (icoGainPDF L σSq i) := by
    rw [funext (icoGainPDF_def L σSq i)]
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  refine setIntegral_logb_mul_strictMono (fun ρ hρ ↦ ?_) (fun γ _ ↦ icoGainPDF_nonneg L hσ i γ)
    (c := C * (1 / σSq) * exp (-(((i.1 + 1 : ℕ) : ℝ) * 2 / σSq)) *
      (1 - exp (-(1 / σSq))) ^ (L - 1 - i.1)) (by positivity) (fun γ hγ ↦ ?_) hρ₁ hlt
  · refine ((integrableOn_logb_mul_exp_Ioi' hρ.le (one_div_pos.mpr hσ)).const_mul C).mono'
      ((Measurable.div_const (measurable_log.comp (by fun_prop)) _).mul
        hmeas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    have hnn : 0 ≤ logb 2 (1 + ρ * γ) := logb_nonneg one_lt_two (by nlinarith)
    have hm := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hγ.le hσ.le)))
    have hexp : exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) ≤ exp (-(1 / σSq * γ)) := by
      rw [one_div_mul_eq_div]; gcongr
      exact le_mul_of_one_le_left hγ.le (by exact_mod_cast Nat.succ_pos i.1)
    have hpdf : icoGainPDF L σSq i γ ≤ C * (1 / σSq * exp (-(1 / σSq * γ))) := by
      rw [icoGainPDF_of_nonneg L σSq i hγ.le]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
        (pow_le_one₀ hm (sub_le_self 1 (exp_pos _).le)) (pow_nonneg hm _)
        (by positivity)).trans_eq (by ring)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (icoGainPDF_nonneg L hσ i γ))]
    exact (mul_le_mul_of_nonneg_left hpdf hnn).trans_eq (by ring)
  · rw [icoGainPDF_of_nonneg L σSq i (le_trans zero_le_one hγ.1)]
    gcongr; exacts [hγ.2, hγ.1]
/-- Corollary 2 (SCO capacity): BIMA SCO ergodic capacity strictly increases in `ρ > 0`. -/
theorem bimaErgodicCapacity_strictMono_rho_sco {L : ℕ} {M : Fin L → ℕ}
    (hM : ∀ j, 2 ≤ M j) {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    StrictMonoOn (fun ρ : ℝ ↦ bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hlt; dsimp only; have hr : 0 < 1 / σSq i := one_div_pos.mpr hσ
  have hcap : ∀ ρ : ℝ, bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i =
      ∫ γ : ℝ, (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) *
        logb 2 (1 + ρ * γ) ∂expMeasure (1 / σSq i) := fun _ ↦ rfl
  simp_rw [hcap, integral_const_mul, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
    smul_eq_mul, mul_comm (1 / σSq i * _)]
  exact mul_lt_mul_of_pos_left (setIntegral_logb_mul_strictMono
    (fun ρ hρ ↦ integrableOn_logb_mul_exp_Ioi' hρ.le hr) (fun _ _ ↦ by positivity)
    (c := 1 / σSq i * exp (-(1 / σSq i * 2))) (by positivity)
    (fun γ hγ ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hγ.2, hr])) hr.le)
    hρ₁ hlt) (bimaBitShare_pos hM i)
/-- For `M j ≥ 2` and any finite measure `μγ` supported on `[0, ∞)`, `bimaOutageProb` is antitone
in `ρ ≥ 0`. -/
theorem bimaOutageProb_antitone_rho {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    (Rtarget : Fin L → ℝ) (μγ : Measure ℝ) [IsFiniteMeasure μγ] (hsupp : μγ (Iio 0) = 0)
    (i : Fin L) : AntitoneOn (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget μγ i) (Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hle; dsimp only
  change μγ.real {γ : ℝ | bimaAchievableRate M (bimaSNR ρ₂ γ) i < Rtarget i} ≤
    μγ.real {γ : ℝ | bimaAchievableRate M (bimaSNR ρ₁ γ) i < Rtarget i}
  rw [Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top μγ _) (measure_mono_ae ?_)
  filter_upwards [ae_iff.mpr (by rwa [show {γ : ℝ | ¬ 0 ≤ γ} = Iio 0 by ext γ; simp])]
    with γ hγ hlt
  refine lt_of_le_of_lt ?_ hlt
  change (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (1 + ρ₁ * γ) ≤
    (logb 2 (M i : ℝ) / logb 2 (bimaModulationOrder M : ℝ)) * logb 2 (1 + ρ₂ * γ)
  exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two
    (by linarith [mul_nonneg (mem_Ici.mp hρ₁) hγ]) (by nlinarith)) (bimaBitShare_pos hM i).le
/-- Corollary 2 (ICO outage): for `M j ≥ 2` and `σ² > 0`, `bimaOutageProb` under ICO is antitone
in `ρ > 0`. -/
theorem bimaOutageProb_antitone_rho_ico {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    {σSq : ℝ} (hσ : 0 < σSq) (Rtarget : Fin L → ℝ) (i : Fin L) :
    AntitoneOn (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i) (Ioi 0) :=
  have := icoGainMeasure_isProb L hσ i
  (bimaOutageProb_antitone_rho hM Rtarget _ (icoGainMeasure_supp L hσ i) i).mono
    Ioi_subset_Ici_self
/-- Corollary 2 (SCO outage): for `M j ≥ 2` and `σᵢ² > 0`, `bimaOutageProb` under SCO is
antitone in `ρ > 0`. -/
theorem bimaOutageProb_antitone_rho_sco {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    {σSq : Fin L → ℝ} (Rtarget : Fin L → ℝ) (i : Fin L) (hσ : 0 < σSq i) :
    AntitoneOn (fun ρ : ℝ ↦ bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i) (Ioi 0) :=
  have := scoGainMeasure_isProb i hσ
  (bimaOutageProb_antitone_rho hM Rtarget _ (scoGainMeasure_supp i) i).mono Ioi_subset_Ici_self

/-- Corollary 2 (ICO outage bound): for `M j ≥ 2`, `ρ > 0`, `σ² > 0`, BIMA ICO OP is `< 1`. -/
theorem bimaOutageProb_lt_one_ico {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    {ρ σSq : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq) (Rtarget : Fin L → ℝ) (i : Fin L) :
    bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i < 1 := by
  have hr : 0 < 1 / σSq := one_div_pos.mpr hσ; have hsupp := icoGainMeasure_supp L hσ i
  have := isProbabilityMeasure_expMeasure hr; have := icoGainMeasure_isProb L hσ i
  have : NullSingletonClass (icoGainMeasure L σSq i) := by
    rw [icoGainMeasure_eq_withDensity L hσ i]; infer_instance
  rw [bimaOutageProb_eq_cdf hM hρ Rtarget (icoGainMeasure L σSq i) hsupp i]
  set φ := bimaOutageThreshold M ρ Rtarget i
  by_cases hφ : 0 ≤ φ
  · have hico : icoGainMeasure L σSq i =
        (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map
          (TauCeti.orderStatistic ⟨L - 1 - i.1, by omega⟩) := rfl
    rw [hico, TauCeti.Probability.cdf_map_orderStatistic_pi,
      show (⟨L - 1 - i.1, by omega⟩ : Fin L).1 + 1 = L - i.1 by simp; omega,
      cdf_expMeasure_eq hr]; simp only [hφ, ↓reduceIte]
    let u := 1 - exp (-(1 / σSq * φ))
    have hu_nn : 0 ≤ u := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
    have h1mu : 0 < 1 - u := sub_pos.mpr (sub_lt_self 1 (exp_pos _))
    let g : ℕ → ℝ := fun j ↦ (L.choose j : ℝ) * u ^ j * (1 - u) ^ (L - j)
    have hbin : ∑ j ∈ Finset.range (L + 1), g j = 1 := by
      have h := add_pow u (1 - u) L; rw [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring).trans h.symm
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := g) (show insert 0
      (Finset.Icc (L - i.1) L) ⊆ Finset.range (L + 1) from fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      fun _ _ _ ↦ by dsimp [g]; positivity
    rw [Finset.sum_insert (by simp; omega), hbin] at hle
    exact lt_of_lt_of_le (lt_add_of_pos_left _ (by simpa [g] using pow_pos h1mu L)) hle
  · rw [cdf_eq_real, Measure.real_def, measure_mono_null (Iic_subset_Iio.mpr (not_le.mp hφ))
      hsupp, ENNReal.toReal_zero]; exact zero_lt_one
/-- Corollary 2 (SCO outage bound): for `M j ≥ 2`, `ρ > 0`, `σᵢ² > 0`, BIMA SCO OP is `< 1`. -/
theorem bimaOutageProb_lt_one_sco {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j, 2 ≤ M j)
    {ρ : ℝ} (hρ : 0 < ρ) {σSq : Fin L → ℝ} (Rtarget : Fin L → ℝ) (i : Fin L)
    (hσ : 0 < σSq i) : bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i < 1 := by
  have hr : 0 < 1 / σSq i := one_div_pos.mpr hσ; have := scoGainMeasure_isProb i hσ
  have hsco : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  have : NullSingletonClass (scoGainMeasure σSq i) := by rw [hsco]; infer_instance
  rw [bimaOutageProb_eq_cdf hM hρ Rtarget (scoGainMeasure σSq i) (scoGainMeasure_supp i) i,
    hsco, cdf_expMeasure_eq hr]
  split_ifs
  · linarith [exp_pos (-(1 / σSq i * bimaOutageThreshold M ρ Rtarget i))]
  · exact zero_lt_one

private lemma qamBERPrefactor_pos {Mbw : ℕ} (hM : 2 ≤ Mbw) : 0 < qamBERPrefactor Mbw := by
  have hlog : 0 < logb 2 (Mbw : ℝ) := logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < Mbw))
  by_cases hp : IsPowerOfFour Mbw
  · rw [qamBERPrefactor_of_isPowerOfFour hp]
    have hsqrt : 1 < sqrt (Mbw : ℝ) := by
      rw [lt_sqrt zero_le_one]; exact_mod_cast (by omega : 1 < Mbw)
    positivity
  · rw [qamBERPrefactor_of_not_isPowerOfFour hp]; exact div_pos (by norm_num) hlog
private lemma qamBERPrefactor_lt_two {Mbw : ℕ} (hM : 4 ≤ Mbw) : qamBERPrefactor Mbw < 2 := by
  have h4eq : (2 : ℝ) = logb 2 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]; norm_num
  have hlog : 2 ≤ logb 2 (Mbw : ℝ) :=
    h4eq.trans_le (logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hM))
  by_cases hp : IsPowerOfFour Mbw
  · rw [qamBERPrefactor_of_isPowerOfFour hp]
    have hsq : 0 < sqrt (Mbw : ℝ) := sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ (mul_pos hsq (by linarith))]; nlinarith
  · rw [qamBERPrefactor_of_not_isPowerOfFour hp]
    have hlt : 2 < logb 2 (Mbw : ℝ) := h4eq.trans_lt (strictMonoOn_logb one_lt_two
      (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr (by positivity))
      (by exact_mod_cast lt_of_le_of_ne hM fun h ↦ hp (isPowerOfFour_iff.mpr ⟨1, by omega⟩)))
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-- Conditional BIMA BER `bimaCondBER Mbw ρ γ` is nonnegative for `Mbw ≥ 2`, `ρ ≥ 0`, and
`γ ≥ 0`. -/
theorem bimaCondBER_nonneg {Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    0 ≤ bimaCondBER Mbw ρ γ := by
  have hM1 : (0 : ℝ) < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  have hsq : 0 ≤ Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)) := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) hγ) hM1.le)
  have hq : 0 ≤ gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) :=
    (div_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (add_nonneg (Real.sqrt_nonneg _) hsq)).trans
      (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ _).le
  change 0 ≤ qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)))
  exact mul_nonneg (qamBERPrefactor_pos hM).le hq
/-- Corollary 2 (cond. BER): for `Mbw ≥ 2`, `γ > 0`, `bimaCondBER` decreases in `ρ ≥ 0`. -/
theorem bimaCondBER_strictAnti_rho {Mbw : ℕ} (hM : 2 ≤ Mbw) {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (fun ρ : ℝ ↦ bimaCondBER Mbw ρ γ) (Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hlt; dsimp only
  change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ₂ * γ / ((Mbw : ℝ) - 1))) <
    qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ₁ * γ / ((Mbw : ℝ) - 1)))
  refine mul_lt_mul_of_pos_left (strictAnti_gaussianQ ?_) (qamBERPrefactor_pos hM)
  have hden : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  have := mem_Ici.mp hρ₁; exact sqrt_lt_sqrt (by positivity) (by gcongr)
/-- Corollary 2 (conditional BER bound): for `Mbw ≥ 4`, `ρ ≥ 0`, and `γ ≥ 0`,
`bimaCondBER < 1`. -/
theorem bimaCondBER_lt_one {Mbw : ℕ} (hM : 4 ≤ Mbw) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    bimaCondBER Mbw ρ γ < 1 := by
  change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) < 1
  have hsq : 0 ≤ Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)) :=
    Real.sqrt_zero ▸ Real.sqrt_le_sqrt (div_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Mbw))))
  have hq := gaussianQ_zero ▸ antitone_gaussianQ hsq
  linarith [mul_le_mul_of_nonneg_left hq (qamBERPrefactor_pos (by omega : 2 ≤ Mbw)).le,
    qamBERPrefactor_lt_two hM]

private lemma integrable_bimaCondBER {Mbw : ℕ} (hM : 2 ≤ Mbw) (ρ : ℝ)
    (μγ : Measure ℝ) [IsFiniteMeasure μγ] : Integrable (bimaCondBER Mbw ρ) μγ := by
  change Integrable (fun γ ↦
    qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)))) μγ
  refine (integrable_const (qamBERPrefactor Mbw)).mono' (continuous_const.measurable.mul
    ((continuous_gaussianQ.comp continuous_sqrt).measurable.comp
      (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (qamBERPrefactor_pos hM).le (gaussianQ_nonneg _))]
  exact mul_le_of_le_one_right (qamBERPrefactor_pos hM).le (gaussianQ_lt_one _).le
/-- Average BIMA BER `bimaAvgBER Mbw ρ μγ` is nonnegative for `Mbw ≥ 2`, `ρ ≥ 0`, and `μγ`
supported on `[0, ∞)`. -/
theorem bimaAvgBER_nonneg {Mbw : ℕ} (hM : 2 ≤ Mbw) {ρ : ℝ} (hρ : 0 ≤ ρ) (μγ : Measure ℝ)
    (hsupp : μγ (Iio 0) = 0) : 0 ≤ bimaAvgBER Mbw ρ μγ := by
  change 0 ≤ ∫ γ : ℝ, bimaCondBER Mbw ρ γ ∂μγ
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.mpr (by rwa [show {γ : ℝ | ¬ 0 ≤ γ} = Iio 0 by ext γ; simp [mem_Iio]])]
    with γ hγ
  exact bimaCondBER_nonneg hM hρ hγ
/-- Corollary 2 (average BER monotonicity): `bimaAvgBER Mbw ρ μγ` is antitone in `ρ ≥ 0`. -/
theorem bimaAvgBER_antitone_rho {Mbw : ℕ} (hM : 2 ≤ Mbw) (μγ : Measure ℝ) [IsFiniteMeasure μγ]
    (hsupp : μγ (Iio 0) = 0) : AntitoneOn (fun ρ : ℝ ↦ bimaAvgBER Mbw ρ μγ) (Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ _ hle; dsimp only
  change ∫ γ : ℝ, bimaCondBER Mbw ρ₂ γ ∂μγ ≤ ∫ γ : ℝ, bimaCondBER Mbw ρ₁ γ ∂μγ
  refine integral_mono_ae (integrable_bimaCondBER hM ρ₂ μγ) (integrable_bimaCondBER hM ρ₁ μγ) ?_
  filter_upwards [ae_iff.mpr (by rwa [show {γ : ℝ | ¬ 0 ≤ γ} = Iio 0 by ext γ; simp [mem_Iio]])]
    with γ hγ
  change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ₂ * γ / ((Mbw : ℝ) - 1))) ≤
    qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ₁ * γ / ((Mbw : ℝ) - 1)))
  have hden : 0 < (Mbw : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < Mbw))
  exact mul_le_mul_of_nonneg_left (antitone_gaussianQ (sqrt_le_sqrt (by gcongr)))
    (qamBERPrefactor_pos hM).le
/-- Corollary 2 (average BER bound): for `Mbw ≥ 4`, `ρ ≥ 0`, and probability `μγ` supported on
`[0, ∞)`, `bimaAvgBER < 1`. -/
theorem bimaAvgBER_lt_one {Mbw : ℕ} (hM : 4 ≤ Mbw) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] (hsupp : μγ (Iio 0) = 0) :
    bimaAvgBER Mbw ρ μγ < 1 := by
  change (∫ γ : ℝ, bimaCondBER Mbw ρ γ ∂μγ) < 1
  have hle : ∫ γ, bimaCondBER Mbw ρ γ ∂μγ ≤ ∫ _, qamBERPrefactor Mbw * (1 / 2) ∂μγ := by
    refine integral_mono_ae (integrable_bimaCondBER (by omega : 2 ≤ Mbw) ρ μγ)
      (integrable_const (qamBERPrefactor Mbw * (1 / 2))) ?_
    filter_upwards [ae_iff.mpr (by rwa [show {γ : ℝ | ¬ 0 ≤ γ} = Iio 0 by ext γ; simp [mem_Iio]])]
      with γ hγ
    have hsq : 0 ≤ Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1)) :=
      Real.sqrt_zero ▸ Real.sqrt_le_sqrt (div_nonneg (by positivity)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Mbw))))
    change qamBERPrefactor Mbw * gaussianQ (Real.sqrt (3 * ρ * γ / ((Mbw : ℝ) - 1))) ≤ _
    exact mul_le_mul_of_nonneg_left
      (gaussianQ_zero ▸ antitone_gaussianQ hsq) (qamBERPrefactor_pos (by omega : 2 ≤ Mbw)).le
  rw [integral_const, probReal_univ, one_smul] at hle; linarith [qamBERPrefactor_lt_two hM]
/-- Corollary 2 (`propFairnessOP` similarity limit): if all `Pout a i → 0`, `PFI_OP → 1`. -/
theorem propFairnessOP_tendsto_one_of_tendsto_zero {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {Pout : α → Fin L → ℝ} (hlim : ∀ i, Tendsto (fun a ↦ Pout a i) l (𝓝 0)) :
    Tendsto (fun a ↦ propFairnessOP (Pout a)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let δ := min (1 / 2) (ε / 4)
  filter_upwards [eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hlim i) δ (by positivity)]
    with a ha
  let f : Fin L → ℝ := fun i ↦ 1 - Pout a i
  have hmin : 1 - δ < Finset.univ.inf' Finset.univ_nonempty f := (Finset.lt_inf'_iff _).mpr
    fun i _ ↦ by linarith [(abs_lt.mp (Real.dist_eq (Pout a i) 0 ▸ ha i)).2]
  have hmax : Finset.univ.sup' Finset.univ_nonempty f < 1 + δ := (Finset.sup'_lt_iff _).mpr
    fun i _ ↦ by linarith [(abs_lt.mp (Real.dist_eq (Pout a i) 0 ▸ ha i)).1]
  have hle := (Finset.inf'_le f (Finset.mem_univ 0)).trans (Finset.le_sup' f (Finset.mem_univ 0))
  rw [dist_eq]
  change |(1 - (Finset.univ.sup' Finset.univ_nonempty f -
      Finset.univ.inf' Finset.univ_nonempty f) /
    (Finset.univ.sup' Finset.univ_nonempty f +
      Finset.univ.inf' Finset.univ_nonempty f)) - 1| < ε
  rw [sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle)
      (by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]))]
  exact (div_lt_iff₀ (by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)])).mpr
    (by nlinarith [min_le_left (1 / 2 : ℝ) (ε / 4), min_le_right (1 / 2 : ℝ) (ε / 4)])
/-- Corollary 2 (`propFairnessOP` divergence limit). -/
theorem propFairnessOP_tendsto_zero_of_ratio_tendsto_zero {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {Pout : α → Fin L → ℝ}
    (hmax : ∀ᶠ a in l, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 - Pout a i) ≠ 0)
    (hlim : Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 - Pout a i) /
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 - Pout a i)) l (𝓝 0)) :
    Tendsto (fun a ↦ propFairnessOP (Pout a)) l (𝓝 0) :=
  propFairness_tendsto_zero_of_ratio_tendsto_zero hmax hlim
/-- Corollary 2 (`propFairnessBER` similarity limit): if all `Pe a i → 0`, `PFI_BER → 1`. -/
theorem propFairnessBER_tendsto_one_of_tendsto_zero {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {Pe : α → Fin L → ℝ} (hlim : ∀ i, Tendsto (fun a ↦ Pe a i) l (𝓝 0)) :
    Tendsto (fun a ↦ propFairnessBER (Pe a)) l (𝓝 1) :=
  propFairnessOP_tendsto_one_of_tendsto_zero hlim
/-- Corollary 2 (`propFairnessBER` divergence limit). -/
theorem propFairnessBER_tendsto_zero_of_ratio_tendsto_zero {α : Type*} {L : ℕ} [NeZero L]
    {l : Filter α} {Pe : α → Fin L → ℝ}
    (hmax : ∀ᶠ a in l, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 - Pe a i) ≠ 0)
    (hlim : Tendsto (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 - Pe a i) /
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 - Pe a i)) l (𝓝 0)) :
    Tendsto (fun a ↦ propFairnessBER (Pe a)) l (𝓝 0) :=
  propFairness_tendsto_zero_of_ratio_tendsto_zero hmax hlim

/-! ### Section VI: Receiver Complexity, SIC Depth, and Table III -/

private lemma card_fin_Ioi {L : ℕ} (i : Fin L) : (Finset.Ioi i).card = L - 1 - i.1 := by
  have himg : (Finset.Ioi i).image Fin.val = Finset.Ico (i.1 + 1) L := by
    ext n; simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨h ▸ hj, h ▸ j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨n, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega

/-- Per-device BIMA receiver complexity equals one `M_bw`-ary ML detection. -/
theorem bimaDeviceComplexity_eq_mlComplexity {L : ℕ} (M : Fin L → ℕ) (i : Fin L) :
    bimaDeviceComplexity M i = mlComplexity (bimaModulationOrder M) :=
  (bimaDeviceComplexity_apply M i).trans (mlComplexity_apply _).symm
/-- Total BIMA receiver complexity equals the sum of per-device BIMA complexities. -/
theorem bimaTotalComplexity_eq_sum {L : ℕ} (M : Fin L → ℕ) :
    bimaTotalComplexity M = ∑ i : Fin L, bimaDeviceComplexity M i := by
  rw [bimaTotalComplexity_apply]; simp [bimaDeviceComplexity_apply]; ring
/-- Uniform-modulation per-device BIMA complexity: `4 * M ^ L`. -/
theorem bimaDeviceComplexity_uniform {L : ℕ} (M : ℕ) (i : Fin L) :
    bimaDeviceComplexity (fun _ : Fin L ↦ M) i = 4 * M ^ L := by
  simp [bimaDeviceComplexity_apply, bimaModulationOrder_apply]
/-- Uniform-modulation total BIMA complexity: `4 * L * M ^ L`. -/
theorem bimaTotalComplexity_uniform (L M : ℕ) :
    bimaTotalComplexity (fun _ : Fin L ↦ M) = 4 * L * M ^ L := by
  simp [bimaTotalComplexity_apply, bimaModulationOrder_apply]
/-- Uniform-modulation per-device conventional NOMA complexity. -/
theorem convDeviceComplexity_uniform {L : ℕ} (M : ℕ) (i : Fin L) :
    convDeviceComplexity (fun _ : Fin L ↦ M) i = 4 * M + (L - 1 - i.1) * (4 * M + 2) := by
  rw [convDeviceComplexity_apply]; simp [sicStepComplexity_apply]
/-- Uniform-modulation total conventional NOMA complexity. -/
theorem convTotalComplexity_uniform (L M : ℕ) :
    convTotalComplexity (fun _ : Fin L ↦ M) = 4 * L * M + (L * (L - 1) / 2) * (4 * M + 2) := by
  rw [convTotalComplexity_apply]; simp_rw [convDeviceComplexity_uniform]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ L - 1 - k),
    Finset.sum_range_reflect (fun k : ℕ ↦ k) L, Finset.sum_range_id]; ring
/-- Conventional NOMA per-device complexity is strictly decreasing in decoding order `i`. -/
theorem convDeviceComplexity_strictAnti {L : ℕ} (M : Fin L → ℕ) :
    StrictAnti (convDeviceComplexity M) := by
  intro i j hij; rw [convDeviceComplexity_apply, convDeviceComplexity_apply]
  have := Finset.add_sum_erase (Finset.Ioi i) (fun k ↦ sicStepComplexity (M k))
    (Finset.mem_Ioi.mpr hij)
  have := Finset.sum_le_sum_of_subset (f := fun k ↦ sicStepComplexity (M k))
    fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hk).ne',
      Finset.mem_Ioi.mpr (hij.trans (Finset.mem_Ioi.mp hk))⟩
  have := sicStepComplexity_apply (M j); omega
/-- Conventional NOMA per-device complexity is antitone in device index `i ≤ j`. -/
theorem convDeviceComplexity_antitone {L : ℕ} (M : Fin L → ℕ) :
    Antitone (convDeviceComplexity M) := (convDeviceComplexity_strictAnti M).antitone
/-- The first conventional NOMA device (`i = 0`) incurs maximal receiver complexity. -/
theorem convDeviceComplexity_le_first {L : ℕ} [NeZero L] (M : Fin L → ℕ) (i : Fin L) :
    convDeviceComplexity M i ≤ convDeviceComplexity M ⟨0, NeZero.pos L⟩ :=
  convDeviceComplexity_antitone M (Fin.zero_le i)
/-- The last conventional NOMA device (`i = L - 1`) performs `0` SIC steps (`4 * M_{L - 1}`). -/
theorem convDeviceComplexity_last_eq {L : ℕ} (hL : 0 < L) (M : Fin L → ℕ) :
    convDeviceComplexity M ⟨L - 1, Nat.sub_lt hL one_pos⟩ =
      4 * M ⟨L - 1, Nat.sub_lt hL one_pos⟩ := by
  rw [convDeviceComplexity_apply, show Finset.Ioi (⟨L - 1, Nat.sub_lt hL one_pos⟩ : Fin L) = ∅ by
    ext j; have := j.isLt; simp [Fin.le_iff_val_le_val]; omega, Finset.sum_empty, add_zero]
/-- The last conventional NOMA device (`i = L - 1`) incurs minimal receiver complexity. -/
theorem convDeviceComplexity_last_le {L : ℕ} (hL : 0 < L) (M : Fin L → ℕ) (i : Fin L) :
    convDeviceComplexity M ⟨L - 1, Nat.sub_lt hL one_pos⟩ ≤ convDeviceComplexity M i :=
  convDeviceComplexity_antitone M (by have hi := i.isLt; simp only [Fin.le_iff_val_le_val]; omega)
/-- Parallel BIMA receiver architecture: single parallel ML stage uniform across all devices. -/
theorem bima_latency_stages_eq_one {L : ℕ} (M : Fin L → ℕ) (i j : Fin L) :
    bimaDeviceComplexity M i = mlComplexity (bimaModulationOrder M) ∧
      bimaDeviceComplexity M i = bimaDeviceComplexity M j :=
  ⟨bimaDeviceComplexity_eq_mlComplexity M i, by simp [bimaDeviceComplexity_apply]⟩
/-- Sequential conventional NOMA SIC/ML stage counts: `L - 1 - i` SIC steps plus `1` ML step. -/
theorem conv_sic_stages_eq {L : ℕ} (M : Fin L → ℕ) (i : Fin L) :
    (Finset.Ioi i).card = L - 1 - i.1 ∧ (Finset.Ioi i).card + 1 = L - i.1 ∧
      convDeviceComplexity M i =
        mlComplexity (M i) + ∑ j ∈ Finset.Ioi i, sicStepComplexity (M j) :=
  ⟨card_fin_Ioi i, by rw [card_fin_Ioi]; omega,
    by rw [convDeviceComplexity_apply, mlComplexity_apply]⟩
/-- Every non-last conv. NOMA device takes `≥ 2` stages and strictly exceeds ML complexity. -/
theorem conv_sic_stages_ge_two_of_lt {L : ℕ} (M : Fin L → ℕ) (i : Fin L) (hi : i.1 + 1 < L) :
    2 ≤ (Finset.Ioi i).card + 1 ∧ mlComplexity (M i) < convDeviceComplexity M i := by
  have := Finset.single_le_sum (f := fun j ↦ sicStepComplexity (M j)) (fun _ _ ↦ Nat.zero_le _)
    (show (⟨L - 1, by omega⟩ : Fin L) ∈ Finset.Ioi i by simp [Fin.lt_def]; omega)
  have := sicStepComplexity_apply (M ⟨L - 1, by omega⟩)
  rw [card_fin_Ioi, convDeviceComplexity_apply, mlComplexity_apply]; omega
/-- For the last device (`i = L - 1`), `sicDetectedSymbol` reduces directly to `mlDetect`. -/
theorem sicDetectedSymbol_last_eq_mlDetect {L : ℕ} (hL : 0 < L) (P : ℝ) (α : Fin L → ℝ)
    (C : Fin L → Finset ℂ) (hC : ∀ j, (C j).Nonempty) (y h : ℂ) :
    sicDetectedSymbol P α C hC y h ⟨L - 1, Nat.sub_lt hL one_pos⟩ =
      mlDetect y (sqrt (P * α ⟨L - 1, Nat.sub_lt hL one_pos⟩)) h
        (C ⟨L - 1, Nat.sub_lt hL one_pos⟩) (hC ⟨L - 1, Nat.sub_lt hL one_pos⟩) := by
  have hsic : sicDetectedSymbol P α C hC y h ⟨L - 1, Nat.sub_lt hL one_pos⟩ =
      mlDetect (sicResidual P α C hC y h (L - 1 - (L - 1)) (by omega))
        (sqrt (P * α ⟨L - 1, Nat.sub_lt hL one_pos⟩)) h
        (C ⟨L - 1, Nat.sub_lt hL one_pos⟩) (hC ⟨L - 1, Nat.sub_lt hL one_pos⟩) := rfl
  rw [hsic]; simp [sicResidual_zero]

/-- Exact Table III rows `(3, 2)`, `(3, 4)`, `(4, 2)`, `(5, 2)`, `(5, 4)` for BIMA/NOMA. -/
theorem table3_exact_rows :
    (bimaDeviceComplexity (fun _ : Fin 3 ↦ 2) 0, bimaTotalComplexity (fun _ : Fin 3 ↦ 2),
      convDeviceComplexity (fun _ : Fin 3 ↦ 2) 0, convDeviceComplexity (fun _ : Fin 3 ↦ 2) 2,
      convTotalComplexity (fun _ : Fin 3 ↦ 2)) = (32, 96, 28, 8, 54) ∧
    (bimaDeviceComplexity (fun _ : Fin 3 ↦ 4) 0, bimaTotalComplexity (fun _ : Fin 3 ↦ 4),
      convDeviceComplexity (fun _ : Fin 3 ↦ 4) 0, convDeviceComplexity (fun _ : Fin 3 ↦ 4) 2,
      convTotalComplexity (fun _ : Fin 3 ↦ 4)) = (256, 768, 52, 16, 102) ∧
    (bimaDeviceComplexity (fun _ : Fin 4 ↦ 2) 0, bimaTotalComplexity (fun _ : Fin 4 ↦ 2),
      convDeviceComplexity (fun _ : Fin 4 ↦ 2) 0, convDeviceComplexity (fun _ : Fin 4 ↦ 2) 3,
      convTotalComplexity (fun _ : Fin 4 ↦ 2)) = (64, 256, 38, 8, 92) ∧
    (bimaDeviceComplexity (fun _ : Fin 5 ↦ 2) 0, bimaTotalComplexity (fun _ : Fin 5 ↦ 2),
      convDeviceComplexity (fun _ : Fin 5 ↦ 2) 0, convDeviceComplexity (fun _ : Fin 5 ↦ 2) 4,
      convTotalComplexity (fun _ : Fin 5 ↦ 2)) = (128, 640, 48, 8, 140) ∧
    (bimaDeviceComplexity (fun _ : Fin 5 ↦ 4) 0, bimaTotalComplexity (fun _ : Fin 5 ↦ 4),
      convDeviceComplexity (fun _ : Fin 5 ↦ 4) 0, convDeviceComplexity (fun _ : Fin 5 ↦ 4) 4,
      convTotalComplexity (fun _ : Fin 5 ↦ 4)) = (4096, 20480, 88, 16, 260) := by
  simp only [bimaDeviceComplexity_uniform, bimaTotalComplexity_uniform,
    convDeviceComplexity_uniform, convTotalComplexity_uniform]; norm_num

/-- Erratum witness for Table III `(4, 4)`: BIMA `(1024, 4096) ≠ (768, 3072)`; NOMA matches. -/
theorem errata_table3_L4_M4 :
    bimaDeviceComplexity (fun _ : Fin 4 ↦ 4) 0 = 1024 ∧
      bimaDeviceComplexity (fun _ : Fin 4 ↦ 4) 0 ≠ 768 ∧
      bimaTotalComplexity (fun _ : Fin 4 ↦ 4) = 4096 ∧
      bimaTotalComplexity (fun _ : Fin 4 ↦ 4) ≠ 3072 ∧
      convDeviceComplexity (fun _ : Fin 4 ↦ 4) 0 = 70 ∧
      convDeviceComplexity (fun _ : Fin 4 ↦ 4) 3 = 16 ∧
      convTotalComplexity (fun _ : Fin 4 ↦ 4) = 172 := by
  simp only [bimaDeviceComplexity_uniform, bimaTotalComplexity_uniform,
    convDeviceComplexity_uniform, convTotalComplexity_uniform]; norm_num

end Papers.arxiv_2304_05599
