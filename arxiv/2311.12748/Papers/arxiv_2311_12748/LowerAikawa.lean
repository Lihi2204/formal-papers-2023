module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Characterization of the Lower Assouad Codimension

Formalization of Theorem 2.3 of *Characterization of the upper Assouad codimension*:
the characterization of the lower Assouad codimension $\underline{\mathrm{co\,dim}}_A(E)$ as the
supremum of all lower Aikawa exponents $\alpha \ge 0$, together with a concrete non-vacuity
verification on $(\mathbb{R}, \mathrm{volume}, \{0\})$.

## Main declarations

- `Papers.arxiv_2311_12748.lowerAssouadCodim_eq_sSup_satisfiesLowerAikawa`: Theorem 2.3
  (`\label{e.basic}`), $\underline{\mathrm{co\,dim}}_A(E) = \sup\{\alpha \ge 0 : E \text{ satisfies
  lower Aikawa}(\alpha)\}$.
- `Papers.arxiv_2311_12748.lowerAssouadCodim_real_singleton`: Non-vacuity check verifying
  $\underline{\mathrm{co\,dim}}_A(\{0\}) = 1$ on $(\mathbb{R}, \mathrm{volume})$.
- `Papers.arxiv_2311_12748.lowerAssouadCodim_eq_sSup_real_singleton`: Joint non-vacuity check
  of Theorem 2.3 on $(\mathbb{R}, \mathrm{volume}, \{0\})$.

## Source correspondence

- Theorem 2.3 (`\label{e.basic}`): `lowerAssouadCodim_eq_sSup_satisfiesLowerAikawa`.
-/

public section

namespace Papers.arxiv_2311_12748

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

private lemma ennreal_tsum_ofReal_geom {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (c * r ^ k)) = ENNReal.ofReal (c * (1 - r)⁻¹) := by
  simp_rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hr0]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1), ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]

private lemma exists_nat_dyadic_shell {d R : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) + 1)) * R ≤ d ∧ d < (2 : ℝ) ^ (-(k : ℝ)) * R := by
  have hR : 0 < R := hd.trans hdR
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) + 1)) * R ≤ d := by
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1) * R) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 d hd).exists; refine ⟨k, hk.le.trans_eq' ?_⟩
    rw [Real.rpow_neg zero_le_two, inv_pow, ← Real.rpow_natCast]; congr 2; push_cast; ring
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hk0 : Nat.find hex with
  | zero => simpa using hdR
  | succ m =>
    have hnot := Nat.find_min hex (m := m) (by omega); push_cast at hnot ⊢; linarith

/-! ### 1. Lower Assouad Codimension and Lower Aikawa Characterization (Theorem 2.3) -/

section LowerAssouadCharacterization

private lemma lowerAssouadCodim_ge_of_satisfiesLowerAikawa
    {X : Type*} [MetricSpace X] [Nontrivial X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (ball x r))
    {E : Set X} (hE : E.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα : SatisfiesLowerAikawa μ E α) :
    α ≤ lowerAssouadCodim μ E := by
  rcases eq_or_lt_of_le hα0 with rfl | _
  · exact (lowerAssouadCodim_bounds hcμ hball_pos hball_fin hdoub hE (scaleBound_pos E)).1
  · obtain ⟨C, hC, hAik⟩ := hα; rw [lowerAssouadCodim_def]
    have hbdd : BddAbove {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R →
        ENNReal.ofReal R < scaleBound E →
        μ (thickening r E ∩ ball z R) ≤ ENNReal.ofReal (C * (r / R) ^ Q) * μ (ball z R)} := by
      have hc0 := zero_lt_one.trans hcμ; set s₀ := Real.log c_μ / Real.log 2
      refine ⟨s₀, fun Q ⟨_, C', hC', hQ_est⟩ ↦ ?_⟩; by_contra! hQs₀; obtain ⟨z, hz⟩ := hE
      obtain ⟨R, hR0, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < scaleBound E := by
        cases hsb : scaleBound E with
        | top => exact ⟨1, zero_lt_one, by simp⟩
        | coe a =>
          have ha' : (0 : ℝ) < a := ENNReal.coe_pos.mp (hsb ▸ scaleBound_pos E)
          exact ⟨(a : ℝ) / 2, half_pos ha',
            ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff ha').mpr (half_lt_self ha')⟩
      have hdiff := sub_pos.mpr hQs₀
      let t := min (1 / 2) ((2 * C' * c_μ)⁻¹ ^ (1 / (Q - s₀)))
      have ht0 : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hsub : ball z (t * R) ⊆ thickening (t * R) E ∩ ball z R := fun y hy ↦
        ⟨mem_thickening_iff.mpr ⟨z, hz, by simpa [dist_comm] using mem_ball.mp hy⟩,
          ball_subset_ball (mul_le_of_le_one_left hR0.le ht1.le) hy⟩
      have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC'.le
          (Real.rpow_nonneg (by positivity) _))).mp
        ((ENNReal.mul_le_mul_iff_left (hball_pos z hR0).ne' (hball_fin z hR0).ne).mp
          (((measure_ball_ge_rpow_of_le hcμ hdoub z (mul_pos ht0 hR0)
            (mul_le_of_le_one_left hR0.le ht1.le)).trans (measure_mono hsub)).trans
            (hQ_est z hz (t * R) R (mul_pos ht0 hR0) (mul_lt_of_lt_one_left hR0 ht1) hR_lt)))
      rw [mul_div_cancel_right₀ t hR0.ne',
        show t ^ Q = t ^ s₀ * t ^ (Q - s₀) by rw [← Real.rpow_add ht0, add_sub_cancel]] at h3
      have ht_pow : C' * t ^ (Q - s₀) < c_μ⁻¹ := by
        have h1 : t ^ (Q - s₀) ≤ (2 * C' * c_μ)⁻¹ :=
          (Real.rpow_le_rpow ht0.le (min_le_right _ _) hdiff.le).trans_eq
            (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one])
        calc C' * t ^ (Q - s₀) ≤ C' * (2 * C' * c_μ)⁻¹ := mul_le_mul_of_nonneg_left h1 hC'.le
          _ = (2 * c_μ)⁻¹ := by field_simp [hC'.ne', hc0.ne']
          _ < c_μ⁻¹ := inv_strictAnti₀ hc0 (by linarith)
      have := Real.rpow_pos_of_pos ht0 s₀; nlinarith
    refine le_csSup hbdd ⟨hα0, C, hC, fun z hz r R hr hrR hR_bound ↦ ?_⟩
    have hR0 := hr.trans hrR
    have hs_meas : MeasurableSet (thickening r E ∩ ball z R) :=
      isOpen_thickening.measurableSet.inter isOpen_ball.measurableSet
    have hAvg := hAik z hz R hR0 hR_bound
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl (hball_pos z hR0).ne')
      (.inl (hball_fin z hR0).ne)] at hAvg
    have hstep : ENNReal.ofReal (r ^ (-α)) * μ (thickening r E ∩ ball z R) ≤
        ENNReal.ofReal (C * R ^ (-α)) * μ (ball z R) :=
      (setLIntegral_const (thickening r E ∩ ball z R) (ENNReal.ofReal (r ^ (-α)))).symm.trans_le
        ((setLIntegral_mono' hs_meas fun y hy ↦ by
          rw [Real.rpow_neg hr.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr α),
            ← ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.inv_rpow]
          have hdy : infDist y E < r := (infDist_lt_iff hE).mpr (mem_thickening_iff.mp hy.1)
          exact ENNReal.rpow_le_rpow
            (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hdy.le)) hα0).trans
          ((lintegral_mono_set inter_subset_right).trans hAvg))
    calc μ (thickening r E ∩ ball z R)
      _ = ENNReal.ofReal (r ^ α) *
            (ENNReal.ofReal (r ^ (-α)) * μ (thickening r E ∩ ball z R)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (C * (r / R) ^ α) * μ (ball z R) := by
          refine (mul_le_mul_right hstep _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]; congr 2
          rw [Real.div_rpow hr.le hR0.le, Real.rpow_neg hR0.le, div_eq_mul_inv]; ring

private lemma satisfiesLowerAikawa_of_lt_lowerAssouadCodim
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ⊤)
    {E : Set X} (hE : E.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < lowerAssouadCodim μ E) :
    SatisfiesLowerAikawa μ E α := by
  let S_codim : Set ℝ := {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R →
    ENNReal.ofReal R < scaleBound E →
    μ (thickening r E ∩ ball z R) ≤ ENNReal.ofReal (C * (r / R) ^ Q) * μ (ball z R)}
  have hbdd : BddAbove S_codim := by
    by_contra hnot; rw [lowerAssouadCodim_def, Real.sSup_of_not_bddAbove hnot] at hα_lt; linarith
  obtain ⟨Q, ⟨_, C, hC, hQ⟩, hαQ⟩ := (lt_csSup_iff hbdd ⟨0, le_rfl, 1, zero_lt_one,
    fun _ _ _ _ _ _ _ ↦ by simpa using measure_mono (μ := μ) inter_subset_right⟩).mp hα_lt
  have hQ_pos := lt_of_le_of_lt hα0 hαQ; let r_geom := (2 : ℝ) ^ (-(Q - α))
  have hr_lt1 : r_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C' := max 1 C
  refine ⟨C' * (2 : ℝ) ^ α * (1 - r_geom)⁻¹,
    mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))
      (Real.rpow_pos_of_pos zero_lt_two α)) (inv_pos.mpr (sub_pos.mpr hr_lt1)),
    fun z hz R hR hR_bound ↦ ?_⟩
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ)) * R
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hR
  have hr_lt_R : ∀ k : ℕ, r (k + 1) < R := fun k ↦ by
    dsimp [r]
    exact (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (show -((k + 1 : ℕ) : ℝ) < 0 by push_cast; linarith)) hR).trans_eq
      (by rw [Real.rpow_zero, one_mul])
  have hcl_null : μ (ball z R ∩ closure E) = 0 := by
    have h1 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-Q)) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).comp
        (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ C * ((2 : ℝ) ^ (-Q)) ^ (k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul h1
    have hbound : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal (C * ((2 : ℝ) ^ (-Q)) ^ (k + 1)) * μ (ball z R))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (.inr (hball_fin z hR).ne)
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hbound fun k ↦ ?_) zero_le
    have hsub_cl : ball z R ∩ closure E ⊆ thickening (r (k + 1)) E ∩ ball z R :=
      fun y ⟨hyB, hycl⟩ ↦ by
        obtain ⟨e, heE, hye⟩ := mem_closure_iff.mp hycl (r (k + 1)) (hr_pos (k + 1))
        exact ⟨mem_thickening_iff.mpr ⟨e, heE, by simpa [dist_comm] using hye⟩, hyB⟩
    have hpow_eq : (r (k + 1) / R) ^ Q = ((2 : ℝ) ^ (-Q)) ^ (k + 1) := by
      dsimp [r]; rw [mul_div_cancel_right₀ _ hR.ne', ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-Q)), ← Real.rpow_mul zero_le_two]; congr 1; ring
    exact ((measure_mono hsub_cl).trans
      (hQ z hz (r (k + 1)) R (hr_pos (k + 1)) (hr_lt_R k) hR_bound)).trans_eq (by rw [hpow_eq])
  let S : ℕ → Set X := fun k ↦ (thickening (r k) E \ thickening (r (k + 1)) E) ∩ ball z R
  have hcov : ball z R \ closure E ⊆ ⋃ k : ℕ, S k := by
    rintro y ⟨hyB, hycl⟩
    obtain ⟨k, hlo, hhi⟩ := exists_nat_dyadic_shell ((infDist_pos_iff_notMem_closure hE).mp hycl)
      (lt_of_le_of_lt (infDist_le_dist_of_mem hz) (mem_ball.mp hyB))
    have hlo' : r (k + 1) ≤ infDist y E := by
      dsimp [r]; rw [Nat.cast_add, Nat.cast_one]; exact hlo
    exact mem_iUnion.mpr ⟨k, ⟨⟨mem_thickening_iff.mpr ((infDist_lt_iff hE).mp hhi), by
      simpa [mem_thickening_iff, ← infDist_lt_iff hE] using not_lt.mpr hlo'⟩, hyB⟩⟩
  have hS_meas_le : ∀ k : ℕ,
      μ (S k) ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-(k : ℝ) * Q)) * μ (ball z R) := fun k ↦ by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
      exact (measure_mono inter_subset_right).trans
        (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (le_max_left 1 C)))
    | succ m =>
      refine ((measure_mono (inter_subset_inter_left _ Set.sdiff_subset)).trans
        (hQ z hz (r (m + 1)) R (hr_pos (m + 1)) (hr_lt_R m) hR_bound)).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      dsimp [r]; rw [mul_div_cancel_right₀ _ hR.ne', ← Real.rpow_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg zero_le_two _)
  have hS_int_le : ∀ k : ℕ, (∫⁻ y in S k, (ENNReal.ofReal (infDist y E))⁻¹ ^ α ∂μ) ≤
      ENNReal.ofReal (C' * (2 : ℝ) ^ α * R ^ (-α) * r_geom ^ k) * μ (ball z R) := fun k ↦ by
    have hcoeff : r (k + 1) ^ (-α) * (C' * (2 : ℝ) ^ (-(k : ℝ) * Q)) =
        C' * (2 : ℝ) ^ α * R ^ (-α) * r_geom ^ k := by
      dsimp [r, r_geom]; rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hR.le,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(Q - α))),
        ← Real.rpow_mul zero_le_two, Nat.cast_add, Nat.cast_one,
        show (2 : ℝ) ^ (-((k : ℝ) + 1) * -α) * R ^ (-α) * (C' * (2 : ℝ) ^ (-(k : ℝ) * Q)) =
          C' * ((2 : ℝ) ^ (-((k : ℝ) + 1) * -α) * (2 : ℝ) ^ (-(k : ℝ) * Q)) * R ^ (-α) by ring,
        ← Real.rpow_add two_pos]
      have hexp : -((k : ℝ) + 1) * -α + -(k : ℝ) * Q = α + -(Q - α) * (k : ℝ) := by ring
      rw [hexp, Real.rpow_add two_pos]; ring
    have hpt : (∫⁻ y in S k, (ENNReal.ofReal (infDist y E))⁻¹ ^ α ∂μ) ≤
        ENNReal.ofReal (r (k + 1) ^ (-α)) * μ (S k) :=
      (setLIntegral_mono' ((isOpen_thickening.measurableSet.diff
        isOpen_thickening.measurableSet).inter isOpen_ball.measurableSet) fun y hy ↦
        aikawaWeight_le_ofReal (hr_pos (k + 1))
          (not_lt.mp (by simpa [mem_thickening_iff, ← infDist_lt_iff hE] using hy.1.2)) hα0
        ).trans_eq (setLIntegral_const _ _)
    refine (hpt.trans (mul_le_mul_right (hS_meas_le k) _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hr_pos (k + 1)).le _), hcoeff]
  rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul ?_
  have hsplit : ∫⁻ y in ball z R, (ENNReal.ofReal (infDist y E))⁻¹ ^ α ∂μ =
      ∫⁻ y in ball z R \ closure E, (ENNReal.ofReal (infDist y E))⁻¹ ^ α ∂μ := by
    rw [← lintegral_add_compl (fun y ↦ (ENNReal.ofReal (infDist y E))⁻¹ ^ α)
      isClosed_closure.measurableSet, Measure.restrict_restrict isClosed_closure.measurableSet,
      inter_comm, setLIntegral_measure_zero _ _ hcl_null, zero_add,
      Measure.restrict_restrict isClosed_closure.measurableSet.compl, inter_comm, ← Set.sdiff_eq]
  rw [hsplit]
  refine ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans
    ((tsum_le_tsum hS_int_le).trans_eq ?_)
  rw [ENNReal.tsum_mul_right,
    ennreal_tsum_ofReal_geom (by positivity) (by dsimp [r_geom]; positivity) hr_lt1]
  congr 2; ring

/-- On a nontrivial doubling metric measure space, the lower Assouad codimension of a nonempty set
`E` equals the supremum of all exponents `α ≥ 0` for which `E` satisfies the lower Aikawa
condition. -/
theorem lowerAssouadCodim_eq_sSup_satisfiesLowerAikawa
    {X : Type*} [MetricSpace X] [Nontrivial X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {E : Set X} (hE : E.Nonempty) :
    lowerAssouadCodim μ E = sSup {α : ℝ | 0 ≤ α ∧ SatisfiesLowerAikawa μ E α} := by
  let S_aik : Set ℝ := {α : ℝ | 0 ≤ α ∧ SatisfiesLowerAikawa μ E α}
  have hle_codim : ∀ α ∈ S_aik, α ≤ lowerAssouadCodim μ E := fun _ hα ↦
    lowerAssouadCodim_ge_of_satisfiesLowerAikawa hcμ hball_pos hball_fin hdoub hE hα.1 hα.2
  have hbdd : BddAbove S_aik := ⟨lowerAssouadCodim μ E, hle_codim⟩
  refine le_antisymm ?_ (csSup_le ⟨0, le_rfl, satisfiesLowerAikawa_zero μ E⟩ hle_codim)
  rcases eq_or_lt_of_le
      (lowerAssouadCodim_bounds hcμ hball_pos hball_fin hdoub hE (scaleBound_pos E)).1 with
    h0 | _
  · rw [← h0]; exact le_csSup hbdd ⟨le_rfl, satisfiesLowerAikawa_zero μ E⟩
  · refine le_of_forall_lt fun {α} hα ↦ ?_
    by_cases hα0 : α < 0
    · exact hα0.trans_le (le_csSup hbdd ⟨le_rfl, satisfiesLowerAikawa_zero μ E⟩)
    · push Not at hα0; let β := (α + lowerAssouadCodim μ E) / 2
      exact (by dsimp [β]; linarith : α < β).trans_le (le_csSup hbdd ⟨by dsimp [β]; linarith,
        satisfiesLowerAikawa_of_lt_lowerAssouadCodim hball_fin hE
          (by dsimp [β]; linarith) (by dsimp [β]; linarith)⟩)

end LowerAssouadCharacterization

section ConcreteExamples

/-- Non-vacuity check: on `(ℝ, volume)`, the singleton `{0}` has lower Assouad codimension `1`. -/
theorem lowerAssouadCodim_real_singleton :
    lowerAssouadCodim (volume : Measure ℝ) ({0} : Set ℝ) = 1 := by
  rw [lowerAssouadCodim_def]
  let S : Set ℝ := {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ ({(0 : ℝ)} : Set ℝ), ∀ r R : ℝ,
      0 < r → r < R → ENNReal.ofReal R < scaleBound ({(0 : ℝ)} : Set ℝ) →
      (volume : Measure ℝ) (Metric.thickening r ({(0 : ℝ)} : Set ℝ) ∩ Metric.ball z R) ≤
        ENNReal.ofReal (C * (r / R) ^ Q) * (volume : Measure ℝ) (Metric.ball z R)}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one, 1, zero_lt_one, fun z hz r R hr hrR _ ↦ ?_⟩
    rw [mem_singleton_iff] at hz; subst hz
    have hR0 : 0 < R := hr.trans hrR
    have hthick : Metric.thickening r ({(0 : ℝ)} : Set ℝ) = Metric.ball 0 r := by ext x; simp
    rw [hthick, inter_eq_left.mpr (Metric.ball_subset_ball hrR.le), Real.volume_ball,
      Real.volume_ball, Real.rpow_one, one_mul, ← ENNReal.ofReal_mul (div_nonneg hr.le hR0.le)]
    apply ENNReal.ofReal_le_ofReal
    have heq : (r / R) * (2 * R) = 2 * r := by field_simp [hR0.ne']
    rw [heq]
  have hupper : ∀ Q ∈ S, Q ≤ 1 := by
    intro Q ⟨_, C, hC, hQ_est⟩
    by_contra! hQ_gt
    have hdiff : 0 < Q - 1 := sub_pos.mpr hQ_gt
    let t : ℝ := min (1 / 2) ((2 * C)⁻¹ ^ (1 / (Q - 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hscale : ENNReal.ofReal 1 < scaleBound ({(0 : ℝ)} : Set ℝ) := by
      rw [scaleBound_def, Metric.ediam_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
      have h12 : ENNReal.ofReal 1 < ENNReal.ofReal 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      refine lt_of_lt_of_le h12 ?_
      have hed : edist (0 : ℝ) 2 = ENNReal.ofReal 2 := by
        rw [edist_dist, Real.dist_eq]; norm_num
      rw [← hed]
      exact Metric.edist_le_ediam_of_mem (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    have h_app := hQ_est 0 (mem_singleton 0) t 1 ht_pos ht_lt1 hscale
    have hthick : Metric.thickening t ({(0 : ℝ)} : Set ℝ) = Metric.ball 0 t := by
      ext x; simp
    rw [hthick, inter_eq_left.mpr (Metric.ball_subset_ball ht_lt1.le),
      Real.volume_ball, Real.volume_ball, div_one, ← ENNReal.ofReal_mul (by positivity)] at h_app
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_app
    have h_pow_le : t ^ (Q - 1) ≤ (2 * C)⁻¹ := by
      calc t ^ (Q - 1) ≤ ((2 * C)⁻¹ ^ (1 / (Q - 1))) ^ (Q - 1) :=
            Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hdiff.le
        _ = (2 * C)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
    have h_split_t : t ^ Q = t * t ^ (Q - 1) := by
      calc t ^ Q = t ^ (1 + (Q - 1)) := by ring_nf
        _ = t ^ (1 : ℝ) * t ^ (Q - 1) := Real.rpow_add ht_pos 1 (Q - 1)
        _ = t * t ^ (Q - 1) := by rw [Real.rpow_one]
    rw [h_split_t] at h_real
    have h_lt : C * (t * t ^ (Q - 1)) * (2 * 1) < 2 * t := by
      have h1 : C * t ^ (Q - 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left h_pow_le hC.le).trans_eq (by field_simp [hC.ne'])
      nlinarith
    linarith
  exact le_antisymm (csSup_le ⟨1, h1_mem⟩ hupper) (le_csSup ⟨1, hupper⟩ h1_mem)

/-- Non-vacuity check: `lowerAssouadCodim_eq_sSup_satisfiesLowerAikawa` applies jointly to
`(ℝ, volume, {0})`, identifying its critical lower Aikawa exponent with `1`. -/
theorem lowerAssouadCodim_eq_sSup_real_singleton :
    sSup {α : ℝ | 0 ≤ α ∧ SatisfiesLowerAikawa (volume : Measure ℝ) ({0} : Set ℝ) α} = 1 := by
  have hball_pos : ∀ (x : ℝ) {r : ℝ}, 0 < r → 0 < (volume : Measure ℝ) (Metric.ball x r) := by
    intro x r hr; rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hball_fin : ∀ (x : ℝ) {r : ℝ}, 0 < r → (volume : Measure ℝ) (Metric.ball x r) < ⊤ := by
    intro x r _; rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top.lt_top
  have hdoub : ∀ (x : ℝ) {r : ℝ}, 0 < r →
      (volume : Measure ℝ) (Metric.ball x (2 * r)) ≤
        ENNReal.ofReal 2 * (volume : Measure ℝ) (Metric.ball x r) := by
    intro x r _; rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul zero_le_two]
  rw [← lowerAssouadCodim_eq_sSup_satisfiesLowerAikawa (by norm_num : (1 : ℝ) < 2)
    hball_pos hball_fin hdoub ⟨0, mem_singleton 0⟩]
  exact lowerAssouadCodim_real_singleton

end ConcreteExamples

end Papers.arxiv_2311_12748
