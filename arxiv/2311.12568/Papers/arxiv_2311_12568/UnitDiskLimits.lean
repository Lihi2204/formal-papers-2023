module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12568.Charpoly
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Open Unit Disk Limits and Hurwitz Zero Localization

This module formalizes under standard Lean axioms the locally uniform power-series limits on
the open unit disk and the Hurwitz zero-counting formulation from Section 4 of *The $\beta$ Maps:
Strong Clustering and Distribution Results on the Complex Unit Circle*:

- **Locally uniform limits on $B(0, 1)$**: closed-form algebraic identities and uniform
  convergence on every compact subset of `Metric.ball (0 : ℂ) 1` (hence locally uniform
  convergence on `Metric.ball (0 : ℂ) 1`) of `qPoly`, `rPoly`, `charPolyBeta` to `limitP β`,
  `tildeR`, and `tildeP` to `limitTildeP β` for $1 < \|\beta\|$ (and real $1 < \beta$).
- **Hurwitz's theorem**: zero-count preservation and localization `hurwitz_zero_count_and_tendsto`,
  compact zero-free stability `hurwitz_eventually_ne_zero_of_compact`, and simple-zero uniqueness.

## Main declarations

- `limitP`, `limitTildeP`, `tendstoUniformlyOn_qPoly`, `tendstoLocallyUniformlyOn_qPoly`,
  `tendstoUniformlyOn_rPoly`, `tendstoLocallyUniformlyOn_rPoly`,
  `tendstoUniformlyOn_charPolyBeta`, `tendstoLocallyUniformlyOn_charPolyBeta`,
  `tendstoUniformlyOn_tildeR`, `tendstoLocallyUniformlyOn_tildeR`, `tendstoUniformlyOn_tildeP`,
  `tendstoLocallyUniformlyOn_tildeP`.
- `hurwitz_zero_count_and_tendsto`, `hurwitz_eventually_ne_zero_of_compact`,
  `hurwitz_simple_zero_eventually_unique`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 4):
- `\label{inside-circle}`: `limitP`, `tendstoUniformlyOn_qPoly`,
  `tendstoLocallyUniformlyOn_qPoly`, `tendstoUniformlyOn_rPoly`, `tendstoLocallyUniformlyOn_rPoly`,
  `tendstoUniformlyOn_charPolyBeta`, `tendstoLocallyUniformlyOn_charPolyBeta`.
- `\label{outside-circle}`: `limitTildeP`, `tendstoUniformlyOn_tildeR`,
  `tendstoLocallyUniformlyOn_tildeR`, `tendstoUniformlyOn_tildeP`,
  `tendstoLocallyUniformlyOn_tildeP`.
- `\label{Hurwitz}`: `hurwitz_zero_count_and_tendsto`,
  `hurwitz_eventually_ne_zero_of_compact`, `hurwitz_simple_zero_eventually_unique`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter Metric
open scoped Polynomial Topology

private lemma sum_Icc_one_succ (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 (n + 1), f i = (∑ i ∈ Finset.Icc 1 n, f i) + f (n + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega)]

/-! ### 1. Uniform and Locally Uniform Convergence on the Open Unit Disk -/

section PowerSeriesLimits

/-- Holomorphic limit of `charPolyBeta β n` on `Metric.ball 0 1` for `1 < ‖β‖`. -/
def limitP (β t : ℂ) : ℂ := (1 - t)⁻¹ * ((β - 1 - t) / (β - t))

/-- Definitional unfolding of `limitP`. -/
theorem limitP_def (β t : ℂ) : limitP β t = (1 - t)⁻¹ * ((β - 1 - t) / (β - t)) := rfl

/-- Holomorphic limit of `tildeP β n` on `Metric.ball 0 1` for `1 < ‖β‖`. -/
def limitTildeP (β t : ℂ) : ℂ := (1 - t)⁻¹ * ((β - 1 - t) / (β - 1))

/-- Definitional unfolding of `limitTildeP`. -/
theorem limitTildeP_def (β t : ℂ) : limitTildeP β t = (1 - t)⁻¹ * ((β - 1 - t) / (β - 1)) := rfl

private lemma one_sub_mul_geom_sum_range (n : ℕ) (t : ℂ) :
    (1 - t) * ∑ j ∈ Finset.range n, t ^ j = 1 - t ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Geometric sum identity `(1 - t) * (qPoly n).eval t = 1 - t ^ (n + 1)`. -/
theorem one_sub_mul_eval_qPoly (n : ℕ) (t : ℂ) :
    (1 - t) * (qPoly n).eval t = 1 - t ^ (n + 1) := by
  rw [eval_qPoly, one_sub_mul_geom_sum_range]

private lemma sub_one_mul_sum_Icc_inv {β : ℂ} (hβ : β ≠ 0) (n : ℕ) :
    (β - 1) * ∑ i ∈ Finset.Icc 1 n, (β⁻¹) ^ i = 1 - (β⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ, mul_add, ih]
    have hlast : (β - 1) * (β⁻¹) ^ (m + 1) = (β⁻¹) ^ m - (β⁻¹) ^ (m + 1) := by
      rw [sub_mul, one_mul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
    rw [hlast]; ring

/-- Closed-form identity `(β - 1) * (rPoly β n).eval t` for `β ≠ 0`. -/
theorem sub_one_mul_eval_rPoly {β : ℂ} (hβ : β ≠ 0) (n : ℕ) (t : ℂ) :
    (β - 1) * (rPoly β n).eval t =
      (∑ m ∈ Finset.range n, t ^ m) - β⁻¹ * ∑ m ∈ Finset.range n, (t / β) ^ m := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (m + 1 + 1 - i),
          (β⁻¹) ^ i * t ^ (i + j - 1)) =
        (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (m + 1 - i),
          (β⁻¹) ^ i * t ^ (i + j - 1)) +
          ∑ i ∈ Finset.Icc 1 m, (β⁻¹) ^ i * t ^ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, Finset.sum_range_succ,
        show i + (m + 1 - i) - 1 = m by omega]
    have hrec : (rPoly β (m + 1)).eval t =
        (rPoly β m).eval t + t ^ m * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i := by
      rw [eval_rPoly, eval_rPoly, sum_Icc_one_succ m, hsplit, sum_Icc_one_succ m, mul_add,
        Finset.mul_sum, show m + 1 + 1 - (m + 1) = 1 by omega, Finset.sum_range_one,
        show m + 1 + 0 - 1 = m by omega]
      simp_rw [mul_comm (t ^ m) ((β⁻¹) ^ _)]
      ring
    rw [hrec, mul_add, ih, show (β - 1) * (t ^ m * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i) =
      t ^ m * ((β - 1) * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i) by ring,
      sub_one_mul_sum_Icc_inv hβ (m + 1), Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hpow : β⁻¹ * (t / β) ^ m = t ^ m * (β⁻¹) ^ (m + 1) := by
      rw [div_pow, inv_pow, pow_succ]; ring
    rw [hpow]; ring

/-- Closed-form identity `(β - 1) * (tildeR β n).eval t` for `β ≠ 0`. -/
theorem sub_one_mul_eval_tildeR {β : ℂ} (hβ : β ≠ 0) (n : ℕ) (t : ℂ) :
    (β - 1) * (tildeR β n).eval t =
      t * (∑ k ∈ Finset.range n, t ^ k) -
        ∑ k ∈ Finset.range n, (β⁻¹) ^ (n - k) * t ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (m + 1 + 1 - i),
          (β⁻¹) ^ i * t ^ (m + 1 + 1 - i - j)) =
        t * (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (m + 1 - i),
          (β⁻¹) ^ i * t ^ (m + 1 - i - j)) +
          ∑ i ∈ Finset.Icc 1 m, (β⁻¹) ^ i * t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, Finset.sum_range_succ,
        show m + 1 - i + 1 - (m + 1 - i) = 1 by omega, pow_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show m + 1 - i + 1 - j = (m + 1 - i - j) + 1 by omega, pow_succ']; ring
    have hrec : (tildeR β (m + 1)).eval t =
        t * (tildeR β m).eval t + t * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i := by
      rw [eval_tildeR, eval_tildeR, sum_Icc_one_succ m, hsplit, sum_Icc_one_succ m, mul_add,
        Finset.mul_sum, show m + 1 + 1 - (m + 1) = 1 by omega, Finset.sum_range_one,
        Nat.sub_zero 1, pow_one]
      simp_rw [Finset.mul_sum, mul_comm t ((β⁻¹) ^ _)]
      ring
    have hgeom : 1 + t * ∑ k ∈ Finset.range m, t ^ k = ∑ k ∈ Finset.range (m + 1), t ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp_rw [pow_succ']; ring
    have htail :
        (β⁻¹) ^ (m + 1) * t + t * ∑ k ∈ Finset.range m, (β⁻¹) ^ (m - k) * t ^ (k + 1) =
          ∑ k ∈ Finset.range (m + 1), (β⁻¹) ^ (m + 1 - k) * t ^ (k + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ' t (k + 1)]; ring
    rw [hrec, mul_add, show (β - 1) * (t * (tildeR β m).eval t) =
      t * ((β - 1) * (tildeR β m).eval t) by ring, ih,
      show (β - 1) * (t * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i) =
      t * ((β - 1) * ∑ i ∈ Finset.Icc 1 (m + 1), (β⁻¹) ^ i) by ring,
      sub_one_mul_sum_Icc_inv hβ (m + 1)]
    calc
      t * (t * ∑ k ∈ Finset.range m, t ^ k -
            ∑ k ∈ Finset.range m, (β⁻¹) ^ (m - k) * t ^ (k + 1)) +
          t * (1 - (β⁻¹) ^ (m + 1))
          = t * (1 + t * ∑ k ∈ Finset.range m, t ^ k) -
              ((β⁻¹) ^ (m + 1) * t +
                t * ∑ k ∈ Finset.range m, (β⁻¹) ^ (m - k) * t ^ (k + 1)) := by ring
      _ = _ := by rw [hgeom, htail]

private lemma exists_radius_le_of_compact_subset_ball {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ t ∈ K, ‖t‖ ≤ R := by
  by_cases hne : K.Nonempty
  · obtain ⟨t₀, ht₀, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖t₀‖, norm_nonneg t₀, ?_, fun t ht ↦ hmax ht⟩
    simpa [Metric.mem_ball, dist_zero_right] using hK ht₀
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, le_rfl, zero_lt_one, fun _ h ↦ False.elim h⟩

private lemma one_lt_norm_ofReal {β : ℝ} (hβ : 1 < β) : 1 < ‖(β : ℂ)‖ := by
  simpa [Complex.norm_real, abs_of_pos (zero_lt_one.trans hβ)] using hβ

private lemma ne_one_of_one_lt_norm {β : ℂ} (hβ : 1 < ‖β‖) : β ≠ 1 := fun h ↦ by
  rw [h, norm_one] at hβ; exact lt_irrefl _ hβ

private lemma tendsto_nat_mul_pow_add_one_nhds_zero {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * m ^ (n + 1)) Filter.atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hm0 with rfl | hmpos
  · exact (tendsto_const_nhds (x := (0 : ℝ))).congr (fun n ↦ by simp)
  · let s : ℝ := √m
    have hspos : 0 < s := Real.sqrt_pos.mpr hmpos
    have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hm1)
    have hsq : s ^ 2 = m := Real.sq_sqrt hm0
    let δ : ℝ := s⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hspos).mpr hs1)
    have hbound : ∀ n : ℕ, (n : ℝ) * s ^ n ≤ δ⁻¹ := fun n ↦ by
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) n
      have h1d : 1 + δ = s⁻¹ := by simp [δ]
      rw [h1d, inv_pow] at hbern
      have hns : (n : ℝ) * δ ≤ (s ^ n)⁻¹ := by linarith
      have hpos : 0 < s ^ n := pow_pos hspos n
      calc
        (n : ℝ) * s ^ n = ((n : ℝ) * δ * s ^ n) * δ⁻¹ := by field_simp [hδ.ne']
        _ ≤ ((s ^ n)⁻¹ * s ^ n) * δ⁻¹ := by gcongr
        _ = δ⁻¹ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
    have hlim : Tendsto (fun n : ℕ ↦ δ⁻¹ * m * s ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hspos.le hs1).const_mul (δ⁻¹ * m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ by positivity) fun n ↦ ?_
    have hpow : m ^ (n + 1) = s ^ n * s ^ n * m := by rw [pow_succ, ← mul_pow, ← pow_two, hsq]
    calc
      (n : ℝ) * m ^ (n + 1) = ((n : ℝ) * s ^ n) * (m * s ^ n) := by rw [hpow]; ring
      _ ≤ δ⁻¹ * (m * s ^ n) := mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ = δ⁻¹ * m * s ^ n := by ring

private lemma tendstoUniformlyOn_const_mul {K : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (c : ℂ)
    (hf : TendstoUniformlyOn f g Filter.atTop K) :
    TendstoUniformlyOn (fun n t ↦ c * f n t) (fun t ↦ c * g t) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  by_cases hc : ‖c‖ = 0
  · exact Eventually.of_forall fun _ _ _ ↦ by simp [norm_eq_zero.mp hc, hε]
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
    filter_upwards [hf (ε / ‖c‖) (div_pos hε hc_pos)] with n hn t ht
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hn t ht) hc_pos).trans_eq
      (mul_div_cancel₀ ε hc_pos.ne')

private lemma tendstoUniformlyOn_geom_sum_range {K : Set ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hKR : ∀ t ∈ K, ‖t‖ ≤ R) :
    TendstoUniformlyOn (fun n t ↦ ∑ j ∈ Finset.range n, t ^ j) (fun t ↦ (1 - t)⁻¹)
      Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hlim : Tendsto (fun n : ℕ ↦ R ^ n / (1 - R)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).div_const (1 - R)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t htK
  have h1t : 1 - t ≠ 0 := fun h ↦ by
    have : (1 : ℝ) = ‖t‖ := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [hKR t htK]
  have hdiff : (1 - t)⁻¹ - ∑ j ∈ Finset.range n, t ^ j = t ^ n / (1 - t) := by
    apply mul_left_cancel₀ h1t
    rw [mul_sub, mul_inv_cancel₀ h1t, one_sub_mul_geom_sum_range, mul_div_cancel₀ _ h1t]
    ring
  rw [dist_eq_norm, hdiff, norm_div, norm_pow]
  have hden : 1 - R ≤ ‖1 - t‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) t
    rw [norm_one] at htri
    linarith [hKR t htK]
  exact (div_le_div₀ (pow_nonneg hR0 _) (pow_le_pow_left₀ (norm_nonneg _) (hKR t htK) _)
    h1R hden).trans_lt hn

/-- `qPoly n` converges uniformly on every compact `K ⊆ Metric.ball 0 1` to `(1 - t)⁻¹`. -/
theorem tendstoUniformlyOn_qPoly {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (qPoly n).eval t) (fun t ↦ (1 - t)⁻¹) Filter.atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_le_of_compact_subset_ball hKc hK
  have h := tendstoUniformlyOn_geom_sum_range hR0 hR1 hKR
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h ε hε)] with n hn t ht
  simpa [eval_qPoly] using hn t ht

/-- `qPoly n` converges locally uniformly on `Metric.ball 0 1` to `(1 - t)⁻¹`. -/
theorem tendstoLocallyUniformlyOn_qPoly :
    TendstoLocallyUniformlyOn (fun n t ↦ (qPoly n).eval t) (fun t ↦ (1 - t)⁻¹)
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK hKc ↦
    tendstoUniformlyOn_qPoly hKc hK

/-- `rPoly β n` converges uniformly on every compact `K ⊆ Metric.ball 0 1` to
`(1 - t)⁻¹ * (β - t)⁻¹` whenever `1 < ‖β‖`. -/
theorem tendstoUniformlyOn_rPoly {β : ℂ} (hβ : 1 < ‖β‖) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (rPoly β n).eval t) (fun t ↦ (1 - t)⁻¹ * (β - t)⁻¹)
      Filter.atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_le_of_compact_subset_ball hKc hK
  have hβ0 : β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hβ)
  have hβ1 : β ≠ 1 := ne_one_of_one_lt_norm hβ
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hq1 := tendstoUniformlyOn_geom_sum_range hR0 hR1 hKR
  have hq2 : TendstoUniformlyOn (fun n t ↦ ∑ j ∈ Finset.range n, (t / β) ^ j)
      (fun t ↦ (1 - t / β)⁻¹) Filter.atTop K := by
    have hq_img := tendstoUniformlyOn_geom_sum_range (K := (fun t ↦ t / β) '' K) hR0 hR1
      fun w hw ↦ by
        rcases hw with ⟨t, ht, rfl⟩
        rw [norm_div]
        exact (div_le_self (norm_nonneg t) hβ.le).trans (hKR t ht)
    rw [Metric.tendstoUniformlyOn_iff] at hq_img ⊢
    exact fun ε hε ↦ (hq_img ε hε).mono fun _ hn t ht ↦ hn (t / β) ⟨t, ht, rfl⟩
  have hcomb := tendstoUniformlyOn_const_mul (β - 1)⁻¹
    (hq1.sub (tendstoUniformlyOn_const_mul β⁻¹ hq2))
  refine (hcomb.congr (Eventually.of_forall fun n t _ ↦ ?_)).congr_right fun t ht ↦ ?_
  · dsimp only [Pi.sub_apply]
    rw [← sub_one_mul_eval_rPoly hβ0 n t, inv_mul_cancel_left₀ hβsub]
  · have htR : ‖t‖ < 1 := (hKR t ht).trans_lt hR1
    have ht1 : 1 - t ≠ 0 := fun h ↦ by
      have : (1 : ℝ) = ‖t‖ := by rw [← sub_eq_zero.mp h, norm_one]
      linarith
    have htβ : β - t ≠ 0 := fun h ↦ by
      have heq := sub_eq_zero.mp h; rw [heq] at hβ; linarith
    have htb : 1 - t / β ≠ 0 := fun h ↦ htβ ((div_eq_one_iff_eq hβ0).mp (sub_eq_zero.mp h).symm ▸
      sub_self β)
    dsimp only [Pi.sub_apply]
    field_simp [hβ0, hβsub, ht1, htβ, htb]
    ring

/-- `rPoly β n` converges locally uniformly on `Metric.ball 0 1` to `(1 - t)⁻¹ * (β - t)⁻¹`
whenever `1 < ‖β‖`. -/
theorem tendstoLocallyUniformlyOn_rPoly {β : ℂ} (hβ : 1 < ‖β‖) :
    TendstoLocallyUniformlyOn (fun n t ↦ (rPoly β n).eval t) (fun t ↦ (1 - t)⁻¹ * (β - t)⁻¹)
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK hKc ↦
    tendstoUniformlyOn_rPoly hβ hKc hK

/-- `charPolyBeta β n` converges uniformly on every compact `K ⊆ Metric.ball 0 1` to `limitP β`
whenever `1 < ‖β‖`. -/
theorem tendstoUniformlyOn_charPolyBeta {β : ℂ} (hβ : 1 < ‖β‖) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (charPolyBeta β n).eval t) (limitP β) Filter.atTop K := by
  have hdiff := (tendstoUniformlyOn_qPoly hKc hK).sub (tendstoUniformlyOn_rPoly hβ hKc hK)
  refine (hdiff.congr (Eventually.of_forall fun n t _ ↦ ?_)).congr_right fun t ht ↦ ?_
  · dsimp only [Pi.sub_apply]; rw [eval_charPolyBeta]
  · have ht1 : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK ht
    have hbt : β - t ≠ 0 := fun h ↦ by have heq := sub_eq_zero.mp h; rw [heq] at hβ; linarith
    dsimp only [Pi.sub_apply]
    rw [limitP_def]
    field_simp [hbt]
    ring

/-- `charPolyBeta β n` converges locally uniformly on `Metric.ball 0 1` to `limitP β` whenever
`1 < ‖β‖`. -/
theorem tendstoLocallyUniformlyOn_charPolyBeta {β : ℂ} (hβ : 1 < ‖β‖) :
    TendstoLocallyUniformlyOn (fun n t ↦ (charPolyBeta β n).eval t) (limitP β)
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK hKc ↦
    tendstoUniformlyOn_charPolyBeta hβ hKc hK

/-- Real-parameter corollary: `rPoly (β : ℂ) n` converges uniformly on every compact
`K ⊆ Metric.ball 0 1` for `1 < β`. -/
theorem tendstoUniformlyOn_rPoly_of_one_lt {β : ℝ} (hβ : 1 < β) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (rPoly (β : ℂ) n).eval t)
      (fun t ↦ (1 - t)⁻¹ * ((β : ℂ) - t)⁻¹) Filter.atTop K :=
  tendstoUniformlyOn_rPoly (one_lt_norm_ofReal hβ) hKc hK

/-- Real-parameter corollary: `rPoly (β : ℂ) n` converges locally uniformly on `Metric.ball 0 1`
for `1 < β`. -/
theorem tendstoLocallyUniformlyOn_rPoly_of_one_lt {β : ℝ} (hβ : 1 < β) :
    TendstoLocallyUniformlyOn (fun n t ↦ (rPoly (β : ℂ) n).eval t)
      (fun t ↦ (1 - t)⁻¹ * ((β : ℂ) - t)⁻¹) Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_rPoly (one_lt_norm_ofReal hβ)

/-- Real-parameter corollary: `charPolyBeta (β : ℂ) n` converges uniformly on every compact
`K ⊆ Metric.ball 0 1` to `limitP (β : ℂ)` for `1 < β`. -/
theorem tendstoUniformlyOn_charPolyBeta_of_one_lt {β : ℝ} (hβ : 1 < β) {K : Set ℂ}
    (hKc : IsCompact K) (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (charPolyBeta (β : ℂ) n).eval t) (limitP (β : ℂ))
      Filter.atTop K :=
  tendstoUniformlyOn_charPolyBeta (one_lt_norm_ofReal hβ) hKc hK

/-- Real-parameter corollary: `charPolyBeta (β : ℂ) n` converges locally uniformly on
`Metric.ball 0 1` to `limitP (β : ℂ)` for `1 < β`. -/
theorem tendstoLocallyUniformlyOn_charPolyBeta_of_one_lt {β : ℝ} (hβ : 1 < β) :
    TendstoLocallyUniformlyOn (fun n t ↦ (charPolyBeta (β : ℂ) n).eval t) (limitP (β : ℂ))
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_charPolyBeta (one_lt_norm_ofReal hβ)

/-- `tildeR β n` converges uniformly on every compact `K ⊆ Metric.ball 0 1` to
`(t / (1 - t)) * (β - 1)⁻¹` whenever `1 < ‖β‖`. -/
theorem tendstoUniformlyOn_tildeR {β : ℂ} (hβ : 1 < ‖β‖) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (tildeR β n).eval t)
      (fun t ↦ (t / (1 - t)) * (β - 1)⁻¹) Filter.atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_le_of_compact_subset_ball hKc hK
  have hβ0 : β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hβ)
  have hβ1 : β ≠ 1 := ne_one_of_one_lt_norm hβ
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hq1 : TendstoUniformlyOn (fun n t ↦ t * ∑ k ∈ Finset.range n, t ^ k)
      (fun t ↦ t * (1 - t)⁻¹) Filter.atTop K := by
    have hq_base := tendstoUniformlyOn_geom_sum_range hR0 hR1 hKR
    rw [Metric.tendstoUniformlyOn_iff] at hq_base ⊢
    intro ε hε
    have hR_pos : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
    filter_upwards [hq_base (ε / max 1 R) (div_pos hε hR_pos)] with n hn t ht
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have hdist : ‖(1 - t)⁻¹ - ∑ k ∈ Finset.range n, t ^ k‖ < ε / max 1 R := by
      simpa [dist_eq_norm] using hn t ht
    calc
      ‖t‖ * ‖(1 - t)⁻¹ - ∑ k ∈ Finset.range n, t ^ k‖
          ≤ max 1 R * ‖(1 - t)⁻¹ - ∑ k ∈ Finset.range n, t ^ k‖ :=
            mul_le_mul_of_nonneg_right ((hKR t ht).trans (le_max_right 1 R)) (norm_nonneg _)
      _ < max 1 R * (ε / max 1 R) := mul_lt_mul_of_pos_left hdist hR_pos
      _ = ε := mul_div_cancel₀ ε hR_pos.ne'
  let m : ℝ := max R ‖β⁻¹‖
  have hm0 : 0 ≤ m := le_trans hR0 (le_max_left R _)
  have hm1 : m < 1 := max_lt hR1 (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hβ)
  have htail : TendstoUniformlyOn
      (fun n t ↦ ∑ k ∈ Finset.range n, (β⁻¹) ^ (n - k) * t ^ (k + 1)) (fun _ ↦ 0)
      Filter.atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_nat_mul_pow_add_one_nhds_zero hm0 hm1).eventually
      (gt_mem_nhds hε)] with n hn t ht
    rw [dist_zero_left]
    refine ((norm_sum_le _ _).trans ?_).trans_lt hn
    calc
      ∑ k ∈ Finset.range n, ‖(β⁻¹) ^ (n - k) * t ^ (k + 1)‖
          ≤ ∑ _k ∈ Finset.range n, m ^ (n + 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [norm_mul, norm_pow, norm_pow]
            refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right R ‖β⁻¹‖) _)
              (pow_le_pow_left₀ (norm_nonneg _) ((hKR t ht).trans (le_max_left R ‖β⁻¹‖)) _)
              (by positivity) (by positivity)).trans_eq ?_
            rw [← pow_add, show (n - k) + (k + 1) = n + 1 by omega]
      _ = (n : ℝ) * m ^ (n + 1) := by simp
  have hcomb := tendstoUniformlyOn_const_mul (β - 1)⁻¹ (hq1.sub htail)
  refine (hcomb.congr (Eventually.of_forall fun n t _ ↦ ?_)).congr_right fun t _ ↦ ?_
  · dsimp only [Pi.sub_apply]
    rw [← sub_one_mul_eval_tildeR hβ0 n t, inv_mul_cancel_left₀ hβsub]
  · dsimp only [Pi.sub_apply]
    rw [sub_zero, div_eq_mul_inv, mul_comm (β - 1)⁻¹ _]

/-- `tildeR β n` converges locally uniformly on `Metric.ball 0 1` to
`(t / (1 - t)) * (β - 1)⁻¹` whenever `1 < ‖β‖`. -/
theorem tendstoLocallyUniformlyOn_tildeR {β : ℂ} (hβ : 1 < ‖β‖) :
    TendstoLocallyUniformlyOn (fun n t ↦ (tildeR β n).eval t)
      (fun t ↦ (t / (1 - t)) * (β - 1)⁻¹) Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK hKc ↦
    tendstoUniformlyOn_tildeR hβ hKc hK

/-- `tildeP β n` converges uniformly on every compact `K ⊆ Metric.ball 0 1` to `limitTildeP β`
whenever `1 < ‖β‖`. -/
theorem tendstoUniformlyOn_tildeP {β : ℂ} (hβ : 1 < ‖β‖) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (tildeP β n).eval t) (limitTildeP β) Filter.atTop K := by
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_one_lt_norm hβ)
  have hq : TendstoUniformlyOn (fun n t ↦ (tildeQ n).eval t) (fun t ↦ (1 - t)⁻¹)
      Filter.atTop K := by simpa [eval_tildeQ] using tendstoUniformlyOn_qPoly hKc hK
  have hdiff := hq.sub (tendstoUniformlyOn_tildeR hβ hKc hK)
  refine (hdiff.congr (Eventually.of_forall fun n t _ ↦ ?_)).congr_right fun t ht ↦ ?_
  · dsimp only [Pi.sub_apply]; rw [eval_tildeP]
  · have ht1 : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK ht
    have h1t : 1 - t ≠ 0 := fun h ↦ by
      have : (1 : ℝ) = ‖t‖ := by rw [← sub_eq_zero.mp h, norm_one]
      linarith
    dsimp only [Pi.sub_apply]
    rw [limitTildeP_def]
    field_simp [hβsub, h1t]

/-- `tildeP β n` converges locally uniformly on `Metric.ball 0 1` to `limitTildeP β` whenever
`1 < ‖β‖`. -/
theorem tendstoLocallyUniformlyOn_tildeP {β : ℂ} (hβ : 1 < ‖β‖) :
    TendstoLocallyUniformlyOn (fun n t ↦ (tildeP β n).eval t) (limitTildeP β)
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK hKc ↦
    tendstoUniformlyOn_tildeP hβ hKc hK

/-- Real-parameter corollary: `tildeR (β : ℂ) n` converges uniformly on every compact
`K ⊆ Metric.ball 0 1` for `1 < β`. -/
theorem tendstoUniformlyOn_tildeR_of_one_lt {β : ℝ} (hβ : 1 < β) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (tildeR (β : ℂ) n).eval t)
      (fun t ↦ (t / (1 - t)) * ((β : ℂ) - 1)⁻¹) Filter.atTop K :=
  tendstoUniformlyOn_tildeR (one_lt_norm_ofReal hβ) hKc hK

/-- Real-parameter corollary: `tildeR (β : ℂ) n` converges locally uniformly on `Metric.ball 0 1`
for `1 < β`. -/
theorem tendstoLocallyUniformlyOn_tildeR_of_one_lt {β : ℝ} (hβ : 1 < β) :
    TendstoLocallyUniformlyOn (fun n t ↦ (tildeR (β : ℂ) n).eval t)
      (fun t ↦ (t / (1 - t)) * ((β : ℂ) - 1)⁻¹) Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_tildeR (one_lt_norm_ofReal hβ)

/-- Real-parameter corollary: `tildeP (β : ℂ) n` converges uniformly on every compact
`K ⊆ Metric.ball 0 1` to `limitTildeP (β : ℂ)` for `1 < β`. -/
theorem tendstoUniformlyOn_tildeP_of_one_lt {β : ℝ} (hβ : 1 < β) {K : Set ℂ} (hKc : IsCompact K)
    (hK : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n t ↦ (tildeP (β : ℂ) n).eval t) (limitTildeP (β : ℂ))
      Filter.atTop K :=
  tendstoUniformlyOn_tildeP (one_lt_norm_ofReal hβ) hKc hK

/-- Real-parameter corollary: `tildeP (β : ℂ) n` converges locally uniformly on
`Metric.ball 0 1` to `limitTildeP (β : ℂ)` for `1 < β`. -/
theorem tendstoLocallyUniformlyOn_tildeP_of_one_lt {β : ℝ} (hβ : 1 < β) :
    TendstoLocallyUniformlyOn (fun n t ↦ (tildeP (β : ℂ) n).eval t) (limitTildeP (β : ℂ))
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_tildeP (one_lt_norm_ofReal hβ)

/-- The limit function `limitP β` is holomorphic on `Metric.ball 0 1` for `1 < ‖β‖`. -/
theorem differentiableOn_limitP {β : ℂ} (hβ : 1 < ‖β‖) :
    DifferentiableOn ℂ (limitP β) (Metric.ball 0 1) :=
  (tendstoLocallyUniformlyOn_charPolyBeta hβ).differentiableOn
    (Eventually.of_forall fun n ↦ (charPolyBeta β n).differentiable.differentiableOn) isOpen_ball

/-- The limit function `limitTildeP β` is holomorphic on `Metric.ball 0 1` for `1 < ‖β‖`. -/
theorem differentiableOn_limitTildeP {β : ℂ} (hβ : 1 < ‖β‖) :
    DifferentiableOn ℂ (limitTildeP β) (Metric.ball 0 1) :=
  (tendstoLocallyUniformlyOn_tildeP hβ).differentiableOn
    (Eventually.of_forall fun n ↦ (tildeP β n).differentiable.differentiableOn) isOpen_ball

end PowerSeriesLimits

/-! ### 2. Hurwitz's Theorem -/

section HurwitzTheorem

/-- **Hurwitz's theorem (counting and localization form)**: if holomorphic functions `f n` on an
open connected set `A` converge uniformly on every compact subset of `A` to a holomorphic function
`g` that is not identically zero on `A`, and `g z₀ = 0` at `z₀ ∈ A` of order
`m := analyticOrderNatAt g z₀`, then there exists `r₀ > 0` with `closedBall z₀ r₀ ⊆ A` such that
for every `ε ∈ Set.Ioc 0 r₀`, eventually `f n` has exactly `m` zeros (counted with multiplicity)
in `ball z₀ ε`, and every zero of `f n` in `ball z₀ r₀` lies in `ball z₀ ε`. -/
theorem hurwitz_zero_count_and_tendsto {A : Set ℂ} (hA_open : IsOpen A)
    (hA_conn : IsPreconnected A) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) A) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g A)
    (hconv : ∀ K : Set ℂ, IsCompact K → K ⊆ A → TendstoUniformlyOn f g Filter.atTop K)
    (hnc : ¬ ∀ z ∈ A, g z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ A) (hgz₀ : g z₀ = 0) :
    ∃ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ A ∧
      ∀ ε ∈ Set.Ioc 0 r₀, ∀ᶠ n in Filter.atTop,
        (∑ᶠ z ∈ Metric.ball z₀ ε, analyticOrderNatAt (f n) z) =
          analyticOrderNatAt g z₀ ∧
        ∀ z ∈ Metric.ball z₀ r₀, f n z = 0 → z ∈ Metric.ball z₀ ε := by
  classical
  have hgA : AnalyticOnNhd ℂ g A := hg.analyticOnNhd hA_open
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 :=
    not_frequently.mp fun h ↦ hnc fun z hz ↦
      hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hA_conn hz₀ h hz
  obtain ⟨r₀, hr₀, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hA_open.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
  have hr₀_sub : Metric.closedBall z₀ r₀ ⊆ A := fun z hz ↦ (hzf hz).1
  have hr₀_ne : ∀ z ∈ Metric.closedBall z₀ r₀, z ≠ z₀ → g z ≠ 0 :=
    fun z hz hne ↦ (hzf hz).2 hne
  have hcount : ∀ ε ∈ Set.Ioc 0 r₀,
      ∀ᶠ n in Filter.atTop,
        (∑ᶠ z ∈ Metric.ball z₀ ε, analyticOrderNatAt (f n) z) = analyticOrderNatAt g z₀ := by
    intro ε ⟨hε0, hεr₀⟩
    have hsub : Metric.closedBall z₀ ε ⊆ A :=
      (Metric.closedBall_subset_closedBall hεr₀).trans hr₀_sub
    have hsph_ne : ∀ z ∈ Metric.sphere z₀ ε, g z ≠ 0 := fun z hz ↦
      hr₀_ne z (Metric.closedBall_subset_closedBall hεr₀ (Metric.sphere_subset_closedBall hz))
        (ne_of_mem_sphere hz hε0.ne')
    have hg_ball : AnalyticOnNhd ℂ g (Metric.closedBall z₀ ε) := hgA.mono hsub
    have hf_ball : ∀ᶠ n in Filter.atTop, AnalyticOnNhd ℂ (f n) (Metric.closedBall z₀ ε) :=
      Eventually.of_forall fun n ↦ ((hf n).analyticOnNhd hA_open).mono hsub
    have hconvS : TendstoUniformlyOn f g Filter.atTop (Metric.sphere z₀ ε) :=
      hconv (Metric.sphere z₀ ε) (isCompact_sphere z₀ ε)
        (Metric.sphere_subset_closedBall.trans hsub)
    have h_eq := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg_ball hf_ball hconvS hsph_ne
    have hpt : z₀ + (ε : ℂ) ∈ Metric.closedBall z₀ ε := by
      simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hε0]
    have hpt_ne : g (z₀ + (ε : ℂ)) ≠ 0 :=
      hsph_ne (z₀ + (ε : ℂ)) (by simp [abs_of_pos hε0])
    obtain ⟨S, hS_iff, hS_sum⟩ :=
      hg_ball.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hpt hpt_ne
    have hS_eq : S = {z₀} := by
      ext z
      rw [hS_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hzb, hgz⟩ ↦ ?_, ?_⟩
      · by_contra hzne
        exact hr₀_ne z (Metric.closedBall_subset_closedBall hεr₀
          (Metric.ball_subset_closedBall hzb)) hzne hgz
      · rintro rfl
        exact ⟨Metric.mem_ball_self hε0, hgz₀⟩
    rw [hS_eq, Finset.sum_singleton] at hS_sum
    filter_upwards [h_eq] with n hn
    exact hn.trans hS_sum
  refine ⟨r₀, hr₀, hr₀_sub, fun ε hε ↦ ?_⟩
  have hε_cnt := hcount ε hε
  have hr₀_cnt := hcount r₀ ⟨hr₀, le_rfl⟩
  have hsph_r₀_ne : ∀ z ∈ Metric.sphere z₀ r₀, g z ≠ 0 := fun z hz ↦
    hr₀_ne z (Metric.sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr₀.ne')
  obtain ⟨δ, hδ_pos, hδ_le⟩ := TauCeti.exists_pos_le_norm_of_mem_sphere
    ((hg.continuousOn).mono (Metric.sphere_subset_closedBall.trans hr₀_sub)) hsph_r₀_ne
  have hconv_sph := hconv (Metric.sphere z₀ r₀) (isCompact_sphere z₀ r₀)
    (Metric.sphere_subset_closedBall.trans hr₀_sub)
  have hfn_pt : ∀ᶠ n in Filter.atTop, f n (z₀ + (r₀ : ℂ)) ≠ 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv_sph δ hδ_pos] with n hn
    have hmem : z₀ + (r₀ : ℂ) ∈ Metric.sphere z₀ r₀ := by simp [abs_of_pos hr₀]
    have hdiff := hn (z₀ + (r₀ : ℂ)) hmem
    rw [dist_eq_norm] at hdiff
    have hge := hδ_le (z₀ + (r₀ : ℂ)) hmem
    intro h0
    rw [h0, sub_zero] at hdiff
    linarith
  filter_upwards [hε_cnt, hr₀_cnt, hfn_pt] with n hεn hr₀n hpt_ne
  refine ⟨hεn, fun z hz hfz ↦ ?_⟩
  have hfn_cb : AnalyticOnNhd ℂ (f n) (Metric.closedBall z₀ r₀) :=
    ((hf n).analyticOnNhd hA_open).mono hr₀_sub
  have hpt_cb : z₀ + (r₀ : ℂ) ∈ Metric.closedBall z₀ r₀ := by
    simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr₀]
  obtain ⟨Sr, hSr_iff, hSr_sum⟩ :=
    hfn_cb.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hpt_cb hpt_ne
  have hε_le_r₀ : ε ≤ r₀ := hε.2
  have h_sum_ε : (∑ w ∈ Sr.filter (· ∈ Metric.ball z₀ ε), analyticOrderNatAt (f n) w) =
      ∑ᶠ w ∈ Metric.ball z₀ ε, analyticOrderNatAt (f n) w := by
    symm
    refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨(hSr_iff w).mpr ⟨Metric.ball_subset_ball hε_le_r₀ hw.1,
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw.2)⟩, hw.1⟩
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter] at hw
      exact hw.2
  have hdiff_zero :
      (∑ w ∈ Sr \ Sr.filter (· ∈ Metric.ball z₀ ε), analyticOrderNatAt (f n) w) = 0 := by
    have hsplit_sr := Finset.sum_sdiff (Finset.filter_subset (· ∈ Metric.ball z₀ ε) Sr)
      (f := fun w ↦ analyticOrderNatAt (f n) w)
    rw [h_sum_ε, hεn, ← hSr_sum, hr₀n] at hsplit_sr
    omega
  have hz_mem : z ∈ Sr := (hSr_iff z).mpr ⟨hz, hfz⟩
  by_contra hz_not
  have hz_sdiff : z ∈ Sr \ Sr.filter (· ∈ Metric.ball z₀ ε) :=
    Finset.mem_sdiff.mpr ⟨hz_mem, fun h ↦ hz_not (Finset.mem_filter.mp h).2⟩
  have hpos_ord : 0 < analyticOrderNatAt (f n) z := by
    have h_ana : AnalyticAt ℂ (f n) z := hfn_cb z (Metric.ball_subset_closedBall hz)
    have h_ntop : analyticOrderAt (f n) z ≠ ⊤ :=
      hfn_cb.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r₀).isPreconnected
        hpt_cb (Metric.ball_subset_closedBall hz)
        (by simp [(hfn_cb _ hpt_cb).analyticOrderAt_eq_zero.mpr hpt_ne])
    have h_ne0 : analyticOrderAt (f n) z ≠ 0 := by rw [h_ana.analyticOrderAt_ne_zero]; exact hfz
    by_contra h0
    have h0' : analyticOrderNatAt (f n) z = 0 := by omega
    have hcoe : ((analyticOrderNatAt (f n) z : ℕ) : ℕ∞) = analyticOrderAt (f n) z :=
      ENat.natCast_toNat h_ntop
    rw [h0', Nat.cast_zero] at hcoe
    exact h_ne0 hcoe.symm
  have hle_sum := Finset.single_le_sum (f := fun w ↦ analyticOrderNatAt (f n) w)
    (fun _ _ ↦ Nat.zero_le _) hz_sdiff
  omega

/-- If `f n` converges uniformly on a compact set `K` to a continuous zero-free function `g` on
`K`, then eventually `f n` has no zeros on `K`. -/
theorem hurwitz_eventually_ne_zero_of_compact {K : Set ℂ} (hKc : IsCompact K)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g K)
    (hconv : TendstoUniformlyOn f g Filter.atTop K) (hne : ∀ z ∈ K, g z ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∀ z ∈ K, f n z ≠ 0 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨w, hwK, hw_min⟩ := hKc.exists_isMinOn hKne hg.norm
    have hδ : 0 < ‖g w‖ := norm_pos_iff.mpr (hne w hwK)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ‖g w‖ hδ] with n hn z hz
    have hdiff := hn z hz
    rw [dist_eq_norm] at hdiff
    have hmin : ‖g w‖ ≤ ‖g z‖ := hw_min hz
    intro h0
    rw [h0, sub_zero] at hdiff
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact Eventually.of_forall fun _ _ h ↦ False.elim h

/-- Simple-zero specialization of Hurwitz's theorem: when `analyticOrderNatAt g z₀ = 1`,
eventually `f n` has a unique zero `z` in `Metric.ball z₀ r₀`, it has order `1`, and it
approaches `z₀`. -/
theorem hurwitz_simple_zero_eventually_unique {A : Set ℂ} (hA_open : IsOpen A)
    (hA_conn : IsPreconnected A) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) A) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g A)
    (hconv : ∀ K : Set ℂ, IsCompact K → K ⊆ A → TendstoUniformlyOn f g Filter.atTop K)
    (hnc : ¬ ∀ z ∈ A, g z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ A) (hgz₀ : g z₀ = 0)
    (hm : analyticOrderNatAt g z₀ = 1) :
    ∃ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ A ∧
      (∀ᶠ n in Filter.atTop,
        ∃! z, z ∈ Metric.ball z₀ r₀ ∧ f n z = 0) ∧
      (∀ ε ∈ Set.Ioc 0 r₀, ∀ᶠ n in Filter.atTop,
        ∃! z, z ∈ Metric.ball z₀ r₀ ∧ f n z = 0 ∧ z ∈ Metric.ball z₀ ε ∧
          analyticOrderNatAt (f n) z = 1) := by
  obtain ⟨r₀, hr₀, hr₀_sub, hmain⟩ :=
    hurwitz_zero_count_and_tendsto hA_open hA_conn hf hg hconv hnc hz₀ hgz₀
  have huniq : ∀ ε ∈ Set.Ioc 0 r₀, ∀ᶠ n in Filter.atTop,
      ∃ z ∈ Metric.ball z₀ ε, f n z = 0 ∧ analyticOrderNatAt (f n) z = 1 ∧
        ∀ w ∈ Metric.ball z₀ r₀, f n w = 0 → w = z := by
    intro ε hε
    filter_upwards [hmain ε hε] with n ⟨hsum, hloc⟩
    have hne0 : (∑ᶠ z ∈ Metric.ball z₀ ε, analyticOrderNatAt (f n) z) ≠ 0 := by
      rw [hsum, hm]; exact one_ne_zero
    have hex : ∃ z, z ∈ Metric.ball z₀ ε ∧ analyticOrderNatAt (f n) z ≠ 0 := by
      by_contra! hall
      exact hne0 (finsum_mem_eq_zero_of_forall_eq_zero hall)
    obtain ⟨z, hz_ball, hz_ord⟩ := hex
    have hfn_cb : AnalyticOnNhd ℂ (f n) (Metric.closedBall z₀ r₀) :=
      ((hf n).analyticOnNhd hA_open).mono hr₀_sub
    have hfn_cbε : AnalyticOnNhd ℂ (f n) (Metric.closedBall z₀ ε) :=
      hfn_cb.mono (Metric.closedBall_subset_closedBall hε.2)
    have hz_ntop : analyticOrderAt (f n) z ≠ ⊤ := fun htop ↦ by
      simp [analyticOrderNatAt, htop] at hz_ord
    have hz_f0 : f n z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hz_ord
    have hz_ord1 : analyticOrderNatAt (f n) z = 1 := by
      have hle := hfn_cbε.meromorphicOn.analyticOrderNatAt_le_finsum_ball hz_ball
      rw [hsum, hm] at hle
      omega
    have hex_ne : ∃ a ∈ Metric.closedBall z₀ ε, f n a ≠ 0 := by
      by_contra! hall
      apply hz_ntop
      rw [analyticOrderAt_eq_top]
      exact Eventually.mono (Metric.isOpen_ball.mem_nhds hz_ball) fun a ha ↦
        hall a (Metric.ball_subset_closedBall ha)
    obtain ⟨a, ha_cbε, hfa_ne⟩ := hex_ne
    obtain ⟨S, hS_iff, hS_sum⟩ :=
      hfn_cbε.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cbε hfa_ne
    refine ⟨z, hz_ball, hz_f0, hz_ord1, fun w hw_r₀ hfw0 ↦ ?_⟩
    by_contra hwz
    have hw_ball : w ∈ Metric.ball z₀ ε := hloc w hw_r₀ hfw0
    have ha_cbr : a ∈ Metric.closedBall z₀ r₀ := Metric.closedBall_subset_closedBall hε.2 ha_cbε
    have hw_ntop : analyticOrderAt (f n) w ≠ ⊤ :=
      hfn_cb.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r₀).isPreconnected
        ha_cbr (Metric.ball_subset_closedBall hw_r₀)
        (by simp [(hfn_cb _ ha_cbr).analyticOrderAt_eq_zero.2 hfa_ne])
    have hw_ne0 : analyticOrderAt (f n) w ≠ 0 := by
      rw [(hfn_cb w (Metric.ball_subset_closedBall hw_r₀)).analyticOrderAt_ne_zero]
      exact hfw0
    have hw_pos : 1 ≤ analyticOrderNatAt (f n) w := by
      by_contra h0
      have h0' : analyticOrderNatAt (f n) w = 0 := by omega
      have hcoe : ((analyticOrderNatAt (f n) w : ℕ) : ℕ∞) = analyticOrderAt (f n) w :=
        ENat.natCast_toNat hw_ntop
      rw [h0', Nat.cast_zero] at hcoe
      exact hw_ne0 hcoe.symm
    have hsub : {z, w} ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨(hS_iff z).mpr ⟨hz_ball, hz_f0⟩,
        Finset.singleton_subset_iff.mpr ((hS_iff w).mpr ⟨hw_ball, hfw0⟩)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun u ↦ analyticOrderNatAt (f n) u) hsub fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair (Ne.symm hwz), hz_ord1, ← hS_sum, hsum, hm] at hle
    omega
  refine ⟨r₀, hr₀, hr₀_sub, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [huniq r₀ ⟨hr₀, le_rfl⟩] with n ⟨z, hz_ball, hz_f0, _, hw_uniq⟩
    exact ⟨z, ⟨hz_ball, hz_f0⟩, fun w hw ↦ hw_uniq w hw.1 hw.2⟩
  · filter_upwards [huniq ε hε] with n ⟨z, hz_ball, hz_f0, hz_ord1, hw_uniq⟩
    exact ⟨z, ⟨Metric.ball_subset_ball hε.2 hz_ball, hz_f0, hz_ball, hz_ord1⟩,
      fun w hw ↦ hw_uniq w hw.1 hw.2.1⟩

end HurwitzTheorem

end Papers.arxiv_2311_12568
