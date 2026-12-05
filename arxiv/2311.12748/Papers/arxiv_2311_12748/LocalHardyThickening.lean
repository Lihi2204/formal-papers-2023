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

public import Papers.arxiv_2311_12748.LocalHardyLevel

/-!
# Local Fractional Hardy Inequality for Functions Vanishing on a Thickening

Intermediate step of Theorem 4.2 of *Characterization of the upper Assouad codimension*: the
local fractional Hardy inequality on $B(z, 8r) \setminus F$ for Lipschitz functions vanishing
on a $\tau$-neighborhood of $F = \mathrm{truncationSet}(E, z, r)$, with constant independent of
$z$, $r$, $v$, and $\tau$.

## Main declarations

- `Papers.arxiv_2311_12748.local_fractional_hardy_thickening_vanish`: Local fractional Hardy
  inequality for Lipschitz functions vanishing on a $\tau$-thickening of $F$ (Theorem 4.2).

## Source correspondence

- Theorem 4.2 (`\label{p.maz'ya_local}`, thickening-vanishing case):
  `local_fractional_hardy_thickening_vanish`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section LocalHardyThickening

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma thickening_geom_tail_ne_top {p : ℝ} (hp0 : 0 < p) (K_max : ℤ) :
    (∑' k : ℤ, if k ≤ K_max then ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) else 0) ≠ ⊤ := by
  let f : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ K_max then ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) else 0
  have hreidx : (∑' k : ℤ, f k) =
      ∑' n : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (((K_max + 3 : ℤ) : ℝ) * p) * ((2 : ℝ) ^ (-p)) ^ n) := by
    have heq :
        (fun n : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((K_max + 3 : ℤ) : ℝ) * p) * ((2 : ℝ) ^ (-p)) ^ n)) =
        fun n : ℕ ↦ f (K_max - (n : ℤ)) := by
      ext n
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : K_max - (n : ℤ) ≤ K_max) h]
      congr 2
      have hexp : (((K_max - (n : ℤ) : ℤ) : ℝ) + 3) * p =
          ((K_max + 3 : ℤ) : ℝ) * p + (-p * (n : ℝ)) := by
        push_cast; ring
      rw [hexp, Real.rpow_add zero_lt_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [heq]
    let e : ℕ ≃ {k : ℤ // k ≤ K_max} :=
      { toFun := fun n ↦ ⟨K_max - (n : ℤ), by omega⟩
        invFun := fun k ↦ (K_max - k.1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ by ext; have := k.2; simp; omega }
    have hsupp : (∑' k : ℤ, f k) = ∑' k : {k : ℤ // k ≤ K_max}, f k.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ≤ K_max}) fun k hk ↦ ?_).symm
      rw [Function.mem_support] at hk
      by_contra hnot
      exact hk (ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot)
    rw [hsupp, ← Equiv.tsum_eq e (fun k : {k : ℤ // k ≤ K_max} ↦ f k.1)]
    rfl
  rw [hreidx]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg zero_le_two _
  have hq1 : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0)
  have hsumm :
      Summable fun n : ℕ ↦
        (2 : ℝ) ^ (((K_max + 3 : ℤ) : ℝ) * p) * ((2 : ℝ) ^ (-p)) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
  exact ENNReal.ofReal_ne_top

private lemma thickening_dyadic_cap {μ : Measure X} {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p)
    {F B_8r : Set X} (hB8F_meas : MeasurableSet (B_8r \ F))
    {v : X → ℝ} (hv_cont : Continuous v) :
    let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
      ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    ∫⁻ x in B_8r \ F, H_op v x ∂μ ≤
      ∑' k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
          ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ := by
  intro H_op
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_pt : ∀ x ∈ B_8r \ F,
      H_op v x ≤
        ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * H_op (mazyaTrunc v (k + 1)) x := by
    intro x _
    by_cases hvx : v x = 0
    · simp [H_op, hvx, Real.zero_rpow hp0.ne']
    · have habs : 0 < |v x| := abs_pos.mpr hvx
      let t : ℝ := Real.log |v x| / Real.log 2
      let k : ℤ := Int.ceil t - 3
      have hk_lt : ((k + 2 : ℤ) : ℝ) < t := by
        have h1 : (Int.ceil t : ℝ) - 1 < t := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t)
        have hcast : ((k + 2 : ℤ) : ℝ) = (Int.ceil t : ℝ) - 1 := by
          dsimp [k]; push_cast; ring
        rwa [hcast]
      have hk_le : t ≤ ((k + 3 : ℤ) : ℝ) := by
        have h1 : t ≤ (Int.ceil t : ℝ) := Int.le_ceil t
        have hcast : ((k + 3 : ℤ) : ℝ) = (Int.ceil t : ℝ) := by
          dsimp [k]; push_cast; ring
        rwa [hcast]
      have h_gt_k2 : (2 : ℝ) ^ ((k + 1) + 1) ≤ |v x| := by
        have h1 : ((k + 2 : ℤ) : ℝ) * Real.log 2 < Real.log |v x| := (lt_div_iff₀ hlog2).mp hk_lt
        have h2 : (2 : ℝ) ^ (k + 2) < |v x| := by
          calc (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ ((k + 2 : ℤ) : ℝ) :=
                (Real.rpow_intCast 2 (k + 2)).symm
            _ = Real.exp (((k + 2 : ℤ) : ℝ) * Real.log 2) := by
              rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
            _ < Real.exp (Real.log |v x|) := Real.exp_lt_exp.mpr h1
            _ = |v x| := Real.exp_log habs
        have h3 : (k + 1) + 1 = k + 2 := by ring
        rw [h3]; exact h2.le
      have h_le_k3 : |v x| ≤ (2 : ℝ) ^ (k + 3) := by
        have h1 : Real.log |v x| ≤ ((k + 3 : ℤ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hk_le
        calc |v x| = Real.exp (Real.log |v x|) := (Real.exp_log habs).symm
          _ ≤ Real.exp (((k + 3 : ℤ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
          _ = (2 : ℝ) ^ ((k + 3 : ℤ) : ℝ) := by
            rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
          _ = (2 : ℝ) ^ (k + 3) := Real.rpow_intCast 2 (k + 3)
      have hvk1 : mazyaTrunc v (k + 1) x = 1 := mazyaTrunc_eq_one_of_le h_gt_k2
      have hterm_le :
          H_op v x ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * H_op (mazyaTrunc v (k + 1)) x := by
        dsimp [H_op]
        rw [hvk1, abs_one, Real.one_rpow, ENNReal.ofReal_one, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, mul_one,
          mul_comm (ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)))]
        refine mul_le_mul_right ?_ (ENNReal.ofReal (Metric.infDist x F ^ (s * p)))⁻¹
        apply ENNReal.ofReal_le_ofReal
        have hpow : |v x| ^ p ≤ ((2 : ℝ) ^ (k + 3)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h_le_k3 hp0.le
        have heq : ((2 : ℝ) ^ (k + 3)) ^ p = (2 : ℝ) ^ (((k : ℝ) + 3) * p) := by
          rw [← Real.rpow_intCast 2 (k + 3), ← Real.rpow_mul zero_le_two]
          push_cast; rfl
        rwa [heq] at hpow
      exact hterm_le.trans (le_tsum (f := fun k : ℤ ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * H_op (mazyaTrunc v (k + 1)) x) k)
  have hH_meas : ∀ w : X → ℝ, Measurable w → Measurable (H_op w) := fun w hw ↦ by
    have hnum : Measurable fun x : X ↦ ENNReal.ofReal (|w x| ^ p) := by
      have heq : (fun x : X ↦ ENNReal.ofReal (|w x| ^ p)) =
          fun x : X ↦ (ENNReal.ofReal |w x|) ^ p :=
        funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
        (ENNReal.measurable_ofReal.comp hw.norm)
    have hden : Measurable fun x : X ↦ ENNReal.ofReal (Metric.infDist x F ^ (s * p)) := by
      have heq : (fun x : X ↦ ENNReal.ofReal (Metric.infDist x F ^ (s * p))) =
          fun x : X ↦ (ENNReal.ofReal (Metric.infDist x F)) ^ (s * p) :=
        funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg Metric.infDist_nonneg hsp0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := s * p)).measurable.comp
        (ENNReal.measurable_ofReal.comp (Metric.continuous_infDist_pt F).measurable)
    exact hnum.div hden
  have hvk_meas : ∀ k : ℤ, Measurable (mazyaTrunc v (k + 1)) := fun k ↦
    measurable_const.max
      (measurable_const.min ((hv_cont.measurable.norm.div_const _).sub measurable_const))
  calc ∫⁻ x in B_8r \ F, H_op v x ∂μ
    _ ≤ ∫⁻ x in B_8r \ F,
          ∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * H_op (mazyaTrunc v (k + 1)) x ∂μ :=
      setLIntegral_mono' hB8F_meas h_pt
    _ = ∑' k : ℤ,
          ∫⁻ x in B_8r \ F,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * H_op (mazyaTrunc v (k + 1)) x ∂μ :=
      lintegral_tsum fun k ↦
        (measurable_const.mul (hH_meas _ (hvk_meas k))).aemeasurable
    _ = ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
            ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ :=
      tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

omit [OpensMeasurableSpace X] in
private lemma thickening_sum_ne_top {μ : Measure X}
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    {s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p) {F : Set X} {z : X} (hzF : z ∈ F)
    {r : ℝ} (hr : 0 < r) (hB8F_meas : MeasurableSet (Metric.ball z (8 * r) \ F))
    {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) {τ : ℝ} (hτ : 0 < τ)
    (hv_thick : ∀ x ∈ Metric.thickening τ F, v x = 0) :
    let B_8r : Set X := Metric.ball z (8 * r)
    let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
      ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
        ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ) ≠ ⊤ := by
  intro B_8r H_op
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hvz : v z = 0 := hv_thick z (Metric.mem_thickening_iff.mpr ⟨z, hzF, by simpa using hτ⟩)
  let M_v : ℝ := (L : ℝ) * (8 * r) + 1
  have hMv_pos : 0 < M_v := by dsimp [M_v]; positivity
  let K_max : ℤ := Int.ceil (Real.log M_v / Real.log 2)
  have hMv_le : M_v ≤ (2 : ℝ) ^ K_max := by
    have h1 : Real.log M_v ≤ (K_max : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp (Int.le_ceil _)
    calc M_v = Real.exp (Real.log M_v) := (Real.exp_log hMv_pos).symm
      _ ≤ Real.exp ((K_max : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ (K_max : ℝ) := by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      _ = (2 : ℝ) ^ K_max := Real.rpow_intCast 2 K_max
  have h_term_zero_hi : ∀ k : ℤ, K_max ≤ k →
      ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ = 0 := by
    intro k hk
    refine setLIntegral_eq_zero hB8F_meas fun x hx ↦ ?_
    have hvx_le : |v x| ≤ (2 : ℝ) ^ (k + 1) := by
      have hdist : dist x z ≤ 8 * r := (Metric.mem_ball.mp hx.1).le
      have hlip : |v x| ≤ (L : ℝ) * (8 * r) := by
        have h1 : dist (v x) (v z) ≤ (L : ℝ) * dist x z := hv.dist_le_mul x z
        rw [hvz, Real.dist_eq, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
      have hpow : (2 : ℝ) ^ K_max ≤ (2 : ℝ) ^ (k + 1) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      dsimp [M_v] at hMv_le
      linarith
    have hvk0 : mazyaTrunc v (k + 1) x = 0 := mazyaTrunc_eq_zero_of_le hvx_le
    simp [H_op, hvk0, Real.zero_rpow hp0.ne']
  let M_0 : ℝ≥0∞ := ENNReal.ofReal (τ ^ (-(s * p))) * μ B_8r
  have hM0_ne_top : M_0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hball_fin z (by positivity : 0 < 8 * r)).ne
  have h_term_unif : ∀ k : ℤ,
      ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ ≤ M_0 := by
    intro k
    calc ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ
      _ ≤ ∫⁻ _ in B_8r \ F, ENNReal.ofReal (τ ^ (-(s * p))) ∂μ := by
        refine setLIntegral_mono' hB8F_meas fun x _ ↦ ?_
        by_cases hx_th : x ∈ Metric.thickening τ F
        · have hvx0 : v x = 0 := hv_thick x hx_th
          have hvk0 : mazyaTrunc v (k + 1) x = 0 :=
            mazyaTrunc_eq_zero_of_le
              (by simp [hvx0, (zpow_pos (zero_lt_two (α := ℝ)) (k + 1)).le])
          simp [H_op, hvk0, Real.zero_rpow hp0.ne']
        · have hτ_le : τ ≤ Metric.infDist x F := by
            by_contra! hlt
            exact hx_th (Metric.mem_thickening_iff.mpr ((Metric.infDist_lt_iff ⟨z, hzF⟩).mp hlt))
          have hden_le :
              ENNReal.ofReal (τ ^ (s * p)) ≤ ENNReal.ofReal (Metric.infDist x F ^ (s * p)) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hτ.le hτ_le hsp0.le)
          have hnum_le : ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have habs1 : |mazyaTrunc v (k + 1) x| ≤ 1 := abs_le.mpr
              ⟨by linarith [mazyaTrunc_nonneg v (k + 1) x], mazyaTrunc_le_one v (k + 1) x⟩
            exact (Real.rpow_le_rpow (abs_nonneg _) habs1 hp0.le).trans_eq (Real.one_rpow p)
          dsimp [H_op]
          calc ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) /
                ENNReal.ofReal (Metric.infDist x F ^ (s * p))
            _ ≤ 1 / ENNReal.ofReal (τ ^ (s * p)) := ENNReal.div_le_div hnum_le hden_le
            _ = ENNReal.ofReal (τ ^ (-(s * p))) := by
              rw [one_div, Real.rpow_neg hτ.le,
                ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hτ _)]
      _ = ENNReal.ofReal (τ ^ (-(s * p))) * μ (B_8r \ F) := setLIntegral_const _ _
      _ ≤ M_0 := mul_le_mul_right (measure_mono sdiff_subset) _
  have hS_le :
      (∑' k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
          ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ) ≤
        M_0 * ∑' k : ℤ,
          if k ≤ K_max then ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hkj : k ≤ K_max
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkj h, mul_comm]
      exact mul_le_mul_left (h_term_unif k) _
    · push Not at hkj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkj), mul_zero,
        h_term_zero_hi k hkj.le, mul_zero]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM0_ne_top (thickening_geom_tail_ne_top hp0 K_max))
    hS_le

private lemma thickening_sum1_le [SecondCountableTopology X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p) {C_hf1 : ℝ} (hChf1 : 0 ≤ C_hf1)
    {B_8r : Set X} (z : X) (r : ℝ) (hB8 : B_8r = Metric.ball z (8 * r))
    {v : X → ℝ} (hv_meas : Measurable v) :
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
        (ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)))) ≤
      ENNReal.ofReal (C_hf1 * (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p)))) *
        fracEnergy μ s p B_8r v := by
  subst hB8
  let e1 : ℤ ≃ ℤ := Equiv.addRight 1
  have hshift :
      (∑' k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
          (ENNReal.ofReal C_hf1 * fracEnergy μ s p (Metric.ball z (8 * r))
            (mazyaTrunc v (k + 1)))) =
        ENNReal.ofReal (C_hf1 * (2 : ℝ) ^ (2 * p)) *
          ∑' j : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ (j * p)) *
              fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v j) := by
    rw [← Equiv.tsum_eq e1.symm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp [e1]
    have hsub : j + -1 + 1 = j := by omega
    have hexp : (((j + -1 : ℤ) : ℝ) + 3) * p = 2 * p + (j : ℝ) * p := by push_cast; ring
    rw [hsub, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hexp, Real.rpow_add zero_lt_two]; ring
  rw [hshift]
  exact (mul_le_mul_right (mazya_truncation_energy_sum hs0 hp1 hv_meas z (8 * r)) _).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)])

private lemma thickening_sum2_le [SecondCountableTopology X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p) {c_2 : ℝ} (hc2 : 0 ≤ c_2)
    {B_8r : Set X} (z : X) (r : ℝ) (hB8 : B_8r = Metric.ball z (8 * r))
    {v : X → ℝ} (hv_meas : Measurable v) :
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
        (ENNReal.ofReal c_2 * fracEnergy μ s p B_8r (mazyaTrunc v k))) ≤
      ENNReal.ofReal (c_2 * (2 : ℝ) ^ (3 * p) * ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p)))) *
        fracEnergy μ s p B_8r v := by
  subst hB8
  have hnonneg : 0 ≤ c_2 * (2 : ℝ) ^ (3 * p) := by positivity
  have hpull :
      (∑' k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
          (ENNReal.ofReal c_2 * fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v k))) =
        ENNReal.ofReal (c_2 * (2 : ℝ) ^ (3 * p)) *
          ∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ (k * p)) *
              fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v k) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hnonneg]
    congr 2
    have hexp : (((k : ℝ) + 3) * p) = 3 * p + (k : ℝ) * p := by ring
    rw [hexp, Real.rpow_add zero_lt_two]; ring
  rw [hpull]
  exact (mul_le_mul_right (mazya_truncation_energy_sum hs0 hp1 hv_meas z (8 * r)) _).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul hnonneg])

omit [OpensMeasurableSpace X] in
private lemma thickening_sum3_eq {μ : Measure X} {s p q ε c_3 : ℝ}
    (h_absorb : c_3 * (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) = 1 / 2)
    (F B_8r : Set X) (v : X → ℝ) :
    let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
      ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
        (ENNReal.ofReal (c_3 * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ)) =
      ENNReal.ofReal (1 / 2) *
        ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
            ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ := by
  intro H_op
  let e2 : ℤ ≃ ℤ := Equiv.addRight 2
  rw [← Equiv.tsum_eq e2, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp [e2]
  have hsub : j + 2 - 1 = j + 1 := by omega
  rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← mul_assoc (ENNReal.ofReal (1 / 2)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 2
  have hexp : (((j + 2 : ℤ) : ℝ) + 3) * p = 2 * p + (((j : ℝ) + 3) * p) := by push_cast; ring
  rw [hexp, Real.rpow_add zero_lt_two]
  calc (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (((j : ℝ) + 3) * p) *
        (c_3 * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q))
    _ = (c_3 * (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          (2 : ℝ) ^ (((j : ℝ) + 3) * p) := by ring
    _ = (1 / 2) * (2 : ℝ) ^ (((j : ℝ) + 3) * p) := by rw [h_absorb]

private lemma thickening_geom_absorb [SecondCountableTopology X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {s p q ε C_hf1 C_hf2 C_ov C_max C_case1 : ℝ}
    (hs0 : 0 < s) (hp1 : 1 ≤ p) (hChf1 : 0 ≤ C_hf1)
    (hC2_nonneg : 0 ≤ C_hf2 * C_ov * C_max * C_case1)
    (h_absorb :
      C_hf2 * C_ov * C_max * (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) = 1 / 2)
    (F : Set X) (z : X) (r : ℝ) {v : X → ℝ} (hv_meas : Measurable v)
    (hS_ne_top :
      (∑' k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
          ∫⁻ x in Metric.ball z (8 * r) \ F,
            ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) /
              ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ) ≠ ⊤)
    (h_level_8r : ∀ k : ℤ,
      (∫⁻ x in Metric.ball z (8 * r) \ F,
        ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) /
          ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ) ≤
        ENNReal.ofReal C_hf1 * fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v (k + 1)) +
        ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1) *
          fracEnergy μ s p (Metric.ball z (8 * r)) (mazyaTrunc v k) +
        ENNReal.ofReal (C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          ∫⁻ x in Metric.ball z (8 * r) \ F,
            ENNReal.ofReal (|mazyaTrunc v (k - 1) x| ^ p) /
              ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ) :
    let C_mazya : ℝ := (2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))
    let C_rhs : ℝ :=
      (C_hf1 * (2 : ℝ) ^ (2 * p) + C_hf2 * C_ov * C_max * C_case1 * (2 : ℝ) ^ (3 * p)) * C_mazya
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
        ∫⁻ x in Metric.ball z (8 * r) \ F,
          ENNReal.ofReal (|mazyaTrunc v (k + 1) x| ^ p) /
            ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ) ≤
      ENNReal.ofReal (2 * C_rhs) * fracEnergy μ s p (Metric.ball z (8 * r)) v := by
  intro C_mazya C_rhs
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h1mp : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0))
  have hCmazya_pos : 0 < C_mazya := by dsimp [C_mazya]; positivity
  set B_8r : Set X := Metric.ball z (8 * r)
  let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
    ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
  let S_sum : ℝ≥0∞ :=
    ∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) * ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ
  have h_sum1 := thickening_sum1_le (μ := μ) hs0 hp1 hChf1 z r rfl hv_meas
  have h_sum2 := thickening_sum2_le (μ := μ) hs0 hp1 hC2_nonneg z r rfl hv_meas
  have h_sum3 := thickening_sum3_eq (μ := μ) h_absorb F B_8r v
  have hS_total :
      S_sum ≤ ENNReal.ofReal C_rhs * fracEnergy μ s p B_8r v + ENNReal.ofReal (1 / 2) * S_sum := by
    calc S_sum
      _ ≤ ∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
              (ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)) +
                ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1) *
                  fracEnergy μ s p B_8r (mazyaTrunc v k) +
                ENNReal.ofReal (C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
                  ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ) :=
        tsum_le_tsum (fun k ↦ mul_le_mul_right (h_level_8r k) _)
      _ = (∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
              (ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)))) +
          (∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
              (ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1) *
                fracEnergy μ s p B_8r (mazyaTrunc v k))) +
          (∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 3) * p)) *
              (ENNReal.ofReal (C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
                ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ)) := by
        simp_rw [mul_add]; rw [tsum_add, tsum_add]
      _ ≤ ENNReal.ofReal (C_hf1 * (2 : ℝ) ^ (2 * p) * C_mazya) * fracEnergy μ s p B_8r v +
          ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1 * (2 : ℝ) ^ (3 * p) * C_mazya) *
            fracEnergy μ s p B_8r v +
          ENNReal.ofReal (1 / 2) * S_sum := by
        rw [h_sum3]; exact add_le_add_left (add_le_add h_sum1 h_sum2) _
      _ = ENNReal.ofReal C_rhs * fracEnergy μ s p B_8r v + ENNReal.ofReal (1 / 2) * S_sum := by
        congr 1
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp [C_rhs]; ring
  have h_half_split : ENNReal.ofReal (1 / 2) * S_sum + ENNReal.ofReal (1 / 2) * S_sum = S_sum := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf_ne_top : ENNReal.ofReal (1 / 2) * S_sum ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_ne_top
  have h_absorbed :
      ENNReal.ofReal (1 / 2) * S_sum ≤ ENNReal.ofReal C_rhs * fracEnergy μ s p B_8r v := by
    refine (ENNReal.add_le_add_iff_right hhalf_ne_top).mp ?_
    calc ENNReal.ofReal (1 / 2) * S_sum + ENNReal.ofReal (1 / 2) * S_sum
      _ = S_sum := h_half_split
      _ ≤ ENNReal.ofReal C_rhs * fracEnergy μ s p B_8r v + ENNReal.ofReal (1 / 2) * S_sum :=
        hS_total
  have h2 := mul_le_mul_right h_absorbed (ENNReal.ofReal 2)
  rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two] at h2
  exact h2

/-- Local fractional Hardy inequality for Lipschitz functions vanishing on a `τ`-thickening of
`F = truncationSet E z r`, with constant independent of `z`, `r`, `v`, and `τ`. -/
theorem local_fractional_hardy_thickening_vanish {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s) (hs1 : s < 1)
    {E : Set X} (hE : IsClosed E)
    (hAik : SatisfiesUpperAikawa μ E (s * q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {z : X}, z ∈ E → ∀ {r : ℝ}, 0 < r →
        ENNReal.ofReal r < scaleBound E →
        ∀ {v : X → ℝ} {L : ℝ≥0}, LipschitzWith L v →
          ∀ {τ : ℝ}, 0 < τ →
            (∀ x ∈ Metric.thickening τ (truncationSet E z r), v x = 0) →
            ∫⁻ x in Metric.ball z (8 * r) \ truncationSet E z r,
              ENNReal.ofReal (|v x| ^ p) /
                ENNReal.ofReal (Metric.infDist x (truncationSet E z r) ^ (s * p)) ∂μ ≤
              ENNReal.ofReal C * fracEnergy μ s p (Metric.ball z (8 * r)) v := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp1 : 1 < p := hq1.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have hpq1 : 1 < p / q := (one_lt_div hq0).mpr hqp
  obtain ⟨C_hf1, C_hf2, hChf1, hChf2, h_holefill⟩ :=
    holefilling_inequality hcμ hball_pos hball_fin hdoub hp1.le hs0 hs1 hE
      (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (2 : ℝ) ≤ 2)
  have h1mp : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0))
  have h1ms : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs0))
  let C_mazya : ℝ := (2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))
  let C_max : ℝ := ((p / q) * (2 : ℝ) ^ (p / q) / (p / q - 1)) * (c_μ ^ 2) ^ 6
  let C_ov : ℝ := c_μ ^ 6
  have hCmax_pos : 0 < C_max := by
    have : 0 < p / q - 1 := sub_pos.mpr hpq1
    dsimp [C_max]; positivity
  have hCov_pos : 0 < C_ov := by dsimp [C_ov]; positivity
  let ε : ℝ := (2 : ℝ) ^ (-(s * q)) *
    (1 / (2 * C_hf2 * C_ov * C_max * (2 : ℝ) ^ (2 * p))) ^ (q / p)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_absorb : C_hf2 * C_ov * C_max * (2 : ℝ) ^ (2 * p) *
      ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) = 1 / 2 := by
    dsimp [ε]
    have h1 : (2 : ℝ) ^ (s * q) * ((2 : ℝ) ^ (-(s * q)) *
        (1 / (2 * C_hf2 * C_ov * C_max * (2 : ℝ) ^ (2 * p))) ^ (q / p)) =
        (1 / (2 * C_hf2 * C_ov * C_max * (2 : ℝ) ^ (2 * p))) ^ (q / p) := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h1, ← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hp0.ne',
      div_self hq0.ne', Real.rpow_one]
    field_simp [hChf2.ne', hCov_pos.ne', hCmax_pos.ne']
  obtain ⟨δ, hδ_pos, h_bigpiece⟩ :=
    truncationSet_local_upperAikawa hcμ hball_pos hball_fin hdoub hsq0 hE hAik ε hε_pos
  let C_poinc : ℝ := (2 : ℝ) ^ s * c_μ ^ (2 / p)
  let C_step0 : ℝ := c_μ ^ 3 * C_poinc * (8 : ℝ) ^ s
  let C_geom_s : ℝ := (1 - (2 : ℝ) ^ (-s))⁻¹
  let C_step_j : ℝ := c_μ * C_poinc * (2 : ℝ) ^ s * C_geom_s
  let C_case1 : ℝ := ((2 / δ) * (C_step0 + C_step_j)) ^ p
  let C_rhs : ℝ :=
    (C_hf1 * (2 : ℝ) ^ (2 * p) + C_hf2 * C_ov * C_max * C_case1 * (2 : ℝ) ^ (3 * p)) * C_mazya
  have hCcase1_pos : 0 < C_case1 := by
    have : 0 < C_poinc := by dsimp [C_poinc]; positivity
    have : 0 < C_step0 := by dsimp [C_step0]; positivity
    have : 0 < C_geom_s := inv_pos.mpr h1ms
    have : 0 < C_step_j := by dsimp [C_step_j]; positivity
    dsimp [C_case1]; positivity
  have hCrhs_pos : 0 < C_rhs := by dsimp [C_rhs, C_mazya]; positivity
  refine ⟨2 * C_rhs, by positivity, ?_⟩
  intro z hz r hr hr_bound v L hv τ hτ hv_thick
  obtain ⟨hzF, _, _⟩ := truncationSet_mem_and_subset hE hz hr
  set F : Set X := truncationSet E z r
  have hF_closed : IsClosed F := isClosed_closure
  set B_8r : Set X := Metric.ball z (8 * r)
  set B_2r : Set X := Metric.ball z (2 * r)
  have hB8F_meas : MeasurableSet (B_8r \ F) :=
    Metric.isOpen_ball.measurableSet.diff hF_closed.measurableSet
  let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
    ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
  have h_dyadic_cap := thickening_dyadic_cap (μ := μ) hs0 hp0 hB8F_meas hv.continuous
  have hS_ne_top :=
    thickening_sum_ne_top hball_fin hs0 hp0 hzF hr hB8F_meas hv hτ hv_thick
  have hSecondCount : SecondCountableTopology X :=
    secondCountableTopology_of_openBall_doubling hcμ hball_pos hball_fin hdoub z
  have hLocFin : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hball_fin x zero_lt_one⟩⟩
  have h_level_8r : ∀ k : ℤ,
      (∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ) ≤
        ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)) +
        ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1) *
          fracEnergy μ s p B_8r (mazyaTrunc v k) +
        ENNReal.ofReal (C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
          ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ := by
    intro k
    have hvk1_zero : ∀ x ∈ F, mazyaTrunc v (k + 1) x = 0 := fun x hxF ↦
      mazyaTrunc_eq_zero_of_le (by
        rw [hv_thick x (Metric.mem_thickening_iff.mpr ⟨x, hxF, by simpa using hτ⟩), abs_zero]
        exact (zpow_pos (zero_lt_two (α := ℝ)) (k + 1)).le)
    have h_hf := h_holefill hz hr ⟨_, lipschitzWith_mazyaTrunc hv (k + 1)⟩ hvk1_zero
    rw [show 4 * 2 * r = 8 * r by ring] at h_hf
    have h_level_2r := local_fractional_hardy_level_2r hcμ hball_pos hball_fin hdoub
      hq1 hqp hs0 hE hε_pos hδ_pos h_bigpiece hz hr hr_bound hv hτ hv_thick k
    calc ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ
      _ ≤ ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)) +
            ENNReal.ofReal C_hf2 * ∫⁻ x in B_2r \ F, H_op (mazyaTrunc v (k + 1)) x ∂μ := h_hf
      _ ≤ ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)) +
            ENNReal.ofReal C_hf2 *
              (ENNReal.ofReal (C_ov * C_max * C_case1) * fracEnergy μ s p B_8r (mazyaTrunc v k) +
                ENNReal.ofReal (C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
                  ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ) :=
        add_le_add_right (mul_le_mul_right h_level_2r _) _
      _ = ENNReal.ofReal C_hf1 * fracEnergy μ s p B_8r (mazyaTrunc v (k + 1)) +
            ENNReal.ofReal (C_hf2 * C_ov * C_max * C_case1) *
              fracEnergy μ s p B_8r (mazyaTrunc v k) +
            ENNReal.ofReal (C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) *
              ∫⁻ x in B_8r \ F, H_op (mazyaTrunc v (k - 1)) x ∂μ := by
        rw [mul_add, ← add_assoc,
          ← mul_assoc (ENNReal.ofReal C_hf2), ← ENNReal.ofReal_mul hChf2.le,
          ← mul_assoc (ENNReal.ofReal C_hf2), ← ENNReal.ofReal_mul hChf2.le,
          show C_hf2 * (C_ov * C_max * C_case1) = C_hf2 * C_ov * C_max * C_case1 by ring,
          show C_hf2 * (C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q)) =
            C_hf2 * C_ov * C_max * ((2 : ℝ) ^ (s * q) * ε) ^ (p / q) by ring]
  exact h_dyadic_cap.trans (thickening_geom_absorb hs0 hp1.le hChf1.le (by positivity)
    (by linarith [hε_absorb]) F z r hv.continuous.measurable hS_ne_top h_level_8r)

end LocalHardyThickening

end Papers.arxiv_2311_12748
