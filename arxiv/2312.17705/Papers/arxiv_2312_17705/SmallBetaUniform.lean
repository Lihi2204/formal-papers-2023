module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17705.SmallBetaPrevertices

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quantitative Small-β Uniform Estimates for Normalized Strip Prevertices

This module proves quantitative `O(|β|)` stability bounds for the canonical normalized
lower-half-plane Schwarz–Christoffel prevertices `stripPrevertex (scaleWalk w β) k` and scale
factor `stripScaleFactor (scaleWalk w β)` as `β → 0` (Appendix A of Starr and Wu 2023):

* `walkSlopeBound` and `smallBetaRadius` define an explicit small-`β` neighborhood
  `|β| ≤ smallBetaRadius w` on which every turning-exponent perturbation satisfies
  `|δ_k(β)| ≤ 1 / (16 * (n + 1))`.
* `stripDensity_sub_invSqrt_pointwise_bound` and `integral_stripDensity_sub_invSqrt_le` prove
  pointwise and `L¹`-subinterval bounds of size `O(|β| (b - a)^{1/3})` on
  `stripDensity (scaleWalk w β) x - (x (1 - x))^{-1/2}`.
* `exists_smallBeta_uniform_bounds` establishes uniform positive upper/lower bounds on
  `stripScaleFactor (scaleWalk w β)`, uniform positive prevertex separation
  `δ_z ≤ z_{j+1}(β) - z_j(β)`, and uniform `(b - a)^{1/3}` subinterval integral bounds.
* `exists_smallBeta_isBigO_bound` proves `|π * C(β) - 1| ≤ M * |β|` and
  `|z_k(β) - zerothPrevertex w k| ≤ M * |β|` for all small `|β|`.
-/

public section

namespace Papers.arxiv_2312_17705

open Filter MeasureTheory Real Set Topology

/-! ## Section 1: Elementary Inequalities -/

private lemma abs_arctan_le_abs' (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.arctan u ∧ Real.arctan u ≤ u := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · have hcont : ContinuousOn Real.arctan (Icc 0 u) := Real.continuous_arctan.continuousOn
      have hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := fun x _ =>
        Real.hasDerivAt_arctan x
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun x => 1 / (1 + x ^ 2)) hu_pos hcont hderiv
      have hc_pos : 0 ≤ 1 / (1 + c ^ 2) := by positivity
      have hc_le : 1 / (1 + c ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg c]) (by positivity)
      rw [Real.arctan_zero, sub_zero, sub_zero] at hc
      have hval : Real.arctan u = u * (1 / (1 + c ^ 2)) := by
        have h := (div_eq_iff hu_pos.ne').mp hc.symm
        linarith
      rw [hval]
      exact ⟨mul_nonneg hu_pos.le hc_pos, mul_le_of_le_one_right hu_pos.le hc_le⟩
  rcases le_total 0 y with hy | hy
  · obtain ⟨h0, h1⟩ := hnonneg y hy
    rwa [abs_of_nonneg h0, abs_of_nonneg hy]
  · obtain ⟨h0, h1⟩ := hnonneg (-y) (neg_nonneg.mpr hy)
    rw [← abs_neg (Real.arctan y), ← Real.arctan_neg, abs_of_nonneg h0,
      ← abs_neg y, abs_of_nonneg (neg_nonneg.mpr hy)]
    exact h1

private lemma abs_exp_sub_one_le' (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp (max u 0) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hcont : ContinuousOn Real.exp (Icc u 0) := Real.continuous_exp.continuousOn
    have hderiv : ∀ x ∈ Ioo u 0, HasDerivAt Real.exp (Real.exp x) x := fun x _ =>
      Real.hasDerivAt_exp x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu hcont hderiv
    have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
    have hmax : max u 0 = 0 := max_eq_right hu.le
    rw [abs_of_neg (sub_neg.mpr hexp_lt), abs_of_neg hu, hmax, Real.exp_zero, mul_one]
    have hc_le : Real.exp c ≤ 1 := (Real.exp_le_exp.mpr hc.2.le).trans_eq Real.exp_zero
    have hden : 0 - u ≠ 0 := (sub_pos.mpr hu).ne'
    rw [Real.exp_zero] at hslope
    have hval : 1 - Real.exp u = -u * Real.exp c := by
      have h := (div_eq_iff hden).mp hslope.symm
      linarith
    rw [neg_sub, hval]
    exact (mul_le_mul_of_nonneg_left hc_le (neg_nonneg.mpr hu.le)).trans_eq (mul_one _)
  · simp
  · have hcont : ContinuousOn Real.exp (Icc 0 u) := Real.continuous_exp.continuousOn
    have hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt Real.exp (Real.exp x) x := fun x _ =>
      Real.hasDerivAt_exp x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu hcont hderiv
    have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have hmax : max u 0 = u := max_eq_left hu.le
    rw [abs_of_pos (sub_pos.mpr hexp_gt), abs_of_pos hu, hmax]
    have hc_le : Real.exp c ≤ Real.exp u := Real.exp_le_exp.mpr hc.2.le
    rw [Real.exp_zero, sub_zero] at hslope
    have hval : Real.exp u - 1 = u * Real.exp c := by
      have h := (div_eq_iff hu.ne').mp hslope.symm
      linarith
    rw [hval]
    exact mul_le_mul_of_nonneg_left hc_le hu.le

theorem neg_log_le_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ -Real.log r ∧ -Real.log r ≤ 16 * r ^ (-1 / 16 : ℝ) := by
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hr0.le hr1), ?_⟩
  let t : ℝ := r ^ (-1 / 16 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr0 _
  have hlog_t : Real.log t = (-1 / 16 : ℝ) * Real.log r := Real.log_rpow hr0 _
  have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  dsimp only [t] at hlog_t hlog_le
  rw [hlog_t] at hlog_le
  linarith

private lemma prod_le_sum_rpow {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) : ∏ i, a i ≤ ∑ i, a i ^ (Fintype.card ι) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset ι) a Finset.univ_nonempty
  have hle1 : ∏ i : ι, a i ≤ ∏ _i : ι, a i₀ :=
    Finset.prod_le_prod₀ (fun i _ => ha i) (fun i _ => hi₀ i (Finset.mem_univ i))
  rw [Finset.prod_const, Finset.card_univ] at hle1
  exact hle1.trans (Finset.single_le_sum (fun i _ => pow_nonneg (ha i) _) (Finset.mem_univ i₀))

theorem mul_le_rpow_four_thirds_add_pow_four {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ≤ u ^ (4 / 3 : ℝ) + v ^ (4 : ℕ) := by
  rcases le_or_gt u (v ^ (3 : ℕ)) with huv | hvu
  · have h1 : u * v ≤ v ^ (3 : ℕ) * v := mul_le_mul_of_nonneg_right huv hv
    have h2 : v ^ (3 : ℕ) * v = v ^ (4 : ℕ) := by ring
    linarith [Real.rpow_nonneg hu (4 / 3 : ℝ)]
  · have hu_pos : 0 < u := lt_of_le_of_lt (pow_nonneg hv 3) hvu
    have hv3_rpow : (v ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
      norm_num
    have hv_le : v ≤ u ^ (1 / 3 : ℝ) := by
      rw [← hv3_rpow]
      exact Real.rpow_le_rpow (pow_nonneg hv 3) hvu.le (by norm_num)
    have h1 : u * v ≤ u * u ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hv_le hu
    have h2 : u * u ^ (1 / 3 : ℝ) = u ^ (4 / 3 : ℝ) := by
      calc u * u ^ (1 / 3 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (1 + 1 / 3 : ℝ) := by rw [Real.rpow_add hu_pos]
        _ = u ^ (4 / 3 : ℝ) := by norm_num
    linarith [pow_nonneg hv 4]

theorem invSqrt_mul_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (Real.sqrt (x * (1 - x)))⁻¹ ≤
      Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) := by
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hsqrt_eq : (Real.sqrt (x * (1 - x)))⁻¹ = x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hx0.le, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx0.le, Real.rpow_neg hx1_pos.le]
  have hhalf_eq : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hsqrt_eq]
  rcases le_total x (1 / 2) with hhalf | hhalf
  · have h1x : 1 / 2 ≤ 1 - x := by linarith
    have hpow : (1 - x) ^ (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1x (by norm_num)
    calc x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ)
        ≤ x ^ (-1 / 2 : ℝ) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left (hhalf_eq ▸ hpow) (Real.rpow_nonneg hx0.le _)
      _ = Real.sqrt 2 * x ^ (-1 / 2 : ℝ) := mul_comm _ _
      _ ≤ Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.rpow_nonneg hx1_pos.le _)) (Real.sqrt_nonneg _)
  · have hpow : x ^ (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by norm_num)
    calc x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ)
        ≤ Real.sqrt 2 * (1 - x) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hhalf_eq ▸ hpow) (Real.rpow_nonneg hx1_pos.le _)
      _ ≤ Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (Real.rpow_nonneg hx0.le _)) (Real.sqrt_nonneg _)

private lemma rpow_sub_rpow_le_sub_rpow {p q θ : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : q ^ θ - p ^ θ ≤ (q - p) ^ θ := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp [Real.rpow_nonneg le_rfl _]
  have hq_pos : 0 < q := lt_of_le_of_lt hp hlt
  have hqp_pos : 0 < q - p := sub_pos.mpr hlt
  have h1 : p / q ≤ (p / q) ^ θ := by
    have hle1 : p / q ≤ 1 := (div_le_one hq_pos).mpr hpq
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp [Real.zero_rpow hθ0.ne']
    · conv_lhs => rw [← Real.rpow_one (p / q)]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hp_pos hq_pos) hle1 hθ1
  have h2 : (q - p) / q ≤ ((q - p) / q) ^ θ := by
    have hle1 : (q - p) / q ≤ 1 := (div_le_one hq_pos).mpr (sub_le_self q hp)
    conv_lhs => rw [← Real.rpow_one ((q - p) / q)]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqp_pos hq_pos) hle1 hθ1
  have hsum : 1 ≤ (p / q) ^ θ + ((q - p) / q) ^ θ := by
    have hadd : p / q + (q - p) / q = 1 := by field_simp [hq_pos.ne']; ring
    linarith
  rw [Real.div_rpow hp hq_pos.le, Real.div_rpow hqp_pos.le hq_pos.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hq_pos θ)] at hsum
  linarith

private lemma integral_rpow_sub_ge_const {z α a b : ℝ} (hα : -1 < α) (hza : z ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, |x - z| ^ α = ((b - z) ^ (α + 1) - (a - z) ^ (α + 1)) / (α + 1) := by
  have heq : EqOn (fun x => |x - z| ^ α) (fun x => (x - z) ^ α) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr (hza.trans hx.1))]
  rw [intervalIntegral.integral_congr heq]
  have hshift := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ α) z (a := a) (b := b)
  rw [hshift, _root_.integral_rpow (Or.inl hα)]

private lemma integral_rpow_sub_le_const {z α a b : ℝ} (hα : -1 < α) (hbz : b ≤ z) (hab : a ≤ b) :
    ∫ x in a..b, |x - z| ^ α = ((z - a) ^ (α + 1) - (z - b) ^ (α + 1)) / (α + 1) := by
  have heq : EqOn (fun x => |x - z| ^ α) (fun x => (z - x) ^ α) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx.2.trans hbz))]
  rw [intervalIntegral.integral_congr heq]
  have hshift := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ α) z (a := a) (b := b)
  rw [hshift, _root_.integral_rpow (Or.inl hα)]

private lemma integral_abs_sub_rpow_le {z α a b : ℝ} (hα_lo : -1 < α) (hα_hi : α ≤ 0)
    (hab : a ≤ b) :
    ∫ x in a..b, |x - z| ^ α ≤ (2 / (α + 1)) * (b - a) ^ (α + 1) := by
  have hα1_pos : 0 < α + 1 := by linarith
  have hα1_le : α + 1 ≤ 1 := by linarith
  rcases le_total z a with hza | haz
  · rw [integral_rpow_sub_ge_const hα_lo hza hab]
    have hdiff : (b - z) ^ (α + 1) - (a - z) ^ (α + 1) ≤ (b - a) ^ (α + 1) := by
      have := rpow_sub_rpow_le_sub_rpow (sub_nonneg.mpr hza) (sub_le_sub_right hab z)
        hα1_pos hα1_le
      simpa [sub_sub_sub_cancel_right] using this
    calc ((b - z) ^ (α + 1) - (a - z) ^ (α + 1)) / (α + 1)
        ≤ (b - a) ^ (α + 1) / (α + 1) := div_le_div_of_nonneg_right hdiff hα1_pos.le
      _ = (1 / (α + 1)) * (b - a) ^ (α + 1) := by ring
      _ ≤ (2 / (α + 1)) * (b - a) ^ (α + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
          exact div_le_div_of_nonneg_right (by norm_num) hα1_pos.le
  · rcases le_total b z with hbz | hzb
    · rw [integral_rpow_sub_le_const hα_lo hbz hab]
      have hdiff : (z - a) ^ (α + 1) - (z - b) ^ (α + 1) ≤ (b - a) ^ (α + 1) := by
        have := rpow_sub_rpow_le_sub_rpow (sub_nonneg.mpr hbz) (sub_le_sub_left hab z)
          hα1_pos hα1_le
        simpa [sub_sub_sub_cancel_left] using this
      calc ((z - a) ^ (α + 1) - (z - b) ^ (α + 1)) / (α + 1)
          ≤ (b - a) ^ (α + 1) / (α + 1) := div_le_div_of_nonneg_right hdiff hα1_pos.le
        _ = (1 / (α + 1)) * (b - a) ^ (α + 1) := by ring
        _ ≤ (2 / (α + 1)) * (b - a) ^ (α + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
            exact div_le_div_of_nonneg_right (by norm_num) hα1_pos.le
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_sub_rpow (p := z) hα_lo a z)
        (intervalIntegrable_abs_sub_rpow (p := z) hα_lo z b)
      rw [← hsplit, integral_rpow_sub_le_const hα_lo le_rfl haz,
        integral_rpow_sub_ge_const hα_lo le_rfl hzb, sub_self,
        Real.zero_rpow hα1_pos.ne', sub_zero, sub_zero]
      have h1 : (z - a) ^ (α + 1) ≤ (b - a) ^ (α + 1) :=
        Real.rpow_le_rpow (sub_nonneg.mpr haz) (sub_le_sub_right hzb a) hα1_pos.le
      have h2 : (b - z) ^ (α + 1) ≤ (b - a) ^ (α + 1) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hzb) (sub_le_sub_left haz b) hα1_pos.le
      calc (z - a) ^ (α + 1) / (α + 1) + (b - z) ^ (α + 1) / (α + 1)
          ≤ (b - a) ^ (α + 1) / (α + 1) + (b - a) ^ (α + 1) / (α + 1) :=
            add_le_add (div_le_div_of_nonneg_right h1 hα1_pos.le)
              (div_le_div_of_nonneg_right h2 hα1_pos.le)
        _ = (2 / (α + 1)) * (b - a) ^ (α + 1) := by ring

/-! ## Section 2: Turning-Exponent Bounds and Pointwise Density Estimates -/

/-- Maximum slope magnitude `max_j |walkSlope w j|` across the edges of `w`. -/
noncomputable def walkSlopeBound (w : BridgeWalk) : ℝ :=
  Finset.univ.sup' ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩ (fun j : Fin w.n => |walkSlope w j|)

theorem walkSlopeBound_def (w : BridgeWalk) :
    walkSlopeBound w =
      Finset.univ.sup' ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩ (fun j : Fin w.n => |walkSlope w j|) :=
  by rfl

theorem abs_walkSlope_le (w : BridgeWalk) (j : Fin w.n) :
    |walkSlope w j| ≤ walkSlopeBound w :=
  Finset.le_sup' (fun j : Fin w.n => |walkSlope w j|) (Finset.mem_univ j)

theorem walkSlopeBound_nonneg (w : BridgeWalk) : 0 ≤ walkSlopeBound w :=
  (abs_nonneg _).trans (abs_walkSlope_le w ⟨0, w.hn⟩)

/-- Canonical small-`β` radius ensuring `|δ_k(β)| ≤ 1 / (16 * (n + 1))` for all `k`. -/
noncomputable def smallBetaRadius (w : BridgeWalk) : ℝ :=
  Real.pi / (32 * (walkSlopeBound w + 1) * ((w.n : ℝ) + 1))

theorem smallBetaRadius_def (w : BridgeWalk) :
    smallBetaRadius w = Real.pi / (32 * (walkSlopeBound w + 1) * ((w.n : ℝ) + 1)) := by rfl

theorem smallBetaRadius_pos (w : BridgeWalk) : 0 < smallBetaRadius w := by
  have h1 : 0 < walkSlopeBound w + 1 := by linarith [walkSlopeBound_nonneg w]
  have h2 : 0 < (w.n : ℝ) + 1 := by positivity
  exact div_pos Real.pi_pos (by positivity)

/-- Zeroth-order (`β = 0`) Schwarz–Christoffel turning exponent at prevertex `k`: `-1/2` at the
endpoints `k = 0, n` and `0` at interior prevertices. -/
noncomputable def zerothTurningExp (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  if k = 0 ∨ k = Fin.last n then (-1 / 2 : ℝ) else 0

theorem zerothTurningExp_def (n : ℕ) (k : Fin (n + 1)) :
    zerothTurningExp n k = if k = 0 ∨ k = Fin.last n then (-1 / 2 : ℝ) else 0 := by
  rfl

private lemma turningExponent_sub_zeroth_eq (w : BridgeWalk) (β : ℝ) (k : Fin (w.n + 1)) :
    turningExponent (scaleWalk w β) k - zerothTurningExp w.n k =
      (if hk : k.val < w.n then Real.arctan (β * walkSlope w ⟨k.val, hk⟩) / Real.pi else 0) -
        (if hk : 0 < k.val then Real.arctan (β * walkSlope w ⟨k.val - 1, by omega⟩) / Real.pi
          else 0) := by
  have hn_eq : (scaleWalk w β).n = w.n := rfl
  have hetaP : etaPlus (scaleWalk w β) k =
      (if k = Fin.last w.n then 0 else (1 / 2 : ℝ)) +
        if hk : k.val < w.n then Real.arctan (β * walkSlope w ⟨k.val, hk⟩) / Real.pi else 0 := by
    rw [etaPlus_def (scaleWalk w β) k]
    by_cases hk : k.val < w.n
    · have hne : k ≠ Fin.last w.n := Fin.ne_of_val_ne hk.ne
      have hk' : k.val < (scaleWalk w β).n := hk
      have hslope : walkSlope (scaleWalk w β) ⟨k.val, hk'⟩ = β * walkSlope w ⟨k.val, hk⟩ :=
        walkSlope_scaleWalk w β ⟨k.val, hk⟩
      simp only [hk', hk, hne, ↓reduceDIte, ↓reduceIte, hslope]
      field_simp [Real.pi_ne_zero]
    · have hklt := k.isLt
      have heq : k = Fin.last w.n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst heq
      simp [hn_eq]
  have hetaM : etaMinus (scaleWalk w β) k =
      (if k = 0 then 0 else (1 / 2 : ℝ)) -
        if hk : 0 < k.val then Real.arctan (β * walkSlope w ⟨k.val - 1, by omega⟩) / Real.pi
          else 0 := by
    rw [etaMinus_def (scaleWalk w β) k]
    by_cases hk : 0 < k.val
    · have hne : k ≠ 0 := Fin.ne_of_val_ne hk.ne'
      have hk_le : k.val - 1 < (scaleWalk w β).n := by rw [hn_eq]; omega
      have hslope : walkSlope (scaleWalk w β) ⟨k.val - 1, hk_le⟩ =
          β * walkSlope w ⟨k.val - 1, by omega⟩ :=
        walkSlope_scaleWalk w β ⟨k.val - 1, by omega⟩
      simp only [hk, hne, ↓reduceDIte, ↓reduceIte, hslope]
      field_simp [Real.pi_ne_zero]
    · have heq : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst heq
      simp
  have hne : (0 : Fin (w.n + 1)) ≠ Fin.last w.n := fun h => by
    have hv := congrArg Fin.val h
    exact w.hn.ne (by simpa using hv)
  have h0 : (if k = Fin.last w.n then 0 else (1 / 2 : ℝ)) +
      (if k = 0 then 0 else (1 / 2 : ℝ)) - 1 = zerothTurningExp w.n k := by
    rw [zerothTurningExp_def]
    by_cases hk0 : k = 0
    · have hkn : k ≠ Fin.last w.n := by rw [hk0]; exact hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false hkn),
        ite_eq_left_of_eq_true _ _ (eq_true hk0),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hk0))]
      norm_num
    · by_cases hkn : k = Fin.last w.n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hkn),
          ite_eq_right_of_eq_false _ _ (eq_false hk0),
          ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hkn))]
        norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkn),
          ite_eq_right_of_eq_false _ _ (eq_false hk0),
          ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hk0, hkn⟩))]
        norm_num
  rw [turningExponent_def (scaleWalk w β) k, interiorAngleRatio_def (scaleWalk w β) k,
    hetaP, hetaM, ← h0]
  ring

theorem abs_turningExponent_scale_sub_le (w : BridgeWalk) (β : ℝ) (k : Fin (w.n + 1)) :
    |turningExponent (scaleWalk w β) k - zerothTurningExp w.n k| ≤
      (2 / Real.pi) * walkSlopeBound w * |β| := by
  rw [turningExponent_sub_zeroth_eq]
  have h1 : |if hk : k.val < w.n then Real.arctan (β * walkSlope w ⟨k.val, hk⟩) / Real.pi
      else 0| ≤ walkSlopeBound w * |β| / Real.pi := by
    split_ifs with hk
    · rw [abs_div, abs_of_pos Real.pi_pos]
      refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
      calc |Real.arctan (β * walkSlope w ⟨k.val, hk⟩)|
          ≤ |β * walkSlope w ⟨k.val, hk⟩| := abs_arctan_le_abs' _
        _ = |walkSlope w ⟨k.val, hk⟩| * |β| := by rw [abs_mul, mul_comm]
        _ ≤ walkSlopeBound w * |β| :=
            mul_le_mul_of_nonneg_right (abs_walkSlope_le w _) (abs_nonneg β)
    · rw [abs_zero]
      exact div_nonneg (mul_nonneg (walkSlopeBound_nonneg w) (abs_nonneg β)) Real.pi_pos.le
  have h2 : |if hk : 0 < k.val then
      Real.arctan (β * walkSlope w ⟨k.val - 1, by omega⟩) / Real.pi else 0| ≤
      walkSlopeBound w * |β| / Real.pi := by
    split_ifs with hk
    · rw [abs_div, abs_of_pos Real.pi_pos]
      refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
      calc |Real.arctan (β * walkSlope w ⟨k.val - 1, by omega⟩)|
          ≤ |β * walkSlope w ⟨k.val - 1, by omega⟩| := abs_arctan_le_abs' _
        _ = |walkSlope w ⟨k.val - 1, by omega⟩| * |β| := by rw [abs_mul, mul_comm]
        _ ≤ walkSlopeBound w * |β| :=
            mul_le_mul_of_nonneg_right (abs_walkSlope_le w _) (abs_nonneg β)
    · rw [abs_zero]
      exact div_nonneg (mul_nonneg (walkSlopeBound_nonneg w) (abs_nonneg β)) Real.pi_pos.le
  calc |(if hk : k.val < w.n then Real.arctan (β * walkSlope w ⟨k.val, hk⟩) / Real.pi else 0) -
        (if hk : 0 < k.val then Real.arctan (β * walkSlope w ⟨k.val - 1, by omega⟩) / Real.pi
          else 0)|
      ≤ _ := abs_sub _ _
    _ ≤ walkSlopeBound w * |β| / Real.pi + walkSlopeBound w * |β| / Real.pi := add_le_add h1 h2
    _ = (2 / Real.pi) * walkSlopeBound w * |β| := by ring

private lemma abs_turningExponent_scale_sub_small (w : BridgeWalk) {β : ℝ}
    (hβ : |β| ≤ smallBetaRadius w) (k : Fin (w.n + 1)) :
    |turningExponent (scaleWalk w β) k - zerothTurningExp w.n k| ≤
      1 / (16 * ((w.n : ℝ) + 1)) := by
  have hS : walkSlopeBound w ≤ walkSlopeBound w + 1 := by linarith
  have hS_pos : 0 < walkSlopeBound w + 1 := by linarith [walkSlopeBound_nonneg w]
  have hn_pos : 0 < (w.n : ℝ) + 1 := by positivity
  calc |turningExponent (scaleWalk w β) k - zerothTurningExp w.n k|
      ≤ (2 / Real.pi) * walkSlopeBound w * |β| := abs_turningExponent_scale_sub_le w β k
    _ ≤ (2 / Real.pi) * (walkSlopeBound w + 1) * smallBetaRadius w :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS (div_nonneg zero_le_two Real.pi_pos.le))
          hβ (abs_nonneg β) (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hS_pos.le)
    _ = 1 / (16 * ((w.n : ℝ) + 1)) := by
        rw [smallBetaRadius_def]
        field_simp [Real.pi_ne_zero, hS_pos.ne', hn_pos.ne']
        norm_num

theorem stripDensity_eq_invSqrt_mul_exp (w : BridgeWalk) (β : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_ne : ∀ k : Fin (w.n + 1), x ≠ stripPrevertex (scaleWalk w β) k) :
    stripDensity (scaleWalk w β) x =
      (Real.sqrt (x * (1 - x)))⁻¹ *
        Real.exp (∑ k : Fin (w.n + 1),
          (turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) *
            Real.log |x - stripPrevertex (scaleWalk w β) k|) := by
  let z : Fin (w.n + 1) → ℝ := fun k => stripPrevertex (scaleWalk w β) k
  let e : Fin (w.n + 1) → ℝ := fun k => turningExponent (scaleWalk w β) k
  let e0 : Fin (w.n + 1) → ℝ := fun k => zerothTurningExp w.n k
  have hpos : ∀ k : Fin (w.n + 1), 0 < |x - z k| := fun k => abs_pos.mpr (sub_ne_zero.mpr (hx_ne k))
  have hsplit : ∀ k : Fin (w.n + 1),
      |x - z k| ^ e k = |x - z k| ^ e0 k * |x - z k| ^ (e k - e0 k) :=
    fun k => by
      rw [← Real.rpow_add (hpos k), add_sub_cancel]
  rw [stripDensity_def]
  change ∏ k : Fin (w.n + 1), |x - z k| ^ e k = _
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have h_inv : ∏ k : Fin (w.n + 1), |x - z k| ^ e0 k = (Real.sqrt (x * (1 - x)))⁻¹ := by
    have h0 : (Finset.univ : Finset (Fin (w.n + 1))) =
        insert 0 (insert (Fin.last w.n) (Finset.univ.erase 0 |>.erase (Fin.last w.n))) := by
      ext k; simp [Finset.mem_insert, Finset.mem_erase]; tauto
    have hne : (0 : Fin (w.n + 1)) ≠ Fin.last w.n := fun h => by
      have hv := congrArg Fin.val h
      exact w.hn.ne (by simpa using hv)
    have h_not_0 : (0 : Fin (w.n + 1)) ∉
        insert (Fin.last w.n) ((Finset.univ.erase 0).erase (Fin.last w.n)) := by simp [hne]
    have h_not_last : Fin.last w.n ∉ (Finset.univ.erase 0).erase (Fin.last w.n) := by simp
    rw [h0, Finset.prod_insert h_not_0, Finset.prod_insert h_not_last]
    have h_rest : ∏ k ∈ (Finset.univ.erase 0).erase (Fin.last w.n), |x - z k| ^ e0 k = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkn : k ≠ Fin.last w.n := (Finset.mem_erase.mp hk).1
      have hexp : e0 k = 0 := by
        dsimp [e0, zerothTurningExp]
        exact ite_eq_right_iff.mpr fun h => absurd h (not_or.mpr ⟨hk0, hkn⟩)
      rw [hexp, Real.rpow_zero]
    have hz0 : z 0 = 0 := stripPrevertex_zero (scaleWalk w β)
    have hzn : z (Fin.last w.n) = 1 := stripPrevertex_last (scaleWalk w β)
    have he0 : e0 0 = (-1 / 2 : ℝ) := by simp [e0, zerothTurningExp]
    have hen : e0 (Fin.last w.n) = (-1 / 2 : ℝ) := by simp [e0, zerothTurningExp]
    rw [h_rest, mul_one, hz0, hzn, he0, hen, sub_zero, abs_of_pos hx.1, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hx.2)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.1.le,
      Real.rpow_neg (sub_pos.mpr hx.2).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← mul_inv, ← Real.sqrt_mul hx.1.le]
  have h_exp : ∏ k : Fin (w.n + 1), |x - z k| ^ (e k - e0 k) =
      Real.exp (∑ k : Fin (w.n + 1), (e k - e0 k) * Real.log |x - z k|) := by
    have hrpow : ∀ k : Fin (w.n + 1),
        |x - z k| ^ (e k - e0 k) = Real.exp ((e k - e0 k) * Real.log |x - z k|) := fun k => by
      rw [Real.rpow_def_of_pos (hpos k), mul_comm]
    simp_rw [hrpow, Real.exp_sum]
  rw [h_inv, h_exp]

/-- Uniform pointwise `O(|β|)` estimate for `stripDensity (scaleWalk w β) x - (√(x(1 - x)))⁻¹`
valid for all `|β| ≤ smallBetaRadius w` and `x ∈ (0, 1) \ {z_k(β)}`. -/
theorem stripDensity_sub_invSqrt_pointwise_bound (w : BridgeWalk) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℝ, |β| ≤ smallBetaRadius w →
      ∀ x ∈ Ioo (0 : ℝ) 1, (∀ k : Fin (w.n + 1), x ≠ stripPrevertex (scaleWalk w β) k) →
        |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
          K * |β| *
            (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ) +
              ∑ k : Fin (w.n + 1), |x - stripPrevertex (scaleWalk w β) k| ^ (-1 / 2 : ℝ)) := by
  let N : ℝ := (w.n : ℝ) + 1
  have hS_nonneg : 0 ≤ walkSlopeBound w := walkSlopeBound_nonneg w
  have hN_nonneg : 0 ≤ N := by positivity
  refine ⟨Real.sqrt 2 * (32 / Real.pi) * walkSlopeBound w * N * (N + 2),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (by norm_num) Real.pi_pos.le)) hS_nonneg) hN_nonneg) (by positivity), ?_⟩
  intro β hβ x hx hx_ne
  let z : Fin (w.n + 1) → ℝ := fun k => stripPrevertex (scaleWalk w β) k
  let δ : Fin (w.n + 1) → ℝ := fun k => turningExponent (scaleWalk w β) k - zerothTurningExp w.n k
  let u : ℝ := ∑ k : Fin (w.n + 1), δ k * Real.log |x - z k|
  have hlog : ∀ k : Fin (w.n + 1),
      0 ≤ -Real.log |x - z k| ∧ -Real.log |x - z k| ≤ 16 * |x - z k| ^ (-1 / 16 : ℝ) := fun k => by
    have hz_mem := stripPrevertex_mem_Icc (scaleWalk w β) k
    have hpos : 0 < |x - z k| := abs_pos.mpr (sub_ne_zero.mpr (hx_ne k))
    have hle1 : |x - z k| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hz_mem.1],
      by linarith [hx.1, hz_mem.2]⟩
    exact neg_log_le_rpow hpos hle1
  have hu_abs : |u| ≤ (32 / Real.pi) * walkSlopeBound w * |β| *
      ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) := by
    have hc_nonneg : 0 ≤ (2 / Real.pi) * walkSlopeBound w * |β| :=
      mul_nonneg (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hS_nonneg) (abs_nonneg β)
    calc |u| ≤ ∑ k : Fin (w.n + 1), |δ k * Real.log (|x - z k|)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (w.n + 1), |δ k| * (-Real.log |x - z k|) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, ← abs_neg (Real.log |x - z k|), abs_of_nonneg (hlog k).1]
      _ ≤ ∑ k : Fin (w.n + 1),
            ((2 / Real.pi) * walkSlopeBound w * |β|) * (16 * |x - z k| ^ (-1 / 16 : ℝ)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul (abs_turningExponent_scale_sub_le w β k) (hlog k).2 (hlog k).1 hc_nonneg
      _ = ((2 / Real.pi) * walkSlopeBound w * |β| * 16) *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (32 / Real.pi) * walkSlopeBound w * |β| *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) := by ring
  have hexp_bound : Real.exp (max u 0) ≤ ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) := by
    let α : ℝ := 1 / (16 * N)
    have hu_le : u ≤ ∑ k : Fin (w.n + 1), α * (-Real.log |x - z k|) := by
      calc u ≤ ∑ k : Fin (w.n + 1), |δ k| * (-Real.log |x - z k|) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc δ k * Real.log |x - z k| = (-δ k) * (-Real.log |x - z k|) := by ring
              _ ≤ |δ k| * (-Real.log |x - z k|) :=
                  mul_le_mul_of_nonneg_right (neg_le_abs _) (hlog k).1
        _ ≤ ∑ k : Fin (w.n + 1), α * (-Real.log |x - z k|) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
              (abs_turningExponent_scale_sub_small w hβ k) (hlog k).1
    have hsum_nonneg : 0 ≤ ∑ k : Fin (w.n + 1), α * (-Real.log |x - z k|) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hlog k).1
    have hmax_le : max u 0 ≤ ∑ k : Fin (w.n + 1), (-α) * Real.log |x - z k| := by
      simpa [mul_neg, neg_mul] using max_le hu_le hsum_nonneg
    calc Real.exp (max u 0)
        ≤ Real.exp (∑ k : Fin (w.n + 1), (-α) * Real.log |x - z k|) :=
          Real.exp_le_exp.mpr hmax_le
      _ = ∏ k : Fin (w.n + 1), |x - z k| ^ (-α) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hpos : 0 < |x - z k| := abs_pos.mpr (sub_ne_zero.mpr (hx_ne k))
          rw [Real.rpow_def_of_pos hpos, mul_comm]
      _ ≤ ∑ k : Fin (w.n + 1), (|x - z k| ^ (-α)) ^ (w.n + 1) := by
          simpa using prod_le_sum_rpow (fun k : Fin (w.n + 1) => |x - z k| ^ (-α))
            (fun k => Real.rpow_nonneg (abs_nonneg _) _)
      _ = ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1
          have hN_ne : N ≠ 0 := by positivity
          have hn_cast : ((w.n + 1 : ℕ) : ℝ) = N := by push_cast [N]; ring
          rw [hn_cast]
          dsimp [α]
          field_simp [hN_ne]
  have hsum_sq : (∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ)) ^ 2 ≤
      N * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (w.n + 1))))
      (f := fun k => |x - z k| ^ (-1 / 16 : ℝ))
    have hcard : ((Finset.univ : Finset (Fin (w.n + 1))).card : ℝ) = N := by
      simp [N]
    rw [hcard] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hprod_split : (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) *
      (∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ)) ≤
      N * (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ)) +
        2 * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : Fin (w.n + 1),
        (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) * |x - z k| ^ (-1 / 8 : ℝ) ≤
          (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ)) + 2 * |x - z k| ^ (-1 / 2 : ℝ) := fun k => by
      have h1 := mul_le_rpow_four_thirds_add_pow_four
        (Real.rpow_nonneg hx.1.le (-1 / 2 : ℝ))
        (Real.rpow_nonneg (abs_nonneg (x - z k)) (-1 / 8 : ℝ))
      have h2 := mul_le_rpow_four_thirds_add_pow_four
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) (-1 / 2 : ℝ))
        (Real.rpow_nonneg (abs_nonneg (x - z k)) (-1 / 8 : ℝ))
      rw [← Real.rpow_mul hx.1.le] at h1
      rw [← Real.rpow_mul (sub_nonneg.mpr hx.2.le)] at h2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)] at h1 h2
      norm_num at h1 h2
      rw [add_mul]
      simpa only [neg_div] using (add_le_add h1 h2).trans_eq (by ring)
    calc ∑ k : Fin (w.n + 1),
          (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) * |x - z k| ^ (-1 / 8 : ℝ)
        ≤ ∑ k : Fin (w.n + 1),
            ((x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ)) + 2 * |x - z k| ^ (-1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = N * (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ)) +
            2 * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          have hN_cast : ((w.n + 1 : ℕ) : ℝ) = N := by push_cast [N]; ring
          rw [hN_cast]
  have hcomb : N * (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ)) +
      2 * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ) ≤
      (N + 2) * (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ) +
        ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) := by
    have hA : 0 ≤ x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ) :=
      add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    have hB : 0 ≤ ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
    nlinarith [hA, hB, hN_nonneg]
  have hsqrt_inv : (Real.sqrt (x * (1 - x)))⁻¹ ≥ 0 := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [stripDensity_eq_invSqrt_mul_exp w β hx hx_ne]
  have hdiff_eq : (Real.sqrt (x * (1 - x)))⁻¹ * Real.exp u - (Real.sqrt (x * (1 - x)))⁻¹ =
      (Real.sqrt (x * (1 - x)))⁻¹ * (Real.exp u - 1) := by ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg hsqrt_inv]
  have hC1_nonneg : 0 ≤ (32 / Real.pi) * walkSlopeBound w * |β| :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hS_nonneg) (abs_nonneg β)
  have hS1_nonneg : 0 ≤ ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
  have hstep1 : |Real.exp u - 1| ≤
      (32 / Real.pi) * walkSlopeBound w * |β| * N * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ) :=
    calc |Real.exp u - 1|
        ≤ |u| * Real.exp (max u 0) := abs_exp_sub_one_le' u
      _ ≤ ((32 / Real.pi) * walkSlopeBound w * |β| *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ)) *
            (∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ)) :=
          mul_le_mul hu_abs hexp_bound (Real.exp_pos _).le (mul_nonneg hC1_nonneg hS1_nonneg)
      _ = (32 / Real.pi) * walkSlopeBound w * |β| *
            (∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 16 : ℝ)) ^ 2 := by ring
      _ ≤ (32 / Real.pi) * walkSlopeBound w * |β| *
            (N * ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq hC1_nonneg
      _ = (32 / Real.pi) * walkSlopeBound w * |β| * N *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ) := by ring
  have hC2_nonneg : 0 ≤ Real.sqrt 2 * (32 / Real.pi) * walkSlopeBound w * |β| * N :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (by norm_num) Real.pi_pos.le)) hS_nonneg) (abs_nonneg β)) hN_nonneg
  calc (Real.sqrt (x * (1 - x)))⁻¹ * |Real.exp u - 1|
      ≤ (Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ))) *
          ((32 / Real.pi) * walkSlopeBound w * |β| * N *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ)) :=
        mul_le_mul (invSqrt_mul_one_sub_le hx.1 hx.2) hstep1 (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)))
    _ = (Real.sqrt 2 * (32 / Real.pi) * walkSlopeBound w * |β| * N) *
          ((x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) *
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 8 : ℝ)) := by ring
    _ ≤ (Real.sqrt 2 * (32 / Real.pi) * walkSlopeBound w * |β| * N) *
          ((N + 2) * (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ) +
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hprod_split.trans hcomb) hC2_nonneg
    _ = Real.sqrt 2 * (32 / Real.pi) * walkSlopeBound w * N * (N + 2) * |β| *
          (x ^ (-2 / 3 : ℝ) + (1 - x) ^ (-2 / 3 : ℝ) +
            ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) := by ring

theorem intervalIntegrable_invSqrt_01 :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 1 := by
  have hp1 : IntervalIntegrable (fun x : ℝ => |x - 0| ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
  have hp2 : IntervalIntegrable (fun x : ℝ => |x - 1| ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
  refine IntervalIntegrable.mono_fun ((hp1.add hp2).const_mul (Real.sqrt 2)) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp only [sub_self, mul_zero, Real.sqrt_zero, inv_zero, norm_zero]
      positivity
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (by positivity)]
      calc (Real.sqrt (x * (1 - x)))⁻¹
          ≤ Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) :=
            invSqrt_mul_one_sub_le hx.1 hx1
        _ = Real.sqrt 2 * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)) := by
            rw [sub_zero, abs_of_pos hx.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hx1)]

theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hsi : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have heq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
      rw [heq]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hf_ext : (fun x => f i x + ∑ j ∈ s, f j x) =
        fun x => ∑ j ∈ insert i s, f j x := by
      ext x; simp only [Finset.sum_insert hi]
    rw [← hf_ext, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Quantitative subinterval `L¹` bound for `stripDensity (scaleWalk w β) - (√(x(1 - x)))⁻¹`
and `stripDensity (scaleWalk w β)` over any `[a, b] ⊆ [0, 1]`. -/
theorem integral_stripDensity_sub_invSqrt_le (w : BridgeWalk) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 < M₂ ∧ ∀ β : ℝ, |β| ≤ smallBetaRadius w →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
            M₁ * |β| * (b - a) ^ (1 / 3 : ℝ)) ∧
          (∫ x in a..b, stripDensity (scaleWalk w β) x ≤ M₂ * (b - a) ^ (1 / 3 : ℝ)) := by
  obtain ⟨K, hK_nonneg, hK⟩ := stripDensity_sub_invSqrt_pointwise_bound w
  let N : ℝ := (w.n : ℝ) + 1
  let M₁ : ℝ := K * (12 + 4 * N)
  let M₂ : ℝ := M₁ * smallBetaRadius w + 8 * Real.sqrt 2
  have hM1_nonneg : 0 ≤ M₁ := mul_nonneg hK_nonneg (by positivity)
  have hM2_pos : 0 < M₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hM1_nonneg (smallBetaRadius_pos w).le) (by positivity)
  refine ⟨M₁, M₂, hM1_nonneg, hM2_pos, ?_⟩
  intro β hβ a b ha0 hab hb1
  let z : Fin (w.n + 1) → ℝ := fun k => stripPrevertex (scaleWalk w β) k
  have hsub_uIcc : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact fun x hx => ⟨ha0.trans hx.1, hx.2.trans hb1⟩
  have hinv_int : IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume a b :=
    intervalIntegrable_invSqrt_01.mono_set hsub_uIcc
  have hden_int : IntervalIntegrable (stripDensity (scaleWalk w β)) volume a b :=
    intervalIntegrable_stripDensity (scaleWalk w β) a b
  have h_ae : ∀ᵐ x ∂volume, x ∈ Icc a b →
      x ∈ Ioo (0 : ℝ) 1 ∧ (∀ k : Fin (w.n + 1), x ≠ z k) := by
    let S : Set ℝ := {a, b} ∪ Set.range z
    have hfin : S.Finite := ((Set.finite_singleton a).union (Set.finite_singleton b)).union
      (Set.finite_range _)
    have hnull : volume S = 0 := hfin.measure_zero volume
    have hae_not : ∀ᵐ x ∂volume, x ∉ S := by
      have hset : {x : ℝ | ¬ x ∉ S} = S := by ext x; simp
      rw [ae_iff, hset]
      exact hnull
    filter_upwards [hae_not] with x hx hmem
    have hxa : x ≠ a := fun h => hx (Or.inl (Or.inl h))
    have hxb : x ≠ b := fun h => hx (Or.inl (Or.inr h))
    have hxk : ∀ k, x ≠ z k := fun k h => hx (Or.inr ⟨k, h.symm⟩)
    exact ⟨⟨lt_of_le_of_lt ha0 (lt_of_le_of_ne hmem.1 hxa.symm),
      lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hxb) hb1⟩, hxk⟩
  let G : ℝ → ℝ := fun x => K * |β| *
    (|x - 0| ^ (-2 / 3 : ℝ) + |x - 1| ^ (-2 / 3 : ℝ) +
      ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ))
  have hG_int : IntervalIntegrable G volume a b := by
    have h1 : IntervalIntegrable (fun x : ℝ => |x - 0| ^ (-2 / 3 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 0) (by norm_num) a b
    have h2 : IntervalIntegrable (fun x : ℝ => |x - 1| ^ (-2 / 3 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 1) (by norm_num) a b
    have h3 : IntervalIntegrable
        (fun x : ℝ => ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) volume a b := by
      have heq : (fun x : ℝ => ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) =
          ∑ k : Fin (w.n + 1), (fun x : ℝ => |x - z k| ^ (-1 / 2 : ℝ)) := by ext x; simp
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ fun k _ =>
        intervalIntegrable_abs_sub_rpow (p := z k) (by norm_num : (-1 : ℝ) < -1 / 2) a b
    exact ((h1.add h2).add h3).const_mul _
  have hdiff_le_G : ∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
      ∫ x in a..b, G x := by
    refine intervalIntegral.integral_mono_ae_restrict hab (hden_int.sub hinv_int).abs hG_int ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr h_ae] with x hx
    obtain ⟨hx01, hxk⟩ := hx
    have hbd := hK β hβ x hx01 hxk
    dsimp [G, z] at hbd ⊢
    rwa [sub_zero, abs_of_pos hx01.1, abs_sub_comm x 1, abs_of_pos (sub_pos.mpr hx01.2)]
  have hba_le1 : b - a ≤ 1 := by linarith
  have hba_half_le : (b - a) ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 3 : ℝ) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with heq | hpos
    · rw [← heq]; norm_num
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hba_le1 (by norm_num)
  have hG_bound : ∫ x in a..b, G x ≤ M₁ * |β| * (b - a) ^ (1 / 3 : ℝ) := by
    have h1 : IntervalIntegrable (fun x : ℝ => |x - 0| ^ (-2 / 3 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 0) (by norm_num) a b
    have h2 : IntervalIntegrable (fun x : ℝ => |x - 1| ^ (-2 / 3 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 1) (by norm_num) a b
    have h3 : ∀ k : Fin (w.n + 1), IntervalIntegrable
        (fun x : ℝ => |x - z k| ^ (-1 / 2 : ℝ)) volume a b := fun k =>
      intervalIntegrable_abs_sub_rpow (p := z k) (by norm_num) a b
    have hsum_int : ∫ x in a..b, (|x - 0| ^ (-2 / 3 : ℝ) + |x - 1| ^ (-2 / 3 : ℝ) +
        ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) =
        (∫ x in a..b, |x - 0| ^ (-2 / 3 : ℝ)) + (∫ x in a..b, |x - 1| ^ (-2 / 3 : ℝ)) +
          ∑ k : Fin (w.n + 1), ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ) := by
      have hsum_h3 : IntervalIntegrable
          (fun x => ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) volume a b := by
        have heq : (fun x : ℝ => ∑ k : Fin (w.n + 1), |x - z k| ^ (-1 / 2 : ℝ)) =
            ∑ k : Fin (w.n + 1), (fun x : ℝ => |x - z k| ^ (-1 / 2 : ℝ)) := by ext x; simp
        rw [heq]
        exact IntervalIntegrable.sum Finset.univ fun k _ => h3 k
      rw [intervalIntegral.integral_add (h1.add h2) hsum_h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral_finset_sum' Finset.univ _ fun k _ => h3 k]
    have hb1' : ∫ x in a..b, |x - 0| ^ (-2 / 3 : ℝ) ≤ 6 * (b - a) ^ (1 / 3 : ℝ) := by
      have h := integral_abs_sub_rpow_le (z := (0 : ℝ)) (α := -2 / 3)
        (by norm_num) (by norm_num) hab
      rw [show (-2 / 3 + 1 : ℝ) = 1 / 3 by norm_num,
        show (2 / (1 / 3 : ℝ) : ℝ) = 6 by norm_num] at h
      exact h
    have hb2' : ∫ x in a..b, |x - 1| ^ (-2 / 3 : ℝ) ≤ 6 * (b - a) ^ (1 / 3 : ℝ) := by
      have h := integral_abs_sub_rpow_le (z := (1 : ℝ)) (α := -2 / 3)
        (by norm_num) (by norm_num) hab
      rw [show (-2 / 3 + 1 : ℝ) = 1 / 3 by norm_num,
        show (2 / (1 / 3 : ℝ) : ℝ) = 6 by norm_num] at h
      exact h
    have hb3' : ∀ k : Fin (w.n + 1),
        ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ) ≤ 4 * (b - a) ^ (1 / 3 : ℝ) := fun k => by
      have h := integral_abs_sub_rpow_le (z := z k) (α := -1 / 2)
        (by norm_num) (by norm_num) hab
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
        show (2 / (1 / 2 : ℝ) : ℝ) = 4 by norm_num] at h
      calc ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ)
          ≤ 4 * (b - a) ^ (1 / 2 : ℝ) := h
        _ ≤ 4 * (b - a) ^ (1 / 3 : ℝ) := by linarith
    have hN_cast : ((w.n + 1 : ℕ) : ℝ) = N := by push_cast [N]; ring
    have hsum_le : (∫ x in a..b, |x - 0| ^ (-2 / 3 : ℝ)) + (∫ x in a..b, |x - 1| ^ (-2 / 3 : ℝ)) +
        ∑ k : Fin (w.n + 1), ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ) ≤
        (12 + 4 * N) * (b - a) ^ (1 / 3 : ℝ) := by
      have hsum_k : ∑ k : Fin (w.n + 1), ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ) ≤
          4 * N * (b - a) ^ (1 / 3 : ℝ) := by
        calc ∑ k : Fin (w.n + 1), ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ)
            ≤ ∑ _k : Fin (w.n + 1), (4 * (b - a) ^ (1 / 3 : ℝ)) :=
              Finset.sum_le_sum fun k _ => hb3' k
          _ = ((Finset.univ : Finset (Fin (w.n + 1))).card : ℝ) *
                (4 * (b - a) ^ (1 / 3 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * N * (b - a) ^ (1 / 3 : ℝ) := by
              rw [Finset.card_fin, hN_cast]; ring
      linarith [hb1', hb2', hsum_k]
    calc ∫ x in a..b, G x
        = K * |β| * ((∫ x in a..b, |x - 0| ^ (-2 / 3 : ℝ)) +
            (∫ x in a..b, |x - 1| ^ (-2 / 3 : ℝ)) +
            ∑ k : Fin (w.n + 1), ∫ x in a..b, |x - z k| ^ (-1 / 2 : ℝ)) := by
          dsimp [G]; rw [intervalIntegral.integral_const_mul, hsum_int]
      _ ≤ K * |β| * ((12 + 4 * N) * (b - a) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hK_nonneg (abs_nonneg β))
      _ = M₁ * |β| * (b - a) ^ (1 / 3 : ℝ) := by dsimp [M₁]; ring
  have hI1 : ∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
      M₁ * |β| * (b - a) ^ (1 / 3 : ℝ) := hdiff_le_G.trans hG_bound
  refine ⟨hI1, ?_⟩
  have hinv_le : ∫ x in a..b, (Real.sqrt (x * (1 - x)))⁻¹ ≤
      8 * Real.sqrt 2 * (b - a) ^ (1 / 3 : ℝ) := by
    have hp1 : IntervalIntegrable (fun x : ℝ => |x - 0| ^ (-1 / 2 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 0) (by norm_num) a b
    have hp2 : IntervalIntegrable (fun x : ℝ => |x - 1| ^ (-1 / 2 : ℝ)) volume a b :=
      intervalIntegrable_abs_sub_rpow (p := 1) (by norm_num) a b
    have hmono : ∫ x in a..b, (Real.sqrt (x * (1 - x)))⁻¹ ≤
        ∫ x in a..b, Real.sqrt 2 * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict hab hinv_int ((hp1.add hp2).const_mul _) ?_
      filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr h_ae] with x hx
      obtain ⟨hx01, _⟩ := hx
      calc (Real.sqrt (x * (1 - x)))⁻¹
          ≤ Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) :=
            invSqrt_mul_one_sub_le hx01.1 hx01.2
        _ = Real.sqrt 2 * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)) := by
            rw [sub_zero, abs_of_pos hx01.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hx01.2)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hp1 hp2] at hmono
    have ha1 : ∫ x in a..b, |x - 0| ^ (-1 / 2 : ℝ) ≤ 4 * (b - a) ^ (1 / 2 : ℝ) := by
      have h := integral_abs_sub_rpow_le (z := (0 : ℝ)) (α := -1 / 2)
        (by norm_num) (by norm_num) hab
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
        show (2 / (1 / 2 : ℝ) : ℝ) = 4 by norm_num] at h
      exact h
    have ha2 : ∫ x in a..b, |x - 1| ^ (-1 / 2 : ℝ) ≤ 4 * (b - a) ^ (1 / 2 : ℝ) := by
      have h := integral_abs_sub_rpow_le (z := (1 : ℝ)) (α := -1 / 2)
        (by norm_num) (by norm_num) hab
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
        show (2 / (1 / 2 : ℝ) : ℝ) = 4 by norm_num] at h
      exact h
    have hsum_ab : (∫ x in a..b, |x - 0| ^ (-1 / 2 : ℝ)) +
        (∫ x in a..b, |x - 1| ^ (-1 / 2 : ℝ)) ≤ 8 * (b - a) ^ (1 / 3 : ℝ) := by
      linarith [ha1, ha2, hba_half_le]
    calc ∫ x in a..b, (Real.sqrt (x * (1 - x)))⁻¹
        ≤ Real.sqrt 2 * ((∫ x in a..b, |x - 0| ^ (-1 / 2 : ℝ)) +
            (∫ x in a..b, |x - 1| ^ (-1 / 2 : ℝ))) := hmono
      _ ≤ Real.sqrt 2 * (8 * (b - a) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ab (Real.sqrt_nonneg _)
      _ = 8 * Real.sqrt 2 * (b - a) ^ (1 / 3 : ℝ) := by ring
  have hsplit_le : ∫ x in a..b, stripDensity (scaleWalk w β) x ≤
      (∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹|) +
        (∫ x in a..b, (Real.sqrt (x * (1 - x)))⁻¹) := by
    have hle_pt : ∀ x, stripDensity (scaleWalk w β) x ≤
        |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| +
          (Real.sqrt (x * (1 - x)))⁻¹ := fun x => by
      linarith [le_abs_self (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)]
    calc ∫ x in a..b, stripDensity (scaleWalk w β) x
        ≤ ∫ x in a..b, (|stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| +
            (Real.sqrt (x * (1 - x)))⁻¹) :=
          intervalIntegral.integral_mono hab hden_int ((hden_int.sub hinv_int).abs.add hinv_int)
            hle_pt
      _ = (∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹|) +
            (∫ x in a..b, (Real.sqrt (x * (1 - x)))⁻¹) :=
          intervalIntegral.integral_add (hden_int.sub hinv_int).abs hinv_int
  calc ∫ x in a..b, stripDensity (scaleWalk w β) x
      ≤ M₁ * |β| * (b - a) ^ (1 / 3 : ℝ) + 8 * Real.sqrt 2 * (b - a) ^ (1 / 3 : ℝ) :=
        hsplit_le.trans (add_le_add hI1 hinv_le)
    _ ≤ M₁ * smallBetaRadius w * (b - a) ^ (1 / 3 : ℝ) +
          8 * Real.sqrt 2 * (b - a) ^ (1 / 3 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ hM1_nonneg)
          (Real.rpow_nonneg (sub_nonneg.mpr hab) (1 / 3 : ℝ))) le_rfl
    _ = M₂ * (b - a) ^ (1 / 3 : ℝ) := by dsimp [M₂]; ring

/-! ## Section 3: Uniform Prevertex Separation and O(|β|) Stability -/

theorem sum_subinterval_integral_stripDensity {w : BridgeWalk} (β : ℝ) (k : Fin (w.n + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
      ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
          (stripPrevertex (scaleWalk w β) j.succ),
        stripDensity (scaleWalk w β) x =
      ∫ x in (0 : ℝ)..(stripPrevertex (scaleWalk w β) k), stripDensity (scaleWalk w β) x := by
  let z : Fin (w.n + 1) → ℝ := fun i => stripPrevertex (scaleWalk w β) i
  have hgen : ∀ k : Fin (w.n + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
        ∫ x in (z j.castSucc)..(z j.succ), stripDensity (scaleWalk w β) x =
      ∫ x in (0 : ℝ)..(z k), stripDensity (scaleWalk w β) x := by
    intro k
    induction k using Fin.inductionOn with
    | zero =>
      have hz0 : z 0 = 0 := stripPrevertex_zero (scaleWalk w β)
      simp [hz0]
    | @succ k' ih =>
      have hs_eq : Finset.univ.filter (fun j : Fin w.n => j.val < k'.succ.val) =
          insert k' (Finset.univ.filter fun j : Fin w.n => j.val < k'.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.ext_iff]
        omega
      have hk'_not : k' ∉ Finset.univ.filter (fun j : Fin w.n => j.val < k'.val) := by simp
      rw [hs_eq, Finset.sum_insert hk'_not]
      simp only [Fin.val_castSucc] at ih
      rw [ih, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stripDensity (scaleWalk w β) 0 (z k'.castSucc))
        (intervalIntegrable_stripDensity (scaleWalk w β) (z k'.castSucc) (z k'.succ))
  exact hgen k

theorem sum_univ_integral_stripDensity (w : BridgeWalk) (β : ℝ) :
    ∑ j : Fin w.n,
      ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
          (stripPrevertex (scaleWalk w β) j.succ),
        stripDensity (scaleWalk w β) x =
      ∫ x in (0 : ℝ)..1, stripDensity (scaleWalk w β) x := by
  let z : Fin (w.n + 1) → ℝ := fun i => stripPrevertex (scaleWalk w β) i
  have huniv : (Finset.univ : Finset (Fin w.n)) =
      Finset.univ.filter (fun j : Fin w.n => j.val < (Fin.last w.n).val) := by
    ext j; simp
  have hzn : z (Fin.last w.n) = 1 := stripPrevertex_last (scaleWalk w β)
  calc ∑ j : Fin w.n,
        ∫ x in (z j.castSucc)..(z j.succ), stripDensity (scaleWalk w β) x
      = ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < (Fin.last w.n).val),
          ∫ x in (z j.castSucc)..(z j.succ), stripDensity (scaleWalk w β) x := by rw [← huniv]
    _ = ∫ x in (0 : ℝ)..(z (Fin.last w.n)), stripDensity (scaleWalk w β) x :=
        sum_subinterval_integral_stripDensity β (Fin.last w.n)
    _ = ∫ x in (0 : ℝ)..1, stripDensity (scaleWalk w β) x := by rw [hzn]

private lemma sum_arcLength_prefix_sub_t_le (w : BridgeWalk) {β : ℝ}
    (hβ : |β| ≤ smallBetaRadius w) (k : Fin (w.n + 1)) :
    0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
        (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - w.t k ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
        (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - w.t k ≤
        (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := by
  let s : Finset (Fin w.n) := Finset.univ.filter fun j => j.val < k.val
  have ht_gen : ∀ k' : Fin (w.n + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k'.val),
        (w.t j.succ - w.t j.castSucc) = w.t k' := by
    intro k'
    induction k' using Fin.inductionOn with
    | zero => simp [w.ht0]
    | @succ m ih =>
      have hs_eq : Finset.univ.filter (fun j : Fin w.n => j.val < m.succ.val) =
          insert m (Finset.univ.filter fun j : Fin w.n => j.val < m.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.ext_iff]
        omega
      have hm_not : m ∉ Finset.univ.filter (fun j : Fin w.n => j.val < m.val) := by simp
      rw [hs_eq, Finset.sum_insert hm_not]
      simp only [Fin.val_castSucc] at ih
      rw [ih]
      ring
  have ht_sum : ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) = w.t k := ht_gen k
  have hdiff : ∑ j ∈ s,
        (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - w.t k =
      ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
        (Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - 1) := by
    rw [← ht_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  have hterm : ∀ j : Fin w.n,
      0 ≤ Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - 1 ∧
        Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - 1 ≤
          (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := fun j => by
    let y : ℝ := walkSlope (scaleWalk w β) j
    have hy1 : 1 ≤ Real.sqrt (1 + y ^ 2) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg y))
    have hsq_id : (Real.sqrt (1 + y ^ 2) - 1) * (Real.sqrt (1 + y ^ 2) + 1) = y ^ 2 := by
      nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ 1 + y ^ 2)]
    have hy_le : |y| ≤ |β| * walkSlopeBound w := by
      dsimp [y]
      rw [walkSlope_scaleWalk, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_walkSlope_le w j) (abs_nonneg β)
    have hy_sq : y ^ 2 ≤ (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := by
      calc y ^ 2 = |y| * |y| := by rw [← sq_abs, sq]
        _ ≤ (|β| * walkSlopeBound w) * (smallBetaRadius w * walkSlopeBound w) := by
            refine mul_le_mul hy_le ?_ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (walkSlopeBound_nonneg w))
            exact hy_le.trans (mul_le_mul_of_nonneg_right hβ (walkSlopeBound_nonneg w))
        _ = (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := by ring
    refine ⟨sub_nonneg.mpr hy1, ?_⟩
    calc Real.sqrt (1 + y ^ 2) - 1
        ≤ (Real.sqrt (1 + y ^ 2) - 1) * (Real.sqrt (1 + y ^ 2) + 1) := by nlinarith [hy1]
      _ = y ^ 2 := hsq_id
      _ ≤ (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := hy_sq
  have hsum_le1 : ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) ≤ 1 := by
    rw [ht_sum]
    exact (w.ht.monotone (Fin.le_last k)).trans_eq w.htn
  refine ⟨Finset.sum_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (w.t_castSucc_lt_succ j).le) (hterm j).1, ?_⟩
  have hrhs_nonneg : 0 ≤ (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| :=
    mul_nonneg (mul_nonneg (smallBetaRadius_pos w).le (sq_nonneg (walkSlopeBound w)))
      (abs_nonneg β)
  calc ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
          (Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - 1)
      ≤ ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
          ((smallBetaRadius w * walkSlopeBound w ^ 2) * |β|) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hterm j).2 (sub_nonneg.mpr (w.t_castSucc_lt_succ j).le)
    _ = (∑ j ∈ s, (w.t j.succ - w.t j.castSucc)) *
          ((smallBetaRadius w * walkSlopeBound w ^ 2) * |β|) := by rw [← Finset.sum_mul]
    _ ≤ 1 * ((smallBetaRadius w * walkSlopeBound w ^ 2) * |β|) :=
        mul_le_mul_of_nonneg_right hsum_le1 hrhs_nonneg
    _ = (smallBetaRadius w * walkSlopeBound w ^ 2) * |β| := one_mul _

theorem stripPrevertex_integral_scale_eq (w : BridgeWalk) (β : ℝ) (j : Fin w.n) :
    (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) =
      stripScaleFactor (scaleWalk w β) *
        ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
            (stripPrevertex (scaleWalk w β) j.succ),
          stripDensity (scaleWalk w β) x :=
  stripPrevertex_integral_eq (scaleWalk w β) j

/-- Uniform lower/upper scale-factor bounds, uniform prevertex gap `δ_z ≤ z_{j+1}(β) - z_j(β)`,
and uniform `(b - a)^{1/3}` subinterval integral bounds for small `|β|`. -/
theorem exists_smallBeta_uniform_bounds (w : BridgeWalk) :
    ∃ β₀ ∈ Ioo (0 : ℝ) (smallBetaRadius w),
      ∃ C_min C_max δ_z M_int : ℝ,
        0 < C_min ∧ 0 < δ_z ∧ 0 < M_int ∧
        (∀ β : ℝ, |β| ≤ β₀ →
          C_min ≤ stripScaleFactor (scaleWalk w β) ∧
          stripScaleFactor (scaleWalk w β) ≤ C_max ∧
          (∀ j : Fin w.n,
            δ_z ≤ stripPrevertex (scaleWalk w β) j.succ -
              stripPrevertex (scaleWalk w β) j.castSucc) ∧
          (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
            ∫ x in a..b, stripDensity (scaleWalk w β) x ≤ M_int * (b - a) ^ (1 / 3 : ℝ))) := by
  obtain ⟨M₁, M₂, hM1_nonneg, hM2_pos, hI⟩ := integral_stripDensity_sub_invSqrt_le w
  let β₀ : ℝ := min (smallBetaRadius w / 2) (Real.pi / (2 * (M₁ + 1)))
  have hβ0_pos : 0 < β₀ := lt_min (half_pos (smallBetaRadius_pos w)) (by positivity)
  have hβ0_lt : β₀ < smallBetaRadius w :=
    (min_le_left _ _).trans_lt (half_lt_self (smallBetaRadius_pos w))
  let L_max : ℝ := 1 + smallBetaRadius w * (smallBetaRadius w * walkSlopeBound w ^ 2)
  let C_min : ℝ := 1 / (3 * Real.pi / 2)
  let C_max : ℝ := L_max / (Real.pi / 2)
  let t_min : ℝ := Finset.univ.inf' ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩
    (fun j : Fin w.n => w.t j.succ - w.t j.castSucc)
  have ht_min_pos : 0 < t_min :=
    (Finset.lt_inf'_iff (H := ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩)).mpr fun j _ =>
      sub_pos.mpr (w.t_castSucc_lt_succ j)
  have hL_max_pos : 0 < L_max :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (smallBetaRadius_pos w).le
        (mul_nonneg (smallBetaRadius_pos w).le (sq_nonneg (walkSlopeBound w))))
  have hC_min_pos : 0 < C_min := div_pos zero_lt_one (by positivity)
  have hC_max_pos : 0 < C_max := div_pos hL_max_pos (half_pos Real.pi_pos)
  let δ_z : ℝ := (t_min / (C_max * M₂)) ^ (3 : ℕ)
  have hδ_z_pos : 0 < δ_z := pow_pos (div_pos ht_min_pos (mul_pos hC_max_pos hM2_pos)) 3
  refine ⟨β₀, ⟨hβ0_pos, hβ0_lt⟩, C_min, C_max, δ_z, M₂,
    hC_min_pos, hδ_z_pos, hM2_pos, ?_⟩
  intro β hβ
  have hβ_rad : |β| ≤ smallBetaRadius w := hβ.trans hβ0_lt.le
  let I : ℝ := ∫ x in (0 : ℝ)..1, stripDensity (scaleWalk w β) x
  have hI_diff : |I - Real.pi| ≤ M₁ * |β| := by
    have hinv_pi : ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
      have hf1 : flatStripMap 1 = 1 := by
        rw [flatStripMap_def, Real.sqrt_one, Real.arcsin_one]; field_simp [Real.pi_ne_zero]
      rw [intervalIntegral_invSqrt_eq_pi_flatStripMap ⟨zero_le_one, le_rfl⟩, hf1, mul_one]
    have hden_int := intervalIntegrable_stripDensity (scaleWalk w β) 0 1
    have hsub := intervalIntegral.integral_sub hden_int intervalIntegrable_invSqrt_01
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
      (a := 0) (b := 1) zero_le_one
    rw [hsub, hinv_pi] at habs
    have hb := (hI β hβ_rad 0 1 le_rfl zero_le_one le_rfl).1
    rw [sub_zero, Real.one_rpow, mul_one] at hb
    exact habs.trans hb
  have hM1β : M₁ * |β| ≤ Real.pi / 2 := by
    have h1 : |β| ≤ Real.pi / (2 * (M₁ + 1)) := hβ.trans (min_le_right _ _)
    calc M₁ * |β| ≤ (M₁ + 1) * (Real.pi / (2 * (M₁ + 1))) :=
          mul_le_mul (by linarith) h1 (abs_nonneg β) (by positivity)
      _ = Real.pi / 2 := by field_simp [Real.pi_ne_zero, (by linarith : (0 : ℝ) < M₁ + 1).ne']
  have hI_lo : Real.pi / 2 ≤ I := by linarith [(abs_le.mp hI_diff).1]
  have hI_hi : I ≤ 3 * Real.pi / 2 := by linarith [(abs_le.mp hI_diff).2]
  have hL_eq : ∑ j : Fin w.n,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) =
      stripScaleFactor (scaleWalk w β) * I := by
    calc ∑ j : Fin w.n,
          (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
        = ∑ j : Fin w.n, stripScaleFactor (scaleWalk w β) *
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x :=
          Finset.sum_congr rfl fun j _ => stripPrevertex_integral_scale_eq w β j
      _ = stripScaleFactor (scaleWalk w β) * ∑ j : Fin w.n,
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x := (Finset.mul_sum _ _ _).symm
      _ = stripScaleFactor (scaleWalk w β) * I := by
          rw [sum_univ_integral_stripDensity w β]
  have hL_bd : 1 ≤ stripScaleFactor (scaleWalk w β) * I ∧
      stripScaleFactor (scaleWalk w β) * I ≤ L_max := by
    have huniv : (Finset.univ : Finset (Fin w.n)) =
        Finset.univ.filter (fun j : Fin w.n => j.val < (Fin.last w.n).val) := by ext j; simp
    have hpre := sum_arcLength_prefix_sub_t_le w hβ_rad (Fin.last w.n)
    have htn : w.t (Fin.last w.n) = 1 := w.htn
    rw [← huniv, htn] at hpre
    rw [← hL_eq]
    refine ⟨by linarith [hpre.1], ?_⟩
    calc ∑ j : Fin w.n, (w.t j.succ - w.t j.castSucc) *
            Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
        ≤ 1 + smallBetaRadius w * walkSlopeBound w ^ 2 * |β| := by linarith [hpre.2]
      _ ≤ 1 + smallBetaRadius w * walkSlopeBound w ^ 2 * smallBetaRadius w :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ_rad
            (mul_nonneg (smallBetaRadius_pos w).le (sq_nonneg (walkSlopeBound w))))
      _ = L_max := by dsimp [L_max]; ring
  have hC_lo : C_min ≤ stripScaleFactor (scaleWalk w β) := by
    rw [show C_min = 1 / (3 * Real.pi / 2) from rfl,
      div_le_iff₀ (by positivity : 0 < 3 * Real.pi / 2)]
    calc 1 ≤ stripScaleFactor (scaleWalk w β) * I := hL_bd.1
      _ ≤ stripScaleFactor (scaleWalk w β) * (3 * Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hI_hi (stripScaleFactor_pos _).le
  have hC_hi : stripScaleFactor (scaleWalk w β) ≤ C_max := by
    rw [show C_max = L_max / (Real.pi / 2) from rfl, le_div_iff₀ (by positivity : 0 < Real.pi / 2)]
    calc stripScaleFactor (scaleWalk w β) * (Real.pi / 2)
        ≤ stripScaleFactor (scaleWalk w β) * I :=
          mul_le_mul_of_nonneg_left hI_lo (stripScaleFactor_pos _).le
      _ ≤ L_max := hL_bd.2
  refine ⟨hC_lo, hC_hi, fun j => ?_, fun a b ha0 hab hb1 => (hI β hβ_rad a b ha0 hab hb1).2⟩
  let za := stripPrevertex (scaleWalk w β) j.castSucc
  let zb := stripPrevertex (scaleWalk w β) j.succ
  have hza0 : 0 ≤ za := (stripPrevertex_mem_Icc (scaleWalk w β) j.castSucc).1
  have hzab : za ≤ zb := (stripPrevertex_castSucc_lt_succ (scaleWalk w β) j).le
  have hzb1 : zb ≤ 1 := (stripPrevertex_mem_Icc (scaleWalk w β) j.succ).2
  have hj_int : (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) =
      stripScaleFactor (scaleWalk w β) * ∫ x in za..zb, stripDensity (scaleWalk w β) x :=
    stripPrevertex_integral_scale_eq w β j
  have ht_ge : t_min ≤ (w.t j.succ - w.t j.castSucc) *
      Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) := by
    have h1 : t_min ≤ w.t j.succ - w.t j.castSucc :=
      Finset.inf'_le (fun j : Fin w.n => w.t j.succ - w.t j.castSucc) (Finset.mem_univ j)
    have hsq : 1 ≤ Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact h1.trans (le_mul_of_one_le_right (sub_nonneg.mpr (w.t_castSucc_lt_succ j).le) hsq)
  have hsub_le : stripScaleFactor (scaleWalk w β) * ∫ x in za..zb, stripDensity (scaleWalk w β) x ≤
      C_max * M₂ * (zb - za) ^ (1 / 3 : ℝ) :=
    calc stripScaleFactor (scaleWalk w β) * ∫ x in za..zb, stripDensity (scaleWalk w β) x
        ≤ C_max * (M₂ * (zb - za) ^ (1 / 3 : ℝ)) :=
          mul_le_mul hC_hi (hI β hβ_rad za zb hza0 hzab hzb1).2
            (intervalIntegral.integral_nonneg hzab fun _ _ => stripDensity_nonneg _ _)
            hC_max_pos.le
      _ = C_max * M₂ * (zb - za) ^ (1 / 3 : ℝ) := by ring
  have hrpow_lo : t_min / (C_max * M₂) ≤ (zb - za) ^ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ (mul_pos hC_max_pos hM2_pos)]
    calc t_min
        ≤ (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) := ht_ge
      _ = stripScaleFactor (scaleWalk w β) * ∫ x in za..zb, stripDensity (scaleWalk w β) x :=
          hj_int
      _ ≤ C_max * M₂ * (zb - za) ^ (1 / 3 : ℝ) := hsub_le
      _ = (zb - za) ^ (1 / 3 : ℝ) * (C_max * M₂) := by ring
  have hpow3 := pow_le_pow_left₀
    (div_nonneg ht_min_pos.le (mul_pos hC_max_pos hM2_pos).le) hrpow_lo 3
  have hrpow3 : ((zb - za) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = zb - za := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hzab)]
    norm_num
  rwa [hrpow3] at hpow3

private lemma abs_sub_le_pi_div_two_mul_abs_flatStripMap_sub {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |u - v| ≤ (Real.pi / 2) * |flatStripMap u - flatStripMap v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (flatStripMap u) (flatStripMap v)]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hcont : ContinuousOn flatStripMap (Icc u v) := by
    rw [funext flatStripMap_def]
    exact (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Ioo u v,
      HasDerivAt flatStripMap (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ x := fun x hx =>
    hasDerivAt_flatStripMap ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope flatStripMap
    (fun x => (Real.pi * Real.sqrt (x * (1 - x)))⁻¹) hlt hcont hderiv
  have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu.1 hc.1, lt_of_lt_of_le hc.2 hv.2⟩
  have hprod_pos : 0 < c * (1 - c) := mul_pos hc01.1 (sub_pos.mpr hc01.2)
  have hprod_le : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
  have hsqrt_le : Real.sqrt (c * (1 - c)) ≤ 1 / 2 := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq h14
  have hsqrt_pos : 0 < Real.sqrt (c * (1 - c)) := Real.sqrt_pos.mpr hprod_pos
  have hden_pos : 0 < Real.pi * Real.sqrt (c * (1 - c)) := mul_pos Real.pi_pos hsqrt_pos
  have hden_le : Real.pi * Real.sqrt (c * (1 - c)) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hvu_pos : 0 < v - u := sub_pos.mpr hlt
  have heq_slope : flatStripMap v - flatStripMap u =
      (v - u) * (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ := by
    have h1 : (flatStripMap v - flatStripMap u) / (v - u) =
        (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ := hslope.symm
    rw [← h1, mul_div_cancel₀ _ hvu_pos.ne']
  have hinv_ge : 2 / Real.pi ≤ (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ := by
    rw [← one_div, div_le_div_iff₀ Real.pi_pos hden_pos]
    nlinarith [Real.pi_pos, hden_le]
  have hnonneg : 0 ≤ flatStripMap v - flatStripMap u := by
    rw [heq_slope]
    exact mul_nonneg hvu_pos.le (inv_nonneg.mpr hden_pos.le)
  have hlow : (2 / Real.pi) * (v - u) ≤ flatStripMap v - flatStripMap u := by
    rw [heq_slope, mul_comm (v - u) _]
    exact mul_le_mul_of_nonneg_right hinv_ge hvu_pos.le
  rw [abs_sub_comm u v, abs_of_pos hvu_pos, abs_sub_comm (flatStripMap u) (flatStripMap v),
    abs_of_nonneg hnonneg]
  rw [show Real.pi / 2 = (2 / Real.pi)⁻¹ by field_simp [Real.pi_ne_zero]]
  rw [← le_div_iff₀' (by positivity : 0 < 2 / Real.pi)] at hlow
  calc v - u ≤ (flatStripMap v - flatStripMap u) / (2 / Real.pi) := hlow
    _ = (2 / Real.pi)⁻¹ * (flatStripMap v - flatStripMap u) := by ring

/-- Quantitative `O(|β|)` bounds `|π * C(β) - 1| ≤ M * |β|` and
`|z_k(β) - zerothPrevertex w k| ≤ M * |β|` for small `|β|`. -/
theorem exists_smallBeta_isBigO_bound (w : BridgeWalk) :
    ∃ β₀ ∈ Ioo (0 : ℝ) (smallBetaRadius w), ∃ M : ℝ, 0 ≤ M ∧ ∀ β : ℝ, |β| ≤ β₀ →
      |Real.pi * stripScaleFactor (scaleWalk w β) - 1| ≤ M * |β| ∧
        ∀ k : Fin (w.n + 1),
          |stripPrevertex (scaleWalk w β) k - zerothPrevertex w k| ≤ M * |β| := by
  obtain ⟨β₀, hβ0_mem, _, _, _, M_int, _, _, hM_int_pos, hU⟩ :=
    exists_smallBeta_uniform_bounds w
  obtain ⟨M₁, _, hM1_nonneg, _, hI⟩ := integral_stripDensity_sub_invSqrt_le w
  let β₁ : ℝ := min β₀ (Real.pi / (2 * (M₁ + 1)))
  have hβ1_pos : 0 < β₁ := lt_min hβ0_mem.1 (by positivity)
  have hβ1_lt : β₁ < smallBetaRadius w := (min_le_left _ _).trans_lt hβ0_mem.2
  let C_L : ℝ := smallBetaRadius w * walkSlopeBound w ^ 2
  have hCL_nonneg : 0 ≤ C_L := mul_nonneg (smallBetaRadius_pos w).le (sq_nonneg _)
  let M_C : ℝ := (2 / Real.pi) * (Real.pi * C_L + M₁)
  have hMC_nonneg : 0 ≤ M_C :=
    mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
      (add_nonneg (mul_nonneg Real.pi_pos.le hCL_nonneg) hM1_nonneg)
  let M_flat : ℝ := Real.pi⁻¹ * (M_C * M_int + M₁) + C_L
  let M : ℝ := max M_C ((Real.pi / 2) * M_flat)
  refine ⟨β₁, ⟨hβ1_pos, hβ1_lt⟩, M, hMC_nonneg.trans (le_max_left _ _), ?_⟩
  intro β hβ
  have hβ_rad : |β| ≤ smallBetaRadius w := hβ.trans hβ1_lt.le
  have hβ0_le : |β| ≤ β₀ := hβ.trans (min_le_left _ _)
  obtain ⟨_, _, _, hsub⟩ := hU β hβ0_le
  let I : ℝ := ∫ x in (0 : ℝ)..1, stripDensity (scaleWalk w β) x
  have hinv_pi : ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
    have hf1 : flatStripMap 1 = 1 := by
      rw [flatStripMap_def, Real.sqrt_one, Real.arcsin_one]; field_simp [Real.pi_ne_zero]
    rw [intervalIntegral_invSqrt_eq_pi_flatStripMap ⟨zero_le_one, le_rfl⟩, hf1, mul_one]
  have hI_diff : |I - Real.pi| ≤ M₁ * |β| := by
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
      (a := 0) (b := 1) zero_le_one
    rw [intervalIntegral.integral_sub (intervalIntegrable_stripDensity _ 0 1)
      intervalIntegrable_invSqrt_01, hinv_pi] at habs
    have hb := (hI β hβ_rad 0 1 le_rfl zero_le_one le_rfl).1
    rw [sub_zero, Real.one_rpow, mul_one] at hb
    exact habs.trans hb
  have hM1β : M₁ * |β| ≤ Real.pi / 2 := by
    have h1 : |β| ≤ Real.pi / (2 * (M₁ + 1)) := hβ.trans (min_le_right _ _)
    calc M₁ * |β| ≤ (M₁ + 1) * (Real.pi / (2 * (M₁ + 1))) :=
          mul_le_mul (by linarith) h1 (abs_nonneg β) (by positivity)
      _ = Real.pi / 2 := by field_simp [Real.pi_ne_zero, (by linarith : (0 : ℝ) < M₁ + 1).ne']
  have hI_ge : Real.pi / 2 ≤ I := by linarith [(abs_le.mp hI_diff).1]
  have hI_pos : 0 < I := lt_of_lt_of_le (half_pos Real.pi_pos) hI_ge
  have hL_eq : ∑ j : Fin w.n,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) =
      stripScaleFactor (scaleWalk w β) * I := by
    calc ∑ j : Fin w.n,
          (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
        = ∑ j : Fin w.n, stripScaleFactor (scaleWalk w β) *
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x :=
          Finset.sum_congr rfl fun j _ => stripPrevertex_integral_scale_eq w β j
      _ = stripScaleFactor (scaleWalk w β) * ∑ j : Fin w.n,
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x := (Finset.mul_sum _ _ _).symm
      _ = stripScaleFactor (scaleWalk w β) * I := by
          rw [sum_univ_integral_stripDensity w β]
  have hL_bd : |stripScaleFactor (scaleWalk w β) * I - 1| ≤ C_L * |β| := by
    have huniv : (Finset.univ : Finset (Fin w.n)) =
        Finset.univ.filter (fun j : Fin w.n => j.val < (Fin.last w.n).val) := by ext j; simp
    have hpre := sum_arcLength_prefix_sub_t_le w hβ_rad (Fin.last w.n)
    have htn : w.t (Fin.last w.n) = 1 := w.htn
    rw [← huniv, htn, hL_eq] at hpre
    exact abs_le.mpr ⟨by linarith [hpre.1], hpre.2⟩
  have hC_bd : |Real.pi * stripScaleFactor (scaleWalk w β) - 1| ≤ M_C * |β| := by
    have hid : Real.pi * stripScaleFactor (scaleWalk w β) - 1 =
        (Real.pi * (stripScaleFactor (scaleWalk w β) * I - 1) + (Real.pi - I)) / I := by
      field_simp [hI_pos.ne']
      ring
    rw [hid, abs_div, abs_of_pos hI_pos]
    have hnum_nonneg : 0 ≤ Real.pi * (C_L * |β|) + M₁ * |β| :=
      add_nonneg (mul_nonneg Real.pi_pos.le (mul_nonneg hCL_nonneg (abs_nonneg β)))
        (mul_nonneg hM1_nonneg (abs_nonneg β))
    calc |Real.pi * (stripScaleFactor (scaleWalk w β) * I - 1) + (Real.pi - I)| / I
        ≤ (Real.pi * |stripScaleFactor (scaleWalk w β) * I - 1| + |I - Real.pi|) / I := by
          refine div_le_div_of_nonneg_right ?_ hI_pos.le
          calc |Real.pi * (stripScaleFactor (scaleWalk w β) * I - 1) + (Real.pi - I)|
              ≤ |Real.pi * (stripScaleFactor (scaleWalk w β) * I - 1)| + |Real.pi - I| :=
                abs_add_le _ _
            _ = Real.pi * |stripScaleFactor (scaleWalk w β) * I - 1| + |I - Real.pi| := by
                rw [abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm Real.pi I]
      _ ≤ (Real.pi * (C_L * |β|) + M₁ * |β|) / (Real.pi / 2) :=
          div_le_div₀ hnum_nonneg
            (add_le_add (mul_le_mul_of_nonneg_left hL_bd Real.pi_pos.le) hI_diff)
            (half_pos Real.pi_pos) hI_ge
      _ = M_C * |β| := by dsimp [M_C]; field_simp [Real.pi_ne_zero]
  refine ⟨hC_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg β)), fun k => ?_⟩
  let z_k : ℝ := stripPrevertex (scaleWalk w β) k
  let s : Finset (Fin w.n) := Finset.univ.filter fun j => j.val < k.val
  have hz_mem : z_k ∈ Icc (0 : ℝ) 1 := stripPrevertex_mem_Icc (scaleWalk w β) k
  have hLk_eq : ∑ j ∈ s,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) =
      stripScaleFactor (scaleWalk w β) * ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x := by
    calc ∑ j ∈ s,
          (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
        = ∑ j ∈ s, stripScaleFactor (scaleWalk w β) *
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x :=
          Finset.sum_congr rfl fun j _ => stripPrevertex_integral_scale_eq w β j
      _ = stripScaleFactor (scaleWalk w β) * ∑ j ∈ s,
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x := (Finset.mul_sum _ _ _).symm
      _ = stripScaleFactor (scaleWalk w β) *
            ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x := by
          rw [sum_subinterval_integral_stripDensity β k]
  have hLk_bd : |stripScaleFactor (scaleWalk w β) *
      (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) - w.t k| ≤ C_L * |β| := by
    have hpre := sum_arcLength_prefix_sub_t_le w hβ_rad k
    change 0 ≤ ∑ j ∈ s, _ - w.t k ∧ ∑ j ∈ s, _ - w.t k ≤ C_L * |β| at hpre
    rw [hLk_eq] at hpre
    exact abs_le.mpr ⟨by linarith [hpre.1], hpre.2⟩
  have hzk_rpow : (z_k - 0) ^ (1 / 3 : ℝ) ≤ 1 := by
    rw [sub_zero]
    exact Real.rpow_le_one hz_mem.1 hz_mem.2 (by norm_num)
  have hden_zk : 0 ≤ ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x ∧
      ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x ≤ M_int := by
    refine ⟨intervalIntegral.integral_nonneg hz_mem.1 fun _ _ => stripDensity_nonneg _ _, ?_⟩
    calc ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x
        ≤ M_int * (z_k - 0) ^ (1 / 3 : ℝ) := hsub 0 z_k le_rfl hz_mem.1 hz_mem.2
      _ ≤ M_int * 1 := mul_le_mul_of_nonneg_left hzk_rpow hM_int_pos.le
      _ = M_int := mul_one _
  have hdiff_zk : |∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ -
      stripDensity (scaleWalk w β) x)| ≤ M₁ * |β| := by
    have hinv_zk : IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 z_k := by
      refine intervalIntegrable_invSqrt_01.mono_set ?_
      rw [uIcc_of_le hz_mem.1, uIcc_of_le zero_le_one]
      exact fun x hx => ⟨hx.1, hx.2.trans hz_mem.2⟩
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => (Real.sqrt (x * (1 - x)))⁻¹ - stripDensity (scaleWalk w β) x)
      (a := 0) (b := z_k) hz_mem.1
    have heq_abs : (fun x => |(Real.sqrt (x * (1 - x)))⁻¹ - stripDensity (scaleWalk w β) x|) =
        (fun x => |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹|) := by
      ext x; exact abs_sub_comm _ _
    rw [heq_abs] at habs
    calc |∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ - stripDensity (scaleWalk w β) x)|
        ≤ ∫ x in (0 : ℝ)..z_k, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| :=
          habs
      _ ≤ M₁ * |β| * (z_k - 0) ^ (1 / 3 : ℝ) := (hI β hβ_rad 0 z_k le_rfl hz_mem.1 hz_mem.2).1
      _ ≤ M₁ * |β| * 1 :=
          mul_le_mul_of_nonneg_left hzk_rpow (mul_nonneg hM1_nonneg (abs_nonneg β))
      _ = M₁ * |β| := mul_one _
  have hflat_bd : |flatStripMap z_k - flatStripMap (zerothPrevertex w k)| ≤ M_flat * |β| := by
    rw [flatStripMap_zerothPrevertex w k]
    have hsplit : Real.pi * (flatStripMap z_k -
        stripScaleFactor (scaleWalk w β) * ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) =
        (1 - Real.pi * stripScaleFactor (scaleWalk w β)) *
          (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) +
        ∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ - stripDensity (scaleWalk w β) x) := by
      have hinv_zk :
          IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 z_k := by
        refine intervalIntegrable_invSqrt_01.mono_set ?_
        rw [uIcc_of_le hz_mem.1, uIcc_of_le zero_le_one]
        exact fun x hx => ⟨hx.1, hx.2.trans hz_mem.2⟩
      rw [intervalIntegral.integral_sub hinv_zk (intervalIntegrable_stripDensity _ 0 z_k),
        intervalIntegral_invSqrt_eq_pi_flatStripMap hz_mem]
      ring
    have hpi_diff : |flatStripMap z_k - stripScaleFactor (scaleWalk w β) *
        ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x| ≤
        Real.pi⁻¹ * (M_C * M_int + M₁) * |β| := by
      have h1 : |Real.pi * (flatStripMap z_k - stripScaleFactor (scaleWalk w β) *
          ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x)| ≤ (M_C * M_int + M₁) * |β| := by
        rw [hsplit]
        calc |(1 - Real.pi * stripScaleFactor (scaleWalk w β)) *
              (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) +
              ∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ -
                stripDensity (scaleWalk w β) x)|
            ≤ |(1 - Real.pi * stripScaleFactor (scaleWalk w β)) *
                (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x)| +
              |∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ -
                stripDensity (scaleWalk w β) x)| := abs_add_le _ _
          _ = |Real.pi * stripScaleFactor (scaleWalk w β) - 1| *
                |∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x| +
              |∫ x in (0 : ℝ)..z_k, ((Real.sqrt (x * (1 - x)))⁻¹ -
                stripDensity (scaleWalk w β) x)| := by
                rw [abs_mul, abs_sub_comm 1 (Real.pi * stripScaleFactor (scaleWalk w β))]
          _ ≤ (M_C * |β|) * M_int + M₁ * |β| := by
                refine add_le_add (mul_le_mul hC_bd ?_ (abs_nonneg _)
                  (mul_nonneg hMC_nonneg (abs_nonneg β))) hdiff_zk
                rw [abs_of_nonneg hden_zk.1]
                exact hden_zk.2
          _ = (M_C * M_int + M₁) * |β| := by ring
      rw [abs_mul, abs_of_pos Real.pi_pos] at h1
      calc |flatStripMap z_k - stripScaleFactor (scaleWalk w β) *
            ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x|
          ≤ ((M_C * M_int + M₁) * |β|) / Real.pi := (le_div_iff₀' Real.pi_pos).mpr h1
        _ = Real.pi⁻¹ * (M_C * M_int + M₁) * |β| := by ring
    calc |flatStripMap z_k - w.t k|
        = |(flatStripMap z_k - stripScaleFactor (scaleWalk w β) *
            ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) +
            (stripScaleFactor (scaleWalk w β) *
              (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) - w.t k)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |flatStripMap z_k - stripScaleFactor (scaleWalk w β) *
            ∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x| +
            |stripScaleFactor (scaleWalk w β) *
              (∫ x in (0 : ℝ)..z_k, stripDensity (scaleWalk w β) x) - w.t k| := abs_add_le _ _
      _ ≤ Real.pi⁻¹ * (M_C * M_int + M₁) * |β| + C_L * |β| := add_le_add hpi_diff hLk_bd
      _ = M_flat * |β| := by dsimp [M_flat]; ring
  calc |z_k - zerothPrevertex w k|
      ≤ (Real.pi / 2) * |flatStripMap z_k - flatStripMap (zerothPrevertex w k)| :=
        abs_sub_le_pi_div_two_mul_abs_flatStripMap_sub hz_mem (zerothPrevertex_mem_Icc w k)
    _ ≤ (Real.pi / 2) * (M_flat * |β|) := mul_le_mul_of_nonneg_left hflat_bd (by positivity)
    _ = ((Real.pi / 2) * M_flat) * |β| := by ring
    _ ≤ M * |β| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg β)

end Papers.arxiv_2312_17705
