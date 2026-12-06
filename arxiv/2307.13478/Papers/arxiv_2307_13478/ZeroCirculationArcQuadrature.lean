module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_13478.ZeroCirculationQuadrature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Certified Arc-Length Quadrature and Node Check Helpers (`arXiv:2307.13478v1`, Section 2.1)

Secant upper bounds and Euclidean chord lower bounds for graph arc length, node-wise algebraic
profile/slope enclosures from `checkQNode`, and assembly of the certified 3-decimal-place bounds
for `zeroSumIslandArcLength` and `2 * zeroSumIslandArcLength + √3`.
-/

public section

namespace Papers.arxiv_2307_13478

open Real MeasureTheory Filter Topology

lemma sqrt_one_add_sq_le_secant {a b s : ℝ} (hab : a < b) (has : a ≤ s) (hsb : s ≤ b) :
    Real.sqrt (1 + s ^ 2) ≤
      ((b - s) * Real.sqrt (1 + a ^ 2) + (s - a) * Real.sqrt (1 + b ^ 2)) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [le_div_iff₀ hba]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hcs : 1 + a * b ≤ Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) := by
    by_cases hneg : 1 + a * b ≤ 0
    · exact le_trans hneg (by positivity)
    · push Not at hneg
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (a - b)]
  have hsq1 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hsqs : (Real.sqrt (1 + s ^ 2) * (b - a)) ^ 2 = (1 + s ^ 2) * (b - a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdiff : ((b - s) * Real.sqrt (1 + a ^ 2) + (s - a) * Real.sqrt (1 + b ^ 2)) ^ 2 -
      (Real.sqrt (1 + s ^ 2) * (b - a)) ^ 2 =
      2 * (b - s) * (s - a) * (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) - (1 + a * b)) := by
    rw [hsqs]
    linear_combination (b - s) ^ 2 * hsq1 + (s - a) ^ 2 * hsq2
  have hnonneg : 0 ≤ 2 * (b - s) * (s - a) *
      (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) - (1 + a * b)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hsb)) (sub_nonneg.mpr has))
      (sub_nonneg.mpr hcs)
  linarith

lemma arc_secant_upper {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_anti : StrictAntiOn f' (Set.Icc a b))
    {a_s b_s r_a r_b D_hi : ℝ} (hs_lt : a_s < b_s)
    (hs0 : a_s ≤ -f' a) (hs1 : -f' b ≤ b_s)
    (hra : Real.sqrt (1 + a_s ^ 2) ≤ r_a) (hrb : Real.sqrt (1 + b_s ^ 2) ≤ r_b)
    (hr_le : r_a ≤ r_b) (hD : f a - f b ≤ D_hi) :
    ∫ y in a..b, Real.sqrt (1 + (f' y) ^ 2) ≤
      ((b_s * (b - a) - D_hi) * r_a + (D_hi - a_s * (b - a)) * r_b) / (b_s - a_s) := by
  have hint_arc : IntervalIntegrable (fun y ↦ Real.sqrt (1 + (f' y) ^ 2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact ((continuousOn_const.add (hf'_cont.pow 2)).sqrt).integrableOn_Icc
  let g : ℝ → ℝ := fun y ↦
    ((b_s - (-f' y)) * r_a + ((-f' y) - a_s) * r_b) / (b_s - a_s)
  have hint_g : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    have hc : ContinuousOn g (Set.Icc a b) := by
      dsimp [g]
      exact (((continuousOn_const.sub hf'_cont.neg).mul continuousOn_const).add
        ((hf'_cont.neg.sub continuousOn_const).mul continuousOn_const)).div_const _
    exact hc.integrableOn_Icc
  have hmono : ∫ y in a..b, Real.sqrt (1 + (f' y) ^ 2) ≤ ∫ y in a..b, g y := by
    refine intervalIntegral.integral_mono_on hab.le hint_arc hint_g fun y hy ↦ ?_
    have hy0 : a_s ≤ -f' y := by
      rcases eq_or_lt_of_le hy.1 with rfl | hay
      · exact hs0
      · exact hs0.trans (neg_le_neg (hf'_anti ⟨le_rfl, hab.le⟩ hy hay).le)
    have hy1 : -f' y ≤ b_s := by
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · exact hs1
      · exact (neg_le_neg (hf'_anti hy ⟨hab.le, le_rfl⟩ hyb).le).trans hs1
    have hsec := sqrt_one_add_sq_le_secant hs_lt hy0 hy1
    have hlin : Real.sqrt (1 + (f' y) ^ 2) = Real.sqrt (1 + (-f' y) ^ 2) := by ring_nf
    rw [hlin]
    refine hsec.trans ?_
    dsimp [g]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs_lt).le
    refine add_le_add (mul_le_mul_of_nonneg_left hra (sub_nonneg.mpr hy1))
      (mul_le_mul_of_nonneg_left hrb (sub_nonneg.mpr hy0))
  have hint_negf' : IntervalIntegrable (fun y ↦ -f' y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hf'_cont.neg.integrableOn_Icc
  have hftc : (∫ y in a..b, -f' y) = f a - f b := by
    have hd : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun t ↦ -f t) (-f' y) y := by
      intro y hy
      rw [Set.uIcc_of_le hab.le] at hy
      exact (hf_deriv y hy).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_negf']
    ring
  have hg_eq : (∫ y in a..b, g y) =
      ((b_s * (b - a) - (f a - f b)) * r_a + ((f a - f b) - a_s * (b - a)) * r_b) /
        (b_s - a_s) := by
    have hg_fun : g = fun y ↦
        (b_s * r_a - a_s * r_b) / (b_s - a_s) +
          ((r_b - r_a) / (b_s - a_s)) * (-f' y) := by
      ext y
      dsimp [g]
      have hne : b_s - a_s ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
      field_simp [hne]
      ring
    rw [hg_fun, intervalIntegral.integral_add intervalIntegrable_const
      (hint_negf'.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hftc, smul_eq_mul]
    have hne : b_s - a_s ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
    field_simp [hne]
    ring
  refine hmono.trans ?_
  rw [hg_eq]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs_lt).le
  nlinarith [sub_nonneg.mpr hr_le, hD]

/-- Euclidean chord lower bound: for any $C^1$ curve $(f(y), y)$ on $[a, b]$, the arc length
$\int_a^b \sqrt{1 + (f'(y))^2}\,dy$ is at least the Euclidean chord length
$\sqrt{(f(b) - f(a))^2 + (b - a)^2}$. -/
lemma chord_le_graph_arcLength {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.uIcc a b)) :
    Real.sqrt ((f b - f a) ^ 2 + (b - a) ^ 2) ≤
      ∫ y in a..b, Real.sqrt (1 + (f' y) ^ 2) := by
  set u := f b - f a
  set v := b - a
  set L := Real.sqrt (u ^ 2 + v ^ 2)
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hint_lin : IntervalIntegrable (fun y ↦ u * f' y + v) volume a b := by
    have hc : ContinuousOn (fun y ↦ u * f' y + v) (Set.uIcc a b) :=
      (continuousOn_const.mul hf'_cont).add continuousOn_const
    exact hc.intervalIntegrable
  have hint_arc : IntervalIntegrable (fun y ↦ Real.sqrt (1 + (f' y) ^ 2)) volume a b :=
    ((continuousOn_const.add (hf'_cont.pow 2)).sqrt).intervalIntegrable
  have hftc : (∫ y in a..b, (u * f' y + v)) = u ^ 2 + v ^ 2 := by
    have hg_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ u * f t + v * t) (u * f' y + v) y := by
      intro y hy
      have h1 := ((hf_deriv y hy).const_mul u).add ((hasDerivAt_id y).const_mul v)
      convert h1 using 1
      · ext t; simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_lin]
    dsimp [u, v]
    ring
  have hmono : (∫ y in a..b, (u * f' y + v)) ≤
      ∫ y in a..b, L * Real.sqrt (1 + (f' y) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hint_lin (hint_arc.const_mul L) fun y _ ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hL_nonneg (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u - v * f' y)]
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with hzero | hpos
  · have hL0 : L = 0 := by
      dsimp [L]
      rw [← hzero, Real.sqrt_zero]
    rw [hL0]
    exact intervalIntegral.integral_nonneg hab (fun _ _ ↦ Real.sqrt_nonneg _)
  · have hL_pos : 0 < L := Real.sqrt_pos.mpr hpos
    have hL_sq : L * L = u ^ 2 + v ^ 2 := Real.mul_self_sqrt hpos.le
    rw [← hL_sq] at hmono
    exact le_of_mul_le_mul_left hmono hL_pos

private lemma sqrt_one_add_sq_le_of_int {s r : ℤ} (hr : 0 ≤ r) (hsq : qS ^ 2 + s ^ 2 ≤ r ^ 2) :
    Real.sqrt ((1 : ℝ) + ((s : ℝ) / qS) ^ 2) ≤ (r : ℝ) / qS := by
  have hSpos : (0 : ℝ) < (qS : ℝ) := by norm_num [qS_eq]
  have hrR : (0 : ℝ) ≤ (r : ℝ) / qS := div_nonneg (by exact_mod_cast hr) hSpos.le
  refine Real.sqrt_le_iff.mpr ⟨hrR, ?_⟩
  have hsqR : (qS : ℝ) ^ 2 + (s : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by exact_mod_cast hsq
  have hS : (qS : ℝ) ≠ 0 := hSpos.ne'
  rw [div_pow, div_pow]
  have h1 : (1 : ℝ) + (s : ℝ) ^ 2 / (qS : ℝ) ^ 2 =
      ((qS : ℝ) ^ 2 + (s : ℝ) ^ 2) / (qS : ℝ) ^ 2 := by
    field_simp [hS]
  rw [h1]
  exact div_le_div_of_nonneg_right hsqR (by positivity)

lemma node_profileSq_bounds (n : IslandNode) (hn : checkQNode n = true)
    {y E c f2 : ℝ} (hy_eq : y = (n.yn : ℝ) / qY) (hc : c = (E + 1) / (E - 1))
    (hE_lo : (n.elo : ℝ) / qSE ≤ E) (hE_hi : E ≤ (n.ehi : ℝ) / qSE)
    (hf2 : f2 = -y ^ 2 + y * c - 1 / 4) :
    ((n.flo : ℝ) / qS) ^ 2 ≤ f2 ∧ f2 ≤ ((n.fhi : ℝ) / qS) ^ 2 := by
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hn
  rcases hn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyn_pos, _⟩, helo_gt⟩, helo_le⟩, _⟩, _⟩,
    hprof_lo⟩, hprof_hi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hSE : (0 : ℝ) < qSE := by norm_num [qSE_eq]
  have hY : (0 : ℝ) < qY := by norm_num [qY_eq]
  have hS : (0 : ℝ) < qS := by norm_num [qS_eq]
  have hy_pos : 0 < y := by
    rw [hy_eq]
    exact div_pos (by exact_mod_cast hyn_pos) hY
  have helo_gtR : 1 < (n.elo : ℝ) / qSE := by
    rw [one_lt_div hSE]
    exact_mod_cast helo_gt
  have hE_gt : 1 < E := lt_of_lt_of_le helo_gtR hE_lo
  have hehi_gtR : 1 < (n.ehi : ℝ) / qSE :=
    lt_of_lt_of_le helo_gtR (div_le_div_of_nonneg_right (by exact_mod_cast helo_le) hSE.le)
  let cLo : ℝ := ((n.ehi : ℝ) / qSE + 1) / ((n.ehi : ℝ) / qSE - 1)
  let cHi : ℝ := ((n.elo : ℝ) / qSE + 1) / ((n.elo : ℝ) / qSE - 1)
  have hcLo_le : cLo ≤ c := by
    rw [hc]
    dsimp [cLo]
    rw [div_le_div_iff₀ (sub_pos.mpr hehi_gtR) (sub_pos.mpr hE_gt)]
    nlinarith
  have hc_le_cHi : c ≤ cHi := by
    rw [hc]
    dsimp [cHi]
    rw [div_le_div_iff₀ (sub_pos.mpr hE_gt) (sub_pos.mpr helo_gtR)]
    nlinarith
  constructor
  · have hZ : ((4 * qY ^ 2 * n.flo ^ 2 +
        (4 * n.yn ^ 2 + qY ^ 2) * qS ^ 2) * (n.ehi - qSE) : ℝ) ≤
        4 * n.yn * qY * qS ^ 2 * (n.ehi + qSE) := by
      exact_mod_cast hprof_lo
    have hsq : ((n.flo : ℝ) / qS) ^ 2 ≤ -y ^ 2 + y * cLo - 1 / 4 := by
      rw [← sub_nonneg]
      have hrew : (-y ^ 2 + y * cLo - 1 / 4) - ((n.flo : ℝ) / qS) ^ 2 =
          ((4 * (n.yn : ℝ) * qY * qS ^ 2 * (n.ehi + qSE)) -
            (4 * qY ^ 2 * (n.flo : ℝ) ^ 2 +
              (4 * (n.yn : ℝ) ^ 2 + qY ^ 2) * qS ^ 2) * (n.ehi - qSE)) /
            (4 * qY ^ 2 * qS ^ 2 * ((n.ehi : ℝ) - qSE)) := by
        have hehi_ne : (n.ehi : ℝ) - qSE ≠ 0 := by
          have : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
          linarith
        rw [hy_eq]
        dsimp [cLo]
        field_simp [hY.ne', hS.ne', hSE.ne', hehi_ne]
        ring
      have hpos_den : 0 < 4 * (qY : ℝ) ^ 2 * qS ^ 2 * ((n.ehi : ℝ) - qSE) := by
        have h1 : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
        positivity
      rw [hrew]
      exact div_nonneg (sub_nonneg.mpr hZ) hpos_den.le
    rw [hf2]
    nlinarith
  · have hZ : (4 * (n.yn : ℝ) * qY * qS ^ 2 * (n.elo + qSE)) ≤
        (4 * qY ^ 2 * (n.fhi : ℝ) ^ 2 +
          (4 * (n.yn : ℝ) ^ 2 + qY ^ 2) * qS ^ 2) * (n.elo - qSE) := by
      exact_mod_cast hprof_hi
    have hsq : -y ^ 2 + y * cHi - 1 / 4 ≤ ((n.fhi : ℝ) / qS) ^ 2 := by
      rw [← sub_nonneg]
      have hrew : ((n.fhi : ℝ) / qS) ^ 2 - (-y ^ 2 + y * cHi - 1 / 4) =
          ((4 * qY ^ 2 * (n.fhi : ℝ) ^ 2 +
            (4 * (n.yn : ℝ) ^ 2 + qY ^ 2) * qS ^ 2) * (n.elo - qSE) -
            4 * (n.yn : ℝ) * qY * qS ^ 2 * (n.elo + qSE)) /
            (4 * qY ^ 2 * qS ^ 2 * ((n.elo : ℝ) - qSE)) := by
        have helo_ne : (n.elo : ℝ) - qSE ≠ 0 := by
          have : (qSE : ℝ) < n.elo := by exact_mod_cast helo_gt
          linarith
        rw [hy_eq]
        dsimp [cHi]
        field_simp [hY.ne', hS.ne', hSE.ne', helo_ne]
        ring
      have hpos_den : 0 < 4 * (qY : ℝ) ^ 2 * qS ^ 2 * ((n.elo : ℝ) - qSE) := by
        have h1 : (qSE : ℝ) < n.elo := by exact_mod_cast helo_gt
        positivity
      rw [hrew]
      exact div_nonneg (sub_nonneg.mpr hZ) hpos_den.le
    rw [hf2]
    nlinarith

lemma node_slope_bounds (n : IslandNode) (hn : checkQNode n = true)
    {y E c f neg_df : ℝ} (hy_eq : y = (n.yn : ℝ) / qY) (hc : c = (E + 1) / (E - 1))
    (hE_lo : (n.elo : ℝ) / qSE ≤ E) (hE_hi : E ≤ (n.ehi : ℝ) / qSE)
    (hf_lo : (n.flo : ℝ) / qS ≤ f) (hf_hi : f ≤ (n.fhi : ℝ) / qS)
    (hprod : 2 * f * neg_df = -(c - y * (1 + c ^ 2))) :
    (n.slo : ℝ) / qS ≤ neg_df ∧ neg_df ≤ (n.shi : ℝ) / qS := by
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hn
  rcases hn with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyn_pos, _⟩, helo_gt⟩, helo_le⟩, hflo_pos⟩, hflo_le⟩,
    _⟩, _⟩, hslo_pos⟩, hslo_le⟩, hcoth_min⟩, hslope_lo⟩, hslope_hi⟩, _⟩, _⟩, _⟩, _⟩
  have hSE : (0 : ℝ) < qSE := by norm_num [qSE_eq]
  have hY : (0 : ℝ) < qY := by norm_num [qY_eq]
  have hS : (0 : ℝ) < qS := by norm_num [qS_eq]
  have hy_pos : 0 < y := by
    rw [hy_eq]
    exact div_pos (by exact_mod_cast hyn_pos) hY
  have hf_pos : 0 < f :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hflo_pos) hS) hf_lo
  have helo_gtR : 1 < (n.elo : ℝ) / qSE := by
    rw [one_lt_div hSE]
    exact_mod_cast helo_gt
  have hE_gt : 1 < E := lt_of_lt_of_le helo_gtR hE_lo
  have hehi_gtR : 1 < (n.ehi : ℝ) / qSE :=
    lt_of_lt_of_le helo_gtR (div_le_div_of_nonneg_right (by exact_mod_cast helo_le) hSE.le)
  let cLo : ℝ := ((n.ehi : ℝ) / qSE + 1) / ((n.ehi : ℝ) / qSE - 1)
  let cHi : ℝ := ((n.elo : ℝ) / qSE + 1) / ((n.elo : ℝ) / qSE - 1)
  have hcLo_le : cLo ≤ c := by
    rw [hc]
    dsimp [cLo]
    rw [div_le_div_iff₀ (sub_pos.mpr hehi_gtR) (sub_pos.mpr hE_gt)]
    nlinarith only [hE_hi]
  have hc_le_cHi : c ≤ cHi := by
    rw [hc]
    dsimp [cHi]
    rw [div_le_div_iff₀ (sub_pos.mpr hE_gt) (sub_pos.mpr helo_gtR)]
    nlinarith only [hE_lo]
  have h1_le_2ycLo : 1 ≤ 2 * y * cLo := by
    have hZ : (qY * (n.ehi - qSE) : ℝ) ≤ 2 * n.yn * (n.ehi + qSE) := by exact_mod_cast hcoth_min
    have hrew : 2 * y * cLo - 1 =
        (2 * (n.yn : ℝ) * (n.ehi + qSE) - qY * (n.ehi - qSE)) /
          (qY * ((n.ehi : ℝ) - qSE)) := by
      have hehi_ne : (n.ehi : ℝ) - qSE ≠ 0 := by
        have : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
        linarith only [this]
      rw [hy_eq]
      dsimp [cLo]
      field_simp [hY.ne', hSE.ne', hehi_ne]
    have hpos_den : 0 < (qY : ℝ) * ((n.ehi : ℝ) - qSE) := by
      have : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
      positivity
    linarith only [show 0 ≤ 2 * y * cLo - 1 by
      rw [hrew]; exact div_nonneg (sub_nonneg.mpr hZ) hpos_den.le]
  have hgp_lo : y * (1 + cLo ^ 2) - cLo ≤ -(c - y * (1 + c ^ 2)) := by
    have hfac : (-(c - y * (1 + c ^ 2))) - (y * (1 + cLo ^ 2) - cLo) =
        (c - cLo) * (y * (c + cLo) - 1) := by ring
    have h1 : 0 ≤ y * (c + cLo) - 1 := by nlinarith only [hy_pos, hcLo_le, h1_le_2ycLo]
    linarith only [hfac, mul_nonneg (sub_nonneg.mpr hcLo_le) h1]
  have hgp_hi : -(c - y * (1 + c ^ 2)) ≤ y * (1 + cHi ^ 2) - cHi := by
    have hfac : (y * (1 + cHi ^ 2) - cHi) - (-(c - y * (1 + c ^ 2))) =
        (cHi - c) * (y * (cHi + c) - 1) := by ring
    have h1 : 0 ≤ y * (cHi + c) - 1 := by
      nlinarith only [hy_pos, hcLo_le, hc_le_cHi, h1_le_2ycLo]
    linarith only [hfac, mul_nonneg (sub_nonneg.mpr hc_le_cHi) h1]
  have hslo_nonneg : (0 : ℝ) ≤ (n.slo : ℝ) / qS :=
    div_nonneg (by exact_mod_cast hslo_pos.le) hS.le
  have hshi_nonneg : (0 : ℝ) ≤ (n.shi : ℝ) / qS :=
    div_nonneg (by exact_mod_cast (hslo_pos.le.trans hslo_le)) hS.le
  constructor
  · have hZ : (2 * n.slo * n.fhi * qY * (n.ehi - qSE) ^ 2 : ℝ) ≤
        qS ^ 2 * (2 * n.yn * (n.ehi ^ 2 + qSE ^ 2) - qY * (n.ehi ^ 2 - qSE ^ 2)) := by
      exact_mod_cast hslope_lo
    have hmid : 2 * ((n.fhi : ℝ) / qS) * ((n.slo : ℝ) / qS) ≤ y * (1 + cLo ^ 2) - cLo := by
      rw [← sub_nonneg]
      have hrew : (y * (1 + cLo ^ 2) - cLo) -
          2 * ((n.fhi : ℝ) / qS) * ((n.slo : ℝ) / qS) =
          (qS ^ 2 * (2 * (n.yn : ℝ) * (n.ehi ^ 2 + qSE ^ 2) -
            qY * (n.ehi ^ 2 - qSE ^ 2)) -
            2 * n.slo * n.fhi * qY * (n.ehi - qSE) ^ 2) /
            (qY * qS ^ 2 * (n.ehi - qSE) ^ 2) := by
        have hehi_ne : (n.ehi : ℝ) - qSE ≠ 0 := by
          have : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
          linarith only [this]
        rw [hy_eq]
        dsimp [cLo]
        field_simp [hY.ne', hSE.ne', hS.ne', hehi_ne]
        ring
      have hpos_den : 0 < (qY : ℝ) * qS ^ 2 * ((n.ehi : ℝ) - qSE) ^ 2 := by
        have h1 : (qSE : ℝ) < n.ehi := by rw [← one_lt_div hSE]; exact hehi_gtR
        positivity
      rw [hrew]
      exact div_nonneg (sub_nonneg.mpr hZ) hpos_den.le
    have hmul_le : 2 * f * ((n.slo : ℝ) / qS) ≤ 2 * f * neg_df := by
      have hmul1 : 2 * f * ((n.slo : ℝ) / qS) ≤ 2 * ((n.fhi : ℝ) / qS) * ((n.slo : ℝ) / qS) :=
        mul_le_mul_of_nonneg_right (by linarith only [hf_hi]) hslo_nonneg
      linarith only [hmul1, hprod, hgp_lo, hmid]
    exact le_of_mul_le_mul_left hmul_le (by positivity)
  · have hZ : (qS ^ 2 * (2 * n.yn * (n.elo ^ 2 + qSE ^ 2) - qY * (n.elo ^ 2 - qSE ^ 2)) : ℝ) ≤
        2 * qY * n.shi * n.flo * (n.elo - qSE) ^ 2 := by
      exact_mod_cast hslope_hi
    have hmid : y * (1 + cHi ^ 2) - cHi ≤ 2 * ((n.flo : ℝ) / qS) * ((n.shi : ℝ) / qS) := by
      rw [← sub_nonneg]
      have hrew : 2 * ((n.flo : ℝ) / qS) * ((n.shi : ℝ) / qS) - (y * (1 + cHi ^ 2) - cHi) =
          (2 * qY * (n.shi : ℝ) * n.flo * (n.elo - qSE) ^ 2 -
            qS ^ 2 * (2 * (n.yn : ℝ) * (n.elo ^ 2 + qSE ^ 2) -
              qY * (n.elo ^ 2 - qSE ^ 2))) /
            (qY * qS ^ 2 * (n.elo - qSE) ^ 2) := by
        have helo_ne : (n.elo : ℝ) - qSE ≠ 0 := by
          have : (qSE : ℝ) < n.elo := by exact_mod_cast helo_gt
          linarith only [this]
        rw [hy_eq]
        dsimp [cHi]
        field_simp [hY.ne', hSE.ne', hS.ne', helo_ne]
        ring
      have hpos_den : 0 < (qY : ℝ) * qS ^ 2 * ((n.elo : ℝ) - qSE) ^ 2 := by
        have h1 : (qSE : ℝ) < n.elo := by exact_mod_cast helo_gt
        positivity
      rw [hrew]
      exact div_nonneg (sub_nonneg.mpr hZ) hpos_den.le
    have hmul_le : 2 * f * neg_df ≤ 2 * f * ((n.shi : ℝ) / qS) := by
      have hmul1 : 2 * ((n.flo : ℝ) / qS) * ((n.shi : ℝ) / qS) ≤ 2 * f * ((n.shi : ℝ) / qS) :=
        mul_le_mul_of_nonneg_right (by linarith only [hf_lo]) hshi_nonneg
      linarith only [hmul1, hprod, hgp_hi, hmid]
    exact le_of_mul_le_mul_left hmul_le (by positivity)

lemma arcLength_bounds_from_node_bounds {f f' g : ℝ → ℝ} {yt : ℝ}
    (hyt_lo : (qYtLo : ℝ) / qYdec < yt) (hyt_hi : yt < (qYtHi : ℝ) / qYdec)
    (hint_g : IntervalIntegrable g volume 0 yt)
    (hg_eq : ∀ y ∈ Set.Ioo (0 : ℝ) yt, g y = Real.sqrt ((1 : ℝ) + (f' y) ^ 2))
    (hf_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) yt, HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.Ioo (0 : ℝ) yt))
    (hf'_anti : StrictAntiOn f' (Set.Ioo (0 : ℝ) yt))
    (hf'_neg : ∀ y ∈ Set.Ioo (0 : ℝ) yt, f' y < 0)
    (hf_tail_tendsto : Tendsto f (𝓝[<] yt) (𝓝 0))
    (hf_nodes : ∀ i : Fin 49, ((qNode i).flo : ℝ) / qS ≤ f (((qNode i).yn : ℝ) / qY) ∧
      f (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).fhi : ℝ) / qS)
    (hf'_nodes : ∀ i : Fin 49, ((qNode i).slo : ℝ) / qS ≤ -f' (((qNode i).yn : ℝ) / qY) ∧
      -f' (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).shi : ℝ) / qS) :
    (15055 / 10000 < ∫ y in (0 : ℝ)..yt, g y ∧
      ∫ y in (0 : ℝ)..yt, g y < 15065 / 10000) ∧
    (47435 / 10000 < 2 * (∫ y in (0 : ℝ)..yt, g y) + √3 ∧
      2 * (∫ y in (0 : ℝ)..yt, g y) + √3 < 47445 / 10000) := by
  let ys : Fin 49 → ℝ := fun i ↦ ((qNode i).yn : ℝ) / qY
  have hy0_pos : 0 < ys 0 := by
    dsimp [ys]
    have : (0 : ℝ) < (qNode 0).yn := by exact_mod_cast qNode_yn_pos 0
    exact div_pos this (by norm_num [qY_eq])
  have hy_lt_yt : ∀ i : Fin 49, ys i < yt := fun i ↦ (qNode_yn_lt_ytLo i).trans hyt_lo
  have h048 : ys 0 ≤ ys (Fin.last 48) := qNode_yn_mono (Fin.zero_le _)
  have h48_lt : ys (Fin.last 48) < yt := hy_lt_yt (Fin.last 48)
  have hint_0_48 : IntervalIntegrable g volume 0 (ys (Fin.last 48)) :=
    hint_g.mono_set (by
      rw [Set.uIcc_of_le (hy0_pos.le.trans h048),
        Set.uIcc_of_le (hy0_pos.trans (h048.trans_lt h48_lt)).le]
      exact Set.Icc_subset_Icc_right h48_lt.le)
  have hint_head : IntervalIntegrable g volume 0 (ys 0) :=
    hint_0_48.mono_set (by
      rw [Set.uIcc_of_le hy0_pos.le, Set.uIcc_of_le (hy0_pos.le.trans h048)]
      exact Set.Icc_subset_Icc_right h048)
  have hint_mid : IntervalIntegrable g volume (ys 0) (ys (Fin.last 48)) :=
    hint_0_48.mono_set (by
      rw [Set.uIcc_of_le h048, Set.uIcc_of_le (hy0_pos.le.trans h048)]
      exact Set.Icc_subset_Icc_left hy0_pos.le)
  have hint_tail : IntervalIntegrable g volume (ys (Fin.last 48)) yt :=
    hint_g.mono_set (by
      rw [Set.uIcc_of_le h48_lt.le,
        Set.uIcc_of_le (hy0_pos.trans (h048.trans_lt h48_lt)).le]
      exact Set.Icc_subset_Icc_left (hy0_pos.le.trans h048))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0_48 hint_tail
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_head hint_mid
  have hmid_sum := integral_eq_sum_fin 48 ys g qNode_yn_mono hint_mid
  have hhead_bounds : ys 0 ≤ ∫ y in (0 : ℝ)..ys 0, g y ∧
      ∫ y in (0 : ℝ)..ys 0, g y ≤ ys 0 * (((qNode 0).rhi : ℝ) / qS) := by
    have hint_on : IntegrableOn g (Set.uIcc 0 (ys 0)) volume := by
      rw [Set.uIcc_of_le hy0_pos.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0_pos.le).mp hint_head
    have hcont_left := intervalIntegral.continuousOn_primitive_interval_left hint_on
    let eps : ℕ → ℝ := fun n ↦ ys 0 / (n + 2 : ℝ)
    have heps_mem : ∀ n : ℕ, eps n ∈ Set.uIcc 0 (ys 0) := fun n ↦ by
      rw [Set.uIcc_of_le hy0_pos.le]
      dsimp [eps]
      refine ⟨by positivity, div_le_self hy0_pos.le (by linarith)⟩
    have heps_tend : Tendsto eps atTop (𝓝[Set.uIcc 0 (ys 0)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall heps_mem)
      simpa using (tendsto_const_nhds (x := ys 0)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n ↦ ∫ y in eps n..ys 0, g y) atTop
        (𝓝 (∫ y in (0 : ℝ)..ys 0, g y)) :=
      (hcont_left 0 (by rw [Set.uIcc_of_le hy0_pos.le]; exact ⟨le_rfl, hy0_pos.le⟩)).tendsto.comp
        heps_tend
    have hrhi0 :
        Real.sqrt ((1 : ℝ) + (((qNode 0).shi : ℝ) / qS) ^ 2) ≤ ((qNode 0).rhi : ℝ) / qS := by
      have hqn := checkQNodes_all 0
      simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn
      exact sqrt_one_add_sq_le_of_int hqn.2 hqn.1.2
    have hstep_b : ∀ n : ℕ, ys 0 - eps n ≤ ∫ y in eps n..ys 0, g y ∧
        ∫ y in eps n..ys 0, g y ≤ (ys 0 - eps n) * (((qNode 0).rhi : ℝ) / qS) := by
      intro n
      have heps_pos : 0 < eps n := by dsimp [eps]; positivity
      have heps_lt : eps n < ys 0 := by
        dsimp [eps]
        exact div_lt_self hy0_pos (by linarith)
      have hint_e : IntervalIntegrable g volume (eps n) (ys 0) :=
        hint_head.mono_set (by
          rw [Set.uIcc_of_le heps_lt.le, Set.uIcc_of_le hy0_pos.le]
          exact Set.Icc_subset_Icc_left heps_pos.le)
      constructor
      · have hconst : (∫ _ in eps n..ys 0, (1 : ℝ)) = ys 0 - eps n := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on_of_le_Ioo heps_lt.le intervalIntegrable_const
          hint_e fun y hy ↦ ?_
        rw [hg_eq y ⟨lt_trans heps_pos hy.1, hy.2.trans (hy_lt_yt 0)⟩]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (f' y)])
      · have hconst : (∫ _ in eps n..ys 0, (((qNode 0).rhi : ℝ) / qS)) =
            (ys 0 - eps n) * (((qNode 0).rhi : ℝ) / qS) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on_of_le_Ioo heps_lt.le hint_e
          intervalIntegrable_const fun y hy ↦ ?_
        have hy_oo : y ∈ Set.Ioo (0 : ℝ) yt := ⟨lt_trans heps_pos hy.1, hy.2.trans (hy_lt_yt 0)⟩
        rw [hg_eq y hy_oo]
        have hf'_y : 0 < -f' y := neg_pos.mpr (hf'_neg y hy_oo)
        have hf'_le : -f' y ≤ ((qNode 0).shi : ℝ) / qS := by
          have hanti : f' (ys 0) ≤ f' y :=
            (hf'_anti hy_oo ⟨hy0_pos, hy_lt_yt 0⟩ hy.2).le
          exact (neg_le_neg hanti).trans (hf'_nodes 0).2
        have hsqrt_le : Real.sqrt ((1 : ℝ) + (f' y) ^ 2) ≤
            Real.sqrt ((1 : ℝ) + (((qNode 0).shi : ℝ) / qS) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [sq_nonneg (f' y)]
        exact hsqrt_le.trans hrhi0
    have hlim_lo : Tendsto (fun n ↦ ys 0 - eps n) atTop (𝓝 (ys 0)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := ys 0)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hlim_hi : Tendsto (fun n ↦ (ys 0 - eps n) * (((qNode 0).rhi : ℝ) / qS)) atTop
        (𝓝 (ys 0 * (((qNode 0).rhi : ℝ) / qS))) :=
      hlim_lo.mul tendsto_const_nhds
    exact ⟨le_of_tendsto_of_tendsto hlim_lo hlim (Eventually.of_forall fun n ↦ (hstep_b n).1),
      le_of_tendsto_of_tendsto hlim hlim_hi (Eventually.of_forall fun n ↦ (hstep_b n).2)⟩
  have hseg_bounds : ∀ i : Fin 48,
      (((qSeg i).1 : ℝ) / qS ≤ ∫ y in ys i.castSucc..ys i.succ, g y) ∧
      (∫ y in ys i.castSucc..ys i.succ, g y ≤ ((qSeg i).2 : ℝ) / qS) := by
    intro i
    let a := ys i.castSucc
    let b := ys i.succ
    have hi_lt : a < b := by
      dsimp [a, b, ys]
      have : ((qNode i.castSucc).yn : ℝ) < (qNode i.succ).yn := by
        exact_mod_cast (qNode_yn_step i).1
      exact div_lt_div_of_pos_right this (by norm_num [qY_eq])
    have hi_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) yt := by
      intro y hy
      have ha : 0 < a := by
        dsimp [a, ys]
        have : (0 : ℝ) < (qNode i.castSucc).yn := by exact_mod_cast qNode_yn_pos i.castSucc
        exact div_pos this (by norm_num [qY_eq])
      exact ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 (hy_lt_yt i.succ)⟩
    have hi_uIcc : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) yt := by
      rw [Set.uIcc_of_le hi_lt.le]
      exact hi_sub
    have hgraph_eq : (∫ y in a..b, Real.sqrt ((1 : ℝ) + (f' y) ^ 2)) = ∫ y in a..b, g y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      exact (hg_eq y (hi_uIcc hy)).symm
    have hstep := checkQSteps_all i
    simp only [checkQStep_def, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hflo_gt⟩, hs1_nonneg⟩, hchord_sq⟩, hslo_lt⟩,
      hr_le_Z⟩, hsec_Z⟩
    have hna := checkQNodes_all i.castSucc
    simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hna
    have hnb := checkQNodes_all i.succ
    simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hnb
    have hclo : ((qSeg i).1 : ℝ) / qS ≤ Real.sqrt ((f b - f a) ^ 2 + (b - a) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff_le : (((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) / qS ≤ f a - f b := by
        have h1 : ((qNode i.castSucc).flo : ℝ) / qS ≤ f a := (hf_nodes i.castSucc).1
        have h2 : f b ≤ ((qNode i.succ).fhi : ℝ) / qS := (hf_nodes i.succ).2
        rw [sub_div]
        linarith only [h1, h2]
      have hdiff_pos : (0 : ℝ) ≤ (((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) / qS := by
        have hdiff_Z : (0 : ℤ) < (qNode i.castSucc).flo - (qNode i.succ).fhi := by omega
        have hdiff_R : (0 : ℝ) < ((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi := by
          exact_mod_cast hdiff_Z
        exact div_nonneg hdiff_R.le (by norm_num [qS_eq])
      have hsq_diff : ((((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) / qS) ^ 2 ≤
          (f b - f a) ^ 2 := by
        have hsq : (f b - f a) ^ 2 = (f a - f b) ^ 2 := by ring
        rw [hsq]
        nlinarith only [hdiff_pos, hdiff_le]
      have hba_eq : b - a = (((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) / qY := by
        dsimp [a, b, ys]
        ring
      have hqR : (((qSeg i).1 : ℝ) * qY) ^ 2 ≤
          ((((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) * qY) ^ 2 +
            ((((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) * qS) ^ 2 := by
        exact_mod_cast hchord_sq
      have hYS : (0 : ℝ) < (qY * qS) ^ 2 := by norm_num [qY_eq, qS_eq]
      have hgoal : (((qSeg i).1 : ℝ) / qS) ^ 2 ≤
          ((((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) / qS) ^ 2 + (b - a) ^ 2 := by
        rw [hba_eq, ← sub_nonneg]
        have hrew : ((((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) / qS) ^ 2 +
            ((((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) / qY) ^ 2 -
            (((qSeg i).1 : ℝ) / qS) ^ 2 =
            (((((qNode i.castSucc).flo : ℝ) - (qNode i.succ).fhi) * qY) ^ 2 +
              ((((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) * qS) ^ 2 -
              (((qSeg i).1 : ℝ) * qY) ^ 2) / ((qY : ℝ) * qS) ^ 2 := by
          have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
          have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
          field_simp [hY, hS]
        rw [hrew]
        exact div_nonneg (sub_nonneg.mpr hqR) hYS.le
      linarith only [hgoal, hsq_diff]
    have hchord := chord_le_graph_arcLength hi_lt.le (fun y hy ↦ hf_deriv y (hi_uIcc hy))
      (hf'_cont.mono hi_uIcc)
    have hsec : ∫ y in a..b, Real.sqrt ((1 : ℝ) + (f' y) ^ 2) ≤ ((qSeg i).2 : ℝ) / qS := by
      have hra : Real.sqrt ((1 : ℝ) + (((qNode i.castSucc).slo : ℝ) / qS) ^ 2) ≤
          ((qNode i.castSucc).rlo : ℝ) / qS :=
        sqrt_one_add_sq_le_of_int hna.1.1.2 hna.1.1.1.2
      have hrb : Real.sqrt ((1 : ℝ) + (((qNode i.succ).shi : ℝ) / qS) ^ 2) ≤
          ((qNode i.succ).rhi : ℝ) / qS :=
        sqrt_one_add_sq_le_of_int hnb.2 hnb.1.2
      have hs_lt : ((qNode i.castSucc).slo : ℝ) / qS < ((qNode i.succ).shi : ℝ) / qS := by
        have : ((qNode i.castSucc).slo : ℝ) < (qNode i.succ).shi := by
          exact_mod_cast hslo_lt
        exact div_lt_div_of_pos_right this (by norm_num [qS_eq])
      have hr_le : ((qNode i.castSucc).rlo : ℝ) / qS ≤ ((qNode i.succ).rhi : ℝ) / qS := by
        have : ((qNode i.castSucc).rlo : ℝ) ≤ (qNode i.succ).rhi := by exact_mod_cast hr_le_Z
        exact div_le_div_of_nonneg_right this (by norm_num [qS_eq])
      have hD : f a - f b ≤ (((qNode i.castSucc).fhi : ℝ) - (qNode i.succ).flo) / qS := by
        have h1 : f a ≤ ((qNode i.castSucc).fhi : ℝ) / qS := (hf_nodes i.castSucc).2
        have h2 : ((qNode i.succ).flo : ℝ) / qS ≤ f b := (hf_nodes i.succ).1
        rw [sub_div]
        linarith only [h1, h2]
      have harc := arc_secant_upper hi_lt (fun y hy ↦ hf_deriv y (hi_sub hy))
        (hf'_cont.mono hi_sub) (hf'_anti.mono hi_sub) hs_lt (hf'_nodes i.castSucc).1
        (hf'_nodes i.succ).2 hra hrb hr_le hD
      refine harc.trans ?_
      have hsec_R : ((((qNode i.succ).shi : ℝ) * ((qNode i.succ).yn - (qNode i.castSucc).yn) -
          ((qNode i.castSucc).fhi - (qNode i.succ).flo) * qY) * (qNode i.castSucc).rlo +
          (((qNode i.castSucc).fhi - (qNode i.succ).flo) * qY -
            (qNode i.castSucc).slo * ((qNode i.succ).yn - (qNode i.castSucc).yn)) *
            (qNode i.succ).rhi) ≤
          ((qSeg i).2 : ℝ) * ((qNode i.succ).shi - (qNode i.castSucc).slo) * qY := by
        exact_mod_cast hsec_Z
      have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
      have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
      have hden : 0 < ((qNode i.succ).shi : ℝ) / qS - ((qNode i.castSucc).slo : ℝ) / qS :=
        sub_pos.mpr hs_lt
      rw [div_le_div_iff₀ hden (by norm_num [qS_eq])]
      have hlhs : ((((qNode i.succ).shi : ℝ) / qS * (b - a) -
          (((qNode i.castSucc).fhi : ℝ) - (qNode i.succ).flo) / qS) *
            (((qNode i.castSucc).rlo : ℝ) / qS) +
          ((((qNode i.castSucc).fhi : ℝ) - (qNode i.succ).flo) / qS -
            ((qNode i.castSucc).slo : ℝ) / qS * (b - a)) *
            (((qNode i.succ).rhi : ℝ) / qS)) * qS =
          ((((qNode i.succ).shi : ℝ) * ((qNode i.succ).yn - (qNode i.castSucc).yn) -
            ((qNode i.castSucc).fhi - (qNode i.succ).flo) * qY) * (qNode i.castSucc).rlo +
            (((qNode i.castSucc).fhi - (qNode i.succ).flo) * qY -
              (qNode i.castSucc).slo * ((qNode i.succ).yn - (qNode i.castSucc).yn)) *
              (qNode i.succ).rhi) / (qY * qS) := by
        dsimp [a, b, ys]
        field_simp [hY, hS]
      have hrhs : ((qSeg i).2 : ℝ) *
          (((qNode i.succ).shi : ℝ) / qS - ((qNode i.castSucc).slo : ℝ) / qS) =
          (((qSeg i).2 : ℝ) * ((qNode i.succ).shi - (qNode i.castSucc).slo) * qY) /
            (qY * qS) := by
        field_simp [hY, hS]
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right hsec_R (by norm_num [qY_eq, qS_eq])
    rw [← hgraph_eq]
    exact ⟨hclo.trans hchord, hsec⟩
  have hs := checkQSums_ok
  simp only [checkQSums_def, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hct_sq⟩, hct_0⟩, _⟩, _⟩, harc_lo⟩, harc_hi⟩,
    hper_lo⟩, hper_hi⟩
  have htail_bounds : (qCTail : ℝ) / qS ≤ ∫ y in ys (Fin.last 48)..yt, g y ∧
      ∫ y in ys (Fin.last 48)..yt, g y ≤
        ((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) *
          ((qYtHi : ℝ) / qYdec - ys (Fin.last 48)) + ((qNode 48).fhi : ℝ) / qS := by
    let y48 := ys (Fin.last 48)
    have hy48_pos : 0 < y48 := lt_of_lt_of_le hy0_pos h048
    have hint_on : IntegrableOn g (Set.uIcc y48 yt) volume := by
      rw [Set.uIcc_of_le h48_lt.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h48_lt.le).mp hint_tail
    have hcont_right := intervalIntegral.continuousOn_primitive_interval hint_on
    let ts : ℕ → ℝ := fun n ↦ yt - (yt - y48) / (n + 2 : ℝ)
    have hts_gt : ∀ n : ℕ, y48 < ts n := fun n ↦ by
      dsimp [ts]
      have hdiv : (yt - y48) / (n + 2 : ℝ) < yt - y48 :=
        div_lt_self (sub_pos.mpr h48_lt) (by linarith)
      linarith
    have hts_lt : ∀ n : ℕ, ts n < yt := fun n ↦ by
      dsimp [ts]
      have hpos : 0 < (yt - y48) / (n + 2 : ℝ) := div_pos (sub_pos.mpr h48_lt) (by positivity)
      linarith
    have hts_tend : Tendsto ts atTop (𝓝 yt) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := yt - y48)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hts_uIcc : Tendsto ts atTop (𝓝[Set.uIcc y48 yt] yt) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts_tend
        (Eventually.of_forall fun n ↦ by
          rw [Set.uIcc_of_le h48_lt.le]
          exact ⟨(hts_gt n).le, (hts_lt n).le⟩)
    have hts_Iio : Tendsto ts atTop (𝓝[<] yt) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts_tend
        (Eventually.of_forall hts_lt)
    have hlim_int : Tendsto (fun n ↦ ∫ y in y48..ts n, g y) atTop
        (𝓝 (∫ y in y48..yt, g y)) :=
      (hcont_right yt (by rw [Set.uIcc_of_le h48_lt.le]; exact ⟨h48_lt.le, le_rfl⟩)).tendsto.comp
        hts_uIcc
    have hlim_f : Tendsto (fun n ↦ f (ts n)) atTop (𝓝 0) :=
      hf_tail_tendsto.comp hts_Iio
    have hqn48 := checkQNodes_all 48
    simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn48
    rcases hqn48 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hflo48_pos⟩, _⟩, _⟩, _⟩, hslo48_pos⟩,
      _⟩, _⟩, _⟩, _⟩, hrlo48_sq⟩, hrlo48_nonneg⟩, _⟩, _⟩
    have hrlo48_le : Real.sqrt ((1 : ℝ) + (((qNode 48).slo : ℝ) / qS) ^ 2) ≤
        ((qNode 48).rlo : ℝ) / qS :=
      sqrt_one_add_sq_le_of_int hrlo48_nonneg hrlo48_sq
    have hstep_n : ∀ n : ℕ,
        Real.sqrt ((f (ts n) - f y48) ^ 2 + (ts n - y48) ^ 2) ≤ ∫ y in y48..ts n, g y ∧
        ∫ y in y48..ts n, g y ≤
          ((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) * (ts n - y48) + f y48 - f (ts n) := by
      intro n
      have hsub : Set.uIcc y48 (ts n) ⊆ Set.Ioo (0 : ℝ) yt := by
        rw [Set.uIcc_of_le (hts_gt n).le]
        intro y hy
        exact ⟨lt_of_lt_of_le hy48_pos hy.1, lt_of_le_of_lt hy.2 (hts_lt n)⟩
      have hgraph_eq : (∫ y in y48..ts n, Real.sqrt ((1 : ℝ) + (f' y) ^ 2)) =
          ∫ y in y48..ts n, g y :=
        intervalIntegral.integral_congr fun y hy ↦ (hg_eq y (hsub hy)).symm
      have hchord := chord_le_graph_arcLength (hts_gt n).le
        (fun y hy ↦ hf_deriv y (hsub hy)) (hf'_cont.mono hsub)
      rw [hgraph_eq] at hchord
      refine ⟨hchord, ?_⟩
      let c : ℝ := (((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS
      have hint_e : IntervalIntegrable g volume y48 (ts n) :=
        hint_tail.mono_set (by
          rw [Set.uIcc_of_le (hts_gt n).le, Set.uIcc_of_le h48_lt.le]
          exact Set.Icc_subset_Icc_right (hts_lt n).le)
      have hint_rhs : IntervalIntegrable (fun y ↦ c + (-f' y)) volume y48 (ts n) := by
        have hc : ContinuousOn (fun y ↦ c + (-f' y)) (Set.uIcc y48 (ts n)) :=
          continuousOn_const.add (hf'_cont.mono hsub).neg
        exact hc.intervalIntegrable
      have hrhs_int : (∫ y in y48..ts n, (c + (-f' y))) =
          c * (ts n - y48) + f y48 - f (ts n) := by
        have hint_negf' : IntervalIntegrable (fun y ↦ -f' y) volume y48 (ts n) :=
          (hf'_cont.mono hsub).neg.intervalIntegrable
        have hftc : (∫ y in y48..ts n, (-f' y)) = f y48 - f (ts n) := by
          have hd : ∀ y ∈ Set.uIcc y48 (ts n), HasDerivAt (fun t ↦ -f t) (-f' y) y := fun y hy ↦
            (hf_deriv y (hsub hy)).neg
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_negf']
          ring
        rw [intervalIntegral.integral_add intervalIntegrable_const hint_negf',
          intervalIntegral.integral_const, smul_eq_mul, hftc]
        ring
      rw [← hrhs_int]
      refine intervalIntegral.integral_mono_on (hts_gt n).le hint_e hint_rhs fun y hy ↦ ?_
      have hy_u : y ∈ Set.uIcc y48 (ts n) := (Set.uIcc_of_le (hts_gt n).le).symm ▸ hy
      have hy_oo : y ∈ Set.Ioo (0 : ℝ) yt := hsub hy_u
      rw [hg_eq y hy_oo]
      let a0 : ℝ := ((qNode 48).slo : ℝ) / qS
      let s : ℝ := -f' y
      have ha0_nonneg : (0 : ℝ) ≤ a0 := by
        dsimp [a0]
        have hpos : (0 : ℝ) < ((qNode 48).slo : ℝ) := by exact_mod_cast hslo48_pos
        exact div_nonneg hpos.le (by norm_num [qS_eq])
      have ha0_le_s : a0 ≤ s := by
        have h1 : a0 ≤ -f' y48 := (hf'_nodes (Fin.last 48)).1
        have h2 : -f' y48 ≤ s := by
          rcases eq_or_lt_of_le hy.1 with rfl | hlt
          · exact le_rfl
          · exact neg_le_neg (hf'_anti ⟨hy48_pos, h48_lt⟩ hy_oo hlt).le
        exact h1.trans h2
      have hs_nonneg : 0 ≤ s := ha0_nonneg.trans ha0_le_s
      have hprod_sq : (a0 * Real.sqrt ((1 : ℝ) + s ^ 2)) ^ 2 ≤
          (s * Real.sqrt ((1 : ℝ) + a0 ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha0_le_s) (add_nonneg ha0_nonneg hs_nonneg)]
      have hprod : a0 * Real.sqrt ((1 : ℝ) + s ^ 2) ≤ s * Real.sqrt ((1 : ℝ) + a0 ^ 2) :=
        le_of_sq_le_sq hprod_sq (by positivity)
      have hsum_sq : (Real.sqrt ((1 : ℝ) + s ^ 2) + a0) ^ 2 ≤
          (Real.sqrt ((1 : ℝ) + a0 ^ 2) + s) ^ 2 := by
        have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 : ℝ) + s ^ 2)
        have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 : ℝ) + a0 ^ 2)
        nlinarith only [h1, h2, hprod]
      have hsum : Real.sqrt ((1 : ℝ) + s ^ 2) + a0 ≤ Real.sqrt ((1 : ℝ) + a0 ^ 2) + s :=
        le_of_sq_le_sq hsum_sq (by positivity)
      have hlin : Real.sqrt ((1 : ℝ) + (f' y) ^ 2) = Real.sqrt ((1 : ℝ) + s ^ 2) := by
        dsimp [s]
        ring_nf
      rw [hlin]
      change Real.sqrt ((1 : ℝ) + s ^ 2) ≤ c + s
      have hc_ge : Real.sqrt ((1 : ℝ) + a0 ^ 2) - a0 ≤ c := by
        dsimp [c, a0]
        rw [sub_div]
        linarith only [hrlo48_le]
      linarith only [hsum, hc_ge]
    constructor
    · have hlim_lhs : Tendsto (fun n ↦ Real.sqrt ((f (ts n) - f y48) ^ 2 + (ts n - y48) ^ 2))
          atTop (𝓝 (Real.sqrt ((0 - f y48) ^ 2 + (yt - y48) ^ 2))) :=
        ((hlim_f.sub_const _).pow 2 |>.add ((hts_tend.sub_const _).pow 2)).sqrt
      have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_int
        (Eventually.of_forall fun n ↦ (hstep_n n).1)
      have hct : (qCTail : ℝ) / qS ≤ Real.sqrt ((0 - f y48) ^ 2 + (yt - y48) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hf_ge : ((qNode 48).flo : ℝ) / qS ≤ f y48 := (hf_nodes (Fin.last 48)).1
        have hf48_pos : (0 : ℝ) ≤ ((qNode 48).flo : ℝ) / qS := by
          have hpos : (0 : ℝ) < ((qNode 48).flo : ℝ) := by exact_mod_cast hflo48_pos
          exact div_nonneg hpos.le (by norm_num [qS_eq])
        have hsq_f : (((qNode 48).flo : ℝ) / qS) ^ 2 ≤ (0 - f y48) ^ 2 := by
          have : (0 - f y48) ^ 2 = (f y48) ^ 2 := by ring
          rw [this]
          nlinarith only [hf_ge, hf48_pos]
        have hdt_ge : (qYtLo : ℝ) / qYdec - y48 ≤ yt - y48 := by linarith only [hyt_lo]
        have hdt_pos : 0 ≤ (qYtLo : ℝ) / qYdec - y48 := by
          have hlt := qNode_yn_lt_ytLo (Fin.last 48)
          change y48 < (qYtLo : ℝ) / qYdec at hlt
          linarith only [hlt]
        have hsq_dt : ((qYtLo : ℝ) / qYdec - y48) ^ 2 ≤ (yt - y48) ^ 2 := by
          nlinarith only [hdt_ge, hdt_pos]
        have hct_R : ((qCTail : ℝ) * qY * qYdec) ^ 2 ≤
            (((qNode 48).flo : ℝ) * qY * qYdec) ^ 2 +
              (((qYtLo : ℝ) * qY - (qNode 48).yn * qYdec) * qS) ^ 2 := by
          exact_mod_cast hct_sq
        have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
        have hYd : (qYdec : ℝ) ≠ 0 := by norm_num [qYdec_eq]
        have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
        have hden : (0 : ℝ) < ((qY : ℝ) * qYdec * qS) ^ 2 := by norm_num [qY_eq, qYdec_eq, qS_eq]
        have hgoal : ((qCTail : ℝ) / qS) ^ 2 ≤
            (((qNode 48).flo : ℝ) / qS) ^ 2 + ((qYtLo : ℝ) / qYdec - y48) ^ 2 := by
          rw [← sub_nonneg]
          have hrew : (((qNode 48).flo : ℝ) / qS) ^ 2 + ((qYtLo : ℝ) / qYdec - y48) ^ 2 -
              ((qCTail : ℝ) / qS) ^ 2 =
              ((((qNode 48).flo : ℝ) * qY * qYdec) ^ 2 +
                (((qYtLo : ℝ) * qY - (qNode 48).yn * qYdec) * qS) ^ 2 -
                ((qCTail : ℝ) * qY * qYdec) ^ 2) / ((qY : ℝ) * qYdec * qS) ^ 2 := by
            have hy48_eq : y48 = ((qNode 48).yn : ℝ) / qY := rfl
            rw [hy48_eq]
            field_simp [hY, hYd, hS]
          rw [hrew]
          exact div_nonneg (sub_nonneg.mpr hct_R) hden.le
        linarith only [hgoal, hsq_f, hsq_dt]
      exact hct.trans hlim_le
    · have hlim_rhs : Tendsto (fun n ↦
          ((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) * (ts n - y48) + f y48 - f (ts n))
          atTop
          (𝓝 (((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) * (yt - y48) + f y48 - 0)) :=
        ((tendsto_const_nhds.mul (hts_tend.sub_const _)).add_const _).sub hlim_f
      have hlim_le := le_of_tendsto_of_tendsto hlim_int hlim_rhs
        (Eventually.of_forall fun n ↦ (hstep_n n).2)
      have hc_nonneg : (0 : ℝ) ≤ (((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS := by
        have hsq : (((qNode 48).slo : ℝ) / qS) ^ 2 ≤ (((qNode 48).rlo : ℝ) / qS) ^ 2 := by
          have h1 : (qS : ℝ) ^ 2 + ((qNode 48).slo : ℝ) ^ 2 ≤ ((qNode 48).rlo : ℝ) ^ 2 := by
            exact_mod_cast hrlo48_sq
          have hS : (0 : ℝ) < (qS : ℝ) ^ 2 := by norm_num [qS_eq]
          rw [div_pow, div_pow, div_le_div_iff_of_pos_right hS]
          linarith only [h1, sq_nonneg (qS : ℝ)]
        have hr0 : (0 : ℝ) ≤ ((qNode 48).rlo : ℝ) / qS := by
          have hpos : (0 : ℝ) ≤ ((qNode 48).rlo : ℝ) := by exact_mod_cast hrlo48_nonneg
          exact div_nonneg hpos (by norm_num [qS_eq])
        have hle : ((qNode 48).slo : ℝ) / qS ≤ ((qNode 48).rlo : ℝ) / qS :=
          le_of_sq_le_sq hsq hr0
        rw [sub_div]
        linarith only [hle]
      have hfy48 : f y48 ≤ ((qNode 48).fhi : ℝ) / qS := (hf_nodes (Fin.last 48)).2
      have hmul_dt : ((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) * (yt - y48) ≤
          ((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) * ((qYtHi : ℝ) / qYdec - y48) :=
        mul_le_mul_of_nonneg_left (by linarith only [hyt_hi]) hc_nonneg
      linarith only [hlim_le, hmul_dt, hfy48]
  have hsum_lo_eq : ys 0 + (∑ i : Fin 48, ((qSeg i).1 : ℝ) / qS) + (qCTail : ℝ) / qS =
      (qArcLoSum : ℝ) / (qY * qS) := by
    have hlist := sumList_qSegs_eq_sum Prod.fst
    have hqeq : (qArcLoSum : ℝ) = (qNode 0).yn * qS +
        qY * ((∑ i : Fin 48, ((qSeg i).1 : ℝ)) + qCTail) := by
      rw [qArcLoSum_eq, hlist]
      push_cast
      rfl
    rw [hqeq, ← Finset.sum_div]
    dsimp [ys]
    have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
    have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
    field_simp [hY, hS]
    ring
  have hsum_hi_eq : ys 0 * (((qNode 0).rhi : ℝ) / qS) +
      (∑ i : Fin 48, ((qSeg i).2 : ℝ) / qS) +
      (((((qNode 48).rlo : ℝ) - (qNode 48).slo) / qS) *
        ((qYtHi : ℝ) / qYdec - ys (Fin.last 48)) + ((qNode 48).fhi : ℝ) / qS) =
      (qArcHiSum : ℝ) / (qY * qYdec * qS) := by
    have hlist := sumList_qSegs_eq_sum Prod.snd
    have hqeq : (qArcHiSum : ℝ) = (qNode 0).yn * qYdec * (qNode 0).rhi +
        qY * qYdec * (∑ i : Fin 48, ((qSeg i).2 : ℝ)) +
        ((qNode 48).rlo - (qNode 48).slo) * (qYtHi * qY - (qNode 48).yn * qYdec) +
        qY * qYdec * (qNode 48).fhi := by
      rw [qArcHiSum_eq, hlist]
      push_cast
      rfl
    rw [hqeq, ← Finset.sum_div]
    dsimp [ys]
    have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
    have hYd : (qYdec : ℝ) ≠ 0 := by norm_num [qYdec_eq]
    have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
    field_simp [hY, hYd, hS]
    ring
  have hmid_lo : ∑ i : Fin 48, ((qSeg i).1 : ℝ) / qS ≤
      ∫ y in ys 0..ys (Fin.last 48), g y := by
    rw [hmid_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hseg_bounds i).1
  have hmid_hi : ∫ y in ys 0..ys (Fin.last 48), g y ≤
      ∑ i : Fin 48, ((qSeg i).2 : ℝ) / qS := by
    rw [hmid_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hseg_bounds i).2
  have htot_eq : ∫ y in (0 : ℝ)..yt, g y = (∫ y in (0 : ℝ)..ys 0, g y) +
      (∫ y in ys 0..ys (Fin.last 48), g y) + (∫ y in ys (Fin.last 48)..yt, g y) := by
    rw [← hsplit1, ← hsplit2]
  have harc_lo_bound : (qArcLoSum : ℝ) / (qY * qS) ≤ ∫ y in (0 : ℝ)..yt, g y := by
    linarith [htot_eq, hhead_bounds.1, hmid_lo, htail_bounds.1, hsum_lo_eq]
  have harc_hi_bound : ∫ y in (0 : ℝ)..yt, g y ≤ (qArcHiSum : ℝ) / (qY * qYdec * qS) := by
    linarith [htot_eq, hhead_bounds.2, hmid_hi, htail_bounds.2, hsum_hi_eq]
  constructor
  · constructor
    · have h1 : 15055 / 10000 < (qArcLoSum : ℝ) / (qY * qS) := by
        rw [lt_div_iff₀ (by norm_num [qY_eq, qS_eq])]
        have : (15055 : ℝ) * qY * qS < 10000 * qArcLoSum := by exact_mod_cast harc_lo
        linarith
      linarith
    · have h2 : (qArcHiSum : ℝ) / (qY * qYdec * qS) < 15065 / 10000 := by
        rw [div_lt_iff₀ (by norm_num [qY_eq, qYdec_eq, qS_eq])]
        have : (10000 : ℝ) * qArcHiSum < 15065 * qY * qYdec * qS := by exact_mod_cast harc_hi
        linarith
      linarith
  · constructor
    · have h1 : 47435 / 10000 <
          2 * ((qArcLoSum : ℝ) / (qY * qS)) + (qSqrt3Lo : ℝ) / qS := by
        have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
        have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
        have hrew : 2 * ((qArcLoSum : ℝ) / (qY * qS)) + (qSqrt3Lo : ℝ) / qS =
            (2 * (qArcLoSum : ℝ) + qY * qSqrt3Lo) / (qY * qS) := by
          field_simp [hY, hS]
        rw [hrew, lt_div_iff₀ (by norm_num [qY_eq, qS_eq])]
        have : (47435 : ℝ) * qY * qS < 10000 * (2 * qArcLoSum + qY * qSqrt3Lo) := by
          exact_mod_cast hper_lo
        linarith
      linarith [sqrt_three_qBounds.1]
    · have h2 : 2 * ((qArcHiSum : ℝ) / (qY * qYdec * qS)) + (qSqrt3Hi : ℝ) / qS <
          47445 / 10000 := by
        have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
        have hYd : (qYdec : ℝ) ≠ 0 := by norm_num [qYdec_eq]
        have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
        have hrew : 2 * ((qArcHiSum : ℝ) / (qY * qYdec * qS)) + (qSqrt3Hi : ℝ) / qS =
            (2 * (qArcHiSum : ℝ) + qY * qYdec * qSqrt3Hi) / (qY * qYdec * qS) := by
          field_simp [hY, hYd, hS]
        rw [hrew, div_lt_iff₀ (by norm_num [qY_eq, qYdec_eq, qS_eq])]
        have : (10000 : ℝ) * (2 * qArcHiSum + qY * qYdec * qSqrt3Hi) <
            47445 * qY * qYdec * qS := by
          exact_mod_cast hper_hi
        linarith
      linarith [sqrt_three_qBounds.2]

end Papers.arxiv_2307_13478
