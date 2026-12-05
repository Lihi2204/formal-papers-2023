module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.RiccatiODE
public import Papers.arxiv_2303_09320.SobolevDefs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variational Extremal Bounds from Modified Riccati Solutions

Primal and dual extremal constructions $u_p$ and $\\theta_p$ built from modified Riccati solutions
and integration-by-parts bounds on `variationalInf` and `variationalSup` for B. Helffer,
*Stability estimates for semigroups in the Banach case* (`main.tex`,
Section 5, lines 814–833).

## Main declarations

* `Papers.arxiv_2303_09320.elPrimalExtremalFn`,
  `Papers.arxiv_2303_09320.elDualExtremalFn`: primal and dual Riccati extremals.
* `Papers.arxiv_2303_09320.variationalInf_le_elRiccati`,
  `Papers.arxiv_2303_09320.variationalInf_two_le_riccati`,
  `Papers.arxiv_2303_09320.le_variationalSup_elRiccati`,
  `Papers.arxiv_2303_09320.riccati_le_variationalSup_two`: integration-by-parts bounds.

## Source correspondence

* `main.tex`, lines 814–833.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-- Primal extremal function $u_p(s) = \exp(-\int_s^a \psi_{\mathrm{EL}}(r)\,dr)$ on $(0, a]$
extended continuously by $u_p(0) = 0$. -/
def elPrimalExtremalFn (m : ℝ → ℝ) (p a s : ℝ) : ℝ :=
  if 0 < s then Real.exp (-∫ r in s..a, elRiccatiSolution m p r) else 0

/-- Equational unfolding of `elPrimalExtremalFn`. -/
theorem elPrimalExtremalFn_def (m : ℝ → ℝ) (p a s : ℝ) :
    elPrimalExtremalFn m p a s =
      if 0 < s then Real.exp (-∫ r in s..a, elRiccatiSolution m p r) else 0 := by
  rw [elPrimalExtremalFn]

/-- Dual extremal function $\theta_p(s) = \exp(\int_s^b \eta_{\mathrm{EL}}(r)\,dr)$ on $[0, b]$. -/
def elDualExtremalFn (m : ℝ → ℝ) (p b s : ℝ) : ℝ :=
  Real.exp (∫ r in s..b, elRiccatiInvSolution m p r)

/-- Equational unfolding of `elDualExtremalFn`. -/
theorem elDualExtremalFn_def (m : ℝ → ℝ) (p b s : ℝ) :
    elDualExtremalFn m p b s = Real.exp (∫ r in s..b, elRiccatiInvSolution m p r) := by
  rw [elDualExtremalFn]

private lemma ofReal_lt_of_le {r a : ℝ} {T : ℝ≥0∞} (ha : 0 ≤ a) (hr : r ≤ a)
    (hT : ENNReal.ofReal a < T) : ENNReal.ofReal r < T :=
  lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff ha).mpr hr) hT

private lemma continuousOn_integral_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ ∫ r in x..b, f r) (Icc a b) := by
  have hint : IntervalIntegrable f volume a b := (uIcc_of_le hab ▸ hf).intervalIntegrable
  refine ((continuousOn_const (c := ∫ r in a..b, f r)).sub
    (intervalIntegral.continuousOn_primitive (hf.integrableOn_Icc (μ := volume)))).congr
    fun x hx ↦ ?_
  simp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_of_le hx.1, eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    (hint.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1))

private lemma integrableOn_norm_rpow_of_memLp {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {s : Set ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict s)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ p) s volume := by
  have h := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le] at h

private lemma hasDerivAt_rpow_of_pos {f : ℝ → ℝ} {f' s q : ℝ} (hf : HasDerivAt f f' s)
    (hpos : 0 < f s) : HasDerivAt (fun r ↦ f r ^ q) (q * f' * f s ^ (q - 1)) s := by
  convert hf.rpow_const (Or.inl hpos.ne') using 1; ring

private lemma ac_of_continuousOn_Icc_hasDerivAt {f : ℝ → ℝ} {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    (hcont : ContinuousOn f (Icc 0 a)) (hderiv : ∀ s ∈ Ioo 0 a, HasDerivAt f (deriv f s) s)
    (hmem : MemLp (deriv f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a))) :
    AbsolutelyContinuousOnInterval f 0 a :=
  (uIcc_of_le ha.le ▸ hcont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun s hs ↦ by
      rw [min_eq_left ha.le, max_eq_right ha.le, sdiff_empty] at hs; exact hderiv s hs)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hmem.integrable (ENNReal.one_le_ofReal.mpr hp)))

private lemma elPrimalExtremalFn_asymptotics {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {a : ℝ} (ha : 0 < a)
    (ha_lt : ENNReal.ofReal a < elRiccatiCriticalTime m p) :
    ∃ r₀ C_u : ℝ, 0 < r₀ ∧ r₀ < a ∧ 0 < C_u ∧
      let c₂ : ℝ := 1 + 1 / (2 * p)
      ∀ s ∈ Ioo 0 r₀,
        elPrimalExtremalFn m p a s ≤ C_u * s ^ (1 / c₂) ∧
        elRiccatiSolution m p s ≤ 2 / s := by
  have hd0 : HasDerivWithinAt (elRiccatiInvSolution m p) 1 (Ici 0) 0 :=
    hasDerivWithinAt_elRiccatiInvSolution_zero hp hm hm_pos
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
    (nhdsWithin_mono (s := Ioi 0) 0 fun _ (hx : _ ∈ Ioi 0) ↦ ⟨le_of_lt hx, hx.ne'⟩)
  let c₂ : ℝ := 1 + 1 / (2 * p)
  have hc₂_gt : 1 < c₂ := by have : 0 < 1 / (2 * p) := (by positivity); dsimp only [c₂]; linarith
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂_gt
  have hev1 := (tendsto_order.mp hslope).1 (1 / 2) (by norm_num)
  have hev2 := (tendsto_order.mp hslope).2 c₂ hc₂_gt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1 hev2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev1; obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev2
  let r₀ : ℝ := min (a / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos ha) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hr₀_lt : r₀ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hη_bounds : ∀ r ∈ Ioc 0 r₀, r / 2 ≤ elRiccatiInvSolution m p r ∧
      elRiccatiInvSolution m p r ≤ c₂ * r := fun r hr ↦ by
    have hr_le := hr.2.trans (min_le_right _ _)
    have hd1 : dist r 0 < δ₁ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hr.1]; linarith [hr_le.trans (min_le_left _ _)]
    have hd2 : dist r 0 < δ₂ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hr.1]; linarith [hr_le.trans (min_le_right _ _)]
    have hs1 := hδ₁ hd1 hr.1; have hs2 := hδ₂ hd2 hr.1
    rw [slope_def_field, elRiccatiInvSolution_zero, sub_zero, sub_zero, lt_div_iff₀ hr.1] at hs1
    rw [slope_def_field, elRiccatiInvSolution_zero, sub_zero, sub_zero, div_lt_iff₀ hr.1] at hs2
    exact ⟨by linarith, hs2.le⟩
  have hψ_cont : ContinuousOn (elRiccatiSolution m p) (Icc r₀ a) := fun r hr ↦
    (hasDerivAt_elRiccatiSolution hp hm hm_pos (hr₀_pos.trans_le hr.1)
      (ofReal_lt_of_le ha.le hr.2 ha_lt)).continuousAt.continuousWithinAt
  refine ⟨r₀, r₀ ^ (-(1 / c₂)), hr₀_pos, hr₀_lt, Real.rpow_pos_of_pos hr₀_pos _, fun s hs ↦ ?_⟩
  have hη_s := hη_bounds s ⟨hs.1, hs.2.le⟩
  have hψ_le_s : elRiccatiSolution m p s ≤ 2 / s := by
    rw [elRiccatiSolution_apply, div_le_div_iff₀ (by linarith [hη_s.1, hs.1]) hs.1]
    linarith [hη_s.1]
  have hψ_cont_s : ContinuousOn (elRiccatiSolution m p) (Icc s a) := fun r hr ↦
    (hasDerivAt_elRiccatiSolution hp hm hm_pos (hs.1.trans_le hr.1)
      (ofReal_lt_of_le ha.le hr.2 ha_lt)).continuousAt.continuousWithinAt
  have hint_sa : ∫ r in s..a, elRiccatiSolution m p r =
      (∫ r in s..r₀, elRiccatiSolution m p r) + (∫ r in r₀..a, elRiccatiSolution m p r) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont_s.mono (uIcc_of_le hs.2.le ▸ Icc_subset_Icc_right hr₀_lt.le)).intervalIntegrable
      (hψ_cont.mono (uIcc_of_le hr₀_lt.le ▸ le_rfl)).intervalIntegrable).symm
  have htail_nonneg : 0 ≤ ∫ r in r₀..a, elRiccatiSolution m p r :=
    intervalIntegral.integral_nonneg hr₀_lt.le fun r hr ↦
      (zero_lt_one.trans (elRiccatiSolution_gt_one hp hm hm_pos (hr₀_pos.trans_le hr.1)
        (ofReal_lt_of_le ha.le hr.2 ha_lt))).le
  have hhead_ge : (1 / c₂) * (Real.log r₀ - Real.log s) ≤
      ∫ r in s..r₀, elRiccatiSolution m p r := by
    rw [← show ∫ r in s..r₀, (1 / c₂) * r⁻¹ = (1 / c₂) * (Real.log r₀ - Real.log s) by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs.1 hr₀_pos,
        Real.log_div hr₀_pos.ne' hs.1.ne']]
    refine intervalIntegral.integral_mono_on hs.2.le
      ((continuousOn_id.inv₀ fun r hr ↦
        (hs.1.trans_le (uIcc_of_le hs.2.le ▸ hr).1).ne').intervalIntegrable.const_mul (1 / c₂))
      (hψ_cont_s.mono (uIcc_of_le hs.2.le ▸ Icc_subset_Icc_right hr₀_lt.le)).intervalIntegrable
      fun r hr ↦ ?_
    have hη_r := hη_bounds r ⟨hs.1.trans_le hr.1, hr.2⟩
    rw [elRiccatiSolution_apply, one_div c₂, ← mul_inv_rev, mul_comm r c₂, ← one_div]
    exact one_div_le_one_div_of_le (by linarith [hη_r.1, hs.1, hr.1]) (by linarith [hη_r.2])
  refine ⟨?_, hψ_le_s⟩; simp only [elPrimalExtremalFn, hs.1, ↓reduceIte]
  calc Real.exp (-∫ r in s..a, elRiccatiSolution m p r)
      ≤ Real.exp (-((1 / c₂) * (Real.log r₀ - Real.log s))) :=
        Real.exp_le_exp.mpr (neg_le_neg (by linarith))
    _ = r₀ ^ (-(1 / c₂)) * s ^ (1 / c₂) := by
        rw [Real.rpow_def_of_pos hr₀_pos, Real.rpow_def_of_pos hs.1, ← Real.exp_add]; congr 1; ring

/-- Integration-by-parts upper bound on `variationalInf ha p m` via the $p$-Euler–Lagrange
Riccati solution for any $p > 1$ and $0 < a < a^*_{\mathrm{EL}}(m, p)$. -/
theorem variationalInf_le_elRiccati {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {a : ℝ} (ha : 0 < a)
    (ha_lt : ENNReal.ofReal a < elRiccatiCriticalTime m p) :
    variationalInf ha p m ≤ m a ^ p * elRiccatiSolution m p a ^ (p - 1) := by
  let u : ℝ → ℝ := elPrimalExtremalFn m p a; let ψ : ℝ → ℝ := elRiccatiSolution m p
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hu_pos : ∀ s > 0, 0 < u s := fun s hs ↦ by
    simp only [u, elPrimalExtremalFn, hs, ↓reduceIte]; exact Real.exp_pos _
  have hψ_cp : ∀ s ∈ Ioc 0 a,
      HasDerivAt ψ (-(ψ s ^ 2 + (p / (p - 1)) * logDeriv m s * ψ s +
        (1 / (p - 1)) * ψ s ^ (2 - p))) s ∧ 1 < ψ s := fun s hs ↦
    ⟨hasDerivAt_elRiccatiSolution hp hm hm_pos hs.1 (ofReal_lt_of_le ha.le hs.2 ha_lt),
      elRiccatiSolution_gt_one hp hm hm_pos hs.1 (ofReal_lt_of_le ha.le hs.2 ha_lt)⟩
  have hu_deriv : ∀ s ∈ Ioo 0 a, HasDerivAt u (ψ s * u s) s := fun s hs ↦ by
    have hcont : ContinuousOn ψ (Icc (s / 2) a) := fun r hr ↦
      (hψ_cp r ⟨(half_pos hs.1).trans_le hr.1, hr.2⟩).1.continuousAt.continuousWithinAt
    have hd_int : HasDerivAt (fun x ↦ ∫ r in x..a, ψ r) (-ψ s) s := by
      have hψ_int : IntervalIntegrable ψ volume s a :=
        (hcont.mono (by
          rw [uIcc_of_le hs.2.le]
          exact Icc_subset_Icc_left (half_le_self hs.1.le))).intervalIntegrable
      simpa using intervalIntegral.integral_hasDerivAt_left hψ_int
        ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
          ⟨half_lt_self hs.1, hs.2⟩)
        (hcont.continuousAt (Icc_mem_nhds (half_lt_self hs.1) hs.2))
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (-∫ r in x..a, ψ r))
        (ψ s * Real.exp (-∫ r in s..a, ψ r)) s := by
      convert hd_int.neg.exp using 1; simp only [Pi.neg_apply]; ring
    rw [show u s = Real.exp (-∫ r in s..a, ψ r) by
      dsimp only [u, ψ]; rw [elPrimalExtremalFn, ite_eq_left hs.1]]
    refine hd_exp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun x hx ↦ ?_)
    dsimp only [u, ψ]; rw [elPrimalExtremalFn, ite_eq_left (mem_Ioi.mp hx)]
  obtain ⟨r₀, C_u, hr₀, hr₀_lt, hCu, hasymp⟩ :=
    elPrimalExtremalFn_asymptotics hp hm hm_pos ha ha_lt
  let c₂ : ℝ := 1 + 1 / (2 * p)
  have hu_tendsto0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ s ^ (1 / c₂)) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (1 / c₂)
        (Or.inr (by positivity : (0 : ℝ) ≤ 1 / c₂))).continuousWithinAt.trans
        (by dsimp only; rw [Real.zero_rpow (by positivity)])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using (tendsto_const_nhds (x := C_u)).mul h0) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using (hu_pos s (mem_Ioi.mp hs)).le
    · filter_upwards [Ioo_mem_nhdsGT hr₀] with s hs; have h := (hasymp s hs).1; rwa [one_div] at h
  have hu_cont_Ioc : ContinuousOn u (Ioc 0 a) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with h_eq | hs_lt
    · subst s
      have hcont_ψ : ContinuousOn ψ (Icc (a / 2) a) := fun r hr ↦
        (hψ_cp r ⟨(half_pos ha).trans_le hr.1, hr.2⟩).1.continuousAt.continuousWithinAt
      have hprim : ContinuousWithinAt (fun x ↦ ∫ r in x..a, ψ r) (Iic a) a :=
        ((continuousOn_integral_right (half_le_self ha.le) hcont_ψ) a
          (right_mem_Icc.mpr (half_le_self ha.le))).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLE (half_lt_self ha)))
      have hexp_a : ContinuousWithinAt (fun x ↦ Real.exp (-∫ r in x..a, ψ r)) (Iic a) a :=
        Real.continuous_exp.continuousAt.comp_continuousWithinAt hprim.neg
      refine (hexp_a.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Iic a) (Ioi_mem_nhds ha)) fun r hr ↦ by
          dsimp only [u]; rw [elPrimalExtremalFn, ite_eq_left (mem_Ioi.mp hr.2)])
        (by dsimp only [u]; rw [elPrimalExtremalFn, ite_eq_left ha])).mono fun _ hx ↦ hx.2
    · exact (hu_deriv s ⟨hs.1, hs_lt⟩).continuousAt.continuousWithinAt
  have hu_cont_Icc : ContinuousOn u (Icc 0 a) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hc0 : ContinuousWithinAt u (Ioi 0) 0 := by
        rw [ContinuousWithinAt, show u 0 = 0 by simp [u, elPrimalExtremalFn]]; exact hu_tendsto0
      exact (continuousWithinAt_Ioi_iff_Ici.mp hc0).mono Icc_subset_Ici_self
    · exact (hu_cont_Ioc s ⟨hs_pos, hs.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 a) (Ioi_mem_nhds hs_pos))
          fun _ hx ↦ ⟨hx.2, hx.1.2⟩)
  have hdu_bound_r₀ : ∀ s ∈ Ioo 0 r₀, ‖deriv u s‖ ≤ (2 * C_u) * s ^ (1 / c₂ - 1) := fun s hs ↦ by
    have hψ_nn : 0 ≤ ψ s := (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le.trans hr₀_lt.le⟩).2).le
    rw [(hu_deriv s ⟨hs.1, hs.2.trans hr₀_lt⟩).deriv,
      Real.norm_of_nonneg (mul_nonneg hψ_nn (hu_pos s hs.1).le)]
    calc ψ s * u s ≤ (2 / s) * (C_u * s ^ (1 / c₂)) :=
          mul_le_mul (hasymp s hs).2 (hasymp s hs).1 (hu_pos s hs.1).le (by positivity [hs.1])
      _ = (2 * C_u) * (s ^ (1 / c₂) / s) := by ring
      _ = (2 * C_u) * s ^ (1 / c₂ - 1) := by rw [Real.rpow_sub_one hs.1.ne']
  have hpow_int : IntervalIntegrable (fun s ↦ s ^ (p * (1 / c₂ - 1))) volume 0 r₀ := by
    refine intervalIntegral.intervalIntegrable_rpow' ?_
    have hc₂_pos : 0 < 2 * p + 1 := by positivity
    rw [show p * (1 / c₂ - 1) = -p / (2 * p + 1) by
      simp only [c₂]; field_simp [hp_pos.ne', hc₂_pos.ne']; ring, lt_div_iff₀ hc₂_pos]; linarith
  have hdu_memLp : MemLp (deriv u) (ENNReal.ofReal p) (volume.restrict (Ioo 0 a)) := by
    have hcont_ioo : ContinuousOn (fun s ↦ ψ s * u s) (Ioo 0 a) :=
      ContinuousOn.mul (fun r hr ↦ (hψ_cp r ⟨hr.1, hr.2.le⟩).1.continuousAt.continuousWithinAt)
        (hu_cont_Icc.mono Ioo_subset_Icc_self)
    rw [memLp_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hu_deriv s hs).deriv)]
    have hmem1 : MemLp (fun s ↦ ψ s * u s) (ENNReal.ofReal p) (volume.restrict (Ioo 0 r₀)) := by
      have hdom : MemLp (fun s ↦ (2 * C_u) * s ^ (1 / c₂ - 1)) (ENNReal.ofReal p)
          (volume.restrict (Ioo 0 r₀)) := by
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp_pos.le]
        · refine lt_of_eq_of_lt (lintegral_congr_ae ?_)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀.le).mp
              (hpow_int.const_mul ((2 * C_u) ^ p))).hasFiniteIntegral
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.eNorm_eq_ofReal (by positivity [hs.1]),
            ENNReal.ofReal_rpow_of_pos (by positivity [hs.1]),
            Real.eNorm_eq_ofReal (by positivity [hs.1]),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.1.le _),
            ← Real.rpow_mul hs.1.le, mul_comm (1 / c₂ - 1) p]
        · exact (continuousOn_const.mul (continuousOn_id.rpow_const
            fun (s : ℝ) (hs : s ∈ Ioo 0 r₀) ↦ Or.inl hs.1.ne')).aestronglyMeasurable
            measurableSet_Ioo
      refine hdom.mono ((hcont_ioo.aestronglyMeasurable measurableSet_Ioo).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hr₀_lt.le) le_rfl)) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]; refine ae_of_all _ fun s hs ↦ ?_
      rw [← (hu_deriv s ⟨hs.1, hs.2.trans hr₀_lt⟩).deriv,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))]
      exact hdu_bound_r₀ s hs
    have hmem2 : MemLp (fun s ↦ ψ s * u s) (ENNReal.ofReal p) (volume.restrict (Ico r₀ a)) := by
      have hψ_cont2 : ContinuousOn ψ (Icc r₀ a) := fun r hr ↦
        (hψ_cp r ⟨hr₀.trans_le hr.1, hr.2⟩).1.continuousAt.continuousWithinAt
      exact (hψ_cont2.mul
        (hu_cont_Icc.mono (Icc_subset_Icc_left hr₀.le))).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ico Ico_subset_Icc_self (ENNReal.ofReal p)
    exact (hmem1.add_measure hmem2).mono_measure ((Measure.restrict_mono
      (fun s hs ↦ if h : s < r₀ then Or.inl ⟨hs.1, h⟩ else Or.inr ⟨not_lt.mp h, hs.2⟩)
      le_rfl).trans (Measure.restrict_union_le _ _))
  have hu_ac := ac_of_continuousOn_Icc_hasDerivAt ha hp.le hu_cont_Icc
    (fun s hs ↦ by have h1 := hu_deriv s hs; rwa [← h1.deriv] at h1) hdu_memLp
  obtain ⟨U, ⟨hU_rep, hU_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha hp.le hu_ac hdu_memLp
  have hU_mem : U ∈ sobolevWST (p := p) ha 0 1 := by
    rw [mem_sobolevWST_iff, hU_rep 0 (left_mem_Icc.mpr ha.le), hU_rep a (right_mem_Icc.mpr ha.le)]
    simp [u, elPrimalExtremalFn, ha]
  let F : ℝ → ℝ := fun s ↦ m s ^ p * ψ s ^ (p - 1) * u s ^ p
  have hF_deriv : ∀ s ∈ Ioo 0 a, HasDerivAt F (m s ^ p * ((ψ s * u s) ^ p - u s ^ p)) s := by
    intro s hs
    have hms : 0 < m s := hm_pos s hs.1.le; have hψs : 1 < ψ s := (hψ_cp s ⟨hs.1, hs.2.le⟩).2
    have hm_d := (hm.differentiableOn one_ne_zero s hs.1.le).differentiableAt (Ici_mem_nhds hs.1)
    have hmp_d : HasDerivAt (fun r ↦ m r ^ p) (p * logDeriv m s * m s ^ p) s := by
      convert hasDerivAt_rpow_of_pos hm_d.hasDerivAt hms using 1
      rw [logDeriv_apply, Real.rpow_sub_one hms.ne']; field_simp [hms.ne']
    have hψp_d : HasDerivAt (fun r ↦ ψ r ^ (p - 1)) ((p - 1) * ψ s ^ (p - 2) *
        (-(ψ s ^ 2 + (p / (p - 1)) * logDeriv m s * ψ s + (1 / (p - 1)) * ψ s ^ (2 - p)))) s := by
      convert hasDerivAt_rpow_of_pos (hψ_cp s ⟨hs.1, hs.2.le⟩).1 (zero_lt_one.trans hψs) using 1
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hup_d : HasDerivAt (fun r ↦ u r ^ p) (p * ψ s * u s ^ p) s := by
      convert hasDerivAt_rpow_of_pos (hu_deriv s hs) (hu_pos s hs.1) using 1
      rw [Real.rpow_sub_one (hu_pos s hs.1).ne']; field_simp [(hu_pos s hs.1).ne']
    have hprod := (hmp_d.mul hψp_d).mul hup_d
    dsimp only [Pi.mul_apply] at hprod
    convert hprod using 1
    have hψ_a : ψ s ^ p = ψ s ^ (p - 2) * ψ s ^ 2 := by
      rw [← Real.rpow_natCast (ψ s) 2, ← Real.rpow_add (zero_lt_one.trans hψs)]; congr 1; ring
    have hψ_b : ψ s ^ (p - 1) = ψ s ^ (p - 2) * ψ s := by
      rw [← Real.rpow_add_one (zero_lt_one.trans hψs).ne']; congr 1; ring
    have hψ_c : ψ s ^ (p - 2) * ψ s ^ (2 - p) = 1 := by
      rw [← Real.rpow_add (zero_lt_one.trans hψs), show p - 2 + (2 - p) = 0 by ring, Real.rpow_zero]
    rw [Real.mul_rpow (zero_lt_one.trans hψs).le (hu_pos s hs.1).le, hψ_a, hψ_b]
    calc m s ^ p * (ψ s ^ (p - 2) * ψ s ^ 2 * u s ^ p - u s ^ p)
        = m s ^ p * u s ^ p * (ψ s ^ (p - 2) * ψ s ^ 2 - 1) := by ring
      _ = m s ^ p * u s ^ p * (p * logDeriv m s * (ψ s ^ (p - 2) * ψ s) + (p - 1) *
            (-(ψ s ^ (p - 2) * ψ s ^ 2 + (p / (p - 1)) * logDeriv m s * (ψ s ^ (p - 2) * ψ s) +
              (1 / (p - 1)) * (ψ s ^ (p - 2) * ψ s ^ (2 - p)))) +
            p * (ψ s ^ (p - 2) * ψ s ^ 2)) := by rw [hψ_c]; field_simp [hp1.ne']; ring
      _ = (p * logDeriv m s * m s ^ p * (ψ s ^ (p - 2) * ψ s) + m s ^ p * ((p - 1) * ψ s ^ (p - 2) *
            (-(ψ s ^ 2 + (p / (p - 1)) * logDeriv m s * ψ s + (1 / (p - 1)) * ψ s ^ (2 - p))))) *
            u s ^ p + m s ^ p * (ψ s ^ (p - 2) * ψ s) * (p * ψ s * u s ^ p) := by ring
  have hm_int : ContinuousOn (fun s ↦ m s ^ p) (Icc 0 a) :=
    (hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne').mono Icc_subset_Ici_self
  obtain ⟨M_m, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_int; let M₁ := max M_m 1
  have hmp_le : ∀ s ∈ Icc 0 a, m s ^ p ≤ M₁ := fun s hs ↦
    (Real.norm_of_nonneg (Real.rpow_nonneg (hm_pos s hs.1).le p) ▸ hMm s hs).trans (le_max_left _ 1)
  have hF_tendsto0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hexp_pos : 0 < p * (1 / c₂ - 1) + 1 := by
      have hc₂_pos : 0 < 2 * p + 1 := by positivity
      rw [show p * (1 / c₂ - 1) + 1 = (p + 1) / (2 * p + 1) by
        simp only [c₂]; field_simp [hp_pos.ne', hc₂_pos.ne']; ring]; positivity
    have h0 : Tendsto (fun s : ℝ ↦ s ^ (p * (1 / c₂ - 1) + 1)) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (p * (1 / c₂ - 1) + 1)
        (Or.inr hexp_pos.le)).continuousWithinAt.trans
        (by dsimp only; rw [Real.zero_rpow hexp_pos.ne'])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by convert (tendsto_const_nhds (x := M₁ * (2 ^ (p - 1) * C_u ^ p))).mul h0 using 1; ring)
      ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hm_pos s hs.1.le).le p)
        (Real.rpow_nonneg (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le⟩).2).le _))
        (Real.rpow_nonneg (hu_pos s hs.1).le p)
    · filter_upwards [Ioo_mem_nhdsGT hr₀] with s hs
      have hψ_nn : 0 ≤ ψ s := (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le.trans hr₀_lt.le⟩).2).le
      calc m s ^ p * ψ s ^ (p - 1) * u s ^ p
          ≤ M₁ * (2 / s) ^ (p - 1) * (C_u * s ^ (1 / c₂)) ^ p :=
            mul_le_mul (mul_le_mul (hmp_le s ⟨hs.1.le, hs.2.le.trans hr₀_lt.le⟩)
                (Real.rpow_le_rpow hψ_nn (hasymp s hs).2 hp1.le)
                (Real.rpow_nonneg hψ_nn _) (by positivity))
              (Real.rpow_le_rpow (hu_pos s hs.1).le (hasymp s hs).1 hp_pos.le)
              (Real.rpow_nonneg (hu_pos s hs.1).le p)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg zero_le_two hs.1.le) _))
        _ = M₁ * (2 ^ (p - 1) * C_u ^ p) * s ^ (p * (1 / c₂ - 1) + 1) := by
            rw [Real.div_rpow zero_le_two hs.1.le,
              Real.mul_rpow hCu.le (Real.rpow_nonneg hs.1.le _),
              ← Real.rpow_mul hs.1.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hs.1.le]
            have hpow_merge : s ^ ((p - 1) * (-1 : ℝ)) * s ^ (1 / c₂ * p) =
                s ^ (p * (1 / c₂ - 1) + 1) := by rw [← Real.rpow_add hs.1]; congr 1; ring
            calc M₁ * (2 ^ (p - 1) * s ^ ((p - 1) * (-1 : ℝ))) * (C_u ^ p * s ^ (1 / c₂ * p))
                = M₁ * (2 ^ (p - 1) * C_u ^ p) *
                    (s ^ ((p - 1) * (-1 : ℝ)) * s ^ (1 / c₂ * p)) := by ring
              _ = M₁ * (2 ^ (p - 1) * C_u ^ p) * s ^ (p * (1 / c₂ - 1) + 1) := by rw [hpow_merge]
  have hF_tendsto_a : Tendsto F (𝓝[<] a) (𝓝 (F a)) := by
    have hm_a : ContinuousAt (fun r ↦ m r ^ p) a :=
      ((hm.differentiableOn one_ne_zero a ha.le).differentiableAt
        (Ici_mem_nhds ha)).continuousAt.rpow_const (Or.inl (hm_pos a ha.le).ne')
    have hψ_a : ContinuousAt (fun r ↦ ψ r ^ (p - 1)) a :=
      (hψ_cp a ⟨ha, le_rfl⟩).1.continuousAt.rpow_const
        (Or.inl (zero_lt_one.trans (hψ_cp a ⟨ha, le_rfl⟩).2).ne')
    have hu_a : ContinuousWithinAt (fun r ↦ u r ^ p) (Iic a) a :=
      ((hu_cont_Ioc a ⟨ha, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic a) (Ioi_mem_nhds ha))
          fun _ hx ↦ ⟨hx.2, hx.1⟩)).rpow_const (Or.inl (by simp [u, elPrimalExtremalFn, ha]))
    exact ((hm_a.continuousWithinAt.mul hψ_a.continuousWithinAt).mul hu_a).mono_left
      (nhdsWithin_mono a fun _ hx ↦ hx.le)
  have hsub_nn : ∀ s ∈ Ioo 0 a, 0 ≤ (ψ s * u s) ^ p - u s ^ p := fun s hs ↦ by
    have hψ_gt := (hψ_cp s ⟨hs.1, hs.2.le⟩).2
    rw [Real.mul_rpow (zero_lt_one.trans hψ_gt).le (hu_pos s hs.1).le]
    have : 1 ≤ ψ s ^ p := Real.one_le_rpow hψ_gt.le hp_pos.le
    nlinarith [Real.rpow_nonneg (hu_pos s hs.1).le p]
  have hint_integrand : IntervalIntegrable (fun s ↦ m s ^ p * ((ψ s * u s) ^ p - u s ^ p))
      volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    have hdu_p := integrableOn_norm_rpow_of_memLp hp_pos hdu_memLp
    have hu_p := integrableOn_norm_rpow_of_memLp hp_pos
      (hu_cont_Icc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self (ENNReal.ofReal p))
    refine ((hdu_p.add hu_p).const_mul M₁).mono' ?_ ?_
    · have hae : (fun s ↦ m s ^ p * ((ψ s * u s) ^ p - u s ^ p)) =ᵐ[volume.restrict (Ioo 0 a)]
          fun s ↦ m s ^ p * (‖deriv u s‖ ^ p - ‖u s‖ ^ p) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_; dsimp only
        have hdu_nn : 0 ≤ deriv u s := by
          rw [(hu_deriv s hs).deriv]
          exact mul_nonneg (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le⟩).2).le (hu_pos s hs.1).le
        rw [Real.norm_of_nonneg hdu_nn, Real.norm_of_nonneg (hu_pos s hs.1).le,
          (hu_deriv s hs).deriv]
      exact (hm_int.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo |>.mul
        (hdu_p.aestronglyMeasurable.sub hu_p.aestronglyMeasurable)).congr hae.symm
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_; dsimp only [Pi.add_apply]
      have hdu_nn : 0 ≤ deriv u s := by
        rw [(hu_deriv s hs).deriv]
        exact mul_nonneg (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le⟩).2).le (hu_pos s hs.1).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hm_pos s hs.1.le).le p)
        (hsub_nn s hs))]
      have hdiff_le : (ψ s * u s) ^ p - u s ^ p ≤ ‖deriv u s‖ ^ p + ‖u s‖ ^ p := by
        rw [Real.norm_of_nonneg hdu_nn, Real.norm_of_nonneg (hu_pos s hs.1).le,
          (hu_deriv s hs).deriv]
        linarith [Real.rpow_nonneg (hu_pos s hs.1).le p]
      exact mul_le_mul (hmp_le s (Ioo_subset_Icc_self hs)) hdiff_le (hsub_nn s hs) (by positivity)
  have hibp : ∫ s in (0 : ℝ)..a, m s ^ p * ((ψ s * u s) ^ p - u s ^ p) =
      m a ^ p * ψ a ^ (p - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha hF_deriv hint_integrand
      hF_tendsto0 hF_tendsto_a, sub_zero]; simp [F, u, elPrimalExtremalFn, ha]
  have hU_val : ∫ s in Ioo 0 a,
      m s ^ p * max (|w1pDeriv U s| ^ p - |w1pRep ha U s| ^ p) 0 =
      m a ^ p * ψ a ^ (p - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le, ← hibp]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ha.le, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hU_deriv, ae_restrict_mem measurableSet_Ioo] with s hdu_eq hs
    rw [hdu_eq.trans (hu_deriv s hs).deriv, hU_rep s (Ioo_subset_Icc_self hs),
      abs_of_nonneg (mul_nonneg (zero_lt_one.trans (hψ_cp s ⟨hs.1, hs.2.le⟩).2).le
        (hu_pos s hs.1).le),
      abs_of_nonneg (hu_pos s hs.1).le, max_eq_left (hsub_nn s hs)]
  rw [variationalInf_def]
  have h_bdd_below : BddBelow (range fun v : sobolevWST (p := p) ha 0 1 ↦
      ∫ s in Ioo 0 a, m s ^ p * max (|w1pDeriv v.1 s| ^ p - |w1pRep ha v.1 s| ^ p) 0) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hm_pos s hs.1.le).le p) (le_max_right _ _)⟩
  exact (ciInf_le h_bdd_below ⟨U, hU_mem⟩).trans_eq hU_val

/-- For $p = 2$ and $0 < a < a^*(m, 2)$, `variationalInf ha 2 m ≤ m a ^ 2 * riccatiSolution m 2 a`.
-/
theorem variationalInf_two_le_riccati {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) {a : ℝ} (ha : 0 < a)
    (ha_lt : ENNReal.ofReal a < riccatiCriticalTime m 2) :
    variationalInf ha 2 m ≤ m a ^ 2 * riccatiSolution m 2 a := by
  rw [← elRiccatiCriticalTime_two] at ha_lt
  have h := variationalInf_le_elRiccati one_lt_two hm hm_pos ha ha_lt
  rwa [elRiccatiSolution_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at h

private lemma w1pRep_le_exp_of_mem_sobolevG {b p : ℝ} {hb : 0 < b} {θ : IntervalW1p 0 b p}
    (hθ : θ ∈ sobolevG hb) {s : ℝ} (hs : s ∈ Icc 0 b) : w1pRep hb θ s ≤ Real.exp b := by
  let g : ℝ → ℝ := fun r ↦ Real.exp r * w1pRep hb θ r
  have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
    ((Real.contDiff_exp.contDiffOn).absolutelyContinuousOnInterval).mul
      (absolutelyContinuousOnInterval_w1pRep hb θ)
  have hsb : 0 ≤ g b - g s := by
    have hg_ac' : AbsolutelyContinuousOnInterval g s b := hg_ac.mono (by
      rw [uIcc_of_le hs.2, uIcc_of_le hb.le]; exact Icc_subset_Icc_left hs.1)
    have hg_deriv : ∀ᵐ r, r ∈ uIoc s b →
        HasDerivAt g (Real.exp r * (w1pRep hb θ r + w1pDeriv θ r)) r := by
      rw [uIoc_of_le hs.2, ← ae_restrict_iff' measurableSet_Ioc,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1) ?_
      filter_upwards [ae_hasDerivAt_w1pRep hb θ] with r hr
      convert (Real.hasDerivAt_exp r).mul hr using 1; ring
    rw [← hg_ac'.integral_eq_sub_of_ae_hasDerivAt hg_deriv, intervalIntegral.integral_of_le hs.2]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hs.1)
      (mem_sobolevG_iff.mp hθ).2] with r hr
    exact mul_nonneg (Real.exp_pos r).le (by linarith [(abs_le.mp hr).1])
  have hgb : g b = Real.exp b := by simp [g, (mem_sobolevG_iff.mp hθ).1]
  have hgs_le : Real.exp s * w1pRep hb θ s ≤ Real.exp b := by linarith
  have hexp_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1
  have hrep_nn : 0 ≤ w1pRep hb θ s := w1pRep_nonneg_of_mem_sobolevG hθ hs
  nlinarith

private lemma exists_elDualExtremalSobolev {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {b : ℝ} (hb : 0 < b)
    (hb_lt : ENNReal.ofReal b < elRiccatiCriticalTime m p) :
    ContinuousOn (elRiccatiInvSolution m p) (Icc 0 b) ∧
      ContinuousOn (elDualExtremalFn m p b) (Icc 0 b) ∧
      (∀ s ∈ Ioo 0 b, HasDerivAt (elDualExtremalFn m p b)
        (-elRiccatiInvSolution m p s * elDualExtremalFn m p b s) s) ∧
      ∃ Θ : IntervalW1p 0 b p, Θ ∈ sobolevG (p := p) hb ∧
        (∀ t ∈ Icc 0 b, w1pRep hb Θ t = elDualExtremalFn m p b t) ∧
        w1pDeriv Θ =ᵐ[volume.restrict (Ioo 0 b)] deriv (elDualExtremalFn m p b) := by
  let θ : ℝ → ℝ := elDualExtremalFn m p b; let η : ℝ → ℝ := elRiccatiInvSolution m p
  have hp_pos : 0 < p := by linarith
  have hη_cont : ContinuousOn η (Icc 0 b) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact (hasDerivWithinAt_elRiccatiInvSolution_zero hp hm hm_pos).continuousWithinAt.mono
        Icc_subset_Ici_self
    · exact (hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs_pos
        (ofReal_lt_of_le hb.le hs.2 hb_lt)).1.continuousAt.continuousWithinAt
  have hη_01 : ∀ s ∈ Ioc 0 b, 0 < η s ∧ η s < 1 := fun s hs ↦
    ⟨(hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs.1 (ofReal_lt_of_le hb.le hs.2 hb_lt)).2.1,
      (hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs.1 (ofReal_lt_of_le hb.le hs.2 hb_lt)).2.2⟩
  have hθ_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt θ (-η s * θ s) s := fun s hs ↦ by
    have hd_int : HasDerivAt (fun x ↦ ∫ r in x..b, η r) (-η s) s := by
      have hη_int : IntervalIntegrable η volume s b :=
        (hη_cont.mono (by
          rw [uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1.le)).intervalIntegrable
      simpa using intervalIntegral.integral_hasDerivAt_left hη_int
        ((hη_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hη_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (∫ r in x..b, η r))
        (-η s * Real.exp (∫ r in s..b, η r)) s := by convert hd_int.exp using 1; ring
    exact hd_exp
  have hθ_cont : ContinuousOn θ (Icc 0 b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_integral_right hb.le hη_cont)
  have hdθ_memLp : MemLp (deriv θ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 b)) := by
    rw [memLp_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hθ_deriv s hs).deriv)]
    exact ((hη_cont.neg).mul hθ_cont).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal p)
  have hθ_ac := ac_of_continuousOn_Icc_hasDerivAt hb hp.le hθ_cont
    (fun s hs ↦ by have h1 := hθ_deriv s hs; rwa [← h1.deriv] at h1) hdθ_memLp
  obtain ⟨Θ, ⟨hΘ_rep, hΘ_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hb hp.le hθ_ac hdθ_memLp
  have hΘ_mem : Θ ∈ sobolevG (p := p) hb := by
    rw [mem_sobolevG_iff, hΘ_rep b (right_mem_Icc.mpr hb.le)]
    refine ⟨by simp [θ, elDualExtremalFn], ?_⟩
    have hΘ_deriv' := (ae_restrict_iff' measurableSet_Ioo).mp hΘ_deriv
    rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hΘ_deriv'] with s hds hs
    rw [hds hs, (hθ_deriv s hs).deriv, hΘ_rep s (Ioo_subset_Icc_self hs)]
    dsimp only [θ, elDualExtremalFn]
    rw [abs_mul, abs_neg, abs_of_pos (hη_01 s ⟨hs.1, hs.2.le⟩).1,
      abs_of_nonneg (Real.exp_nonneg _)]
    nlinarith [(hη_01 s ⟨hs.1, hs.2.le⟩).2, Real.exp_nonneg (∫ r in s..b, η r)]
  exact ⟨hη_cont, hθ_cont, hθ_deriv, Θ, hΘ_mem, hΘ_rep, hΘ_deriv⟩

/-- Lower bound on `variationalSup hb p m` via the dual $p$-Euler–Lagrange Riccati extremal
$\theta_p(s) = \exp(\int_s^b \eta_{\mathrm{EL}}(r)\,dr)$ for any $p > 1$ and
$0 < b < a^*_{\mathrm{EL}}(m, p)$. -/
theorem le_variationalSup_elRiccati {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {b : ℝ} (hb : 0 < b)
    (hb_lt : ENNReal.ofReal b < elRiccatiCriticalTime m p) :
    (∫ s in Ioo 0 b, (1 / m s ^ p) * (elDualExtremalFn m p b s ^ p -
        (elRiccatiInvSolution m p s * elDualExtremalFn m p b s) ^ p)) ≤
      variationalSup hb p m := by
  let θ : ℝ → ℝ := elDualExtremalFn m p b; let η : ℝ → ℝ := elRiccatiInvSolution m p
  have hp_pos : 0 < p := by linarith
  obtain ⟨_, _, hθ_deriv, Θ, hΘ_mem, hΘ_rep, hΘ_deriv⟩ :=
    exists_elDualExtremalSobolev hp hm hm_pos hb hb_lt
  have hbdd : BddAbove (range fun φ : sobolevG (p := p) hb ↦
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)) := by
    have hm_inv_cont : ContinuousOn (fun s ↦ 1 / m s ^ p) (Icc 0 b) :=
      (continuousOn_const.div (hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne').mono Icc_subset_Ici_self
    obtain ⟨M_inv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_inv_cont
    let M₁ := max M_inv 1
    have hminv_le : ∀ s ∈ Icc 0 b, 1 / m s ^ p ≤ M₁ := fun s hs ↦
      (Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos s hs.1).le p)) ▸
        hMinv s hs).trans (le_max_left _ 1)
    refine ⟨b * (M₁ * Real.exp b ^ p), ?_⟩; rintro _ ⟨φ, rfl⟩
    have hrep_cont : ContinuousOn (w1pRep hb φ.1) (Icc 0 b) :=
      (continuous_w1pRep hb φ.1).continuousOn
    have hrep_p := integrableOn_norm_rpow_of_memLp hp_pos
      (hrep_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self (ENNReal.ofReal p))
    have hder_p := integrableOn_norm_rpow_of_memLp hp_pos (memLp_w1pDeriv hp.le φ.1)
    have hint_φ : IntegrableOn (fun s ↦ (1 / m s ^ p) *
        (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)) (Ioo 0 b) volume := by
      refine ((hrep_p.add hder_p).const_mul M₁).mono'
        (hm_inv_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo |>.mul
          (hrep_p.aestronglyMeasurable.sub hder_p.aestronglyMeasurable)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (hm_pos s hs.1.le).le p))]
      have habs_sub : abs (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p) ≤
          ‖w1pRep hb φ.1 s‖ ^ p + ‖w1pDeriv φ.1 s‖ ^ p := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        calc abs (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)
            ≤ abs (|w1pRep hb φ.1 s| ^ p) + abs (|w1pDeriv φ.1 s| ^ p) := abs_sub _ _
          _ = |w1pRep hb φ.1 s| ^ p + |w1pDeriv φ.1 s| ^ p := by
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) habs_sub (abs_nonneg _) (by positivity)
    calc ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p)
        ≤ ∫ _ in Ioo 0 b, (M₁ * Real.exp b ^ p) := by
          have hconst_int : IntegrableOn (fun _ : ℝ ↦ M₁ * Real.exp b ^ p) (Ioo 0 b) volume :=
            (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
          refine integral_mono_ae hint_φ hconst_int ?_
          filter_upwards [(mem_sobolevG_iff.mp φ.2).2, ae_restrict_mem measurableSet_Ioo]
            with s hder_le hs
          have hrep_nn := w1pRep_nonneg_of_mem_sobolevG φ.2 (Ioo_subset_Icc_self hs)
          have hpow_le : |w1pRep hb φ.1 s| ^ p - |w1pDeriv φ.1 s| ^ p ≤ Real.exp b ^ p := by
            rw [abs_of_nonneg hrep_nn]
            linarith [Real.rpow_le_rpow hrep_nn
              (w1pRep_le_exp_of_mem_sobolevG φ.2 (Ioo_subset_Icc_self hs)) hp_pos.le,
              Real.rpow_nonneg (abs_nonneg (w1pDeriv φ.1 s)) p]
          exact mul_le_mul (hminv_le s (Ioo_subset_Icc_self hs)) hpow_le
            (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _)
              (hder_le.trans (le_abs_self _)) hp_pos.le)) (by positivity)
      _ = b * (M₁ * Real.exp b ^ p) := by
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb.le]
  have hΘ_eq : ∫ s in Ioo 0 b, (1 / m s ^ p) * (|w1pRep hb Θ s| ^ p - |w1pDeriv Θ s| ^ p) =
      ∫ s in Ioo 0 b, (1 / m s ^ p) * (θ s ^ p - (η s * θ s) ^ p) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hΘ_deriv' := (ae_restrict_iff' measurableSet_Ioo).mp hΘ_deriv
    filter_upwards [hΘ_deriv'] with s hds hs
    rw [hΘ_rep s (Ioo_subset_Icc_self hs), hds hs, (hθ_deriv s hs).deriv]
    dsimp only [θ, elDualExtremalFn]
    rw [abs_of_nonneg (Real.exp_nonneg _), abs_mul, abs_neg,
      abs_of_nonneg (hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs.1
        (ofReal_lt_of_le hb.le hs.2.le hb_lt)).2.1.le, abs_of_nonneg (Real.exp_nonneg _)]
  rw [variationalSup_def, ← hΘ_eq]; exact le_ciSup hbdd ⟨Θ, hΘ_mem⟩

/-- For $p = 2$ and $0 < b < a^*(m, 2)$,
`m b ^ (-2 : ℝ) * riccatiSolution m 2 b ^ (-1 : ℝ) ≤ variationalSup hb 2 m`. -/
theorem riccati_le_variationalSup_two {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) {b : ℝ} (hb : 0 < b)
    (hb_lt : ENNReal.ofReal b < riccatiCriticalTime m 2) :
    m b ^ (-2 : ℝ) * riccatiSolution m 2 b ^ (-1 : ℝ) ≤ variationalSup hb 2 m := by
  have hb_lt' : ENNReal.ofReal b < elRiccatiCriticalTime m 2 := by
    rw [elRiccatiCriticalTime_two]; exact hb_lt
  have hsup := le_variationalSup_elRiccati one_lt_two hm hm_pos hb hb_lt'
  let θ : ℝ → ℝ := elDualExtremalFn m 2 b; let η : ℝ → ℝ := elRiccatiInvSolution m 2
  obtain ⟨hη_cont, hθ_cont, hθ_deriv, _⟩ :=
    exists_elDualExtremalSobolev one_lt_two hm hm_pos hb hb_lt'
  let G : ℝ → ℝ := fun s ↦ m s ^ (-2 : ℝ) * η s * θ s ^ 2
  have hG_cont : ContinuousOn G (Icc 0 b) :=
    (((hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne').mono Icc_subset_Ici_self).mul
      hη_cont).mul (hθ_cont.pow 2)
  have hG_deriv : ∀ s ∈ Ioo 0 b,
      HasDerivAt G ((1 / m s ^ (2 : ℝ)) * (θ s ^ (2 : ℝ) - (η s * θ s) ^ (2 : ℝ))) s := by
    intro s hs
    have hms : 0 < m s := hm_pos s hs.1.le
    obtain ⟨hη_d, hη_pos, _⟩ := hasDerivAt_elRiccatiInvSolution one_lt_two hm hm_pos hs.1
      (ofReal_lt_of_le hb.le hs.2.le hb_lt')
    have hm_d := (hm.differentiableOn one_ne_zero s hs.1.le).differentiableAt (Ici_mem_nhds hs.1)
    have hmn2_d : HasDerivAt (fun r ↦ m r ^ (-2 : ℝ)) (-2 * logDeriv m s * m s ^ (-2 : ℝ)) s := by
      convert hasDerivAt_rpow_of_pos hm_d.hasDerivAt hms using 1
      rw [logDeriv_apply, show (-2 : ℝ) - 1 = -2 + -1 by ring, Real.rpow_add hms,
        Real.rpow_neg_one]; field_simp [hms.ne']
    have hθ2_d : HasDerivAt (fun r ↦ θ r ^ 2) (-2 * η s * θ s ^ 2) s := by
      convert (hθ_deriv s hs).pow 2 using 1; ring
    have hprod := (hmn2_d.mul hη_d).mul hθ2_d
    dsimp only [Pi.mul_apply] at hprod; convert hprod using 1
    simp only [η, Real.rpow_two, Real.rpow_neg hms.le, elRiccatiInvField_apply, logDeriv_apply,
      derivWithin_of_mem_nhds (Ici_mem_nhds hs.1), max_eq_left hη_pos.le]
    norm_num; field_simp [hms.ne']; ring
  have hint_G : IntervalIntegrable
      (fun s ↦ (1 / m s ^ (2 : ℝ)) * (θ s ^ (2 : ℝ) - (η s * θ s) ^ (2 : ℝ))) volume 0 b := by
    have hcont_g : ContinuousOn
        (fun s ↦ (1 / m s ^ (2 : ℝ)) * (θ s ^ (2 : ℝ) - (η s * θ s) ^ (2 : ℝ))) (Icc 0 b) :=
      ((continuousOn_const.div (hm.continuousOn.rpow_const fun s hs ↦ Or.inl (hm_pos s hs).ne')
        fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) 2).ne').mono Icc_subset_Ici_self).mul
        ((hθ_cont.rpow_const fun _ _ ↦ Or.inr zero_le_two).sub
          ((hη_cont.mul hθ_cont).rpow_const fun _ _ ↦ Or.inr zero_le_two))
    exact (hcont_g.mono (uIcc_of_le hb.le ▸ le_rfl)).intervalIntegrable
  have hibp : ∫ s in (0 : ℝ)..b,
      (1 / m s ^ (2 : ℝ)) * (θ s ^ (2 : ℝ) - (η s * θ s) ^ (2 : ℝ)) =
      m b ^ (-2 : ℝ) * riccatiSolution m 2 b ^ (-1 : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hG_cont hG_deriv hint_G]
    have hG0 : G 0 = 0 := by simp [G, η, elRiccatiInvSolution_zero]
    have hGb : G b = m b ^ (-2 : ℝ) * riccatiSolution m 2 b ^ (-1 : ℝ) := by
      simp only [G, θ, elDualExtremalFn, intervalIntegral.integral_same, Real.exp_zero,
        one_pow, mul_one, riccatiSolution_apply, riccatiInvSolution_def, η,
        elRiccatiInvSolution_def, Real.rpow_neg_one, one_div, inv_inv]; norm_num
    rw [hG0, hGb, sub_zero]
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] at hibp
  exact hibp ▸ hsup

end Papers.arxiv_2303_09320

end
