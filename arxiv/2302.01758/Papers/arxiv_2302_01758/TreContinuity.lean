module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01758.TreMultiIntersection

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Energy Domain and Continuity of the Twist Defect Curve

This module formalizes the energy domain `treDomain a b` of the TRE curve $\mathcal{C}_{a,b}$
and proves continuity of the twist defect function $c \mapsto \varepsilon(c)$ (`treDefect a b`)
on $(-b, 0]$ for G. J. Gutierrez Guillen, E. Aldo Arroyo, P. Mardesic, and D. Sugny,
*Signatures of physical constraints in rotating rigid bodies* (`arXiv:2302.01758v1`):

* `treDomain a b`: the domain
  $\{c \mid \exists \varepsilon, (c, \varepsilon) \in \mathcal{C}_{a,b}\}$.
* `Ioc_subset_treDomain`: $(-b, 0] \subseteq \mathrm{treDomain}(a,b)$.
* `continuousOn_treDefect_Ioc`: continuity of $c \mapsto \varepsilon(c)$ on $(-b, 0]$.

## Main declarations

* `Papers.arxiv_2302_01758.treDomain`: energy domain of the TRE curve.
* `Papers.arxiv_2302_01758.Ioc_subset_treDomain`: inclusion
  $(-b, 0] \subseteq \mathrm{treDomain}(a,b)$.
* `Papers.arxiv_2302_01758.continuousOn_treDefect_Ioc`: continuity on $(-b, 0]$.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`), Section 5
  (`\label{sec:TRE}`, lines 331–334) and Section 6 (`\label{sub.phy}`, lines 526–556).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-- The domain of $c \in (-b, a)$ on which the TRE curve $\mathcal{C}_{a,b}$ is defined. -/
def treDomain (a b : ℝ) : Set ℝ :=
  {c | ∃ ε, inTreCurve a b c ε}

/-- Definitional expansion of `treDomain`. -/
theorem treDomain_def (a b : ℝ) :
    treDomain a b = {c | ∃ ε, inTreCurve a b c ε} :=
  rfl

theorem Ioc_subset_treDomain {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    Ioc (-b) 0 ⊆ treDomain a b := by
  intro c hc
  obtain ⟨ε, hε, _⟩ := (treCurve_is_graph ha hb0 hb1).2.1 c hc
  exact ⟨ε, hε⟩

theorem inTreCurve_treDefect_of_mem_treDomain {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc : c ∈ treDomain a b) :
    inTreCurve a b c (treDefect a b c) :=
  (inTreCurve_iff_eq_treDefect ha hb0 hb1 hc).2 rfl

private lemma incompleteEllipticF_eq_desing_of_neg {a b c v : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hc_lo : -b < c) (hc_hi : c < 0) (hv_lo : -c / b ≤ v) (hv_hi : v ≤ 1) :
    incompleteEllipticF a b c v =
      ∫ y in √((v - (-c / b)) / (1 - (-c / b)))..1,
        2 * diagWeight a b (-c / b + (1 - (-c / b)) * y ^ 2) / √(1 - y ^ 2) := by
  set u := -c / b
  have hu0 : 0 < u := div_pos (neg_pos.2 hc_hi) hb0
  have hu1 : u < 1 := by rw [div_lt_one hb0]; linarith only [hc_lo]
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have hc_eq : c = -b * u := by
    unfold u; have hb_ne : b ≠ 0 := hb0.ne'; field_simp
  set y₀ := √((v - u) / (1 - u))
  have hy₀_nn : 0 ≤ y₀ := Real.sqrt_nonneg _
  have hy₀_sq : y₀ ^ 2 = (v - u) / (1 - u) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.2 hv_lo) h1u.le)
  have hy₀_le : y₀ ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one h1u).2 (by linarith only [hv_hi]))
  rw [hc_eq, incompleteEllipticF_eq_integral_algIntegrand ha hb0]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := y₀) (b := 1) (f := fun y ↦ u + (1 - u) * y ^ 2)
    (f' := fun y ↦ 2 * (1 - u) * y) (g := algIntegrand a b (-b * u))
    (by fun_prop)
    (fun y _ ↦ by
      refine ((hasDerivAt_const y u).add
        (((hasDerivAt_id y).pow 2).const_mul (1 - u))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id]
      ring)
    (fun y hy ↦ by
      rw [min_eq_left hy₀_le, max_eq_right hy₀_le] at hy
      have hy0 : 0 ≤ y := hy₀_nn.trans hy.1.le
      nlinarith only [h1u, hy0])
  have hf0 : u + (1 - u) * y₀ ^ 2 = v := by
    rw [hy₀_sq]
    have h1u_ne : 1 - u ≠ 0 := h1u.ne'
    field_simp
    ring
  have hf1 : u + (1 - u) * (1 : ℝ) ^ 2 = 1 := by ring
  rw [hf0, hf1] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_uIoo fun y hy ↦ ?_
  rw [uIoo_of_le hy₀_le] at hy
  have hy0 : 0 < y := hy₀_nn.trans_lt hy.1
  have hy1 : y < 1 := hy.2
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith only [hy0, hy1]
  have hxu : u ≤ u + (1 - u) * y ^ 2 := by nlinarith only [h1u, sq_nonneg y]
  have hx1 : u + (1 - u) * y ^ 2 ≤ 1 := by nlinarith only [h1u, hy_sq]
  dsimp only [Function.comp_apply]
  rw [algIntegrand_diag_eq ha hb0 hu0.le hxu hx1]
  have hd1 : u + (1 - u) * y ^ 2 - u = (1 - u) * y ^ 2 := by ring
  have hd2 : 1 - (u + (1 - u) * y ^ 2) = (1 - u) * (1 - y ^ 2) := by ring
  rw [hd1, hd2,
    show (1 - u) * y ^ 2 * ((1 - u) * (1 - y ^ 2)) = ((1 - u) * y) ^ 2 * (1 - y ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith only [h1u, hy0])]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith only [hy0, hy1]
  have hsq1y : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 h1y
  field_simp

private lemma tendsto_desing_integral_of_neg {a b chi c₀ : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hchi_gt : c₀ < chi) (hchi_lt : chi < 0)
    {c_seq u_seq y_seq : ℕ → ℝ} {u₀ y₀ : ℝ}
    (hc_hi : ∀ j, c_seq j < chi)
    (hu_eq : ∀ j, u_seq j = -c_seq j / b)
    (hu₀_eq : u₀ = -c₀ / b)
    (hu_lt1 : ∀ j, u_seq j < 1)
    (hu₀_lt1 : u₀ < 1)
    (hc_tendsto : Tendsto c_seq atTop (𝓝 c₀))
    (hy_tendsto : Tendsto y_seq atTop (𝓝 y₀)) :
    Tendsto (fun j ↦ ∫ y in (0 : ℝ)..1,
      if y_seq j ≤ y then
        2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0)
      atTop (𝓝 (∫ y in (0 : ℝ)..1,
        if y₀ ≤ y then
          2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2) else 0)) := by
  have hachi_pos : 0 < -a * chi := by nlinarith only [ha, hchi_lt]
  have hbound_int : IntervalIntegrable
      (fun y ↦ (2 / √(-a * chi)) * (1 / √((y - (-1)) * (1 - y)))) volume 0 1 := by
    have hker : IntervalIntegrable (fun y ↦ 1 / √((y - (-1)) * (1 - y))) volume (-1) 1 :=
      TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub
    exact (hker.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_left (by norm_num))).const_mul (2 / √(-a * chi))
  have hlim_bochner := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (uIoc 0 1))
    (F := fun (j : ℕ) (y : ℝ) ↦
      if y_seq j ≤ y then
        2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0)
    (f := fun y ↦
      if y₀ ≤ y then 2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2) else 0)
    (fun y ↦ (2 / √(-a * chi)) * (1 / √((y - (-1)) * (1 - y))))
    (fun j ↦ by
      refine Measurable.aestronglyMeasurable ?_
      have hfn : (fun y ↦ if y_seq j ≤ y then
          2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0) =
          fun y ↦ if y_seq j ≤ y then
            2 * ((1 - b * (u_seq j + (1 - u_seq j) * y ^ 2)) /
              √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                (a + b * (u_seq j + (1 - u_seq j) * y ^ 2)))) / √(1 - y ^ 2) else 0 :=
        funext fun y ↦ by rw [diagWeight_def]
      rw [hfn]
      have hx_meas : Measurable (fun y : ℝ ↦ u_seq j + (1 - u_seq j) * y ^ 2) :=
        measurable_const.add (measurable_const.mul (measurable_id.pow_const 2))
      have hterm_meas : Measurable (fun y : ℝ ↦
          2 * ((1 - b * (u_seq j + (1 - u_seq j) * y ^ 2)) /
            √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
              (a + b * (u_seq j + (1 - u_seq j) * y ^ 2)))) / √(1 - y ^ 2)) :=
        (measurable_const.mul ((measurable_const.sub (measurable_const.mul hx_meas)).div
          (((measurable_const.mul hx_meas).mul
            (measurable_const.add (measurable_const.mul hx_meas))).sqrt))).div
          ((measurable_const.sub (measurable_id.pow_const 2)).sqrt)
      exact Measurable.ite measurableSet_Ici hterm_meas measurable_const)
    (by rw [uIoc_of_le zero_le_one]; exact hbound_int.1)
    (fun j ↦ ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hy
      split_ifs
      · by_cases hy1 : y = 1
        · rw [hy1]; simp
        · have hy_lt1 : y < 1 := lt_of_le_of_ne hy.2 hy1
          have huj_lo : -chi / b ≤ u_seq j := by
            rw [hu_eq j]
            exact (div_le_div_iff_of_pos_right hb0).2 (by linarith only [hc_hi j])
          have huj_lt1 : u_seq j < 1 := hu_lt1 j
          have hx_ge : -chi / b ≤ u_seq j + (1 - u_seq j) * y ^ 2 := by
            have : u_seq j ≤ u_seq j + (1 - u_seq j) * y ^ 2 := by
              nlinarith only [huj_lt1, sq_nonneg y]
            exact huj_lo.trans this
          have hx_pos : 0 < u_seq j + (1 - u_seq j) * y ^ 2 :=
            (div_pos (neg_pos.2 hchi_lt) hb0).trans_le hx_ge
          have hy_sq : y ^ 2 ≤ 1 := by nlinarith only [hy.1, hy_lt1]
          have hx_le1 : u_seq j + (1 - u_seq j) * y ^ 2 ≤ 1 := by
            nlinarith only [huj_lt1, hy_sq]
          rw [Real.norm_eq_abs, diagWeight_def]
          have hnum_nn : 0 ≤ 1 - b * (u_seq j + (1 - u_seq j) * y ^ 2) := by
            nlinarith only [hb0, hb1, hx_le1]
          have hnum_le : 1 - b * (u_seq j + (1 - u_seq j) * y ^ 2) ≤ 1 := by
            nlinarith only [hb0, hx_pos]
          have hden_pos :
              0 < √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                (a + b * (u_seq j + (1 - u_seq j) * y ^ 2))) := by positivity
          have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy.1, hy_lt1]
          rw [abs_of_nonneg (by positivity)]
          have hw_le :
              (1 - b * (u_seq j + (1 - u_seq j) * y ^ 2)) /
                √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                  (a + b * (u_seq j + (1 - u_seq j) * y ^ 2))) ≤ 1 / √(-a * chi) := by
            calc (1 - b * (u_seq j + (1 - u_seq j) * y ^ 2)) /
                  √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                    (a + b * (u_seq j + (1 - u_seq j) * y ^ 2)))
                ≤ 1 / √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                    (a + b * (u_seq j + (1 - u_seq j) * y ^ 2))) :=
                  div_le_div_of_nonneg_right hnum_le hden_pos.le
              _ ≤ 1 / √(-a * chi) := by
                  refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hachi_pos)
                    (Real.sqrt_le_sqrt ?_)
                  have hbx_ge : -chi ≤ b * (u_seq j + (1 - u_seq j) * y ^ 2) := by
                    have := (div_le_iff₀ hb0).1 hx_ge
                    linarith only [this]
                  have habx_ge : a ≤ a + b * (u_seq j + (1 - u_seq j) * y ^ 2) := by
                    nlinarith only [hb0, hx_pos]
                  nlinarith only [ha, hchi_lt, hbx_ge, habx_ge]
          have hfac_y : (y - (-1)) * (1 - y) = 1 - y ^ 2 := by ring
          calc 2 * ((1 - b * (u_seq j + (1 - u_seq j) * y ^ 2)) /
                √(b * (u_seq j + (1 - u_seq j) * y ^ 2) *
                  (a + b * (u_seq j + (1 - u_seq j) * y ^ 2)))) / √(1 - y ^ 2)
              ≤ 2 * (1 / √(-a * chi)) / √(1 - y ^ 2) :=
                div_le_div_of_nonneg_right (by linarith only [hw_le]) (Real.sqrt_nonneg _)
            _ = (2 / √(-a * chi)) * (1 / √((y - (-1)) * (1 - y))) := by
                rw [hfac_y]; ring
      · simp only [norm_zero]; positivity)
    (by
      have hae_mem : ∀ᵐ (y : ℝ) ∂(volume.restrict (uIoc 0 1)), y ∈ uIoc 0 1 :=
        ae_restrict_mem measurableSet_uIoc
      have hne_pt : ∀ᵐ (y : ℝ) ∂(volume.restrict (uIoc 0 1)), y ≠ y₀ :=
        (Set.countable_singleton _).ae_notMem _
      filter_upwards [hae_mem, hne_pt] with y hy_mem hy
      rw [uIoc_of_le zero_le_one] at hy_mem
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hev_gt : ∀ᶠ j in atTop, ¬ (y_seq j ≤ y) :=
          (hy_tendsto.eventually (eventually_gt_nhds hlt)).mono fun _ h ↦ not_le.2 h
        refine ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_).trans ?_
        · filter_upwards [hev_gt] with j hj
          simp only [hj, ↓reduceIte]
        · simp only [not_le.2 hlt, ↓reduceIte, le_rfl]
      · have hev_le : ∀ᶠ j in atTop, y_seq j ≤ y :=
          (hy_tendsto.eventually (eventually_lt_nhds hgt)).mono fun _ h ↦ h.le
        have hlim_term : Tendsto
            (fun j ↦ 2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2))
            atTop (𝓝 (2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2))) := by
          by_cases hy1 : y = 1
          · rw [hy1]
            simp only [one_pow, mul_one, add_sub_cancel, sub_self, Real.sqrt_zero, div_zero,
              tendsto_const_nhds]
          · have hy_lt1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy1
            have hcont_t : ContinuousAt
                (fun c ↦ 2 * diagWeight a b (-c / b + (1 - (-c / b)) * y ^ 2) / √(1 - y ^ 2))
                c₀ := by
              have hfn : (fun c ↦
                  2 * diagWeight a b (-c / b + (1 - (-c / b)) * y ^ 2) / √(1 - y ^ 2)) =
                  fun c ↦ 2 * ((1 - b * (-c / b + (1 - (-c / b)) * y ^ 2)) /
                    √(b * (-c / b + (1 - (-c / b)) * y ^ 2) *
                      (a + b * (-c / b + (1 - (-c / b)) * y ^ 2)))) / √(1 - y ^ 2) :=
                funext fun c ↦ by rw [diagWeight_def]
              rw [hfn]
              have hxc_cont : Continuous (fun c : ℝ ↦ -c / b + (1 - (-c / b)) * y ^ 2) :=
                (continuous_id.neg.div_const b).add
                  ((continuous_const.sub (continuous_id.neg.div_const b)).mul continuous_const)
              have hnum_c : Continuous (fun c : ℝ ↦
                  1 - b * (-c / b + (1 - (-c / b)) * y ^ 2)) :=
                continuous_const.sub (continuous_const.mul hxc_cont)
              have hden_c : Continuous (fun c : ℝ ↦
                  √(b * (-c / b + (1 - (-c / b)) * y ^ 2) *
                    (a + b * (-c / b + (1 - (-c / b)) * y ^ 2)))) :=
                ((continuous_const.mul hxc_cont).mul
                  (continuous_const.add (continuous_const.mul hxc_cont))).sqrt
              refine ContinuousAt.div (ContinuousAt.mul continuousAt_const
                (hnum_c.continuousAt.div hden_c.continuousAt ?_))
                continuousAt_const ?_
              · have hu0_pos : 0 < -c₀ / b := div_pos (neg_pos.2 (hchi_gt.trans hchi_lt)) hb0
                have hx0_pos : 0 < -c₀ / b + (1 - (-c₀ / b)) * y ^ 2 := by
                  have : -c₀ / b < 1 := hu₀_eq ▸ hu₀_lt1
                  nlinarith only [hu0_pos, this, sq_nonneg y]
                exact (Real.sqrt_pos.2 (by positivity)).ne'
              · exact (Real.sqrt_pos.2 (by nlinarith only [hy_mem.1, hy_lt1])).ne'
            rw [hu₀_eq]
            have hlim_c := hcont_t.tendsto.comp hc_tendsto
            refine hlim_c.congr fun j ↦ ?_
            dsimp only [Function.comp_apply]
            rw [hu_eq j]
        refine (hlim_term.congr' ?_).trans ?_
        · filter_upwards [hev_le] with j hj
          split_ifs; rfl
        · split_ifs with hle_0
          · rfl
          · exact absurd hgt.le hle_0)
  rw [uIoc_of_le zero_le_one] at hlim_bochner
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hlim_bochner

private lemma tendsto_incompleteEllipticF_of_neg {a b clo chi c₀ ε₀ : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hclo_gt : -b < clo) (hclo_lt : clo < c₀) (hchi_gt : c₀ < chi) (hchi_lt : chi < 0)
    {c_seq ε_seq : ℕ → ℝ}
    (hc_mem : ∀ j, c_seq j ∈ Ioo clo chi)
    (hε_mem : ∀ j, ε_seq j ∈ Icc (oscTurningAngle b (c_seq j)) (π - oscTurningAngle b (c_seq j)))
    (hε₀_mem : ε₀ ∈ Icc (oscTurningAngle b c₀) (π - oscTurningAngle b c₀))
    (hc_tendsto : Tendsto c_seq atTop (𝓝 c₀))
    (hε_tendsto : Tendsto ε_seq atTop (𝓝 ε₀)) :
    Tendsto (fun j ↦ incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2)) atTop
      (𝓝 (incompleteEllipticF a b c₀ (sin ε₀ ^ 2))) := by
  have hsin_ge : ∀ c ε, -b < c → c < 0 →
      ε ∈ Icc (oscTurningAngle b c) (π - oscTurningAngle b c) → -c / b ≤ sin ε ^ 2 := by
    intro c ε hcl hch hε
    obtain ⟨hε1, hε2⟩ := hε
    have hturn := oscTurningAngle_mem_Ioo hb0 hcl hch
    rcases le_total ε (π / 2) with hle | hge
    · have hs := sin_sq_strictMonoOn_Icc.monotoneOn
        ⟨hturn.1.le, hturn.2.le⟩ ⟨hturn.1.le.trans hε1, hle⟩ hε1
      rwa [sin_sq_oscTurningAngle hb0 hcl hch] at hs
    · have hpi_sub_ge : oscTurningAngle b c ≤ π - ε := by linarith only [hε2]
      have hpi_sub_le : π - ε ≤ π / 2 := by linarith only [hge]
      have hs := sin_sq_strictMonoOn_Icc.monotoneOn
        ⟨hturn.1.le, hturn.2.le⟩ ⟨hturn.1.le.trans hpi_sub_ge, hpi_sub_le⟩ hpi_sub_ge
      rw [sin_pi_sub, sin_sq_oscTurningAngle hb0 hcl hch] at hs
      exact hs
  let u_seq : ℕ → ℝ := fun j ↦ -c_seq j / b
  let u₀ : ℝ := -c₀ / b
  let y_seq : ℕ → ℝ := fun j ↦ √((sin (ε_seq j) ^ 2 - u_seq j) / (1 - u_seq j))
  let y₀ : ℝ := √((sin ε₀ ^ 2 - u₀) / (1 - u₀))
  have hu_lt1 : ∀ j, u_seq j < 1 := fun j ↦
    (div_lt_one hb0).2 (neg_lt.2 (hclo_gt.trans (hc_mem j).1))
  have hu₀_lt1 : u₀ < 1 := (div_lt_one hb0).2 (neg_lt.2 (hclo_gt.trans hclo_lt))
  have hy_tendsto : Tendsto y_seq atTop (𝓝 y₀) := by
    have hnum_lim : Tendsto (fun j ↦ sin (ε_seq j) ^ 2 - u_seq j) atTop (𝓝 (sin ε₀ ^ 2 - u₀)) :=
      (((Real.continuous_sin.tendsto ε₀).comp hε_tendsto).pow 2).sub
        (hc_tendsto.neg.div_const b)
    have hden_lim : Tendsto (fun j ↦ 1 - u_seq j) atTop (𝓝 (1 - u₀)) :=
      tendsto_const_nhds.sub (hc_tendsto.neg.div_const b)
    have hden_ne : 1 - u₀ ≠ 0 := sub_ne_zero.2 (ne_of_gt hu₀_lt1)
    exact (hnum_lim.div hden_lim hden_ne).sqrt
  have hlim_seq := tendsto_desing_integral_of_neg ha hb0 hb1 hchi_gt hchi_lt
    (fun j ↦ (hc_mem j).2) (fun _ ↦ rfl) rfl hu_lt1 hu₀_lt1 hc_tendsto hy_tendsto
  have heq_j : ∀ j : ℕ, (∫ y in (0 : ℝ)..1,
        if y_seq j ≤ y then
          2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0) =
        incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2) := by
    intro j
    have hcj_lo : -b < c_seq j := hclo_gt.trans (hc_mem j).1
    have hcj_hi : c_seq j < 0 := (hc_mem j).2.trans hchi_lt
    have hvj_lo : u_seq j ≤ sin (ε_seq j) ^ 2 :=
      hsin_ge (c_seq j) (ε_seq j) hcj_lo hcj_hi (hε_mem j)
    have hyj_nn : 0 ≤ y_seq j := Real.sqrt_nonneg _
    have hyj_le1 : y_seq j ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (sub_pos.2 (hu_lt1 j))).2
        (by linarith only [sin_sq_le_one (ε_seq j)]))
    have hiff : ∀ᵐ y ∂volume, y ∈ uIoc 0 1 →
        (if y_seq j ≤ y then
          2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0) =
          Set.indicator (Set.Ioi (y_seq j))
            (fun y ↦ 2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2)) y := by
      filter_upwards [(Set.countable_singleton (y_seq j)).ae_notMem volume] with y hy _
      by_cases hlt : y_seq j < y
      · simp [Set.indicator, Set.mem_Ioi, hlt, hlt.le]
      · have hnotle : ¬ (y_seq j ≤ y) :=
          fun hle ↦ hy (Set.mem_singleton_of_eq (le_antisymm hle (not_lt.1 hlt)).symm)
        simp [Set.indicator, Set.mem_Ioi, hlt, hnotle]
    have hinter : Set.Ioi (y_seq j) ∩ Set.Ioc 0 1 = Set.Ioc (y_seq j) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hyj_nn.trans_lt h1, h2⟩⟩
    rw [intervalIntegral.integral_congr_ae hiff,
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      hinter,
      ← intervalIntegral.integral_of_le hyj_le1,
      ← incompleteEllipticF_eq_desing_of_neg ha hb0 hcj_lo hcj_hi hvj_lo (sin_sq_le_one _)]
  have heq_0 : (∫ y in (0 : ℝ)..1,
        if y₀ ≤ y then
          2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2) else 0) =
        incompleteEllipticF a b c₀ (sin ε₀ ^ 2) := by
    have hc₀_lo : -b < c₀ := hclo_gt.trans hclo_lt
    have hc₀_hi : c₀ < 0 := hchi_gt.trans hchi_lt
    have hv₀_lo : u₀ ≤ sin ε₀ ^ 2 := hsin_ge c₀ ε₀ hc₀_lo hc₀_hi hε₀_mem
    have hy₀_nn : 0 ≤ y₀ := Real.sqrt_nonneg _
    have hy₀_le1 : y₀ ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one (sub_pos.2 hu₀_lt1)).2
        (by linarith only [sin_sq_le_one ε₀]))
    have hiff : ∀ᵐ y ∂volume, y ∈ uIoc 0 1 →
        (if y₀ ≤ y then
          2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2) else 0) =
          Set.indicator (Set.Ioi y₀)
            (fun y ↦ 2 * diagWeight a b (u₀ + (1 - u₀) * y ^ 2) / √(1 - y ^ 2)) y := by
      filter_upwards [(Set.countable_singleton y₀).ae_notMem volume] with y hy _
      by_cases hlt : y₀ < y
      · simp [Set.indicator, Set.mem_Ioi, hlt, hlt.le]
      · have hnotle : ¬ (y₀ ≤ y) :=
          fun hle ↦ hy (Set.mem_singleton_of_eq (le_antisymm hle (not_lt.1 hlt)).symm)
        simp [Set.indicator, Set.mem_Ioi, hlt, hnotle]
    have hinter : Set.Ioi y₀ ∩ Set.Ioc 0 1 = Set.Ioc y₀ 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy₀_nn.trans_lt h1, h2⟩⟩
    rw [intervalIntegral.integral_congr_ae hiff,
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      hinter,
      ← intervalIntegral.integral_of_le hy₀_le1,
      ← incompleteEllipticF_eq_desing_of_neg ha hb0 hc₀_lo hc₀_hi hv₀_lo (sin_sq_le_one _)]
  have hfun_eq : (fun j ↦ ∫ y in (0 : ℝ)..1,
        if y_seq j ≤ y then
          2 * diagWeight a b (u_seq j + (1 - u_seq j) * y ^ 2) / √(1 - y ^ 2) else 0) =
      fun j ↦ incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2) :=
    funext heq_j
  rw [hfun_eq, heq_0] at hlim_seq
  exact hlim_seq

private lemma tendsto_two_mul_halfTreIntegral_of_neg {a b clo chi c₀ ε₀ : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hclo_gt : -b < clo) (hclo_lt : clo < c₀) (hchi_gt : c₀ < chi) (hchi_lt : chi < 0)
    {c_seq ε_seq : ℕ → ℝ}
    (hc_mem : ∀ j, c_seq j ∈ Ioo clo chi)
    (hε_mem : ∀ j, ε_seq j ∈ Icc (oscTurningAngle b (c_seq j)) (π - oscTurningAngle b (c_seq j)))
    (hε₀_mem : ε₀ ∈ Icc (oscTurningAngle b c₀) (π - oscTurningAngle b c₀))
    (hc_tendsto : Tendsto c_seq atTop (𝓝 c₀))
    (hε_tendsto : Tendsto ε_seq atTop (𝓝 ε₀)) :
    Tendsto (fun j ↦ 2 * halfTreIntegral a b (c_seq j) (ε_seq j)) atTop
      (𝓝 (2 * halfTreIntegral a b c₀ ε₀)) := by
  have hF_lim := tendsto_incompleteEllipticF_of_neg ha hb0 hb1 hclo_gt hclo_lt hchi_gt hchi_lt
    hc_mem hε_mem hε₀_mem hc_tendsto hε_tendsto
  have hturn₀ := oscTurningAngle_mem_Ioo hb0 (hclo_gt.trans hclo_lt) (hchi_gt.trans hchi_lt)
  rcases lt_trichotomy ε₀ (π / 2) with hlt | rfl | hgt
  · have hev_le : ∀ᶠ j in atTop,
        2 * halfTreIntegral a b (c_seq j) (ε_seq j) =
          incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2) := by
      filter_upwards [hε_tendsto.eventually (eventually_lt_nhds hlt)] with j hj
      have hturn_j := oscTurningAngle_mem_Ioo hb0
        (hclo_gt.trans (hc_mem j).1) ((hc_mem j).2.trans hchi_lt)
      exact two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (c_seq j)
        (hturn_j.1.le.trans (hε_mem j).1) hj.le
    rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c₀
      (hturn₀.1.le.trans hε₀_mem.1) hlt.le]
    exact hF_lim.congr' (hev_le.mono fun _ h ↦ h.symm)
  · have hhalf₀ : 2 * halfTreIntegral a b c₀ (π / 2) = 0 := by
      rw [halfTreIntegral_def, sub_self, intervalIntegral.integral_same, mul_zero]
    have hF₀ : incompleteEllipticF a b c₀ (sin (π / 2) ^ 2) = 0 := by
      rw [Real.sin_pi_div_two, one_pow, incompleteEllipticF_def,
        intervalIntegral.integral_same, mul_zero]
    rw [hhalf₀, tendsto_zero_iff_norm_tendsto_zero]
    rw [hF₀, tendsto_zero_iff_norm_tendsto_zero] at hF_lim
    refine hF_lim.congr fun j ↦ ?_
    have hturn_j := oscTurningAngle_mem_Ioo hb0
      (hclo_gt.trans (hc_mem j).1) ((hc_mem j).2.trans hchi_lt)
    obtain ⟨hεj1, hεj2⟩ := hε_mem j
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (ε_seq j) (π / 2) with hle | hge
    · rw [two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (c_seq j)
        (hturn_j.1.le.trans hεj1) hle]
    · have hsymm : halfTreIntegral a b (c_seq j) (ε_seq j) =
          -halfTreIntegral a b (c_seq j) (π - ε_seq j) := by
        have := halfTreIntegral_pi_sub a b (c_seq j) (ε_seq j)
        linarith only [this]
      have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (c_seq j)
        (sub_nonneg.2 (hεj2.trans (sub_le_self π hturn_j.1.le))) (by linarith only [hge])
      rw [sin_pi_sub] at h2
      rw [show 2 * halfTreIntegral a b (c_seq j) (ε_seq j) =
          -incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2) by linarith only [hsymm, h2],
        abs_neg]
  · have hev_ge : ∀ᶠ j in atTop,
        2 * halfTreIntegral a b (c_seq j) (ε_seq j) =
          -incompleteEllipticF a b (c_seq j) (sin (ε_seq j) ^ 2) := by
      filter_upwards [hε_tendsto.eventually (eventually_gt_nhds hgt)] with j hj
      have hturn_j := oscTurningAngle_mem_Ioo hb0
        (hclo_gt.trans (hc_mem j).1) ((hc_mem j).2.trans hchi_lt)
      obtain ⟨_, hεj2⟩ := hε_mem j
      have hsymm : halfTreIntegral a b (c_seq j) (ε_seq j) =
          -halfTreIntegral a b (c_seq j) (π - ε_seq j) := by
        have := halfTreIntegral_pi_sub a b (c_seq j) (ε_seq j)
        linarith only [this]
      have h2 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 (c_seq j)
        (sub_nonneg.2 (hεj2.trans (sub_le_self π hturn_j.1.le))) (by linarith only [hj])
      rw [sin_pi_sub] at h2
      linarith only [hsymm, h2]
    obtain ⟨_, hε₀2⟩ := hε₀_mem
    have hsymm₀ : halfTreIntegral a b c₀ ε₀ = -halfTreIntegral a b c₀ (π - ε₀) := by
      have := halfTreIntegral_pi_sub a b c₀ ε₀
      linarith only [this]
    have h2₀ := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 c₀
      (sub_nonneg.2 (hε₀2.trans (sub_le_self π hturn₀.1.le))) (by linarith only [hgt])
    rw [sin_pi_sub] at h2₀
    rw [show 2 * halfTreIntegral a b c₀ ε₀ = -incompleteEllipticF a b c₀ (sin ε₀ ^ 2) by
      linarith only [hsymm₀, h2₀]]
    exact hF_lim.neg.congr' (hev_ge.mono fun _ h ↦ h.symm)

/-- Continuity of the twist defect $c \mapsto \varepsilon(c)$ on $(-b, 0]$. -/
theorem continuousOn_treDefect_Ioc {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousOn (treDefect a b) (Ioc (-b) 0) := by
  intro c₀ hc₀
  rw [Metric.continuousWithinAt_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ0, hseq⟩ := hnot
  choose u hu_mem hu_dist hδ_le using fun n : ℕ ↦
    hseq (1 / ((n : ℝ) + 1)) (by positivity)
  have hu_tendsto : Tendsto u atTop (𝓝 c₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have htre_u : ∀ n : ℕ, treDefect a b (u n) ∈ Icc (0 : ℝ) π := fun n ↦
    inTreCurve_mem_Icc hb0 (inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
      (Ioc_subset_treDomain ha hb0 hb1 (hu_mem n)))
  obtain ⟨ε_lim, hε_lim_mem, φ, hφ_mono, hε_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq htre_u
  have huφ_tendsto : Tendsto (u ∘ φ) atTop (𝓝 c₀) :=
    hu_tendsto.comp hφ_mono.tendsto_atTop
  have hlim_tre : inTreCurve a b c₀ ε_lim := by
    rcases lt_or_eq_of_le hc₀.2 with hc₀_neg | rfl
    · obtain ⟨clo, hclo_gt, hclo_lt⟩ := exists_between hc₀.1
      obtain ⟨chi, hchi_gt, hchi_lt⟩ := exists_between hc₀_neg
      have hev_mem := huφ_tendsto.eventually (Ioo_mem_nhds hclo_lt hchi_gt)
      rw [Filter.eventually_atTop] at hev_mem
      obtain ⟨N₀, hN₀⟩ := hev_mem
      have hF_clo := incompleteEllipticF_osc_pos ha hb0 hb1 hclo_gt (hclo_lt.trans hc₀_neg)
      set Fmin := incompleteEllipticF a b clo (-clo / b)
      have hmono_F := strictMonoOn_oscOrbitPeriod ha hb0 hb1
      have hF_ge : ∀ m ≥ N₀, Fmin ≤ incompleteEllipticF a b (u (φ m)) (-(u (φ m)) / b) := by
        intro m hm
        have hm_mem := hN₀ m hm
        have hlt := hmono_F ⟨hclo_gt, hclo_lt.trans hc₀_neg⟩
          ⟨hclo_gt.trans hm_mem.1, hm_mem.2.trans hchi_lt⟩ hm_mem.1
        rw [oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1 hclo_gt
            (hclo_lt.trans hc₀_neg),
          oscOrbitPeriod_eq_two_mul_incompleteEllipticF ha hb0 hb1
            (hclo_gt.trans hm_mem.1) (hm_mem.2.trans hchi_lt)] at hlt
        dsimp only [Function.comp_apply] at hlt
        linarith
      have hex_branch : ∀ m ≥ N₀, ∃ k : ℕ,
          treBranchCondition a b k (u (φ m)) ∧
          treTrajectoryTime a b k (u (φ m)) (treDefect a b (u (φ m))) = 2 * π := by
        intro m hm
        have hm_mem := hN₀ m hm
        have htre := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
          (Ioc_subset_treDomain ha hb0 hb1 (hu_mem (φ m)))
        obtain ⟨_, _, k, hbr, htime⟩ :=
          (inTreCurve_of_neg (hm_mem.2.trans hchi_lt)).1 htre
        exact ⟨k, hbr, htime⟩
      choose br_seq hbr_seq htime_seq using fun m : ℕ ↦ hex_branch (m + N₀) (by omega)
      have hbr_bdd : ∀ m : ℕ, (2 * ((br_seq m : ℕ) : ℝ) - 1) * Fmin ≤ 2 * π := by
        intro m
        have hF_le := hF_ge (m + N₀) (by omega)
        have hbr := hbr_seq m
        rcases eq_or_ne (br_seq m) 0 with h0 | hne
        · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul]
          linarith [Real.pi_pos]
        · obtain ⟨hlo, _⟩ := (treBranchCondition_of_ne_zero hne).1 hbr
          have hpos_coef : 0 ≤ 2 * ((br_seq m : ℕ) : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (br_seq m : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hne)
            linarith
          exact (mul_le_mul_of_nonneg_left hF_le hpos_coef).trans hlo
      have hfin : (Set.range br_seq).Finite := by
        refine (Set.finite_Iic (Nat.ceil ((2 * π / Fmin + 1) / 2))).subset ?_
        rintro _ ⟨m, rfl⟩
        rw [Set.mem_Iic]
        have h1 := hbr_bdd m
        rw [← le_div_iff₀ hF_clo] at h1
        exact Nat.cast_le.1 ((by linarith : (br_seq m : ℝ) ≤ (2 * π / Fmin + 1) / 2).trans
          (Nat.le_ceil _))
      obtain ⟨⟨k₀, _⟩, hk₀_inf⟩ :=
        hfin.exists_infinite_fiber (fun m ↦ ⟨br_seq m, Set.mem_range_self m⟩)
      let emb := @Infinite.natEmbedding _ hk₀_inf
      set ψ : ℕ → ℕ := fun j ↦ (emb j).1
      have hψ_inj : Function.Injective ψ :=
        fun i j h ↦ emb.injective (Subtype.ext h)
      have hψ_eq : ∀ j : ℕ, br_seq (ψ j) = k₀ :=
        fun j ↦ congrArg Subtype.val (emb j).2
      have hψ_shift_tendsto : Tendsto (fun j ↦ ψ j + N₀) atTop atTop :=
        tendsto_atTop_atTop.2 fun B ↦ by
          have hfin_pre : {i : ℕ | ψ i < B}.Finite :=
            (Set.finite_Iio B).preimage hψ_inj.injOn
          obtain ⟨M, hM⟩ := hfin_pre.bddAbove
          refine ⟨M + 1, fun j hj ↦ ?_⟩
          by_contra hlt
          have hle : j ≤ M := hM (by change ψ j < B; omega)
          omega
      have huψ_tendsto : Tendsto (fun j ↦ u (φ (ψ j + N₀))) atTop (𝓝 c₀) :=
        huφ_tendsto.comp hψ_shift_tendsto
      have hεψ_tendsto : Tendsto (fun j ↦ treDefect a b (u (φ (ψ j + N₀)))) atTop (𝓝 ε_lim) :=
        hε_tendsto.comp hψ_shift_tendsto
      have hF_cont : ContinuousAt (fun c ↦ incompleteEllipticF a b c (-c / b)) c₀ := by
        have hcont_d := (continuousOn_diagEllipticF ha hb0 hb1).continuousAt
          (Ioc_mem_nhds (div_pos (neg_pos.2 hc₀_neg) hb0)
            ((div_lt_one hb0).2 (by linarith only [hc₀.1])))
        have hdiv_cont : ContinuousAt (fun c : ℝ ↦ -c / b) c₀ :=
          (continuous_id.neg.div_const b).continuousAt
        refine (ContinuousAt.comp (g := diagEllipticF a b) (f := fun c : ℝ ↦ -c / b)
          hcont_d hdiv_cont).congr ?_
        filter_upwards [Ioo_mem_nhds hc₀.1 hc₀_neg] with c hc
        have hb_ne : b ≠ 0 := hb0.ne'
        have hmul : -b * (-c / b) = c := by field_simp
        have hne1 : -c / b ≠ 1 := by
          rw [ne_eq, div_eq_one_iff_eq hb_ne]
          linarith only [hc.1]
        dsimp only [Function.comp_apply]
        simp only [diagEllipticF_def, hne1, ↓reduceIte, hmul]
      have hturn_cont : ContinuousAt (oscTurningAngle b) c₀ :=
        Real.continuous_arcsin.continuousAt.comp ((continuous_id.neg.div_const b).sqrt.continuousAt)
      have hturn_lim := hturn_cont.tendsto.comp huψ_tendsto
      have hF_lim := hF_cont.tendsto.comp huψ_tendsto
      have hε_seq_osc : ∀ j, treDefect a b (u (φ (ψ j + N₀))) ∈
          Icc (oscTurningAngle b (u (φ (ψ j + N₀))))
            (π - oscTurningAngle b (u (φ (ψ j + N₀)))) := by
        intro j
        have htre := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
          (Ioc_subset_treDomain ha hb0 hb1 (hu_mem (φ (ψ j + N₀))))
        have hm_mem := hN₀ (ψ j + N₀) (by omega)
        exact ((inTreCurve_of_neg (hm_mem.2.trans hchi_lt)).1 htre).2.1
      have hε_lo_lim : oscTurningAngle b c₀ ≤ ε_lim :=
        le_of_tendsto_of_tendsto hturn_lim hεψ_tendsto
          (Eventually.of_forall fun j ↦ (hε_seq_osc j).1)
      have hε_hi_lim : ε_lim ≤ π - oscTurningAngle b c₀ :=
        le_of_tendsto_of_tendsto hεψ_tendsto (tendsto_const_nhds.sub hturn_lim)
          (Eventually.of_forall fun j ↦ (hε_seq_osc j).2)
      have hbr_lim : treBranchCondition a b k₀ c₀ := by
        rcases eq_or_ne k₀ 0 with rfl | hk₀_ne
        · rw [treBranchCondition_zero]
          refine ge_of_tendsto' (b := 2 * π) hF_lim fun j ↦ ?_
          have hbr := hbr_seq (ψ j)
          rw [hψ_eq j] at hbr
          exact (treBranchCondition_zero a b _).1 hbr
        · rw [treBranchCondition_of_ne_zero hk₀_ne]
          refine ⟨le_of_tendsto' (b := 2 * π)
              ((tendsto_const_nhds (x := 2 * (k₀ : ℝ) - 1)).mul hF_lim) fun j ↦ ?_,
            ge_of_tendsto (b := 2 * π)
              ((tendsto_const_nhds (x := 2 * (k₀ : ℝ) + 1)).mul hF_lim)
              (Eventually.of_forall fun j ↦ ?_)⟩
          · have hbr := hbr_seq (ψ j)
            rw [hψ_eq j] at hbr
            exact ((treBranchCondition_of_ne_zero hk₀_ne).1 hbr).1
          · have hbr := hbr_seq (ψ j)
            rw [hψ_eq j] at hbr
            exact ((treBranchCondition_of_ne_zero hk₀_ne).1 hbr).2
      have htwo_half_lim := tendsto_two_mul_halfTreIntegral_of_neg ha hb0 hb1
        hclo_gt hclo_lt hchi_gt hchi_lt
        (fun j ↦ hN₀ (ψ j + N₀) (by omega)) hε_seq_osc ⟨hε_lo_lim, hε_hi_lim⟩
        huψ_tendsto hεψ_tendsto
      have htime_lim : treTrajectoryTime a b k₀ c₀ ε_lim = 2 * π := by
        have ht_seq : Tendsto (fun j ↦ treTrajectoryTime a b k₀
              (u (φ (ψ j + N₀))) (treDefect a b (u (φ (ψ j + N₀)))))
            atTop (𝓝 (treTrajectoryTime a b k₀ c₀ ε_lim)) := by
          simp_rw [treTrajectoryTime_def]
          exact (((tendsto_const_nhds (x := 2 * (k₀ : ℝ))).mul hF_lim).add
            ((tendsto_const_nhds (x := (-1 : ℝ) ^ k₀)).mul htwo_half_lim))
        refine tendsto_nhds_unique ht_seq (Tendsto.congr (fun j ↦ ?_) tendsto_const_nhds)
        have h1 := htime_seq (ψ j)
        rw [hψ_eq j] at h1
        exact h1.symm
      exact (inTreCurve_of_neg hc₀_neg).2 ⟨⟨hc₀.1, hc₀_neg⟩, ⟨hε_lo_lim, hε_hi_lim⟩,
        k₀, hbr_lim, htime_lim⟩
    · have hosc_lim := tendsto_montgomeryPhaseOsc_nhdsLT_zero ha hb0 hb1
      have hev_neg : ∀ᶠ m in atTop, u (φ m) < 0 := by
        refine Filter.Eventually.of_forall fun m ↦ ?_
        rcases lt_or_eq_of_le (hu_mem (φ m)).2 with hlt | heq0
        · exact hlt
        · exfalso
          have h0 := hδ_le (φ m)
          rw [heq0, dist_self] at h0
          linarith
      have hev_gt_neg : ∀ᶠ m in atTop, -b < u (φ m) :=
        Filter.Eventually.of_forall fun m ↦ (hu_mem (φ m)).1
      have hev_nhdsLT : Tendsto (u ∘ φ) atTop (𝓝[<] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨huφ_tendsto, hev_neg⟩
      have hev_F : ∀ᶠ m in atTop, 2 * π <
          incompleteEllipticF a b (u (φ m)) (-(u (φ m)) / b) := by
        have h1 := (hosc_lim.comp hev_nhdsLT).eventually (eventually_gt_atTop (4 * π))
        filter_upwards [h1, hev_neg, hev_gt_neg] with m hm hneg hgt
        dsimp only [Function.comp_apply] at hm
        rw [montgomeryPhaseOsc_eq_two_mul_incompleteEllipticF ha hb0 hb1 hgt hneg] at hm
        linarith
      have hev_half : ∀ᶠ m in atTop,
          halfTreIntegral a b (u (φ m)) (treDefect a b (u (φ m))) = π ∧
            treDefect a b (u (φ m)) < π / 2 := by
        filter_upwards [hev_F, hev_neg, hev_gt_neg] with m hF hneg hgt
        have htre := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
          (Ioc_subset_treDomain ha hb0 hb1 (hu_mem (φ m)))
        obtain ⟨_, hε_mem, n, hbr, htime⟩ := (inTreCurve_of_neg hneg).1 htre
        have hn0 : n = 0 := by
          by_contra hne
          obtain ⟨hlo, _⟩ := (treBranchCondition_of_ne_zero hne).1 hbr
          have hpos : 1 ≤ (n : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hne)
          nlinarith
        subst hn0
        rw [treTrajectoryTime_zero] at htime
        have hhalf_eq : halfTreIntegral a b (u (φ m)) (treDefect a b (u (φ m))) = π := by linarith
        have hlt_pi2 : treDefect a b (u (φ m)) < π / 2 := by
          by_contra hge
          push Not at hge
          have hle_zero : halfTreIntegral a b (u (φ m)) (treDefect a b (u (φ m))) ≤ 0 := by
            rw [halfTreIntegral_def, intervalIntegral.integral_symm]
            refine neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun ψ hψ ↦ ?_)
            rw [trigIntegrand_def]
            have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
            have hab : 0 < a + b * cos ψ ^ 2 := by positivity
            have hcb : 0 ≤ u (φ m) + b * cos ψ ^ 2 := by
              have hturn := oscTurningAngle_mem_Ioo hb0 hgt hneg
              have hcos_ge : cos (π / 2 - oscTurningAngle b (u (φ m))) ^ 2 ≤ cos ψ ^ 2 := by
                rw [← Real.cos_neg ψ]
                have hc1 : cos (π / 2 - oscTurningAngle b (u (φ m))) ≤ cos (-ψ) :=
                  Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.2])
                    (by linarith [hturn.1, Real.pi_pos]) (by linarith [hψ.1, hε_mem.2])
                have hc0 : 0 ≤ cos (π / 2 - oscTurningAngle b (u (φ m))) :=
                  cos_nonneg_of_mem_Icc ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                nlinarith
              rw [cos_sq_oscTurningAngle_sub hb0 hgt hneg] at hcos_ge
              have hb_ne : b ≠ 0 := hb0.ne'
              have hmul : b * (-u (φ m) / b) = -u (φ m) := by field_simp
              nlinarith
            positivity
          linarith [Real.pi_pos]
        exact ⟨hhalf_eq, hlt_pi2⟩
      have hε_lim_le : ε_lim ≤ π / 2 :=
        le_of_tendsto hε_tendsto (hev_half.mono fun _ hm ↦ hm.2.le)
      have hε_lim_pos : 0 < ε_lim := by
        refine lt_of_le_of_ne hε_lim_mem.1 ?_
        intro heq0
        have hlim0 := tendsto_incompleteEllipticF_zero_nhdsGT_zero ha hb0 hb1
        have hev_u :=
          (hlim0.eventually (eventually_gt_atTop (4 * π))).and (Ioo_mem_nhdsGT zero_lt_one)
        obtain ⟨u₀, hgt_u0, hu₀⟩ := hev_u.exists
        set δ₀ := arcsin √u₀
        have hδ₀ : δ₀ ∈ Ioo 0 (π / 2) :=
          ⟨arcsin_pos.2 (Real.sqrt_pos.2 hu₀.1),
            arcsin_lt_pi_div_two.2 ((Real.sqrt_lt' (by norm_num)).2 (by simpa using hu₀.2))⟩
        have hhalf_δ₀ : 2 * π < halfTreIntegral a b 0 δ₀ := by
          have h1 := two_mul_halfTreIntegral_eq_incompleteEllipticF ha hb0 0 hδ₀.1.le hδ₀.2.le
          have hsin : sin δ₀ ^ 2 = u₀ := by
            unfold δ₀
            rw [sin_arcsin (by linarith [Real.sqrt_nonneg u₀]) (Real.sqrt_le_one.2 hu₀.2.le),
              Real.sq_sqrt hu₀.1.le]
          rw [hsin] at h1
          linarith
        have hev_lt_δ₀ : ∀ᶠ m in atTop, treDefect a b (u (φ m)) < δ₀ :=
          hε_tendsto.eventually (eventually_lt_nhds (heq0 ▸ hδ₀.1))
        obtain ⟨m, ⟨hhalf_m, _⟩, hneg, hgt, hlt⟩ :=
          (hev_half.and (hev_neg.and (hev_gt_neg.and hev_lt_δ₀))).exists
        have hle_m : halfTreIntegral a b 0 δ₀ ≤
            halfTreIntegral a b (u (φ m)) (treDefect a b (u (φ m))) := by
          have hturn := oscTurningAngle_mem_Ioo hb0 hgt hneg
          have hint_m := intervalIntegrable_trigIntegrand_osc ha hb0 hb1 hgt hneg
          have htre_m := inTreCurve_treDefect_of_mem_treDomain ha hb0 hb1
            (Ioc_subset_treDomain ha hb0 hb1 (hu_mem (φ m)))
          have hturn_le : oscTurningAngle b (u (φ m)) ≤ treDefect a b (u (φ m)) :=
            ((inTreCurve_of_neg hneg).1 htre_m).2.1.1
          have hsub_δ : π / 2 - δ₀ ≤ π / 2 - treDefect a b (u (φ m)) := by linarith
          have hint_δ0 : IntervalIntegrable (trigIntegrand a b 0) volume 0 (π / 2 - δ₀) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [hδ₀.2]) ?_
            have hfn : trigIntegrand a b 0 = fun ψ ↦
                (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (0 + b * cos ψ ^ 2)) :=
              funext fun ψ ↦ trigIntegrand_def a b 0 ψ
            rw [hfn]
            refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun ψ hψ ↦ ?_
            have hab : 0 < a + b * cos ψ ^ 2 := by positivity
            have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo
              ⟨by linarith [hψ.1, hδ₀.2, Real.pi_pos], by linarith [hψ.2, hδ₀.1]⟩
            have hcb : 0 < 0 + b * cos ψ ^ 2 := by positivity
            exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
          have hint_m_δ : IntervalIntegrable (trigIntegrand a b (u (φ m))) volume
              0 (π / 2 - δ₀) :=
            hint_m.mono_set (by
              rw [uIcc_of_le (by linarith [hδ₀.2]), uIcc_of_le (by linarith [hturn.2])]
              exact Icc_subset_Icc_right (by linarith))
          have hint_m_rem : IntervalIntegrable (trigIntegrand a b (u (φ m))) volume
              (π / 2 - δ₀) (π / 2 - treDefect a b (u (φ m))) :=
            hint_m.mono_set (by
              rw [uIcc_of_le hsub_δ, uIcc_of_le (by linarith [hturn.2])]
              exact Icc_subset_Icc (by linarith [hδ₀.2]) (by linarith [hturn_le]))
          have hsp := intervalIntegral.integral_add_adjacent_intervals hint_m_δ hint_m_rem
          have hnn_rem : 0 ≤ ∫ ψ in (π / 2 - δ₀)..(π / 2 - treDefect a b (u (φ m))),
              trigIntegrand a b (u (φ m)) ψ := by
            refine intervalIntegral.integral_nonneg hsub_δ fun ψ hψ ↦ ?_
            rw [trigIntegrand_def]
            have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
            have hab : 0 < a + b * cos ψ ^ 2 := by positivity
            have hcb : 0 ≤ u (φ m) + b * cos ψ ^ 2 := by
              have hcos_ge : cos (π / 2 - oscTurningAngle b (u (φ m))) ^ 2 ≤ cos ψ ^ 2 := by
                have hc1 : cos (π / 2 - oscTurningAngle b (u (φ m))) ≤ cos ψ :=
                  Real.cos_le_cos_of_nonneg_of_le_pi
                    (by linarith [hψ.1, hδ₀.2])
                    (by linarith [hψ.2, hturn_le, hturn.1, Real.pi_pos])
                    (by linarith [hψ.2, hturn_le])
                have hc_turn : 0 ≤ cos (π / 2 - oscTurningAngle b (u (φ m))) :=
                  cos_nonneg_of_mem_Icc
                    ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                exact pow_le_pow_left₀ hc_turn hc1 2
              rw [cos_sq_oscTurningAngle_sub hb0 hgt hneg] at hcos_ge
              have hb_ne : b ≠ 0 := hb0.ne'
              have hmul : b * (-u (φ m) / b) = -u (φ m) := by field_simp
              have hmul_le := mul_le_mul_of_nonneg_left hcos_ge hb0.le
              rw [hmul] at hmul_le
              linarith only [hmul_le]
            positivity
          have hmono_δ : ∫ ψ in (0 : ℝ)..(π / 2 - δ₀), trigIntegrand a b 0 ψ ≤
              ∫ ψ in (0 : ℝ)..(π / 2 - δ₀), trigIntegrand a b (u (φ m)) ψ := by
            refine intervalIntegral.integral_mono_on (by linarith [hδ₀.2]) hint_δ0 hint_m_δ
              fun ψ hψ ↦ ?_
            rw [trigIntegrand_def, trigIntegrand_def]
            have hnum : 0 ≤ 1 - b * cos ψ ^ 2 := by nlinarith [cos_sq_le_one ψ]
            have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo
              ⟨by linarith [hψ.1, hδ₀.2, Real.pi_pos], by linarith [hψ.2, hδ₀.1]⟩
            have hcb_m : 0 < u (φ m) + b * cos ψ ^ 2 := by
              have hcos_gt : cos (π / 2 - oscTurningAngle b (u (φ m))) ^ 2 < cos ψ ^ 2 := by
                have hc1 : cos (π / 2 - oscTurningAngle b (u (φ m))) < cos ψ :=
                  Real.cos_lt_cos_of_nonneg_of_le_pi hψ.1
                    (by linarith [hturn.1, Real.pi_pos])
                    (by linarith [hψ.2, hlt, hturn_le])
                have hc_turn : 0 ≤ cos (π / 2 - oscTurningAngle b (u (φ m))) :=
                  cos_nonneg_of_mem_Icc
                    ⟨by linarith [hturn.2, Real.pi_pos], by linarith [hturn.1]⟩
                exact pow_lt_pow_left₀ hc1 hc_turn (by decide)
              rw [cos_sq_oscTurningAngle_sub hb0 hgt hneg] at hcos_gt
              have hb_ne : b ≠ 0 := hb0.ne'
              have hmul : b * (-u (φ m) / b) = -u (φ m) := by field_simp
              have hmul_lt := mul_lt_mul_of_pos_left hcos_gt hb0
              rw [hmul] at hmul_lt
              linarith only [hmul_lt]
            have hden_m : 0 < √((a + b * cos ψ ^ 2) * (u (φ m) + b * cos ψ ^ 2)) := by positivity
            refine div_le_div_of_nonneg_left hnum hden_m (Real.sqrt_le_sqrt ?_)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          rw [halfTreIntegral_def, halfTreIntegral_def]
          linarith
        linarith [Real.pi_pos]
      set L := π / 2 - ε_lim / 2
      have hL_pos : 0 < L := by unfold L; linarith
      have hL_lt : L < π / 2 := by unfold L; linarith
      have hcos_L : 0 < cos L := cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], hL_lt⟩
      set η₀ := (b * cos L ^ 2) / 2
      have hη₀ : 0 < η₀ := by unfold η₀; positivity
      have hev_all : ∀ᶠ m in atTop,
          -η₀ < u (φ m) ∧ u (φ m) < 0 ∧
          ε_lim / 2 < treDefect a b (u (φ m)) ∧ treDefect a b (u (φ m)) < π / 2 := by
        refine (huφ_tendsto.eventually (eventually_gt_nhds (by linarith))).and
          (hev_neg.and ((hε_tendsto.eventually (eventually_gt_nhds (by linarith))).and
            (hev_half.mono fun _ hm ↦ hm.2)))
      rw [Filter.eventually_atTop] at hev_all
      obtain ⟨M₀, hM₀⟩ := hev_all
      have hdom_seq0 : IntervalIntegrable (fun _ : ℝ ↦ 1 / √(a * η₀)) volume 0 L :=
        intervalIntegrable_const
      have hlim_bochner := MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (uIoc 0 L))
        (F := fun (m : ℕ) (ψ' : ℝ) ↦
          if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
            trigIntegrand a b (u (φ (m + M₀))) ψ' else 0)
        (f := fun ψ' ↦ if ψ' ≤ π / 2 - ε_lim then trigIntegrand a b 0 ψ' else 0)
        (fun _ ↦ 1 / √(a * η₀))
        (fun m ↦ by
          refine Measurable.aestronglyMeasurable ?_
          have hfn : (fun ψ' ↦ if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
              trigIntegrand a b (u (φ (m + M₀))) ψ' else 0) =
              fun ψ' ↦ if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
                (1 - b * cos ψ' ^ 2) /
                  √((a + b * cos ψ' ^ 2) * (u (φ (m + M₀)) + b * cos ψ' ^ 2)) else 0 :=
            funext fun ψ' ↦ by rw [trigIntegrand_def]
          rw [hfn]
          exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
        (by rw [uIoc_of_le hL_pos.le]; exact hdom_seq0.1)
        (fun m ↦ ae_restrict_of_forall_mem measurableSet_uIoc fun ψ' hψ' ↦ by
          rw [uIoc_of_le hL_pos.le] at hψ'
          obtain ⟨hc_lo, _, _, _⟩ := hM₀ (m + M₀) (by omega)
          split_ifs
          · rw [trigIntegrand_def, Real.norm_eq_abs]
            have hnum_nn : 0 ≤ 1 - b * cos ψ' ^ 2 := by nlinarith [cos_sq_le_one ψ']
            have hnum_le : 1 - b * cos ψ' ^ 2 ≤ 1 := by nlinarith
            have hab : 0 < a + b * cos ψ' ^ 2 := by positivity
            have hcos_ge : cos L ^ 2 ≤ cos ψ' ^ 2 := by
              have hc1 : cos L ≤ cos ψ' := Real.cos_le_cos_of_nonneg_of_le_pi hψ'.1.le
                (by linarith [hL_lt, Real.pi_pos]) hψ'.2
              exact pow_le_pow_left₀ hcos_L.le hc1 2
            have hcb : η₀ ≤ u (φ (m + M₀)) + b * cos ψ' ^ 2 := by
              unfold η₀ at hc_lo ⊢
              nlinarith
            have hcb_pos : 0 < u (φ (m + M₀)) + b * cos ψ' ^ 2 := hη₀.trans_le hcb
            have hden_pos : 0 < √((a + b * cos ψ' ^ 2) *
                (u (φ (m + M₀)) + b * cos ψ' ^ 2)) := by positivity
            rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
            calc (1 - b * cos ψ' ^ 2) / √((a + b * cos ψ' ^ 2) *
                  (u (φ (m + M₀)) + b * cos ψ' ^ 2))
                ≤ 1 / √((a + b * cos ψ' ^ 2) * (u (φ (m + M₀)) + b * cos ψ' ^ 2)) :=
                  div_le_div_of_nonneg_right hnum_le hden_pos.le
              _ ≤ 1 / √(a * η₀) := div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hb0.le (sq_nonneg (cos ψ'))]))
          · simp)
        (by
          have hae_mem : ∀ᵐ ψ' ∂(volume.restrict (uIoc 0 L)), ψ' ∈ uIoc 0 L :=
            ae_restrict_mem measurableSet_uIoc
          have hne_pt : ∀ᵐ ψ' ∂(volume.restrict (uIoc 0 L)), ψ' ≠ π / 2 - ε_lim :=
            (Set.countable_singleton _).ae_notMem _
          filter_upwards [hae_mem, hne_pt] with ψ' hψ'_mem hψ'
          rw [uIoc_of_le hL_pos.le] at hψ'_mem
          rcases lt_or_gt_of_ne hψ' with hlt | hgt
          · have hev_lt : ∀ᶠ m in atTop,
                ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) := by
              have hlim_r : Tendsto (fun m ↦ π / 2 - treDefect a b (u (φ (m + M₀))))
                  atTop (𝓝 (π / 2 - ε_lim)) :=
                tendsto_const_nhds.sub (hε_tendsto.comp (tendsto_add_atTop_nat M₀))
              exact (hlim_r.eventually (eventually_gt_nhds hlt)).mono fun _ h ↦ h.le
            have hlim_tr : Tendsto (fun m ↦ trigIntegrand a b (u (φ (m + M₀))) ψ')
                atTop (𝓝 (trigIntegrand a b 0 ψ')) := by
              have hcont_tr : ContinuousAt (fun c ↦ trigIntegrand a b c ψ') 0 := by
                have hfn : (fun c ↦ trigIntegrand a b c ψ') = fun c ↦
                    (1 - b * cos ψ' ^ 2) / √((a + b * cos ψ' ^ 2) * (c + b * cos ψ' ^ 2)) :=
                  funext fun c ↦ trigIntegrand_def a b c ψ'
                rw [hfn]
                refine ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop)) ?_
                have hab : 0 < a + b * cos ψ' ^ 2 := by positivity
                have hcos_pos : 0 < cos ψ' := cos_pos_of_mem_Ioo
                  ⟨by linarith [hψ'_mem.1, Real.pi_pos],
                    by linarith [hlt, hε_lim_pos]⟩
                have hcb : 0 < 0 + b * cos ψ' ^ 2 := by positivity
                exact (Real.sqrt_pos.2 (mul_pos hab hcb)).ne'
              exact hcont_tr.tendsto.comp (huφ_tendsto.comp (tendsto_add_atTop_nat M₀))
            refine (hlim_tr.congr' ?_).trans ?_
            · filter_upwards [hev_lt] with m hm
              split_ifs; rfl
            · split_ifs with hle_lim
              · rfl
              · exact absurd hlt.le hle_lim
          · have hev_gt : ∀ᶠ m in atTop,
                ¬ (ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀)))) := by
              have hlim_r : Tendsto (fun m ↦ π / 2 - treDefect a b (u (φ (m + M₀))))
                  atTop (𝓝 (π / 2 - ε_lim)) :=
                tendsto_const_nhds.sub (hε_tendsto.comp (tendsto_add_atTop_nat M₀))
              exact (hlim_r.eventually (eventually_lt_nhds hgt)).mono fun _ h ↦ not_le.2 h
            refine ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_).trans ?_
            · filter_upwards [hev_gt] with m hm
              simp only [hm, ↓reduceIte]
            · simp only [not_le.2 hgt, ↓reduceIte, le_rfl])
      have hlim_seq0 : Tendsto (fun m ↦ ∫ ψ' in (0 : ℝ)..L,
            if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
              trigIntegrand a b (u (φ (m + M₀))) ψ' else 0)
          atTop (𝓝 (∫ ψ' in (0 : ℝ)..L,
            if ψ' ≤ π / 2 - ε_lim then trigIntegrand a b 0 ψ' else 0)) := by
        rw [uIoc_of_le hL_pos.le] at hlim_bochner
        rw [intervalIntegral.integral_of_le hL_pos.le]
        simp_rw [intervalIntegral.integral_of_le hL_pos.le]
        exact hlim_bochner
      have heq_m0 : ∀ m : ℕ,
          (∫ ψ' in (0 : ℝ)..L,
            if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
              trigIntegrand a b (u (φ (m + M₀))) ψ' else 0) =
            halfTreIntegral a b (u (φ (m + M₀))) (treDefect a b (u (φ (m + M₀)))) := by
        intro m
        obtain ⟨_, _, hε_lo, hε_hi⟩ := hM₀ (m + M₀) (by omega)
        have hcut_lo : 0 ≤ π / 2 - treDefect a b (u (φ (m + M₀))) := by linarith
        have hcut_hi : π / 2 - treDefect a b (u (φ (m + M₀))) ≤ L := by
          unfold L; linarith
        have hite_eq : (∫ ψ' in (0 : ℝ)..L,
            if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
              trigIntegrand a b (u (φ (m + M₀))) ψ' else 0) =
            ∫ ψ' in (0 : ℝ)..(π / 2 - treDefect a b (u (φ (m + M₀)))),
              trigIntegrand a b (u (φ (m + M₀))) ψ' := by
          have hiff : ∀ ψ' ∈ uIcc 0 L,
              (if ψ' ≤ π / 2 - treDefect a b (u (φ (m + M₀))) then
                trigIntegrand a b (u (φ (m + M₀))) ψ' else 0) =
                Set.indicator (Set.Iic (π / 2 - treDefect a b (u (φ (m + M₀)))))
                  (trigIntegrand a b (u (φ (m + M₀)))) ψ' :=
            fun ψ' _ ↦ by simp [Set.indicator]
          rw [intervalIntegral.integral_congr hiff,
            intervalIntegral.integral_of_le hL_pos.le,
            MeasureTheory.integral_indicator measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            Set.Iic_inter_Ioc_of_le hcut_hi,
            ← intervalIntegral.integral_of_le hcut_lo]
        rw [hite_eq, halfTreIntegral_def]
      have heq_0 : (∫ ψ' in (0 : ℝ)..L,
            if ψ' ≤ π / 2 - ε_lim then trigIntegrand a b 0 ψ' else 0) =
            halfTreIntegral a b 0 ε_lim := by
        have hcut_lo : 0 ≤ π / 2 - ε_lim := by linarith
        have hcut_hi : π / 2 - ε_lim ≤ L := by unfold L; linarith
        have hiff : ∀ ψ' ∈ uIcc 0 L,
            (if ψ' ≤ π / 2 - ε_lim then trigIntegrand a b 0 ψ' else 0) =
              Set.indicator (Set.Iic (π / 2 - ε_lim)) (trigIntegrand a b 0) ψ' :=
          fun ψ' _ ↦ by simp [Set.indicator]
        rw [intervalIntegral.integral_congr hiff,
          intervalIntegral.integral_of_le hL_pos.le,
          MeasureTheory.integral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic,
          Set.Iic_inter_Ioc_of_le hcut_hi,
          ← intervalIntegral.integral_of_le hcut_lo,
          halfTreIntegral_def]
      simp_rw [heq_m0] at hlim_seq0
      rw [heq_0] at hlim_seq0
      have hconst_pi : Tendsto
          (fun m ↦ halfTreIntegral a b (u (φ (m + M₀))) (treDefect a b (u (φ (m + M₀)))))
          atTop (𝓝 π) := by
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [(tendsto_add_atTop_nat M₀).eventually hev_half] with m hm
        exact hm.1.symm
      have hhalf0_pi : halfTreIntegral a b 0 ε_lim = π :=
        tendsto_nhds_unique hlim_seq0 hconst_pi
      have hε_lim_lt_pi2 : ε_lim < π / 2 := by
        refine lt_of_le_of_ne hε_lim_le ?_
        rintro rfl
        rw [halfTreIntegral_def, sub_self, intervalIntegral.integral_same] at hhalf0_pi
        linarith [Real.pi_pos]
      exact (inTreCurve_of_nonneg le_rfl).2
        ⟨⟨le_rfl, ha⟩, ⟨hε_lim_pos.le, hε_lim_lt_pi2⟩, by linarith⟩
  have hdist_lim : dist ε_lim (treDefect a b c₀) = 0 := by
    have heq := (inTreCurve_iff_eq_treDefect ha hb0 hb1
      (Ioc_subset_treDomain ha hb0 hb1 hc₀)).1 hlim_tre
    rw [heq]
    exact dist_self _
  have hge_δ : δ ≤ dist ε_lim (treDefect a b c₀) := by
    have h1 : Tendsto (fun m ↦ dist (treDefect a b (u (φ m))) ε_lim) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hε_tendsto
    have hlim_sum : Tendsto
        (fun m ↦ dist (treDefect a b (u (φ m))) ε_lim + dist ε_lim (treDefect a b c₀))
        atTop (𝓝 (0 + dist ε_lim (treDefect a b c₀))) :=
      h1.add_const (dist ε_lim (treDefect a b c₀))
    rw [zero_add] at hlim_sum
    refine ge_of_tendsto' hlim_sum fun m ↦ ?_
    have htri := dist_triangle (treDefect a b (u (φ m))) ε_lim (treDefect a b c₀)
    have hle := hδ_le (φ m)
    linarith only [htri, hle]
  linarith only [hdist_lim, hge_δ, hδ0]

end Papers.arxiv_2302_01758
