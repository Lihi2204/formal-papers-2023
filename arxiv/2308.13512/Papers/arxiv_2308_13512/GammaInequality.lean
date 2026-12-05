module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kanas, Krzysztof Rzadca, "A
   Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items",
   arXiv:2308.13512, https://arxiv.org/abs/2308.13512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13512.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Quantile

/-!
# Inverse Regularized Gamma Inequality and Small-Overflow Asymptotics

This module proves Lemma `lem:inv_gamma_ineq` (`main.tex:634`) and the small-`α` bounds on
`Q⁻¹(a, 1 - α)` used in Sections 6.1, 6.2, and 7 of
Tomasz Kanas and Krzysztof Rzadca,
*A Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items*
(`arXiv:2308.13512`).

## Main results

* `poissonCDF_diag_lt_half`: for all integers `k ≥ 1`, `Q(k, k) < 1 / 2`.
* `poissonCDF_diag_mono`: for all integers `k ≥ 1`, `Q(k, k) ≤ Q(k + 1, k + 1)`.
* `poissonCDF_scale_le`: for `k ≥ 1` and `0 ≤ λ ≤ k`, `Q(k, λ) ≤ Q(k + 1, ((k + 1) / k) * λ)`.
* `lem_inv_gamma_ineq`: for `β ∈ [1 / 2, 1)` and `k ≥ 2`,
  `Q⁻¹(k, β) ≤ (k / (k + 1)) * Q⁻¹(k + 1, β)`.
* `poissonCDFInv_ge_rpow`, `poissonCDFInv_two_ge_sqrt`, `tendsto_poissonCDFInv_div_rpow`:
  unconditional lower bound `(a! * α) ^ (1 / a) ≤ Q⁻¹(a, 1 - α)` and small-`α` asymptotic
  `Q⁻¹(a, 1 - α) / (a! * α) ^ (1 / a) → 1`.
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2308_13512

/-! ### Auxiliary pairing function `φ : (0, 1) → (1, ∞)` with `φ(u) - log φ(u) = u - log u` -/

private noncomputable def psi (x : ℝ) : ℝ :=
  x - 1 - Real.log x

private theorem psi_one : psi 1 = 0 := by
  simp [psi]

private theorem hasDerivAt_psi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt psi (1 - x⁻¹) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  exact h1.fun_sub h2

private theorem continuousOn_psi_pos : ContinuousOn psi (Ioi 0) := fun _ hx ↦
  (hasDerivAt_psi (ne_of_gt hx)).continuousAt.continuousWithinAt

private theorem strictAntiOn_psi : StrictAntiOn psi (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_psi_pos.mono Ioc_subset_Ioi_self) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_psi (ne_of_gt hx.1)).deriv]
  have : 1 < x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
  linarith

private theorem strictMonoOn_psi : StrictMonoOn psi (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_psi_pos.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_psi (ne_of_gt (zero_lt_one.trans hx))).deriv]
  have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  linarith

private theorem psi_pos_of_Ioo {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < psi u := by
  rw [← psi_one]
  exact strictAntiOn_psi ⟨hu.1, hu.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hu.2

private theorem psi_pos_of_gt_one {y : ℝ} (hy : 1 < y) : 0 < psi y := by
  rw [← psi_one]
  exact strictMonoOn_psi le_rfl hy.le hy

private theorem psi_ge_half_sub {x : ℝ} (hx : 0 < x) :
    x / 2 - Real.log 2 ≤ psi x := by
  have hlog : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (ne_of_gt hx) two_ne_zero] at hlog
  unfold psi
  linarith

private theorem exists_phi_val {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ∃ y ∈ Ioi (1 : ℝ), psi y = psi u := by
  have hpos : 0 < psi u := psi_pos_of_Ioo hu
  set M := max 2 (2 * (psi u + Real.log 2 + 1))
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hpsiM : psi u < psi M := by
    have h1 := psi_ge_half_sub hM_pos
    have h2 : 2 * (psi u + Real.log 2 + 1) ≤ M := le_max_right _ _
    linarith
  have hcont : ContinuousOn psi (Icc 1 M) :=
    continuousOn_psi_pos.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  have hmem : psi u ∈ Ioo (psi 1) (psi M) := ⟨by rw [psi_one]; exact hpos, hpsiM⟩
  rcases intermediate_value_Ioo hM1 hcont hmem with ⟨y, hy, hyeq⟩
  exact ⟨y, hy.1, hyeq⟩

private theorem exists_preimage_phi {y : ℝ} (hy : 1 < y) :
    ∃ u ∈ Ioo (0 : ℝ) 1, psi u = psi y := by
  have hpos : 0 < psi y := psi_pos_of_gt_one hy
  set a := Real.exp (-(psi y + 1))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpsia : psi y < psi a := by
    have hval : psi a = a - 1 - Real.log a := rfl
    rw [hval, Real.log_exp]
    linarith
  have hcont : ContinuousOn psi (Icc a 1) :=
    continuousOn_psi_pos.mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hmem : psi y ∈ Ioo (psi 1) (psi a) := ⟨by rw [psi_one]; exact hpos, hpsia⟩
  rcases intermediate_value_Ioo' ha_lt.le hcont hmem with ⟨u, hu, hueq⟩
  exact ⟨u, ⟨ha_pos.trans hu.1, hu.2⟩, hueq⟩

private noncomputable def phi (u : ℝ) : ℝ :=
  let _ := Classical.dec (u ∈ Ioo (0 : ℝ) 1)
  if h : u ∈ Ioo (0 : ℝ) 1 then (exists_phi_val h).choose else 1

private theorem phi_gt_one {u : ℝ} (hu : u ∈ Ioo 0 1) : 1 < phi u := by
  classical
  simp only [phi, hu, ↓reduceDIte]
  exact (exists_phi_val hu).choose_spec.1

private theorem psi_phi {u : ℝ} (hu : u ∈ Ioo 0 1) : psi (phi u) = psi u := by
  classical
  simp only [phi, hu, ↓reduceDIte]
  exact (exists_phi_val hu).choose_spec.2

private theorem phi_eq_iff {u y : ℝ} (hu : u ∈ Ioo 0 1) (hy : 1 < y) :
    phi u = y ↔ psi y = psi u := by
  constructor
  · rintro rfl; exact psi_phi hu
  · intro h
    exact strictMonoOn_psi.injOn (phi_gt_one hu).le hy.le ((psi_phi hu).trans h.symm)

private theorem strictAntiOn_phi : StrictAntiOn phi (Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hpsi : psi (phi u₂) < psi (phi u₁) := by
    rw [psi_phi hu₁, psi_phi hu₂]
    exact strictAntiOn_psi ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hlt
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (strictMonoOn_psi.monotoneOn (phi_gt_one hu₁).le (phi_gt_one hu₂).le hge) hpsi

private theorem image_phi_Ioo : phi '' Ioo (0 : ℝ) 1 = Ioi 1 := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact phi_gt_one hu
  · intro hy
    obtain ⟨u, hu, hpsi⟩ := exists_preimage_phi hy
    exact ⟨u, hu, (phi_eq_iff hu hy).mpr hpsi.symm⟩

private theorem continuousAt_phi {u : ℝ} (hu : u ∈ Ioo 0 1) : ContinuousAt phi u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δy := min (ε / 2) ((phi u - 1) / 2)
  have hδy_pos : 0 < δy := lt_min (half_pos hε) (half_pos (by linarith [phi_gt_one hu]))
  have hlo_gt : 1 < phi u - δy := by
    have : δy ≤ (phi u - 1) / 2 := min_le_right _ _
    linarith [phi_gt_one hu]
  have hlo : psi (phi u - δy) < psi u := by
    rw [← psi_phi hu]
    exact strictMonoOn_psi hlo_gt.le (phi_gt_one hu).le (by linarith)
  have hhi_mem : phi u + δy ∈ Ici (1 : ℝ) := by
    rw [mem_Ici]
    linarith [phi_gt_one hu, hδy_pos]
  have hhi : psi u < psi (phi u + δy) := by
    rw [← psi_phi hu]
    exact strictMonoOn_psi (phi_gt_one hu).le hhi_mem (by linarith [hδy_pos])
  have hcont_psi : ContinuousAt psi u := (hasDerivAt_psi (ne_of_gt hu.1)).continuousAt
  have hnhds1 : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu.1 hu.2
  have hnhds2 : ∀ᶠ v in 𝓝 u, psi (phi u - δy) < psi v :=
    hcont_psi.eventually (eventually_gt_nhds hlo)
  have hnhds3 : ∀ᶠ v in 𝓝 u, psi v < psi (phi u + δy) :=
    hcont_psi.eventually (eventually_lt_nhds hhi)
  have hnhds : ∀ᶠ v in 𝓝 u,
      v ∈ Ioo (0 : ℝ) 1 ∧ psi (phi u - δy) < psi v ∧ psi v < psi (phi u + δy) := by
    filter_upwards [hnhds1, hnhds2, hnhds3] with v h1 h2 h3 using ⟨h1, h2, h3⟩
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  obtain ⟨hv_mem, hv_lo, hv_hi⟩ := hδ hv
  have h1 : phi u - δy < phi v := by
    by_contra hle
    push Not at hle
    have := strictMonoOn_psi.monotoneOn (phi_gt_one hv_mem).le hlo_gt.le hle
    rw [psi_phi hv_mem] at this
    linarith
  have h2 : phi v < phi u + δy := by
    by_contra hge
    push Not at hge
    have := strictMonoOn_psi.monotoneOn hhi_mem (phi_gt_one hv_mem).le hge
    rw [psi_phi hv_mem] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδy_le : δy ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

private theorem hasDerivAt_phi {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt phi (-(phi u * (1 - u)) / (u * (phi u - 1))) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hψu := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_psi (ne_of_gt hu.1))
  have hψy := hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_psi (ne_of_gt (zero_lt_one.trans (phi_gt_one hu))))
  have hphi_tend : Tendsto phi (𝓝[≠] u) (𝓝[≠] (phi u)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_phi hu).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2), self_mem_nhdsWithin]
      with v hv hne
    exact fun heq ↦ hne (strictAntiOn_phi.injOn hv hu heq)
  have hden := hψy.comp hphi_tend
  have hden_ne : (1 - (phi u)⁻¹) ≠ 0 := by
    have : (phi u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (phi_gt_one hu)
    linarith
  have hquot := hψu.div hden hden_ne
  have hval : (1 - u⁻¹) / (1 - (phi u)⁻¹) = -(phi u * (1 - u)) / (u * (phi u - 1)) := by
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have hy0 : phi u ≠ 0 := ne_of_gt (zero_lt_one.trans (phi_gt_one hu))
    have hy1 : phi u - 1 ≠ 0 := ne_of_gt (by linarith [phi_gt_one hu])
    field_simp [hu0, hy0, hy1]
    ring
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2), self_mem_nhdsWithin]
    with v hv hne
  have hne' : phi v - phi u ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne (strictAntiOn_phi.injOn hv hu heq)
  have hnum_ne : psi v - psi u ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne (strictAntiOn_psi.injOn ⟨hv.1, hv.2.le⟩ ⟨hu.1, hu.2.le⟩ heq)
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr hne
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field, psi_phi hv, psi_phi hu]
  field_simp [hne', hnum_ne, hvu_ne]

/-! ### The two key inequalities on `φ(u)` and monotonicity of `R(u) = (1 - u) / (φ(u) - 1)` -/

private theorem one_sub_lt_phi_sub_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    1 - u < phi u - 1 := by
  let g : ℝ → ℝ := fun t ↦ psi (1 - t) - psi (1 + t)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x ↦ psi (1 - x)) ((1 - (1 - t)⁻¹) * (-1)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact (hasDerivAt_psi (by linarith [ht.2])).comp t ha
    have h2 : HasDerivAt (fun x ↦ psi (1 + x)) ((1 - (1 + t)⁻¹) * 1) t := by
      have hb : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      exact (hasDerivAt_psi (by linarith [ht.1])).comp t hb
    have hsub : HasDerivAt g ((1 - (1 - t)⁻¹) * (-1) - (1 - (1 + t)⁻¹) * 1) t := h1.fun_sub h2
    have hval : (1 - (1 - t)⁻¹) * (-1) - (1 - (1 + t)⁻¹) * 1 = 2 * t ^ 2 / (1 - t ^ 2) := by
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1mt, h1pt, h1mt2]
      ring
    rwa [hval] at hsub
  have hg_cont : ContinuousOn g (Ico 0 1) := by
    intro t ht
    have h1 : ContinuousAt (fun x ↦ psi (1 - x)) t :=
      (hasDerivAt_psi (by linarith [ht.2])).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    have h2 : ContinuousAt (fun x ↦ psi (1 + x)) t :=
      (hasDerivAt_psi (by linarith [ht.1])).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hg_mono : StrictMonoOn g (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont ?_
    intro t ht
    rw [interior_Ico] at ht
    rw [(hg_deriv t ht).deriv]
    exact div_pos (mul_pos two_pos (sq_pos_of_pos ht.1)) (by nlinarith [ht.1, ht.2])
  have ht_mem : 1 - u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg_pos : 0 < g (1 - u) := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono ⟨le_rfl, zero_lt_one⟩ ht_mem (by linarith [hu.2])
  have hpsi_lt : psi (2 - u) < psi (phi u) := by
    rw [psi_phi hu]
    have h1 : 1 - (1 - u) = u := by ring
    have h2 : 1 + (1 - u) = 2 - u := by ring
    dsimp only [g] at hg_pos
    rw [h1, h2] at hg_pos
    linarith
  have h2mu : 1 ≤ 2 - u := by linarith [hu.2]
  by_contra hge
  push Not at hge
  have := strictMonoOn_psi.monotoneOn (phi_gt_one hu).le h2mu (by linarith)
  linarith

private theorem mul_phi_lt_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    u * phi u < 1 := by
  let g : ℝ → ℝ := fun x ↦ psi (1 / x) - psi x
  have hg_deriv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt g (-((x - 1) ^ 2 / x ^ 2)) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx_ne
    have h1 : HasDerivAt (fun t ↦ psi (1 / t)) ((1 - (1 / x)⁻¹) * -(x ^ 2)⁻¹) x :=
      (hasDerivAt_psi (div_ne_zero one_ne_zero hx_ne)).comp x hinv
    have h2 : HasDerivAt psi (1 - x⁻¹) x := hasDerivAt_psi hx_ne
    have hsub : HasDerivAt g ((1 - (1 / x)⁻¹) * -(x ^ 2)⁻¹ - (1 - x⁻¹)) x := h1.fun_sub h2
    have hval : (1 - (1 / x)⁻¹) * -(x ^ 2)⁻¹ - (1 - x⁻¹) = -((x - 1) ^ 2 / x ^ 2) := by
      field_simp [hx_ne]
      ring
    rwa [hval] at hsub
  have hg_cont : ContinuousOn g (Ici 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have h1 : ContinuousAt (fun t ↦ psi (1 / t)) x :=
      (hasDerivAt_psi (div_ne_zero one_ne_zero hx_ne)).continuousAt.comp
        (continuousAt_const.div continuousAt_id hx_ne)
    have h2 : ContinuousAt psi x := (hasDerivAt_psi hx_ne).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hg_anti : StrictAntiOn g (Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) hg_cont ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hg_deriv x hx).deriv]
    rw [mem_Ioi] at hx
    have hx1 : 0 < x - 1 := by linarith
    have hx0 : 0 < x := zero_lt_one.trans hx
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hx1) (sq_pos_of_pos hx0))
  have hg_neg : g (phi u) < 0 := by
    have h1 : g 1 = 0 := by simp [g]
    rw [← h1]
    exact hg_anti le_rfl (phi_gt_one hu).le (phi_gt_one hu)
  have hpsi_lt : psi (1 / phi u) < psi u := by
    dsimp only [g] at hg_neg
    rw [psi_phi hu] at hg_neg
    linarith
  have hy_pos : 0 < phi u := zero_lt_one.trans (phi_gt_one hu)
  have hinv_mem : 1 / phi u ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hy_pos, (div_le_one hy_pos).mpr (phi_gt_one hu).le⟩
  have hu_lt : u < 1 / phi u := by
    by_contra hge
    push Not at hge
    have := strictAntiOn_psi.antitoneOn hinv_mem ⟨hu.1, hu.2.le⟩ hge
    linarith
  exact (lt_div_iff₀ hy_pos).mp hu_lt

private noncomputable def ratioR (u : ℝ) : ℝ :=
  (1 - u) / (phi u - 1)

private theorem ratioR_pos {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < ratioR u :=
  div_pos (by linarith [hu.2]) (by linarith [phi_gt_one hu])

private theorem ratioR_lt_one {u : ℝ} (hu : u ∈ Ioo 0 1) : ratioR u < 1 := by
  rw [ratioR, div_lt_one (by linarith [phi_gt_one hu])]
  exact one_sub_lt_phi_sub_one hu

private theorem hasDerivAt_ratioR {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt ratioR (((1 - u * phi u) * (phi u - u)) / (u * (phi u - 1) ^ 3)) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hden : HasDerivAt (fun t : ℝ ↦ phi t - 1) (-(phi u * (1 - u)) / (u * (phi u - 1))) u :=
    (hasDerivAt_phi hu).sub_const 1
  have hden_ne : phi u - 1 ≠ 0 := ne_of_gt (by linarith [phi_gt_one hu])
  have hquot : HasDerivAt ratioR
      ((-1 * (phi u - 1) - (1 - u) * (-(phi u * (1 - u)) / (u * (phi u - 1)))) /
        (phi u - 1) ^ 2) u := hnum.fun_div hden hden_ne
  have hval : (-1 * (phi u - 1) - (1 - u) * (-(phi u * (1 - u)) / (u * (phi u - 1)))) /
      (phi u - 1) ^ 2 = ((1 - u * phi u) * (phi u - u)) / (u * (phi u - 1) ^ 3) := by
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    field_simp [hu0, hden_ne]
    ring
  rwa [hval] at hquot

private theorem strictMonoOn_ratioR : StrictMonoOn ratioR (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro u hu
    exact (hasDerivAt_ratioR hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_ratioR hu).deriv]
    have h1 : 0 < 1 - u * phi u := by linarith [mul_phi_lt_one hu]
    have h2 : 0 < phi u - u := by linarith [hu.2, phi_gt_one hu]
    have h3 : 0 < u * (phi u - 1) ^ 3 :=
      mul_pos hu.1 (pow_pos (by linarith [phi_gt_one hu]) 3)
    exact div_pos (mul_pos h1 h2) h3

/-! ### Integral representation of `Q(k, k)` via `φ` and monotonicity in `k` -/

private theorem phi_mul_exp_eq {u : ℝ} (hu : u ∈ Ioo 0 1) :
    phi u * Real.exp (-(phi u)) = u * Real.exp (-u) := by
  have hpsi := psi_phi hu
  unfold psi at hpsi
  have hy_pos : 0 < phi u := zero_lt_one.trans (phi_gt_one hu)
  have hlog : Real.log (phi u * Real.exp (-(phi u))) = Real.log (u * Real.exp (-u)) := by
    rw [Real.log_mul (ne_of_gt hy_pos) (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt hu.1) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp, Real.log_exp]
    linarith
  exact Real.log_injOn_pos (mul_pos hy_pos (Real.exp_pos _))
    (mul_pos hu.1 (Real.exp_pos _)) hlog

private theorem integral_Ioi_eq_integral_Ioo_ratioR {k : ℕ} (hk : 1 ≤ k) :
    ∫ y in Ioi (1 : ℝ), y ^ (k - 1) * Real.exp (-(k : ℝ) * y) =
      ∫ u in Ioo (0 : ℝ) 1, (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
  rw [← image_phi_Ioo]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_phi hu).hasDerivWithinAt)
    strictAntiOn_phi.injOn
    (fun y : ℝ ↦ y ^ (k - 1) * Real.exp (-(k : ℝ) * y))
  rw [hjac]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hy_pos : 0 < phi u := zero_lt_one.trans (phi_gt_one hu)
  have hy1 : 0 < phi u - 1 := by linarith [phi_gt_one hu]
  have hneg : -(phi u * (1 - u)) / (u * (phi u - 1)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hy_pos (by linarith [hu.2])))
      (mul_pos hu.1 hy1)
  rw [smul_eq_mul, abs_of_neg hneg]
  have habs : -(-(phi u * (1 - u)) / (u * (phi u - 1))) = (phi u / u) * ratioR u := by
    unfold ratioR
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have hy1' : phi u - 1 ≠ 0 := ne_of_gt hy1
    field_simp [hu0, hy1']
  rw [habs]
  have hpow : (phi u) ^ k * Real.exp (-(k : ℝ) * phi u) = u ^ k * Real.exp (-(k : ℝ) * u) := by
    have h1 := congr_arg (fun t : ℝ ↦ t ^ k) (phi_mul_exp_eq hu)
    simp only [mul_pow, ← Real.exp_nat_mul] at h1
    simpa [mul_neg, neg_mul] using h1
  have hphi_pow : (phi u) ^ (k - 1) * phi u = (phi u) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hu_pow : u ^ (k - 1) * u = u ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hu0 : u ≠ 0 := ne_of_gt hu.1
  calc (phi u / u) * ratioR u * ((phi u) ^ (k - 1) * Real.exp (-(k : ℝ) * phi u))
      = (((phi u) ^ (k - 1) * phi u) * Real.exp (-(k : ℝ) * phi u)) / u * ratioR u := by
        ring
    _ = ((phi u) ^ k * Real.exp (-(k : ℝ) * phi u)) / u * ratioR u := by rw [hphi_pow]
    _ = (u ^ k * Real.exp (-(k : ℝ) * u)) / u * ratioR u := by rw [hpow]
    _ = ((u ^ (k - 1) * u) * Real.exp (-(k : ℝ) * u)) / u * ratioR u := by rw [hu_pow]
    _ = (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
        field_simp [hu0]

private theorem lowerIncompleteGamma_diag_eq {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) =
      (k : ℝ) ^ k * ∫ u in Ioo (0 : ℝ) 1, u ^ (k - 1) * Real.exp (-(k : ℝ) * u) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [TauCeti.lowerIncompleteGamma_eq_integral hk_pos.le,
    intervalIntegral.integral_of_le hk_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have himg : (fun u : ℝ ↦ (k : ℝ) * u) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (k : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨mul_pos hk_pos hu0, by nlinarith⟩
    · intro ⟨ht0, htk⟩
      refine ⟨t / (k : ℝ), ⟨div_pos ht0 hk_pos, (div_lt_one hk_pos).mpr htk⟩, ?_⟩
      field_simp [ne_of_gt hk_pos]
  rw [← himg]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul (k : ℝ)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (ne_of_gt hk_pos) h)
    (fun t : ℝ ↦ t ^ ((k : ℝ) - 1) * Real.exp (-t))
  simp only [mul_one] at hjac
  rw [hjac, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos hk_pos]
  have hrpow : ((k : ℝ) * u) ^ ((k : ℝ) - 1) = ((k : ℝ) * u) ^ (k - 1) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
    rw [← hcast, Real.rpow_natCast]
  rw [hrpow, mul_pow]
  have hksplit : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  calc (k : ℝ) * ((k : ℝ) ^ (k - 1) * u ^ (k - 1) * Real.exp (-((k : ℝ) * u)))
      = ((k : ℝ) * (k : ℝ) ^ (k - 1)) * (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) := by
        rw [neg_mul]; ring
    _ = (k : ℝ) ^ k * (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) := by rw [hksplit]

private theorem upperIncompleteGamma_diag_eq {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (k : ℝ) - TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) =
      (k : ℝ) ^ k * ∫ u in Ioo (0 : ℝ) 1,
        (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsplit : Real.Gamma (k : ℝ) - TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) =
      ∫ t in Ioi (k : ℝ), t ^ ((k : ℝ) - 1) * Real.exp (-t) := by
    rw [Real.Gamma_eq_integral hk_pos, TauCeti.lowerIncompleteGamma_eq_integral hk_pos.le,
      intervalIntegral.integral_of_le hk_pos.le]
    have hgam_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) - 1) =
        ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) - 1) * Real.exp (-t) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
    rw [hgam_eq]
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((k : ℝ) - 1) * Real.exp (-t)) (Ioi 0) :=
      (Real.GammaIntegral_convergent hk_pos).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hunion : Ioc (0 : ℝ) (k : ℝ) ∪ Ioi (k : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hk_pos.le
    have hdisj : Disjoint (Ioc (0 : ℝ) (k : ℝ)) (Ioi (k : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hadd := setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hk_pos.le))
    rw [hunion] at hadd
    linarith
  rw [hsplit, ← integral_Ioi_eq_integral_Ioo_ratioR hk]
  have himg : (fun y : ℝ ↦ (k : ℝ) * y) '' Ioi (1 : ℝ) = Ioi (k : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨y, hy, rfl⟩
      nlinarith
    · intro ht
      refine ⟨t / (k : ℝ), (one_lt_div hk_pos).mpr ht, ?_⟩
      field_simp [ne_of_gt hk_pos]
  rw [← himg]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioi (1 : ℝ))
    measurableSet_Ioi
    (fun y _ ↦ ((hasDerivAt_id' y).const_mul (k : ℝ)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (ne_of_gt hk_pos) h)
    (fun t : ℝ ↦ t ^ ((k : ℝ) - 1) * Real.exp (-t))
  simp only [mul_one] at hjac
  rw [hjac, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos hk_pos]
  have hrpow : ((k : ℝ) * y) ^ ((k : ℝ) - 1) = ((k : ℝ) * y) ^ (k - 1) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
    rw [← hcast, Real.rpow_natCast]
  rw [hrpow, mul_pow]
  have hksplit : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  calc (k : ℝ) * ((k : ℝ) ^ (k - 1) * y ^ (k - 1) * Real.exp (-((k : ℝ) * y)))
      = ((k : ℝ) * (k : ℝ) ^ (k - 1)) * (y ^ (k - 1) * Real.exp (-(k : ℝ) * y)) := by
        rw [neg_mul]; ring
    _ = (k : ℝ) ^ k * (y ^ (k - 1) * Real.exp (-(k : ℝ) * y)) := by rw [hksplit]

private theorem integrableOn_weight (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) (Icc 0 1) :=
    (continuous_pow (k - 1) |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.continuousOn
  exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private theorem integrableOn_weight_mul_ratioR (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u) (Ioo 0 1) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u)
      (volume.restrict (Ioo 0 1)) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) (Ioo 0 1) :=
      (continuous_pow (k - 1) |>.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have h2 : ContinuousOn ratioR (Ioo 0 1) := fun _ hu ↦
      (hasDerivAt_ratioR hu).continuousAt.continuousWithinAt
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_weight k).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hw : 0 ≤ u ^ (k - 1) * Real.exp (-(k : ℝ) * u) :=
    mul_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (ratioR_pos hu).le)]
  exact mul_le_of_le_one_right hw (ratioR_lt_one hu).le

/-- Diagonal bound `Q(k, k) < 1 / 2` for every integer `k ≥ 1`. -/
theorem poissonCDF_diag_lt_half {k : ℕ} (hk : 1 ≤ k) :
    poissonCDF (k : ℝ) (k : ℝ) < 1 / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hgam_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
  rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
  have hlt_int :
      ∫ u in Ioo (0 : ℝ) 1, (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u <
        ∫ u in Ioo (0 : ℝ) 1, u ^ (k - 1) * Real.exp (-(k : ℝ) * u) := by
    have hsub : 0 < ∫ u in Ioo (0 : ℝ) 1,
        (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u) := by
      have hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1,
          0 ≤ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u) := fun u hu ↦
        mul_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (Real.exp_pos _).le)
          (by linarith [ratioR_lt_one hu])
      have hint_sub : IntegrableOn
          (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)) (Ioo 0 1) := by
        have heq : (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)) =
            fun u ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u) -
              (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
          funext u; ring
        rw [heq]
        exact (integrableOn_weight k).sub (integrableOn_weight_mul_ratioR k)
      have hcont : ContinuousOn
          (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)) (Ioo 0 1) := by
        intro u hu
        have h1 : ContinuousAt (fun t : ℝ ↦ t ^ (k - 1) * Real.exp (-(k : ℝ) * t)) u :=
          (continuous_pow (k - 1) |>.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
        have h2 : ContinuousAt (fun t : ℝ ↦ 1 - ratioR t) u :=
          continuousAt_const.sub (hasDerivAt_ratioR hu).continuousAt
        exact (h1.mul h2).continuousWithinAt
      have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have hpos_half : 0 < ((1 / 2 : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ) * (1 / 2))) *
          (1 - ratioR (1 / 2)) :=
        mul_pos (mul_pos (pow_pos (by norm_num) _) (Real.exp_pos _))
          (by linarith [ratioR_lt_one hhalf_mem])
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnonneg))
        hint_sub).mpr (by
          have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩
              {u | 0 < (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)}) :=
            hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
          have hsub_supp : Ioo (0 : ℝ) 1 ∩
              {u | 0 < (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)} ⊆
              Function.support (fun u : ℝ ↦
                (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)) ∩ Ioo 0 1 := by
            intro u ⟨hu1, hu2⟩
            exact ⟨ne_of_gt hu2, hu1⟩
          exact lt_of_lt_of_le (hopen.measure_pos volume ⟨1 / 2, hhalf_mem, hpos_half⟩)
            (measure_mono hsub_supp))
    have hlin : ∫ u in Ioo (0 : ℝ) 1,
        (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u) =
        (∫ u in Ioo (0 : ℝ) 1, u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) -
          ∫ u in Ioo (0 : ℝ) 1, (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
      have heq : (fun u : ℝ ↦ (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * (1 - ratioR u)) =
          fun u ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u) -
            (u ^ (k - 1) * Real.exp (-(k : ℝ) * u)) * ratioR u := by
        funext u; ring
      rw [heq, integral_sub (integrableOn_weight k) (integrableOn_weight_mul_ratioR k)]
    linarith
  have hcmp : Real.Gamma (k : ℝ) - TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) <
      TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) := by
    rw [upperIncompleteGamma_diag_eq hk, lowerIncompleteGamma_diag_eq hk]
    exact mul_lt_mul_of_pos_left hlt_int (pow_pos hk_pos k)
  rw [sub_lt_iff_lt_add, ← two_mul] at hcmp
  have hdiv : 1 / 2 < TauCeti.lowerIncompleteGamma (k : ℝ) (k : ℝ) / Real.Gamma (k : ℝ) := by
    rw [div_lt_div_iff₀ two_pos hgam_pos]
    linarith
  linarith

/-- Monotonicity of the diagonal Poisson CDF: `Q(k, k) ≤ Q(k + 1, k + 1)` for all `k ≥ 1`. -/
theorem poissonCDF_diag_mono {k : ℕ} (hk : 1 ≤ k) :
    poissonCDF (k : ℝ) (k : ℝ) ≤ poissonCDF ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let w : ℝ → ℝ := fun u ↦ u ^ (k - 1) * Real.exp (-(k : ℝ) * u)
  let f : ℝ → ℝ := fun u ↦ u * Real.exp (-u)
  have hw_next : ∀ u : ℝ, u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u) = w u * f u := by
    intro u
    simp only [Nat.add_sub_cancel, w, f]
    have hpow : u ^ k = u ^ (k - 1) * u := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * u) = Real.exp (-(k : ℝ) * u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hpow, hexp]
    ring
  have hf_deriv : ∀ u : ℝ, HasDerivAt f ((1 - u) * Real.exp (-u)) u := by
    intro u
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have hmul : HasDerivAt f (1 * Real.exp (-u) + u * (Real.exp (-u) * (-1))) u :=
      (hasDerivAt_id u).fun_mul hexp
    have hval : 1 * Real.exp (-u) + u * (Real.exp (-u) * (-1)) = (1 - u) * Real.exp (-u) := by ring
    rwa [hval] at hmul
  have hf_mono : StrictMonoOn f (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn ?_
    intro u hu
    rw [interior_Ioo] at hu
    rw [(hf_deriv u).deriv]
    exact mul_pos (by linarith [hu.2]) (Real.exp_pos _)
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hw_int : Integrable w μ := integrableOn_weight k
  have hwR_int : Integrable (fun u ↦ w u * ratioR u) μ := integrableOn_weight_mul_ratioR k
  have hwf_int : Integrable (fun u ↦ w u * f u) μ := by
    have heq : (fun u ↦ w u * f u) =
        fun u ↦ u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u) :=
      funext fun u ↦ (hw_next u).symm
    rw [heq]
    exact integrableOn_weight (k + 1)
  have hwfR_int : Integrable (fun u ↦ w u * f u * ratioR u) μ := by
    have heq : (fun u ↦ w u * f u * ratioR u) =
        fun u ↦ (u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u)) * ratioR u :=
      funext fun u ↦ by rw [hw_next u]
    rw [heq]
    exact integrableOn_weight_mul_ratioR (k + 1)
  have hcheb : (∫ u, w u * f u ∂μ) * (∫ u, w u * ratioR u ∂μ) ≤
      (∫ u, w u * f u * ratioR u ∂μ) * (∫ u, w u ∂μ) := by
    let F1 : ℝ × ℝ → ℝ := fun p ↦ (w p.1 * f p.1 * ratioR p.1) * w p.2
    let F2 : ℝ × ℝ → ℝ := fun p ↦ (w p.1 * f p.1) * (w p.2 * ratioR p.2)
    let F3 : ℝ × ℝ → ℝ := fun p ↦ (w p.1 * ratioR p.1) * (w p.2 * f p.2)
    let F4 : ℝ × ℝ → ℝ := fun p ↦ w p.1 * (w p.2 * f p.2 * ratioR p.2)
    have hi1 : Integrable F1 (μ.prod μ) := hwfR_int.mul_prod hw_int
    have hi2 : Integrable F2 (μ.prod μ) := hwf_int.mul_prod hwR_int
    have hi3 : Integrable F3 (μ.prod μ) := hwR_int.mul_prod hwf_int
    have hi4 : Integrable F4 (μ.prod μ) := hw_int.mul_prod hwfR_int
    have hnonneg : 0 ≤ ∫ p : ℝ × ℝ, (((F1 p - F2 p) - F3 p) + F4 p) ∂(μ.prod μ) := by
      refine integral_nonneg_of_ae ?_
      have h1 : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
      filter_upwards [hae] with p ⟨hp1, hp2⟩
      have hfac : ((F1 p - F2 p) - F3 p) + F4 p =
          w p.1 * w p.2 * ((f p.1 - f p.2) * (ratioR p.1 - ratioR p.2)) := by
        dsimp only [F1, F2, F3, F4]; ring
      rw [hfac]
      have hw1 : 0 ≤ w p.1 := mul_nonneg (pow_nonneg hp1.1.le _) (Real.exp_pos _).le
      have hw2 : 0 ≤ w p.2 := mul_nonneg (pow_nonneg hp2.1.le _) (Real.exp_pos _).le
      have hprod : 0 ≤ (f p.1 - f p.2) * (ratioR p.1 - ratioR p.2) := by
        rcases le_total p.1 p.2 with hle | hle
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hf_mono.monotoneOn hp1 hp2 hle))
            (sub_nonpos.mpr (strictMonoOn_ratioR.monotoneOn hp1 hp2 hle))
        · exact mul_nonneg
            (sub_nonneg.mpr (hf_mono.monotoneOn hp2 hp1 hle))
            (sub_nonneg.mpr (strictMonoOn_ratioR.monotoneOn hp2 hp1 hle))
      exact mul_nonneg (mul_nonneg hw1 hw2) hprod
    have hi12 : Integrable (fun p : ℝ × ℝ ↦ F1 p - F2 p) (μ.prod μ) := hi1.sub hi2
    have hi123 : Integrable (fun p : ℝ × ℝ ↦ F1 p - F2 p - F3 p) (μ.prod μ) := hi12.sub hi3
    have hlin : ∫ p : ℝ × ℝ, (((F1 p - F2 p) - F3 p) + F4 p) ∂(μ.prod μ) =
        ((∫ p, F1 p ∂(μ.prod μ)) - (∫ p, F2 p ∂(μ.prod μ)) -
          (∫ p, F3 p ∂(μ.prod μ))) + (∫ p, F4 p ∂(μ.prod μ)) := by
      rw [integral_add hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2]
    rw [hlin] at hnonneg
    have hI1 : ∫ p, F1 p ∂(μ.prod μ) = (∫ u, w u * f u * ratioR u ∂μ) * (∫ u, w u ∂μ) :=
      integral_prod_mul (fun u ↦ w u * f u * ratioR u) w
    have hI2 : ∫ p, F2 p ∂(μ.prod μ) = (∫ u, w u * f u ∂μ) * (∫ u, w u * ratioR u ∂μ) :=
      integral_prod_mul (fun u ↦ w u * f u) (fun u ↦ w u * ratioR u)
    have hI3 : ∫ p, F3 p ∂(μ.prod μ) = (∫ u, w u * ratioR u ∂μ) * (∫ u, w u * f u ∂μ) :=
      integral_prod_mul (fun u ↦ w u * ratioR u) (fun u ↦ w u * f u)
    have hI4 : ∫ p, F4 p ∂(μ.prod μ) = (∫ u, w u ∂μ) * (∫ u, w u * f u * ratioR u ∂μ) :=
      integral_prod_mul w (fun u ↦ w u * f u * ratioR u)
    rw [hI1, hI2, hI3, hI4] at hnonneg
    linarith
  set Ik := ∫ u in Ioo (0 : ℝ) 1, w u
  set Jk := ∫ u in Ioo (0 : ℝ) 1, w u * ratioR u
  set Ik1 := ∫ u in Ioo (0 : ℝ) 1, w u * f u
  set Jk1 := ∫ u in Ioo (0 : ℝ) 1, w u * f u * ratioR u
  have hgam_k : Real.Gamma (k : ℝ) = (k : ℝ) ^ k * (Ik + Jk) := by
    have hlow := lowerIncompleteGamma_diag_eq hk
    have hup := upperIncompleteGamma_diag_eq hk
    linarith
  have hgam_k1 : Real.Gamma ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (Ik1 + Jk1) := by
    have hlow := lowerIncompleteGamma_diag_eq hk1
    have hup := upperIncompleteGamma_diag_eq hk1
    have h1 : ∫ u in Ioo (0 : ℝ) 1, u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u) = Ik1 :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ hw_next u
    have h2 : ∫ u in Ioo (0 : ℝ) 1,
        (u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u)) * ratioR u = Jk1 :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hw_next u]
    rw [h1] at hlow
    rw [h2] at hup
    linarith
  have hQk : poissonCDF (k : ℝ) (k : ℝ) = Jk / (Ik + Jk) := by
    rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
    have hgam_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
    rw [one_sub_div (ne_of_gt hgam_pos), upperIncompleteGamma_diag_eq hk, hgam_k]
    have hkpow_ne : (k : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hk_pos k)
    exact mul_div_mul_left Jk (Ik + Jk) hkpow_ne
  have hQk1 : poissonCDF ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) = Jk1 / (Ik1 + Jk1) := by
    rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
    have hgam_pos : 0 < Real.Gamma ((k + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos hk1_pos
    rw [one_sub_div (ne_of_gt hgam_pos), upperIncompleteGamma_diag_eq hk1, hgam_k1]
    have h2 : ∫ u in Ioo (0 : ℝ) 1,
        (u ^ ((k + 1) - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * u)) * ratioR u = Jk1 :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hw_next u]
    rw [h2]
    have hkpow_ne : ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≠ 0 := ne_of_gt (pow_pos hk1_pos (k + 1))
    exact mul_div_mul_left Jk1 (Ik1 + Jk1) hkpow_ne
  have hIJ_pos : 0 < Ik + Jk := by
    have hgam_pos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk_pos
    have hkpow : 0 < (k : ℝ) ^ k := pow_pos hk_pos k
    nlinarith [hgam_k, hgam_pos]
  have hIJ1_pos : 0 < Ik1 + Jk1 := by
    have hgam_pos : 0 < Real.Gamma ((k + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos hk1_pos
    have hkpow : 0 < ((k + 1 : ℕ) : ℝ) ^ (k + 1) := pow_pos hk1_pos (k + 1)
    nlinarith [hgam_k1, hgam_pos]
  rw [hQk, hQk1, div_le_div_iff₀ hIJ_pos hIJ1_pos]
  linarith

/-! ### Derivative proof of `Q(k, λ) ≤ Q(k + 1, ((k + 1) / k) * λ)` for `λ ∈ [0, k]` -/

/-- For every integer `k ≥ 1` and `x ∈ [0, 1]`, `Q(k, k * x) ≤ Q(k + 1, (k + 1) * x)`. -/
theorem poissonCDF_scale_le_unit {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    poissonCDF (k : ℝ) ((k : ℝ) * x) ≤
      poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let h : ℝ → ℝ := fun t ↦
    poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * t) - poissonCDF (k : ℝ) ((k : ℝ) * t)
  have hh0 : h 0 = 0 := by
    simp only [h, mul_zero, poissonCDF_eq, TauCeti.regularizedGamma_eq_div,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl, zero_div, sub_zero, sub_self]
  have hh1 : 0 ≤ h 1 := by
    simp only [h, mul_one, sub_nonneg]
    exact poissonCDF_diag_mono hk
  let c : ℝ := (1 + 1 / (k : ℝ)) ^ (k + 1)
  have hh_cont : ContinuousOn h (Icc 0 1) := by
    have hc1 : Continuous (fun t : ℝ ↦ poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * t)) := by
      have heq : (fun t : ℝ ↦ poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * t)) =
          fun t ↦ 1 - TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * t) /
            Real.Gamma ((k + 1 : ℕ) : ℝ) := by
        funext t; rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
      rw [heq]
      exact continuous_const.sub
        (((TauCeti.continuous_lowerIncompleteGamma _).comp
          (continuous_const.mul continuous_id)).div_const _)
    have hc2 : Continuous (fun t : ℝ ↦ poissonCDF (k : ℝ) ((k : ℝ) * t)) := by
      have heq : (fun t : ℝ ↦ poissonCDF (k : ℝ) ((k : ℝ) * t)) =
          fun t ↦ 1 - TauCeti.lowerIncompleteGamma (k : ℝ) ((k : ℝ) * t) / Real.Gamma (k : ℝ) := by
        funext t; rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
      rw [heq]
      exact continuous_const.sub
        (((TauCeti.continuous_lowerIncompleteGamma _).comp
          (continuous_const.mul continuous_id)).div_const _)
    exact (hc1.sub hc2).continuousOn
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h
        (((k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ)) *
          (1 - c * (t * Real.exp (-t)))) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * s))
        (-((((k + 1 : ℕ) : ℝ) * t) ^ (((k + 1 : ℕ) : ℝ) - 1) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * ((k + 1 : ℕ) : ℝ) /
          Real.Gamma ((k + 1 : ℕ) : ℝ))) t := by
      have heq : (fun s : ℝ ↦ poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * s)) =
          fun s ↦ 1 - TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * s) /
            Real.Gamma ((k + 1 : ℕ) : ℝ) := by
        funext s; rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * s) ((k + 1 : ℕ) : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul ((k + 1 : ℕ) : ℝ)
      have hcomp := (TauCeti.hasDerivAt_lowerIncompleteGamma hk1_pos (mul_pos hk1_pos ht.1)).comp t
        hlin
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub
        (hcomp.div_const (Real.Gamma ((k + 1 : ℕ) : ℝ)))
      simpa using hsub
    have hd2 : HasDerivAt (fun s : ℝ ↦ poissonCDF (k : ℝ) ((k : ℝ) * s))
        (-((((k : ℝ) * t) ^ ((k : ℝ) - 1) * Real.exp (-((k : ℝ) * t)) * (k : ℝ)) /
          Real.Gamma (k : ℝ))) t := by
      have heq : (fun s : ℝ ↦ poissonCDF (k : ℝ) ((k : ℝ) * s)) =
          fun s ↦ 1 - TauCeti.lowerIncompleteGamma (k : ℝ) ((k : ℝ) * s) / Real.Gamma (k : ℝ) := by
        funext s; rw [poissonCDF_eq, TauCeti.regularizedGamma_eq_div]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hcomp := (TauCeti.hasDerivAt_lowerIncompleteGamma hk_pos
        (mul_pos hk_pos ht.1)).comp t hlin
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub (hcomp.div_const (Real.Gamma (k : ℝ)))
      simpa using hsub
    have hsub := hd1.fun_sub hd2
    have hval :
        -((((k + 1 : ℕ) : ℝ) * t) ^ (((k + 1 : ℕ) : ℝ) - 1) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) * ((k + 1 : ℕ) : ℝ) /
          Real.Gamma ((k + 1 : ℕ) : ℝ)) -
        -((((k : ℝ) * t) ^ ((k : ℝ) - 1) * Real.exp (-((k : ℝ) * t)) * (k : ℝ)) /
          Real.Gamma (k : ℝ)) =
        ((k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ)) *
          (1 - c * (t * Real.exp (-t))) := by
      have hgam_succ : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
        push_cast
        exact Real.Gamma_add_one (ne_of_gt hk_pos)
      have hrpow1 : (((k + 1 : ℕ) : ℝ) * t) ^ (((k + 1 : ℕ) : ℝ) - 1) =
          ((k + 1 : ℕ) : ℝ) ^ k * t ^ k := by
        have hcast : ((k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [← hcast, Real.rpow_natCast, mul_pow]
      have hrpow2 : ((k : ℝ) * t) ^ ((k : ℝ) - 1) = (k : ℝ) ^ (k - 1) * t ^ (k - 1) := by
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
        rw [← hcast, Real.rpow_natCast, mul_pow]
      have hexp1 : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) =
          Real.exp (-(k : ℝ) * t) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hexp2 : Real.exp (-((k : ℝ) * t)) = Real.exp (-(k : ℝ) * t) := by rw [neg_mul]
      have hgam_ne : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hk_pos)
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hc_eq : c * (k : ℝ) ^ (k + 1) = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
        dsimp only [c]
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp [hk_ne]
      have hk_pow : (k : ℝ) ^ (k - 1) * (k : ℝ) = (k : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have ht_pow : t ^ (k - 1) * t = t ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hk1_pow : ((k + 1 : ℕ) : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
        rw [pow_succ]
      rw [hgam_succ, hrpow1, hrpow2, hexp1, hexp2]
      have hterm1 :
          ((k + 1 : ℕ) : ℝ) ^ k * t ^ k * (Real.exp (-(k : ℝ) * t) * Real.exp (-t)) *
            ((k + 1 : ℕ) : ℝ) / ((k : ℝ) * Real.Gamma (k : ℝ)) =
          ((k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ)) *
            (c * (t * Real.exp (-t))) := by
        have hnum : ((k + 1 : ℕ) : ℝ) ^ k * t ^ k * (Real.exp (-(k : ℝ) * t) * Real.exp (-t)) *
            ((k + 1 : ℕ) : ℝ) =
            (k : ℝ) * ((k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) *
              (c * (t * Real.exp (-t)))) := by
          calc ((k + 1 : ℕ) : ℝ) ^ k * t ^ k * (Real.exp (-(k : ℝ) * t) * Real.exp (-t)) *
                ((k + 1 : ℕ) : ℝ)
              = ((k + 1 : ℕ) : ℝ) ^ (k + 1) * t ^ k * Real.exp (-(k : ℝ) * t) * Real.exp (-t) := by
                rw [← hk1_pow]; ring
            _ = (c * (k : ℝ) ^ (k + 1)) * (t ^ (k - 1) * t) *
                  Real.exp (-(k : ℝ) * t) * Real.exp (-t) := by rw [hc_eq, ht_pow]
            _ = (k : ℝ) * ((k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) *
                  (c * (t * Real.exp (-t)))) := by rw [pow_succ]; ring
        rw [hnum]
        field_simp [hgam_ne, hk_ne]
      have hterm2 :
          (k : ℝ) ^ (k - 1) * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) * (k : ℝ) / Real.Gamma (k : ℝ) =
          (k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ) := by
        congr 1
        calc (k : ℝ) ^ (k - 1) * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) * (k : ℝ)
            = ((k : ℝ) ^ (k - 1) * (k : ℝ)) * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) := by ring
          _ = (k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) := by rw [hk_pow]
      rw [hterm1, hterm2]
      ring
    rwa [hval] at hsub
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hmul := (hasDerivAt_id' t).fun_mul hexp
    have hval : 1 * Real.exp (-t) + t * (Real.exp (-t) * (-1)) = (1 - t) * Real.exp (-t) := by ring
    rwa [hval] at hmul
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t * Real.exp (-t)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf_deriv t).deriv]
    exact mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le
  suffices hge : 0 ≤ h x by
    dsimp only [h] at hge
    linarith
  rcases le_or_gt (c * (x * Real.exp (-x))) 1 with hle | hgt
  · have hmono : MonotoneOn h (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (hh_cont.mono (Icc_subset_Icc_right hx1))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨ht.1, ht.2.trans_le hx1⟩).differentiableAt.differentiableWithinAt)
        ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ⟨ht.1, ht.2.trans_le hx1⟩).deriv]
      have hfac : 0 ≤ (k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hk_pos.le _) (pow_nonneg ht.1.le _))
          (Real.exp_pos _).le) (Real.Gamma_pos_of_pos hk_pos).le
      have hc_pos : 0 ≤ c := pow_nonneg (by positivity) _
      have htf : t * Real.exp (-t) ≤ x * Real.exp (-x) :=
        hf_mono ⟨ht.1.le, ht.2.le.trans hx1⟩ ⟨hx0, hx1⟩ ht.2.le
      exact mul_nonneg hfac (by nlinarith)
    rw [← hh0]
    exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  · have hanti : AntitoneOn h (Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (hh_cont.mono (Icc_subset_Icc_left hx0))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨hx0.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
        ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ⟨hx0.trans_lt ht.1, ht.2⟩).deriv]
      have hfac : 0 ≤ (k : ℝ) ^ k * t ^ (k - 1) * Real.exp (-(k : ℝ) * t) / Real.Gamma (k : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hk_pos.le _)
          (pow_nonneg (hx0.trans_lt ht.1).le _)) (Real.exp_pos _).le)
          (Real.Gamma_pos_of_pos hk_pos).le
      have hc_pos : 0 ≤ c := pow_nonneg (by positivity) _
      have htf : x * Real.exp (-x) ≤ t * Real.exp (-t) :=
        hf_mono ⟨hx0, hx1⟩ ⟨hx0.trans ht.1.le, ht.2.le⟩ ht.1.le
      exact mul_nonpos_of_nonneg_of_nonpos hfac (by nlinarith)
    exact hh1.trans (hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1)

/-- Scaling inequality for `Q`: for `k ≥ 1` and `0 ≤ λ ≤ k`,
`Q(k, λ) ≤ Q(k + 1, ((k + 1) / k) * λ)`. -/
theorem poissonCDF_scale_le {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (h0 : 0 ≤ lam) (hle : lam ≤ k) :
    poissonCDF (k : ℝ) lam ≤ poissonCDF ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) / (k : ℝ) * lam) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h := poissonCDF_scale_le_unit hk (div_nonneg h0 hk_pos.le) ((div_le_one hk_pos).mpr hle)
  have h1 : (k : ℝ) * (lam / (k : ℝ)) = lam := mul_div_cancel₀ lam (ne_of_gt hk_pos)
  have h2 : ((k + 1 : ℕ) : ℝ) * (lam / (k : ℝ)) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) * lam := by ring
  rwa [h1, h2] at h

/-- **Lemma `lem:inv_gamma_ineq` (`main.tex:634`)**: for `β ∈ [1 / 2, 1)` and `k ≥ 2`,
`Q⁻¹(k, β) ≤ (k / (k + 1)) * Q⁻¹(k + 1, β)`. -/
theorem lem_inv_gamma_ineq {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1) :
    poissonCDFInv (k : ℝ) β ≤
      ((k : ℝ) / ((k : ℝ) + 1)) * poissonCDFInv ((k : ℝ) + 1) β := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_lo
  set lam := poissonCDFInv (k : ℝ) β
  have hlam_pos : 0 < lam := poissonCDFInv_pos hk_pos hβ_pos hβ_hi
  have hQlam : poissonCDF (k : ℝ) lam = β := poissonCDF_poissonCDFInv hk_pos hβ_pos hβ_hi
  have hlam_lt_k : lam < (k : ℝ) := by
    by_contra hge
    push Not at hge
    have hanti := (strictAntiOn_poissonCDF hk_pos).antitoneOn hk_pos.le hlam_pos.le hge
    linarith [poissonCDF_diag_lt_half hk1, hQlam]
  have hscale := poissonCDF_scale_le hk1 hlam_pos.le hlam_lt_k.le
  rw [hQlam] at hscale
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hscale
  have hle_inv : ((k : ℝ) + 1) / (k : ℝ) * lam ≤ poissonCDFInv ((k : ℝ) + 1) β :=
    (le_poissonCDFInv_iff hk1_pos hβ_pos hβ_hi (by positivity)).mpr hscale
  have hmul : (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ) * lam) = lam := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
  calc lam = (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ) * lam) := hmul.symm
    _ ≤ (k : ℝ) / ((k : ℝ) + 1) * poissonCDFInv ((k : ℝ) + 1) β :=
      mul_le_mul_of_nonneg_left hle_inv (by positivity)

/-- Iterated consequence of `lem_inv_gamma_ineq`: `k ↦ Q⁻¹(k + 1, β) / (k + 1)` is monotone
increasing for `k ≥ 1` and `β ∈ [1 / 2, 1)`. -/
theorem poissonCDFInv_div_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    {β : ℝ} (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1) :
    poissonCDFInv ((k₁ : ℝ) + 1) β / ((k₁ : ℝ) + 1) ≤
      poissonCDFInv ((k₂ : ℝ) + 1) β / ((k₂ : ℝ) + 1) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm_ge : 1 ≤ m := le_trans hk₁ hm
    have hstep := lem_inv_gamma_ineq (k := m + 1) (Nat.add_le_add_right hm_ge 1) hβ_lo hβ_hi
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1] at hstep
    have hdiv : poissonCDFInv ((m : ℝ) + 1) β / ((m : ℝ) + 1) ≤
        poissonCDFInv ((m : ℝ) + 1 + 1) β / ((m : ℝ) + 1 + 1) := by
      calc poissonCDFInv ((m : ℝ) + 1) β / ((m : ℝ) + 1)
          ≤ (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) *
              poissonCDFInv ((m : ℝ) + 1 + 1) β) / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_right hstep hm1.le
        _ = poissonCDFInv ((m : ℝ) + 1 + 1) β / ((m : ℝ) + 1 + 1) := by
            field_simp [ne_of_gt hm1]
    have hcast_final : ((Nat.succ m : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 := by push_cast; ring
    rw [hcast_final]
    exact ih.trans hdiv

/-! ### Elementary two-sided bounds and small-`α` asymptotics for `Q⁻¹(a, 1 - α)` -/

/-- Upper bound `regularizedGamma a x ≤ x ^ a / a!` for integer `a ≥ 1` and `x ≥ 0`. -/
theorem regularizedGamma_le_pow_div_factorial {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.regularizedGamma (a : ℝ) x ≤ x ^ a / (a.factorial : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have ha_ne : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simpa using Nat.cast_sub ha
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hgam : Real.Gamma (a : ℝ) = ((a - 1).factorial : ℝ) := by
    have h1 : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by linarith [hcast]
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hint_le : ∫ t in (0 : ℝ)..x, t ^ ((a : ℝ) - 1) * Real.exp (-t) ≤
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) := by
    refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht ↦ ?_
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ((a : ℝ) - 1) * Real.exp (-t)) (Icc 0 x) := by
        have heq : (fun t : ℝ ↦ t ^ ((a : ℝ) - 1) * Real.exp (-t)) =
            fun t ↦ t ^ (a - 1) * Real.exp (-t) := by
          funext t; rw [← hcast, Real.rpow_natCast]
        rw [heq]
        exact (continuous_pow (a - 1) |>.mul
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      exact hcont.intervalIntegrable_of_Icc hx
    · exact (continuous_pow (a - 1)).intervalIntegrable 0 x
    · rw [← hcast, Real.rpow_natCast]
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      exact mul_le_of_le_one_right (pow_nonneg ht.1 _) hexp
  have hint_eval : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / (a : ℝ) := by
    rw [integral_pow]
    have ha_eq : (a - 1) + 1 = a := Nat.sub_add_cancel ha
    have hca : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by linarith [hcast]
    rw [ha_eq, hca, zero_pow ha_ne, sub_zero]
  have hfac_eq : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred ha_ne).symm
  have hgam_pos : 0 < Real.Gamma (a : ℝ) := Real.Gamma_pos_of_pos ha_pos
  calc (∫ t in (0 : ℝ)..x, t ^ ((a : ℝ) - 1) * Real.exp (-t)) / Real.Gamma (a : ℝ)
      ≤ (x ^ a / (a : ℝ)) / ((a - 1).factorial : ℝ) := by
        rw [← hgam, ← hint_eval]
        exact div_le_div_of_nonneg_right hint_le hgam_pos.le
    _ = x ^ a / (a.factorial : ℝ) := by
        rw [div_div, hfac_eq]

/-- Lower bound `x ^ a * exp (-x) / a! ≤ regularizedGamma a x` for integer `a ≥ 1` and `x ≥ 0`. -/
theorem pow_mul_exp_div_factorial_le_regularizedGamma {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    x ^ a * Real.exp (-x) / (a.factorial : ℝ) ≤ TauCeti.regularizedGamma (a : ℝ) x := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have ha_ne : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simpa using Nat.cast_sub ha
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hgam : Real.Gamma (a : ℝ) = ((a - 1).factorial : ℝ) := by
    have h1 : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by linarith [hcast]
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hint_ge : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-x) ≤
      ∫ t in (0 : ℝ)..x, t ^ ((a : ℝ) - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht ↦ ?_
    · exact ((continuous_pow (a - 1)).mul continuous_const).intervalIntegrable 0 x
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ((a : ℝ) - 1) * Real.exp (-t)) (Icc 0 x) := by
        have heq : (fun t : ℝ ↦ t ^ ((a : ℝ) - 1) * Real.exp (-t)) =
            fun t ↦ t ^ (a - 1) * Real.exp (-t) := by
          funext t; rw [← hcast, Real.rpow_natCast]
        rw [heq]
        exact (continuous_pow (a - 1) |>.mul
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      exact hcont.intervalIntegrable_of_Icc hx
    · rw [← hcast, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (pow_nonneg ht.1 _)
  have hint_eval : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-x) =
      x ^ a * Real.exp (-x) / (a : ℝ) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    have ha_eq : (a - 1) + 1 = a := Nat.sub_add_cancel ha
    have hca : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by linarith [hcast]
    rw [ha_eq, hca, zero_pow ha_ne, sub_zero]
    ring
  have hfac_eq : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred ha_ne).symm
  have hgam_pos : 0 < Real.Gamma (a : ℝ) := Real.Gamma_pos_of_pos ha_pos
  calc x ^ a * Real.exp (-x) / (a.factorial : ℝ)
      = (x ^ a * Real.exp (-x) / (a : ℝ)) / ((a - 1).factorial : ℝ) := by
        rw [div_div, hfac_eq]
    _ ≤ (∫ t in (0 : ℝ)..x, t ^ ((a : ℝ) - 1) * Real.exp (-t)) / Real.Gamma (a : ℝ) := by
        rw [← hgam, ← hint_eval]
        exact div_le_div_of_nonneg_right hint_ge hgam_pos.le

/-- Unconditional closed-form lower bound `(a! * α) ^ (1 / a) ≤ Q⁻¹(a, 1 - α)` for integer
`a ≥ 1` and `α ∈ (0, 1)`. -/
theorem poissonCDFInv_ge_rpow {a : ℕ} (ha : 1 ≤ a) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) ≤ poissonCDFInv (a : ℝ) (1 - α) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  set x := poissonCDFInv (a : ℝ) (1 - α)
  have hx_pos : 0 < x := poissonCDFInv_pos ha_pos (by linarith) (by linarith)
  have hreg : TauCeti.regularizedGamma (a : ℝ) x = α := by
    have hq := poissonCDF_poissonCDFInv ha_pos (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)
    rw [poissonCDF_eq] at hq
    linarith
  have hle := regularizedGamma_le_pow_div_factorial ha hx_pos.le
  rw [hreg] at hle
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hmul : (a.factorial : ℝ) * α ≤ x ^ a := by
    have := (le_div_iff₀ hfac_pos).mp hle
    linarith
  have hrpow := Real.rpow_le_rpow (mul_nonneg hfac_pos.le hα0.le) hmul
    (div_nonneg zero_le_one ha_pos.le)
  have hxrpow : (x ^ a) ^ ((1 : ℝ) / (a : ℝ)) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, mul_one_div_cancel (ne_of_gt ha_pos),
      Real.rpow_one]
  rwa [hxrpow] at hrpow

/-- Exact lower bound `√(2α) ≤ Q⁻¹(2, 1 - α)` for `α ∈ (0, 1)`. -/
theorem poissonCDFInv_two_ge_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.sqrt (2 * α) ≤ poissonCDFInv 2 (1 - α) := by
  have h := poissonCDFInv_ge_rpow (a := 2) (by omega) hα0 hα1
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac, h2, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Small-`α` leading asymptotic: `Q⁻¹(a, 1 - α) / (a! * α) ^ (1 / a) → 1` as `α → 0⁺`
(Section 6.2 of `arXiv:2308.13512`). -/
theorem tendsto_poissonCDFInv_div_rpow {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun α : ℝ ↦ poissonCDFInv (a : ℝ) (1 - α) /
      ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ))) (𝓝[>] 0) (𝓝 1) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have hinv_zero : Tendsto (fun α : ℝ ↦ poissonCDFInv (a : ℝ) (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h := (TauCeti.tendsto_inverseRegularizedGamma_nhdsGT_zero ha_pos).mono_right
      nhdsWithin_le_nhds
    refine h.congr fun α ↦ ?_
    rw [poissonCDFInv_eq]
    ring_nf
  have hdiv_zero : Tendsto (fun α : ℝ ↦ poissonCDFInv (a : ℝ) (1 - α) / (a : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_div] using hinv_zero.div_const (a : ℝ)
  have hupper_lim : Tendsto (fun α : ℝ ↦
      Real.exp (poissonCDFInv (a : ℝ) (1 - α) / (a : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hdiv_zero
    simpa [Function.comp_def, Real.exp_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    have hden_pos : 0 < ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos hfac_pos hα.1) _
    exact (one_le_div hden_pos).mpr (poissonCDFInv_ge_rpow ha hα.1 hα.2)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    set x := poissonCDFInv (a : ℝ) (1 - α)
    have hx_pos : 0 < x := poissonCDFInv_pos ha_pos (by linarith [hα.2]) (by linarith [hα.1])
    have hreg : TauCeti.regularizedGamma (a : ℝ) x = α := by
      have hq := poissonCDF_poissonCDFInv ha_pos (by linarith [hα.2] : 0 < 1 - α)
        (by linarith [hα.1] : 1 - α < 1)
      rw [poissonCDF_eq] at hq
      linarith
    have hge := pow_mul_exp_div_factorial_le_regularizedGamma ha hx_pos.le
    rw [hreg] at hge
    have hmul : x ^ a * Real.exp (-x) ≤ (a.factorial : ℝ) * α := by
      have := (div_le_iff₀ hfac_pos).mp hge
      linarith
    have hmul' : x ^ a ≤ (a.factorial : ℝ) * α * Real.exp x := by
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have h1 := mul_le_mul_of_nonneg_right hmul hexp_pos.le
      have hcancel : x ^ a * Real.exp (-x) * Real.exp x = x ^ a := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hrpow := Real.rpow_le_rpow (pow_nonneg hx_pos.le a) hmul'
      (div_nonneg zero_le_one ha_pos.le)
    have hxrpow : (x ^ a) ^ ((1 : ℝ) / (a : ℝ)) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, mul_one_div_cancel (ne_of_gt ha_pos),
        Real.rpow_one]
    rw [hxrpow, Real.mul_rpow (mul_nonneg hfac_pos.le hα.1.le) (Real.exp_pos x).le] at hrpow
    have hexprpow : (Real.exp x) ^ ((1 : ℝ) / (a : ℝ)) = Real.exp (x / (a : ℝ)) := by
      rw [← Real.exp_mul, mul_one_div]
    rw [hexprpow] at hrpow
    have hden_pos : 0 < ((a.factorial : ℝ) * α) ^ ((1 : ℝ) / (a : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos hfac_pos hα.1) _
    exact (div_le_iff₀' hden_pos).mpr hrpow

end Papers.arxiv_2308_13512
