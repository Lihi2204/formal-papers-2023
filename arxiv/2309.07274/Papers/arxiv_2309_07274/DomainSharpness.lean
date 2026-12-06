module

/-
Source paper attribution (adapted work):
- Author: Sullivan Francis MacDonald
- Title: "Regularity of Singular Solutions to p-Poisson Equations"
- Source: arXiv:2309.07274 (v1), https://arxiv.org/abs/2309.07274
- Copyright © 2023 Sullivan Francis MacDonald. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: the source work is licensed without warranties (CC BY 4.0, Section 5).
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
  preprint; no endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2309_07274.Sharpness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import TauCeti.Analysis.Sobolev.W1p.ClosedOperator
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# General-Domain Sharpness for Singular Solutions to `p`-Poisson Equations

This module extends the Section 5 sharpness construction of Sullivan Francis MacDonald,
*Regularity of Singular Solutions to `p`-Poisson Equations* (`arXiv:2309.07274v1`), from the unit
ball `B(0, 1)` to an arbitrary nonempty open domain `Ω ⊆ ℝ^n` (Theorem 1, line 68).

For any nonempty open domain `Ω ⊆ ℝ^n`, pick an interior ball `B(x₀, R) ⊆ Ω`. Cutting off the
radial flux on `[R / 2, 3 R / 4]` via a smooth bump `η(r / R)` produces a compactly supported
radial solution `u₀ ∈ W^{1,p}_0(B(0, R))` solving `-div(|∇u₀|^{p-2} ∇u₀) = f₀` against every
`C^1` test function on `ℝ^n` for all `1 < p`, `1 ≤ q < n / p`, and `r > max (n p / (n - p))
((p - 1) q n / (n - p q))`. Translating to `B(x₀, R)` and extending by zero to `Ω` yields a weak
`p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` with `f ∈ L^q(Ω)` and `u ∉ L^r(Ω)`
(`exists_weakSol_not_memLp_of_lt`), and hence sharpness for every `r > (p - 1) q n / (n - p q)` in
the standing dual-admissible source regime `n p / (n p - n + p) ≤ q < n / p`
(`exists_weakSol_not_memLp`).

## Main declarations
* `Papers.«arxiv-2309-07274».exists_weakSol_not_memLp_of_lt`: sharpness on any nonempty open domain
  `Ω ⊆ ℝ^n` for `1 ≤ q < n / p` and
  `r > max (sobolevConjugateExp n p) (pPoissonCritExponent n p q)`.
* `Papers.«arxiv-2309-07274».exists_weakSol_not_memLp`: sharpness on any nonempty open domain
  `Ω ⊆ ℝ^n` for `sobolevDualExponent n p ≤ q < n / p` and `r > pPoissonCritExponent n p q`.

## Source correspondence
* `arXiv.tex`, Section 1 & Section 5 (`arXiv:2309.07274v1`):
  * Theorem 1 (line 68, sharpness on bounded domains `Ω ⊂ ℝ^n`):
    `Papers.«arxiv-2309-07274».exists_weakSol_not_memLp_of_lt`,
    `Papers.«arxiv-2309-07274».exists_weakSol_not_memLp`.
-/

public noncomputable section

open Filter MeasureTheory Metric Module PaperLib.MeasureTheory Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_07274

section DomainSharpnessHelpers

private lemma subcritical_param_bounds' {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) :
    0 < p ∧ p * q < (n : ℝ) ∧ 0 < (n : ℝ) ∧ 0 < n ∧ 0 < (n : ℝ) / q - p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p * q < (n : ℝ) := by linarith [(lt_div_iff₀ hp0).mp hqn]
  have hn0 : (0 : ℝ) < (n : ℝ) := (mul_pos hp0 hq0).trans hpq
  exact ⟨hp0, hpq, hn0, Nat.cast_pos.mp hn0, sub_pos.mpr ((lt_div_iff₀ hq0).mpr hpq)⟩

private lemma radial_flux_denom_pos' {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    0 < (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, hn0, -, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  have h1 : 0 ≤ (n : ℝ) * q - (n : ℝ) := by
    rw [show (n : ℝ) * q - (n : ℝ) = (n : ℝ) * (q - 1) by ring]
    exact mul_nonneg hn0.le (sub_nonneg.mpr hq1)
  exact add_pos_of_nonneg_of_pos h1 (mul_pos (sharpnessShift_pos hp1 hq0 hqn hε) hq0)

private lemma lt_nat_of_one_le_lt_div' {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) : p < (n : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  exact (le_mul_of_one_le_left hp0.le hq1).trans_lt ((lt_div_iff₀ hp0).mp hqn)

private lemma lt_nat_of_sobolevDualExponent_le_lt_div' {n : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hq_dual : sobolevDualExponent n p ≤ q) (hqn : q < (n : ℝ) / p) : p < (n : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hden : 0 < (n : ℝ) * p - (n : ℝ) + p := by
    rw [show (n : ℝ) * p - (n : ℝ) + p = (n : ℝ) * (p - 1) + p by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp1.le)) hp0
  have hlt : sobolevDualExponent n p < (n : ℝ) / p := hq_dual.trans_lt hqn
  rw [sobolevDualExponent_def, div_lt_div_iff₀ hden hp0] at hlt
  have hprod : 0 < (n : ℝ) * (p - 1) * ((n : ℝ) - p) := by nlinarith
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Nat.cast_nonneg n)] at hprod; norm_num at hprod
  linarith [pos_of_mul_pos_right hprod (mul_pos hn_pos (sub_pos.mpr hp1)).le]

private lemma tendsto_Lp_of_ae_tendsto_of_ae_norm_le' {α_sp F : Type*} [MeasurableSpace α_sp]
    [NormedAddCommGroup F] {μ : Measure α_sp} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp0 : 0 < p) {seq : ℕ → Lp F (ENNReal.ofReal p) μ} {lim : α_sp → F}
    (hlim : MemLp lim (ENNReal.ofReal p) μ) (hdom : ∀ k, ∀ᵐ x ∂μ, ‖seq k x - lim x‖ ≤ ‖lim x‖)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ seq k x) atTop (𝓝 (lim x))) :
    Tendsto seq atTop (𝓝 (hlim.toLp lim)) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm seq lim hlim]
  have heq : ∀ k : ℕ, eLpNorm (⇑(seq k) - lim) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) ^ p⁻¹) := fun k ↦ by
    rw [((Lp.memLp (seq k)).sub hlim).eLpNorm_eq_integral_rpow_norm hq0 hq_top, hq_toReal]
  simp_rw [heq]
  have hint_dom : Integrable (fun x ↦ ‖lim x‖ ^ p) μ :=
    hq_toReal ▸ hlim.integrable_norm_rpow hq0 hq_top
  have hint_lim : Tendsto (fun k ↦ ∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : α_sp, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖lim x‖ ^ p)
      (fun k ↦ (((Lp.aestronglyMeasurable (seq k)).sub
        hlim.aestronglyMeasurable).norm.aemeasurable.pow_const p).aestronglyMeasurable)
      hint_dom (fun k ↦ (hdom k).mono fun x hx ↦ ?_) (hae.mono fun x hx ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx hp0.le
    · dsimp only [Pi.sub_apply]
      simpa only [sub_self, norm_zero, Real.zero_rpow hp0.ne'] using
        ((hx.sub_const (lim x)).norm.rpow_const (Or.inr hp0.le))
  have hrpow_lim : Tendsto (fun k ↦ (∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) ^ p⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Real.zero_rpow (inv_pos.mpr hp0).ne'] using
      (continuousAt_id.rpow_const (Or.inr (inv_pos.mpr hp0).le)).tendsto.comp hint_lim
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hrpow_lim

private lemma integrableOn_ballR_norm_rpow_iff {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (s : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) (ball 0 R) volume ↔ -(n : ℝ) < s := by
  rw [integrableOn_fun_norm_ball_iff hn R (fun r : ℝ ↦ r ^ s),
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  have hcongr : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * r ^ s) (Ioo 0 R) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + s)) (Ioo 0 R) volume :=
    integrableOn_congr_fun (fun r hr ↦ by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.1, Nat.cast_sub hn, Nat.cast_one])
      measurableSet_Ioo
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma setIntegral_ballR_eq_toSphere_Ioc {n : ℕ} (hn : 0 < n) {R : ℝ} (_hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_intOn : IntegrableOn F (ball 0 R) volume)
    (hF_out : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R, F x = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioc (0 : ℝ) R, r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hF_ind : (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F = F :=
    indicator_eq_self.mpr fun x hx ↦ by_contra fun hnot ↦ hx (hF_out x hnot)
  have hF_int : Integrable F volume := hF_ind ▸ hF_intOn.integrable_indicator measurableSet_ball
  rw [← MeasureTheory.integral_indicator measurableSet_ball, hF_ind,
    integral_eq_integral_toSphere_Ioi hn hF_int]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hind : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))) =
      (Ioc 0 R).indicator
        (fun t ↦ t ^ (n - 1) * F (t • (θ : EuclideanSpace ℝ (Fin n)))) r := fun r hr ↦ by
    by_cases hle : r ≤ R
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hr, hle⟩)]
    · have hnot : r • (θ : EuclideanSpace ℝ (Fin n)) ∉ ball 0 R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.out.le, hθ, mul_one]
        exact not_lt.mpr (le_of_not_ge hle)
      rw [indicator_of_notMem (fun h ↦ hle (mem_Ioc.mp h).2), hF_out _ hnot, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

private lemma exists_w1p0_of_tendsto_value_gradient_opens {n : ℕ}
    (B : Opens (EuclideanSpace ℝ (Fin n))) {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_lim : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_mem : MemLp u_lim (ENNReal.ofReal p) (volume.restrict B))
    (hg_mem : MemLp g_lim (ENNReal.ofReal p) (volume.restrict B))
    (uk : ℕ → W1p0 volume B (ENNReal.ofReal p))
    (hval : Tendsto (fun k ↦ W1p.value (uk k : W1p volume B (ENNReal.ofReal p)))
      atTop (𝓝 (hu_mem.toLp u_lim)))
    (hgrad : Tendsto (fun k ↦ W1p.gradient (uk k : W1p volume B (ENNReal.ofReal p)))
      atTop (𝓝 (hg_mem.toLp g_lim))) :
    ∃ u : W1p0 volume B (ENNReal.ofReal p),
      (W1p.value (u : W1p volume B (ENNReal.ofReal p)) =ᵐ[volume.restrict B] u_lim) ∧
      (W1p.gradient (u : W1p volume B (ENNReal.ofReal p)) =ᵐ[volume.restrict B] g_lim) := by
  have hmem_graph : (hu_mem.toLp u_lim, hg_mem.toLp g_lim) ∈
      (weakGradientPMap volume B (ENNReal.ofReal p)).graph :=
    (isClosed_weakGradientPMap (mu := volume) (Omega := B)
      (p := ENNReal.ofReal p)).mem_of_tendsto (hval.prodMk_nhds hgrad)
      (Eventually.of_forall fun k ↦
        mem_graph_weakGradientPMap_iff.mpr ⟨(uk k : W1p _ _ _), rfl, rfl⟩)
  obtain ⟨u_w1p, hu_val_eq, hu_grad_eq⟩ := mem_graph_weakGradientPMap_iff.mp hmem_graph
  dsimp only at hu_val_eq hu_grad_eq
  have huk_tend_w1p : Tendsto
      (fun k ↦ (uk k : W1p volume B (ENNReal.ofReal p))) atTop (𝓝 u_w1p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval_sub : Tendsto (fun k ↦ ‖W1p.value ((uk k : W1p _ _ _) - u_w1p)‖) atTop (𝓝 0) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp (hu_val_eq.symm ▸ hval)).congr fun k ↦ ?_
      rw [← W1p.valueL_apply (_ - _), map_sub, W1p.valueL_apply, W1p.valueL_apply]
    have hgrad_sub : Tendsto (fun k ↦ ‖W1p.gradient ((uk k : W1p _ _ _) - u_w1p)‖) atTop (𝓝 0) :=
        by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp (hu_grad_eq.symm ▸ hgrad)).congr fun k ↦ ?_
      rw [← W1p.gradientL_apply (_ - _), map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ W1p.norm_le_norm_value_add_norm_gradient _) (by simpa using hval_sub.add hgrad_sub)
  refine ⟨⟨u_w1p, (w1p0Submodule volume B
    (ENNReal.ofReal p)).isClosed.mem_of_tendsto huk_tend_w1p
      (Eventually.of_forall fun k ↦ (uk k).2)⟩, ?_, ?_⟩
  · change W1p.value u_w1p =ᵐ[_] _; rw [hu_val_eq]; exact hu_mem.coeFn_toLp
  · change W1p.gradient u_w1p =ᵐ[_] _; rw [hu_grad_eq]; exact hg_mem.coeFn_toLp

private def cutTransition (t : ℝ) : ℝ := Real.smoothTransition (4 * (3 / 4 - t))

private lemma contDiff_cutTransition : ContDiff ℝ (⊤ : ℕ∞) cutTransition :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) id)))

private lemma cutTransition_nonneg (t : ℝ) : 0 ≤ cutTransition t :=
  Real.smoothTransition.nonneg _

private lemma cutTransition_le_one (t : ℝ) : cutTransition t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutTransition_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : cutTransition t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma cutTransition_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : cutTransition t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma deriv_cutTransition_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv cutTransition t = 0 := by
  have hcont : Continuous (deriv cutTransition) :=
    contDiff_cutTransition.continuous_deriv (by simp)
  let seq : ℕ → ℝ := fun k ↦ t - 1 / ((k : ℝ) + 1)
  have htend : Tendsto seq atTop (𝓝 t) := by
    simpa [seq] using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_deriv : ∀ k : ℕ, deriv cutTransition (seq k) = 0 := fun k ↦ by
    have hlt : seq k < 1 / 2 := by
      dsimp only [seq]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hev : cutTransition =ᶠ[𝓝 (seq k)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact cutTransition_eq_one hy.le
    rw [hev.deriv_eq, deriv_const]
  have hconst : (fun k : ℕ ↦ deriv cutTransition (seq k)) = fun _ ↦ 0 := funext hseq_deriv
  exact tendsto_nhds_unique ((hcont.tendsto t).comp htend)
    (tendsto_const_nhds.congr fun k ↦ (hseq_deriv k).symm)

private def cutRadDeriv (p c α t : ℝ) : ℝ :=
  cutTransition t ^ (1 / (p - 1)) * (c * t ^ (α - 1))

private lemma cutRadDeriv_nonneg {p c α t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ cutRadDeriv p c α t :=
  mul_nonneg (Real.rpow_nonneg (cutTransition_nonneg t) _)
    (mul_nonneg hc (Real.rpow_nonneg ht _))

private lemma cutRadDeriv_le {p c α t : ℝ} (hp1 : 1 < p) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    cutRadDeriv p c α t ≤ c * t ^ (α - 1) := by
  have h1 : cutTransition t ^ (1 / (p - 1)) ≤ 1 :=
    Real.rpow_le_one (cutTransition_nonneg t) (cutTransition_le_one t)
      (one_div_nonneg.mpr (sub_pos.mpr hp1).le)
  exact mul_le_of_le_one_left (mul_nonneg hc (Real.rpow_nonneg ht _)) h1

private lemma cutRadDeriv_eq_of_le {p c α t : ℝ} (ht : t ≤ 1 / 2) :
    cutRadDeriv p c α t = c * t ^ (α - 1) := by
  rw [cutRadDeriv, cutTransition_eq_one ht, Real.one_rpow, one_mul]

private lemma cutRadDeriv_eq_zero_of_ge {p c α t : ℝ} (hp1 : 1 < p) (ht : 3 / 4 ≤ t) :
    cutRadDeriv p c α t = 0 := by
  have hexp : (1 : ℝ) / (p - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hp1).ne'
  rw [cutRadDeriv, cutTransition_eq_zero ht, Real.zero_rpow hexp, zero_mul]

private def cutRadProfile (p c α t : ℝ) : ℝ := ∫ s in (1 : ℝ)..t, cutRadDeriv p c α s

private lemma continuousOn_cutRadDeriv {p : ℝ} (hp1 : 1 < p) (c α : ℝ) :
    ContinuousOn (cutRadDeriv p c α) (Ioi 0) := by
  have h1 : Continuous (fun t ↦ cutTransition t ^ (1 / (p - 1))) :=
    contDiff_cutTransition.continuous.rpow_const fun _ ↦
      Or.inr (one_div_nonneg.mpr (sub_pos.mpr hp1).le)
  have h2 : ContinuousOn (fun t : ℝ ↦ c * t ^ (α - 1)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.ne')
  exact h1.continuousOn.mul h2

private lemma cutRadProfile_self (p c α : ℝ) : cutRadProfile p c α 1 = 0 :=
  intervalIntegral.integral_same

private lemma cutRadProfile_eq_zero_of_ge {p c α t : ℝ} (hp1 : 1 < p) (ht : 3 / 4 ≤ t) :
    cutRadProfile p c α t = 0 := by
  rw [cutRadProfile, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro s hs
  exact cutRadDeriv_eq_zero_of_ge hp1 ((le_min (by norm_num) ht).trans hs.1)

private lemma intervalIntegrable_cutRadDeriv {p : ℝ} (hp1 : 1 < p) (c α : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (cutRadDeriv p c α) volume a b := by
  refine ((continuousOn_cutRadDeriv hp1 c α).mono ?_).intervalIntegrable
  intro s hs
  exact (lt_min ha hb).trans_le hs.1

private lemma hasDerivAt_cutRadProfile {p : ℝ} (hp1 : 1 < p) (c α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cutRadProfile p c α) (cutRadDeriv p c α t) t := by
  refine intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_cutRadDeriv hp1 c α zero_lt_one ht)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun s hs ↦ (continuousOn_cutRadDeriv hp1 c α).continuousAt (Ioi_mem_nhds hs)) t ht)
    ((continuousOn_cutRadDeriv hp1 c α).continuousAt (Ioi_mem_nhds ht))

private lemma cutRadProfile_nonpos {p c α t : ℝ} (_hp1 : 1 < p) (hc : 0 ≤ c)
    (ht0 : 0 < t) (ht1 : t ≤ 1) : cutRadProfile p c α t ≤ 0 := by
  rw [cutRadProfile, intervalIntegral.integral_symm]
  refine neg_nonpos.mpr (intervalIntegral.integral_nonneg ht1 fun s hs ↦ ?_)
  exact cutRadDeriv_nonneg hc (ht0.trans_le hs.1).le

private lemma cutRadProfile_mono {p c α s t : ℝ} (hp1 : 1 < p) (hc : 0 ≤ c)
    (hs : 0 < s) (hst : s ≤ t) : cutRadProfile p c α s ≤ cutRadProfile p c α t := by
  have ht : 0 < t := hs.trans_le hst
  have hsub : cutRadProfile p c α t - cutRadProfile p c α s = ∫ u in s..t, cutRadDeriv p c α u :=
      by
    rw [cutRadProfile, cutRadProfile, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cutRadDeriv hp1 c α zero_lt_one hs)
      (intervalIntegrable_cutRadDeriv hp1 c α hs ht)]
    ring
  rw [← sub_nonneg, hsub]
  exact intervalIntegral.integral_nonneg hst fun u hu ↦ cutRadDeriv_nonneg hc (hs.trans_le hu.1).le

private lemma cutRadProfile_eq_of_le {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (_hq1 : 1 ≤ q)
    (_hqn : q < (n : ℝ) / p) (_hε : 0 < ε) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    cutRadProfile p (sharpnessCoeff n p q ε * sharpnessExp n p q ε) (sharpnessExp n p q ε) t =
      sharpnessCoeff n p q ε * t ^ sharpnessExp n p q ε +
        (cutRadProfile p (sharpnessCoeff n p q ε * sharpnessExp n p q ε)
          (sharpnessExp n p q ε) (1 / 2) -
          sharpnessCoeff n p q ε * (1 / 2 : ℝ) ^ sharpnessExp n p q ε) := by
  set A : ℝ := sharpnessCoeff n p q ε
  set α : ℝ := sharpnessExp n p q ε
  set c : ℝ := A * α
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hadd : cutRadProfile p c α t =
      cutRadProfile p c α (1 / 2) + ∫ s in (1 / 2 : ℝ)..t, cutRadDeriv p c α s := by
    rw [cutRadProfile, cutRadProfile, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cutRadDeriv hp1 c α zero_lt_one hhalf)
      (intervalIntegrable_cutRadDeriv hp1 c α hhalf ht0)]
  have hcongr : ∫ s in (1 / 2 : ℝ)..t, cutRadDeriv p c α s =
      ∫ s in (1 / 2 : ℝ)..t, c * s ^ (α - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact cutRadDeriv_eq_of_le (hs.2.trans (max_le (by norm_num) ht))
  have hftc : ∫ s in (1 / 2 : ℝ)..t, c * s ^ (α - 1) = A * t ^ α - A * (1 / 2 : ℝ) ^ α := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ A * s ^ α)
      (fun s hs ↦ ?_) ?_
    · have hs0 : s ≠ 0 := ((lt_min hhalf ht0).trans_le hs.1).ne'
      exact ((Real.hasDerivAt_rpow_const (Or.inl hs0)).const_mul A).congr_deriv
        (by dsimp [c]; ring)
    · exact (continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
        Or.inl ((lt_min hhalf ht0).trans_le (Set.mem_Icc.mp hs).1).ne')).intervalIntegrable
  rw [hadd, hcongr, hftc]; ring

private def scaledCutProfile (n : ℕ) (p q ε R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0
  else cutRadProfile p (sharpnessCoeff n p q ε * sharpnessExp n p q ε)
    (sharpnessExp n p q ε) (‖x‖ / R)

private def scaledCutGrad (n : ℕ) (p q ε R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0
  else ((R⁻¹ * cutRadDeriv p (sharpnessCoeff n p q ε * sharpnessExp n p q ε)
    (sharpnessExp n p q ε) (‖x‖ / R)) / ‖x‖) • x

private def cutFluxDeriv (K β t : ℝ) : ℝ :=
  K * β * t ^ (β - 1) * cutTransition t + K * t ^ β * deriv cutTransition t

private def scaledCutSource (n : ℕ) (p q ε R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0
  else if ‖x‖ < R then
    let M := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q;
    -R ^ (-p) * (cutFluxDeriv (q / M) (M / q) (‖x‖ / R) / (‖x‖ / R) ^ (n - 1))
  else 0

private lemma continuousOn_cutRadProfile {p : ℝ} (hp1 : 1 < p) (c α : ℝ) :
    ContinuousOn (cutRadProfile p c α) (Ioi 0) :=
  fun _t ht ↦ (hasDerivAt_cutRadProfile hp1 c α ht).continuousAt.continuousWithinAt

private lemma ae_ne_zero_ballR {n : ℕ} (hn : 0 < n) (R : ℝ) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))

private lemma aestronglyMeasurable_scaledCutProfile {n : ℕ} (hn : 0 < n) {p : ℝ} (hp1 : 1 < p)
    (q ε R : ℝ) (hR : 0 < R) :
    AEStronglyMeasurable (scaledCutProfile n p q ε R) (volume.restrict (ball 0 R)) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R \ {0}
  have hS_open : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hS_ae : (S : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] ball 0 R := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with x hx0
    have hx0' : x ≠ 0 := hx0
    simp [S, hx0']
  have hcont : ContinuousOn (scaledCutProfile n p q ε R) S := by
    have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        cutRadProfile p (sharpnessCoeff n p q ε * sharpnessExp n p q ε)
          (sharpnessExp n p q ε) (‖x‖ / R)) S := by
      refine (continuousOn_cutRadProfile hp1 _ _).comp
        (continuous_norm.div_const R).continuousOn fun x hx ↦ ?_
      exact div_pos (norm_pos_iff.mpr hx.2) hR
    refine hc.congr fun x hx ↦ ?_
    have hx0' : x ≠ 0 := hx.2
    simp [scaledCutProfile, hx0']
  rw [← Measure.restrict_congr_set hS_ae]
  exact hcont.aestronglyMeasurable hS_open.measurableSet

private lemma measurable_scaledCutGrad (n : ℕ) (p q ε R : ℝ) :
    Measurable (scaledCutGrad n p q ε R) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hrad : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (R⁻¹ * cutRadDeriv p (sharpnessCoeff n p q ε * sharpnessExp n p q ε)
        (sharpnessExp n p q ε) (‖x‖ / R)) / ‖x‖) := by
    refine (measurable_const.mul ?_).div measurable_norm
    exact ((contDiff_cutTransition.continuous.measurable.comp
      (measurable_norm.div_const R)).pow_const _).mul
      (measurable_const.mul ((measurable_norm.div_const R).pow_const _))
  exact hrad.smul measurable_id

private lemma measurable_scaledCutSource (n : ℕ) (p q ε R : ℝ) :
    Measurable (scaledCutSource n p q ε R) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  let M : ℝ := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q
  have hflux : Measurable (fun t : ℝ ↦ cutFluxDeriv (q / M) (M / q) t / t ^ (n - 1)) := by
    have h1 : Measurable (cutFluxDeriv (q / M) (M / q)) :=
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        contDiff_cutTransition.continuous.measurable).add
        ((measurable_const.mul (measurable_id.pow_const _)).mul (measurable_deriv cutTransition))
    exact h1.div (measurable_id.pow_const _)
  exact measurable_const.mul
    (hflux.comp ((measurable_norm (α := EuclideanSpace ℝ (Fin n))).div_const R))

private lemma scaledCutCollar_lipschitzOn {p c α R δ : ℝ} (hp1 : 1 < p) (hc : 0 < c) (hα : α < 0)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1) :
    LipschitzOnWith ⟨(c * δ ^ (α - 1)) / R, by positivity⟩
      (fun r : ℝ ↦ cutRadProfile p c α (max (r / R) δ)) (Icc 0 R) := by
  let g := cutRadProfile p c α
  let L₁ : ℝ := c * δ ^ (α - 1)
  have hg_lip : ∀ a ∈ Icc δ 1, ∀ b ∈ Icc δ 1, |g a - g b| ≤ L₁ * |a - b| := fun a ha b hb ↦ by
    have hbound : ∀ t ∈ Icc δ 1, ‖cutRadDeriv p c α t‖ ≤ L₁ := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutRadDeriv_nonneg hc.le (hδ.trans_le ht.1).le)]
      exact (cutRadDeriv_le hp1 hc.le (hδ.trans_le ht.1).le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ ht.1 (by linarith)) hc.le)
    simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc δ 1) ↦
        (hasDerivAt_cutRadProfile hp1 c α (hδ.trans_le ht.1)).hasDerivWithinAt)
      hbound (convex_Icc δ 1) hb ha
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hx' : max (x / R) δ ∈ Icc δ 1 :=
    ⟨le_max_right _ _, max_le ((div_le_one hR).mpr hx.2) hδ1.le⟩
  have hy' : max (y / R) δ ∈ Icc δ 1 :=
    ⟨le_max_right _ _, max_le ((div_le_one hR).mpr hy.2) hδ1.le⟩
  calc |g (max (x / R) δ) - g (max (y / R) δ)|
      ≤ L₁ * |max (x / R) δ - max (y / R) δ| := hg_lip _ hx' _ hy'
    _ ≤ L₁ * |x / R - y / R| :=
        mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (by positivity)
    _ = (L₁ / R) * |x - y| := by
        rw [← sub_div, abs_div, abs_of_pos hR]; ring

private lemma scaledCutCollar_deriv_ae {p c α R δ : ℝ} (hp1 : 1 < p) (hR : 0 < R) (_hδ : 0 < δ) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      HasDerivAt (fun t : ℝ ↦ cutRadProfile p c α (max (t / R) δ))
        (if r ≤ δ * R then 0 else R⁻¹ * cutRadDeriv p c α (r / R)) r := by
  have hne : ∀ᵐ r ∂volume.restrict (Ioo 0 R), r ≠ δ * R :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hrδ
  rcases lt_or_gt_of_ne hrδ with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine (hasDerivAt_const r (cutRadProfile p c α δ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s (hs : s < δ * R)
    rw [max_eq_right ((div_le_iff₀ hR).mpr hs.le)]
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hdiv_pos : 0 < r / R := div_pos hr.1 hR
    have hdiv_deriv : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const R⁻¹
    refine (((hasDerivAt_cutRadProfile hp1 c α hdiv_pos).comp r hdiv_deriv).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s (hs : δ * R < s)
    dsimp only [Function.comp_def]
    rw [max_eq_left ((le_div_iff₀ hR).mpr hs.le)]

private lemma memLp_scaledCutProfile_of_sob {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R)
    (hsob : sobolevConjugateExp n p < pPoissonCritExponent n p q + ε) :
    MemLp (scaledCutProfile n p q ε R) (ENNReal.ofReal p) (volume.restrict (ball 0 R)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpn : p < (n : ℝ) := lt_nat_of_one_le_lt_div' hp1 hq1 hqn
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set A : ℝ := sharpnessCoeff n p q ε
  set α : ℝ := sharpnessExp n p q ε
  set c : ℝ := A * α
  have hc : 0 < c := by
    dsimp only [c, A, α]; rw [sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε]
    exact Real.rpow_pos_of_pos (div_pos hq0 (radial_flux_denom_pos' hp1 hq1 hqn hε)) _
  set γ : ℝ := pPoissonCritExponent n p q + ε
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  have hαp : -(n : ℝ) < α * p := by
    have h1 : (n : ℝ) * p < γ * ((n : ℝ) - p) := by
      rwa [sobolevConjugateExp_def, div_lt_iff₀ (sub_pos.mpr hpn)] at hsob
    have h2 : (n : ℝ) * p / γ < (n : ℝ) := by rw [div_lt_iff₀ hγ]; nlinarith [mul_pos hp0 hγ]
    dsimp only [α]; rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε]
    linarith [show (-(n : ℝ) / γ) * p = -((n : ℝ) * p / γ) by ring]
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (ENNReal.ofReal p)
      (volume.restrict (ball 0 R)) := by
    rw [← integrable_norm_rpow_iff (measurable_norm.pow_const α).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    refine ((integrableOn_ballR_norm_rpow_iff hn hR (α * p)).mpr hαp).congr ?_
    filter_upwards [ae_ne_zero_ballR hn R] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le]
  set C0 : ℝ := cutRadProfile p c α (1 / 2) - A * (1 / 2 : ℝ) ^ α
  set K0 : ℝ := |C0| + |cutRadProfile p c α (1 / 2)|
  have hdom_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ |A| * R ^ (-α) * ‖x‖ ^ α + K0)
      (ENNReal.ofReal p) (volume.restrict (ball 0 R)) :=
    (hrpow_mem.const_smul (|A| * R ^ (-α))).add (memLp_const K0)
  refine hdom_mem.mono' (aestronglyMeasurable_scaledCutProfile hn hp1 q ε R hR) ?_
  filter_upwards [ae_ne_zero_ballR hn R, ae_restrict_mem measurableSet_ball] with x hx0 hxball
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have ht0 : 0 < ‖x‖ / R := div_pos hnx hR
  have ht1 : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr (mem_ball_zero_iff.mp hxball).le
  simp only [scaledCutProfile, hx0, ↓reduceIte, Real.norm_eq_abs]
  change |cutRadProfile p c α (‖x‖ / R)| ≤ |A| * R ^ (-α) * ‖x‖ ^ α + K0
  rcases le_or_gt (‖x‖ / R) (1 / 2) with hle | hgt
  · rw [cutRadProfile_eq_of_le hp1 hq1 hqn hε ht0 hle]
    have hrpow_eq : (‖x‖ / R) ^ α = R ^ (-α) * ‖x‖ ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hnx.le (inv_nonneg.mpr hR.le),
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, mul_comm]
    calc |A * (‖x‖ / R) ^ α + C0|
        ≤ |A * (‖x‖ / R) ^ α| + |C0| := abs_add_le _ _
      _ = |A| * R ^ (-α) * ‖x‖ ^ α + |C0| := by
          rw [abs_mul, hrpow_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR (-α)),
            abs_of_pos (Real.rpow_pos_of_pos hnx α)]; ring
      _ ≤ |A| * R ^ (-α) * ‖x‖ ^ α + K0 := by linarith [abs_nonneg (cutRadProfile p c α (1 / 2))]
  · have hmono : cutRadProfile p c α (1 / 2) ≤ cutRadProfile p c α (‖x‖ / R) :=
      cutRadProfile_mono hp1 hc.le (by norm_num) hgt.le
    have hnp : cutRadProfile p c α (‖x‖ / R) ≤ 0 := cutRadProfile_nonpos hp1 hc.le ht0 ht1
    have habs : |cutRadProfile p c α (‖x‖ / R)| ≤ |cutRadProfile p c α (1 / 2)| := by
      rw [abs_of_nonpos hnp,
        abs_of_nonpos (cutRadProfile_nonpos hp1 hc.le (by norm_num) (by norm_num))]
      linarith
    have hnn : 0 ≤ |A| * R ^ (-α) * ‖x‖ ^ α := by positivity
    have hC0_nn : 0 ≤ |C0| := abs_nonneg _
    linarith

private lemma memLp_scaledCutGrad_of_sob {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R)
    (hsob : sobolevConjugateExp n p < pPoissonCritExponent n p q + ε) :
    MemLp (scaledCutGrad n p q ε R) (ENNReal.ofReal p) (volume.restrict (ball 0 R)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpn : p < (n : ℝ) := lt_nat_of_one_le_lt_div' hp1 hq1 hqn
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  set α : ℝ := sharpnessExp n p q ε
  set c : ℝ := sharpnessCoeff n p q ε * sharpnessExp n p q ε
  have hc : 0 < c := by
    dsimp only [c, α]; rw [sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε]
    exact Real.rpow_pos_of_pos (div_pos hq0 (radial_flux_denom_pos' hp1 hq1 hqn hε)) _
  set γ : ℝ := pPoissonCritExponent n p q + ε
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  have hα_sub : -(n : ℝ) < (α - 1) * p := by
    have h1 : (n : ℝ) * p < γ * ((n : ℝ) - p) := by
      rwa [sobolevConjugateExp_def, div_lt_iff₀ (sub_pos.mpr hpn)] at hsob
    have h2 : (n : ℝ) * p / γ < (n : ℝ) - p := (div_lt_iff₀ hγ).mpr (by linarith)
    dsimp only [α]; rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε]
    linarith [show (-(n : ℝ) / γ - 1) * p = -((n : ℝ) * p / γ) - p by ring]
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (α - 1)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 R)) := by
    rw [← integrable_norm_rpow_iff (measurable_norm.pow_const _).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    refine ((integrableOn_ballR_norm_rpow_iff hn hR ((α - 1) * p)).mpr hα_sub).congr ?_
    filter_upwards [ae_ne_zero_ballR hn R] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le]
  refine (hrpow_mem.const_smul (c * R ^ (-α))).mono'
    (measurable_scaledCutGrad n p q ε R).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_ballR hn R] with x hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp only [scaledCutGrad, hx0, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  change ‖((R⁻¹ * cutRadDeriv p c α (‖x‖ / R)) / ‖x‖) • x‖ ≤ c * R ^ (-α) * ‖x‖ ^ (α - 1)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg (inv_nonneg.mpr hR.le)
    (cutRadDeriv_nonneg hc.le (div_nonneg hnx.le hR.le))) hnx.le),
    div_mul_cancel₀ _ hnx.ne']
  calc R⁻¹ * cutRadDeriv p c α (‖x‖ / R)
      ≤ R⁻¹ * (c * (‖x‖ / R) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (cutRadDeriv_le hp1 hc.le (div_nonneg hnx.le hR.le))
            (inv_nonneg.mpr hR.le)
    _ = c * R ^ (-α) * ‖x‖ ^ (α - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hnx.le (inv_nonneg.mpr hR.le),
          Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_neg_one R]
        calc R ^ (-1 : ℝ) * (c * (‖x‖ ^ (α - 1) * R ^ (-(α - 1))))
            = c * (R ^ (-1 : ℝ) * R ^ (-(α - 1))) * ‖x‖ ^ (α - 1) := by ring
          _ = c * R ^ (-α) * ‖x‖ ^ (α - 1) := by
                rw [← Real.rpow_add hR, show (-1 : ℝ) + -(α - 1) = -α by ring]

private lemma not_memLp_scaledCutProfile {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R) :
    ¬ MemLp (scaledCutProfile n p q ε R) (ENNReal.ofReal (pPoissonCritExponent n p q + ε))
      (volume.restrict (ball 0 R)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  set γ : ℝ := pPoissonCritExponent n p q + ε
  set A : ℝ := sharpnessCoeff n p q ε
  set α : ℝ := sharpnessExp n p q ε
  set c : ℝ := A * α
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  have hA_ne : A ≠ 0 := (sharpnessCoeff_neg hp1 hq1 hqn hε).ne
  have hAR_ne : A * R ^ (-α) ≠ 0 := mul_ne_zero hA_ne (Real.rpow_pos_of_pos hR (-α)).ne'
  set C0 : ℝ := cutRadProfile p c α (1 / 2) - A * (1 / 2 : ℝ) ^ α
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  intro hmem
  have hmem_half : MemLp (scaledCutProfile n p q ε R) (ENNReal.ofReal γ)
      (volume.restrict (ball 0 (R / 2))) :=
    hmem.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (ENNReal.ofReal γ)
      (volume.restrict (ball 0 (R / 2))) := by
    refine ((hmem_half.sub (memLp_const C0)).const_smul (A * R ^ (-α))⁻¹).ae_eq ?_
    filter_upwards [ae_ne_zero_ballR hn (R / 2), ae_restrict_mem measurableSet_ball]
      with x hx0 hxball
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle : ‖x‖ / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith [mem_ball_zero_iff.mp hxball])
    have hrpow_eq : (‖x‖ / R) ^ α = R ^ (-α) * ‖x‖ ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow hnx.le (inv_nonneg.mpr hR.le),
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, mul_comm]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, scaledCutProfile, hx0, ↓reduceIte]
    change (A * R ^ (-α))⁻¹ * (cutRadProfile p c α (‖x‖ / R) - C0) = ‖x‖ ^ α
    rw [cutRadProfile_eq_of_le hp1 hq1 hqn hε (div_pos hnx hR) hle, hrpow_eq]
    field_simp [hAR_ne]; ring
  have hint := hrpow_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hγ).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hγ.le] at hint
  have hint_neg_n : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (-(n : ℝ)))
      (ball 0 (R / 2)) volume := hint.congr (by
    filter_upwards [ae_ne_zero_ballR hn (R / 2)] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmul : α * γ = -(n : ℝ) := by
      dsimp only [α, γ]; rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε, div_mul_cancel₀ _ hγ.ne']
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le, hmul])
  exact lt_irrefl (-(n : ℝ)) ((integrableOn_ballR_norm_rpow_iff hn (half_pos hR)
    (-(n : ℝ))).mp hint_neg_n)

private lemma memLp_scaledCutSource {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R) :
    MemLp (scaledCutSource n p q ε R) (ENNReal.ofReal q) (volume.restrict (ball 0 R)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, hn0, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set ℓ : ℝ := sharpnessShift n p q ε
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + ℓ * q
  have hM : 0 < M := radial_flux_denom_pos' hp1 hq1 hqn hε
  set K : ℝ := q / M
  set β : ℝ := M / q
  have hKβ : K * β = 1 := by dsimp only [K, β]; field_simp [hq0.ne', hM.ne']
  set s : ℝ := ℓ - (n : ℝ) / q
  have hsq : -(n : ℝ) < s * q := by
    have : s * q = ℓ * q - (n : ℝ) := by dsimp only [s]; field_simp [hq0.ne']
    linarith [mul_pos (sharpnessShift_pos hp1 hq0 hqn hε) hq0]
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) (ENNReal.ofReal q)
      (volume.restrict (ball 0 R)) := by
    rw [← integrable_norm_rpow_iff (measurable_norm.pow_const s).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
    refine ((integrableOn_ballR_norm_rpow_iff hn hR (s * q)).mpr hsq).congr ?_
    filter_upwards [ae_ne_zero_ballR hn R] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le]
  let g_mid : ℝ → ℝ := fun t ↦ cutFluxDeriv K β t / t ^ (n - 1)
  have hg_cont : ContinuousOn g_mid (Icc (1 / 2) 1) := by
    refine ContinuousOn.div ?_ ((continuous_pow _).continuousOn) fun t ht ↦
      pow_ne_zero _ (by linarith [ht.1] : t ≠ 0)
    have ht0 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, t ≠ 0 := fun t ht ↦ by linarith [ht.1]
    exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ht0 t ht))).mul
      contDiff_cutTransition.continuous.continuousOn).add
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ht0 t ht))).mul
        (contDiff_cutTransition.continuous_deriv (by simp)).continuousOn)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hdom_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
      R ^ (-p - s) * ‖x‖ ^ s + R ^ (-p) * max B 0) (ENNReal.ofReal q)
      (volume.restrict (ball 0 R)) :=
    (hrpow_mem.const_smul (R ^ (-p - s))).add (memLp_const _)
  refine hdom_mem.mono' (measurable_scaledCutSource n p q ε R).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_ballR hn R, ae_restrict_mem measurableSet_ball] with x hx0 hxball
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hxball
  have ht0 : 0 < ‖x‖ / R := div_pos hnx hR
  simp only [scaledCutSource, hx0, ↓reduceIte, hxR, Real.norm_eq_abs]
  change |-R ^ (-p) * (cutFluxDeriv K β (‖x‖ / R) / (‖x‖ / R) ^ (n - 1))| ≤
    R ^ (-p - s) * ‖x‖ ^ s + R ^ (-p) * max B 0
  rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hR (-p))]
  rcases le_or_gt (‖x‖ / R) (1 / 2) with hle | hgt
  · have hcut : cutFluxDeriv K β (‖x‖ / R) / (‖x‖ / R) ^ (n - 1) = (‖x‖ / R) ^ s := by
      dsimp only [cutFluxDeriv]
      rw [cutTransition_eq_one hle, deriv_cutTransition_eq_zero_of_le hle, hKβ, one_mul, mul_one,
        mul_zero, add_zero, ← Real.rpow_natCast (‖x‖ / R) (n - 1), ← Real.rpow_sub ht0,
        Nat.cast_sub hn, Nat.cast_one]
      congr 1; dsimp only [β, M, s]; field_simp [hq0.ne']; ring
    rw [hcut, abs_of_pos (Real.rpow_pos_of_pos ht0 s)]
    have heq : R ^ (-p) * (‖x‖ / R) ^ s = R ^ (-p - s) * ‖x‖ ^ s := by
      rw [div_eq_mul_inv, Real.mul_rpow hnx.le (inv_nonneg.mpr hR.le),
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
        show -p - s = (-p) + (-s) by ring, Real.rpow_add hR]
      ring
    rw [heq]; linarith [mul_nonneg (Real.rpow_nonneg hR.le (-p)) (le_max_right B 0)]
  · have hbd : |cutFluxDeriv K β (‖x‖ / R) / (‖x‖ / R) ^ (n - 1)| ≤ max B 0 :=
      (hB (‖x‖ / R) ⟨hgt.le, (div_le_one hR).mpr hxR.le⟩).trans (le_max_left _ _)
    have hnn : 0 ≤ R ^ (-p - s) * ‖x‖ ^ s := by positivity
    linarith [mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hR.le (-p))]

private lemma pLaplaceVec_scaledCutGrad_eq {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p)
    (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) :
    pLaplaceVec p (scaledCutGrad n p q ε R x) =
      (R ^ (-(p - 1)) * cutTransition (‖x‖ / R) *
        (q / ((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q)) *
        (‖x‖ / R) ^ (sharpnessShift n p q ε - (n : ℝ) / q + 1) / ‖x‖) • x := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have ht0 : 0 < ‖x‖ / R := div_pos hnx hR
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q
  have hM : 0 < M := radial_flux_denom_pos' hp1 hq1 hqn hε
  set c : ℝ := sharpnessCoeff n p q ε * sharpnessExp n p q ε
  have hc_eq : c = (q / M) ^ (1 / (p - 1)) := sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε
  have hc_pos : 0 < c := by rw [hc_eq]; exact Real.rpow_pos_of_pos (div_pos hq0 hM) _
  have hc_pow : c ^ (p - 1) = q / M := by
    rw [hc_eq, ← Real.rpow_mul (div_pos hq0 hM).le, one_div_mul_cancel hp1_sub.ne', Real.rpow_one]
  set α : ℝ := sharpnessExp n p q ε
  set a : ℝ := R⁻¹ * cutRadDeriv p c α (‖x‖ / R)
  have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hR.le) (cutRadDeriv_nonneg hc_pos.le ht0.le)
  have hpow_eta : (cutTransition (‖x‖ / R) ^ (1 / (p - 1))) ^ (p - 1) =
      cutTransition (‖x‖ / R) := by
    rw [← Real.rpow_mul (cutTransition_nonneg _), one_div_mul_cancel hp1_sub.ne', Real.rpow_one]
  have ha_pow : a ^ (p - 1) =
      R ^ (-(p - 1)) * cutTransition (‖x‖ / R) * (q / M) *
        (‖x‖ / R) ^ (sharpnessShift n p q ε - (n : ℝ) / q + 1) := by
    have hexp : (α - 1) * (p - 1) = sharpnessShift n p q ε - (n : ℝ) / q + 1 := by
      dsimp only [α]; rw [sharpnessExp_def]; field_simp [hp1_sub.ne', hq0.ne']; ring
    dsimp only [a, cutRadDeriv]
    rw [Real.mul_rpow (inv_nonneg.mpr hR.le)
        (mul_nonneg (Real.rpow_nonneg (cutTransition_nonneg _) _)
          (mul_nonneg hc_pos.le (Real.rpow_nonneg ht0.le _))),
      Real.mul_rpow (Real.rpow_nonneg (cutTransition_nonneg _) _)
        (mul_nonneg hc_pos.le (Real.rpow_nonneg ht0.le _)),
      Real.mul_rpow hc_pos.le (Real.rpow_nonneg ht0.le _),
      Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      hpow_eta, hc_pow, ← Real.rpow_mul ht0.le, hexp]; ring
  simp only [scaledCutGrad, hx0, ↓reduceIte]
  change pLaplaceVec p ((a / ‖x‖) • x) = _
  rw [pLaplaceVec_smul_of_nonneg hp1 (div_nonneg ha_nn hnx.le) x, pLaplaceVec_def, smul_smul,
    Real.div_rpow ha_nn hnx.le, ha_pow]
  have hnorm_pow : ‖x‖ ^ (p - 2) / ‖x‖ ^ (p - 1) = ‖x‖⁻¹ := by
    rw [← Real.rpow_sub hnx, show p - 2 - (p - 1) = -1 by ring, Real.rpow_neg_one]
  congr 1; rw [div_mul_comm, hnorm_pow, mul_comm, ← div_eq_mul_inv]

private lemma integral_pLaplaceVec_scaledCutGrad_eq {n : ℕ} {p q ε R : ℝ} (hp1 : 1 < p)
    (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in ball 0 R, ⟪pLaplaceVec p (scaledCutGrad n p q ε R x), ∇ ψ x⟫_ℝ =
      ∫ x in ball 0 R, scaledCutSource n p q ε R x * ψ x := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, hn0, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  let E := EuclideanSpace ℝ (Fin n)
  set ℓ : ℝ := sharpnessShift n p q ε
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + ℓ * q
  have hM : 0 < M := radial_flux_denom_pos' hp1 hq1 hqn hε
  set K : ℝ := q / M
  set β : ℝ := M / q
  have hβ : 0 < β := div_pos hM hq0
  have hKβ : K * β = 1 := by dsimp only [K, β]; field_simp [hq0.ne', hM.ne']
  let F₁ : E → ℝ := (ball (0 : E) R).indicator
    fun x ↦ ⟪pLaplaceVec p (scaledCutGrad n p q ε R x), ∇ ψ x⟫_ℝ
  let F₂ : E → ℝ := (ball (0 : E) R).indicator fun x ↦ scaledCutSource n p q ε R x * ψ x
  have hgradψ_cont : Continuous (fun x : E ↦ ∇ ψ x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hdom_ball : ∀ {G : Type} [NormedAddCommGroup G] {g : E → ℝ} {h : E → G} {w : E → ℝ},
      IntegrableOn g (ball (0 : E) R) volume → Continuous h →
      AEStronglyMeasurable w (volume.restrict (ball (0 : E) R)) →
      (∀ x, ‖w x‖ ≤ |g x| * ‖h x‖) → IntegrableOn w (ball (0 : E) R) volume := by
    intro G _ g h w hg hh hwm hle
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hh.continuousOn
    refine (hg.norm.const_mul (max C 0)).mono' hwm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, mul_comm (max C 0)]
    exact (hle x).trans (mul_le_mul_of_nonneg_left
      ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)) (abs_nonneg _))
  have hs_pos : -(n : ℝ) < ℓ - (n : ℝ) / q + 1 := by
    linarith [div_le_self hn0.le hq1, sharpnessShift_pos hp1 hq0 hqn hε]
  have hflux_intOn : IntegrableOn (fun x : E ↦ pLaplaceVec p (scaledCutGrad n p q ε R x))
      (ball 0 R) volume := by
    have hdom := ((integrableOn_ballR_norm_rpow_iff hn hR _).mpr hs_pos).const_mul
      (R ^ (-(p - 1)) * K * R ^ (-(ℓ - (n : ℝ) / q + 1)))
    have hmeas := (continuous_pLaplaceVec hp1).measurable.comp (measurable_scaledCutGrad n p q ε R)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero_ballR hn R] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [pLaplaceVec_scaledCutGrad_eq hp1 hq1 hqn hε hR hx0, norm_smul, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _)
        (cutTransition_nonneg _)) (div_pos hq0 hM).le)
        (Real.rpow_nonneg (div_nonneg hnx.le hR.le) _)) hnx.le),
      div_mul_cancel₀ _ hnx.ne']
    have hrpow : (‖x‖ / R) ^ (ℓ - (n : ℝ) / q + 1) =
        R ^ (-(ℓ - (n : ℝ) / q + 1)) * ‖x‖ ^ (ℓ - (n : ℝ) / q + 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow hnx.le (inv_nonneg.mpr hR.le),
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, mul_comm]
    have hle1 := cutTransition_le_one (‖x‖ / R)
    rw [hrpow]
    calc R ^ (-(p - 1)) * cutTransition (‖x‖ / R) * K *
          (R ^ (-(ℓ - (n : ℝ) / q + 1)) * ‖x‖ ^ (ℓ - (n : ℝ) / q + 1))
        ≤ R ^ (-(p - 1)) * 1 * K *
          (R ^ (-(ℓ - (n : ℝ) / q + 1)) * ‖x‖ ^ (ℓ - (n : ℝ) / q + 1)) := by gcongr
      _ = R ^ (-(p - 1)) * K * R ^ (-(ℓ - (n : ℝ) / q + 1)) * ‖x‖ ^ (ℓ - (n : ℝ) / q + 1) := by
            ring
  have hF₁_intOn : IntegrableOn F₁ (ball (0 : E) R) volume := by
    refine hdom_ball hflux_intOn.norm hgradψ_cont ?_ fun x ↦ ?_
    · refine ((hflux_intOn.aestronglyMeasurable.inner hgradψ_cont.aestronglyMeasurable).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [F₁, indicator_of_mem hx]
    · dsimp only [F₁]; by_cases hx : x ∈ ball (0 : E) R
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_norm]
        exact abs_real_inner_le_norm _ _
      · rw [indicator_of_notMem hx, norm_zero]; positivity
  have hF₂_intOn : IntegrableOn F₂ (ball (0 : E) R) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hsrc :=
      (memLp_scaledCutSource hp1 hq1 hqn hε hR).integrable (ENNReal.one_le_ofReal.mpr hq1)
    refine hdom_ball hsrc hψ.continuous ?_ fun x ↦ ?_
    · refine ((hsrc.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [F₂, indicator_of_mem hx]
    · dsimp only [F₂]; by_cases hx : x ∈ ball (0 : E) R
      · rw [indicator_of_mem hx]; simp [norm_mul]
      · rw [indicator_of_notMem hx, norm_zero]; positivity
  have hF₁_eq : ∫ x in ball 0 R, ⟪pLaplaceVec p (scaledCutGrad n p q ε R x), ∇ ψ x⟫_ℝ =
      ∫ x in ball 0 R, F₁ x :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp [F₁, indicator_of_mem hx]
  have hF₂_eq : ∫ x in ball 0 R, scaledCutSource n p q ε R x * ψ x =
      ∫ x in ball 0 R, F₂ x :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp [F₂, indicator_of_mem hx]
  rw [hF₁_eq, hF₂_eq,
    setIntegral_ballR_eq_toSphere_Ioc hn hR hF₁_intOn
      (fun x hx ↦ by simp [F₁, indicator_of_notMem hx]),
    setIntegral_ballR_eq_toSphere_Ioc hn hR hF₂_intOn
      (fun x hx ↦ by simp [F₂, indicator_of_notMem hx])]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm_r : ∀ {r : ℝ}, 0 < r → ‖r • (θ : E)‖ = r := fun hr0 ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ_norm, mul_one]
  let ψ_r : ℝ → ℝ := fun r ↦ ψ (r • (θ : E))
  let ψ'_r : ℝ → ℝ := fun r ↦ fderiv ℝ ψ (r • (θ : E)) (θ : E)
  have hψr_cont : Continuous ψ_r := hψ.continuous.comp (continuous_id.smul continuous_const)
  have hψr'_cont : Continuous ψ'_r := ((hψ.continuous_fderiv (by simp)).comp
    (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hψr_deriv : ∀ r : ℝ, HasDerivAt ψ_r (ψ'_r r) r := fun r ↦
    ((hψ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const (θ : E))
  let fluxR : ℝ → ℝ := fun r ↦ R ^ (n - p) * (K * (r / R) ^ β * cutTransition (r / R))
  let fluxR' : ℝ → ℝ := fun r ↦ R ^ (n - p - 1) * cutFluxDeriv K β (r / R)
  have hfluxR_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt fluxR (fluxR' r) r := fun r hr ↦ by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const R⁻¹
    have hpow : HasDerivAt (fun t : ℝ ↦ (t / R) ^ β) (β * (r / R) ^ (β - 1) * R⁻¹) r :=
      (hdiv.rpow_const (Or.inl (div_pos hr.1 hR).ne')).congr_deriv (by ring)
    have heta : HasDerivAt (fun t : ℝ ↦ cutTransition (t / R))
        (deriv cutTransition (r / R) * R⁻¹) r :=
      ((contDiff_cutTransition.differentiable (by simp) _).hasDerivAt).comp r hdiv
    have hmul := ((hpow.const_mul K).mul heta).const_mul (R ^ ((n : ℝ) - p))
    refine hmul.congr_deriv ?_
    dsimp only [fluxR', cutFluxDeriv]
    rw [show (n : ℝ) - p - 1 = ((n : ℝ) - p) + (-1 : ℝ) by ring, Real.rpow_add hR,
      Real.rpow_neg_one R]
    ring
  have hpt₁ : ∀ r ∈ Ioo (0 : ℝ) R, r ^ (n - 1) * F₁ (r • (θ : E)) = fluxR r * ψ'_r r := by
    intro r hr
    have hmem : r • (θ : E) ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff, hnorm_r hr.1]; exact hr.2
    have hne0 : r • (θ : E) ≠ 0 := norm_ne_zero_iff.mp ((hnorm_r hr.1).trans_ne hr.1.ne')
    have hexp_β : ((n - 1 : ℕ) : ℝ) + (ℓ - (n : ℝ) / q + 1) = β := by
      rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [β, M]; field_simp [hq0.ne']; ring
    dsimp only [F₁]
    rw [indicator_of_mem hmem, pLaplaceVec_scaledCutGrad_eq hp1 hq1 hqn hε hR hne0, hnorm_r hr.1,
      smul_smul, real_inner_smul_left, real_inner_comm, inner_gradient_left]
    dsimp only [ψ'_r, M, ℓ]
    have hr_div : r ^ (n - 1) * (r / R) ^ (sharpnessShift n p q ε - (n : ℝ) / q + 1) =
        R ^ ((n : ℝ) - 1) * (r / R) ^ β := by
      rw [← Real.rpow_natCast r (n - 1)]
      conv_lhs =>
        lhs; lhs
        rw [show r = R * (r / R) by field_simp [hR.ne']]
      rw [Real.mul_rpow hR.le (div_nonneg hr.1.le hR.le), mul_assoc,
        ← Real.rpow_add (div_pos hr.1 hR)]
      have hexp_β' : ((n - 1 : ℕ) : ℝ) + (sharpnessShift n p q ε - (n : ℝ) / q + 1) = β :=
        hexp_β
      rw [hexp_β', Nat.cast_sub hn, Nat.cast_one]
    have hR_exp : R ^ ((n : ℝ) - 1) * R ^ (-(p - 1)) = R ^ ((n : ℝ) - p) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    have hstep : r ^ (n - 1) * (R ^ (-(p - 1)) * cutTransition (r / R) *
        (q / ((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q)) *
        (r / R) ^ (sharpnessShift n p q ε - (n : ℝ) / q + 1) / r * r *
        fderiv ℝ ψ (r • (θ : E)) (θ : E)) =
        (R ^ (-(p - 1)) * (r ^ (n - 1) *
          (r / R) ^ (sharpnessShift n p q ε - (n : ℝ) / q + 1))) *
          cutTransition (r / R) * K * fderiv ℝ ψ (r • (θ : E)) (θ : E) := by
      dsimp only [K, M, ℓ]; field_simp [hr.1.ne']
    rw [hstep, hr_div]
    dsimp only [fluxR]
    calc (R ^ (-(p - 1)) * (R ^ ((n : ℝ) - 1) * (r / R) ^ β)) *
          cutTransition (r / R) * K * fderiv ℝ ψ (r • (θ : E)) (θ : E)
        = (R ^ ((n : ℝ) - 1) * R ^ (-(p - 1))) *
            (K * (r / R) ^ β * cutTransition (r / R)) *
            fderiv ℝ ψ (r • (θ : E)) (θ : E) := by ring
      _ = R ^ ((n : ℝ) - p) * (K * (r / R) ^ β * cutTransition (r / R)) *
            fderiv ℝ ψ (r • (θ : E)) (θ : E) := by rw [hR_exp]
  have hpt₂ : ∀ r ∈ Ioo (0 : ℝ) R, r ^ (n - 1) * F₂ (r • (θ : E)) = -(fluxR' r * ψ_r r) := by
    intro r hr
    have hmem : r • (θ : E) ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff, hnorm_r hr.1]; exact hr.2
    have hne0 : r • (θ : E) ≠ 0 := norm_ne_zero_iff.mp ((hnorm_r hr.1).trans_ne hr.1.ne')
    dsimp only [F₂, scaledCutSource, ψ_r]
    simp only [indicator_of_mem hmem, hne0, ↓reduceIte, hnorm_r hr.1, hr.2]
    change r ^ (n - 1) * ((-R ^ (-p) * (cutFluxDeriv K β (r / R) / (r / R) ^ (n - 1))) *
      ψ (r • (θ : E))) = -(fluxR' r * ψ (r • (θ : E)))
    have hrpow : r ^ (n - 1) / (r / R) ^ (n - 1) = R ^ (n - 1) := by
      rw [div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.1.ne')]
    have hR_exp : R ^ (n - 1) * R ^ (-p) = R ^ ((n : ℝ) - p - 1) := by
      rw [← Real.rpow_natCast R (n - 1), ← Real.rpow_add hR, Nat.cast_sub hn, Nat.cast_one]
      congr 1; ring
    dsimp only [fluxR']
    calc r ^ (n - 1) * ((-R ^ (-p) * (cutFluxDeriv K β (r / R) / (r / R) ^ (n - 1))) *
          ψ (r • (θ : E)))
        = -((r ^ (n - 1) / (r / R) ^ (n - 1) * R ^ (-p)) * cutFluxDeriv K β (r / R) *
            ψ (r • (θ : E))) := by ring
      _ = -(R ^ ((n : ℝ) - p - 1) * cutFluxDeriv K β (r / R) * ψ (r • (θ : E))) := by
            rw [hrpow, hR_exp]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hpt₁]
  symm
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hpt₂]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
  symm
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
  let g₁ : ℝ → ℝ := fun r ↦ fluxR' r * ψ_r r
  let g₂ : ℝ → ℝ := fun r ↦ fluxR r * ψ'_r r
  let H : ℝ → ℝ := fun r ↦ fluxR r * ψ_r r
  have hH_cont : ContinuousOn H (Icc 0 R) := by
    have hflux_cont : ContinuousOn fluxR (Icc 0 R) := by
      refine continuousOn_const.mul ((continuousOn_const.mul ?_).mul
        (contDiff_cutTransition.continuous.comp (continuous_id.div_const R)).continuousOn)
      exact (continuous_id.div_const R).continuousOn.rpow_const fun _ _ ↦ Or.inr hβ.le
    exact hflux_cont.mul hψr_cont.continuousOn
  have hH_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt H (g₁ r + g₂ r) r := fun r hr ↦
    (hfluxR_deriv r hr).mul (hψr_deriv r)
  have hg₂_int : IntervalIntegrable g₂ volume 0 R := by
    have hcont : ContinuousOn g₂ (Icc 0 R) :=
      (continuousOn_const.mul ((continuousOn_const.mul
        ((continuous_id.div_const R).continuousOn.rpow_const fun _ _ ↦ Or.inr hβ.le)).mul
        (contDiff_cutTransition.continuous.comp
          (continuous_id.div_const R)).continuousOn)).mul hψr'_cont.continuousOn
    exact (hcont.mono (by rw [uIcc_of_le hR.le])).intervalIntegrable
  have hg₁_int : IntervalIntegrable g₁ volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψr_cont.continuousOn
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_cutTransition.continuous_deriv (by simp)).continuousOn
    let D : ℝ := R ^ ((n : ℝ) - p - 1) * max Cψ 0
    have hdom1 : IntegrableOn (fun r : ℝ ↦ D * (r / R) ^ (β - 1)) (Ioc 0 R) volume := by
      have hint_rpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (β - 1)) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)
      have hint_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint_rpow
      refine IntegrableOn.congr_fun (hint_on.const_mul (D * R ^ (-(β - 1))))
        (fun r hr ↦ ?_) measurableSet_Ioc
      rw [div_eq_mul_inv, Real.mul_rpow hr.1.le (inv_nonneg.mpr hR.le),
        Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
      ring
    have hdom2 : IntegrableOn (fun r : ℝ ↦ D * (K * (r / R) ^ β * max Cd 0))
        (Ioc 0 R) volume := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul ((continuousOn_const.mul
        ((continuous_id.div_const R).continuousOn.rpow_const fun _ _ ↦ Or.inr hβ.le)).mul
        continuousOn_const)
    have hmeas_g₁ : AEStronglyMeasurable g₁ (volume.restrict (Ioc 0 R)) := by
      have hm_flux : Measurable fluxR' :=
        measurable_const.mul
          (((measurable_const.mul ((measurable_id.div_const R).pow_const _)).mul
            (contDiff_cutTransition.continuous.measurable.comp (measurable_id.div_const R))).add
            ((measurable_const.mul ((measurable_id.div_const R).pow_const _)).mul
              ((measurable_deriv cutTransition).comp (measurable_id.div_const R))))
      exact (hm_flux.mul hψr_cont.measurable).aestronglyMeasurable
    refine (hdom1.add hdom2).mono' hmeas_g₁ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrR : r / R ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1.le hR.le, (div_le_one hR).mpr hr.2⟩
    have hψ_bd : |ψ_r r| ≤ max Cψ 0 := (hCψ r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
    have hd_bd : |deriv cutTransition (r / R)| ≤ max Cd 0 :=
      (hCd (r / R) hrR).trans (le_max_left _ _)
    dsimp only [g₁, fluxR', cutFluxDeriv]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
    have hK_nn : 0 ≤ K := (div_pos hq0 hM).le
    have hcut_bd : |K * β * (r / R) ^ (β - 1) * cutTransition (r / R) +
        K * (r / R) ^ β * deriv cutTransition (r / R)| ≤
        (r / R) ^ (β - 1) + K * (r / R) ^ β * max Cd 0 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, hKβ, one_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hr.1 hR) _),
          abs_of_nonneg (cutTransition_nonneg _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) _)
          (cutTransition_le_one _)
      · rw [abs_mul, abs_mul, abs_of_nonneg hK_nn,
          abs_of_pos (Real.rpow_pos_of_pos (div_pos hr.1 hR) _)]
        exact mul_le_mul_of_nonneg_left hd_bd
          (mul_nonneg hK_nn (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) _))
    have hfac : 0 ≤ R ^ ((n : ℝ) - p - 1) * ((r / R) ^ (β - 1) +
        K * (r / R) ^ β * max Cd 0) :=
      mul_nonneg (Real.rpow_nonneg hR.le _) (add_nonneg
        (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) _)
        (mul_nonneg (mul_nonneg hK_nn (Real.rpow_nonneg (div_nonneg hr.1.le hR.le) _))
          (le_max_right _ _)))
    calc R ^ ((n : ℝ) - p - 1) * |K * β * (r / R) ^ (β - 1) * cutTransition (r / R) +
            K * (r / R) ^ β * deriv cutTransition (r / R)| * |ψ_r r|
        ≤ R ^ ((n : ℝ) - p - 1) * ((r / R) ^ (β - 1) + K * (r / R) ^ β * max Cd 0) *
            max Cψ 0 := mul_le_mul (mul_le_mul_of_nonneg_left hcut_bd (Real.rpow_nonneg hR.le _))
              hψ_bd (abs_nonneg _) hfac
      _ = D * (r / R) ^ (β - 1) + D * (K * (r / R) ^ β * max Cd 0) := by
          dsimp only [D]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    hH_cont hH_deriv (hg₁_int.add hg₂_int)
  have hH0 : H 0 = 0 := by
    dsimp only [H, fluxR]
    rw [zero_div, Real.zero_rpow hβ.ne', mul_zero, zero_mul, mul_zero, zero_mul]
  have hH1 : H R = 0 := by
    dsimp only [H, fluxR]
    rw [div_self hR.ne', cutTransition_eq_zero (by norm_num), mul_zero, mul_zero, zero_mul]
  rw [hH1, hH0, sub_self, intervalIntegral.integral_add hg₁_int hg₂_int] at hftc
  rw [intervalIntegral.integral_neg]; linarith

private lemma exists_scaledCutSol_w1p0 {n : ℕ} {p q ε R : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (hR : 0 < R)
    (hsob : sobolevConjugateExp n p < pPoissonCritExponent n p q + ε) :
    ∃ u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (ENNReal.ofReal p),
      (W1p.value (u : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (ENNReal.ofReal p))
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
        scaledCutProfile n p q ε R) ∧
      (W1p.gradient (u : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (ENNReal.ofReal p))
        =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
        scaledCutGrad n p q ε R) ∧
      ¬ MemLp (W1p.value (u : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (ENNReal.ofReal p)))
        (ENNReal.ofReal (pPoissonCritExponent n p q + ε))
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) ∧
      MemLp (scaledCutSource n p q ε R) (ENNReal.ofReal q)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
            ⟪pLaplaceVec p (W1p.gradient (u : W1p volume
              ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩
              (ENNReal.ofReal p)) x), ∇ ψ x⟫_ℝ =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, scaledCutSource n p q ε R x * ψ x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds' hp1 hq0 hqn
  set α : ℝ := sharpnessExp n p q ε
  set c : ℝ := sharpnessCoeff n p q ε * sharpnessExp n p q ε
  have hc : 0 < c := by
    dsimp only [c]; rw [sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε]
    exact Real.rpow_pos_of_pos (div_pos hq0 (radial_flux_denom_pos' hp1 hq1 hqn hε)) _
  have hα : α < 0 := sharpnessExp_neg hp1 hq0 hqn hε
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
  have hu_mem := memLp_scaledCutProfile_of_sob hp1 hq1 hqn hε hR hsob
  have hg_mem := memLp_scaledCutGrad_of_sob hp1 hq1 hqn hε hR hsob
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_lt1 : ∀ k, δ k < 1 := fun k ↦ by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply, δ]; push_cast; ring
  have hzero : ∀ k, cutRadProfile p c α (max (R / R) (δ k)) = 0 := fun k ↦ by
    rw [div_self hR.ne', max_eq_left (hδ_lt1 k).le, cutRadProfile_self]
  let uk : ℕ → W1p0 volume B (ENNReal.ofReal p) := fun k ↦
    radialW1p0OfLipschitz hn hR ENNReal.ofReal_ne_top
      (scaledCutCollar_lipschitzOn hp1 hc hα hR (hδ_pos k) (hδ_lt1 k)) (hzero k)
      (scaledCutCollar_deriv_ae hp1 hR (hδ_pos k))
  have huk_val : ∀ k, W1p.value (uk k : W1p volume B (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ cutRadProfile p c α (max (‖x‖ / R) (δ k)) :=
    fun k ↦ value_radialW1p0OfLipschitz_ae (p := ENNReal.ofReal p) hn hR ENNReal.ofReal_ne_top _ _ _
  have huk_grad : ∀ k, W1p.gradient (uk k : W1p volume B (ENNReal.ofReal p))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦
        if ‖x‖ ≤ δ k * R then 0 else scaledCutGrad n p q ε R x := fun k ↦ by
    filter_upwards [gradient_radialW1p0OfLipschitz_ae (p := ENNReal.ofReal p)
      hn hR ENNReal.ofReal_ne_top
      (scaledCutCollar_lipschitzOn hp1 hc hα hR (hδ_pos k) (hδ_lt1 k)) (hzero k)
      (scaledCutCollar_deriv_ae hp1 hR (hδ_pos k)), ae_ne_zero_ballR hn R] with x hxg hx0
    rw [hxg]; by_cases hle : ‖x‖ ≤ δ k * R
    · simp [hle]
    · simp only [hle, ↓reduceIte, scaledCutGrad, hx0, mul_div_assoc]; rfl
  have h0_ae := ae_ne_zero_ballR hn R
  have hball_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := ae_restrict_mem measurableSet_ball
  have hval_tend : Tendsto
      (fun k ↦ W1p.value (uk k : W1p volume B (ENNReal.ofReal p))) atTop
      (𝓝 (hu_mem.toLp (scaledCutProfile n p q ε R))) := by
    refine tendsto_Lp_of_ae_tendsto_of_ae_norm_le' hp0 hu_mem (fun k ↦ ?_) ?_
    · filter_upwards [huk_val k, h0_ae, hball_ae] with x hval hx0 hxball
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have ht0 : 0 < ‖x‖ / R := div_pos hnx hR
      have hm1 : max (‖x‖ / R) (δ k) ≤ 1 :=
        max_le ((div_le_one hR).mpr (mem_ball_zero_iff.mp hxball).le) (hδ_lt1 k).le
      have hfk_np : cutRadProfile p c α (max (‖x‖ / R) (δ k)) ≤ 0 :=
        cutRadProfile_nonpos hp1 hc.le (ht0.trans_le (le_max_left _ _)) hm1
      have hf_le_fk : cutRadProfile p c α (‖x‖ / R) ≤
          cutRadProfile p c α (max (‖x‖ / R) (δ k)) :=
        cutRadProfile_mono hp1 hc.le ht0 (le_max_left _ _)
      rw [hval]; simp only [scaledCutProfile, hx0, ↓reduceIte]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hf_le_fk),
        abs_of_nonpos (hf_le_fk.trans hfk_np)]; linarith
    · filter_upwards [ae_all_iff.mpr huk_val, h0_ae] with x hval hx0
      simp only [scaledCutProfile, hx0, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < ‖x‖ / R := div_pos (norm_pos_iff.mpr hx0) hR
      filter_upwards [(tendsto_order.mp hδ_tend).2 (‖x‖ / R) hpos,
        Eventually.of_forall hval] with k hk hvk using by rw [hvk, max_eq_left hk.le]
  have hgrad_tend : Tendsto
      (fun k ↦ W1p.gradient (uk k : W1p volume B (ENNReal.ofReal p))) atTop
      (𝓝 (hg_mem.toLp (scaledCutGrad n p q ε R))) := by
    refine tendsto_Lp_of_ae_tendsto_of_ae_norm_le' hp0 hg_mem (fun k ↦ ?_) ?_
    · filter_upwards [huk_grad k] with x hgk
      rw [hgk]; by_cases hle : ‖x‖ ≤ δ k * R <;> simp [hle]
    · filter_upwards [ae_all_iff.mpr huk_grad, h0_ae] with x hgk hx0
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < ‖x‖ / R := div_pos (norm_pos_iff.mpr hx0) hR
      filter_upwards [(tendsto_order.mp hδ_tend).2 (‖x‖ / R) hpos,
        Eventually.of_forall hgk] with k hk hgkk
      have hnot_le : ¬ ‖x‖ ≤ δ k * R := not_le.mpr ((lt_div_iff₀ hR).mp hk)
      simp only [hgkk, hnot_le, ↓reduceIte]
  obtain ⟨u, hu_val_ae, hu_grad_ae⟩ :=
    exists_w1p0_of_tendsto_value_gradient_opens B hu_mem hg_mem uk hval_tend hgrad_tend
  refine ⟨u, hu_val_ae, hu_grad_ae, ?_, memLp_scaledCutSource hp1 hq1 hqn hε hR, ?_⟩
  · exact fun hmem_u ↦ not_memLp_scaledCutProfile hp1 hq1 hqn hε hR (hmem_u.ae_eq hu_val_ae)
  · intro ψ hψ
    refine (integral_congr_ae ?_).trans
      (integral_pLaplaceVec_scaledCutGrad_eq hp1 hq1 hqn hε hR ψ hψ)
    filter_upwards [hu_grad_ae] with x hx
    rw [hx]

end DomainSharpnessHelpers

section DomainSharpness

private lemma translate_extend_weakSol {n : ℕ} {B₀ Bx Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p q r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp0 : 0 < p) (hBx_le : Bx ≤ Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (he_symm_add : ∀ y, e.symm y = y + x₀)
    (he_eq : (Bx : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (B₀ : Set (EuclideanSpace ℝ (Fin n))))
    (he_mp : MeasurePreserving e volume volume)
    (he_symm_mp : MeasurePreserving e.symm volume volume)
    (he_lin : ∀ y, e.linearIsometryEquiv.symm y = y)
    (u₀ : W1p0 volume B₀ (ENNReal.ofReal p)) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf₀_mem : MemLp f₀ (ENNReal.ofReal q) (volume.restrict B₀))
    (hu₀_not_mem : ¬ MemLp (W1p.value (u₀ : W1p volume B₀ (ENNReal.ofReal p)))
      (ENNReal.ofReal r) (volume.restrict B₀))
    (hweak₀ : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
      ∫ y in (B₀ : Set (EuclideanSpace ℝ (Fin n))),
          ⟪pLaplaceVec p (W1p.gradient (u₀ : W1p volume B₀ (ENNReal.ofReal p)) y), ∇ ψ y⟫_ℝ =
        ∫ y in (B₀ : Set (EuclideanSpace ℝ (Fin n))), f₀ y * ψ y) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : W1p0 volume Ω (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) ∧
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have he_symm_eq : (B₀ : Set E) = e.symm ⁻¹' (Bx : Set E) := by
    ext y
    simp only [mem_preimage, he_eq, e.apply_symm_apply]
  have hmp : MeasurePreserving e (volume.restrict Bx) (volume.restrict B₀) :=
    he_eq ▸ he_mp.restrict_preimage B₀.isOpen.measurableSet
  have hmp_symm : MeasurePreserving e.symm (volume.restrict B₀) (volume.restrict Bx) :=
    he_symm_eq ▸ he_symm_mp.restrict_preimage Bx.isOpen.measurableSet
  let u_trans : W1p0 volume Bx (ENNReal.ofReal p) :=
    ⟨W1p.compAffineIsometryEquivL e he_eq (u₀ : W1p volume B₀ (ENNReal.ofReal p)),
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule e he_eq u₀.2⟩
  let u : W1p0 volume Ω (ENNReal.ofReal p) := W1p0.extendByZeroL hBx_le u_trans
  let f : E → ℝ := (Bx : Set E).indicator (fun x ↦ f₀ (e x))
  have hf_mem : MemLp f (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hf_Bx : MemLp (fun x ↦ f₀ (e x)) (ENNReal.ofReal q) (volume.restrict Bx) :=
      hf₀_mem.comp_measurePreserving hmp
    dsimp only [MemLp, f]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict Bx.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict Bx.isOpen.measurableSet,
      inter_eq_left.mpr (hBx_le : (Bx : Set E) ⊆ Ω)]
    exact hf_Bx.eLpNorm_lt_top
  have hu_not_mem : ¬ MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
      (ENNReal.ofReal r) (volume.restrict Ω) := by
    intro hmem
    have hmem_Bx : MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Bx) :=
      hmem.mono_measure (Measure.restrict_mono (hBx_le : (Bx : Set E) ⊆ Ω) le_rfl)
    have hu_ext_val : (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) : E → ℝ)
        =ᵐ[volume.restrict Bx] W1p.value (u_trans : W1p volume Bx (ENNReal.ofReal p)) := by
      have h1 := coeFn_extendByZeroLpₗᵢ ℝ Bx.isOpen.measurableSet.nullMeasurableSet
        (hBx_le : (Bx : Set E) ⊆ Ω)
        (W1p.value (u_trans : W1p volume Bx (ENNReal.ofReal p)))
      have h2 := h1.filter_mono
        (ae_mono (Measure.restrict_mono (hBx_le : (Bx : Set E) ⊆ Ω) le_rfl))
      filter_upwards [h2, ae_restrict_mem Bx.isOpen.measurableSet] with x hx hxin
      change (W1p.value (W1p0.extendByZeroL hBx_le u_trans : W1p volume Ω (ENNReal.ofReal p)) :
        E → ℝ) x = _
      rw [W1p0.value_extendByZeroL, hx, indicator_of_mem hxin]
    have hval_trans : (W1p.value (u_trans : W1p volume Bx (ENNReal.ofReal p)) : E → ℝ)
        =ᵐ[volume.restrict Bx] fun x ↦ W1p.value (u₀ : W1p volume B₀ (ENNReal.ofReal p)) (e x) :=
      W1p.value_compAffineIsometryEquivL_ae e he_eq (u₀ : W1p volume B₀ (ENNReal.ofReal p))
    have hmem_comp : MemLp (fun x ↦ W1p.value (u₀ : W1p volume B₀ (ENNReal.ofReal p)) (e x))
        (ENNReal.ofReal r) (volume.restrict Bx) :=
      (hmem_Bx.ae_eq hu_ext_val).ae_eq hval_trans
    have hmem_u₀ : MemLp (W1p.value (u₀ : W1p volume B₀ (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict B₀) := by
      simpa only [Function.comp_def, e.apply_symm_apply] using
        hmem_comp.comp_measurePreserving hmp_symm
    exact hu₀_not_mem hmem_u₀
  refine ⟨f, u, hf_mem, ?_, hu_not_mem⟩
  rw [isWeakPPoissonSol_def]; intro φ
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let ψ : E → ℝ := fun y ↦ (φ : E → ℝ) (e.symm y)
  have hψ_eq : ψ = fun y ↦ (φ : E → ℝ) (y + x₀) := by
    ext y; dsimp only [ψ]; rw [he_symm_add]
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [hψ_eq]
    exact (φ.contDiff.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have hgrad_ψ : ∀ x : E, ∇ ψ (e x) = ∇ (φ : E → ℝ) x := fun x ↦ by
    have hadd_fderiv : HasFDerivAt (fun y : E ↦ y + x₀) (ContinuousLinearMap.id ℝ E) (e x) :=
      (hasFDerivAt_id (e x)).add_const x₀
    have hφ_fderiv : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) x) (e x + x₀) := by
      rw [← he_symm_add (e x), e.symm_apply_apply]
      exact (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hcomp_fderiv : fderiv ℝ ψ (e x) = fderiv ℝ (φ : E → ℝ) x := by
      rw [hψ_eq]
      exact (hφ_fderiv.comp (e x) hadd_fderiv).fderiv
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ (e x)) =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φ : E → ℝ) x)
    rw [hcomp_fderiv]
  have hgrad_ext :
      (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) : E → E)
        =ᵐ[volume.restrict Ω]
      (Bx : Set E).indicator (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p))) := by
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ
      Bx.isOpen.measurableSet.nullMeasurableSet (hBx_le : (Bx : Set E) ⊆ Ω)
      (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)))
    filter_upwards [h1] with x hx
    change (W1p.gradient (W1p0.extendByZeroL hBx_le u_trans :
      W1p volume Ω (ENNReal.ofReal p)) : E → E) x = _
    rw [W1p0.gradient_extendByZeroL, hx]
  have hlhs1 :
      ∫ x in (Ω : Set E),
        ⟪pLaplaceVec (ENNReal.ofReal p).toReal
          (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
          ∇ (φ : E → ℝ) x⟫_ℝ =
      ∫ x in (Bx : Set E),
        ⟪pLaplaceVec p (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)) x),
          ∇ (φ : E → ℝ) x⟫_ℝ := by
    have hcongr : (fun x ↦ ⟪pLaplaceVec (ENNReal.ofReal p).toReal
          (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
          ∇ (φ : E → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set E)]
        (Bx : Set E).indicator (fun x ↦
          ⟪pLaplaceVec p (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)) x),
            ∇ (φ : E → ℝ) x⟫_ℝ) := by
      filter_upwards [hgrad_ext] with x hx
      rw [hp_toReal, hx]
      by_cases hxin : x ∈ (Bx : Set E)
      · simp [hxin]
      · simp [hxin, pLaplaceVec_def]
    rw [integral_congr_ae hcongr, MeasureTheory.setIntegral_indicator Bx.isOpen.measurableSet,
      inter_eq_right.mpr hBx_le]
  have hgrad_trans :
      (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)) : E → E)
        =ᵐ[volume.restrict Bx]
      fun x ↦ W1p.gradient (u₀ : W1p volume B₀ (ENNReal.ofReal p)) (e x) := by
    have h0 := W1p.gradient_compAffineIsometryEquivL_ae e he_eq
      (u₀ : W1p volume B₀ (ENNReal.ofReal p))
    exact h0.mono fun x hx ↦ hx.trans (he_lin _)
  have hlhs2 :
      ∫ x in (Bx : Set E),
        ⟪pLaplaceVec p (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)) x),
          ∇ (φ : E → ℝ) x⟫_ℝ =
      ∫ y in (B₀ : Set E),
        ⟪pLaplaceVec p (W1p.gradient (u₀ : W1p volume B₀ (ENNReal.ofReal p)) y),
          ∇ ψ y⟫_ℝ := by
    have hcongr : (fun x ↦
        ⟪pLaplaceVec p (W1p.gradient (u_trans : W1p volume Bx (ENNReal.ofReal p)) x),
          ∇ (φ : E → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Bx : Set E)]
      fun x ↦
        ⟪pLaplaceVec p (W1p.gradient (u₀ : W1p volume B₀ (ENNReal.ofReal p)) (e x)),
          ∇ ψ (e x)⟫_ℝ := by
      filter_upwards [hgrad_trans] with x hx
      rw [hx, hgrad_ψ x]
    rw [integral_congr_ae hcongr]
    simpa only [← he_eq] using
      he_mp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
        (fun y ↦ ⟪pLaplaceVec p (W1p.gradient (u₀ : W1p volume B₀ (ENNReal.ofReal p)) y),
          ∇ ψ y⟫_ℝ) (B₀ : Set E)
  have hrhs :
      ∫ x in (Ω : Set E), f x * (φ : E → ℝ) x =
      ∫ y in (B₀ : Set E), f₀ y * ψ y := by
    have hcongr : (fun x ↦ f x * (φ : E → ℝ) x) =
        (Bx : Set E).indicator (fun x ↦ f₀ (e x) * ψ (e x)) := by
      ext x
      dsimp only [f, ψ]
      by_cases hx : x ∈ (Bx : Set E)
      · simp [hx, e.symm_apply_apply]
      · simp [hx]
    rw [hcongr, MeasureTheory.setIntegral_indicator Bx.isOpen.measurableSet,
      inter_eq_right.mpr hBx_le]
    simpa only [← he_eq] using
      he_mp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
        (fun y ↦ f₀ y * ψ y) (B₀ : Set E)
  rw [hlhs1, hlhs2, hweak₀ ψ hψ_cd, ← hrhs]

/-- **Theorem 1 sharpness on an arbitrary nonempty open domain `Ω ⊆ ℝ^n` above
`max (sobolevConjugateExp n p) (pPoissonCritExponent n p q)`.** For any nonempty open set
`Ω ⊆ ℝ^n`, `1 < p`, `1 ≤ q < n / p`, and
`max (sobolevConjugateExp n p) (pPoissonCritExponent n p q) < r`, there exist `f ∈ L^q(Ω)` and a
weak `p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` such that `u ∉ L^r(Ω)`. -/
theorem exists_weakSol_not_memLp_of_lt {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p q r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hp1 : 1 < p) (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p)
    (hr : max (sobolevConjugateExp n p) (pPoissonCritExponent n p q) < r) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (u : W1p0 volume Ω (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) ∧
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨hsob_lt, hcrit_lt⟩ := max_lt_iff.mp hr
  set ε : ℝ := r - pPoissonCritExponent n p q
  have hε : 0 < ε := sub_pos.mpr hcrit_lt
  have hr_eq : pPoissonCritExponent n p q + ε = r := add_sub_cancel _ _
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let E := EuclideanSpace ℝ (Fin n)
  let B₀ : Opens E := ⟨ball 0 R, isOpen_ball⟩
  let Bx : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  obtain ⟨u₀, -, -, hu₀_not_mem, hf₀_mem, hweak₀⟩ :=
    exists_scaledCutSol_w1p0 hp1 hq1 hqn hε hR (hr_eq.symm ▸ hsob_lt)
  let e : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ (-x₀)
  have he_apply : ∀ x : E, e x = x - x₀ := fun x ↦ by simp [e, sub_eq_add_neg]
  have he_symm_apply : ∀ y : E, e.symm y = y + x₀ := fun y ↦ by simp [e]
  have he_eq : (Bx : Set E) = e ⁻¹' (B₀ : Set E) := by
    ext x
    simp only [Bx, B₀, Opens.coe_mk, mem_preimage, mem_ball, dist_eq_norm, he_apply, sub_zero]
  have he_mp : MeasurePreserving e volume volume := by
    have hfn : (e : E → E) = fun x ↦ x + (-x₀) := funext fun x ↦ by simp [e]
    rw [hfn]; exact measurePreserving_add_right volume (-x₀)
  have he_symm_mp : MeasurePreserving e.symm volume volume := by
    have hfn : (e.symm : E → E) = fun y ↦ y + x₀ := funext he_symm_apply
    rw [hfn]; exact measurePreserving_add_right volume x₀
  have he_lin : ∀ y : E, e.linearIsometryEquiv.symm y = y := fun y ↦ by
    dsimp only [e]
    change (AffineIsometryEquiv.vaddConst ℝ (-x₀)).symm.linear y = y
    simp
  exact translate_extend_weakSol hp0 (hball_sub : Bx ≤ Ω) e x₀ he_symm_apply he_eq he_mp
    he_symm_mp he_lin u₀ (scaledCutSource n p q ε R) hf₀_mem (hr_eq ▸ hu₀_not_mem) hweak₀

/-- **Theorem 1 sharpness (line 68) on an arbitrary nonempty open domain
`Ω ⊆ ℝ^n` in the dual-admissible source regime.** Whenever `Ω ⊆ ℝ^n` is nonempty and open,
`1 < p`, `sobolevDualExponent n p ≤ q < n / p`, and `pPoissonCritExponent n p q < r`, there
exist `f ∈ L^q(Ω)` and a weak `p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` such that `u ∉ L^r(Ω)`. -/
theorem exists_weakSol_not_memLp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p q r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hp1 : 1 < p) (hq_dual : sobolevDualExponent n p ≤ q)
    (hqn : q < (n : ℝ) / p) (hr : pPoissonCritExponent n p q < r) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (u : W1p0 volume Ω (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) ∧
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) := by
  have hpn : p < (n : ℝ) := lt_nat_of_sobolevDualExponent_le_lt_div' hp1 hq_dual hqn
  have hq1 : 1 ≤ q := (one_lt_sobolevDualExponent hp1.le hpn).le.trans hq_dual
  have hsob_le := (sobolevConjugateExp_le_pPoissonCritExponent_iff hp1 hpn hqn).mpr hq_dual
  exact exists_weakSol_not_memLp_of_lt hΩ_ne hp1 hq1 hqn (max_lt (hsob_le.trans_lt hr) hr)

end DomainSharpness

end Papers.arxiv_2309_07274

end
