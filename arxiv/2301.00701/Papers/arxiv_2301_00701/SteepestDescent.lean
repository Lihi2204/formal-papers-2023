module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_00701.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotics of Perturbed and Unperturbed Continuous Steepest Descent

Long-time asymptotic analysis of classical trajectories $z : [t_0, +\infty) \to H$ of the
perturbed continuous steepest descent system $\dot{z}(t) + \nabla f(z(t)) = g(t)$ and its
unperturbed specialization $\dot{z}(t) + \nabla f(z(t)) = 0$ in a real Hilbert space $H$ under the
standing assumption $(\mathcal{A})$ (`IsAdmissibleObjective`).

Assuming $g$ is continuous on $[t_0, +\infty)$ with $\int_{t_0}^{+\infty} \|g(t)\|\,dt < +\infty$
and $\int_{t_0}^{+\infty} t \|g(t)\|^2\,dt < +\infty$, we prove uniform trajectory boundedness,
existence of $\lim_{t \to +\infty} \|z(t) - x^*\|$ for every minimizer $x^*$, integrability of
$f(z(t)) - \inf_H f$, weighted square-integrability of both velocity and gradient, the asymptotic
rates $f(z(t)) - \inf_H f = o(1/t)$ and $\|\nabla f(z(t))\| = o(1/\sqrt{t})$, uniqueness and the
improved gradient rate $\|\nabla f(z(t))\| = o(1/t)$ for unperturbed trajectories, weak
convergence of $z(t)$ to a minimizer of $f$, and a concrete non-vacuity witness with nonzero
perturbation.

## Main declarations

- `Papers.arxiv_2301_00701.perturbedSteepestDescent_norm_sub_le`: uniform distance bound
  $\|z(t) - x^*\| \le \|z(t_0) - x^*\| + \int_{t_0}^{+\infty} \|g(s)\|\,ds$ for every minimizer
  $x^*$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_tendsto_norm_sub`: existence of
  $\lim_{t \to +\infty} \|z(t) - x^*\|$ for every minimizer $x^*$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_integrableOn_sub_iInf`:
  integrability of $f(z(t)) - \inf_H f$ on $[t_0, +\infty)$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq`:
  weighted square-integrability $\int_{t_0}^{+\infty} t \|\nabla f(z(t))\|^2\,dt < +\infty$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_integrableOn_mul_norm_derivWithin_sq`:
  weighted square-integrability $\int_{t_0}^{+\infty} t \|\dot{z}(t)\|^2\,dt < +\infty$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_isLittleO_value`: objective value
  convergence rate $f(z(t)) - \inf_H f = o(1/t)$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_isLittleO_gradient`: gradient decay
  rate $\|\nabla f(z(t))\| = o(1/\sqrt{t})$.
- `Papers.arxiv_2301_00701.steepestDescent_antitoneOn_norm_gradient`: nonincreasing
  gradient norm along unperturbed steepest descent trajectories.
- `Papers.arxiv_2301_00701.steepestDescent_isLittleO_gradient`: improved unperturbed
  gradient decay rate $\|\nabla f(z(t))\| = o(1/t)$.
- `Papers.arxiv_2301_00701.steepestDescent_unique`: uniqueness of unperturbed steepest descent
  trajectories starting from the same initial state.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_weak_converges`: weak convergence of
  $z(t)$ to a global minimizer as $t \to +\infty$.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_asymptotics`: complete bundled
  asymptotics for perturbed continuous steepest descent.
- `Papers.arxiv_2301_00701.steepestDescent_asymptotics`: unperturbed specialization for
  `IsSteepestDescent`.
- `Papers.arxiv_2301_00701.perturbedSteepestDescent_half_norm_sq_witness`: non-vacuity witness
  with strictly nonzero perturbation $g(t) = e^{-2t} z_0$.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- `\label{SD_pert_thm}` (parts (i)–(vi)):
  `perturbedSteepestDescent_isLittleO_gradient`,
  `perturbedSteepestDescent_integrableOn_mul_norm_derivWithin_sq`,
  `perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq`,
  `perturbedSteepestDescent_isLittleO_value`,
  `steepestDescent_isLittleO_gradient`,
  `perturbedSteepestDescent_weak_converges`,
  `perturbedSteepestDescent_asymptotics`, and
  `steepestDescent_asymptotics`.

## Formalization Notes

In the appendix proof of `\label{SD_pert_thm}` (v), the source preprint differentiates
$t \mapsto \|\nabla f(z(t))\|^2$ directly to show monotonicity, implicitly assuming second-order
differentiability beyond standing assumption $(\mathcal{A})$ (`IsAdmissibleObjective`, where $f$
is $C^1$ with locally Lipschitz gradient). We avoid differentiating $\nabla f \circ z$ by proving
`steepestDescent_antitoneOn_norm_gradient` via a difference-quotient contraction estimate on
$t \mapsto \|z(t + h) - z(t)\|^2$, and by deriving (i) from (iv) via a local descent inequality on
a closed ball containing the trajectory. Additionally, the theorem statement omits an explicit sign
assumption on $t_0$ (with $t_0 \ge 0$ standing earlier in the paper); our formalization holds for
every $t_0 \in \mathbb{R}$ by splitting $[t_0, +\infty)$ at $\max t_0\, 0$ in the weighted integral
estimates.
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrableOn_Ici_of_nonneg_of_intervalIntegral_le {u : ℝ → ℝ} {a C : ℝ}
    (hu_cont : ContinuousOn u (Set.Ici a)) (hu_nonneg : ∀ t ≥ a, 0 ≤ u t)
    (hu_bdd : ∀ T ≥ a, ∫ t in a..T, u t ≤ C) :
    IntegrableOn u (Set.Ici a) := by
  have hu_int : ∀ T : ℝ, IntegrableOn u (Set.Ioc a T) := by
    intro T
    rcases le_total T a with hTa | haT
    · rw [Set.Ioc_eq_empty (not_lt.mpr hTa)]
      exact integrableOn_empty
    · exact ((hu_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hnorm_bdd : ∀ᶠ T in atTop, ∫ t in a..T, ‖u t‖ ≤ C := by
    filter_upwards [Filter.Ici_mem_atTop a] with T hT
    have hcongr : ∫ t in a..T, ‖u t‖ = ∫ t in a..T, u t := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        Real.norm_of_nonneg (hu_nonneg t ht.1.le)
    rw [hcongr]
    exact hu_bdd T hT
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hu_int tendsto_id hnorm_bdd

private lemma tendsto_of_antitoneOn_nonneg {k : ℝ → ℝ} {t₀ : ℝ}
    (hk_anti : AntitoneOn k (Set.Ici t₀)) (hk_nonneg : ∀ t ≥ t₀, 0 ≤ k t) :
    ∃ l : ℝ, Tendsto k atTop (𝓝 l) := by
  let k' : ℝ → ℝ := fun t ↦ k (max t₀ t)
  have hk'_anti : Antitone k' := fun s t hst ↦
    hk_anti (le_max_left t₀ s) (le_max_left t₀ t) (max_le_max_left t₀ hst)
  have hk'_bdd : BddBelow (Set.range k') := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hk_nonneg (max t₀ t) (le_max_left t₀ t)
  refine ⟨⨅ t, k' t, ?_⟩
  refine (tendsto_atTop_ciInf hk'_anti hk'_bdd).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  simp only [k', max_eq_right ht]

private lemma intervalIntegral_le_integral_Ici_of_nonneg {u : ℝ → ℝ} {a b c : ℝ}
    (hu_int : IntegrableOn u (Set.Ici a)) (hu_nonneg : ∀ t ≥ a, 0 ≤ u t)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ t in b..c, u t ≤ ∫ t in Set.Ici a, u t := by
  rw [intervalIntegral.integral_of_le hbc]
  exact setIntegral_mono_set hu_int
    (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ici) fun t ht ↦ hu_nonneg t ht)
    (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici hab)).eventuallySubset

private lemma hasDerivAt_comp_f {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H} (hz : IsPerturbedSteepestDescent f g t₀ z)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun u ↦ f (z u) - ⨅ x, f x)
      ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ t := by
  have hf_grad := (hf.hasGradientAt (z t)).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf_grad.sub_const (⨅ x, f x)

private lemma hasDerivAt_half_norm_sub_sq {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) (xStar : H) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖z u - xStar‖ ^ 2)
      ⟪z t - xStar, g t - gradient f (z t)⟫_ℝ t := by
  have hsq := ((hz.hasDerivAt ht).sub_const xStar).norm_sq
  convert hsq.const_mul (1 / 2 : ℝ) using 1
  ring

private lemma inner_gradient_sub_le {f : H → ℝ} (hf : IsAdmissibleObjective f)
    (xStar y : H) (hxStar : IsMinOn f Set.univ xStar) :
    ⟪y - xStar, -gradient f y⟫_ℝ ≤ -(f y - ⨅ x, f x) := by
  have hsub := hf.subgradient_ineq y xStar
  have hmin : f xStar = ⨅ x, f x := hf.isMinOn_iff_eq_iInf.mp hxStar
  have hinner : ⟪gradient f y, xStar - y⟫_ℝ = ⟪y - xStar, -gradient f y⟫_ℝ := by
    rw [inner_neg_right, real_inner_comm, ← inner_neg_left, neg_sub]
  linarith

private lemma descent_ineq_on_closedBall {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L > 0, ∀ x ∈ Metric.closedBall xStar R,
      ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  obtain ⟨K, hK⟩ := hf.lipschitzOnWith_gradient
    (Metric.isBounded_closedBall (x := xStar) (r := R + 1))
  set L : ℝ := max (K : ℝ) ((K : ℝ) * R + 1)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK_le_L : (K : ℝ) ≤ L := le_max_left _ _
  have hgrad_xStar : gradient f xStar = 0 := hf.isMinOn_iff_gradient_eq_zero.mp hxStar
  refine ⟨L, hL_pos, fun x hx ↦ ?_⟩
  have hx_B : x ∈ Metric.closedBall xStar (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  have hxStar_B : xStar ∈ Metric.closedBall xStar (R + 1) :=
    Metric.mem_closedBall_self (by positivity)
  have hgrad_le_KR : ‖gradient f x‖ ≤ (K : ℝ) * R := by
    have h1 := hK.dist_le_mul x hx_B xStar hxStar_B
    rw [hgrad_xStar, dist_zero_right, dist_eq_norm] at h1
    have h2 : ‖x - xStar‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have hgrad_le_L : ‖gradient f x‖ ≤ L :=
    hgrad_le_KR.trans (by linarith [le_max_right (K : ℝ) ((K : ℝ) * R + 1)])
  let γ : ℝ → H := fun s ↦ x - (s / L) • gradient f x
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall xStar (R + 1) := by
    intro s hs
    simp only [Metric.mem_closedBall, dist_eq_norm, γ]
    have htri : ‖x - (s / L) • gradient f x - xStar‖ ≤
        ‖x - xStar‖ + ‖(s / L) • gradient f x‖ := by
      have heq : x - (s / L) • gradient f x - xStar = (x - xStar) - (s / L) • gradient f x := by
        abel
      rw [heq]
      exact norm_sub_le _ _
    have hstep : ‖(s / L) • gradient f x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hL_pos.le)]
      have hdiv_le : s / L ≤ 1 / L := div_le_div_of_nonneg_right hs.2 hL_pos.le
      have hmul_le : (1 / L) * ‖gradient f x‖ ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hL_pos, mul_one]
        exact hgrad_le_L
      exact (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)).trans hmul_le
    have hx_le : ‖x - xStar‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    linarith
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (-(1 / L) • gradient f x) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ (u / L) • gradient f x) ((1 / L) • gradient f x) s := by
      have hs' : HasDerivAt (fun u : ℝ ↦ u / L) (1 / L) s := (hasDerivAt_id s).div_const L
      exact hs'.smul_const (gradient f x)
    simpa only [zero_sub, neg_smul] using (hasDerivAt_const s x).fun_sub hlin
  have hfγ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ f (γ u))
      ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ s := by
    intro s
    have hd := (hf.hasGradientAt (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd
  have hfγ_cont : Continuous (fun s ↦ ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ) := by
    refine Continuous.inner (hf.continuous_gradient.comp ?_) continuous_const
    exact continuous_const.sub ((continuous_id.div_const L).smul continuous_const)
  have hftc : f (γ 1) - f (γ 0) =
      ∫ s in (0 : ℝ)..1, ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hfγ_deriv s)
      (hfγ_cont.intervalIntegrable 0 1)).symm
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ ≤
        (-(1 / L) + s / L) * ‖gradient f x‖ ^ 2 := by
    intro s hs
    have hsplit : ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ =
        ⟪gradient f x, -(1 / L) • gradient f x⟫_ℝ +
          ⟪gradient f (γ s) - gradient f x, -(1 / L) • gradient f x⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hfirst : ⟪gradient f x, -(1 / L) • gradient f x⟫_ℝ = -(1 / L) * ‖gradient f x‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hlip : ‖gradient f (γ s) - gradient f x‖ ≤ L * (s / L * ‖gradient f x‖) := by
      have h1 := hK.dist_le_mul (γ s) (hγ_mem s hs) x hx_B
      rw [dist_eq_norm, dist_eq_norm] at h1
      have hdiff : γ s - x = -((s / L) • gradient f x) := by simp only [γ]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hL_pos.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le_L
        (mul_nonneg (div_nonneg hs.1 hL_pos.le) (norm_nonneg _)))
    have hsecond : ⟪gradient f (γ s) - gradient f x, -(1 / L) • gradient f x⟫_ℝ ≤
        (s / L) * ‖gradient f x‖ ^ 2 := by
      calc ⟪gradient f (γ s) - gradient f x, -(1 / L) • gradient f x⟫_ℝ
          ≤ ‖gradient f (γ s) - gradient f x‖ * ‖-(1 / L) • gradient f x‖ :=
            real_inner_le_norm _ _
        _ ≤ (L * (s / L * ‖gradient f x‖)) * ((1 / L) * ‖gradient f x‖) := by
            refine mul_le_mul hlip ?_ (norm_nonneg _)
              (mul_nonneg hL_pos.le (mul_nonneg (div_nonneg hs.1 hL_pos.le) (norm_nonneg _)))
            rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL_pos.le)]
        _ = (s / L) * ‖gradient f x‖ ^ 2 := by
            field_simp [hL_pos.ne']
    linarith
  have hint_le : ∫ s in (0 : ℝ)..1, ⟪gradient f (γ s), -(1 / L) • gradient f x⟫_ℝ ≤
      ∫ s in (0 : ℝ)..1, (-(1 / L) + s / L) * ‖gradient f x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one (hfγ_cont.intervalIntegrable 0 1)
      (((continuous_const.add (continuous_id.div_const L)).mul continuous_const).intervalIntegrable
        0 1) hbound
  have hrhs : ∫ s in (0 : ℝ)..1, (-(1 / L) + s / L) * ‖gradient f x‖ ^ 2 =
      -(1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hlin : ∫ s in (0 : ℝ)..1, (-(1 / L) + s / L) = -(1 / (2 * L)) := by
      have hint_div : IntervalIntegrable (fun s : ℝ ↦ s / L) volume 0 1 :=
        (continuous_id.div_const L).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add intervalIntegrable_const hint_div,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
      norm_num
      ring
    rw [hlin]
  have hγ0 : γ 0 = x := by simp only [γ, zero_div, zero_smul, sub_zero]
  have hinf : ⨅ y, f y ≤ f (γ 1) := hf.iInf_le (γ 1)
  have hineq : f (γ 1) - f x ≤ -(1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    have hle := hint_le.trans_eq hrhs
    rw [← hftc, hγ0] at hle
    exact hle
  have hfinal : (1 / (2 * L)) * ‖gradient f x‖ ^ 2 ≤ f x - ⨅ y, f y := by linarith
  calc ‖gradient f x‖ ^ 2 = (2 * L) * ((1 / (2 * L)) * ‖gradient f x‖ ^ 2) := by
        field_simp [hL_pos.ne']
    _ ≤ 2 * L * (f x - ⨅ y, f y) := mul_le_mul_of_nonneg_left hfinal (by positivity)

private lemma isLittleO_inv_of_tendsto_mul_zero {u : ℝ → ℝ}
    (hu : Tendsto (fun t ↦ t * u t) atTop (𝓝 0)) :
    u =o[atTop] (fun t ↦ t⁻¹) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht hinv
    exfalso
    exact (inv_pos.mpr ht).ne' hinv
  · exact hu.congr fun t ↦ by rw [div_inv_eq_mul, mul_comm]

end Helpers

/-! ### Boundedness, distance limits, and integrability for perturbed steepest descent -/

section PerturbedSteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform bound on the distance from a perturbed steepest descent trajectory to any global
minimizer $x^*$: for all $t \ge t_0$,
$\|z(t) - x^*\| \le \|z(t_0) - x^*\| + \int_{t_0}^{+\infty} \|g(s)\|\,ds$. -/
theorem perturbedSteepestDescent_norm_sub_le {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H} (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {t : ℝ} (ht : t₀ ≤ t) :
    ‖z t - xStar‖ ≤ ‖z t₀ - xStar‖ + ∫ s in Set.Ici t₀, ‖g s‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have hnonneg : 0 ≤ ∫ s in Set.Ici t₀, ‖g s‖ :=
      setIntegral_nonneg measurableSet_Ici fun s _ ↦ norm_nonneg (g s)
    linarith
  have h_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (‖z t - xStar‖ ^ 2 + ε ^ 2) ≤
        Real.sqrt (‖z t₀ - xStar‖ ^ 2 + ε ^ 2) + ∫ s in Set.Ici t₀, ‖g s‖ := by
    intro ε hε
    let φ : ℝ → ℝ := fun u ↦ Real.sqrt (‖z u - xStar‖ ^ 2 + ε ^ 2)
    let φ' : ℝ → ℝ := fun u ↦ ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ / φ u
    have hφ_pos : ∀ u, 0 < φ u := fun u ↦ Real.sqrt_pos.mpr (by positivity)
    have hφ_cont : ContinuousOn φ (Set.Icc t₀ t) := by
      refine ContinuousOn.sqrt ?_
      exact ((hz.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm.pow 2
        |>.add continuousOn_const
    have hφ_deriv : ∀ u ∈ Set.Ioo t₀ t, HasDerivWithinAt φ (φ' u) (Set.Ioi u) u := by
      intro u hu
      have hsq : HasDerivAt (fun s ↦ ‖z s - xStar‖ ^ 2 + ε ^ 2)
          (2 * ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ) u :=
        (((hz.hasDerivAt hu.1).sub_const xStar).norm_sq).add_const (ε ^ 2)
      have hsqrt := hsq.sqrt (by positivity)
      have heq : (2 * ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ) / (2 * φ u) = φ' u := by
        simp only [φ']
        field_simp [(hφ_pos u).ne']
      rw [heq] at hsqrt
      exact hsqrt.hasDerivWithinAt
    have hφ_le : ∀ u ∈ Set.Ioo t₀ t, φ' u ≤ ‖g u‖ := by
      intro u _
      have hpos := hφ_pos u
      rw [show φ' u = ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ / φ u from rfl, div_le_iff₀ hpos]
      have hsplit : ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ =
          ⟪z u - xStar, g u⟫_ℝ + ⟪z u - xStar, -gradient f (z u)⟫_ℝ := by
        rw [inner_sub_right, inner_neg_right, sub_eq_add_neg]
      have h1 : ⟪z u - xStar, g u⟫_ℝ ≤ φ u * ‖g u‖ := by
        have hcs : ⟪z u - xStar, g u⟫_ℝ ≤ ‖z u - xStar‖ * ‖g u‖ := real_inner_le_norm _ _
        have hnorm_le : ‖z u - xStar‖ ≤ φ u := by
          calc ‖z u - xStar‖ = Real.sqrt (‖z u - xStar‖ ^ 2) :=
                (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ φ u := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
      have h2 : ⟪z u - xStar, -gradient f (z u)⟫_ℝ ≤ 0 := by
        have hsub := inner_gradient_sub_le hf xStar (z u) hxStar
        have hf_ge : 0 ≤ f (z u) - ⨅ x, f x := hf.apply_sub_iInf_nonneg (z u)
        linarith
      linarith [mul_comm (‖g u‖) (φ u)]
    have hg_Icc : IntegrableOn (fun u ↦ ‖g u‖) (Set.Icc t₀ t) :=
      hg_int.mono_set Set.Icc_subset_Ici_self
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht_lt.le hφ_cont
      hφ_deriv hg_Icc hφ_le
    have hint_le : ∫ u in t₀..t, ‖g u‖ ≤ ∫ u in Set.Ici t₀, ‖g u‖ :=
      intervalIntegral_le_integral_Ici_of_nonneg hg_int (fun _ _ ↦ norm_nonneg _) le_rfl ht_lt.le
    change φ t - φ t₀ ≤ ∫ u in t₀..t, ‖g u‖ at hftc
    linarith
  have hnorm_le_eps : ∀ ε : ℝ, 0 < ε →
      ‖z t - xStar‖ ≤ Real.sqrt (‖z t₀ - xStar‖ ^ 2 + ε ^ 2) + ∫ s in Set.Ici t₀, ‖g s‖ := by
    intro ε hε
    have h1 : ‖z t - xStar‖ ≤ Real.sqrt (‖z t - xStar‖ ^ 2 + ε ^ 2) := by
      calc ‖z t - xStar‖ = Real.sqrt (‖z t - xStar‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖z t - xStar‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    exact h1.trans (h_eps ε hε)
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (‖z t₀ - xStar‖ ^ 2 + ε ^ 2) + ∫ s in Set.Ici t₀, ‖g s‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (‖z t₀ - xStar‖ ^ 2 + (0 : ℝ) ^ 2) + ∫ s in Set.Ici t₀, ‖g s‖)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ((Continuous.sqrt (continuous_const.add (continuous_pow 2))).add
      continuous_const).tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖z t - xStar‖ ≤ Real.sqrt (‖z t₀ - xStar‖ ^ 2 + ε ^ 2) + ∫ s in Set.Ici t₀, ‖g s‖ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hnorm_le_eps ε hε
  have hlim := ge_of_tendsto htend hev
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg _)] using hlim

private lemma perturbedSteepestDescent_half_norm_sub_sq_energy {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t →
      (1 / 2 : ℝ) * ‖z t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖z s - xStar‖ ^ 2 +
        ∫ u in s..t, (f (z u) - ⨅ x, f x) ≤
          (‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖) * ∫ u in s..t, ‖g u‖ := by
  intro s t hs hst
  set R : ℝ := ‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖
  let h : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * ‖z u - xStar‖ ^ 2 + ∫ r in t₀..u, (f (z r) - ⨅ x, f x)
  have hf_cont : ContinuousOn (fun r ↦ f (z r) - ⨅ x, f x) (Set.Ici t₀) :=
    (hf.continuous.comp_continuousOn hz.continuousOn).sub continuousOn_const
  have hf_Icc : ∀ b ≥ t₀, IntervalIntegrable (fun r ↦ f (z r) - ⨅ x, f x) volume t₀ b := by
    intro b hb
    exact (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
  have hh_cont : ContinuousOn h (Set.Ici t₀) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul
        ((hz.continuousOn.sub continuousOn_const).norm.pow 2)
    · intro u hu
      have hint := hf_Icc u hu
      rcases eq_or_lt_of_le hu with rfl | hu_lt
      · have hmeas : StronglyMeasurableAtFilter (fun r ↦ f (z r) - ⨅ x, f x) (𝓝[>] t₀) volume :=
          (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi t₀
        have hc : ContinuousWithinAt (fun r ↦ f (z r) - ⨅ x, f x) (Set.Ioi t₀) t₀ :=
          (hf_cont t₀ le_rfl).mono Set.Ioi_subset_Ici_self
        exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hc).continuousWithinAt
      · have hmeas : StronglyMeasurableAtFilter (fun r ↦ f (z r) - ⨅ x, f x) (𝓝 u) volume :=
          (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter
            isOpen_Ioi u hu_lt
        have hc : ContinuousAt (fun r ↦ f (z r) - ⨅ x, f x) u :=
          hf_cont.continuousAt (Ici_mem_nhds hu_lt)
        exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
          hc).continuousAt.continuousWithinAt
  have hh_deriv : ∀ u ∈ Set.Ioo s t,
      HasDerivWithinAt h
        (⟪z u - xStar, g u - gradient f (z u)⟫_ℝ + (f (z u) - ⨅ x, f x)) (Set.Ioi u) u := by
    intro u hu
    have hu_gt : t₀ < u := hs.trans_lt hu.1
    have h1 := hasDerivAt_half_norm_sub_sq hz xStar hu_gt
    have h2 : HasDerivAt (fun r ↦ ∫ y in t₀..r, (f (z y) - ⨅ x, f x)) (f (z u) - ⨅ x, f x) u := by
      have hmeas : StronglyMeasurableAtFilter (fun r ↦ f (z r) - ⨅ x, f x) (𝓝 u) volume :=
        (hf_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu_gt
      have hc : ContinuousAt (fun r ↦ f (z r) - ⨅ x, f x) u :=
        hf_cont.continuousAt (Ici_mem_nhds hu_gt)
      exact intervalIntegral.integral_hasDerivAt_right (hf_Icc u hu_gt.le) hmeas hc
    exact (h1.add h2).hasDerivWithinAt
  have hh_le : ∀ u ∈ Set.Ioo s t,
      ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ + (f (z u) - ⨅ x, f x) ≤ R * ‖g u‖ := by
    intro u hu
    have hu_ge : t₀ ≤ u := hs.trans hu.1.le
    have hsplit : ⟪z u - xStar, g u - gradient f (z u)⟫_ℝ =
        ⟪z u - xStar, g u⟫_ℝ + ⟪z u - xStar, -gradient f (z u)⟫_ℝ := by
      rw [inner_sub_right, inner_neg_right, sub_eq_add_neg]
    have hcs : ⟪z u - xStar, g u⟫_ℝ ≤ R * ‖g u‖ := by
      have h1 := real_inner_le_norm (z u - xStar) (g u)
      have h2 := perturbedSteepestDescent_norm_sub_le hf hg_int hz hxStar hu_ge
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hsub := inner_gradient_sub_le hf xStar (z u) hxStar
    linarith
  have hRg_Icc : IntegrableOn (fun u ↦ R * ‖g u‖) (Set.Icc s t) :=
    (hg_int.mono_set (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hs))).const_mul R
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (hh_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hs)))
    hh_deriv hRg_Icc hh_le
  have hsplit_int : (∫ r in t₀..t, (f (z r) - ⨅ x, f x)) -
      (∫ r in t₀..s, (f (z r) - ⨅ x, f x)) =
      ∫ r in s..t, (f (z r) - ⨅ x, f x) := by
    have h_adj := intervalIntegral.integral_add_adjacent_intervals (hf_Icc s hs)
      ((hf_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc hst)
    exact (eq_sub_of_add_eq' h_adj).symm
  have hrhs : ∫ u in s..t, R * ‖g u‖ = R * ∫ u in s..t, ‖g u‖ :=
    intervalIntegral.integral_const_mul R _
  change h t - h s ≤ ∫ u in s..t, R * ‖g u‖ at hftc
  rw [hrhs] at hftc
  dsimp only [h] at hftc
  have hsub_eq : (1 / 2 : ℝ) * ‖z t - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖z s - xStar‖ ^ 2 +
      ((∫ r in t₀..t, (f (z r) - ⨅ x, f x)) - (∫ r in t₀..s, (f (z r) - ⨅ x, f x))) ≤
      R * ∫ u in s..t, ‖g u‖ := by
    linarith
  rwa [hsplit_int] at hsub_eq

/-- Existence of the distance limit $\lim_{t \to +\infty} \|z(t) - x^*\|$ for every global
minimizer $x^*$ along a perturbed steepest descent trajectory. -/
theorem perturbedSteepestDescent_tendsto_norm_sub {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    ∃ l : ℝ, Tendsto (fun t ↦ ‖z t - xStar‖) atTop (𝓝 l) := by
  set R : ℝ := ‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖
  let k : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖z t - xStar‖ ^ 2 + R * ∫ r in Set.Ici t, ‖g r‖
  have hk_anti : AntitoneOn k (Set.Ici t₀) := by
    intro s hs t ht hst
    dsimp only [k]
    have henergy := perturbedSteepestDescent_half_norm_sub_sq_energy hf hg_int hz hxStar hs hst
    have hint_nonneg : 0 ≤ ∫ u in s..t, (f (z u) - ⨅ x, f x) :=
      intervalIntegral.integral_nonneg hst fun u _ ↦ hf.apply_sub_iInf_nonneg (z u)
    have htail : (∫ r in Set.Ici s, ‖g r‖) - (∫ r in Set.Ici t, ‖g r‖) =
        ∫ r in s..t, ‖g r‖ := by
      have hs_int := hg_int.mono_set (Set.Ici_subset_Ici.mpr hs)
      have hsub := intervalIntegral.integral_Ici_sub_Ici hs_int hst
      rw [intervalIntegral.integral_of_le hst, ← integral_Ico_eq_integral_Ioc]
      exact hsub
    have hR_eq : (‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖) * ∫ u in s..t, ‖g u‖ =
        R * ((∫ r in Set.Ici s, ‖g r‖) - (∫ r in Set.Ici t, ‖g r‖)) := by
      rw [htail]
    rw [hR_eq] at henergy
    have hR_distrib : R * ((∫ r in Set.Ici s, ‖g r‖) - (∫ r in Set.Ici t, ‖g r‖)) =
        R * (∫ r in Set.Ici s, ‖g r‖) - R * (∫ r in Set.Ici t, ‖g r‖) := mul_sub _ _ _
    linarith
  have hk_nonneg : ∀ t ≥ t₀, 0 ≤ k t := by
    intro t _
    have hR : 0 ≤ R := add_nonneg (norm_nonneg _)
      (setIntegral_nonneg measurableSet_Ici fun r _ ↦ norm_nonneg (g r))
    have htail : 0 ≤ ∫ r in Set.Ici t, ‖g r‖ :=
      setIntegral_nonneg measurableSet_Ici fun r _ ↦ norm_nonneg (g r)
    positivity
  obtain ⟨l, hl⟩ := tendsto_of_antitoneOn_nonneg hk_anti hk_nonneg
  have htail_zero : Tendsto (fun t ↦ R * ∫ r in Set.Ici t, ‖g r‖) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_integral_Ici_zero (f := fun r ↦ ‖g r‖) tendsto_id).const_mul R
  have hhalf : Tendsto (fun t ↦ (1 / 2 : ℝ) * ‖z t - xStar‖ ^ 2) atTop (𝓝 l) := by
    simpa only [sub_zero] using (hl.sub htail_zero).congr fun t ↦ by simp only [k]; ring
  have hsq : Tendsto (fun t ↦ ‖z t - xStar‖ ^ 2) atTop (𝓝 (2 * l)) := by
    simpa only [mul_assoc] using (hhalf.const_mul 2).congr fun t ↦ by ring
  refine ⟨Real.sqrt (2 * l), ?_⟩
  exact (hsq.sqrt).congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Integrability of the objective suboptimality gap $f(z(t)) - \inf_H f$ on $[t_0, +\infty)$
along a perturbed steepest descent trajectory. -/
theorem perturbedSteepestDescent_integrableOn_sub_iInf {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    IntegrableOn (fun t ↦ f (z t) - ⨅ x, f x) (Set.Ici t₀) := by
  obtain ⟨xStar, hxStar⟩ := hf.minimizers_nonempty
  set R : ℝ := ‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖
  refine integrableOn_Ici_of_nonneg_of_intervalIntegral_le
    ((hf.continuous.comp_continuousOn hz.continuousOn).sub continuousOn_const)
    (fun t _ ↦ hf.apply_sub_iInf_nonneg (z t))
    (C := (1 / 2 : ℝ) * ‖z t₀ - xStar‖ ^ 2 + R * ∫ r in Set.Ici t₀, ‖g r‖) fun T hT ↦ ?_
  have henergy := perturbedSteepestDescent_half_norm_sub_sq_energy hf hg_int hz hxStar le_rfl hT
  have hint_le : ∫ u in t₀..T, ‖g u‖ ≤ ∫ u in Set.Ici t₀, ‖g u‖ := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallySubset
  have hR_nonneg : 0 ≤ R := add_nonneg (norm_nonneg _)
    (setIntegral_nonneg measurableSet_Ici fun r _ ↦ norm_nonneg (g r))
  have hmul_le : R * ∫ u in t₀..T, ‖g u‖ ≤ R * ∫ u in Set.Ici t₀, ‖g u‖ :=
    mul_le_mul_of_nonneg_left hint_le hR_nonneg
  nlinarith [sq_nonneg ‖z T - xStar‖]

end PerturbedSteepestDescent

/-! ### Weighted square-integrability and convergence rates -/

section PerturbedAsymptotics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weighted square-integrability of the gradient along a perturbed steepest descent trajectory:
$\int_{t_0}^{+\infty} t \|\nabla f(z(t))\|^2\,dt < +\infty$ whenever
$\int_{t_0}^{+\infty} \|g(t)\|\,dt < +\infty$ and
$\int_{t_0}^{+\infty} t \|g(t)\|^2\,dt < +\infty$. -/
theorem perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) := by
  obtain ⟨xStar, hxStar⟩ := hf.minimizers_nonempty
  set R : ℝ := ‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖
  set T₀ : ℝ := max t₀ 0
  have ht₀_le_T₀ : t₀ ≤ T₀ := le_max_left t₀ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right t₀ 0
  have hR_nonneg : 0 ≤ R := add_nonneg (norm_nonneg _)
    (setIntegral_nonneg measurableSet_Ici fun r _ ↦ norm_nonneg (g r))
  let W : ℝ → ℝ := fun t ↦
    t * (f (z t) - ⨅ x, f x) + (1 / 2 : ℝ) * ‖z t - xStar‖ ^ 2
  have hW_cont : ContinuousOn W (Set.Ici t₀) :=
    (continuousOn_id.mul ((hf.continuous.comp_continuousOn hz.continuousOn).sub
      continuousOn_const)).add
      (continuousOn_const.mul ((hz.continuousOn.sub continuousOn_const).norm.pow 2))
  have hgrad_cont : ContinuousOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) :=
    continuousOn_id.mul ((hf.continuous_gradient.comp_continuousOn hz.continuousOn).norm.pow 2)
  have hIci_T₀ : IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici T₀) := by
    refine integrableOn_Ici_of_nonneg_of_intervalIntegral_le
      (hgrad_cont.mono (Set.Ici_subset_Ici.mpr ht₀_le_T₀))
      (fun t ht ↦ mul_nonneg (hT₀_nonneg.trans ht) (sq_nonneg _))
      (C := 2 * (W T₀ + (1 / 2 : ℝ) * (∫ t in Set.Ici T₀, t * ‖g t‖ ^ 2) +
        R * (∫ t in Set.Ici T₀, ‖g t‖))) fun T hT ↦ ?_
    let φ : ℝ → ℝ := fun t ↦
      -(1 / 2 : ℝ) * (t * ‖gradient f (z t)‖ ^ 2) +
        (1 / 2 : ℝ) * (t * ‖g t‖ ^ 2) + R * ‖g t‖
    have hW_deriv : ∀ t ∈ Set.Ioo T₀ T, HasDerivWithinAt W
        ((f (z t) - ⨅ x, f x) + t * ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ +
          ⟪z t - xStar, g t - gradient f (z t)⟫_ℝ) (Set.Ioi t) t := by
      intro t ht
      have ht_gt : t₀ < t := ht₀_le_T₀.trans_lt ht.1
      have hf_d := hasDerivAt_comp_f hf hz ht_gt
      have ht_d : HasDerivAt (fun u ↦ u * (f (z u) - ⨅ x, f x))
          (1 * (f (z t) - ⨅ x, f x) + t * ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ) t :=
        (hasDerivAt_id t).fun_mul hf_d
      have hnorm_d := hasDerivAt_half_norm_sub_sq hz xStar ht_gt
      have hsum : HasDerivAt W
          (1 * (f (z t) - ⨅ x, f x) + t * ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ +
            ⟪z t - xStar, g t - gradient f (z t)⟫_ℝ) t :=
        ht_d.fun_add hnorm_d
      simpa only [one_mul, add_assoc] using hsum.hasDerivWithinAt
    have hW_le : ∀ t ∈ Set.Ioo T₀ T,
        (f (z t) - ⨅ x, f x) + t * ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ +
          ⟪z t - xStar, g t - gradient f (z t)⟫_ℝ ≤ φ t := by
      intro t ht
      have ht_ge : t₀ ≤ t := (ht₀_le_T₀.trans ht.1.le)
      have ht_nonneg : 0 ≤ t := hT₀_nonneg.trans ht.1.le
      have hinner_grad : ⟪gradient f (z t), g t - gradient f (z t)⟫_ℝ ≤
          -(1 / 2 : ℝ) * ‖gradient f (z t)‖ ^ 2 + (1 / 2 : ℝ) * ‖g t‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs : ⟪gradient f (z t), g t⟫_ℝ ≤ ‖gradient f (z t)‖ * ‖g t‖ :=
          real_inner_le_norm _ _
        nlinarith [sq_nonneg (‖gradient f (z t)‖ - ‖g t‖)]
      have hinner_z : ⟪z t - xStar, g t - gradient f (z t)⟫_ℝ ≤
          -(f (z t) - ⨅ x, f x) + R * ‖g t‖ := by
        rw [inner_sub_right]
        have h1 : ⟪z t - xStar, g t⟫_ℝ ≤ R * ‖g t‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (perturbedSteepestDescent_norm_sub_le hf hg_int hz hxStar ht_ge) (norm_nonneg _))
        have h2 := inner_gradient_sub_le hf xStar (z t) hxStar
        rw [inner_neg_right] at h2
        linarith
      have hmul_grad := mul_le_mul_of_nonneg_left hinner_grad ht_nonneg
      dsimp only [φ]
      linarith
    have hφ_Icc : IntegrableOn φ (Set.Icc T₀ T) := by
      have hsub : Set.Icc T₀ T ⊆ Set.Ici t₀ :=
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀_le_T₀)
      have h1 : IntegrableOn (fun t ↦ -(1 / 2 : ℝ) * (t * ‖gradient f (z t)‖ ^ 2)) (Set.Icc T₀ T) :=
        ((hgrad_cont.mono hsub).integrableOn_Icc).const_mul _
      have h2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (t * ‖g t‖ ^ 2)) (Set.Icc T₀ T) :=
        (hg_sq_int.mono_set hsub).const_mul _
      have h3 : IntegrableOn (fun t ↦ R * ‖g t‖) (Set.Icc T₀ T) :=
        (hg_int.mono_set hsub).const_mul _
      exact (h1.add h2).add h3
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
      (hW_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀_le_T₀)))
      hW_deriv hφ_Icc hW_le
    have hsub : Set.Icc T₀ T ⊆ Set.Ici t₀ :=
      Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₀_le_T₀)
    have hint1 : IntervalIntegrable (fun t ↦ -(1 / 2 : ℝ) * (t * ‖gradient f (z t)‖ ^ 2))
        volume T₀ T :=
      ((continuousOn_const.mul (hgrad_cont.mono hsub)).intervalIntegrable_of_Icc hT)
    have hint2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (t * ‖g t‖ ^ 2)) volume T₀ T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        ((hg_sq_int.mono_set (Set.Ioc_subset_Icc_self.trans hsub)).const_mul _)
    have hint3 : IntervalIntegrable (fun t ↦ R * ‖g t‖) volume T₀ T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        ((hg_int.mono_set (Set.Ioc_subset_Icc_self.trans hsub)).const_mul _)
    have hsplit : ∫ t in T₀..T, φ t =
        -(1 / 2 : ℝ) * (∫ t in T₀..T, t * ‖gradient f (z t)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ t in T₀..T, t * ‖g t‖ ^ 2) +
          R * (∫ t in T₀..T, ‖g t‖) := by
      dsimp only [φ]
      rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hWT_nonneg : 0 ≤ W T := by
      have h1 := hf.apply_sub_iInf_nonneg (z T)
      have h2 : 0 ≤ T := hT₀_nonneg.trans hT
      dsimp only [W]
      positivity
    have hg_sq_le : ∫ t in T₀..T, t * ‖g t‖ ^ 2 ≤ ∫ t in Set.Ici T₀, t * ‖g t‖ ^ 2 :=
      intervalIntegral_le_integral_Ici_of_nonneg
        (hg_sq_int.mono_set (Set.Ici_subset_Ici.mpr ht₀_le_T₀))
        (fun t ht ↦ mul_nonneg (hT₀_nonneg.trans ht) (sq_nonneg _)) le_rfl hT
    have hg_le : R * (∫ t in T₀..T, ‖g t‖) ≤ R * (∫ t in Set.Ici T₀, ‖g t‖) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral_le_integral_Ici_of_nonneg
          (hg_int.mono_set (Set.Ici_subset_Ici.mpr ht₀_le_T₀))
          (fun _ _ ↦ norm_nonneg _) le_rfl hT)
        hR_nonneg
    change W T - W T₀ ≤ ∫ t in T₀..T, φ t at hftc
    rw [hsplit] at hftc
    linarith
  have hIcc : IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Icc t₀ T₀) :=
    (hgrad_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hunion : Set.Ici t₀ = Set.Icc t₀ T₀ ∪ Set.Ici T₀ := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro ht
      rcases le_total t T₀ with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact ht₀_le_T₀.trans ht
  rw [hunion]
  exact hIcc.union hIci_T₀

/-- Weighted square-integrability of the velocity along a perturbed steepest descent trajectory
with continuous perturbation $g$: $\int_{t_0}^{+\infty} t \|\dot{z}(t)\|^2\,dt < +\infty$. -/
theorem perturbedSteepestDescent_integrableOn_mul_norm_derivWithin_sq {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    IntegrableOn (fun t ↦ t * ‖derivWithin z (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) := by
  have hgrad := perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq
    hf hg_int hg_sq_int hz
  set T₀ : ℝ := max t₀ 0
  have ht₀_le_T₀ : t₀ ≤ T₀ := le_max_left t₀ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right t₀ 0
  have hrhs_cont : ContinuousOn (fun t ↦ t * ‖g t - gradient f (z t)‖ ^ 2) (Set.Ici t₀) :=
    continuousOn_id.mul
      ((hg_cont.sub (hf.continuous_gradient.comp_continuousOn hz.continuousOn)).norm.pow 2)
  have hIci_T₀ : IntegrableOn (fun t ↦ t * ‖g t - gradient f (z t)‖ ^ 2) (Set.Ici T₀) := by
    have hdom : IntegrableOn (fun t ↦ 2 * (t * ‖g t‖ ^ 2) + 2 * (t * ‖gradient f (z t)‖ ^ 2))
        (Set.Ici T₀) :=
      ((hg_sq_int.mono_set (Set.Ici_subset_Ici.mpr ht₀_le_T₀)).const_mul 2).add
        ((hgrad.mono_set (Set.Ici_subset_Ici.mpr ht₀_le_T₀)).const_mul 2)
    refine hdom.mono'
      ((hrhs_cont.mono (Set.Ici_subset_Ici.mpr ht₀_le_T₀)).aestronglyMeasurable measurableSet_Ici)
      ?_
    refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ici) fun t ht ↦ ?_
    have ht_nonneg : 0 ≤ t := hT₀_nonneg.trans ht
    have hnorm : ‖t * ‖g t - gradient f (z t)‖ ^ 2‖ = t * ‖g t - gradient f (z t)‖ ^ 2 :=
      Real.norm_of_nonneg (mul_nonneg ht_nonneg (sq_nonneg _))
    rw [hnorm]
    have htri : ‖g t - gradient f (z t)‖ ^ 2 ≤
        2 * ‖g t‖ ^ 2 + 2 * ‖gradient f (z t)‖ ^ 2 := by
      have h1 : ‖g t - gradient f (z t)‖ ^ 2 ≤ (‖g t‖ + ‖gradient f (z t)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      nlinarith [sq_nonneg (‖g t‖ - ‖gradient f (z t)‖)]
    nlinarith [mul_le_mul_of_nonneg_left htri ht_nonneg]
  have hIcc : IntegrableOn (fun t ↦ t * ‖g t - gradient f (z t)‖ ^ 2) (Set.Icc t₀ T₀) :=
    (hrhs_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hunion : Set.Ici t₀ = Set.Icc t₀ T₀ ∪ Set.Ici T₀ := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro ht
      rcases le_total t T₀ with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact ht₀_le_T₀.trans ht
  have hrhs_int : IntegrableOn (fun t ↦ t * ‖g t - gradient f (z t)‖ ^ 2) (Set.Ici t₀) := by
    rw [hunion]
    exact hIcc.union hIci_T₀
  refine hrhs_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
  rw [hz.derivWithin_eq ht]

private lemma tendsto_mul_sub_iInf_zero {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    Tendsto (fun t ↦ t * (f (z t) - ⨅ x, f x)) atTop (𝓝 0) := by
  have hint_val := perturbedSteepestDescent_integrableOn_sub_iInf hf hg_int hz
  let T₀ : ℝ := max (2 * max t₀ 0) 0
  have hval_cont : ContinuousOn (fun t ↦ f (z t) - ⨅ x, f x) (Set.Ici t₀) :=
    (hf.continuous.comp_continuousOn hz.continuousOn).sub continuousOn_const
  have hg_sq_cont : ContinuousOn (fun t ↦ ‖g t‖ ^ 2) (Set.Ici t₀) :=
    hg_cont.norm.pow 2
  have h_ineq : ∀ T : ℝ, T₀ ≤ T →
      0 ≤ (T / 2) * (f (z T) - ⨅ x, f x) ∧
        (T / 2) * (f (z T) - ⨅ x, f x) ≤
          (∫ t in Set.Ici (T / 2), (f (z t) - ⨅ x, f x)) +
            (1 / 2 : ℝ) * (∫ s in Set.Ici (T / 2), s * ‖g s‖ ^ 2) := by
    intro T hT
    have hT2_ge_t₀ : t₀ ≤ T / 2 := by
      have : 2 * max t₀ 0 ≤ T := (le_max_left _ 0).trans hT
      linarith [le_max_left t₀ 0]
    have hT2_nonneg : 0 ≤ T / 2 := by
      have : 0 ≤ T := (le_max_right _ 0).trans hT
      linarith
    have hT2_le_T : T / 2 ≤ T := by linarith
    refine ⟨mul_nonneg hT2_nonneg (hf.apply_sub_iInf_nonneg (z T)), ?_⟩
    have h_step : ∀ t ∈ Set.Icc (T / 2) T,
        f (z T) - ⨅ x, f x ≤
          (f (z t) - ⨅ x, f x) + (1 / 2 : ℝ) * ∫ s in (T / 2)..T, ‖g s‖ ^ 2 := by
      intro t ht
      have hsub : Set.Icc t T ⊆ Set.Ici t₀ :=
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (hT2_ge_t₀.trans ht.1))
      have hderiv : ∀ s ∈ Set.Ioo t T, HasDerivWithinAt (fun u ↦ f (z u) - ⨅ x, f x)
          ⟪gradient f (z s), g s - gradient f (z s)⟫_ℝ (Set.Ioi s) s :=
        fun s hs ↦ (hasDerivAt_comp_f hf hz
          (hT2_ge_t₀.trans_lt (ht.1.trans_lt hs.1))).hasDerivWithinAt
      have hle : ∀ s ∈ Set.Ioo t T,
          ⟪gradient f (z s), g s - gradient f (z s)⟫_ℝ ≤ (1 / 2 : ℝ) * ‖g s‖ ^ 2 := by
        intro s _
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs := real_inner_le_norm (gradient f (z s)) (g s)
        nlinarith [sq_nonneg (‖gradient f (z s)‖ - ‖g s‖)]
      have hφ_Icc : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ‖g s‖ ^ 2) (Set.Icc t T) :=
        ((hg_sq_cont.mono hsub).integrableOn_Icc).const_mul _
      have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.2
        (hval_cont.mono hsub) hderiv hφ_Icc hle
      have hmul : ∫ s in t..T, (1 / 2 : ℝ) * ‖g s‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∫ s in (T / 2)..T, ‖g s‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.2,
          intervalIntegral.integral_of_le hT2_le_T]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set
          ((hg_sq_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr hT2_ge_t₀))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Set.Ioc_subset_Ioc_left ht.1).eventuallySubset
      linarith
    have hsub_T : Set.Icc (T / 2) T ⊆ Set.Ici t₀ :=
      Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hT2_ge_t₀)
    have hint_lhs : IntervalIntegrable (fun _ : ℝ ↦ f (z T) - ⨅ x, f x) volume (T / 2) T :=
      intervalIntegrable_const
    have hint_rhs : IntervalIntegrable
        (fun t ↦ (f (z t) - ⨅ x, f x) + (1 / 2 : ℝ) * ∫ s in (T / 2)..T, ‖g s‖ ^ 2)
        volume (T / 2) T :=
      ((hval_cont.mono hsub_T).intervalIntegrable_of_Icc hT2_le_T).add intervalIntegrable_const
    have hint_mono := intervalIntegral.integral_mono_on hT2_le_T hint_lhs hint_rhs h_step
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add ((hval_cont.mono hsub_T).intervalIntegrable_of_Icc hT2_le_T)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hint_mono
    have hT_sub : T - T / 2 = T / 2 := by ring
    rw [hT_sub] at hint_mono
    have hterm1 : ∫ t in (T / 2)..T, (f (z t) - ⨅ x, f x) ≤
        ∫ t in Set.Ici (T / 2), (f (z t) - ⨅ x, f x) := by
      rw [intervalIntegral.integral_of_le hT2_le_T]
      exact setIntegral_mono_set (hint_val.mono_set (Set.Ici_subset_Ici.mpr hT2_ge_t₀))
        (Filter.Eventually.of_forall fun _ ↦ hf.apply_sub_iInf_nonneg _)
        (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallySubset
    have hterm2 : (T / 2) * ((1 / 2 : ℝ) * ∫ s in (T / 2)..T, ‖g s‖ ^ 2) ≤
        (1 / 2 : ℝ) * ∫ s in Set.Ici (T / 2), s * ‖g s‖ ^ 2 := by
      have h1 : (T / 2) * ∫ s in (T / 2)..T, ‖g s‖ ^ 2 =
          ∫ s in (T / 2)..T, (T / 2) * ‖g s‖ ^ 2 :=
        (intervalIntegral.integral_const_mul (T / 2) _).symm
      have h2 : ∫ s in (T / 2)..T, (T / 2) * ‖g s‖ ^ 2 ≤ ∫ s in (T / 2)..T, s * ‖g s‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hT2_le_T
          (((hg_sq_cont.mono hsub_T).const_mul _).intervalIntegrable_of_Icc hT2_le_T)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT2_le_T).mpr
            ((hg_sq_int.mono_set hsub_T).mono_set Set.Ioc_subset_Icc_self))
          fun s hs ↦ mul_le_mul_of_nonneg_right hs.1 (sq_nonneg _)
      have h3 : ∫ s in (T / 2)..T, s * ‖g s‖ ^ 2 ≤ ∫ s in Set.Ici (T / 2), s * ‖g s‖ ^ 2 :=
        intervalIntegral_le_integral_Ici_of_nonneg
          (hg_sq_int.mono_set (Set.Ici_subset_Ici.mpr hT2_ge_t₀))
          (fun s hs ↦ mul_nonneg (hT2_nonneg.trans hs) (sq_nonneg _)) le_rfl hT2_le_T
      linarith
    linarith
  have hT2_top : Tendsto (fun T : ℝ ↦ T / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hrhs_zero : Tendsto (fun T : ℝ ↦
      (∫ t in Set.Ici (T / 2), (f (z t) - ⨅ x, f x)) +
        (1 / 2 : ℝ) * (∫ s in Set.Ici (T / 2), s * ‖g s‖ ^ 2)) atTop (𝓝 0) := by
    have h1 := tendsto_integral_Ici_zero (μ := volume) (f := fun t ↦ f (z t) - ⨅ x, f x) hT2_top
    have h2 := (tendsto_integral_Ici_zero (μ := volume) (f := fun s ↦ s * ‖g s‖ ^ 2)
      hT2_top).const_mul (1 / 2 : ℝ)
    simpa only [add_zero, mul_zero] using h1.add h2
  have hhalf_zero : Tendsto (fun T ↦ (T / 2) * (f (z T) - ⨅ x, f x)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero ?_ ?_
    · filter_upwards [Filter.Ici_mem_atTop T₀] with T hT using (h_ineq T hT).1
    · filter_upwards [Filter.Ici_mem_atTop T₀] with T hT using (h_ineq T hT).2
  simpa only [mul_zero] using (hhalf_zero.const_mul 2).congr fun T ↦ by ring

/-- Objective value convergence rate along a perturbed steepest descent trajectory with
continuous integrable perturbation: $f(z(t)) - \inf_H f = o(1/t)$ as $t \to +\infty$. -/
theorem perturbedSteepestDescent_isLittleO_value {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    (fun t ↦ f (z t) - ⨅ x, f x) =o[atTop] (fun t ↦ t⁻¹) :=
  isLittleO_inv_of_tendsto_mul_zero (tendsto_mul_sub_iInf_zero hf hg_cont hg_int hg_sq_int hz)

/-- Gradient decay rate along a perturbed steepest descent trajectory with continuous integrable
perturbation: $\|\nabla f(z(t))\| = o(1/\sqrt{t})$ as $t \to +\infty$. -/
theorem perturbedSteepestDescent_isLittleO_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ (Real.sqrt t)⁻¹) := by
  obtain ⟨xStar, hxStar⟩ := hf.minimizers_nonempty
  set R : ℝ := ‖z t₀ - xStar‖ + ∫ r in Set.Ici t₀, ‖g r‖
  have hR_nonneg : 0 ≤ R := add_nonneg (norm_nonneg _)
    (setIntegral_nonneg measurableSet_Ici fun r _ ↦ norm_nonneg (g r))
  obtain ⟨L, hL_pos, hdescent⟩ := descent_ineq_on_closedBall hf hxStar hR_nonneg
  have hval_zero := tendsto_mul_sub_iInf_zero hf hg_cont hg_int hg_sq_int hz
  have hmul_sq_zero : Tendsto (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun t ↦ 2 * L * (t * (f (z t) - ⨅ x, f x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hval_zero.const_mul (2 * L)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
    · filter_upwards [Filter.Ici_mem_atTop (max t₀ 0)] with t ht
      exact mul_nonneg ((le_max_right t₀ 0).trans ht) (sq_nonneg _)
    · filter_upwards [Filter.Ici_mem_atTop (max t₀ 0)] with t ht
      have hmem : z t ∈ Metric.closedBall xStar R := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using
          perturbedSteepestDescent_norm_sub_le hf hg_int hz hxStar ((le_max_left t₀ 0).trans ht)
      have ht_nonneg : 0 ≤ t := (le_max_right t₀ 0).trans ht
      have hineq := hdescent (z t) hmem
      have hmul := mul_le_mul_of_nonneg_left hineq ht_nonneg
      linarith
  have hprod_zero : Tendsto (fun t ↦ Real.sqrt t * ‖gradient f (z t)‖) atTop (𝓝 0) := by
    have hsqrt := hmul_sq_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_mul ht, Real.sqrt_sq (norm_nonneg _)]
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht hinv
    exfalso
    exact (inv_pos.mpr (Real.sqrt_pos.mpr ht)).ne' hinv
  · exact hprod_zero.congr fun t ↦ by rw [div_inv_eq_mul, mul_comm]

end PerturbedAsymptotics

/-! ### Unperturbed steepest descent monotonicity and improved gradient rate -/

section UnperturbedSteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Monotonicity of the gradient norm along an unperturbed steepest descent trajectory:
$t \mapsto \|\nabla f(z(t))\|$ is nonincreasing on $[t_0, +\infty)$. -/
theorem steepestDescent_antitoneOn_norm_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {z : ℝ → H} (hz : IsSteepestDescent f t₀ z) :
    AntitoneOn (fun t ↦ ‖gradient f (z t)‖) (Set.Ici t₀) := by
  have hdiff_anti : ∀ h : ℝ, 0 < h →
      AntitoneOn (fun t ↦ ‖z (t + h) - z t‖ ^ 2) (Set.Ici t₀) := by
    intro h hh
    let w : ℝ → H := fun t ↦ z (t + h) - z t
    have hw_cont : ContinuousOn w (Set.Ici t₀) := by
      have hz_shift : ContinuousOn (fun t ↦ z (t + h)) (Set.Ici t₀) :=
        hz.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ le_add_of_le_of_nonneg ht hh.le
      exact hz_shift.sub hz.continuousOn
    have hnorm_cont : ContinuousOn (fun t ↦ ‖w t‖ ^ 2) (Set.Ici t₀) :=
      hw_cont.norm.pow 2
    have hnorm_deriv : ∀ t ∈ interior (Set.Ici t₀),
        HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
          (2 * ⟪w t, -(gradient f (z (t + h)) - gradient f (z t))⟫_ℝ)
          (interior (Set.Ici t₀)) t := by
      intro t ht
      rw [interior_Ici] at ht
      have ht_gt : t₀ < t := ht
      have hshift : HasDerivAt (fun u ↦ z (u + h)) (-gradient f (z (t + h))) t := by
        have h1 := hz.hasDerivAt (by linarith : t₀ < t + h)
        have h2 : HasDerivAt (fun u : ℝ ↦ u + h) 1 t := (hasDerivAt_id t).add_const h
        simpa only [Function.comp_def, one_smul] using h1.scomp t h2
      have hw_d : HasDerivAt w (-(gradient f (z (t + h)) - gradient f (z t))) t := by
        convert hshift.sub (hz.hasDerivAt ht_gt) using 1
        abel
      exact hw_d.norm_sq.hasDerivWithinAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hnorm_cont hnorm_deriv ?_
    intro t _
    have hmono := hf.monotone_gradient (z (t + h)) (z t)
    have heq : 2 * ⟪w t, -(gradient f (z (t + h)) - gradient f (z t))⟫_ℝ =
        -2 * ⟪gradient f (z (t + h)) - gradient f (z t), z (t + h) - z t⟫_ℝ := by
      rw [inner_neg_right, real_inner_comm]
      ring
    rw [heq]
    linarith
  have htend : ∀ t ≥ t₀,
      Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (z (t + h) - z t)‖) (𝓝[>] 0) (𝓝 ‖gradient f (z t)‖) := by
    intro t ht
    have hslope : Tendsto (slope z t) (𝓝[Set.Ici t₀ \ {t}] t) (𝓝 (-gradient f (z t))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hz.hasDerivWithinAt ht)
    have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[Set.Ici t₀ \ {t}] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [add_zero] using ((continuous_const_add t).tendsto 0).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact ⟨le_add_of_le_of_nonneg ht hh.le, (lt_add_of_pos_right t hh).ne'⟩
    have hcomp : Tendsto (fun h : ℝ ↦ h⁻¹ • (z (t + h) - z t)) (𝓝[>] 0)
        (𝓝 (-gradient f (z t))) := by
      refine (hslope.comp hshift).congr fun h ↦ ?_
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]
    simpa only [Function.comp_def, norm_neg] using continuous_norm.continuousAt.tendsto.comp hcomp
  intro t₁ ht₁ t₂ ht₂ hle
  have hquot_le : ∀ h : ℝ, 0 < h →
      ‖h⁻¹ • (z (t₂ + h) - z t₂)‖ ≤ ‖h⁻¹ • (z (t₁ + h) - z t₁)‖ := by
    intro h hh
    have hsq := hdiff_anti h hh ht₁ ht₂ hle
    have hmul : ‖h⁻¹ • (z (t₂ + h) - z t₂)‖ ^ 2 ≤ ‖h⁻¹ • (z (t₁ + h) - z t₁)‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    nlinarith [norm_nonneg (h⁻¹ • (z (t₂ + h) - z t₂)), norm_nonneg (h⁻¹ • (z (t₁ + h) - z t₁))]
  refine le_of_tendsto_of_tendsto (htend t₂ ht₂) (htend t₁ ht₁) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact hquot_le h hh

/-- Improved gradient decay rate for unperturbed steepest descent: $\|\nabla f(z(t))\| = o(1/t)$
as $t \to +\infty$. -/
theorem steepestDescent_isLittleO_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {z : ℝ → H} (hz : IsSteepestDescent f t₀ z) :
    (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ t⁻¹) := by
  have hg_int : IntegrableOn (fun t ↦ ‖(0 : ℝ → H) t‖) (Set.Ici t₀) := by
    simpa only [Pi.zero_apply, norm_zero] using integrableOn_zero
  have hg_sq_int : IntegrableOn (fun t ↦ t * ‖(0 : ℝ → H) t‖ ^ 2) (Set.Ici t₀) := by
    simpa only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using integrableOn_zero
  have hgrad_int : IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) :=
    perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq hf hg_int hg_sq_int
      hz.isPerturbedSteepestDescent
  have hanti : AntitoneOn (fun t ↦ ‖gradient f (z t)‖) (Set.Ici t₀) :=
    steepestDescent_antitoneOn_norm_gradient hf hz
  have hgrad_cont : ContinuousOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) :=
    continuousOn_id.mul ((hf.continuous_gradient.comp_continuousOn hz.continuousOn).norm.pow 2)
  let T₀ : ℝ := max (2 * max t₀ 0) 0
  have h_ineq : ∀ T : ℝ, T₀ ≤ T →
      0 ≤ (3 / 8 : ℝ) * (T * ‖gradient f (z T)‖) ^ 2 ∧
        (3 / 8 : ℝ) * (T * ‖gradient f (z T)‖) ^ 2 ≤
          ∫ t in Set.Ici (T / 2), t * ‖gradient f (z t)‖ ^ 2 := by
    intro T hT
    have hT2_ge_t₀ : t₀ ≤ T / 2 := by
      have : 2 * max t₀ 0 ≤ T := (le_max_left _ 0).trans hT
      linarith [le_max_left t₀ 0]
    have hT2_nonneg : 0 ≤ T / 2 := by
      have : 0 ≤ T := (le_max_right _ 0).trans hT
      linarith
    have hT2_le_T : T / 2 ≤ T := by linarith
    refine ⟨by positivity, ?_⟩
    have hmono_int : ∫ t in (T / 2)..T, t * ‖gradient f (z T)‖ ^ 2 ≤
        ∫ t in (T / 2)..T, t * ‖gradient f (z t)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hT2_le_T
        ((continuous_id.mul continuous_const).intervalIntegrable _ _)
        ((hgrad_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hT2_ge_t₀))).intervalIntegrable_of_Icc hT2_le_T)
        fun t ht ↦ ?_
      have hle := hanti (hT2_ge_t₀.trans ht.1) (hT2_ge_t₀.trans hT2_le_T) ht.2
      have hsq : ‖gradient f (z T)‖ ^ 2 ≤ ‖gradient f (z t)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact mul_le_mul_of_nonneg_left hsq (hT2_nonneg.trans ht.1)
    have hlhs_eval : ∫ t in (T / 2)..T, t * ‖gradient f (z T)‖ ^ 2 =
        (3 / 8 : ℝ) * (T * ‖gradient f (z T)‖) ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    have hrhs_le : ∫ t in (T / 2)..T, t * ‖gradient f (z t)‖ ^ 2 ≤
        ∫ t in Set.Ici (T / 2), t * ‖gradient f (z t)‖ ^ 2 :=
      intervalIntegral_le_integral_Ici_of_nonneg
        (hgrad_int.mono_set (Set.Ici_subset_Ici.mpr hT2_ge_t₀))
        (fun t ht ↦ mul_nonneg (hT2_nonneg.trans ht) (sq_nonneg _)) le_rfl hT2_le_T
    linarith
  have hT2_top : Tendsto (fun T : ℝ ↦ T / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hrhs_zero : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ici (T / 2), t * ‖gradient f (z t)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_integral_Ici_zero (f := fun t ↦ t * ‖gradient f (z t)‖ ^ 2) hT2_top
  have hscaled_zero : Tendsto (fun T ↦ (3 / 8 : ℝ) * (T * ‖gradient f (z T)‖) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (Filter.eventually_of_mem (Filter.Ici_mem_atTop T₀) fun T hT ↦ (h_ineq T hT).1)
      (Filter.eventually_of_mem (Filter.Ici_mem_atTop T₀) fun T hT ↦ (h_ineq T hT).2)
  have hsq_zero : Tendsto (fun T ↦ (T * ‖gradient f (z T)‖) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hscaled_zero.const_mul (8 / 3 : ℝ)).congr fun T ↦ by ring
  have hmul_zero : Tendsto (fun T ↦ T * ‖gradient f (z T)‖) atTop (𝓝 0) := by
    have hsqrt := hsq_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T hT
    exact Real.sqrt_sq (mul_nonneg hT (norm_nonneg _))
  exact isLittleO_inv_of_tendsto_mul_zero hmul_zero

/-- Uniqueness of unperturbed continuous steepest descent trajectories: if $z_1, z_2 :
[t_0, +\infty) \to H$ solve $\dot{z}(t) + \nabla f(z(t)) = 0$ for an admissible objective $f$ and
agree at $t_0$, then $z_1(t) = z_2(t)$ for all $t \ge t_0$. -/
theorem steepestDescent_unique {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {z₁ z₂ : ℝ → H}
    (hz₁ : IsSteepestDescent f t₀ z₁) (hz₂ : IsSteepestDescent f t₀ z₂)
    (h0 : z₁ t₀ = z₂ t₀) :
    ∀ t ≥ t₀, z₁ t = z₂ t := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖z₁ t - z₂ t‖ ^ 2
  have hφ_cont : ContinuousOn φ (Set.Ici t₀) :=
    continuousOn_const.mul ((hz₁.continuousOn.sub hz₂.continuousOn).norm.pow 2)
  have hφ_deriv : ∀ t ∈ interior (Set.Ici t₀),
      HasDerivWithinAt φ (-⟪gradient f (z₁ t) - gradient f (z₂ t), z₁ t - z₂ t⟫_ℝ)
        (interior (Set.Ici t₀)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ z₁ u - z₂ u) (-(gradient f (z₁ t) - gradient f (z₂ t))) t := by
      convert (hz₁.hasDerivAt ht).sub (hz₂.hasDerivAt ht) using 1
      abel
    have hsq := hd.norm_sq.const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (2 * ⟪z₁ t - z₂ t, -(gradient f (z₁ t) - gradient f (z₂ t))⟫_ℝ) =
        -⟪gradient f (z₁ t) - gradient f (z₂ t), z₁ t - z₂ t⟫_ℝ := by
      rw [inner_neg_right, real_inner_comm]
      ring
    rw [heq] at hsq
    exact hsq.hasDerivWithinAt
  have hφ_anti : AntitoneOn φ (Set.Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hφ_cont hφ_deriv fun t _ ↦
      neg_nonpos.mpr (hf.monotone_gradient (z₁ t) (z₂ t))
  intro t ht
  have hle : φ t ≤ φ t₀ := hφ_anti le_rfl ht ht
  have hφ0 : φ t₀ = 0 := by
    simp only [φ, h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
  have hsq : ‖z₁ t - z₂ t‖ ^ 2 ≤ 0 := by
    dsimp only [φ] at hle hφ0
    linarith
  have hnorm : ‖z₁ t - z₂ t‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (z₁ t - z₂ t)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end UnperturbedSteepestDescent

/-! ### Weak convergence and bundled asymptotic theorems -/

section BundledAsymptotics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence of a perturbed steepest descent trajectory $z(t)$ as $t \to +\infty$ to a
global minimizer $x^* \in \mathrm{argmin}_H f$. -/
theorem perturbedSteepestDescent_weak_converges {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    ∃ xStar, IsMinOn f Set.univ xStar ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hval_zero : Tendsto (fun t ↦ f (z t) - ⨅ x, f x) atTop (𝓝 0) :=
    (perturbedSteepestDescent_isLittleO_value hf hg_cont hg_int hg_sq_int hz).trans_tendsto
      tendsto_inv_atTop_zero
  have hval_iInf : Tendsto (fun t ↦ f (z t)) atTop (𝓝 (⨅ x, f x)) := by
    simpa only [zero_add] using (hval_zero.add_const (⨅ x, f x)).congr fun t ↦ by ring
  refine opial_continuous (S := {x : H | IsMinOn f Set.univ x}) (x := z) hf.minimizers_nonempty
    (fun zStar hzStar ↦ perturbedSteepestDescent_tendsto_norm_sub hf hg_int hz hzStar) ?_
  intro s hs xStar hweak
  exact hf.mem_minimizers_of_tendsto_toWeakSpace_of_tendsto_iInf hweak (hval_iInf.comp hs)

/-- Full asymptotic characterization of perturbed continuous steepest descent
$\dot{z}(t) + \nabla f(z(t)) = g(t)$ for continuous $g$ with
$\int_{t_0}^{+\infty} \|g(t)\|\,dt < +\infty$ and
$\int_{t_0}^{+\infty} t \|g(t)\|^2\,dt < +\infty$: establishes gradient decay
$\|\nabla f(z(t))\| = o(1/\sqrt{t})$, weighted square-integrability of velocity and gradient,
objective gap decay $f(z(t)) - \inf_H f = o(1/t)$, the improved unperturbed rate
$\|\nabla f(z(t))\| = o(1/t)$ when $g = 0$ on $[t_0, +\infty)$, and weak convergence to a global
minimizer. -/
theorem perturbedSteepestDescent_asymptotics {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici t₀))
    (hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici t₀))
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ (Real.sqrt t)⁻¹) ∧
      IntegrableOn (fun t ↦ t * ‖derivWithin z (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) ∧
      (fun t ↦ f (z t) - ⨅ x, f x) =o[atTop] (fun t ↦ t⁻¹) ∧
      ((∀ t ≥ t₀, g t = 0) → (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ t⁻¹)) ∧
      (∃ xStar, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  refine ⟨perturbedSteepestDescent_isLittleO_gradient hf hg_cont hg_int hg_sq_int hz,
    perturbedSteepestDescent_integrableOn_mul_norm_derivWithin_sq hf hg_cont hg_int hg_sq_int hz,
    perturbedSteepestDescent_integrableOn_mul_norm_gradient_sq hf hg_int hg_sq_int hz,
    perturbedSteepestDescent_isLittleO_value hf hg_cont hg_int hg_sq_int hz, ?_,
    perturbedSteepestDescent_weak_converges hf hg_cont hg_int hg_sq_int hz⟩
  intro hg0
  have hz0 : IsSteepestDescent f t₀ z := by
    rw [isSteepestDescent_iff]
    intro t ht
    simpa only [hg0 t ht, zero_sub] using hz.hasDerivWithinAt ht
  exact steepestDescent_isLittleO_gradient hf hz0

/-- Unperturbed continuous steepest descent specialization for `IsSteepestDescent`: gradient decay
$\|\nabla f(z(t))\| = o(1/t)$, weighted square-integrability of velocity and gradient, objective
gap decay $f(z(t)) - \inf_H f = o(1/t)$, and weak convergence to a global minimizer. -/
theorem steepestDescent_asymptotics {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {t₀ : ℝ} {z : ℝ → H} (hz : IsSteepestDescent f t₀ z) :
    (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ t⁻¹) ∧
      IntegrableOn (fun t ↦ t * ‖derivWithin z (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici t₀) ∧
      (fun t ↦ f (z t) - ⨅ x, f x) =o[atTop] (fun t ↦ t⁻¹) ∧
      (∃ xStar, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hg_int : IntegrableOn (fun t ↦ ‖(0 : ℝ → H) t‖) (Set.Ici t₀) := by
    simpa only [Pi.zero_apply, norm_zero] using integrableOn_zero
  have hg_sq_int : IntegrableOn (fun t ↦ t * ‖(0 : ℝ → H) t‖ ^ 2) (Set.Ici t₀) := by
    simpa only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using integrableOn_zero
  have hpert := perturbedSteepestDescent_asymptotics hf continuousOn_const hg_int hg_sq_int
    hz.isPerturbedSteepestDescent
  exact ⟨hpert.2.2.2.2.1 fun _ _ ↦ rfl, hpert.2.1, hpert.2.2.1, hpert.2.2.2.1, hpert.2.2.2.2.2⟩

/-- Non-vacuity witness for `perturbedSteepestDescent_asymptotics` with a strictly nonzero
perturbation $g(t) = e^{-2t} z_0$ ($z_0 \neq 0$) on $[0, +\infty)$ for
$f(x) = \frac{1}{2}\|x\|^2$ and $z(t) = (e^{-t} - e^{-2t}) z_0$. -/
theorem perturbedSteepestDescent_half_norm_sq_witness [Nontrivial H] :
    ∃ (f : H → ℝ) (g z : ℝ → H),
      IsAdmissibleObjective f ∧
      (∀ t ≥ (0 : ℝ), g t ≠ 0) ∧
      ContinuousOn g (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici 0) ∧
      IsPerturbedSteepestDescent f g 0 z ∧
      ((fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ (Real.sqrt t)⁻¹) ∧
        IntegrableOn (fun t ↦ t * ‖derivWithin z (Set.Ici 0) t‖ ^ 2) (Set.Ici 0) ∧
        IntegrableOn (fun t ↦ t * ‖gradient f (z t)‖ ^ 2) (Set.Ici 0) ∧
        (fun t ↦ f (z t) - ⨅ x, f x) =o[atTop] (fun t ↦ t⁻¹) ∧
        ((∀ t ≥ (0 : ℝ), g t = 0) →
          (fun t ↦ ‖gradient f (z t)‖) =o[atTop] (fun t ↦ t⁻¹)) ∧
        (∃ xStar, IsMinOn f Set.univ xStar ∧
          Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H xStar)))) := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : ℝ → H := fun t ↦ Real.exp (-2 * t) • z₀
  let z : ℝ → H := fun t ↦ (Real.exp (-t) - Real.exp (-2 * t)) • z₀
  have hf : IsAdmissibleObjective f := isAdmissibleObjective_half_norm_sq
  have hg_ne : ∀ t ≥ (0 : ℝ), g t ≠ 0 := fun t _ ↦ smul_ne_zero (Real.exp_ne_zero _) hz₀
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const).continuousOn
  have hexp2_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Set.Ici 0) := by
    refine integrableOn_Ici_of_nonneg_of_intervalIntegral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun t _ ↦ (Real.exp_pos _).le) (C := 1 / 2) fun T _ ↦ ?_
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * s)) (Real.exp (-2 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 : ℝ)
      convert h1.exp.const_mul (-(1 / 2 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
    simp only [mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-2 * T)]
  have hg_int : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ici 0) := by
    have hnorm : (fun t ↦ ‖g t‖) = fun t ↦ Real.exp (-2 * t) * ‖z₀‖ :=
      funext fun t ↦ by simp only [g, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    exact hexp2_int.mul_const ‖z₀‖
  have hexp4_int : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-4 * t)) (Set.Ici 0) := by
    refine integrableOn_Ici_of_nonneg_of_intervalIntegral_le
      (continuous_id.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      (fun t ht ↦ mul_nonneg ht (Real.exp_pos _).le) (C := 1 / 16) fun T _ ↦ ?_
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt
          (fun s : ℝ ↦ -(1 / 4 : ℝ) * s * Real.exp (-4 * s) - (1 / 16 : ℝ) * Real.exp (-4 * s))
          (t * Real.exp (-4 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-4 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ -(1 / 4 : ℝ) * s) (-(1 / 4 : ℝ)) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-(1 / 4 : ℝ))
      convert (h2.mul h1.exp).sub (h1.exp.const_mul (1 / 16 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T)]
    simp only [mul_zero, zero_mul, Real.exp_zero]
    have hnonneg : 0 ≤ ((1 / 4 : ℝ) * T + 1 / 16) * Real.exp (-4 * T) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hg_sq_int : IntegrableOn (fun t ↦ t * ‖g t‖ ^ 2) (Set.Ici 0) := by
    have hsq : (fun t ↦ t * ‖g t‖ ^ 2) = fun t ↦ (t * Real.exp (-4 * t)) * ‖z₀‖ ^ 2 := by
      ext t
      simp only [g, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_sq : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc t * (Real.exp (-2 * t) * ‖z₀‖) ^ 2 = t * Real.exp (-2 * t) ^ 2 * ‖z₀‖ ^ 2 := by ring
        _ = (t * Real.exp (-4 * t)) * ‖z₀‖ ^ 2 := by rw [hexp_sq]
    rw [hsq]
    exact hexp4_int.mul_const (‖z₀‖ ^ 2)
  have hz : IsPerturbedSteepestDescent f g 0 z := by
    rw [isPerturbedSteepestDescent_iff]
    intro t _
    simp only [f, gradient_half_norm_sq, id_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [id_eq, mul_neg_one] using (hasDerivAt_id t).fun_neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have h2' : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 : ℝ)
      convert h2'.exp using 1
      ring
    have hvec : HasDerivAt z ((-Real.exp (-t) - -2 * Real.exp (-2 * t)) • z₀) t :=
      (h1.sub h2).smul_const z₀
    have hrhs : (-Real.exp (-t) - -2 * Real.exp (-2 * t)) • z₀ = g t - z t := by
      simp only [g, z, ← sub_smul]
      congr 1
      ring
    rw [hrhs] at hvec
    exact hvec.hasDerivWithinAt
  exact ⟨f, g, z, hf, hg_ne, hg_cont, hg_int, hg_sq_int, hz,
    perturbedSteepestDescent_asymptotics hf hg_cont hg_int hg_sq_int hz⟩

end BundledAsymptotics

end Papers.arxiv_2301_00701
