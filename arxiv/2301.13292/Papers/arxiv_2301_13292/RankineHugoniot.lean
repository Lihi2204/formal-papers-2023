module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_13292.EntropySolution

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rankine–Hugoniot Jump Conditions Across $C^1$ Discontinuity Curves

Formalizes Section 1 (lines 84–97) of Panov (arXiv:2301.13292) for the degenerate nonlinear
parabolic equation
$$\partial_t u + v(u)\,\partial_x u - t\,\partial_x(a^2(u)\,\partial_x u) = 0$$
across a $C^1$ discontinuity curve $x = \gamma(t)$ inside $\Pi = \{(t, x) \mid t > 0\}$, under
standard Lean axioms. Oleinik entropy jump conditions, Figure 1 chord geometry, and the Burgers
shock witness are formalized in `Papers/arxiv_2301_13292/OleinikCondition.lean`.

## Main declarations

- Interior PDE on smooth subdomains: `IsParabolicWeakSolution.conservative_pde_on`,
  `IsParabolicEntropySolution.conservative_pde_on`.
- Reusable shear integration by parts and pointwise extraction: `continuousOn_sndDeriv_along`,
  `integral_jump_ibp_of_pde`, `jump_ibp_ineq_of_pde`, `extract_pointwise_jump_le_zero`.
- Weak jump IBP and Rankine–Hugoniot conditions:
  `parabolicWeak_jump_identity`, `diffFlux_jump_eq_zero_of_isParabolicWeakSolution`, and
  `rankineHugoniot_of_isParabolicWeakSolution`.
- Side-extension bridges and piecewise-$C^2$ specializations: `phi_eq_advectiveFlux_of_eqOn_sides`,
  `diffFlux_eq_diffusionPotential_of_eqOn_sides`, `contDiff_advectiveFlux_of_continuous`,
  `contDiff_diffusionPotential_of_contDiff`, `diffFlux_jump_eq_zero_of_smooth`, and
  `rankineHugoniot_of_smooth`.

## Source correspondence

- `NonltDiff.tex`:
  - L84: `IsParabolicWeakSolution.conservative_pde_on`,
    `IsParabolicEntropySolution.conservative_pde_on`, `diffFlux_jump_eq_zero_of_smooth`,
    `rankineHugoniot_of_smooth`.
  - L85--91, `\label{disc}`: `parabolicWeak_jump_identity`.
  - L92--97, `\label{RG}`: `diffFlux_jump_eq_zero_of_isParabolicWeakSolution`,
    `rankineHugoniot_of_isParabolicWeakSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory TopologicalSpace
open scoped Distributions Topology

/-! ### Section 1: Interior Conservative PDE on Smooth Subdomains -/

section ConservativePDE

private lemma hasDerivAt_fst_of_contDiffAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g p) : HasDerivAt (fun t ↦ g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_snd_of_contDiffAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ 1 g p) : HasDerivAt (fun x ↦ g (p.1, x)) (fderiv ℝ g p (0, 1)) p.2 :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma integrable_fderiv_dir_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ H p v) volume :=
  ((hH.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp <| by
        simp [(notMem_tsupport_iff_eventuallyEq.mp hnp).fderiv_eq])

private lemma integrable_deriv_fst_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun t ↦ H (t, p.2)) p.1) volume :=
  (integrable_fderiv_dir_of_contDiff hH hsupp (1, 0)).congr
    (Filter.Eventually.of_forall fun _ ↦ (hasDerivAt_fst_of_contDiffAt hH.contDiffAt).deriv.symm)

private lemma integrable_deriv_snd_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun x ↦ H (p.1, x)) p.2) volume :=
  (integrable_fderiv_dir_of_contDiff hH hsupp (0, 1)).congr
    (Filter.Eventually.of_forall fun _ ↦ (hasDerivAt_snd_of_contDiffAt hH.contDiffAt).deriv.symm)

private lemma integral_deriv_eq_zero_of_hasCompactSupport' {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let b : ℝ := max R 0 + 1
  have hnb : ∀ {x : ℝ}, x ∈ tsupport g → |x| ≤ R :=
    fun hm ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hm
  have hbd : ∀ {x : ℝ}, R < |x| → g x = 0 :=
    fun hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ (hnb hm).not_gt hx
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -b) (b := b) fun t ht ↦ by
      have hcb := abs_le.mp (hnb (support_deriv_subset ht))
      exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-b) b),
    hbd (by rw [abs_of_nonneg (by positivity : 0 ≤ b)]; linarith [le_max_left R 0]),
    hbd (by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ b)]; linarith [le_max_left R 0]),
    sub_self]

private lemma integral_deriv_fst_eq_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) : ∫ p : ℝ × ℝ, deriv (fun t ↦ H (t, p.2)) p.1 = 0 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _
    (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_fst_of_contDiff hH hsupp)]
  simp [show ∀ y : ℝ, ∫ t : ℝ, deriv (fun s ↦ H (s, y)) t = 0 from fun y ↦
    integral_deriv_eq_zero_of_hasCompactSupport'
      (hH.comp ((contDiff_id (E := ℝ)).prodMk contDiff_const))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
        fun s hs ↦ ⟨(s, y), subset_tsupport _ hs, rfl⟩)]

private lemma integral_deriv_snd_eq_zero {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) : ∫ p : ℝ × ℝ, deriv (fun x ↦ H (p.1, x)) p.2 = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_snd_of_contDiff hH hsupp)]
  simp [show ∀ t : ℝ, ∫ x : ℝ, deriv (fun y ↦ H (t, y)) x = 0 from fun t ↦
    integral_deriv_eq_zero_of_hasCompactSupport'
      (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ))))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩)]

private lemma integral_four_terms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x - f₄ x) ∂μ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) - ∫ x, f₄ x ∂μ := by
  have ha := integral_sub ((h₁.add h₂).add h₃) h₄
  have hb := integral_add (h₁.add h₂) h₃
  have hc := integral_add h₁ h₂
  dsimp only [Pi.sub_apply, Pi.add_apply] at ha hb hc
  rw [ha, hb, hc]

private lemma integrable_mul_of_continuousOn {U : Set (ℝ × ℝ)} {h w : ℝ × ℝ → ℝ}
    (hh : ContinuousOn h U) (hw_cont : Continuous w) (hw_cs : HasCompactSupport w)
    (hw_ts : tsupport w ⊆ U) : Integrable (fun p ↦ h p * w p) volume :=
  (((hh.mono hw_ts).mul hw_cont.continuousOn).integrableOn_compact hw_cs.isCompact
    |>.integrable_indicator (isClosed_tsupport w).measurableSet).congr
    (Filter.Eventually.of_forall fun p ↦ by
      by_cases hp : p ∈ tsupport w
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp])

private lemma contDiff_mul_of_contDiffAt_on {U : Set (ℝ × ℝ)} {h w : ℝ × ℝ → ℝ}
    (hh : ∀ p ∈ U, ContDiffAt ℝ 1 h p) (hw_cd : ContDiff ℝ 1 w)
    (hw_ts : tsupport w ⊆ U) : ContDiff ℝ 1 (fun p ↦ h p * w p) :=
  contDiff_iff_contDiffAt.mpr fun p ↦ by
    by_cases hp : p ∈ U
    · exact (hh p hp).mul hw_cd.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (hw_ts hm)] with q hq
      dsimp only [Pi.zero_apply] at hq; rw [hq, mul_zero]

private lemma deriv_mul_zero_of_contDiffAt_on {U : Set (ℝ × ℝ)} {h w : ℝ × ℝ → ℝ}
    (hh : ∀ p ∈ U, ContDiffAt ℝ 1 h p) (hw_cd : ContDiff ℝ 1 w)
    (hw_cs : HasCompactSupport w) (hw_ts : tsupport w ⊆ U) :
    (Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h (s, p.2) * w (s, p.2)) p.1) volume ∧
      ∫ p : ℝ × ℝ, deriv (fun s ↦ h (s, p.2) * w (s, p.2)) p.1 = 0) ∧
    (Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ h (p.1, y) * w (p.1, y)) p.2) volume ∧
      ∫ p : ℝ × ℝ, deriv (fun y ↦ h (p.1, y) * w (p.1, y)) p.2 = 0) := by
  have hcd := contDiff_mul_of_contDiffAt_on hh hw_cd hw_ts
  have hcs : HasCompactSupport (fun p ↦ h p * w p) := hw_cs.mul_left
  exact ⟨⟨integrable_deriv_fst_of_contDiff hcd hcs, integral_deriv_fst_eq_zero hcd hcs⟩,
    ⟨integrable_deriv_snd_of_contDiff hcd hcs, integral_deriv_snd_eq_zero hcd hcs⟩⟩

private noncomputable def pdeRes (e q B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ e (s, p.2)) p.1 + deriv (fun y ↦ q (p.1, y)) p.2 -
    p.1 * deriv (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) p.2

private lemma contDiffAt_sndDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {B : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 2 B U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ 1 (fun r : ℝ × ℝ ↦ deriv (fun z ↦ B (r.1, z)) r.2) p := by
  have hev : (fun r : ℝ × ℝ ↦ deriv (fun z ↦ B (r.1, z)) r.2) =ᶠ[𝓝 p]
      fun r ↦ fderiv ℝ B r (0, 1) := by
    filter_upwards [hU.mem_nhds hp] with r hr
    exact (hasDerivAt_snd_of_contDiffAt ((hB.contDiffAt (hU.mem_nhds hr)).of_le
      (by norm_num))).deriv
  exact (((hB.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_num)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

/-- Continuity of $t \mapsto \partial_x B(t, \gamma(t))$ along a continuous curve
$x = \gamma(t)$ inside an open set $U$ where $B \in C^2(U)$. -/
lemma continuousOn_sndDeriv_along {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {B : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 2 B U) {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ContinuousOn (fun t : ℝ ↦ deriv (fun y ↦ B (t, y)) (γ t)) {t : ℝ | (t, γ t) ∈ U} := by
  intro t ht
  have hca : ContinuousAt (fun x : ℝ ↦ deriv (fun y ↦ B (x, y)) (γ x)) t :=
    ContinuousAt.comp (f := fun x : ℝ ↦ (x, γ x))
      (contDiffAt_sndDeriv hU_open hB ht).continuousAt
      (continuous_id.prodMk hγ).continuousAt
  exact hca.continuousWithinAt

private lemma continuousOn_pdeRes {U : Set (ℝ × ℝ)} (hU : IsOpen U) {e q B : ℝ × ℝ → ℝ}
    (he : ContDiffOn ℝ 1 e U) (hq : ContDiffOn ℝ 1 q U) (hB : ContDiffOn ℝ 2 B U) :
    ContinuousOn (pdeRes e q B) U := by
  classical
  let Bx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ B p (0, 1)
  have hBx_cd : ∀ p ∈ U, ContDiffAt ℝ 1 Bx p := fun p hp ↦
    (((hB.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_num)).clm_apply contDiffAt_const)
  have hBx_eq : ∀ p ∈ U, deriv (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) p.2 =
      fderiv ℝ Bx p (0, 1) := fun p hp ↦ by
    have hev : (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) =ᶠ[𝓝 p.2] fun y ↦ Bx (p.1, y) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hp)] with y hy
      exact (hasDerivAt_snd_of_contDiffAt ((hB.contDiffAt (hU.mem_nhds hy)).of_le
        (by norm_num))).deriv
    rw [hev.deriv_eq]; exact (hasDerivAt_snd_of_contDiffAt (hBx_cd p hp)).deriv
  intro p hp
  have he_at := he.contDiffAt (hU.mem_nhds hp)
  have hq_at := hq.contDiffAt (hU.mem_nhds hp)
  have hc1 := ((he_at.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
    (continuousAt_const (y := ((1, 0) : ℝ × ℝ))))
  have hc2 := ((hq_at.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
    (continuousAt_const (y := ((0, 1) : ℝ × ℝ))))
  have hc3 := continuousAt_fst.fun_mul
    (((hBx_cd p hp).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      (continuousAt_const (y := ((0, 1) : ℝ × ℝ))))
  refine ((hc1.fun_add hc2).fun_sub hc3).continuousWithinAt.congr (fun q hqU ↦ ?_) ?_
  · rw [pdeRes, (hasDerivAt_fst_of_contDiffAt (he.contDiffAt (hU.mem_nhds hqU))).deriv,
      (hasDerivAt_snd_of_contDiffAt (hq.contDiffAt (hU.mem_nhds hqU))).deriv, hBx_eq q hqU]
  · rw [pdeRes, (hasDerivAt_fst_of_contDiffAt he_at).deriv,
      (hasDerivAt_snd_of_contDiffAt hq_at).deriv, hBx_eq p hp]

private lemma ibp_pointwise_eq_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {e q B : ℝ × ℝ → ℝ}
    (he : ContDiffOn ℝ 1 e U) (hq : ContDiffOn ℝ 1 q U) (hB : ContDiffOn ℝ 2 B U)
    (f : TestFunction upperHalfPlanePi ℝ 2) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun s ↦ e (s, p.2) * f (s, p.2)) p.1 +
      deriv (fun y ↦ q (p.1, y) * f (p.1, y)) p.2 +
      deriv (fun y ↦ p.1 * B (p.1, y) * dx f (p.1, y)) p.2 -
      deriv (fun y ↦ p.1 * deriv (fun z ↦ B (p.1, z)) y * f (p.1, y)) p.2 =
      pdeRes e q B p * f p + (e p * dt f p + q p * dx f p + p.1 * B p * dxx f p) := by
  have hf1 : ContDiff ℝ 1 (f : ℝ × ℝ → ℝ) := f.contDiff.of_le (by norm_num)
  have he_at := he.contDiffAt (hU.mem_nhds hp)
  have hq_at := hq.contDiffAt (hU.mem_nhds hp)
  have hB_at := hB.contDiffAt (hU.mem_nhds hp)
  have hBx_at : HasDerivAt (fun y ↦ deriv (fun z ↦ B (p.1, z)) y)
      (fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (fun z ↦ B (r.1, z)) r.2) p (0, 1)) p.2 :=
    hasDerivAt_snd_of_contDiffAt (contDiffAt_sndDeriv hU hB hp)
  have h1 := ((hasDerivAt_fst_of_contDiffAt he_at).fun_mul
    (hasDerivAt_fst_of_contDiffAt hf1.contDiffAt)).deriv
  have h2 := ((hasDerivAt_snd_of_contDiffAt hq_at).fun_mul
    (hasDerivAt_snd_of_contDiffAt hf1.contDiffAt)).deriv
  have h3 := (((hasDerivAt_snd_of_contDiffAt (hB_at.of_le (by norm_num))).const_mul p.1).fun_mul
    (hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt)).deriv
  have h4 := ((hBx_at.const_mul p.1).fun_mul
    (hasDerivAt_snd_of_contDiffAt hf1.contDiffAt)).deriv
  rw [(hasDerivAt_fst_of_contDiffAt he_at).deriv.symm,
    (hasDerivAt_fst_of_contDiffAt hf1.contDiffAt).deriv.symm, ← dt_apply] at h1
  rw [(hasDerivAt_snd_of_contDiffAt hq_at).deriv.symm,
    (hasDerivAt_snd_of_contDiffAt hf1.contDiffAt).deriv.symm, ← dx_apply] at h2
  rw [(hasDerivAt_snd_of_contDiffAt (hB_at.of_le (by norm_num))).deriv.symm,
    (hasDerivAt_snd_of_contDiffAt (contDiff_dx f).contDiffAt).deriv.symm] at h3
  rw [hBx_at.deriv.symm,
    (hasDerivAt_snd_of_contDiffAt hf1.contDiffAt).deriv.symm, ← dx_apply] at h4
  have hdx_eq : deriv (fun y ↦ dx f (p.1, y)) p.2 = dxx f p := by
    rw [dxx_apply]; congr 1; funext y; exact dx_apply f (p.1, y)
  rw [hdx_eq] at h3
  rw [h1, h2, h3, h4]; dsimp only [pdeRes]; ring

private lemma ibp_pointwise_eq_notMem {U : Set (ℝ × ℝ)} (e q B : ℝ × ℝ → ℝ)
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf : tsupport (f : ℝ × ℝ → ℝ) ⊆ U)
    {p : ℝ × ℝ} (hp : p ∉ U) :
    deriv (fun s ↦ e (s, p.2) * f (s, p.2)) p.1 +
      deriv (fun y ↦ q (p.1, y) * f (p.1, y)) p.2 +
      deriv (fun y ↦ p.1 * B (p.1, y) * dx f (p.1, y)) p.2 -
      deriv (fun y ↦ p.1 * deriv (fun z ↦ B (p.1, z)) y * f (p.1, y)) p.2 = 0 := by
  have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (hf hm)
  have h0f : (f : ℝ × ℝ → ℝ) =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
  have h0dx : dx f =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnt (tsupport_dx_subset f hm)
  have hdz : ∀ (a : ℝ → ℝ) {b : ℝ → ℝ} {x : ℝ}, b =ᶠ[𝓝 x] 0 →
      deriv (fun y ↦ a y * b y) x = 0 := fun a {b x} hb ↦
    ((by filter_upwards [hb] with y hy; simp [hy] :
      (fun y ↦ a y * b y) =ᶠ[𝓝 x] 0).deriv_eq).trans (by simp)
  have hf_fst : (fun s ↦ f (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s, p.2)).continuousAt.eventually h0f
  have hf_snd : (fun y ↦ f (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
    (by fun_prop : Continuous fun y : ℝ ↦ (p.1, y)).continuousAt.eventually h0f
  have hdx_snd : (fun y ↦ dx f (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
    (by fun_prop : Continuous fun y : ℝ ↦ (p.1, y)).continuousAt.eventually h0dx
  rw [hdz (fun s ↦ e (s, p.2)) hf_fst, hdz (fun y ↦ q (p.1, y)) hf_snd,
    hdz (fun y ↦ p.1 * B (p.1, y)) hdx_snd,
    hdz (fun y ↦ p.1 * deriv (fun z ↦ B (p.1, z)) y) hf_snd]
  ring

/-- On any open subdomain $D \subseteq \Pi$ where $(u, \varphi(u), A(u))$ admit extensions
$(u_s, \varphi_s, A_s)$ with $u_s, \varphi_s \in C^1(D)$ and $A_s \in C^2(D)$, any weak solution
satisfies the conservative PDE $\partial_t u_s + \partial_x \varphi_s - t\,\partial_{xx} A_s = 0$
pointwise on $D$ (`NonltDiff.tex:84`, generalized to piecewise coefficients). -/
theorem IsParabolicWeakSolution.conservative_pde_on {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicWeakSolution v a u₀ u)
    {D : Set (ℝ × ℝ)} (hD_open : IsOpen D)
    (hD_sub : D ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {u_s phi_s A_s : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u_s D)
    (hphi_cd : ContDiffOn ℝ 1 phi_s D)
    (hA_cd : ContDiffOn ℝ 2 A_s D)
    (hu_eq : Set.EqOn u u_s D)
    (hphi_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phi_s D)
    (hA_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) A_s D) :
    ∀ p ∈ D,
      deriv (fun s ↦ u_s (s, p.2)) p.1 + deriv (fun y ↦ phi_s (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ A_s (p.1, z)) y) p.2 = 0 := by
  classical
  have hg_cont := continuousOn_pdeRes hD_open hu_cd hphi_cd hA_cd
  refine continuousOn_eq_zero_of_integral_mul_testFunction_eq_zero hD_open hD_sub hg_cont ?_
  intro f hf_sub
  have hf1_cd : ContDiff ℝ 1 (f : ℝ × ℝ → ℝ) := f.contDiff.of_le (by norm_num)
  obtain ⟨⟨hi1, hz1⟩, _⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ hu_cd.contDiffAt (hD_open.mem_nhds hp)) hf1_cd f.hasCompactSupport hf_sub
  obtain ⟨_, ⟨hi2, hz2⟩⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ hphi_cd.contDiffAt (hD_open.mem_nhds hp)) hf1_cd f.hasCompactSupport hf_sub
  obtain ⟨_, ⟨hi3, hz3⟩⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ contDiffAt_fst.mul ((hA_cd.contDiffAt (hD_open.mem_nhds hp)).of_le (by norm_num)))
    (contDiff_dx f) (hasCompactSupport_dx f) ((tsupport_dx_subset f).trans hf_sub)
  obtain ⟨_, ⟨hi4, hz4⟩⟩ := deriv_mul_zero_of_contDiffAt_on
    (fun p hp ↦ contDiffAt_fst.mul (contDiffAt_sndDeriv hD_open hA_cd hp))
    hf1_cd f.hasCompactSupport hf_sub
  have hsum : ∫ p : ℝ × ℝ, (deriv (fun s ↦ u_s (s, p.2) * f (s, p.2)) p.1 +
      deriv (fun y ↦ phi_s (p.1, y) * f (p.1, y)) p.2 +
      deriv (fun y ↦ p.1 * A_s (p.1, y) * dx f (p.1, y)) p.2 -
      deriv (fun y ↦ p.1 * deriv (fun z ↦ A_s (p.1, z)) y * f (p.1, y)) p.2) = 0 := by
    rw [integral_four_terms hi1 hi2 hi3 hi4, hz1, hz2, hz3, hz4]; ring
  let W : ℝ × ℝ → ℝ := fun p ↦ u_s p * dt f p + phi_s p * dx f p + p.1 * A_s p * dxx f p
  let W₀ : ℝ × ℝ → ℝ := fun p ↦
    u p * dt f p + advectiveFlux v (u p) * dx f p + p.1 * diffusionPotential a (u p) * dxx f p
  have hsplit : (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ u_s (s, p.2) * f (s, p.2)) p.1 +
        deriv (fun y ↦ phi_s (p.1, y) * f (p.1, y)) p.2 +
        deriv (fun y ↦ p.1 * A_s (p.1, y) * dx f (p.1, y)) p.2 -
        deriv (fun y ↦ p.1 * deriv (fun z ↦ A_s (p.1, z)) y * f (p.1, y)) p.2) =
      fun p ↦ D.indicator (fun p ↦ pdeRes u_s phi_s A_s p * f p) p + W p := funext fun p ↦ by
    by_cases hp : p ∈ D
    · rw [ibp_pointwise_eq_mem hD_open hu_cd hphi_cd hA_cd f hp, Set.indicator_of_mem hp]
    · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (hf_sub hm)
      rw [ibp_pointwise_eq_notMem u_s phi_s A_s hf_sub hp, Set.indicator_of_notMem hp, zero_add]
      simp only [W, dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
        dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hint_gf : Integrable (D.indicator (fun p ↦ pdeRes u_s phi_s A_s p * f p)) volume :=
    (integrable_mul_of_continuousOn hg_cont f.continuous f.hasCompactSupport hf_sub).indicator
      hD_open.measurableSet
  have hWeq : W = W₀ := funext fun p ↦ by
    by_cases hp : p ∈ D
    · have hp1 := hphi_eq hp; have hp2 := hA_eq hp; dsimp only at hp1 hp2
      dsimp only [W, W₀]; rw [hp1, hp2, hu_eq hp]
    · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (hf_sub hm)
      simp only [W, W₀, dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
        dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hint_w : Integrable W volume :=
    (((integrable_mul_of_continuousOn hu_cd.continuousOn (continuous_dt f) (hasCompactSupport_dt f)
        ((tsupport_dt_subset f).trans hf_sub)).add
      (integrable_mul_of_continuousOn hphi_cd.continuousOn (continuous_dx f)
        (hasCompactSupport_dx f) ((tsupport_dx_subset f).trans hf_sub))).add
      ((integrable_mul_of_continuousOn (continuousOn_fst.mul hA_cd.continuousOn) (continuous_dxx f)
        (hasCompactSupport_dxx f) fun p hp ↦ hf_sub <| closure_minimal (fun q hq ↦
          Classical.byContradiction fun hnq ↦ (Function.mem_support.mp hq)
            (dxx_eq_zero_of_notMem_tsupport f hnq)) (isClosed_tsupport _) hp).congr
        (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply])))
  have hW_int_eq : ∫ p : ℝ × ℝ, W p = 0 := by
    rw [hWeq, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (f.tsupport_subset hm)
      simp only [W₀, dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
        dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]]
    exact hu.weak_eq f
  rw [hsplit, integral_add hint_gf hint_w, hW_int_eq, add_zero,
    integral_indicator hD_open.measurableSet] at hsum; exact hsum

/-- Entropy solution specialization of `IsParabolicWeakSolution.conservative_pde_on`. -/
theorem IsParabolicEntropySolution.conservative_pde_on {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {D : Set (ℝ × ℝ)} (hD_open : IsOpen D)
    (hD_sub : D ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {u_s phi_s A_s : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u_s D)
    (hphi_cd : ContDiffOn ℝ 1 phi_s D)
    (hA_cd : ContDiffOn ℝ 2 A_s D)
    (hu_eq : Set.EqOn u u_s D)
    (hphi_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phi_s D)
    (hA_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) A_s D) :
    ∀ p ∈ D,
      deriv (fun s ↦ u_s (s, p.2)) p.1 + deriv (fun y ↦ phi_s (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ A_s (p.1, z)) y) p.2 = 0 :=
  (hu.isParabolicWeakSolution hv_loc ha_loc).conservative_pde_on hD_open hD_sub hu_cd hphi_cd
    hA_cd hu_eq hphi_eq hA_eq

end ConservativePDE

/-! ### Section 2: Shear IBP and Rankine–Hugoniot -/

section RankineHugoniotConditions

private lemma integral_deriv_Iio_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (c : ℝ) : ∫ x in Set.Iio c, deriv g x = g c := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let a : ℝ := min (-R - 1) (c - 1)
  have hca : a ≤ c := (min_le_right _ _).trans (by linarith)
  have hga : g a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hcb := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hm)
    linarith [min_le_left (-R - 1) (c - 1)]
  have hae : (Set.Iio c).indicator (deriv g) =ᵐ[volume] (Set.Ioc a c).indicator (deriv g) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ c} = 0)] with x hxc
    by_cases hx_lt : x < c
    · by_cases hax : a < x
      · simp [Set.indicator_of_mem, hx_lt, hax, hx_lt.le]
      · have hzero : deriv g x = 0 := by
          by_contra hne
          have hcb := abs_le.mp (by
            simpa [Metric.mem_closedBall, Real.dist_eq] using hR (support_deriv_subset hne))
          linarith [min_le_left (-R - 1) (c - 1), not_lt.mp hax]
        simp [Set.indicator, hx_lt, hax, hzero]
    · have hx_gt : c < x := lt_of_le_of_ne (not_lt.mp hx_lt) (Ne.symm hxc)
      simp [Set.indicator_of_notMem, hx_lt, hx_gt.not_ge]
  rw [← integral_indicator measurableSet_Iio, integral_congr_ae hae,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hca,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable a c), hga, sub_zero]

private lemma integral_deriv_Ioi_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (c : ℝ) : ∫ x in Set.Ioi c, deriv g x = -g c := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let b : ℝ := max (R + 1) (c + 1)
  have hcb : c ≤ b := (le_max_right _ _).trans' (by linarith)
  have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hcb' := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hm)
    linarith [le_max_left (R + 1) (c + 1)]
  have heq : (Set.Ioi c).indicator (deriv g) = (Set.Ioc c b).indicator (deriv g) :=
    funext fun x ↦ by
      by_cases hcx : c < x
      · by_cases hxb : x ≤ b
        · simp [Set.indicator_of_mem, hcx, hxb]
        · have hzero : deriv g x = 0 := by
            by_contra hne
            have hcb' := abs_le.mp (by
              simpa [Metric.mem_closedBall, Real.dist_eq] using hR (support_deriv_subset hne))
            linarith [le_max_left (R + 1) (c + 1), not_le.mp hxb]
          simp [Set.indicator, hcx, hxb, hzero]
      · simp [Set.indicator_of_notMem, hcx]
  rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hcb,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable c b), hgb, zero_sub]

private lemma integral_deriv_snd_lt_curve {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ∫ p in {p : ℝ × ℝ | p.2 < γ p.1}, deriv (fun y ↦ H (p.1, y)) p.2 =
      ∫ t : ℝ, H (t, γ t) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 < γ p.1} :=
    (isOpen_lt continuous_snd (hγ.comp continuous_fst)).measurableSet
  have hint := (integrable_deriv_snd_of_contDiff hH hsupp).indicator hm
  rw [← integral_indicator hm, Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [show (fun x ↦ {p : ℝ × ℝ | p.2 < γ p.1}.indicator
        (fun p ↦ deriv (fun y ↦ H (p.1, y)) p.2) (t, x)) =
      (Set.Iio (γ t)).indicator (fun x ↦ deriv (fun y ↦ H (t, y)) x) from
      funext fun x ↦ by by_cases hx : x < γ t <;> simp [Set.indicator, hx],
    integral_indicator measurableSet_Iio]
  exact integral_deriv_Iio_eq (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ))))
    (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩) (γ t)

private lemma integral_deriv_snd_gt_curve {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ∫ p in {p : ℝ × ℝ | γ p.1 < p.2}, deriv (fun y ↦ H (p.1, y)) p.2 =
      -∫ t : ℝ, H (t, γ t) := by
  have hm : MeasurableSet {p : ℝ × ℝ | γ p.1 < p.2} :=
    (isOpen_lt (hγ.comp continuous_fst) continuous_snd).measurableSet
  have hint := (integrable_deriv_snd_of_contDiff hH hsupp).indicator hm
  rw [← integral_indicator hm, Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [show (fun x ↦ {p : ℝ × ℝ | γ p.1 < p.2}.indicator
        (fun p ↦ deriv (fun y ↦ H (p.1, y)) p.2) (t, x)) =
      (Set.Ioi (γ t)).indicator (fun x ↦ deriv (fun y ↦ H (t, y)) x) from
      funext fun x ↦ by by_cases hx : γ t < x <;> simp [Set.indicator, hx],
    integral_indicator measurableSet_Ioi]
  exact integral_deriv_Ioi_eq (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ))))
    (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩) (γ t)

private lemma shear_deriv_eq {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (t y : ℝ) :
    deriv (fun s ↦ H (s, γ s + y)) t =
      deriv (fun s ↦ H (s, γ t + y)) t +
        deriv γ t * deriv (fun x ↦ H (t, x)) (γ t + y) := by
  have hHd := (hH.differentiable one_ne_zero (t, γ t + y)).hasFDerivAt
  have hγd := (hγ.differentiable one_ne_zero t).hasDerivAt
  have hc : HasDerivAt (fun s ↦ H (s, γ s + y))
      (fderiv ℝ H (t, γ t + y) (1, deriv γ t)) t :=
    hHd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hγd.add_const y))
  rw [hc.deriv,
    show ((1 : ℝ), deriv γ t) = (1, 0) + deriv γ t • (0, 1) from Prod.ext (by simp) (by simp),
    map_add, map_smul, smul_eq_mul,
    (hasDerivAt_fst_of_contDiffAt (hH.contDiffAt (x := (t, γ t + y)))).deriv,
    (hasDerivAt_snd_of_contDiffAt (hH.contDiffAt (x := (t, γ t + y)))).deriv]

private lemma integrable_deriv_curve_mul {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    Integrable (fun t : ℝ ↦ deriv γ t * H (t, γ t)) volume :=
  ((hγ.continuous_deriv le_rfl).mul
    (hH.continuous.comp (continuous_id.prodMk hγ.continuous))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
      fun t ht ↦ ⟨(t, γ t), subset_tsupport _ (right_ne_zero_of_mul ht), rfl⟩)

private lemma integrable_slice_deriv_fst {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) (t : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun s ↦ H (s, x)) t) volume :=
  ((hH.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
    |>.clm_apply continuous_const).congr (fun x ↦
      (hasDerivAt_fst_of_contDiffAt (hH.contDiffAt (x := (t, x)))).deriv.symm)
    |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ by
          rw [Function.mem_support] at hx
          by_contra hnm
          have h0 : H =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
            hnm ⟨(t, x), hm, rfl⟩
          have h0s : (fun s ↦ H (s, x)) =ᶠ[𝓝 t] 0 :=
            (by fun_prop : Continuous fun s : ℝ ↦ (s, x)).continuousAt.eventually h0
          exact hx (by rw [h0s.deriv_eq]; simp))

/-- Measure-zero property of the graph $\{p \in \mathbb{R}^2 \mid p_2 = \gamma(p_1)\}$ of any
continuous curve $\gamma : \mathbb{R} \to \mathbb{R}$. -/
lemma volume_curve_graph_eq_zero {γ : ℝ → ℝ} (hγ : Continuous γ) :
    volume {p : ℝ × ℝ | p.2 = γ p.1} = 0 := by
  have hmg : MeasurableSet {p : ℝ × ℝ | p.2 = γ p.1} :=
    (isClosed_eq continuous_snd (hγ.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmg]
  simp_rw [show ∀ t : ℝ, Prod.mk t ⁻¹' {p : ℝ × ℝ | p.2 = γ p.1} = {γ t} from
    fun t ↦ by ext x; simp, Real.volume_singleton]
  simp

private lemma integral_deriv_fst_lt_curve {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    ∫ p in {p : ℝ × ℝ | p.2 < γ p.1}, deriv (fun s ↦ H (s, p.2)) p.1 =
      -∫ t : ℝ, deriv γ t * H (t, γ t) := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, γ p.1 + p.2), invFun := fun q ↦ (q.1, q.2 - γ q.1)
      left_inv := fun p ↦ Prod.ext rfl (by simp), right_inv := fun q ↦ Prod.ext rfl (by simp)
      continuous_toFun :=
        continuous_fst.prodMk ((hγ.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.sub (hγ.continuous.comp continuous_fst)) }
  let G : ℝ × ℝ → ℝ := fun p ↦ H (e p)
  have hG_apply : ∀ p : ℝ × ℝ, G p = H (p.1, γ p.1 + p.2) := fun _ ↦ rfl
  have hG : ContDiff ℝ 1 G := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ H (p.1, γ p.1 + p.2))
    exact hH.comp (contDiff_fst.prodMk ((hγ.comp contDiff_fst).add contDiff_snd))
  have hG_cs : HasCompactSupport G := hsupp.comp_homeomorph e
  have hS0 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iio
  let F : ℝ × ℝ → ℝ :=
    ((Set.univ : Set ℝ) ×ˢ Set.Iio (0 : ℝ)).indicator (fun p ↦ deriv (fun s ↦ G (s, p.2)) p.1)
  have hintG : Integrable F volume := (integrable_deriv_fst_of_contDiff hG hG_cs).indicator hS0
  have hintG' : Integrable F (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hzero : ∫ t : ℝ, ∫ y : ℝ, (Set.Iio (0 : ℝ)).indicator
      (fun z ↦ deriv (fun s ↦ G (s, z)) t) y = 0 := by
    have hswap := integral_prod_symm F hintG'; have hprod := integral_prod F hintG'
    have hind : ∀ t y : ℝ, F (t, y) =
        (Set.Iio (0 : ℝ)).indicator (fun z ↦ deriv (fun s ↦ G (s, z)) t) y := fun t y ↦ by
      by_cases hy : y < 0 <;> simp [F, Set.indicator_of_mem, Set.indicator_of_notMem, hy]
    simp_rw [hind] at hswap hprod; rw [← hprod, hswap]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y < 0
    · simp_rw [Set.indicator_of_mem (Set.mem_Iio.mpr hy)]
      exact integral_deriv_eq_zero_of_hasCompactSupport'
        (hG.comp ((contDiff_id (E := ℝ)).prodMk contDiff_const))
        (HasCompactSupport.of_support_subset_isCompact (hG_cs.isCompact.image continuous_fst)
          fun s hs ↦ ⟨(s, y), subset_tsupport _ hs, rfl⟩)
    · simp [Set.indicator_of_notMem (mt Set.mem_Iio.mp hy)]
  have hsplit : ∀ t : ℝ, ∫ y : ℝ, (Set.Iio (0 : ℝ)).indicator
      (fun z ↦ deriv (fun s ↦ G (s, z)) t) y =
      (∫ x in Set.Iio (γ t), deriv (fun s ↦ H (s, x)) t) + deriv γ t * H (t, γ t) := fun t ↦ by
    have h1 : Integrable (fun y : ℝ ↦ deriv (fun s ↦ H (s, γ t + y)) t) volume :=
      (measurePreserving_add_left volume (γ t)).integrable_comp_emb
        (MeasurableEquiv.addLeft (γ t)).measurableEmbedding
        |>.mpr (integrable_slice_deriv_fst hH hsupp t)
    have h2 : Integrable (fun y : ℝ ↦ deriv γ t * deriv (fun x ↦ H (t, x)) (γ t + y)) volume := by
      have hi : Integrable (fun x : ℝ ↦ deriv (fun y ↦ H (t, y)) x) volume :=
        (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ)))).continuous_deriv le_rfl
          |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
              fun x hx ↦ by
                rw [Function.mem_support, Function.comp_def] at hx; dsimp only [id_eq] at hx
                by_contra hnm
                have h0s : (fun y ↦ H (t, y)) =ᶠ[𝓝 x] 0 :=
                  (by fun_prop : Continuous fun y : ℝ ↦ (t, y)).continuousAt.eventually
                    (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnm ⟨(t, x), hm, rfl⟩)
                exact hx (by rw [h0s.deriv_eq]; simp))
      exact ((measurePreserving_add_left volume (γ t)).integrable_comp_emb
        (MeasurableEquiv.addLeft (γ t)).measurableEmbedding |>.mpr hi).const_mul (deriv γ t)
    have heq_fn : (Set.Iio (0 : ℝ)).indicator (fun z ↦ deriv (fun s ↦ G (s, z)) t) =
        fun z ↦ (Set.Iio (0 : ℝ)).indicator (fun z ↦ deriv (fun s ↦ H (s, γ t + z)) t) z +
          (Set.Iio (0 : ℝ)).indicator
            (fun z ↦ deriv γ t * deriv (fun x ↦ H (t, x)) (γ t + z)) z :=
      funext fun z ↦ by
        by_cases hz : z < 0
        · simp_rw [Set.indicator_of_mem (Set.mem_Iio.mpr hz), hG_apply]
          exact shear_deriv_eq hH hγ t z
        · simp [Set.indicator_of_notMem (mt Set.mem_Iio.mp hz)]
    rw [heq_fn, integral_add (h1.indicator measurableSet_Iio) (h2.indicator measurableSet_Iio),
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Iio,
      integral_const_mul]
    have ht1 : ∫ z in Set.Iio (0 : ℝ), deriv (fun s ↦ H (s, γ t + z)) t =
        ∫ x in Set.Iio (γ t), deriv (fun s ↦ H (s, x)) t := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      simpa [Set.indicator, add_lt_iff_neg_right] using
        (measurePreserving_add_left volume (γ t)).integral_comp'
          (f := MeasurableEquiv.addLeft (γ t))
          ((Set.Iio (γ t)).indicator (fun x ↦ deriv (fun s ↦ H (s, x)) t))
    have ht2 : ∫ z in Set.Iio (0 : ℝ), deriv (fun x ↦ H (t, x)) (γ t + z) = H (t, γ t) := by
      have hio := integral_deriv_Iio_eq (hH.comp (contDiff_const.prodMk (contDiff_id (E := ℝ))))
        (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
          fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩) (γ t)
      rw [Function.comp_def] at hio; dsimp only [id_eq] at hio
      rw [← hio, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      simpa [Set.indicator, add_lt_iff_neg_right] using
        (measurePreserving_add_left volume (γ t)).integral_comp'
          (f := MeasurableEquiv.addLeft (γ t))
          ((Set.Iio (γ t)).indicator (fun y ↦ deriv (fun z ↦ H (t, z)) y))
    rw [ht1, ht2]
  have hint_tG : Integrable (fun t : ℝ ↦ ∫ y : ℝ, (Set.Iio (0 : ℝ)).indicator
      (fun z ↦ deriv (fun s ↦ G (s, z)) t) y) volume :=
    hintG'.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; congr 1; funext y
      by_cases hy : y < 0 <;> simp [F, Set.indicator_of_mem, Set.indicator_of_notMem, hy])
  have hint_γH := integrable_deriv_curve_mul hH hsupp hγ
  have hint_lhs : Integrable (fun t : ℝ ↦
      ∫ x in Set.Iio (γ t), deriv (fun s ↦ H (s, x)) t) volume :=
    (hint_tG.sub hint_γH).congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [Pi.sub_apply]; rw [hsplit t]; ring)
  have hsum_t : (∫ t : ℝ, ∫ x in Set.Iio (γ t), deriv (fun s ↦ H (s, x)) t) +
      ∫ t : ℝ, deriv γ t * H (t, γ t) = 0 := by
    rw [← integral_add hint_lhs hint_γH]; simpa [hsplit] using hzero
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 < γ p.1} :=
    (isOpen_lt continuous_snd (hγ.continuous.comp continuous_fst)).measurableSet
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact (integrable_deriv_fst_of_contDiff hH hsupp).indicator hm)]
  have hlhs_eq : ∫ t : ℝ, ∫ x : ℝ, ({p : ℝ × ℝ | p.2 < γ p.1}.indicator
      (fun q ↦ deriv (fun s ↦ H (s, q.2)) q.1) (t, x)) =
      ∫ t : ℝ, ∫ x in Set.Iio (γ t), deriv (fun s ↦ H (s, x)) t :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [← integral_indicator measurableSet_Iio,
        show (fun x : ℝ ↦ {p : ℝ × ℝ | p.2 < γ p.1}.indicator
            (fun q ↦ deriv (fun s ↦ H (s, q.2)) q.1) (t, x)) =
          (Set.Iio (γ t)).indicator (fun x ↦ deriv (fun s ↦ H (s, x)) t) from
        funext fun x ↦ by by_cases hx : x < γ t <;> simp [Set.indicator, hx]])
  rw [hlhs_eq]; linarith

private lemma integral_deriv_fst_gt_curve {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    ∫ p in {p : ℝ × ℝ | γ p.1 < p.2}, deriv (fun s ↦ H (s, p.2)) p.1 =
      ∫ t : ℝ, deriv γ t * H (t, γ t) := by
  let Slt := {p : ℝ × ℝ | p.2 < γ p.1}
  let Sgt := {p : ℝ × ℝ | γ p.1 < p.2}
  have hm_lt : MeasurableSet Slt :=
    (isOpen_lt continuous_snd (hγ.continuous.comp continuous_fst)).measurableSet
  have hm_gt : MeasurableSet Sgt :=
    (isOpen_lt (hγ.continuous.comp continuous_fst) continuous_snd).measurableSet
  have hi : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ H (s, p.2)) p.1) volume :=
    integrable_deriv_fst_of_contDiff hH hsupp
  have hae : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ H (s, p.2)) p.1) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ Slt.indicator (fun p ↦ deriv (fun s ↦ H (s, p.2)) p.1) p +
        Sgt.indicator (fun p ↦ deriv (fun s ↦ H (s, p.2)) p.1) p := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_curve_graph_eq_zero hγ.continuous)] with p hp
    rcases lt_trichotomy p.2 (γ p.1) with h1 | h2 | h3
    · rw [Set.indicator_of_mem (show p ∈ Slt from h1),
        Set.indicator_of_notMem (show p ∉ Sgt from h1.not_gt), add_zero]
    · exact absurd h2 hp
    · rw [Set.indicator_of_notMem (show p ∉ Slt from h3.not_gt),
        Set.indicator_of_mem (show p ∈ Sgt from h3), zero_add]
  have htot : ∫ p : ℝ × ℝ, deriv (fun s ↦ H (s, p.2)) p.1 =
      (∫ p in Slt, deriv (fun s ↦ H (s, p.2)) p.1) +
      ∫ p in Sgt, deriv (fun s ↦ H (s, p.2)) p.1 := by
    rw [integral_congr_ae hae, integral_add (hi.indicator hm_lt) (hi.indicator hm_gt),
      integral_indicator hm_lt, integral_indicator hm_gt]
  rw [integral_deriv_fst_eq_zero hH hsupp, integral_deriv_fst_lt_curve hH hsupp hγ] at htot
  linarith

/-- Reusable shear integration-by-parts identity across a $C^1$ curve $x = \gamma(t)$ inside an
open subset $V \subseteq \Pi$ for any side pairs $(e_L, q_L, B_L)$ and $(e_R, q_R, B_R)$
satisfying the conservative PDE $\partial_t e + \partial_x q - t\,\partial_{xx} B = 0$ on
$V^-$ and $V^+$ respectively. -/
theorem integral_jump_ibp_of_pde {V : Set (ℝ × ℝ)} (hV_open : IsOpen V)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {eL qL BL eR qR BR : ℝ × ℝ → ℝ}
    (heL_cd : ContDiffOn ℝ 1 eL V) (hqL_cd : ContDiffOn ℝ 1 qL V) (hBL_cd : ContDiffOn ℝ 2 BL V)
    (heR_cd : ContDiffOn ℝ 1 eR V) (hqR_cd : ContDiffOn ℝ 1 qR V) (hBR_cd : ContDiffOn ℝ 2 BR V)
    (hpdeL : ∀ p ∈ V ∩ {p : ℝ × ℝ | p.2 < γ p.1},
      deriv (fun s ↦ eL (s, p.2)) p.1 + deriv (fun y ↦ qL (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BL (p.1, z)) y) p.2 = 0)
    (hpdeR : ∀ p ∈ V ∩ {p : ℝ × ℝ | γ p.1 < p.2},
      deriv (fun s ↦ eR (s, p.2)) p.1 + deriv (fun y ↦ qR (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BR (p.1, z)) y) p.2 = 0)
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf_sub : tsupport (f : ℝ × ℝ → ℝ) ⊆ V) :
    ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      ((if p.2 < γ p.1 then eL p else eR p) * dt f p +
        (if p.2 < γ p.1 then qL p else qR p) * dx f p +
        p.1 * (if p.2 < γ p.1 then BL p else BR p) * dxx f p) =
      -∫ t : ℝ,
        ((-deriv γ t * (eR (t, γ t) - eL (t, γ t)) +
            (qR (t, γ t) - qL (t, γ t)) -
            t * (deriv (fun y ↦ BR (t, y)) (γ t) - deriv (fun y ↦ BL (t, y)) (γ t))) *
          f (t, γ t) +
          t * (BR (t, γ t) - BL (t, γ t)) * dx f (t, γ t)) := by
  let Slt : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < γ p.1}
  let Sgt : Set (ℝ × ℝ) := {p : ℝ × ℝ | γ p.1 < p.2}
  have hm_lt : MeasurableSet Slt :=
    (isOpen_lt continuous_snd (hγ.continuous.comp continuous_fst)).measurableSet
  have hm_gt : MeasurableSet Sgt :=
    (isOpen_lt (hγ.continuous.comp continuous_fst) continuous_snd).measurableSet
  let WL : ℝ × ℝ → ℝ := fun p ↦ eL p * dt f p + qL p * dx f p + p.1 * BL p * dxx f p
  let WR : ℝ × ℝ → ℝ := fun p ↦ eR p * dt f p + qR p * dx f p + p.1 * BR p * dxx f p
  let W : ℝ × ℝ → ℝ := fun p ↦ (if p.2 < γ p.1 then eL p else eR p) * dt f p +
    (if p.2 < γ p.1 then qL p else qR p) * dx f p +
    p.1 * (if p.2 < γ p.1 then BL p else BR p) * dxx f p
  have hts_dxx : tsupport (dxx f) ⊆ V := fun p hp ↦ hf_sub <|
    closure_minimal (fun q hq ↦ Classical.byContradiction fun hnq ↦
      (Function.mem_support.mp hq) (dxx_eq_zero_of_notMem_tsupport f hnq))
      (isClosed_tsupport _) hp
  have hint_side : ∀ {e q B : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 e V → ContDiffOn ℝ 1 q V →
      ContDiffOn ℝ 2 B V →
      Integrable (fun p ↦ e p * dt f p + q p * dx f p + p.1 * B p * dxx f p) volume :=
    fun {e q B} he hq hB ↦ by
      have h1 := integrable_mul_of_continuousOn he.continuousOn (continuous_dt f)
        (hasCompactSupport_dt f) ((tsupport_dt_subset f).trans hf_sub)
      have h2 := integrable_mul_of_continuousOn hq.continuousOn (continuous_dx f)
        (hasCompactSupport_dx f) ((tsupport_dx_subset f).trans hf_sub)
      have h3 : Integrable (fun p ↦ p.1 * B p * dxx f p) volume :=
        (integrable_mul_of_continuousOn (continuousOn_fst.mul hB.continuousOn) (continuous_dxx f)
          (hasCompactSupport_dxx f) hts_dxx).congr
          (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply])
      exact (h1.add h2).add h3
  have hiWL : Integrable WL volume := hint_side heL_cd hqL_cd hBL_cd
  have hiWR : Integrable WR volume := hint_side heR_cd hqR_cd hBR_cd
  have hW_out : ∀ p ∉ (upperHalfPlanePi : Set (ℝ × ℝ)), W p = 0 := fun p hp ↦ by
    have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (f.tsupport_subset hm)
    simp only [W, dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
      dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hae_W : W =ᵐ[volume] fun p : ℝ × ℝ ↦ Slt.indicator WL p + Sgt.indicator WR p := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_curve_graph_eq_zero hγ.continuous)] with p hp
    rcases lt_trichotomy p.2 (γ p.1) with h1 | h2 | h3
    · simp [W, WL, Slt, Sgt, h1, h1.not_gt]
    · exact absurd h2 hp
    · simp [W, WR, Slt, Sgt, h3.not_gt, h3]
  have hW_split : ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), W p =
      (∫ p in Slt, WL p) + ∫ p in Sgt, WR p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hW_out, integral_congr_ae hae_W,
      integral_add (hiWL.indicator hm_lt) (hiWR.indicator hm_gt),
      integral_indicator hm_lt, integral_indicator hm_gt]
  have hf1_cd : ContDiff ℝ 1 (f : ℝ × ℝ → ℝ) := f.contDiff.of_le (by norm_num)
  have hcd_side : ∀ {e q B : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 e V → ContDiffOn ℝ 1 q V →
      ContDiffOn ℝ 2 B V →
      ContDiff ℝ 1 (fun p ↦ e p * f p) ∧ HasCompactSupport (fun p ↦ e p * f p) ∧
      ContDiff ℝ 1 (fun p ↦ q p * f p) ∧ HasCompactSupport (fun p ↦ q p * f p) ∧
      ContDiff ℝ 1 (fun p ↦ p.1 * B p * dx f p) ∧
        HasCompactSupport (fun p ↦ p.1 * B p * dx f p) ∧
      ContDiff ℝ 1 (fun p ↦ p.1 * deriv (fun z ↦ B (p.1, z)) p.2 * f p) ∧
        HasCompactSupport (fun p ↦ p.1 * deriv (fun z ↦ B (p.1, z)) p.2 * f p) :=
    fun he hq hB ↦
      ⟨contDiff_mul_of_contDiffAt_on (fun p hp ↦ he.contDiffAt (hV_open.mem_nhds hp)) hf1_cd
          hf_sub, f.hasCompactSupport.mul_left,
        contDiff_mul_of_contDiffAt_on (fun p hp ↦ hq.contDiffAt (hV_open.mem_nhds hp)) hf1_cd
          hf_sub, f.hasCompactSupport.mul_left,
        contDiff_mul_of_contDiffAt_on (fun p hp ↦ contDiffAt_fst.mul
          ((hB.contDiffAt (hV_open.mem_nhds hp)).of_le (by norm_num))) (contDiff_dx f)
          ((tsupport_dx_subset f).trans hf_sub), (hasCompactSupport_dx f).mul_left,
        contDiff_mul_of_contDiffAt_on (fun p hp ↦ contDiffAt_fst.mul
          (contDiffAt_sndDeriv hV_open hB hp)) hf1_cd hf_sub, f.hasCompactSupport.mul_left⟩
  obtain ⟨heL1, heLcs, hqL1, hqLcs, hBL1, hBLcs, hBxL1, hBxLcs⟩ := hcd_side heL_cd hqL_cd hBL_cd
  obtain ⟨heR1, heRcs, hqR1, hqRcs, hBR1, hBRcs, hBxR1, hBxRcs⟩ := hcd_side heR_cd hqR_cd hBR_cd
  have hside_ae : ∀ {e q B : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)},
      ContDiffOn ℝ 1 e V → ContDiffOn ℝ 1 q V → ContDiffOn ℝ 2 B V →
      (∀ p ∈ V ∩ S, pdeRes e q B p = 0) →
      ∀ p ∈ S, e p * dt f p + q p * dx f p + p.1 * B p * dxx f p =
        deriv (fun s ↦ e (s, p.2) * f (s, p.2)) p.1 +
          deriv (fun y ↦ q (p.1, y) * f (p.1, y)) p.2 +
          deriv (fun y ↦ p.1 * B (p.1, y) * dx f (p.1, y)) p.2 -
          deriv (fun y ↦ p.1 * deriv (fun z ↦ B (p.1, z)) y * f (p.1, y)) p.2 :=
    fun {e q B S} he hq hB hpde p hp ↦ by
      by_cases hpV : p ∈ V
      · have hpt := ibp_pointwise_eq_mem hV_open he hq hB f hpV
        rw [hpde p ⟨hpV, hp⟩, zero_mul, zero_add] at hpt; exact hpt.symm
      · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hpV (hf_sub hm)
        rw [ibp_pointwise_eq_notMem e q B hf_sub hpV]
        simp only [dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
          dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hint_γ : ∀ {H : ℝ × ℝ → ℝ}, ContDiff ℝ 1 H → HasCompactSupport H →
      Integrable (fun t : ℝ ↦ H (t, γ t)) volume := fun hH1 hHcs ↦
    (hH1.continuous.comp (continuous_id.prodMk hγ.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hHcs.isCompact.image continuous_fst)
        fun t ht ↦ ⟨(t, γ t), subset_tsupport _ ht, rfl⟩)
  have hIntL : ∫ p in Slt, WL p =
      ∫ t : ℝ, (-deriv γ t * (eL (t, γ t) * f (t, γ t)) +
        qL (t, γ t) * f (t, γ t) + t * BL (t, γ t) * dx f (t, γ t) -
        t * deriv (fun z ↦ BL (t, z)) (γ t) * f (t, γ t)) := by
    rw [setIntegral_congr_fun hm_lt (hside_ae heL_cd hqL_cd hBL_cd hpdeL),
      integral_four_terms (integrable_deriv_fst_of_contDiff heL1 heLcs).integrableOn
        (integrable_deriv_snd_of_contDiff hqL1 hqLcs).integrableOn
        (integrable_deriv_snd_of_contDiff hBL1 hBLcs).integrableOn
        (integrable_deriv_snd_of_contDiff hBxL1 hBxLcs).integrableOn,
      integral_deriv_fst_lt_curve heL1 heLcs hγ,
      integral_deriv_snd_lt_curve hqL1 hqLcs hγ.continuous,
      integral_deriv_snd_lt_curve hBL1 hBLcs hγ.continuous,
      integral_deriv_snd_lt_curve hBxL1 hBxLcs hγ.continuous]
    have h4 := integral_four_terms (integrable_deriv_curve_mul heL1 heLcs hγ).neg
      (hint_γ hqL1 hqLcs) (hint_γ hBL1 hBLcs) (hint_γ hBxL1 hBxLcs)
    dsimp only [Pi.neg_apply] at h4; rw [integral_neg] at h4; dsimp only; rw [← h4]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hIntR : ∫ p in Sgt, WR p =
      ∫ t : ℝ, (deriv γ t * (eR (t, γ t) * f (t, γ t)) -
        qR (t, γ t) * f (t, γ t) - t * BR (t, γ t) * dx f (t, γ t) +
        t * deriv (fun z ↦ BR (t, z)) (γ t) * f (t, γ t)) := by
    rw [setIntegral_congr_fun hm_gt (hside_ae heR_cd hqR_cd hBR_cd hpdeR),
      integral_four_terms (integrable_deriv_fst_of_contDiff heR1 heRcs).integrableOn
        (integrable_deriv_snd_of_contDiff hqR1 hqRcs).integrableOn
        (integrable_deriv_snd_of_contDiff hBR1 hBRcs).integrableOn
        (integrable_deriv_snd_of_contDiff hBxR1 hBxRcs).integrableOn,
      integral_deriv_fst_gt_curve heR1 heRcs hγ,
      integral_deriv_snd_gt_curve hqR1 hqRcs hγ.continuous,
      integral_deriv_snd_gt_curve hBR1 hBRcs hγ.continuous,
      integral_deriv_snd_gt_curve hBxR1 hBxRcs hγ.continuous]
    have h4 := integral_four_terms (integrable_deriv_curve_mul heR1 heRcs hγ)
      (hint_γ hqR1 hqRcs).neg (hint_γ hBR1 hBRcs).neg (hint_γ hBxR1 hBxRcs).neg
    dsimp only [Pi.neg_apply] at h4
    rw [integral_neg, integral_neg, integral_neg] at h4; dsimp only; rw [← h4]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hint_combL : Integrable (fun t : ℝ ↦
      -deriv γ t * (eL (t, γ t) * f (t, γ t)) + qL (t, γ t) * f (t, γ t) +
        t * BL (t, γ t) * dx f (t, γ t) - t * deriv (fun z ↦ BL (t, z)) (γ t) * f (t, γ t))
      volume := (((integrable_deriv_curve_mul heL1 heLcs hγ).neg.add (hint_γ hqL1 hqLcs)).add
        (hint_γ hBL1 hBLcs)).sub (hint_γ hBxL1 hBxLcs) |>.congr (Filter.Eventually.of_forall
          fun t ↦ by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring)
  have hint_combR : Integrable (fun t : ℝ ↦
      deriv γ t * (eR (t, γ t) * f (t, γ t)) - qR (t, γ t) * f (t, γ t) -
        t * BR (t, γ t) * dx f (t, γ t) + t * deriv (fun z ↦ BR (t, z)) (γ t) * f (t, γ t))
      volume := (((integrable_deriv_curve_mul heR1 heRcs hγ).sub (hint_γ hqR1 hqRcs)).sub
        (hint_γ hBR1 hBRcs)).add (hint_γ hBxR1 hBxRcs) |>.congr (Filter.Eventually.of_forall
          fun t ↦ by dsimp only [Pi.add_apply, Pi.sub_apply])
  rw [hW_split, hIntL, hIntR, ← integral_add hint_combL hint_combR, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply, Pi.neg_apply]; ring

/-- Inequality version of `integral_jump_ibp_of_pde` for nonnegative bulk entropy integrals. -/
theorem jump_ibp_ineq_of_pde {V : Set (ℝ × ℝ)} (hV_open : IsOpen V)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {eL qL BL eR qR BR : ℝ × ℝ → ℝ}
    (heL_cd : ContDiffOn ℝ 1 eL V) (hqL_cd : ContDiffOn ℝ 1 qL V) (hBL_cd : ContDiffOn ℝ 2 BL V)
    (heR_cd : ContDiffOn ℝ 1 eR V) (hqR_cd : ContDiffOn ℝ 1 qR V) (hBR_cd : ContDiffOn ℝ 2 BR V)
    (hpdeL : ∀ p ∈ V ∩ {p : ℝ × ℝ | p.2 < γ p.1},
      deriv (fun s ↦ eL (s, p.2)) p.1 + deriv (fun y ↦ qL (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BL (p.1, z)) y) p.2 = 0)
    (hpdeR : ∀ p ∈ V ∩ {p : ℝ × ℝ | γ p.1 < p.2},
      deriv (fun s ↦ eR (s, p.2)) p.1 + deriv (fun y ↦ qR (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BR (p.1, z)) y) p.2 = 0)
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf_sub : tsupport (f : ℝ × ℝ → ℝ) ⊆ V)
    (hge : 0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      ((if p.2 < γ p.1 then eL p else eR p) * dt f p +
        (if p.2 < γ p.1 then qL p else qR p) * dx f p +
        p.1 * (if p.2 < γ p.1 then BL p else BR p) * dxx f p)) :
    ∫ t : ℝ,
      ((-deriv γ t * (eR (t, γ t) - eL (t, γ t)) +
          (qR (t, γ t) - qL (t, γ t)) -
          t * (deriv (fun y ↦ BR (t, y)) (γ t) - deriv (fun y ↦ BL (t, y)) (γ t))) *
        f (t, γ t) +
        t * (BR (t, γ t) - BL (t, γ t)) * dx f (t, γ t)) ≤ 0 := by
  have hibp := integral_jump_ibp_of_pde hV_open hγ heL_cd hqL_cd hBL_cd heR_cd hqR_cd
    hBR_cd hpdeL hpdeR hf_sub
  linarith

/-- Weak jump integration-by-parts identity (`\label{disc}`, `NonltDiff.tex:85-91`) across a
$C^1$ discontinuity curve $x = \gamma(t)$ inside an open set $U \subseteq \Pi$, formulated with
smooth side extensions `(uL, phiL, AL)` on $U^- = \{p \in U \mid p_2 < \gamma(p_1)\}$ and
`(uR, phiR, AR)` on $U^+ = \{p \in U \mid \gamma(p_1) < p_2\}$. -/
theorem parabolicWeak_jump_identity {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {f : TestFunction upperHalfPlanePi ℝ 2} (hf_sub : tsupport (f : ℝ × ℝ → ℝ) ⊆ U) :
    ∫ t : ℝ,
      ((-deriv γ t * (uR (t, γ t) - uL (t, γ t)) +
          (phiR (t, γ t) - phiL (t, γ t)) -
          t * (deriv (fun y ↦ AR (t, y)) (γ t) - deriv (fun y ↦ AL (t, y)) (γ t))) *
        f (t, γ t) +
        t * (AR (t, γ t) - AL (t, γ t)) * dx f (t, γ t)) = 0 := by
  let Um := U ∩ {p : ℝ × ℝ | p.2 < γ p.1}
  let Up := U ∩ {p : ℝ × ℝ | γ p.1 < p.2}
  have hUm_open : IsOpen Um :=
    hU_open.inter (isOpen_lt continuous_snd (hγ.continuous.comp continuous_fst))
  have hUp_open : IsOpen Up :=
    hU_open.inter (isOpen_lt (hγ.continuous.comp continuous_fst) continuous_snd)
  have hpdeL := hu.conservative_pde_on hUm_open (Set.inter_subset_left.trans hU_sub)
    (huL_cd.mono Set.inter_subset_left) (hphiL_cd.mono Set.inter_subset_left)
    (hAL_cd.mono Set.inter_subset_left) huL_eq hphiL_eq hAL_eq
  have hpdeR := hu.conservative_pde_on hUp_open (Set.inter_subset_left.trans hU_sub)
    (huR_cd.mono Set.inter_subset_left) (hphiR_cd.mono Set.inter_subset_left)
    (hAR_cd.mono Set.inter_subset_left) huR_eq hphiR_eq hAR_eq
  have hibp := integral_jump_ibp_of_pde hU_open hγ huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd
    hAR_cd (fun p hp ↦ hpdeL p hp) (fun p hp ↦ hpdeR p hp) hf_sub
  have hae : (fun p : ℝ × ℝ ↦
        (if p.2 < γ p.1 then uL p else uR p) * dt f p +
          (if p.2 < γ p.1 then phiL p else phiR p) * dx f p +
          p.1 * (if p.2 < γ p.1 then AL p else AR p) * dxx f p)
      =ᵐ[volume.restrict upperHalfPlanePi] fun p : ℝ × ℝ ↦
        u p * dt f p + advectiveFlux v (u p) * dx f p +
          p.1 * diffusionPotential a (u p) * dxx f p := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (volume_curve_graph_eq_zero hγ.continuous))] with p hp
    by_cases hpU : p ∈ U
    · rcases lt_trichotomy p.2 (γ p.1) with h1 | h2 | h3
      · have hp1 := hphiL_eq ⟨hpU, h1⟩; have hp2 := hAL_eq ⟨hpU, h1⟩; dsimp only at hp1 hp2
        simp only [h1, ↓reduceIte]; rw [hp1, hp2, huL_eq ⟨hpU, h1⟩]
      · exact absurd h2 hp
      · have hp1 := hphiR_eq ⟨hpU, h3⟩; have hp2 := hAR_eq ⟨hpU, h3⟩; dsimp only at hp1 hp2
        simp only [h3.not_gt, ↓reduceIte]; rw [hp1, hp2, huR_eq ⟨hpU, h3⟩]
    · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hpU (hf_sub hm)
      simp only [dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
        dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  rw [integral_congr_ae hae, hu.weak_eq f] at hibp
  linarith

private noncomputable def bump1 (c r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r, 2 * r, hr, lt_two_mul_self hr⟩

private lemma prodBump1_tsupport_subset {t₀ x₀ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    tsupport (fun p : ℝ × ℝ ↦ bump1 t₀ r hr p.1 * bump1 x₀ δ hδ p.2) ⊆
      Metric.closedBall t₀ (2 * r) ×ˢ Metric.closedBall x₀ (2 * δ) :=
  closure_minimal (fun _ hp ↦ ⟨Metric.mem_closedBall.mp ((bump1 t₀ r hr).tsupport_eq ▸
    subset_tsupport _ (left_ne_zero_of_mul hp)),
    Metric.mem_closedBall.mp ((bump1 x₀ δ hδ).tsupport_eq ▸
      subset_tsupport _ (right_ne_zero_of_mul hp))⟩)
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)

private lemma integral_mul_cutoff_pos {J w : ℝ → ℝ} {S : Set ℝ} {t₀ r : ℝ}
    (hJ : ContinuousOn J S) (hJ_pos : 0 < J t₀)
    (hr : 0 < r) (hcb_sub : Metric.closedBall t₀ (2 * r) ⊆ S)
    (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t)
    (hw_one : ∀ t ∈ Metric.ball t₀ r, w t = 1)
    (hw_zero : ∀ t ∉ Metric.closedBall t₀ (2 * r), w t = 0)
    (hw_close : ∀ t ∈ Metric.closedBall t₀ (2 * r), J t₀ / 2 < J t) :
    0 < ∫ t : ℝ, J t * w t := by
  have hcont_t : ContinuousOn (fun t : ℝ ↦ J t * w t) (Metric.closedBall t₀ (2 * r)) :=
    (hJ.mono hcb_sub).mul hw_cont.continuousOn
  have hint_t : Integrable (fun t : ℝ ↦ J t * w t) volume :=
    ((hcont_t.integrableOn_compact (isCompact_closedBall t₀ (2 * r))).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).congr (Filter.Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Metric.closedBall t₀ (2 * r)
        · simp [Set.indicator_of_mem ht]
        · simp [Set.indicator_of_notMem ht, hw_zero t ht])
  have hnn_t : ∀ t : ℝ, 0 ≤ J t * w t := fun t ↦ by
    by_cases ht : t ∈ Metric.closedBall t₀ (2 * r)
    · exact mul_nonneg (by linarith [hw_close t ht]) (hw_nn t)
    · simp [hw_zero t ht]
  have hge_ball : ∫ _ in Metric.ball t₀ r, (J t₀ / 2) ≤ ∫ t in Metric.ball t₀ r, J t * w t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hint_t.integrableOn measurableSet_ball fun t ht ↦ by
      have ht2 : t ∈ Metric.closedBall t₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) ht
      rw [hw_one t ht, mul_one]; exact (hw_close t ht2).le
  have hvol : 0 < volume.real (Metric.ball t₀ r) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨t₀, Metric.mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul] at hge_ball
  exact (mul_pos hvol (half_pos hJ_pos)).trans_le
    (hge_ball.trans (setIntegral_le_integral hint_t (Filter.Eventually.of_forall hnn_t)))

/-- Pointwise extraction of a nonpositive jump density along $x = \gamma(t)$ from nonpositivity
against all nonnegative test functions $f \in C_0^2(V)$ (`V ⊆ Π` open). -/
theorem extract_pointwise_jump_le_zero {V : Set (ℝ × ℝ)} (hV_open : IsOpen V)
    (hV_sub : V ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : Continuous γ) {J : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : (t₀, γ t₀) ∈ V) (hJ_cont : ContinuousOn J {t : ℝ | (t, γ t) ∈ V})
    (hint : ∀ f : TestFunction upperHalfPlanePi ℝ 2,
      (∀ p, 0 ≤ f p) → tsupport (f : ℝ × ℝ → ℝ) ⊆ V → ∫ t : ℝ, J t * f (t, γ t) ≤ 0) :
    J t₀ ≤ 0 := by
  by_contra! hpos
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hV_open (t₀, γ t₀) ht₀
  let δ : ℝ := R / 4
  have hδ_pos : 0 < δ := by positivity
  have hJ_at : ContinuousAt J t₀ :=
    hJ_cont.continuousAt ((hV_open.preimage (continuous_id.prodMk hγ)).mem_nhds ht₀)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.mp (hγ.continuousAt (x := t₀)) δ hδ_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hJ_at (J t₀ / 2) (half_pos hpos)
  let r : ℝ := min δ (min (r₁ / 3) (r₂ / 3))
  have hr_pos : 0 < r := lt_min hδ_pos (lt_min (by positivity) (by positivity))
  have hcb_sub : Metric.closedBall t₀ (2 * r) ×ˢ Metric.closedBall (γ t₀) (2 * δ) ⊆ V := by
    have h2r : 2 * r < R := by
      dsimp only [r, δ]; linarith [min_le_left (R / 4) (min (r₁ / 3) (r₂ / 3))]
    refine fun p hp ↦ hR_sub <| Metric.mem_ball.mpr <| max_lt ?_ ?_
    · exact (hp.1 : dist p.1 t₀ ≤ 2 * r).trans_lt h2r
    · have hp2 : dist p.2 (γ t₀) ≤ 2 * δ := hp.2; dsimp only [δ] at hp2 ⊢; linarith
  let fn : ℝ × ℝ → ℝ := fun p ↦ bump1 t₀ r hr_pos p.1 * bump1 (γ t₀) δ hδ_pos p.2
  have hfn_cd : ContDiff ℝ 2 fn :=
    ((bump1 t₀ r hr_pos).contDiff.comp contDiff_fst).mul
      ((bump1 (γ t₀) δ hδ_pos).contDiff.comp contDiff_snd)
  have hfn_ts : tsupport fn ⊆ V := (prodBump1_tsupport_subset hr_pos hδ_pos).trans hcb_sub
  have hfn_cs : HasCompactSupport fn :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall t₀ (2 * r)).prod (isCompact_closedBall (γ t₀) (2 * δ)))
      fun p hp ↦ (prodBump1_tsupport_subset hr_pos hδ_pos) (subset_tsupport _ hp)
  let f : TestFunction upperHalfPlanePi ℝ 2 :=
    ⟨fn, hfn_cd, hfn_cs, fun _ hp ↦ hV_sub (hfn_ts hp)⟩
  have hf_apply : ∀ p, f p = fn p := fun _ ↦ rfl
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦
    mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
  have hγ_ball : ∀ t ∈ Metric.closedBall t₀ (2 * r), γ t ∈ Metric.closedBall (γ t₀) δ :=
    fun t ht ↦ Metric.mem_closedBall.mpr (hr₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
      (by dsimp [r]; linarith [min_le_right δ (min (r₁ / 3) (r₂ / 3)),
        min_le_left (r₁ / 3) (r₂ / 3)]))).le
  have hsub_t : Metric.closedBall t₀ (2 * r) ⊆ {t : ℝ | (t, γ t) ∈ V} :=
    fun t ht ↦ hcb_sub ⟨ht, (Metric.closedBall_subset_closedBall (by linarith)).trans
      Set.Subset.rfl (hγ_ball t ht)⟩
  have hint_pos : 0 < ∫ t : ℝ, J t * f (t, γ t) :=
    integral_mul_cutoff_pos hJ_cont hpos hr_pos hsub_t
      (f.continuous.comp (continuous_id.prodMk hγ)) (fun t ↦ hf_nn (t, γ t))
      (fun t ht ↦ by
        have ht2 : t ∈ Metric.closedBall t₀ (2 * r) :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) ht
        rw [hf_apply]; dsimp only [fn]
        rw [(bump1 t₀ r hr_pos).one_of_mem_closedBall (Metric.ball_subset_closedBall ht),
          (bump1 (γ t₀) δ hδ_pos).one_of_mem_closedBall (hγ_ball t ht2), mul_one])
      (fun t ht ↦ by
        have hnb : bump1 t₀ r hr_pos t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht ((bump1 t₀ r hr_pos).tsupport_eq ▸ hm)
        rw [hf_apply]; dsimp only [fn]; rw [hnb, zero_mul])
      (fun t ht ↦ by
        have hlt : dist t t₀ < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
          (by dsimp [r]; linarith [min_le_right δ (min (r₁ / 3) (r₂ / 3)),
            min_le_right (r₁ / 3) (r₂ / 3)])
        linarith [abs_lt.mp (by simpa [Real.dist_eq] using hr₂ hlt)])
  linarith [hint f hf_nn hfn_ts]

private lemma le_zero_of_integral_mul_bump1_eq_zero {G : ℝ → ℝ} {S : Set ℝ} {t₀ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hS_open : IsOpen S) (ht₀ : t₀ ∈ S)
    (hcb_sub : Metric.closedBall t₀ (2 * r₀) ⊆ S) (hG : ContinuousOn G S)
    (hint : ∀ (r : ℝ) (hr : 0 < r), r < r₀ → ∫ t : ℝ, G t * bump1 t₀ r hr t = 0) :
    G t₀ ≤ 0 := by
  by_contra! hpos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.continuousAt_iff.mp (hG.continuousAt (hS_open.mem_nhds ht₀)) (G t₀ / 2) (half_pos hpos)
  let r : ℝ := min (r₀ / 2) (r₂ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hint_pos : 0 < ∫ t : ℝ, G t * bump1 t₀ r hr_pos t :=
    integral_mul_cutoff_pos hG hpos hr_pos
      ((Metric.closedBall_subset_closedBall (by linarith [hr_lt.le])).trans hcb_sub)
      (bump1 t₀ r hr_pos).continuous (fun _ ↦ ContDiffBump.nonneg _)
      (fun t ht ↦ (bump1 t₀ r hr_pos).one_of_mem_closedBall (Metric.ball_subset_closedBall ht))
      (fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
        ht ((bump1 t₀ r hr_pos).tsupport_eq ▸ hm))
      (fun t ht ↦ by
        have hlt : dist t t₀ < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
          (by dsimp [r]; linarith [min_le_right (r₀ / 2) (r₂ / 3)])
        linarith [abs_lt.mp (by simpa [Real.dist_eq] using hr₂ hlt)])
  linarith [hint r hr_pos hr_lt]

private lemma eq_zero_of_integral_mul_bump1_eq_zero {G : ℝ → ℝ} {S : Set ℝ} {t₀ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hS_open : IsOpen S) (ht₀ : t₀ ∈ S)
    (hcb_sub : Metric.closedBall t₀ (2 * r₀) ⊆ S) (hG : ContinuousOn G S)
    (hint : ∀ (r : ℝ) (hr : 0 < r), r < r₀ → ∫ t : ℝ, G t * bump1 t₀ r hr t = 0) :
    G t₀ = 0 := by
  refine le_antisymm
    (le_zero_of_integral_mul_bump1_eq_zero hr₀ hS_open ht₀ hcb_sub hG hint)
    (neg_nonpos.mp (le_zero_of_integral_mul_bump1_eq_zero (G := -G) hr₀ hS_open ht₀ hcb_sub
      hG.neg fun r hr hr_lt ↦ ?_))
  rw [show (fun t : ℝ ↦ (-G) t * bump1 t₀ r hr t) = fun t ↦ -(G t * bump1 t₀ r hr t) from
    funext fun t ↦ neg_mul _ _, integral_neg, hint r hr hr_lt, neg_zero]

private lemma continuousOn_rhResidue {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U) :
    ContinuousOn (fun t : ℝ ↦
      -deriv γ t * (uR (t, γ t) - uL (t, γ t)) + (phiR (t, γ t) - phiL (t, γ t)) -
        t * (deriv (fun y ↦ AR (t, y)) (γ t) - deriv (fun y ↦ AL (t, y)) (γ t)))
      {t : ℝ | (t, γ t) ∈ U} := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (t, γ t)) {t : ℝ | (t, γ t) ∈ U} U := fun _ ht ↦ ht
  have hcurve : Continuous (fun t : ℝ ↦ (t, γ t)) := continuous_id.prodMk hγ.continuous
  have h1 := ((hγ.continuous_deriv le_rfl).neg.continuousOn).mul
    ((huR_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
      (huL_cd.continuousOn.comp hcurve.continuousOn hmaps))
  have h2 := (hphiR_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
    (hphiL_cd.continuousOn.comp hcurve.continuousOn hmaps)
  have h3 := continuousOn_id.mul
    ((continuousOn_sndDeriv_along hU_open hAR_cd hγ.continuous).sub
      (continuousOn_sndDeriv_along hU_open hAL_cd hγ.continuous))
  exact (h1.add h2).sub h3

/-- Continuity of the diffusion potential across a $C^1$ discontinuity curve (`\label{RG1}`,
`NonltDiff.tex:93-94`): $[A(u)] = A_R(t_0, \gamma(t_0)) - A_L(t_0, \gamma(t_0)) = 0$ at every
point $(t_0, \gamma(t_0)) \in U$. -/
theorem diffFlux_jump_eq_zero_of_isParabolicWeakSolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    AR (t₀, γ t₀) - AL (t₀, γ t₀) = 0 := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open (t₀, γ t₀) ht₀
  let δ : ℝ := R / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.mp (hγ.continuous.continuousAt (x := t₀)) δ hδ_pos
  let r₀ : ℝ := min (δ / 2) (r₁ / 3)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let S : Set ℝ := {t : ℝ | (t, γ t) ∈ U}
  have hS_open : IsOpen S := hU_open.preimage (continuous_id.prodMk hγ.continuous)
  have hcb_U : ∀ {r : ℝ}, r ≤ r₀ →
      Metric.closedBall t₀ (2 * r) ×ˢ Metric.closedBall (γ t₀) (2 * δ) ⊆ U := by
    intro r hr p hp
    refine hR_sub (Metric.mem_ball.mpr (max_lt ?_ ?_))
    · have hp1 : dist p.1 t₀ ≤ 2 * r := hp.1
      have hr_le : r ≤ δ / 2 := hr.trans (min_le_left _ _)
      dsimp only [δ] at hr_le ⊢; linarith
    · have hp2 : dist p.2 (γ t₀) ≤ 2 * δ := hp.2
      dsimp only [δ] at hp2 ⊢; linarith
  have hcb_S : Metric.closedBall t₀ (2 * r₀) ⊆ S := by
    intro t ht
    refine hcb_U le_rfl ⟨ht, Metric.mem_closedBall.mpr ?_⟩
    have hlt : dist t t₀ < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
      (by dsimp [r₀]; linarith [min_le_right (δ / 2) (r₁ / 3)])
    exact (hr₁ hlt).le.trans (by linarith)
  let K : ℝ → ℝ := fun t ↦
    -deriv γ t * (uR (t, γ t) - uL (t, γ t)) + (phiR (t, γ t) - phiL (t, γ t)) -
      t * (deriv (fun y ↦ AR (t, y)) (γ t) - deriv (fun y ↦ AL (t, y)) (γ t))
  let D : ℝ → ℝ := fun t ↦ t * (AR (t, γ t) - AL (t, γ t))
  let G : ℝ → ℝ := fun t ↦ K t * (γ t - γ t₀) + D t
  have hK_cont : ContinuousOn K S :=
    continuousOn_rhResidue hU_open hγ huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd
  have hD_cont : ContinuousOn D S := continuousOn_id.mul
    ((hAR_cd.continuousOn.comp (continuous_id.prodMk hγ.continuous).continuousOn fun _ ht ↦ ht).sub
      (hAL_cd.continuousOn.comp (continuous_id.prodMk hγ.continuous).continuousOn
        fun _ ht ↦ ht))
  have hG_cont : ContinuousOn G S :=
    (hK_cont.mul (hγ.continuous.continuousOn.sub continuousOn_const)).add hD_cont
  have hG_zero : G t₀ = 0 := by
    refine eq_zero_of_integral_mul_bump1_eq_zero hr₀_pos hS_open ht₀ hcb_S hG_cont ?_
    intro r hr hr_lt
    let η : ℝ → ℝ := fun x ↦ (x - γ t₀) * bump1 (γ t₀) δ hδ_pos x
    have hη_cd : ContDiff ℝ 2 η :=
      (contDiff_id.sub contDiff_const).mul ((bump1 (γ t₀) δ hδ_pos).contDiff (n := (2 : ℕ∞)))
    let fn : ℝ × ℝ → ℝ := fun p ↦ bump1 t₀ r hr p.1 * η p.2
    have hfn_cd : ContDiff ℝ 2 fn :=
      (((bump1 t₀ r hr).contDiff (n := (2 : ℕ∞))).comp contDiff_fst).mul
        (hη_cd.comp contDiff_snd)
    have hfn_ts_cb : tsupport fn ⊆
        Metric.closedBall t₀ (2 * r) ×ˢ Metric.closedBall (γ t₀) (2 * δ) :=
      closure_minimal (fun _ hp ↦
        ⟨Metric.mem_closedBall.mp ((bump1 t₀ r hr).tsupport_eq ▸
            subset_tsupport _ (left_ne_zero_of_mul hp)),
          Metric.mem_closedBall.mp ((bump1 (γ t₀) δ hδ_pos).tsupport_eq ▸
            subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp)))⟩)
        (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    have hfn_ts : tsupport fn ⊆ U := hfn_ts_cb.trans (hcb_U hr_lt.le)
    have hfn_cs : HasCompactSupport fn :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall t₀ (2 * r)).prod (isCompact_closedBall (γ t₀) (2 * δ)))
        fun _ hp ↦ hfn_ts_cb (subset_tsupport _ hp)
    let f : TestFunction upperHalfPlanePi ℝ 2 :=
      ⟨fn, hfn_cd, hfn_cs, fun _ hp ↦ hU_sub (hfn_ts hp)⟩
    have hf_apply : ∀ p, f p = fn p := fun _ ↦ rfl
    have hη_ball : ∀ {x : ℝ}, x ∈ Metric.ball (γ t₀) δ → η x = x - γ t₀ ∧ deriv η x = 1 := by
      intro x hx
      have hev : η =ᶠ[𝓝 x] fun y ↦ y - γ t₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        simp [η, (bump1 (γ t₀) δ hδ_pos).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; simp⟩
    have hdx_f : ∀ t : ℝ, dx f (t, γ t) = bump1 t₀ r hr t * deriv η (γ t) := fun t ↦ by
      rw [dx_apply]
      exact deriv_const_mul (bump1 t₀ r hr t) ((hη_cd.differentiable (by norm_num)) (γ t))
    have hid_t : ∀ t : ℝ, K t * f (t, γ t) + D t * dx f (t, γ t) = G t * bump1 t₀ r hr t := by
      intro t
      by_cases ht : t ∈ Metric.closedBall t₀ (2 * r)
      · have hlt : dist t t₀ < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
          (by dsimp [r₀] at hr_lt; linarith [min_le_right (δ / 2) (r₁ / 3)])
        obtain ⟨hη1, hη2⟩ := hη_ball (Metric.mem_ball.mpr (hr₁ hlt))
        have hf_eq : f (t, γ t) = bump1 t₀ r hr t * (γ t - γ t₀) := by
          rw [hf_apply]; dsimp only [fn]; rw [hη1]
        have hdx_eq : dx f (t, γ t) = bump1 t₀ r hr t := by rw [hdx_f, hη2, mul_one]
        rw [hf_eq, hdx_eq]; dsimp only [G]; ring
      · have hnb : bump1 t₀ r hr t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht ((bump1 t₀ r hr).tsupport_eq ▸ hm)
        have hf0 : f (t, γ t) = 0 := by rw [hf_apply]; dsimp only [fn]; rw [hnb, zero_mul]
        have hdx0 : dx f (t, γ t) = 0 := by rw [hdx_f, hnb, zero_mul]
        rw [hf0, hdx0, hnb]; ring
    have hweak := parabolicWeak_jump_identity hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
      huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq (f := f) hfn_ts
    dsimp only [K, D] at hid_t; simp_rw [hid_t] at hweak; exact hweak
  have ht₀_pos : 0 < t₀ := (mem_coe_upperHalfPlanePi (t₀, γ t₀)).mp (hU_sub ht₀)
  have hGt₀ : G t₀ = t₀ * (AR (t₀, γ t₀) - AL (t₀, γ t₀)) := by simp [G, D]
  rw [hGt₀] at hG_zero
  exact (mul_eq_zero.mp hG_zero).resolve_left ht₀_pos.ne'

/-- Classical Rankine–Hugoniot jump condition (`\label{RG}`, `NonltDiff.tex:95-96`) across a
$C^1$ discontinuity curve $x = \gamma(t)$ inside $U \subseteq \Pi$:
$-x'(t_0)[u] + [\varphi(u)] - t_0 [A(u)_x] = 0$. -/
theorem rankineHugoniot_of_isParabolicWeakSolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    -deriv γ t₀ * (uR (t₀, γ t₀) - uL (t₀, γ t₀)) +
      (phiR (t₀, γ t₀) - phiL (t₀, γ t₀)) -
      t₀ * (deriv (fun y ↦ AR (t₀, y)) (γ t₀) - deriv (fun y ↦ AL (t₀, y)) (γ t₀)) = 0 := by
  let K : ℝ → ℝ := fun t ↦
    -deriv γ t * (uR (t, γ t) - uL (t, γ t)) + (phiR (t, γ t) - phiL (t, γ t)) -
      t * (deriv (fun y ↦ AR (t, y)) (γ t) - deriv (fun y ↦ AL (t, y)) (γ t))
  have hK_cont : ContinuousOn K {t : ℝ | (t, γ t) ∈ U} :=
    continuousOn_rhResidue hU_open hγ huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd
  have hK_int : ∀ f : TestFunction upperHalfPlanePi ℝ 2,
      tsupport (f : ℝ × ℝ → ℝ) ⊆ U → ∫ t : ℝ, K t * f (t, γ t) = 0 := by
    intro f hf_sub
    have hid : ∀ t : ℝ,
        (-deriv γ t * (uR (t, γ t) - uL (t, γ t)) + (phiR (t, γ t) - phiL (t, γ t)) -
            t * (deriv (fun y ↦ AR (t, y)) (γ t) - deriv (fun y ↦ AL (t, y)) (γ t))) *
          f (t, γ t) + t * (AR (t, γ t) - AL (t, γ t)) * dx f (t, γ t) =
          K t * f (t, γ t) := fun t ↦ by
      by_cases ht : (t, γ t) ∈ U
      · have hA0 := diffFlux_jump_eq_zero_of_isParabolicWeakSolution hu hU_open hU_sub hγ huL_cd
          hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht
        dsimp only [K]; rw [hA0, mul_zero, zero_mul, add_zero]
      · have hnt : (t, γ t) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ ht (hf_sub hm)
        dsimp only [K]; rw [dx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
    have hweak := parabolicWeak_jump_identity hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd huR_cd
      hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq hf_sub
    simp_rw [hid] at hweak; exact hweak
  refine le_antisymm
    (extract_pointwise_jump_le_zero (J := K) hU_open hU_sub hγ.continuous ht₀ hK_cont
      fun f _ hf_sub ↦ le_of_eq (hK_int f hf_sub))
    (neg_nonpos.mp (extract_pointwise_jump_le_zero (J := -K) hU_open hU_sub hγ.continuous ht₀
      hK_cont.neg fun f _ hf_sub ↦ by
        rw [show (fun t : ℝ ↦ (-K) t * f (t, γ t)) = fun t ↦ -(K t * f (t, γ t)) from
          funext fun t ↦ neg_mul _ _, integral_neg, hK_int f hf_sub, neg_zero]))

private lemma eq_comp_of_eqOn_sides {F : ℝ → ℝ} (hF : Continuous F)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {γ : ℝ → ℝ} {u uL gL uR gR : ℝ × ℝ → ℝ}
    (huL_cont : ContinuousOn uL U) (hgL_cont : ContinuousOn gL U)
    (huR_cont : ContinuousOn uR U) (hgR_cont : ContinuousOn gR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hgL_eq : Set.EqOn (fun p ↦ F (u p)) gL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hgR_eq : Set.EqOn (fun p ↦ F (u p)) gR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    gL (t₀, γ t₀) = F (uL (t₀, γ t₀)) ∧ gR (t₀, γ t₀) = F (uR (t₀, γ t₀)) := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open (t₀, γ t₀) ht₀
  have h0 : Tendsto (fun n : ℕ ↦ R / (n + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : ∀ {uS gS : ℝ × ℝ → ℝ} {p : ℕ → ℝ × ℝ},
      ContinuousOn uS U → ContinuousOn gS U → Tendsto p atTop (𝓝 (t₀, γ t₀)) →
      (∀ n : ℕ, gS (p n) = F (uS (p n))) → gS (t₀, γ t₀) = F (uS (t₀, γ t₀)) :=
    fun {uS gS p} huS hgS hpt heq ↦ tendsto_nhds_unique
      ((hgS.continuousAt (hU_open.mem_nhds ht₀)).tendsto.comp hpt |>.congr
        (fun n ↦ heq n))
      ((hF.continuousAt.comp (huS.continuousAt (hU_open.mem_nhds ht₀))).tendsto.comp hpt)
  have hlt : ∀ n : ℕ, R / (n + 2 : ℝ) < R := fun n ↦ div_lt_self hR_pos (by linarith)
  let pL : ℕ → ℝ × ℝ := fun n ↦ (t₀, γ t₀ - R / (n + 2 : ℝ))
  let pR : ℕ → ℝ × ℝ := fun n ↦ (t₀, γ t₀ + R / (n + 2 : ℝ))
  have hpL_mem : ∀ n : ℕ, pL n ∈ U ∩ {q : ℝ × ℝ | q.2 < γ q.1} := fun n ↦
    ⟨hR_sub <| Metric.mem_ball.mpr <| by
        simp only [pL, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_sub_cancel_left, abs_neg]
        rw [abs_of_pos (div_pos hR_pos (by positivity))]; exact max_lt hR_pos (hlt n),
      sub_lt_self _ (div_pos hR_pos (by positivity))⟩
  have hpR_mem : ∀ n : ℕ, pR n ∈ U ∩ {q : ℝ × ℝ | γ q.1 < q.2} := fun n ↦
    ⟨hR_sub <| Metric.mem_ball.mpr <| by
        simp only [pR, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left]
        rw [abs_of_pos (div_pos hR_pos (by positivity))]; exact max_lt hR_pos (hlt n),
      lt_add_of_pos_right _ (div_pos hR_pos (by positivity))⟩
  have hpL_tend : Tendsto pL atTop (𝓝 (t₀, γ t₀)) := by
    rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk (by simpa using tendsto_const_nhds.sub h0)
  have hpR_tend : Tendsto pR atTop (𝓝 (t₀, γ t₀)) := by
    rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk (by simpa using tendsto_const_nhds.add h0)
  refine ⟨hlim huL_cont hgL_cont hpL_tend fun n ↦ ?_, hlim huR_cont hgR_cont hpR_tend fun n ↦ ?_⟩
  · have h1 := hgL_eq (hpL_mem n); dsimp only at h1; rw [← h1, huL_eq (hpL_mem n)]
  · have h1 := hgR_eq (hpR_mem n); dsimp only at h1; rw [← h1, huR_eq (hpR_mem n)]

/-- Trace consistency along the curve $x = \gamma(t)$: continuous side extensions
`phiL, phiR` of $\varphi(u)$ match $\varphi(u_L), \varphi(u_R)$ at every $(t_0, \gamma(t_0)) \in U$.
-/
theorem phi_eq_advectiveFlux_of_eqOn_sides {v : ℝ → ℝ} (hv_loc : LocallyIntegrable v volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {γ : ℝ → ℝ} {u uL phiL uR phiR : ℝ × ℝ → ℝ}
    (huL_cont : ContinuousOn uL U) (hphiL_cont : ContinuousOn phiL U)
    (huR_cont : ContinuousOn uR U) (hphiR_cont : ContinuousOn phiR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    phiL (t₀, γ t₀) = advectiveFlux v (uL (t₀, γ t₀)) ∧
      phiR (t₀, γ t₀) = advectiveFlux v (uR (t₀, γ t₀)) :=
  eq_comp_of_eqOn_sides (continuous_advectiveFlux hv_loc) hU_open huL_cont hphiL_cont
    huR_cont hphiR_cont huL_eq hphiL_eq huR_eq hphiR_eq ht₀

/-- Trace consistency along the curve $x = \gamma(t)$: continuous side extensions `AL, AR` of
$A(u)$ match $A(u_L), A(u_R)$ at every $(t_0, \gamma(t_0)) \in U$. -/
theorem diffFlux_eq_diffusionPotential_of_eqOn_sides {a : ℝ → ℝ}
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {γ : ℝ → ℝ} {u uL AL uR AR : ℝ × ℝ → ℝ}
    (huL_cont : ContinuousOn uL U) (hAL_cont : ContinuousOn AL U)
    (huR_cont : ContinuousOn uR U) (hAR_cont : ContinuousOn AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    AL (t₀, γ t₀) = diffusionPotential a (uL (t₀, γ t₀)) ∧
      AR (t₀, γ t₀) = diffusionPotential a (uR (t₀, γ t₀)) :=
  eq_comp_of_eqOn_sides (continuous_diffusionPotential ha_loc) hU_open huL_cont hAL_cont
    huR_cont hAR_cont huL_eq hAL_eq huR_eq hAR_eq ht₀

/-- Continuous differentiability of order $1$ for `advectiveFlux v` when `v` is continuous. -/
lemma contDiff_advectiveFlux_of_continuous {v : ℝ → ℝ} (hv : Continuous v) :
    ContDiff ℝ 1 (advectiveFlux v) := by
  have hd : ∀ s : ℝ, HasDerivAt (advectiveFlux v) (v s) s :=
    fun s ↦ hasDerivAt_advectiveFlux hv.locallyIntegrable hv.continuousAt
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
  rw [show deriv (advectiveFlux v) = v from funext fun s ↦ (hd s).deriv]; exact hv

/-- Continuous differentiability of order $2$ for `diffusionPotential a` when $a^2$ is $C^1$. -/
lemma contDiff_diffusionPotential_of_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ 1 (fun s ↦ a s ^ 2)) :
    ContDiff ℝ 2 (diffusionPotential a) := by
  have ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume := ha.continuous.locallyIntegrable
  have hd : ∀ s : ℝ, HasDerivAt (diffusionPotential a) (a s ^ 2) s :=
    fun s ↦ hasDerivAt_diffusionPotential_of_sq ha_loc ha.continuous.continuousAt
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (diffusionPotential a)
  refine contDiff_succ_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt, by simp, ?_⟩
  rw [show deriv (diffusionPotential a) = fun s ↦ a s ^ 2 from funext fun s ↦ (hd s).deriv]
  exact ha

/-- Smooth specialization of `diffFlux_jump_eq_zero_of_isParabolicWeakSolution` (`\label{RG1}`,
`NonltDiff.tex:84, 93-94`) for piecewise $C^2$ side extensions $(u_L, u_R)$ and smooth
coefficients ($v \in C^0$, $a^2 \in C^1$). -/
theorem diffFlux_jump_eq_zero_of_smooth {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    (hv : Continuous v) (ha : ContDiff ℝ 1 (fun s ↦ a s ^ 2))
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) {uL uR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 2 uL U) (huR_cd : ContDiffOn ℝ 2 uR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    diffusionPotential a (uR (t₀, γ t₀)) - diffusionPotential a (uL (t₀, γ t₀)) = 0 :=
  have hphi_cd := contDiff_advectiveFlux_of_continuous hv
  have hA_cd := contDiff_diffusionPotential_of_contDiff ha
  diffFlux_jump_eq_zero_of_isParabolicWeakSolution hu hU_open hU_sub hγ
    (huL_cd.of_le (by norm_num)) (hphi_cd.comp_contDiffOn (huL_cd.of_le (by norm_num)))
    (hA_cd.comp_contDiffOn huL_cd) (huR_cd.of_le (by norm_num))
    (hphi_cd.comp_contDiffOn (huR_cd.of_le (by norm_num))) (hA_cd.comp_contDiffOn huR_cd)
    huL_eq (fun _ hp ↦ congr_arg _ (huL_eq hp)) (fun _ hp ↦ congr_arg _ (huL_eq hp))
    huR_eq (fun _ hp ↦ congr_arg _ (huR_eq hp)) (fun _ hp ↦ congr_arg _ (huR_eq hp)) ht₀

/-- Smooth specialization of `rankineHugoniot_of_isParabolicWeakSolution` (`\label{RG}`,
`NonltDiff.tex:84, 95-96`) for piecewise $C^2$ side extensions $(u_L, u_R)$ and smooth
coefficients ($v \in C^0$, $a^2 \in C^1$). -/
theorem rankineHugoniot_of_smooth {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    (hv : Continuous v) (ha : ContDiff ℝ 1 (fun s ↦ a s ^ 2))
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) {uL uR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 2 uL U) (huR_cd : ContDiffOn ℝ 2 uR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    -deriv γ t₀ * (uR (t₀, γ t₀) - uL (t₀, γ t₀)) +
      (advectiveFlux v (uR (t₀, γ t₀)) - advectiveFlux v (uL (t₀, γ t₀))) -
      t₀ * (deriv (fun y ↦ diffusionPotential a (uR (t₀, y))) (γ t₀) -
        deriv (fun y ↦ diffusionPotential a (uL (t₀, y))) (γ t₀)) = 0 :=
  have hphi_cd := contDiff_advectiveFlux_of_continuous hv
  have hA_cd := contDiff_diffusionPotential_of_contDiff ha
  rankineHugoniot_of_isParabolicWeakSolution hu hU_open hU_sub hγ
    (huL_cd.of_le (by norm_num)) (hphi_cd.comp_contDiffOn (huL_cd.of_le (by norm_num)))
    (hA_cd.comp_contDiffOn huL_cd) (huR_cd.of_le (by norm_num))
    (hphi_cd.comp_contDiffOn (huR_cd.of_le (by norm_num))) (hA_cd.comp_contDiffOn huR_cd)
    huL_eq (fun _ hp ↦ congr_arg _ (huL_eq hp)) (fun _ hp ↦ congr_arg _ (huL_eq hp))
    huR_eq (fun _ hp ↦ congr_arg _ (huR_eq hp)) (fun _ hp ↦ congr_arg _ (huR_eq hp)) ht₀

end RankineHugoniotConditions

end Papers.arxiv_2301_13292
