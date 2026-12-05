module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.PiecewiseEntireSupershift

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Smooth Non-Analytic Regular Supershifts via Mollification (Theorem 2.8, Part 2)

Formalizes the smooth mollification consequence of Section 2, Theorem 2.8 (`\label{sect2new-thm2}`,
lines 633–635 of `main.tex`) of F. Colombo, I. Sabadini, D. C.
Struppa, and A. Yger, *Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Convolution preserves smoothness and regular supershifts**:
   `contDiffOn_mollifyConv` and `mollifyConv_isRegularSupershift` prove that convolving a
   regular $\mathbb{C}$-supershift $\psi_0$ on $(-1 - \rho_0, 1 + \rho_0)$ with a compactly
   supported smooth test function $\theta$ supported in $[-\delta, \delta]$ ($0 < \delta < \rho_0$)
   yields a $C^\infty$ regular $\mathbb{C}$-supershift on
   $(-1 - (\rho_0 - \delta), 1 + (\rho_0 - \delta))$.
2. **Smooth non-real-analytic regular $\mathbb{C}$-supershifts**:
   `piecewise_entire_mollified_isRegularSupershift` constructs a nonnegative, unit-integral smooth
   bump $\theta$ sufficiently concentrated around $0$ so that $\psi = \psi_0 * \theta$ is $C^\infty$
   and a regular $\mathbb{C}$-supershift on an open interval $A \subseteq \mathbb{R}$ of diameter
   strictly greater than $2$, yet fails to be real-analytic on $A$.

## Main declarations

* `mollifyConv`, `mollifyConv_def`: real convolution $(\psi_0 * \theta)(a)$.
* `contDiffOn_mollifyConv`: $C^\infty$ regularity of $\psi_0 * \theta$ on
  $(-1 - (\rho_0 - \delta), 1 + (\rho_0 - \delta))$.
* `mollifyConv_isRegularSupershift`: preservation of `IsRegularSupershift` under compactly
  supported mollification.
* `piecewise_entire_mollified_isRegularSupershift`: Theorem 2.8 (`\label{sect2new-thm2}`, smooth
  mollification consequence).

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2, Theorem 2.8 (`\label{sect2new-thm2}`, lines 633–635) — `mollifyConv`,
  `contDiffOn_mollifyConv`, `mollifyConv_isRegularSupershift`,
  `piecewise_entire_mollified_isRegularSupershift`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-- Convolution $(\psi_0 * \theta)(a) = \int_{\mathbb{R}} \psi_0(a - y) \theta(y)\, dy$. -/
@[expose] noncomputable def mollifyConv (ψ₀ θ : ℝ → ℂ) (a : ℝ) : ℂ :=
  ∫ y : ℝ, ψ₀ (a - y) * θ y

/-- Definitional unfolding of `mollifyConv`. -/
theorem mollifyConv_def (ψ₀ θ : ℝ → ℂ) (a : ℝ) :
    mollifyConv ψ₀ θ a = ∫ y : ℝ, ψ₀ (a - y) * θ y := rfl

private lemma mollifyConv_eq_setIntegral_Icc {ψ₀ θ : ℝ → ℂ} {δ : ℝ}
    (hθ_supp : Function.support θ ⊆ Icc (-δ) δ) (a : ℝ) :
    mollifyConv ψ₀ θ a = ∫ y in Icc (-δ) δ, ψ₀ (a - y) * θ y :=
  (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    have h0 : θ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hθ_supp hm)
    simp [h0]).symm

/-- Mollifying a continuous function on $(-1 - \rho_0, 1 + \rho_0)$ by a smooth test function
supported in $[-\delta, \delta]$ produces a $C^\infty$ function on
$(-1 - (\rho_0 - \delta), 1 + (\rho_0 - \delta))$. -/
theorem contDiffOn_mollifyConv {ρ₀ δ : ℝ} {ψ₀ θ : ℝ → ℂ}
    (hψ₀ : ContinuousOn ψ₀ (Ioo (-1 - ρ₀) (1 + ρ₀))) (hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθ_supp : Function.support θ ⊆ Icc (-δ) δ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mollifyConv ψ₀ θ) (Ioo (-1 - (ρ₀ - δ)) (1 + (ρ₀ - δ))) := by
  have hθ_comp : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hθ_supp
  rw [isOpen_Ioo.contDiffOn_iff]
  intro a₀ ha₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo a₀ ha₀
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hr'_lt : r' < r := half_lt_self hr_pos
  let S : Set ℝ := Icc (a₀ - r' - δ) (a₀ + r' + δ)
  have hSA₀ : S ⊆ Ioo (-1 - ρ₀) (1 + ρ₀) := fun u hu ↦ by
    have hm1 : a₀ - r' ∈ Ioo (-1 - (ρ₀ - δ)) (1 + (ρ₀ - δ)) :=
      hr_sub (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos hr'_pos]; exact hr'_lt)
    have hm2 : a₀ + r' ∈ Ioo (-1 - (ρ₀ - δ)) (1 + (ρ₀ - δ)) :=
      hr_sub (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr'_pos]; exact hr'_lt)
    exact ⟨by linarith [hm1.1, hu.1], by linarith [hm2.2, hu.2]⟩
  let ψtilde : ℝ → ℂ := S.indicator ψ₀
  have hloc : LocallyIntegrable ψtilde volume :=
    ((ContinuousOn.integrableOn_compact isCompact_Icc
      (hψ₀.mono hSA₀)).integrable_indicator measurableSet_Icc).locallyIntegrable
  have hconv : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution ψtilde θ (ContinuousLinearMap.mul ℝ ℂ) volume) :=
    hθ_comp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hloc hθ_smooth
  refine hconv.contDiffAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (ball_mem_nhds a₀ hr'_pos) fun x hx ↦ ?_)
  have hx_abs : |x - a₀| < r' := by rwa [mem_ball, Real.dist_eq] at hx
  have hx_lt := abs_lt.mp hx_abs
  rw [MeasureTheory.convolution_eq_swap, mollifyConv_def]
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).symm
  rw [ContinuousLinearMap.mul_apply']
  by_cases hy : y ∈ Icc (-δ) δ
  · have hxy : x - y ∈ S := ⟨by linarith [hx_lt.1, hy.2], by linarith [hx_lt.2, hy.1]⟩
    simp [ψtilde, hxy]
  · have hθ0 : θ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hθ_supp hm)
    simp [hθ0]

/-- Mollifying a regular $\mathbb{C}$-supershift on $(-1 - \rho_0, 1 + \rho_0)$ by a smooth test
function supported in $[-\delta, \delta]$ ($0 < \delta < \rho_0$) preserves the regular
$\mathbb{C}$-supershift property on $(-1 - (\rho_0 - \delta), 1 + (\rho_0 - \delta))$. -/
theorem mollifyConv_isRegularSupershift.{u} {ρ₀ δ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ₀)
    {ψ₀ θ : ℝ → ℂ} (hψ₀ : IsRegularSupershift.{u} (Ioo (-1 - ρ₀) (1 + ρ₀)) ψ₀)
    (hθ_cont : Continuous θ) (hθ_supp : Function.support θ ⊆ Icc (-δ) δ) :
    IsRegularSupershift.{u} (Ioo (-1 - (ρ₀ - δ)) (1 + (ρ₀ - δ))) (mollifyConv ψ₀ θ) := by
  let A₀ : Set ℝ := Ioo (-1 - ρ₀) (1 + ρ₀)
  let A : Set ℝ := Ioo (-1 - (ρ₀ - δ)) (1 + (ρ₀ - δ))
  have hA_len : ∃ x ∈ A, ∃ y ∈ A, 2 < y - x :=
    ⟨-1 - (ρ₀ - δ) / 2, ⟨by linarith, by linarith⟩, 1 + (ρ₀ - δ) / 2,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hcont_ψ : ContinuousOn (mollifyConv ψ₀ θ) A := by
    intro a₀ ha₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo a₀ ha₀
    let r' : ℝ := r / 2
    have hr'_pos : 0 < r' := half_pos hr_pos
    have hr'_lt : r' < r := half_lt_self hr_pos
    let S : Set ℝ := Icc (a₀ - r' - δ) (a₀ + r' + δ)
    have hSA₀ : S ⊆ A₀ := fun u hu ↦ by
      have hm1 : a₀ - r' ∈ A := hr_sub (by rw [mem_ball, Real.dist_eq,
        sub_sub_cancel_left, abs_neg, abs_of_pos hr'_pos]; exact hr'_lt)
      have hm2 : a₀ + r' ∈ A := hr_sub (by rw [mem_ball, Real.dist_eq,
        add_sub_cancel_left, abs_of_pos hr'_pos]; exact hr'_lt)
      exact ⟨by linarith [hm1.1, hu.1], by linarith [hm2.2, hu.2]⟩
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc (a := a₀ - r' - δ) (b := a₀ + r' + δ)).image_of_continuousOn
        (hψ₀.continuousOn_ψ.mono hSA₀)).isBounded
    obtain ⟨Cθ, hCθ⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc (a := -δ) (b := δ)).image hθ_cont.norm).isBounded
    have hbound : ∃ C : ℝ, ∀ y ∈ Icc (-δ) δ, ∀ x ∈ ball a₀ r',
        ‖ψ₀ (x - y) * θ y‖ ≤ C := by
      refine ⟨max M₀ 0 * max Cθ 0, fun y hy x hx ↦ ?_⟩
      have hx_lt := abs_lt.mp (by rwa [mem_ball, Real.dist_eq] at hx)
      have hxy : x - y ∈ S := ⟨by linarith [hx_lt.1, hy.2], by linarith [hx_lt.2, hy.1]⟩
      have h1 : ‖ψ₀ (x - y)‖ ≤ max M₀ 0 :=
        (hM₀ _ ⟨x - y, hxy, rfl⟩).trans (le_max_left _ _)
      have h2 : ‖θ y‖ ≤ max Cθ 0 :=
        ((norm_norm (θ y)).symm ▸ hCθ _ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
      rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
    obtain ⟨C, hC⟩ := hbound
    have hca : ContinuousAt (fun x ↦ ∫ y in Icc (-δ) δ, ψ₀ (x - y) * θ y) a₀ := by
      refine MeasureTheory.continuousAt_of_dominated (μ := volume.restrict (Icc (-δ) δ))
        (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (Filter.Eventually.of_forall fun y ↦ ?_)
      · filter_upwards [ball_mem_nhds a₀ hr'_pos] with x hx
        have hx_lt := abs_lt.mp (by rwa [mem_ball, Real.dist_eq] at hx)
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
        exact ((hψ₀.continuousOn_ψ.comp (by fun_prop : ContinuousOn (fun y : ℝ ↦ x - y) _)
          fun y hy ↦ hSA₀ ⟨by linarith [hx_lt.1, hy.2], by linarith [hx_lt.2, hy.1]⟩).mul
            hθ_cont.continuousOn)
      · filter_upwards [ball_mem_nhds a₀ hr'_pos] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact hC y hy x hx
      · by_cases hy : y ∈ Icc (-δ) δ
        · have hy_mem : a₀ - y ∈ A₀ := hSA₀ ⟨by linarith [hy.2], by linarith [hy.1]⟩
          have hsub_ca : ContinuousAt (fun x : ℝ ↦ x - y) a₀ :=
            continuousAt_id.sub continuousAt_const
          exact ((hψ₀.continuousOn_ψ.continuousAt
            (isOpen_Ioo.mem_nhds hy_mem)).comp (x := a₀) (f := fun x : ℝ ↦ x - y) hsub_ca).mul
            continuousAt_const
        · have hθ0 : θ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hθ_supp hm)
          simp [hθ0, continuousAt_const]
    exact (hca.congr (Filter.Eventually.of_forall fun x ↦
      (mollifyConv_eq_setIntegral_Icc hθ_supp x).symm)).continuousWithinAt
  refine isRegularSupershift_of_tcsp_uniform.{u} isOpen_Ioo ordConnected_Ioo hA_len hcont_ψ ?_
  intro ι ε hε_mem hε_unif K hKA hK
  let K₀ : Set (ℝ × ℝ) := (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 - q.2)) '' (K ×ˢ Icc (-δ) δ)
  have hK₀_comp : IsCompact K₀ := (hK.prod isCompact_Icc).image
    (continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd))
  have hK₀_sub : K₀ ⊆ supershiftDomain A₀ := by
    rintro _ ⟨⟨⟨a, a'⟩, y⟩, ⟨haa', hy⟩, rfl⟩
    have hd := hKA haa'
    rw [mem_supershiftDomain_iff] at hd ⊢
    refine ⟨⟨by linarith [hd.1.1, hy.2], by linarith [hd.1.2, hy.1]⟩, fun h hh ↦ ?_,
      ⟨by linarith [hd.2.2.1, hy.2], by linarith [hd.2.2.2, hy.1]⟩⟩
    exact ⟨by linarith [(hd.2.1 h hh).1, hy.2], by linarith [(hd.2.1 h hh).2, hy.1]⟩
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc (a := -δ) (b := δ)).image hθ_cont.norm).isBounded
  let Cθ : ℝ := max M₀ 1
  have hCθ_pos : 0 < Cθ := zero_lt_one.trans_le (le_max_right _ _)
  have hCθ_bd : ∀ y ∈ Icc (-δ) δ, ‖θ y‖ ≤ Cθ := fun y hy ↦
    ((norm_norm (θ y)).symm ▸ hM₀ _ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hvol : volume.real (Icc (-δ) δ) = 2 * δ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  let M_int : ℝ := Cθ * (2 * δ)
  have hM_int_pos : 0 < M_int := by positivity
  have htcsp := Metric.tendstoUniformlyOn_iff.mp
    (hψ₀.tcsp_uniform hε_mem hε_unif K₀ hK₀_sub hK₀_comp)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [htcsp (η / (2 * M_int)) (by positivity)] with n hn q hq
  have hd := hKA hq.2
  rw [mem_supershiftDomain_iff] at hd
  have hint_term : ∀ ν : Fin (n + 2),
      IntegrableOn (fun y : ℝ ↦ regularCoeff n ν q.2.1 *
        ψ₀ (q.2.2 + regularFreq (ε q.1) n ν - y) * θ y) (Icc (-δ) δ) := fun ν ↦ by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine (continuousOn_const.mul (hψ₀.continuousOn_ψ.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ q.2.2 + regularFreq (ε q.1) n ν - y) (Icc (-δ) δ))
      fun y hy ↦ ?_)).mul hθ_cont.continuousOn
    have hmem := hd.2.1 _ (regularFreq_mem_Icc (hε_mem q.1) n ν)
    exact ⟨by linarith [hmem.1, hy.2], by linarith [hmem.2, hy.1]⟩
  have hint_lim : IntegrableOn (fun y : ℝ ↦ ψ₀ (q.2.1 + q.2.2 - y) * θ y) (Icc (-δ) δ) :=
    ContinuousOn.integrableOn_compact isCompact_Icc ((hψ₀.continuousOn_ψ.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ q.2.1 + q.2.2 - y) (Icc (-δ) δ))
      fun y hy ↦ ⟨by linarith [hd.2.2.1, hy.2], by linarith [hd.2.2.2, hy.1]⟩).mul
      hθ_cont.continuousOn)
  have hint_sum : IntegrableOn (fun y : ℝ ↦ (∑ ν : Fin (n + 2),
        regularCoeff n ν q.2.1 * ψ₀ (q.2.2 - y + regularFreq (ε q.1) n ν)) * θ y)
      (Icc (-δ) δ) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine (continuousOn_finsetSum _ fun ν _ ↦ continuousOn_const.mul (hψ₀.continuousOn_ψ.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ q.2.2 - y + regularFreq (ε q.1) n ν) (Icc (-δ) δ))
      fun y hy ↦ ?_)).mul hθ_cont.continuousOn
    have hmem := hd.2.1 _ (regularFreq_mem_Icc (hε_mem q.1) n ν)
    exact ⟨by linarith [hmem.1, hy.2], by linarith [hmem.2, hy.1]⟩
  have hsum_eq : (∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 *
        mollifyConv ψ₀ θ (q.2.2 + regularFreq (ε q.1) n ν)) =
      ∫ y in Icc (-δ) δ, (∑ ν : Fin (n + 2),
        regularCoeff n ν q.2.1 * ψ₀ (q.2.2 - y + regularFreq (ε q.1) n ν)) * θ y := by
    simp_rw [mollifyConv_eq_setIntegral_Icc hθ_supp, ← MeasureTheory.integral_const_mul,
      ← mul_assoc]
    rw [← MeasureTheory.integral_finsetSum _ fun ν _ ↦ hint_term ν]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring_nf
  have hlim_eq : mollifyConv ψ₀ θ (q.2.1 + q.2.2) =
      ∫ y in Icc (-δ) δ, ψ₀ (q.2.1 + (q.2.2 - y)) * θ y := by
    rw [mollifyConv_eq_setIntegral_Icc hθ_supp]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring_nf
  have hint_lim' : IntegrableOn (fun y : ℝ ↦ ψ₀ (q.2.1 + (q.2.2 - y)) * θ y) (Icc (-δ) δ) := by
    convert hint_lim using 2 with y; ring_nf
  rw [dist_eq_norm, norm_sub_rev, hsum_eq, hlim_eq,
    ← MeasureTheory.integral_sub hint_sum hint_lim']
  have hnorm_le : ‖∫ y in Icc (-δ) δ,
        ((∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * ψ₀ (q.2.2 - y + regularFreq (ε q.1) n ν)) -
          ψ₀ (q.2.1 + (q.2.2 - y))) * θ y‖ ≤
      (η / (2 * M_int)) * Cθ * volume.real (Icc (-δ) δ) := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := (η / (2 * M_int)) * Cθ)
      isCompact_Icc.measure_lt_top fun y hy ↦ ?_
    have hpt := hn (q.1, (q.2.1, q.2.2 - y)) ⟨mem_univ _, ⟨(q.2, y), ⟨hq.2, hy⟩, rfl⟩⟩
    rw [dist_eq_norm, norm_sub_rev] at hpt
    rw [norm_mul]
    exact mul_le_mul hpt.le (hCθ_bd y hy) (norm_nonneg _) (by positivity)
  rw [show (fun y ↦ (∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 *
        ψ₀ (q.2.2 - y + regularFreq (ε q.1) n ν)) * θ y - ψ₀ (q.2.1 + (q.2.2 - y)) * θ y) =
      fun y ↦ ((∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 *
        ψ₀ (q.2.2 - y + regularFreq (ε q.1) n ν)) - ψ₀ (q.2.1 + (q.2.2 - y))) * θ y by
    ext y; ring]
  refine hnorm_le.trans_lt ?_
  rw [hvol]
  have heq_half : (η / (2 * M_int)) * Cθ * (2 * δ) = η / 2 := by
    dsimp [M_int]; field_simp [hCθ_pos.ne', hδ.ne']
  linarith

private theorem mollifyEntire_diff_and_deriv {G : ℂ → ℂ} (hG : Differentiable ℂ G) {δ : ℝ}
    (hδ : 0 < δ) {θ : ℝ → ℝ} (hθ_cont : Continuous θ) :
    let F : ℂ → ℂ := fun z ↦ ∫ y in (-δ)..δ, G ((1 + z - (y : ℂ)) / 2) * (θ y : ℂ)
    Differentiable ℂ F ∧
      HasDerivAt F (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv G ((1 - (y : ℂ)) / 2) * (θ y : ℂ)) 0 := by
  intro F
  have hd_cont : Continuous (deriv G) := by
    have : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
    exact (this.deriv.continuousOn).comp_continuous continuous_id fun _ ↦ mem_univ _
  have hderiv : ∀ x₀ : ℂ, HasDerivAt F
      (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv G ((1 + x₀ - (y : ℂ)) / 2) * (θ y : ℂ)) x₀ := by
    intro x₀
    let F_in : ℂ → ℝ → ℂ := fun z y ↦ G ((1 + z - (y : ℂ)) / 2) * (θ y : ℂ)
    let F' : ℂ → ℝ → ℂ := fun z y ↦ (1 / 2 : ℂ) * deriv G ((1 + z - (y : ℂ)) / 2) * (θ y : ℂ)
    have hcontF' : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) :=
      (continuous_const.mul (hd_cont.comp (by fun_prop))).mul
        (Complex.continuous_ofReal.comp (hθ_cont.comp continuous_snd))
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := -δ) (b := δ))).image
        hcontF').isBounded
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F_in)
      (F' := F') (s := ball x₀ 1) (bound := fun _ ↦ M) (ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_
      ?_ intervalIntegrable_const ?_).2
    · exact Filter.Eventually.of_forall fun z ↦
        (Continuous.mul (hG.continuous.comp (by fun_prop))
          (Complex.continuous_ofReal.comp hθ_cont)).aestronglyMeasurable
    · exact (Continuous.mul (hG.continuous.comp (by fun_prop))
        (Complex.continuous_ofReal.comp hθ_cont)).intervalIntegrable _ _
    · exact (Continuous.mul (continuous_const.mul (hd_cont.comp (by fun_prop)))
        (Complex.continuous_ofReal.comp hθ_cont)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y hy z hz ↦ ?_
      rw [uIoc_of_le (by linarith : -δ ≤ δ)] at hy
      exact hM (F' z y) ⟨(z, y), ⟨ball_subset_closedBall hz, ⟨hy.1.le, hy.2⟩⟩, rfl⟩
    · refine Filter.Eventually.of_forall fun y _ z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ (1 + w - (y : ℂ)) / 2) (1 / 2 : ℂ) z := by
        simpa using (((hasDerivAt_id z).const_add (1 : ℂ)).sub_const (y : ℂ)).div_const (2 : ℂ)
      have hcomp := ((hG ((1 + z - (y : ℂ)) / 2)).hasDerivAt).comp z hlin
      simpa [F_in, F', mul_assoc, mul_left_comm, mul_comm] using hcomp.mul_const (θ y : ℂ)
  refine ⟨fun x₀ ↦ (hderiv x₀).differentiableAt, ?_⟩
  have h0 := hderiv 0
  simpa using h0

/-- **Theorem 2.8 (`\label{sect2new-thm2}`, smooth non-real-analytic regular
$\mathbb{C}$-supershift)**: for any entire $G^-, G^+$ with $G^-(1/2) = G^+(1/2)$ and
$(G^-)'(1/2) \ne (G^+)'(1/2)$, there exist $\rho > 0$, $\delta \in (0, 1/8)$, and a nonnegative
smooth unit-integral test function $\theta$ supported in $(-\delta, \delta)$ such that
$\psi := \psi_0 * \theta$ is $C^\infty$ and a regular $\mathbb{C}$-supershift on
$A = (-1 - \rho, 1 + \rho)$, yet is not real-analytic on $A$. -/
theorem piecewise_entire_mollified_isRegularSupershift.{u} {Gm Gp : ℂ → ℂ}
    (hGm : Differentiable ℂ Gm) (hGp : Differentiable ℂ Gp)
    (heq : Gm (1 / 2) = Gp (1 / 2)) (hderiv : deriv Gm (1 / 2) ≠ deriv Gp (1 / 2)) :
    let g : ℝ → ℂ := fun b ↦ if b < 1 / 2 then Gm b else Gp b
    let ψ₀ : ℝ → ℂ := fun a ↦ g ((1 + a) / 2)
    ∃ ρ > 0, ∃ δ > 0, δ < 1 / 8 ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ y, 0 ≤ θ y) ∧
        Function.support θ ⊆ Ioo (-δ) δ ∧ (∫ y : ℝ, θ y = 1) ∧
        let A := Ioo (-1 - ρ) (1 + ρ)
        let ψ := mollifyConv ψ₀ (fun y ↦ (θ y : ℂ))
        ContDiffOn ℝ (⊤ : ℕ∞) ψ A ∧ IsRegularSupershift.{u} A ψ ∧ ¬ AnalyticOnNhd ℝ ψ A := by
  intro g ψ₀
  let D : ℂ → ℂ := fun z ↦ Gm z - Gp z
  have hD : Differentiable ℂ D := hGm.sub hGp
  have hD_deriv_ne : deriv D (1 / 2) ≠ 0 := by
    have heq_d : deriv D (1 / 2) = deriv Gm (1 / 2) - deriv Gp (1 / 2) :=
      deriv_sub (hGm (1 / 2)) (hGp (1 / 2))
    rw [heq_d, sub_ne_zero]
    exact hderiv
  have hcont_derivD : Continuous (deriv D) :=
    (hD.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
      continuous_id fun _ ↦ mem_univ _
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_derivD.continuousAt
    (‖deriv D (1 / 2)‖ / 2) (by positivity)
  let δ : ℝ := min (1 / 16 : ℝ) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_lt8 : δ < 1 / 8 := lt_of_le_of_lt hδ_le16 (by norm_num)
  have hδ_ler : δ ≤ r / 2 := min_le_right _ _
  let c : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ_pos
      rIn_lt_rOut := half_lt_self hδ_pos }
  let θ : ℝ → ℝ := c.normed volume
  let θC : ℝ → ℂ := fun y ↦ (θ y : ℂ)
  have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ := c.contDiff_normed
  have hθC_smooth : ContDiff ℝ (⊤ : ℕ∞) θC := Complex.ofRealCLM.contDiff.comp hθ_smooth
  have hθ_supp_Ioo : Function.support θ ⊆ Ioo (-δ) δ := by
    rw [c.support_normed_eq]
    intro y hy
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
    exact hy
  have hθC_supp_Icc : Function.support θC ⊆ Icc (-δ) δ := fun y hy ↦ by
    have hy0 : θ y ≠ 0 := by simpa [θC] using hy
    exact Ioo_subset_Icc_self (hθ_supp_Ioo (Function.mem_support.mpr hy0))
  have hreg₀ : IsRegularSupershift.{u} (Ioo (-1 - (1 / 8 : ℝ)) (1 + 1 / 8)) ψ₀ := by
    rw [show Ioo (-1 - (1 / 8 : ℝ)) (1 + 1 / 8) = Ioo (-9 / 8 : ℝ) (9 / 8) by norm_num]
    exact piecewise_entire_isRegularSupershift_Ioo.{u} hGm hGp heq
  let A : Set ℝ := Ioo (-1 - (1 / 8 - δ)) (1 + (1 / 8 - δ))
  let ψ : ℝ → ℂ := mollifyConv ψ₀ θC
  refine ⟨1 / 8 - δ, by linarith, δ, hδ_pos, hδ_lt8, θ, hθ_smooth, c.nonneg_normed,
    hθ_supp_Ioo, c.integral_normed, ?_, ?_, ?_⟩
  · exact contDiffOn_mollifyConv hreg₀.continuousOn_ψ hθC_smooth hθC_supp_Icc
  · exact mollifyConv_isRegularSupershift.{u}
      hδ_pos hδ_lt8 hreg₀ hθC_smooth.continuous hθC_supp_Icc
  · intro han
    let Fm : ℂ → ℂ := fun z ↦ ∫ y in (-δ)..δ, Gm ((1 + z - (y : ℂ)) / 2) * θC y
    let Fp : ℂ → ℂ := fun z ↦ ∫ y in (-δ)..δ, Gp ((1 + z - (y : ℂ)) / 2) * θC y
    have hFm := mollifyEntire_diff_and_deriv hGm hδ_pos hθ_smooth.continuous
    have hFp := mollifyEntire_diff_and_deriv hGp hδ_pos hθ_smooth.continuous
    have heq_Ioc : ∀ f : ℝ → ℂ, (∫ y in (-δ)..δ, f y * θC y) = ∫ y : ℝ, f y * θC y := fun f ↦ by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have h0 : θ y = 0 := Function.notMem_support.mp fun hm ↦
        hy (Ioo_subset_Ioc_self (hθ_supp_Ioo hm))
      simp [θC, h0]
    have hψ_left : ∀ a ∈ Ioo (-1 - (1 / 8 - δ)) (-δ), ψ a = Fm (a : ℂ) := fun a ha ↦ by
      dsimp [ψ, mollifyConv, Fm]
      rw [heq_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioo (-δ) δ
      · have halt : (1 + (a - y)) / 2 < 1 / 2 := by linarith [ha.2, hy.1]
        dsimp [ψ₀, g]; rw [ite_eq_left halt]; congr 2; push_cast; ring
      · have h0 : θ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hθ_supp_Ioo hm)
        simp [θC, h0]
    have hψ_right : ∀ a ∈ Ioo δ (1 + (1 / 8 - δ)), ψ a = Fp (a : ℂ) := fun a ha ↦ by
      dsimp [ψ, mollifyConv, Fp]
      rw [heq_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioo (-δ) δ
      · have hnot : ¬ (1 + (a - y)) / 2 < 1 / 2 := by linarith [ha.1, hy.2]
        dsimp [ψ₀, g]; rw [ite_eq_right hnot]; congr 2; push_cast; ring
      · have h0 : θ y = 0 := Function.notMem_support.mp fun hm ↦ hy (hθ_supp_Ioo hm)
        simp [θC, h0]
    have hanalytic_ofReal : ∀ F : ℂ → ℂ, Differentiable ℂ F →
        AnalyticOnNhd ℝ (fun a : ℝ ↦ F (a : ℂ)) A := fun F hF a _ ↦ by
      have hFc : AnalyticOnNhd ℂ F (Complex.ofReal '' univ) :=
        (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
      have hre := hFc.re_ofReal a (mem_univ _)
      have him := hFc.im_ofReal a (mem_univ _)
      have hof := Complex.ofRealCLM.analyticAt
      have heq_F : (fun x : ℝ ↦ F (x : ℂ)) =
          fun x : ℝ ↦ Complex.ofRealCLM ((F (x : ℂ)).re) +
            Complex.ofRealCLM ((F (x : ℂ)).im) * Complex.I := funext fun x ↦ by
        rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
        exact (Complex.re_add_im (F (x : ℂ))).symm
      rw [heq_F]
      exact ((hof ((F (a : ℂ)).re)).comp (f := fun x : ℝ ↦ (F (x : ℂ)).re) hre).add
        (((hof ((F (a : ℂ)).im)).comp (f := fun x : ℝ ↦ (F (x : ℂ)).im) him).mul
          analyticAt_const)
    have hAm : EqOn ψ (fun a : ℝ ↦ Fm (a : ℂ)) A := han.eqOn_of_preconnected_of_eventuallyEq
      (hanalytic_ofReal Fm hFm.1) isPreconnected_Ioo ⟨by linarith, by linarith⟩
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (show (-1 / 2 : ℝ) ∈ Ioo (-1 - (1 / 8 - δ))
        (-δ) from ⟨by linarith, by linarith⟩)) hψ_left)
    have hAp : EqOn ψ (fun a : ℝ ↦ Fp (a : ℂ)) A := han.eqOn_of_preconnected_of_eventuallyEq
      (hanalytic_ofReal Fp hFp.1) isPreconnected_Ioo ⟨by linarith, by linarith⟩
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo δ
        (1 + (1 / 8 - δ)) from ⟨by linarith, by linarith⟩)) hψ_right)
    have hdiff0 : HasDerivAt (fun a : ℝ ↦ Fm (a : ℂ) - Fp (a : ℂ)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ A from
          ⟨by linarith, by linarith⟩)) fun a ha ↦ ?_)
      have hma : ψ a = Fm (a : ℂ) := hAm ha
      have hpa : ψ a = Fp (a : ℂ) := hAp ha
      rw [← hma, ← hpa, sub_self]
    have hF_deriv : HasDerivAt (fun z : ℂ ↦ Fm z - Fp z)
        ((∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv Gm ((1 - (y : ℂ)) / 2) * θC y) -
          ∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv Gp ((1 - (y : ℂ)) / 2) * θC y) 0 :=
      hFm.2.sub hFp.2
    have hderiv_zero :
        (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv Gm ((1 - (y : ℂ)) / 2) * θC y) -
          (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv Gp ((1 - (y : ℂ)) / 2) * θC y) = 0 :=
      hF_deriv.comp_ofReal.unique hdiff0
    have hGm_dc : Continuous (deriv Gm) :=
      (hGm.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        continuous_id fun _ ↦ mem_univ _
    have hGp_dc : Continuous (deriv Gp) :=
      (hGp.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        continuous_id fun _ ↦ mem_univ _
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℂ) * deriv Gm ((1 - (y : ℂ)) / 2) * θC y)
        volume (-δ) δ := (Continuous.mul (continuous_const.mul (hGm_dc.comp (by fun_prop)))
      (Complex.continuous_ofReal.comp hθ_smooth.continuous)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℂ) * deriv Gp ((1 - (y : ℂ)) / 2) * θC y)
        volume (-δ) δ := (Continuous.mul (continuous_const.mul (hGp_dc.comp (by fun_prop)))
      (Complex.continuous_ofReal.comp hθ_smooth.continuous)).intervalIntegrable _ _
    have hcomb : (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv D ((1 - (y : ℂ)) / 2) * θC y) = 0 := by
      rw [show (fun y : ℝ ↦ (1 / 2 : ℂ) * deriv D ((1 - (y : ℂ)) / 2) * θC y) =
          fun y : ℝ ↦ (1 / 2 : ℂ) * deriv Gm ((1 - (y : ℂ)) / 2) * θC y -
            (1 / 2 : ℂ) * deriv Gp ((1 - (y : ℂ)) / 2) * θC y by
        ext y; rw [show deriv D ((1 - (y : ℂ)) / 2) =
          deriv Gm ((1 - (y : ℂ)) / 2) - deriv Gp ((1 - (y : ℂ)) / 2) from
          deriv_sub (hGm _) (hGp _)]; ring]
      rw [intervalIntegral.integral_sub hint1 hint2]; exact hderiv_zero
    have hθ_int_Icc : (∫ y in (-δ)..δ, θ y) = 1 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact c.integral_normed
      · exact fun y hy ↦ Function.notMem_support.mp fun hm ↦
          hy (Ioo_subset_Ioc_self (hθ_supp_Ioo hm))
    have hconst_int : (∫ y in (-δ)..δ, (1 / 2 : ℂ) * deriv D (1 / 2) * θC y) =
        (1 / 2 : ℂ) * deriv D (1 / 2) := by
      rw [intervalIntegral.integral_const_mul, show (∫ y in (-δ)..δ, θC y) =
          ((∫ y in (-δ)..δ, θ y : ℝ) : ℂ) by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact integral_ofReal, hθ_int_Icc, Complex.ofReal_one, mul_one]
    have herr_norm : ‖(1 / 2 : ℂ) * deriv D (1 / 2)‖ ≤ ‖deriv D (1 / 2)‖ / 4 := by
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℂ) * deriv D (1 / 2) * θC y)
          volume (-δ) δ := (continuous_const.mul (Complex.continuous_ofReal.comp
        hθ_smooth.continuous)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y : ℝ ↦
          (1 / 2 : ℂ) * deriv D ((1 - (y : ℂ)) / 2) * θC y) volume (-δ) δ :=
        (Continuous.mul (continuous_const.mul (hcont_derivD.comp (by fun_prop)))
          (Complex.continuous_ofReal.comp hθ_smooth.continuous)).intervalIntegrable _ _
      have hsub_int := intervalIntegral.integral_sub hi1 hi2
      have hdiff_int : (1 / 2 : ℂ) * deriv D (1 / 2) =
          ∫ y in (-δ)..δ,
            (1 / 2 : ℂ) * (deriv D (1 / 2) - deriv D ((1 - (y : ℂ)) / 2)) * θC y := by
        rw [show (fun y : ℝ ↦
              (1 / 2 : ℂ) * (deriv D (1 / 2) - deriv D ((1 - (y : ℂ)) / 2)) * θC y) =
            fun y : ℝ ↦ (1 / 2 : ℂ) * deriv D (1 / 2) * θC y -
              (1 / 2 : ℂ) * deriv D ((1 - (y : ℂ)) / 2) * θC y by ext y; ring,
          hsub_int, hconst_int, hcomb, sub_zero]
      rw [hdiff_int]
      refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦
          (‖deriv D (1 / 2)‖ / 4) * θ y) (by linarith) ?_
        (hθ_smooth.continuous.intervalIntegrable _ _ |>.const_mul _)).trans_eq ?_
      · filter_upwards with y hy
        have hy_abs : |y| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        have hball : (1 - (y : ℂ)) / 2 ∈ ball (1 / 2 : ℂ) r := by
          rw [mem_ball, dist_eq_norm, show (1 - (y : ℂ)) / 2 - 1 / 2 = -((y : ℂ) / 2) by ring,
            norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
          linarith
        have hdr := (hr hball).le
        rw [dist_eq_norm, norm_sub_rev] at hdr
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (c.nonneg_normed (μ := volume) y)]
        nlinarith [c.nonneg_normed (μ := volume) y]
      · rw [intervalIntegral.integral_const_mul, hθ_int_Icc, mul_one]
    have hnorm_half : ‖(1 / 2 : ℂ) * deriv D (1 / 2)‖ = ‖deriv D (1 / 2)‖ / 2 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; ring
    linarith [norm_pos_iff.mpr hD_deriv_ne]

end Papers.arxiv_2312_05089
