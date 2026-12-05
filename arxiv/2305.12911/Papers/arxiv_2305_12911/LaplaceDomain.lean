module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_12911.FourierKernelTerms
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Operational Solution in the Laplace Domain

Formalization under standard Lean axioms of Section 4 (`\label{sec:4}`, eqs. 21--30) of Kwassi
Anani's paper on operational solutions to bounded-interval reaction--diffusion problems (continued
in `Papers.arxiv_2305_12911.LaplaceSystemSolution` for eqs. 31--39).

## Main declarations

* `Papers.arxiv_2305_12911.realLaplaceTransform_deriv_time`,
  `Papers.arxiv_2305_12911.isLaplaceReactionDiffusionBVP_of_timeDomain`: unilateral Laplace
  transform of time derivatives (eq. 24) and the PDE-to-ODE boundary value problem bridge
  (eqs. 23, 25--26).
* `Papers.arxiv_2305_12911.laplaceOperationalSol`,
  `Papers.arxiv_2305_12911.realLaplaceTransform_fullIntegralRep`,
  `Papers.arxiv_2305_12911.isLaplaceReactionDiffusionODE_laplaceOperationalSol`: operational
  solution $U(x, p)$ (eq. 27), exact Laplace transform of the time-domain integral
  representation (eq. 19), and direct ODE verification.
* `Papers.arxiv_2305_12911.systemMatrix`,
  `Papers.arxiv_2305_12911.boundaryCompat_left_iff`,
  `Papers.arxiv_2305_12911.boundaryCompat_right_iff`,
  `Papers.arxiv_2305_12911.mulVec_systemMatrix_eq_iff`,
  `Papers.arxiv_2305_12911.mulVec_systemMatrix_bvp_iff`,
  `Papers.arxiv_2305_12911.mulVec_systemMatrix_self_eq_iff`: boundary compatibility equations
  (eqs. 28--29) and $4 \times 4$ boundary system matrix $\mathcal{S}(p)$ (eq. 30).

## Source correspondence

* Compiled `template.tex`, Section 4 (`\label{sec:4}`,
  eqs. 21--30), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set Topology
open scoped Interval

/-!
### Section 1: Time-Derivative Laplace Transform (Eq. 24) and PDE-to-ODE Bridge
(Eqs. 23, 25--26)
-/

private lemma timeDeriv_laplace_aux {u ut : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (ut t) t)
    (hut_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * ut t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * u t) (Set.Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform u p =
        (LaplaceTransform.realLaplaceTransform ut p + u 0) / p := by
  have hut_meas : AEStronglyMeasurable ut (volume.restrict (Set.Ioi 0)) := by
    refine ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (p * t)).aestronglyMeasurable.mul
      hut_int.aestronglyMeasurable).congr (Eventually.of_forall fun t ↦ ?_)
    rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hut_ii : ∀ t ≥ (0 : ℝ), IntervalIntegrable ut volume 0 t := by
    intro t ht; rcases eq_or_lt_of_le ht with rfl | _
    · exact IntervalIntegrable.refl
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine IntegrableOn.congr_fun
      ((hut_int.mono_set Set.Ioc_subset_Ioi_self).bdd_mul
        (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (p * τ)).aestronglyMeasurable
        (c := Real.exp (p * t)) ?_)
      (fun τ _ ↦ by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul])
      measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hp.le)
  have hu_ftc : ∀ t > (0 : ℝ), u t = u 0 + ∫ τ in (0 : ℝ)..t, ut τ := fun t ht ↦ by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      (hu_cont.mono Set.Icc_subset_Ici_self) (fun τ hτ ↦ hu_deriv τ hτ.1) (hut_ii t ht.le)
    linarith
  exact LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    hut_meas hut_ii hut_int hp hu_ftc

/-- Exponential-damped $L^1(0, \infty)$ integrability of a function $u$ continuous on
$[0, \infty)$ whose derivative $u_t$ on $(0, \infty)$ satisfies
$(t \mapsto \mathrm{e}^{-pt} u_t(t)) \in L^1(0, \infty)$ for $p > 0$. -/
theorem integrableOn_exp_neg_mul_of_deriv_time {u ut : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (ut t) t)
    (hut_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * ut t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * u t) (Set.Ioi 0) :=
  (timeDeriv_laplace_aux hp hu_cont hu_deriv hut_int).1

/-- Unilateral Laplace transform of the time derivative (eq. 24): for $u$ continuous on
$[0, \infty)$ with derivative $u_t$ on $(0, \infty)$ such that $t \mapsto \mathrm{e}^{-pt} u_t(t)$
is integrable on $(0, \infty)$ for $p > 0$,
$\mathcal{L}_{\mathbb{R}}\{u_t\}(p) = p\,\mathcal{L}_{\mathbb{R}}\{u\}(p) - u(0)$. -/
theorem realLaplaceTransform_deriv_time {u ut : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (ut t) t)
    (hut_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * ut t) (Set.Ioi 0)) :
    LaplaceTransform.realLaplaceTransform ut p =
      p * LaplaceTransform.realLaplaceTransform u p - u 0 := by
  have heq := (timeDeriv_laplace_aux hp hu_cont hu_deriv hut_int).2
  field_simp [hp.ne'] at heq; linarith

private lemma mvt_from_left_endpoint {f f' : ℝ → ℝ} {l₁ l₂ C : ℝ}
    (hcont : ContinuousOn f (Set.Icc l₁ l₂))
    (hderiv : ∀ x ∈ Set.Ioo l₁ l₂, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo l₁ l₂, |f' x| ≤ C)
    {x : ℝ} (hx : x ∈ Set.Ioo l₁ l₂) : |f x - f l₁| ≤ C * (x - l₁) := by
  have htend_sub : Tendsto (fun ε : ℝ ↦ |f x - f (l₁ + ε)|) (𝓝[>] 0) (𝓝 |f x - f l₁|) := by
    have hmap : Tendsto (fun ε : ℝ ↦ l₁ + ε) (𝓝[>] 0) (𝓝[Set.Icc l₁ l₂] l₁) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hlim : ContinuousAt (fun ε : ℝ ↦ l₁ + ε) 0 := by fun_prop
        simpa using hlim.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.1)] with ε hε
      exact ⟨by linarith [hε.1], by linarith [hε.2, hx.2]⟩
    have hc : ContinuousWithinAt (fun y : ℝ ↦ |f x - f y|) (Set.Icc l₁ l₂) l₁ :=
      (continuousWithinAt_const.sub (hcont l₁ ⟨le_rfl, hx.1.le.trans hx.2.le⟩)).abs
    exact hc.tendsto.comp hmap
  have htend_rhs : Tendsto (fun ε : ℝ ↦ C * (x - (l₁ + ε))) (𝓝[>] 0) (𝓝 (C * (x - l₁))) := by
    have hlim : ContinuousAt (fun ε : ℝ ↦ C * (x - (l₁ + ε))) 0 := by fun_prop
    simpa using hlim.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend_sub htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.1)] with ε hε
  have hsub : Set.Icc (l₁ + ε) x ⊆ Set.Ioo l₁ l₂ := fun z hz ↦
    ⟨by linarith [hε.1, hz.1], by linarith [hz.2, hx.2]⟩
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz ↦ (hderiv z (hsub hz)).hasDerivWithinAt)
    (fun z hz ↦ hbound z (hsub (Set.Ico_subset_Icc_self hz)))
    x (Set.right_mem_Icc.mpr (by linarith [hε.2] : l₁ + ε ≤ x))

private lemma hasDerivWithinAt_Ioi_Ici_of_dominated {l₁ l₂ : ℝ} (hl : l₁ < l₂)
    {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hF_meas : ∀ x ∈ Set.Icc l₁ l₂, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)))
    (hF_int : IntegrableOn (F l₁) (Set.Ioi 0))
    (hF'_meas : AEStronglyMeasurable (F' l₁) (volume.restrict (Set.Ioi 0)))
    (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hbound : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo l₁ l₂, |F' x t| ≤ bound t)
    (hcont_x : ∀ t > (0 : ℝ), ContinuousOn (fun x ↦ F x t) (Set.Icc l₁ l₂))
    (hderiv_x : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo l₁ l₂, HasDerivAt (fun ξ ↦ F ξ t) (F' x t) x)
    (hderiv_l1 : ∀ t > (0 : ℝ), HasDerivWithinAt (fun ξ ↦ F ξ t) (F' l₁ t) (Set.Ici l₁) l₁) :
    IntegrableOn (F' l₁) (Set.Ioi 0) ∧
      HasDerivWithinAt (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), F x t)
        (∫ t in Set.Ioi (0 : ℝ), F' l₁ t) (Set.Ici l₁) l₁ := by
  have hmvt : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo l₁ l₂, |F x t - F l₁ t| ≤ bound t * (x - l₁) :=
    fun t ht x hx ↦ mvt_from_left_endpoint (hcont_x t ht) (hderiv_x t ht) (hbound t ht) hx
  have hF'_bound : ∀ t > (0 : ℝ), |F' l₁ t| ≤ bound t := fun t ht ↦ by
    have htend : Tendsto (fun x : ℝ ↦ |(x - l₁)⁻¹ * (F x t - F l₁ t)|)
        (𝓝[>] l₁) (𝓝 |F' l₁ t|) := by
      have hd := (hasDerivWithinAt_iff_tendsto.mp (hderiv_l1 t ht)).mono_left
        (nhdsWithin_mono l₁ Set.Ioi_subset_Ici_self)
      have hlim : Tendsto (fun x : ℝ ↦ |(x - l₁)⁻¹ * (F x t - F l₁ t) - F' l₁ t|)
          (𝓝[>] l₁) (𝓝 0) := by
        have hd_norm : Tendsto
            (fun x : ℝ ↦ |(x - l₁)⁻¹ * (F x t - F l₁ t - (x - l₁) * F' l₁ t)|)
            (𝓝[>] l₁) (𝓝 0) := by
          simpa [norm_smul, Real.norm_eq_abs, abs_mul] using hd.norm
        refine hd_norm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx_pos : 0 < x - l₁ := sub_pos.mpr (Set.mem_Ioi.mp hx)
        congr 1; field_simp [hx_pos.ne']
      have hlim_sub : Tendsto (fun x : ℝ ↦ (x - l₁)⁻¹ * (F x t - F l₁ t) - F' l₁ t)
          (𝓝[>] l₁) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
      have hlim_val : Tendsto (fun x : ℝ ↦ (x - l₁)⁻¹ * (F x t - F l₁ t))
          (𝓝[>] l₁) (𝓝 (F' l₁ t)) := by
        simpa using hlim_sub.add_const (F' l₁ t)
      exact hlim_val.abs
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with x hx
    have hx_pos : 0 < x - l₁ := sub_pos.mpr hx.1
    rw [abs_mul, abs_inv, abs_of_pos hx_pos]
    calc (x - l₁)⁻¹ * |F x t - F l₁ t| ≤ (x - l₁)⁻¹ * (bound t * (x - l₁)) :=
          mul_le_mul_of_nonneg_left (hmvt t ht x hx) (inv_nonneg.mpr hx_pos.le)
      _ = bound t := by field_simp [hx_pos.ne']
  have hF'_int : IntegrableOn (F' l₁) (Set.Ioi 0) :=
    hbound_int.mono' hF'_meas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht ↦ hF'_bound t ht))
  have hFx_int : ∀ x ∈ Set.Ioo l₁ l₂, IntegrableOn (F x) (Set.Ioi 0) := fun x hx ↦
    IntegrableOn.congr_fun
      (hF_int.add ((hbound_int.const_mul (x - l₁)).mono'
        ((hF_meas x (Set.Ioo_subset_Icc_self hx)).sub (hF_meas l₁ (Set.left_mem_Icc.mpr hl.le)))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_eq_abs, mul_comm]; exact hmvt t ht x hx))))
      (fun t _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  refine ⟨hF'_int, HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (Ico_mem_nhdsGE hl)⟩
  rw [hasDerivWithinAt_iff_tendsto]
  let g : ℝ → ℝ → ℝ := fun x t ↦
    if x = l₁ then 0 else (x - l₁)⁻¹ * (F x t - F l₁ t) - F' l₁ t
  have hg_meas : ∀ᶠ x in 𝓝[Set.Ico l₁ l₂] l₁,
      AEStronglyMeasurable (g x) (volume.restrict (Set.Ioi 0)) :=
    eventually_nhdsWithin_of_forall fun x hx ↦ by
      dsimp only [g]; split_ifs with hxl
      · exact aestronglyMeasurable_const
      · have hx_oo : x ∈ Set.Ioo l₁ l₂ := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxl), hx.2⟩
        exact (((hF_meas x (Set.Ioo_subset_Icc_self hx_oo)).sub
          (hF_meas l₁ (Set.left_mem_Icc.mpr hl.le))).const_mul (x - l₁)⁻¹).sub hF'_meas
  have hg_bound : ∀ᶠ x in 𝓝[Set.Ico l₁ l₂] l₁, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖g x t‖ ≤ bound t + |F' l₁ t| :=
    eventually_nhdsWithin_of_forall fun x hx ↦
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ by
        dsimp only [g]; split_ifs with hxl
        · rw [norm_zero]; exact add_nonneg ((abs_nonneg _).trans (hF'_bound t ht)) (abs_nonneg _)
        · have hx_oo : x ∈ Set.Ioo l₁ l₂ := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxl), hx.2⟩
          have hx_pos : 0 < x - l₁ := sub_pos.mpr hx_oo.1
          rw [Real.norm_eq_abs]
          have htri : |(x - l₁)⁻¹ * (F x t - F l₁ t) - F' l₁ t| ≤
              |(x - l₁)⁻¹ * (F x t - F l₁ t)| + |F' l₁ t| := abs_sub _ _
          rw [abs_mul, abs_inv, abs_of_pos hx_pos] at htri
          have hmul_le : (x - l₁)⁻¹ * |F x t - F l₁ t| ≤ (x - l₁)⁻¹ * (bound t * (x - l₁)) :=
            mul_le_mul_of_nonneg_left (hmvt t ht x hx_oo) (inv_nonneg.mpr hx_pos.le)
          have hcancel : (x - l₁)⁻¹ * (bound t * (x - l₁)) = bound t := by
            field_simp [hx_pos.ne']
          linarith)
  have hico : Set.Ico l₁ l₂ = insert l₁ (Set.Ioo l₁ l₂) := by
    ext y; simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_Ioo]
    exact ⟨fun h ↦ (eq_or_lt_of_le h.1).imp (fun he ↦ he.symm) (fun hlt ↦ ⟨hlt, h.2⟩),
      fun h ↦ h.elim (fun he ↦ ⟨he.ge, he ▸ hl⟩) (fun ⟨hlt, h2⟩ ↦ ⟨hlt.le, h2⟩)⟩
  have hg_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun x ↦ g x t) (𝓝[Set.Ico l₁ l₂] l₁) (𝓝 0) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ by
      rw [hico, nhdsWithin_insert, tendsto_sup]
      refine ⟨by simpa [g] using tendsto_pure_nhds (fun x ↦ g x t) l₁, ?_⟩
      have hd := (hasDerivWithinAt_iff_tendsto.mp (hderiv_l1 t ht)).mono_left
        (nhdsWithin_mono l₁ fun x (hx : x ∈ Set.Ioo l₁ l₂) ↦ hx.1.le)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd_norm : Tendsto
          (fun x : ℝ ↦ |(x - l₁)⁻¹ * (F x t - F l₁ t - (x - l₁) * F' l₁ t)|)
          (𝓝[Set.Ioo l₁ l₂] l₁) (𝓝 0) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_mul] using hd.norm
      refine hd_norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x - l₁ := sub_pos.mpr hx.1
      dsimp only [g]; split_ifs with hxl
      · exact absurd hxl hx.1.ne'
      · rw [Real.norm_eq_abs]; congr 1; field_simp [hx_pos.ne'])
  have hint_tend : Tendsto (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g x t)
      (𝓝[Set.Ico l₁ l₂] l₁) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (bound := fun t ↦ bound t + |F' l₁ t|) hg_meas hg_bound
      (hbound_int.add hF'_int.norm) hg_lim
  have hint_norm : Tendsto (fun x ↦ ‖∫ t in Set.Ioi (0 : ℝ), g x t‖)
      (𝓝[Set.Ico l₁ l₂] l₁) (𝓝 0) := by
    simpa using hint_tend.norm
  refine hint_norm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · simp [g]
  · have hx_oo : x ∈ Set.Ioo l₁ l₂ := ⟨hx_gt, hx.2⟩
    have hx_pos : 0 < x - l₁ := sub_pos.mpr hx_gt
    have hg_eq : (∫ t in Set.Ioi (0 : ℝ), g x t) =
        (x - l₁)⁻¹ * ((∫ t in Set.Ioi (0 : ℝ), F x t) - (∫ t in Set.Ioi (0 : ℝ), F l₁ t) -
          (x - l₁) * (∫ t in Set.Ioi (0 : ℝ), F' l₁ t)) := by
      have hsub1 := integral_sub (hFx_int x hx_oo) hF_int
      have hmul := integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (x - l₁)⁻¹ (fun t ↦ F x t - F l₁ t)
      have hsub2 := integral_sub ((hFx_int x hx_oo).sub hF_int |>.const_mul (x - l₁)⁻¹) hF'_int
      simp only [Pi.sub_apply] at hsub2
      rw [hsub1] at hmul; rw [hmul] at hsub2
      rw [(setIntegral_congr_fun measurableSet_Ioi
        fun t _ ↦ by simp [g, hx_gt.ne']).trans hsub2]
      field_simp [hx_pos.ne']
    rw [hg_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      Real.norm_of_nonneg hx_pos.le, smul_eq_mul]

private lemma hasDerivWithinAt_Ioi_Iic_of_dominated {l₁ l₂ : ℝ} (hl : l₁ < l₂)
    {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hF_meas : ∀ x ∈ Set.Icc l₁ l₂, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)))
    (hF_int : IntegrableOn (F l₂) (Set.Ioi 0))
    (hF'_meas : AEStronglyMeasurable (F' l₂) (volume.restrict (Set.Ioi 0)))
    (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (hbound : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo l₁ l₂, |F' x t| ≤ bound t)
    (hcont_x : ∀ t > (0 : ℝ), ContinuousOn (fun x ↦ F x t) (Set.Icc l₁ l₂))
    (hderiv_x : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo l₁ l₂, HasDerivAt (fun ξ ↦ F ξ t) (F' x t) x)
    (hderiv_l2 : ∀ t > (0 : ℝ), HasDerivWithinAt (fun ξ ↦ F ξ t) (F' l₂ t) (Set.Iic l₂) l₂) :
    IntegrableOn (F' l₂) (Set.Ioi 0) ∧
      HasDerivWithinAt (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), F x t)
        (∫ t in Set.Ioi (0 : ℝ), F' l₂ t) (Set.Iic l₂) l₂ := by
  let G : ℝ → ℝ → ℝ := fun y t ↦ F (-y) t
  let G' : ℝ → ℝ → ℝ := fun y t ↦ -F' (-y) t
  have hneg_cc : ∀ y ∈ Set.Icc (-l₂) (-l₁), -y ∈ Set.Icc l₁ l₂ := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hneg_oo : ∀ y ∈ Set.Ioo (-l₂) (-l₁), -y ∈ Set.Ioo l₁ l₂ := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hneg_cont : Continuous fun x : ℝ ↦ -x := continuous_neg
  have hmap_ici : Tendsto (fun η : ℝ ↦ -η) (𝓝[Set.Ici (-l₂)] (-l₂)) (𝓝[Set.Iic l₂] l₂) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun η (hη : -l₂ ≤ η) ↦ neg_le.mp hη⟩
    have h0 := (hneg_cont.continuousAt (x := -l₂)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ici (-l₂)))
    rwa [neg_neg] at h0
  have hmap_iic : Tendsto (fun x : ℝ ↦ -x) (𝓝[Set.Iic l₂] l₂) (𝓝[Set.Ici (-l₂)] (-l₂)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x (hx : x ≤ l₂) ↦ neg_le_neg hx⟩
    exact (hneg_cont.continuousAt (x := l₂)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iic l₂))
  obtain ⟨hG'_int, hG_deriv⟩ := hasDerivWithinAt_Ioi_Ici_of_dominated (neg_lt_neg hl)
    (F := G) (F' := G') (bound := bound)
    (fun y hy ↦ hF_meas (-y) (hneg_cc y hy)) (by simpa [G] using hF_int)
    (by simpa [G'] using hF'_meas.fun_neg) hbound_int
    (fun t ht y hy ↦ by simpa [G', abs_neg] using hbound t ht (-y) (hneg_oo y hy))
    (fun t ht ↦ (hcont_x t ht).comp continuous_neg.continuousOn hneg_cc)
    (fun t ht y hy ↦ by
      rw [hasDerivAt_iff_tendsto]
      have h1 := (hasDerivAt_iff_tendsto.mp (hderiv_x t ht (-y) (hneg_oo y hy))).comp
        (by simpa using hneg_cont.continuousAt.tendsto (x := y))
      refine h1.congr' (Eventually.of_forall fun η ↦ ?_)
      dsimp only [Function.comp_def, G, G']
      rw [show -η - -y = -(η - y) by ring, norm_neg, smul_eq_mul, smul_eq_mul]
      ring_nf)
    (fun t ht ↦ by
      rw [hasDerivWithinAt_iff_tendsto]
      have h1 := (hasDerivWithinAt_iff_tendsto.mp (hderiv_l2 t ht)).comp hmap_ici
      refine h1.congr' (Eventually.of_forall fun η ↦ ?_)
      dsimp only [Function.comp_def, G, G']
      rw [show -η - l₂ = -(η - -l₂) by ring, norm_neg, neg_neg, smul_eq_mul, smul_eq_mul]
      ring_nf)
  refine ⟨by simpa [G'] using hG'_int.fun_neg, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto]
  have h1 := (hasDerivWithinAt_iff_tendsto.mp hG_deriv).comp hmap_iic
  have hint_neg : -∫ t in Set.Ioi (0 : ℝ), G' (-l₂) t = ∫ t in Set.Ioi (0 : ℝ), F' l₂ t := by
    simp only [G', neg_neg, integral_neg, neg_neg]
  refine h1.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def, G]
  rw [show -x - -l₂ = -(x - l₂) by ring, norm_neg, smul_eq_mul, smul_eq_mul]
  have hmul_neg : -(x - l₂) * ∫ t in Set.Ioi (0 : ℝ), G' (-l₂) t =
      (x - l₂) * ∫ t in Set.Ioi (0 : ℝ), F' l₂ t := by
    rw [neg_mul, ← mul_neg, hint_neg]
  simp_rw [neg_neg]; rw [hmul_neg]

/-- PDE-to-ODE bridge in the Laplace domain (eqs. 23, 25--26): if $u(x, t)$ solves the
time-domain reaction--diffusion IBVP `IsReactionDiffusionBVP P f φ g₁ g₂ T u` for all $T > 0$ and
satisfies standard Laplace integrability and dominated spatial differentiation hypotheses on
$[P.l_1, P.l_2] \times (0, \infty)$, then $U(x) := \mathcal{L}_{\mathbb{R}}\{u(x, \cdot)\}(p)$
solves `IsLaplaceReactionDiffusionBVP P p` with Laplace-transformed source and boundary data. -/
theorem isLaplaceReactionDiffusionBVP_of_timeDomain
    {P : ReactionDiffusionParams} (hl : P.l₁ < P.l₂)
    {f : ℝ → ℝ → ℝ} {φ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hbvp : ∀ T > (0 : ℝ), IsReactionDiffusionBVP P f φ g₁ g₂ T u)
    (hu_cont_t : ∀ x ∈ Set.Icc P.l₁ P.l₂, ContinuousOn (fun t ↦ u x t) (Set.Ici 0))
    (hu_diff_t : ∀ x ∈ Set.Ioo P.l₁ P.l₂, ∀ t > (0 : ℝ), DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_int : ∀ x ∈ Set.Icc P.l₁ P.l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * u x t) (Set.Ioi 0))
    (hut_int : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun τ ↦ u x τ) t) (Set.Ioi 0))
    (hf_int : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      IntegrableOn (fun t ↦ Real.exp (-p * t) * f x t) (Set.Ioi 0))
    (hu_cont_x : ∀ t > (0 : ℝ), ContinuousOn (fun x ↦ u x t) (Set.Icc P.l₁ P.l₂))
    (hu_diff_x : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ (fun ξ ↦ u ξ t) x)
    (hu_deriv_l1 : ∀ t > (0 : ℝ), DifferentiableWithinAt ℝ (fun ξ ↦ u ξ t) (Set.Ici P.l₁) P.l₁)
    (hu_deriv_l2 : ∀ t > (0 : ℝ), DifferentiableWithinAt ℝ (fun ξ ↦ u ξ t) (Set.Iic P.l₂) P.l₂)
    (hux_meas : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      AEStronglyMeasurable (fun t ↦ deriv (fun ξ ↦ u ξ t) x) (volume.restrict (Set.Ioi 0)))
    (hux_bdry_meas :
      AEStronglyMeasurable (fun t ↦ derivWithin (fun ξ ↦ u ξ t) (Set.Ici P.l₁) P.l₁)
        (volume.restrict (Set.Ioi 0)) ∧
      AEStronglyMeasurable (fun t ↦ derivWithin (fun ξ ↦ u ξ t) (Set.Iic P.l₂) P.l₂)
        (volume.restrict (Set.Ioi 0)))
    (hbound₁ : ∃ bound₁ : ℝ → ℝ, IntegrableOn bound₁ (Set.Ioi 0) ∧
      ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo P.l₁ P.l₂,
        Real.exp (-p * t) * |deriv (fun ξ ↦ u ξ t) x| ≤ bound₁ t)
    (hux_diff_x : ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x)
    (huxx_meas : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      AEStronglyMeasurable (fun t ↦ deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x)
        (volume.restrict (Set.Ioi 0)))
    (hbound₂ : ∃ bound₂ : ℝ → ℝ, IntegrableOn bound₂ (Set.Ioi 0) ∧
      ∀ t > (0 : ℝ), ∀ x ∈ Set.Ioo P.l₁ P.l₂,
        Real.exp (-p * t) * |deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x| ≤ bound₂ t) :
    IsLaplaceReactionDiffusionBVP P p
      (fun x ↦ LaplaceTransform.realLaplaceTransform (f x) p) φ
      (LaplaceTransform.realLaplaceTransform g₁ p) (LaplaceTransform.realLaplaceTransform g₂ p)
      (fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p) := by
  obtain ⟨bound₁, hbound₁_int, hbound₁_le⟩ := hbound₁
  obtain ⟨bound₂, hbound₂_int, hbound₂_le⟩ := hbound₂
  let U : ℝ → ℝ := fun x ↦ LaplaceTransform.realLaplaceTransform (u x) p
  let F₁ : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-p * t) * u x t
  let F₁' : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-p * t) * deriv (fun ξ ↦ u ξ t) x
  let F₂' : ℝ → ℝ → ℝ := fun x t ↦
    Real.exp (-p * t) * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x
  have hF₁_meas : ∀ x ∈ Set.Icc P.l₁ P.l₂,
      AEStronglyMeasurable (F₁ x) (volume.restrict (Set.Ioi 0)) := fun x hx ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((hu_cont_t x hx).mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
  have hF₁'_meas : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      AEStronglyMeasurable (F₁' x) (volume.restrict (Set.Ioi 0)) := fun x hx ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (hux_meas x hx)
  have hF₂'_meas : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      AEStronglyMeasurable (F₂' x) (volume.restrict (Set.Ioi 0)) := fun x hx ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (huxx_meas x hx)
  have hfirst : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      IntegrableOn (F₁' x) (Set.Ioi 0) ∧ HasDerivAt U (∫ t in Set.Ioi (0 : ℝ), F₁' x t) x :=
    fun x hx ↦ hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo P.l₁ P.l₂)
      (Ioo_mem_nhds hx.1 hx.2)
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
        hF₁_meas ξ (Set.Ioo_subset_Icc_self hξ))
      (hu_int x (Set.Ioo_subset_Icc_self hx)) (hF₁'_meas x hx)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ξ hξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hbound₁_le t ht ξ hξ))
      hbound₁_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ξ hξ ↦
        (hu_diff_x t ht ξ hξ).hasDerivAt.const_mul (Real.exp (-p * t))))
  have hsecond : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      IntegrableOn (F₂' x) (Set.Ioi 0) ∧
        HasDerivAt (fun ξ ↦ ∫ t in Set.Ioi (0 : ℝ), F₁' ξ t)
          (∫ t in Set.Ioi (0 : ℝ), F₂' x t) x := fun x hx ↦
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo P.l₁ P.l₂)
      (Ioo_mem_nhds hx.1 hx.2) (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hF₁'_meas)
      (hfirst x hx).1 (hF₂'_meas x hx)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ξ hξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hbound₂_le t ht ξ hξ))
      hbound₂_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ξ hξ ↦
        (hux_diff_x t ht ξ hξ).hasDerivAt.const_mul (Real.exp (-p * t))))
  have hrobin_combo : ∀ {α β : ℝ} {u_b ux_b g_b : ℝ → ℝ},
      IntegrableOn (fun t ↦ Real.exp (-p * t) * u_b t) (Set.Ioi 0) →
      IntegrableOn (fun t ↦ Real.exp (-p * t) * ux_b t) (Set.Ioi 0) →
      EqOn (fun t ↦ α * u_b t + β * ux_b t) g_b (Set.Ioi 0) →
      α * LaplaceTransform.realLaplaceTransform u_b p +
        β * LaplaceTransform.realLaplaceTransform ux_b p =
        LaplaceTransform.realLaplaceTransform g_b p := fun {α β u_b ux_b g_b} hu_b hux_b hgb ↦ by
    have hgb' : EqOn ((fun t ↦ α * u_b t) + fun t ↦ β * ux_b t) g_b (Set.Ioi 0) :=
      fun t ht ↦ by simpa only [Pi.add_apply] using hgb ht
    rw [← LaplaceTransform.realLaplaceTransform_const_mul α u_b p,
      ← LaplaceTransform.realLaplaceTransform_const_mul β ux_b p,
      ← LaplaceTransform.realLaplaceTransform_add
        (IntegrableOn.congr_fun (hu_b.const_mul α) (fun t _ ↦ by ring) measurableSet_Ioi)
        (IntegrableOn.congr_fun (hux_b.const_mul β) (fun t _ ↦ by ring) measurableSet_Ioi),
      LaplaceTransform.realLaplaceTransform_congr hgb' p]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hev : deriv U =ᶠ[𝓝 x] fun ξ ↦ ∫ t in Set.Ioi (0 : ℝ), F₁' ξ t :=
      eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦ (hfirst ξ hξ).2.deriv
    have hd2 : deriv (fun ξ ↦ deriv U ξ) x =
        LaplaceTransform.realLaplaceTransform
          (fun t ↦ deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x) p := by
      rw [hev.deriv_eq, (hsecond x hx).2.deriv, LaplaceTransform.realLaplaceTransform_def]
    have ht_deriv : LaplaceTransform.realLaplaceTransform (fun τ ↦ deriv (fun s ↦ u x s) τ) p =
        p * U x - φ x := by
      rw [← (hbvp 1 zero_lt_one).2.1 x (Set.Ioo_subset_Icc_self hx)]
      exact realLaplaceTransform_deriv_time hp (hu_cont_t x (Set.Ioo_subset_Icc_self hx))
        (fun t ht ↦ (hu_diff_t x hx t ht).hasDerivAt) (hut_int x hx)
    have hpde_eq : EqOn (fun t ↦ deriv (fun τ ↦ u x τ) t)
        (((f x) + (fun t ↦ P.a ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x)) -
          (fun t ↦ P.b * u x t)) (Set.Ioi 0) := fun t ht ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith [(hbvp (t + 1) (by linarith [Set.mem_Ioi.mp ht])).1 x hx t
        ⟨Set.mem_Ioi.mp ht, by linarith [Set.mem_Ioi.mp ht]⟩]
    have hint_xx : IntegrableOn
        (fun t ↦ Real.exp (-p * t) * (P.a ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hsecond x hx).1.const_mul (P.a ^ 2))
        (fun t _ ↦ by dsimp only [F₂']; ring) measurableSet_Ioi
    have hint_add : IntegrableOn
        (fun t ↦ Real.exp (-p * t) *
          ((f x) + (fun τ ↦ P.a ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ τ) ξ) x)) t)
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hf_int x hx).add hint_xx)
        (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hint_u : IntegrableOn (fun t ↦ Real.exp (-p * t) * (P.b * u x t)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hu_int x (Set.Ioo_subset_Icc_self hx)).const_mul P.b)
        (fun t _ ↦ by ring) measurableSet_Ioi
    have hlap_ut : LaplaceTransform.realLaplaceTransform (fun τ ↦ deriv (fun s ↦ u x s) τ) p =
        LaplaceTransform.realLaplaceTransform (f x) p +
          P.a ^ 2 * LaplaceTransform.realLaplaceTransform
            (fun t ↦ deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x) p - P.b * U x := by
      rw [LaplaceTransform.realLaplaceTransform_congr hpde_eq p,
        LaplaceTransform.realLaplaceTransform_sub hint_add hint_u,
        LaplaceTransform.realLaplaceTransform_add (hf_int x hx) hint_xx,
        LaplaceTransform.realLaplaceTransform_const_mul,
        LaplaceTransform.realLaplaceTransform_const_mul]
    rw [ht_deriv, ← hd2] at hlap_ut; linarith
  · let ux_l1 : ℝ → ℝ := fun t ↦ derivWithin (fun ξ ↦ u ξ t) (Set.Ici P.l₁) P.l₁
    let F₁'_l1 : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * ux_l1 t
    have hbdry1 := hasDerivWithinAt_Ioi_Ici_of_dominated hl
      (F := F₁) (F' := fun x t ↦ if x = P.l₁ then F₁'_l1 t else F₁' x t) (bound := bound₁)
      hF₁_meas (hu_int P.l₁ (Set.left_mem_Icc.mpr hl.le))
      (((Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-p * t))).mul hux_bdry_meas.1).congr
        (Eventually.of_forall fun t ↦ by simp [F₁'_l1, ux_l1, Pi.mul_apply]))
      hbound₁_int
      (fun t ht x hx ↦ by
        split_ifs with h
        · exact absurd h hx.1.ne'
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hbound₁_le t ht x hx)
      (fun t ht ↦ (Continuous.continuousOn (by fun_prop)).mul (hu_cont_x t ht))
      (fun t ht x hx ↦ by
        split_ifs with h
        · exact absurd h hx.1.ne'
        · exact (hu_diff_x t ht x hx).hasDerivAt.const_mul (Real.exp (-p * t)))
      (fun t ht ↦ by
        simp only [↓reduceIte, F₁'_l1, ux_l1]
        exact (hu_deriv_l1 t ht).hasDerivWithinAt.const_mul (Real.exp (-p * t)))
    have hd1 : derivWithin U (Set.Ici P.l₁) P.l₁ =
        LaplaceTransform.realLaplaceTransform ux_l1 p := by
      have hd := hbdry1.2; simp only [↓reduceIte] at hd
      change derivWithin (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), F₁ x t) (Set.Ici P.l₁) P.l₁ = _
      rw [hd.derivWithin (uniqueDiffWithinAt_Ici P.l₁), LaplaceTransform.realLaplaceTransform_def]
    rw [hd1]
    exact hrobin_combo (hu_int P.l₁ (Set.left_mem_Icc.mpr hl.le))
      (by simpa [F₁'_l1] using hbdry1.1) fun t ht ↦
      (hbvp (t + 1) (by linarith [Set.mem_Ioi.mp ht])).2.2.1 t
        ⟨(Set.mem_Ioi.mp ht).le, by linarith [Set.mem_Ioi.mp ht]⟩
  · let ux_l2 : ℝ → ℝ := fun t ↦ derivWithin (fun ξ ↦ u ξ t) (Set.Iic P.l₂) P.l₂
    let F₁'_l2 : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * ux_l2 t
    have hbdry2 := hasDerivWithinAt_Ioi_Iic_of_dominated hl
      (F := F₁) (F' := fun x t ↦ if x = P.l₂ then F₁'_l2 t else F₁' x t) (bound := bound₁)
      hF₁_meas (hu_int P.l₂ (Set.right_mem_Icc.mpr hl.le))
      (((Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-p * t))).mul hux_bdry_meas.2).congr
        (Eventually.of_forall fun t ↦ by simp [F₁'_l2, ux_l2, Pi.mul_apply]))
      hbound₁_int
      (fun t ht x hx ↦ by
        split_ifs with h
        · exact absurd h hx.2.ne
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hbound₁_le t ht x hx)
      (fun t ht ↦ (Continuous.continuousOn (by fun_prop)).mul (hu_cont_x t ht))
      (fun t ht x hx ↦ by
        split_ifs with h
        · exact absurd h hx.2.ne
        · exact (hu_diff_x t ht x hx).hasDerivAt.const_mul (Real.exp (-p * t)))
      (fun t ht ↦ by
        simp only [↓reduceIte, F₁'_l2, ux_l2]
        exact (hu_deriv_l2 t ht).hasDerivWithinAt.const_mul (Real.exp (-p * t)))
    have hd2 : derivWithin U (Set.Iic P.l₂) P.l₂ =
        LaplaceTransform.realLaplaceTransform ux_l2 p := by
      have hd := hbdry2.2; simp only [↓reduceIte] at hd
      change derivWithin (fun x ↦ ∫ t in Set.Ioi (0 : ℝ), F₁ x t) (Set.Iic P.l₂) P.l₂ = _
      rw [hd.derivWithin (uniqueDiffWithinAt_Iic P.l₂), LaplaceTransform.realLaplaceTransform_def]
    rw [hd2]
    exact hrobin_combo (hu_int P.l₂ (Set.right_mem_Icc.mpr hl.le))
      (by simpa [F₁'_l2] using hbdry2.1) fun t ht ↦
      (hbvp (t + 1) (by linarith [Set.mem_Ioi.mp ht])).2.2.2 t
        ⟨(Set.mem_Ioi.mp ht).le, by linarith [Set.mem_Ioi.mp ht]⟩

/-!
### Section 2: Operational Solution $U(x, p)$ (Eq. 27), Transform of Eq. (19), and ODE
Verification
-/

/-- Closed-form operational solution $U(x, p)$ in the Laplace domain (eq. 27) expressed in
terms of boundary values `U_l1, U_l2`, boundary spatial derivatives `Ux_l1, Ux_l2`, and
remainder `R`. -/
def laplaceOperationalSol (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (x p : ℝ) : ℝ :=
  (P.a / (2 * Real.sqrt (P.b + p))) *
      (Ux_l2 p * chi P.a P.b (P.l₂ - x) p - Ux_l1 p * chi P.a P.b (x - P.l₁) p) +
    (1 / 2 : ℝ) *
      (U_l2 p * chi P.a P.b (P.l₂ - x) p + U_l1 p * chi P.a P.b (x - P.l₁) p) + R x p

theorem laplaceOperationalSol_def (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (x p : ℝ) :
    laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p =
      (P.a / (2 * Real.sqrt (P.b + p))) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - x) p - Ux_l1 p * chi P.a P.b (x - P.l₁) p) +
        (1 / 2 : ℝ) *
          (U_l2 p * chi P.a P.b (P.l₂ - x) p + U_l1 p * chi P.a P.b (x - P.l₁) p) + R x p := rfl

@[simp]
theorem laplaceOperationalSol_zero_R (P : ReactionDiffusionParams)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (x p : ℝ) :
    laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 x p =
      (P.a / (2 * Real.sqrt (P.b + p))) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - x) p - Ux_l1 p * chi P.a P.b (x - P.l₁) p) +
        (1 / 2 : ℝ) *
          (U_l2 p * chi P.a P.b (P.l₂ - x) p + U_l1 p * chi P.a P.b (x - P.l₁) p) := by
  simp [laplaceOperationalSol_def]

@[simp]
theorem laplaceOperationalSol_zero_boundary (P : ReactionDiffusionParams)
    (R : ℝ → ℝ → ℝ) (x p : ℝ) :
    laplaceOperationalSol P R (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x p = R x p := by
  simp [laplaceOperationalSol_def]

@[simp]
theorem laplaceOperationalSol_at_l1 (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (p : ℝ) :
    laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₁ p =
      (P.a / (2 * Real.sqrt (P.b + p))) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - P.l₁) p - Ux_l1 p) +
        (1 / 2 : ℝ) * (U_l2 p * chi P.a P.b (P.l₂ - P.l₁) p + U_l1 p) + R P.l₁ p := by
  simp [laplaceOperationalSol_def]

@[simp]
theorem laplaceOperationalSol_at_l2 (P : ReactionDiffusionParams) (R : ℝ → ℝ → ℝ)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (p : ℝ) :
    laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₂ p =
      (P.a / (2 * Real.sqrt (P.b + p))) *
          (Ux_l2 p - Ux_l1 p * chi P.a P.b (P.l₂ - P.l₁) p) +
        (1 / 2 : ℝ) * (U_l2 p + U_l1 p * chi P.a P.b (P.l₂ - P.l₁) p) + R P.l₂ p := by
  simp [laplaceOperationalSol_def]

/-- Operational Laplace transform of the full time-domain integral representation (eq. 19) equals
the closed-form operational solution `laplaceOperationalSol` (eq. 27). -/
theorem realLaplaceTransform_fullIntegralRep
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Set.Ioo P.l₁ P.l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ} {r : ℝ → ℝ → ℝ}
    (hu1_cont : ContinuousOn u_l1 (Set.Ici 0)) (hu2_cont : ContinuousOn u_l2 (Set.Ici 0))
    (hux1_cont : ContinuousOn ux_l1 (Set.Ici 0)) (hux2_cont : ContinuousOn ux_l2 (Set.Ici 0))
    (hu1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * u_l1 t) (Set.Ioi 0))
    (hu2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * u_l2 t) (Set.Ioi 0))
    (hux1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * ux_l1 t) (Set.Ioi 0))
    (hux2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * ux_l2 t) (Set.Ioi 0))
    (hr_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * r x t) (Set.Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
        (fun t ↦ fitSingleLayerTerm P.a P.b P.l₁ P.l₂ ux_l1 ux_l2 x t +
          fitDoubleLayerTerm P.a P.b P.l₁ P.l₂ u_l1 u_l2 x t + r x t) p =
      laplaceOperationalSol P
        (fun ξ q ↦ LaplaceTransform.realLaplaceTransform (r ξ) q)
        (fun q ↦ LaplaceTransform.realLaplaceTransform u_l1 q)
        (fun q ↦ LaplaceTransform.realLaplaceTransform u_l2 q)
        (fun q ↦ LaplaceTransform.realLaplaceTransform ux_l1 q)
        (fun q ↦ LaplaceTransform.realLaplaceTransform ux_l2 q) x p := by
  have hd2_pos : 0 < P.l₂ - x := sub_pos.mpr hx.2
  have hd1_pos : 0 < x - P.l₁ := sub_pos.mpr hx.1
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  have hk1_meas : ∀ c, AEStronglyMeasurable (LaplaceTransform.heatSingleLayerKernel P.a P.b c)
      (volume.restrict (Set.Ioi 0)) := fun c ↦
    (continuousOn_heatSingleLayerKernel hP.a_pos).aestronglyMeasurable measurableSet_Ioi
  have hk2_meas : ∀ c, AEStronglyMeasurable (LaplaceTransform.heatDoubleLayerKernel P.a P.b c)
      (volume.restrict (Set.Ioi 0)) := fun c ↦
    (continuousOn_heatDoubleLayerKernel hP.a_pos).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hc1_2_int, hc1_2_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
    ((hux2_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (hk1_meas _) hux2_int
    (LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel hP.a_pos hd2_pos.le hbp)
  obtain ⟨hc1_1_int, hc1_1_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
    ((hux1_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (hk1_meas _) hux1_int
    (LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel hP.a_pos hd1_pos.le hbp)
  obtain ⟨hc2_2_int, hc2_2_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
    ((hu2_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (hk2_meas _) hu2_int
    (LaplaceTransform.integrableOn_exp_neg_mul_heatDoubleLayerKernel hP.a_pos hd2_pos hbp.le)
  obtain ⟨hc2_1_int, hc2_1_lap⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
    ((hu1_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (hk2_meas _) hu1_int
    (LaplaceTransform.integrableOn_exp_neg_mul_heatDoubleLayerKernel hP.a_pos hd1_pos hbp.le)
  let conv1 : ℝ → ℝ := fun t ↦
    MeasureTheory.posConvolution ux_l2 (LaplaceTransform.heatSingleLayerKernel P.a P.b (P.l₂ - x))
      (ContinuousLinearMap.mul ℝ ℝ) volume t -
    MeasureTheory.posConvolution ux_l1 (LaplaceTransform.heatSingleLayerKernel P.a P.b (x - P.l₁))
      (ContinuousLinearMap.mul ℝ ℝ) volume t
  let conv2 : ℝ → ℝ := fun t ↦
    MeasureTheory.posConvolution u_l2 (LaplaceTransform.heatDoubleLayerKernel P.a P.b (P.l₂ - x))
      (ContinuousLinearMap.mul ℝ ℝ) volume t +
    MeasureTheory.posConvolution u_l1 (LaplaceTransform.heatDoubleLayerKernel P.a P.b (x - P.l₁))
      (ContinuousLinearMap.mul ℝ ℝ) volume t
  have hcongr : EqOn
      (fun t ↦ fitSingleLayerTerm P.a P.b P.l₁ P.l₂ ux_l1 ux_l2 x t +
        fitDoubleLayerTerm P.a P.b P.l₁ P.l₂ u_l1 u_l2 x t + r x t)
      (fun t ↦ conv1 t + conv2 t + r x t) (Set.Ioi 0) := fun t ht ↦ by
    have ht_nn : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    dsimp only
    rw [fitSingleLayerTerm_eq_posConvolution hP.a_pos ht_nn
        (hux1_cont.mono Set.Icc_subset_Ici_self) (hux2_cont.mono Set.Icc_subset_Ici_self) x,
      fitDoubleLayerTerm_eq_posConvolution hP.a_pos ht_nn hx.1.ne' hx.2.ne
        (hu1_cont.mono Set.Icc_subset_Ici_self) (hu2_cont.mono Set.Icc_subset_Ici_self)]
  have hconv1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * conv1 t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hc1_2_int.sub hc1_1_int)
      (fun t _ ↦ by dsimp [conv1]; ring) measurableSet_Ioi
  have hconv2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * conv2 t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hc2_2_int.add hc2_1_int)
      (fun t _ ↦ by dsimp [conv2]; ring) measurableSet_Ioi
  have hconv12_int :
      IntegrableOn (fun t ↦ Real.exp (-p * t) * (conv1 + conv2) t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hconv1_int.add hconv2_int)
      (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hconv_eq : (fun t ↦ conv1 t + conv2 t + r x t) = (conv1 + conv2) + r x := by
    ext t; simp only [Pi.add_apply]
  have hconv1_eq : conv1 =
      MeasureTheory.posConvolution ux_l2
        (LaplaceTransform.heatSingleLayerKernel P.a P.b (P.l₂ - x))
        (ContinuousLinearMap.mul ℝ ℝ) volume -
      MeasureTheory.posConvolution ux_l1
        (LaplaceTransform.heatSingleLayerKernel P.a P.b (x - P.l₁))
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext t; simp only [conv1, Pi.sub_apply]
  have hconv2_eq : conv2 =
      MeasureTheory.posConvolution u_l2
        (LaplaceTransform.heatDoubleLayerKernel P.a P.b (P.l₂ - x))
        (ContinuousLinearMap.mul ℝ ℝ) volume +
      MeasureTheory.posConvolution u_l1
        (LaplaceTransform.heatDoubleLayerKernel P.a P.b (x - P.l₁))
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext t; simp only [conv2, Pi.add_apply]
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr p, hconv_eq,
    LaplaceTransform.realLaplaceTransform_add hconv12_int hr_int,
    LaplaceTransform.realLaplaceTransform_add hconv1_int hconv2_int,
    hconv1_eq, hconv2_eq,
    LaplaceTransform.realLaplaceTransform_sub hc1_2_int hc1_1_int,
    LaplaceTransform.realLaplaceTransform_add hc2_2_int hc2_1_int,
    hc1_2_lap, hc1_1_lap, hc2_2_lap, hc2_1_lap,
    LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel hP.a_pos hd2_pos.le hbp,
    LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel hP.a_pos hd1_pos.le hbp,
    LaplaceTransform.realLaplaceTransform_heatDoubleLayerKernel hP.a_pos hd2_pos hbp.le,
    LaplaceTransform.realLaplaceTransform_heatDoubleLayerKernel hP.a_pos hd1_pos hbp.le,
    laplaceOperationalSol_def, chi_def, chi_def]
  ring

private lemma hasDerivAt_chi_sub_left {a b l₁ p x : ℝ} :
    HasDerivAt (fun ξ : ℝ ↦ chi a b (ξ - l₁) p)
      (-(Real.sqrt (b + p) / a) * chi a b (x - l₁) p) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -(ξ - l₁) * Real.sqrt (b + p) / a)
      (-(Real.sqrt (b + p) / a)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const l₁).neg.mul_const
      (Real.sqrt (b + p)) |>.div_const a
  simp_rw [chi_def]
  exact hlin.exp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_chi_right_sub {a b l₂ p x : ℝ} :
    HasDerivAt (fun ξ : ℝ ↦ chi a b (l₂ - ξ) p)
      ((Real.sqrt (b + p) / a) * chi a b (l₂ - x) p) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -(l₂ - ξ) * Real.sqrt (b + p) / a)
      (Real.sqrt (b + p) / a) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_const x l₂).sub (hasDerivAt_id x)).neg.mul_const
      (Real.sqrt (b + p)) |>.div_const a
  simp_rw [chi_def]
  exact hlin.exp.congr_deriv (mul_comm _ _)

/-- Exact first spatial derivative of the homogeneous boundary part of `laplaceOperationalSol` at
any `x : ℝ`. -/
theorem hasDerivAt_laplaceOperationalSol_homog
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun ξ ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 ξ p)
      ((1 / 2 : ℝ) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - x) p + Ux_l1 p * chi P.a P.b (x - P.l₁) p) +
        (Real.sqrt (P.b + p) / (2 * P.a)) *
          (U_l2 p * chi P.a P.b (P.l₂ - x) p - U_l1 p * chi P.a P.b (x - P.l₁) p)) x := by
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr (hP.b_add_pos hp)).ne'
  have ha_ne : P.a ≠ 0 := hP.a_ne_zero
  have hd_r := hasDerivAt_chi_right_sub (a := P.a) (b := P.b) (l₂ := P.l₂) (p := p) (x := x)
  have hd_l := hasDerivAt_chi_sub_left (a := P.a) (b := P.b) (l₁ := P.l₁) (p := p) (x := x)
  have hsum := (((hd_r.const_mul (Ux_l2 p)).fun_sub (hd_l.const_mul (Ux_l1 p))).const_mul
    (P.a / (2 * Real.sqrt (P.b + p)))).fun_add
    (((hd_r.const_mul (U_l2 p)).fun_add (hd_l.const_mul (U_l1 p))).const_mul (1 / 2 : ℝ))
  have hfn : (fun ξ ↦ (P.a / (2 * Real.sqrt (P.b + p))) *
      (Ux_l2 p * chi P.a P.b (P.l₂ - ξ) p - Ux_l1 p * chi P.a P.b (ξ - P.l₁) p) +
      (1 / 2 : ℝ) * (U_l2 p * chi P.a P.b (P.l₂ - ξ) p + U_l1 p * chi P.a P.b (ξ - P.l₁) p)) =
      fun ξ ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 ξ p := by
    ext ξ; simp [laplaceOperationalSol_def]
  rw [hfn] at hsum; refine hsum.congr_deriv ?_; field_simp [hs_ne, ha_ne]; ring

/-- Exact second spatial derivative of the homogeneous boundary part of `laplaceOperationalSol` at
any `x : ℝ`. -/
theorem hasDerivAt_deriv_laplaceOperationalSol_homog
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun ξ ↦ deriv
        (fun ζ ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 ζ p) ξ)
      (((P.b + p) / P.a ^ 2) *
        laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 x p) x := by
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  have ha_ne : P.a ≠ 0 := hP.a_ne_zero
  rw [show (fun ξ ↦ deriv (fun ζ ↦
      laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 ζ p) ξ) =
      fun ξ ↦ (1 / 2 : ℝ) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - ξ) p + Ux_l1 p * chi P.a P.b (ξ - P.l₁) p) +
        (Real.sqrt (P.b + p) / (2 * P.a)) *
          (U_l2 p * chi P.a P.b (P.l₂ - ξ) p - U_l1 p * chi P.a P.b (ξ - P.l₁) p) from
    funext fun ξ ↦ (hasDerivAt_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2 ξ).deriv]
  have hd_r := hasDerivAt_chi_right_sub (a := P.a) (b := P.b) (l₂ := P.l₂) (p := p) (x := x)
  have hd_l := hasDerivAt_chi_sub_left (a := P.a) (b := P.b) (l₁ := P.l₁) (p := p) (x := x)
  refine ((((hd_r.const_mul (Ux_l2 p)).fun_add (hd_l.const_mul (Ux_l1 p))).const_mul
    (1 / 2 : ℝ)).fun_add (((hd_r.const_mul (U_l2 p)).fun_sub (hd_l.const_mul (U_l1 p))).const_mul
      (Real.sqrt (P.b + p) / (2 * P.a)))).congr_deriv ?_
  rw [laplaceOperationalSol_zero_R]
  have hsq : Real.sqrt (P.b + p) ^ 2 = P.b + p := Real.sq_sqrt hbp.le
  field_simp [hs_ne, ha_ne]
  rw [hsq]; ring

/-- Homogeneous Laplace-domain ODE satisfaction for the boundary part of
`laplaceOperationalSol`. -/
theorem isLaplaceReactionDiffusionODE_laplaceOperationalSol_homog
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    IsLaplaceReactionDiffusionODE P.a P.b p (fun _ ↦ 0) (fun _ ↦ 0) P.l₁ P.l₂
      (fun x ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 x p) := by
  intro x _
  rw [(hasDerivAt_deriv_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2 x).deriv]
  field_simp [hP.a_ne_zero]; ring

/-- Direct ODE verification (eq. 23): for admissible parameters `P` and `p > 0`, if
`x ↦ R x p` is twice differentiable on `(P.l₁, P.l₂)` and satisfies the inhomogeneous
Laplace-domain ODE, then `x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p` satisfies
the same ODE for any boundary traces `U_l1, U_l2, Ux_l1, Ux_l2`. -/
theorem isLaplaceReactionDiffusionODE_laplaceOperationalSol
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) {F φ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ)
    (hR_diff1 : ∀ x ∈ Set.Ioo P.l₁ P.l₂, DifferentiableAt ℝ (fun ξ ↦ R ξ p) x)
    (hR_diff2 : ∀ x ∈ Set.Ioo P.l₁ P.l₂,
      DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ R ζ p) ξ) x)
    (hR_ode : IsLaplaceReactionDiffusionODE P.a P.b p F φ P.l₁ P.l₂ (fun x ↦ R x p)) :
    IsLaplaceReactionDiffusionODE P.a P.b p F φ P.l₁ P.l₂
      (fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p) := by
  intro x hx
  let H : ℝ → ℝ := fun ξ ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 ξ p
  have hH_diff1 : ∀ ξ : ℝ, DifferentiableAt ℝ H ξ := fun ξ ↦
    (hasDerivAt_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2 ξ).differentiableAt
  have hH_diff2 : DifferentiableAt ℝ (deriv H) x :=
    (hasDerivAt_deriv_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2 x).differentiableAt
  have hsplit : (fun ξ ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 ξ p) =
      fun ξ ↦ H ξ + R ξ p := by ext ξ; simp [H, laplaceOperationalSol_def]
  have hev : deriv (fun ζ ↦ H ζ + R ζ p) =ᶠ[𝓝 x]
      fun ξ ↦ deriv H ξ + deriv (fun ζ ↦ R ζ p) ξ :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
      deriv_fun_add (hH_diff1 ξ) (hR_diff1 ξ hξ)
  rw [hsplit, hev.deriv_eq, deriv_fun_add hH_diff2 (hR_diff2 x hx)]
  have hH_ode := isLaplaceReactionDiffusionODE_laplaceOperationalSol_homog
    P hp U_l1 U_l2 Ux_l1 Ux_l2 x hx
  have hR_ode_x := hR_ode x hx
  dsimp [H] at hH_ode ⊢; linarith

/-!
### Section 3: Boundary Compatibility (Eqs. 28--29) and $4 \times 4$ System Matrix
$\mathcal{S}$ (Eq. 30)
-/

/-- Multiplicative addition formula for the exponential kernel $\chi$:
$\chi(a, b, d_1 + d_2, p) = \chi(a, b, d_1, p)\,\chi(a, b, d_2, p)$. -/
theorem chi_add (a b d₁ d₂ p : ℝ) :
    chi a b (d₁ + d₂) p = chi a b d₁ p * chi a b d₂ p := by
  rw [chi_def, chi_def, chi_def, ← Real.exp_add]; congr 1; ring

/-- Doubling identity for the exponential kernel $\chi$:
$\chi(a, b, 2 d, p) = \chi(a, b, d, p)^2$. -/
theorem chi_two_mul (a b d p : ℝ) :
    chi a b (2 * d) p = chi a b d p * chi a b d p := by
  rw [two_mul, chi_add]

/-- Full $4 \times 4$ Laplace-domain boundary system matrix $\mathcal{S}(p)$ (eq. 30). -/
def systemMatrix (P : ReactionDiffusionParams) (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![P.α₁, P.β₁, 0, 0],
    ![0, 0, P.α₂, P.β₂],
    ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)),
      -chi P.a P.b (P.l₂ - P.l₁) p / 2,
      -(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))],
    ![-chi P.a P.b (P.l₂ - P.l₁) p / 2,
      (P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p)),
      1 / 2, -P.a / (2 * Real.sqrt (P.b + p))] ]

theorem systemMatrix_def (P : ReactionDiffusionParams) (p : ℝ) :
    systemMatrix P p =
      ![![P.α₁, P.β₁, 0, 0],
        ![0, 0, P.α₂, P.β₂],
        ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)),
          -chi P.a P.b (P.l₂ - P.l₁) p / 2,
          -(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))],
        ![-chi P.a P.b (P.l₂ - P.l₁) p / 2,
          (P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p)),
          1 / 2, -P.a / (2 * Real.sqrt (P.b + p))] ] := rfl

@[simp]
theorem systemMatrix_apply (P : ReactionDiffusionParams) (p : ℝ) (i j : Fin 4) :
    systemMatrix P p i j =
      (![![P.α₁, P.β₁, 0, 0],
        ![0, 0, P.α₂, P.β₂],
        ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)),
          -chi P.a P.b (P.l₂ - P.l₁) p / 2,
          -(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))],
        ![-chi P.a P.b (P.l₂ - P.l₁) p / 2,
          (P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p)),
          1 / 2, -P.a / (2 * Real.sqrt (P.b + p))] ] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

@[simp]
theorem systemMatrix_mulVec (P : ReactionDiffusionParams) (p : ℝ) (x : Fin 4 → ℝ) :
    Matrix.mulVec (systemMatrix P p) x =
      ![P.α₁ * x 0 + P.β₁ * x 1,
        P.α₂ * x 2 + P.β₂ * x 3,
        (1 / 2 : ℝ) * x 0 + (P.a / (2 * Real.sqrt (P.b + p))) * x 1 -
          (chi P.a P.b (P.l₂ - P.l₁) p / 2) * x 2 -
          ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * x 3,
        -(chi P.a P.b (P.l₂ - P.l₁) p / 2) * x 0 +
          ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * x 1 +
          (1 / 2 : ℝ) * x 2 - (P.a / (2 * Real.sqrt (P.b + p))) * x 3] := by
  ext i
  rw [systemMatrix_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Left boundary compatibility equation at $x = l_1$ (eq. 28). -/
theorem boundaryCompat_left_iff (P : ReactionDiffusionParams) (p : ℝ)
    (R : ℝ → ℝ → ℝ) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₁ p = U_l1 p ↔
      (1 / 2 : ℝ) * U_l1 p + (P.a / (2 * Real.sqrt (P.b + p))) * Ux_l1 p -
        (chi P.a P.b (P.l₂ - P.l₁) p / 2) * U_l2 p -
        ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * Ux_l2 p =
        R P.l₁ p := by
  rw [laplaceOperationalSol_at_l1]
  constructor <;> intro h <;> (ring_nf at h ⊢; linarith)

/-- Right boundary compatibility equation at $x = l_2$ (eq. 29). -/
theorem boundaryCompat_right_iff (P : ReactionDiffusionParams) (p : ℝ)
    (R : ℝ → ℝ → ℝ) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₂ p = U_l2 p ↔
      -(chi P.a P.b (P.l₂ - P.l₁) p / 2) * U_l1 p +
        ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * Ux_l1 p +
        (1 / 2 : ℝ) * U_l2 p - (P.a / (2 * Real.sqrt (P.b + p))) * Ux_l2 p =
        R P.l₂ p := by
  rw [laplaceOperationalSol_at_l2]
  constructor <;> intro h <;> (ring_nf at h ⊢; linarith)

/-- Exact action of `systemMatrix P p` on `![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p]` expressed via the
boundary Robin forms and the boundary defects of `laplaceOperationalSol` at `P.l₁` and
`P.l₂`. -/
theorem mulVec_systemMatrix_operationalSol (P : ReactionDiffusionParams) (p : ℝ)
    (R : ℝ → ℝ → ℝ) (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] =
      ![P.α₁ * U_l1 p + P.β₁ * Ux_l1 p,
        P.α₂ * U_l2 p + P.β₂ * Ux_l2 p,
        R P.l₁ p + (U_l1 p - laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₁ p),
        R P.l₂ p + (U_l2 p - laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₂ p)] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Exact one-sided right derivative of `laplaceOperationalSol` at `x = P.l₁`. -/
theorem derivWithin_laplaceOperationalSol_l1
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) {R : ℝ → ℝ → ℝ} {Rx_l1 : ℝ}
    (hR1 : HasDerivWithinAt (fun x ↦ R x p) Rx_l1 (Set.Ici P.l₁) P.l₁)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    derivWithin (fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p)
        (Set.Ici P.l₁) P.l₁ =
      Ux_l1 p - (Real.sqrt (P.b + p) / P.a) *
        (Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 2) + Rx_l1 := by
  have hsum := (hasDerivAt_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2
    P.l₁).hasDerivWithinAt.fun_add hR1
  have hfn : (fun x ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 x p + R x p) =
      fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p :=
    funext fun x ↦ by simp [laplaceOperationalSol_def]
  rw [hfn] at hsum
  have hrow2 : Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 2 =
      (1 / 2 : ℝ) * U_l1 p + (P.a / (2 * Real.sqrt (P.b + p))) * Ux_l1 p -
        (chi P.a P.b (P.l₂ - P.l₁) p / 2) * U_l2 p -
        ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * Ux_l2 p := by
    rw [systemMatrix_mulVec]; rfl
  rw [hsum.derivWithin (uniqueDiffWithinAt_Ici P.l₁), sub_self, chi_zero_eta, mul_one, hrow2]
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr (hP.b_add_pos hp)).ne'
  field_simp [hs_ne, hP.a_ne_zero]; ring

/-- Exact one-sided left derivative of `laplaceOperationalSol` at `x = P.l₂`. -/
theorem derivWithin_laplaceOperationalSol_l2
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) {R : ℝ → ℝ → ℝ} {Rx_l2 : ℝ}
    (hR2 : HasDerivWithinAt (fun x ↦ R x p) Rx_l2 (Set.Iic P.l₂) P.l₂)
    (U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ) :
    derivWithin (fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p)
        (Set.Iic P.l₂) P.l₂ =
      Ux_l2 p + (Real.sqrt (P.b + p) / P.a) *
        (Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 3) + Rx_l2 := by
  have hsum := (hasDerivAt_laplaceOperationalSol_homog P hp U_l1 U_l2 Ux_l1 Ux_l2
    P.l₂).hasDerivWithinAt.fun_add hR2
  have hfn : (fun x ↦ laplaceOperationalSol P (fun _ _ ↦ 0) U_l1 U_l2 Ux_l1 Ux_l2 x p + R x p) =
      fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p :=
    funext fun x ↦ by simp [laplaceOperationalSol_def]
  rw [hfn] at hsum
  have hrow3 : Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 3 =
      -(chi P.a P.b (P.l₂ - P.l₁) p / 2) * U_l1 p +
        ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * Ux_l1 p +
        (1 / 2 : ℝ) * U_l2 p - (P.a / (2 * Real.sqrt (P.b + p))) * Ux_l2 p := by
    rw [systemMatrix_mulVec]; rfl
  rw [hsum.derivWithin (uniqueDiffWithinAt_Iic P.l₂), sub_self, chi_zero_eta, mul_one, hrow3]
  have hs_ne : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr (hP.b_add_pos hp)).ne'
  field_simp [hs_ne, hP.a_ne_zero]; ring

/-- Full $4 \times 4$ linear system equivalence linking the boundary Robin conditions
(eqs. 25--26) and boundary compatibility equations (eqs. 28--29) to
`Matrix.mulVec (systemMatrix P p)`. -/
theorem mulVec_systemMatrix_eq_iff (P : ReactionDiffusionParams) (p : ℝ)
    (R : ℝ → ℝ → ℝ) (U_l1 U_l2 Ux_l1 Ux_l2 G₁ G₂ : ℝ → ℝ) :
    Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] =
        ![G₁ p, G₂ p, R P.l₁ p, R P.l₂ p] ↔
      (P.α₁ * U_l1 p + P.β₁ * Ux_l1 p = G₁ p) ∧
        (P.α₂ * U_l2 p + P.β₂ * Ux_l2 p = G₂ p) ∧
        laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₁ p = U_l1 p ∧
        laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₂ p = U_l2 p := by
  rw [mulVec_systemMatrix_operationalSol P p R]
  constructor
  · intro h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1
    have h2 := congr_fun h 2; have h3 := congr_fun h 3
    dsimp at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    rw [h2, h3]; ext i; fin_cases i <;> simp [h0, h1]

/-- Boundary-value and one-sided derivative equivalence for `laplaceOperationalSol`: when
`R · p` satisfies the free-space boundary derivative relations
$R_x(l_1^+, p) = \frac{\sqrt{b+p}}{a} R(l_1, p)$ and
$R_x(l_2^-, p) = -\frac{\sqrt{b+p}}{a} R(l_2, p)$, solving the $4 \times 4$ system
`systemMatrix P p` is equivalent to `U := laplaceOperationalSol ...` satisfying the Robin
boundary conditions (eqs. 25--26) and reproducing the boundary values `(U_l1 p, U_l2 p)`. -/
theorem mulVec_systemMatrix_bvp_iff
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {p : ℝ} (hp : 0 < p) {R : ℝ → ℝ → ℝ}
    (hR1 : HasDerivWithinAt (fun x ↦ R x p)
      ((Real.sqrt (P.b + p) / P.a) * R P.l₁ p) (Set.Ici P.l₁) P.l₁)
    (hR2 : HasDerivWithinAt (fun x ↦ R x p)
      (-(Real.sqrt (P.b + p) / P.a) * R P.l₂ p) (Set.Iic P.l₂) P.l₂)
    (U_l1 U_l2 Ux_l1 Ux_l2 G₁ G₂ : ℝ → ℝ) :
    let U : ℝ → ℝ := fun x ↦ laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 x p
    Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] =
        ![G₁ p, G₂ p, R P.l₁ p, R P.l₂ p] ↔
      (P.α₁ * U P.l₁ + P.β₁ * derivWithin U (Set.Ici P.l₁) P.l₁ = G₁ p) ∧
        (P.α₂ * U P.l₂ + P.β₂ * derivWithin U (Set.Iic P.l₂) P.l₂ = G₂ p) ∧
        U P.l₁ = U_l1 p ∧ U P.l₂ = U_l2 p := by
  intro U
  have hd1 := derivWithin_laplaceOperationalSol_l1 P hp hR1 U_l1 U_l2 Ux_l1 Ux_l2
  have hd2 := derivWithin_laplaceOperationalSol_l2 P hp hR2 U_l1 U_l2 Ux_l1 Ux_l2
  have hux_of : U P.l₁ = U_l1 p → U P.l₂ = U_l2 p →
      derivWithin U (Set.Ici P.l₁) P.l₁ = Ux_l1 p ∧
        derivWithin U (Set.Iic P.l₂) P.l₂ = Ux_l2 p := fun h2 h3 ↦ by
    have h2' : laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₁ p = U_l1 p := h2
    have h3' : laplaceOperationalSol P R U_l1 U_l2 Ux_l1 Ux_l2 P.l₂ p = U_l2 p := h3
    have hs2 : Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 2 =
        R P.l₁ p := by rw [mulVec_systemMatrix_operationalSol P p R, h2']; simp
    have hs3 : Matrix.mulVec (systemMatrix P p) ![U_l1 p, Ux_l1 p, U_l2 p, Ux_l2 p] 3 =
        R P.l₂ p := by rw [mulVec_systemMatrix_operationalSol P p R, h3']; simp
    exact ⟨by change derivWithin U (Set.Ici P.l₁) P.l₁ = _ at hd1; rw [hd1, hs2]; ring,
      by change derivWithin U (Set.Iic P.l₂) P.l₂ = _ at hd2; rw [hd2, hs3]; ring⟩
  rw [mulVec_systemMatrix_eq_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨hux1, hux2⟩ := hux_of h2 h3
    exact ⟨by rw [show U P.l₁ = U_l1 p from h2, hux1]; exact h0,
      by rw [show U P.l₂ = U_l2 p from h3, hux2]; exact h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨hux1, hux2⟩ := hux_of h2 h3
    rw [show U P.l₁ = U_l1 p from h2, hux1] at h0
    rw [show U P.l₂ = U_l2 p from h3, hux2] at h1
    exact ⟨h0, h1, h2, h3⟩

/-- Self-consistency of `systemMatrix P p` for any function $U$ satisfying the operational
representation (eq. 27) at the boundary endpoints $l_1, l_2$ with its own boundary traces and
one-sided derivatives. -/
theorem mulVec_systemMatrix_self_eq_iff (P : ReactionDiffusionParams) (p : ℝ)
    (R : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (G₁ G₂ : ℝ)
    (hrep1 : U P.l₁ = laplaceOperationalSol P R (fun _ ↦ U P.l₁) (fun _ ↦ U P.l₂)
      (fun _ ↦ derivWithin U (Set.Ici P.l₁) P.l₁)
      (fun _ ↦ derivWithin U (Set.Iic P.l₂) P.l₂) P.l₁ p)
    (hrep2 : U P.l₂ = laplaceOperationalSol P R (fun _ ↦ U P.l₁) (fun _ ↦ U P.l₂)
      (fun _ ↦ derivWithin U (Set.Ici P.l₁) P.l₁)
      (fun _ ↦ derivWithin U (Set.Iic P.l₂) P.l₂) P.l₂ p) :
    Matrix.mulVec (systemMatrix P p)
        ![U P.l₁, derivWithin U (Set.Ici P.l₁) P.l₁, U P.l₂, derivWithin U (Set.Iic P.l₂) P.l₂] =
        ![G₁, G₂, R P.l₁ p, R P.l₂ p] ↔
      (P.α₁ * U P.l₁ + P.β₁ * derivWithin U (Set.Ici P.l₁) P.l₁ = G₁) ∧
        (P.α₂ * U P.l₂ + P.β₂ * derivWithin U (Set.Iic P.l₂) P.l₂ = G₂) := by
  rw [mulVec_systemMatrix_eq_iff P p R (fun _ ↦ U P.l₁) (fun _ ↦ U P.l₂)
    (fun _ ↦ derivWithin U (Set.Ici P.l₁) P.l₁)
    (fun _ ↦ derivWithin U (Set.Iic P.l₂) P.l₂) (fun _ ↦ G₁) (fun _ ↦ G₂)]
  simp [hrep1.symm, hrep2.symm]

end Papers.arxiv_2305_12911
