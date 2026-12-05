module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.StationaryAndMGF
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mirror Symmetry and Derivation of the Backward Equation

Formalization of Section 3 (mirror symmetry `x_T ↔ -x_T`, `α_+ ↔ α_-`, survival probability
`eq:def_surv`, first passage time density `eq:def_FPTdist`, backward equation `eq:FPT-dist`, and
Laplace-domain equation `eq:GMF`) and Appendix A (, Chapman–Kolmogorov
differentiation, Dirac-delta limit `eq:backward-adim`, and reduction to the time-homogeneous
backward equation) of García-Valladares et al. (`arXiv:2305.14245v2`).

## Main declarations

- `dimensionlessRate_neg_symm`, `mgfMinusSpatial`, `mgfMinusSpatial_zero`,
  `mgfMinusSpatial_neg_one`, `tendsto_deriv_mgfMinusSpatial_atTop`, `mgfMinusSpatial_ode_pos`,
  `mgfMinusSpatial_ode_neg`: mirror symmetry and backward ODE for $\phi_-(s \mid x_0)$.
- `chapmanKolmogorov_diff_identity`, `chapmanKolmogorov_diff_identity_witness`:
  Chapman–Kolmogorov integration-by-parts identity with resetting flux jump at $x' = 0$ and a
  non-zero witness.
- `backwardEquation_of_dirac_limit`, `backwardEquation_of_dirac_limit_witness`:
  pointwise backward equation (`eq:backward-adim`) via approximate-identity limit $t' \to t_0^+$
  with a non-zero exponential-kernel witness.
- `survivalProb`, `fptDensity`, `fptMGF`, `homogeneous_backward_eq`, `survivalProb_backward_eq`,
  `fptDensity_backward_eq_of_survival`, `intervalIntegral_fptDensity_eq`,
  `tendsto_integral_fptDensity_one`, `fptMGF_backward_eq`, `backwardEquation_homogeneous_fpt`:
  time-homogeneity reduction, propagation to $S$ and $f$, normalization, and Laplace transform.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 3 (lines
  225–280, `eq:def_surv`–`eq:GMF`) and Appendix A (`ap:backward`, lines 473–502,
  `eq:backward-adim`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Filter MeasureTheory Set Topology

/-! ### Section 3: Mirror Symmetry for Left-Target MGF $\phi_-(s \mid x_0)$ -/

/-- Mirror symmetry of the dimensionless piecewise resetting rate:
$\alpha(-x; \alpha_-, \alpha_+) = \alpha(x; \alpha_+, \alpha_-)$. -/
theorem dimensionlessRate_neg_symm (αPlus αMinus x : ℝ) :
    dimensionlessRate αMinus αPlus (-x) = dimensionlessRate αPlus αMinus x := by
  rw [dimensionlessRate_def, dimensionlessRate_def, neg_neg, add_comm]

/-- Spatial moment generating function $\phi_-(s \mid x_0)$ for $x_T = -1$, defined by mirror
symmetry $\phi_-(s \mid x_0; \alpha_+, \alpha_-) = \phi_+(s \mid -x_0; \alpha_-, \alpha_+)$. -/
def mgfMinusSpatial (αPlus αMinus s x₀ : ℝ) : ℝ :=
  mgfPlusSpatial αMinus αPlus s (-x₀)

theorem mgfMinusSpatial_def (αPlus αMinus s x₀ : ℝ) :
    mgfMinusSpatial αPlus αMinus s x₀ = mgfPlusSpatial αMinus αPlus s (-x₀) := by rfl

@[simp]
theorem mgfMinusSpatial_apply (αPlus αMinus s x₀ : ℝ) :
    mgfMinusSpatial αPlus αMinus s x₀ = mgfPlusSpatial αMinus αPlus s (-x₀) := by rfl

/-- At the resetting origin $x_0 = 0$, $\phi_-(s \mid 0)$ agrees with `mgfMinusOrigin`. -/
theorem mgfMinusSpatial_zero (αPlus αMinus s : ℝ) :
    mgfMinusSpatial αPlus αMinus s 0 = mgfMinusOrigin αPlus αMinus s := by
  rw [mgfMinusSpatial_apply, neg_zero, mgfPlusSpatial_zero, mgfMinusOrigin_apply]

/-- Absorbing boundary condition at the left target $x_0 = -1$: $\phi_-(s \mid -1) = 1$. -/
theorem mgfMinusSpatial_neg_one {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s)
    (hdenom :
      let lp := Real.sqrt (s + αMinus ^ 2)
      let lm := Real.sqrt (s + αPlus ^ 2)
      lm * (αMinus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp ≠ 0) :
    mgfMinusSpatial αPlus αMinus s (-1) = 1 := by
  have hs' : -min (αMinus ^ 2) (αPlus ^ 2) < s := by simpa [min_comm] using hs
  simpa [mgfMinusSpatial_apply] using
    mgfPlusSpatial_one (αPlus := αMinus) (αMinus := αPlus) hs' hdenom

/-- Global continuity of the left-target spatial moment generating function $\phi_-(s \mid x_0)$. -/
theorem continuous_mgfMinusSpatial (αPlus αMinus s : ℝ) :
    Continuous (mgfMinusSpatial αPlus αMinus s) :=
  (continuous_mgfPlusSpatial αMinus αPlus s).comp continuous_neg

/-- Global differentiability of $\phi_-(s \mid x_0)$ on $\mathbb{R}$. -/
theorem differentiable_mgfMinusSpatial {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    Differentiable ℝ (mgfMinusSpatial αPlus αMinus s) := by
  have hs' : -min (αMinus ^ 2) (αPlus ^ 2) < s := by simpa [min_comm] using hs
  exact (differentiable_mgfPlusSpatial hs').comp differentiable_neg

/-- Reflecting boundary condition at $+\infty$ (`eq:bc-FPT` for $x_T = -1$):
$\lim_{x_0 \to +\infty} \partial_{x_0} \phi_-(s \mid x_0) = 0$. -/
theorem tendsto_deriv_mgfMinusSpatial_atTop {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    Tendsto (deriv (mgfMinusSpatial αPlus αMinus s)) atTop (𝓝 0) := by
  have hs' : -min (αMinus ^ 2) (αPlus ^ 2) < s := by simpa [min_comm] using hs
  have hd : deriv (mgfMinusSpatial αPlus αMinus s) =
      fun x ↦ -deriv (mgfPlusSpatial αMinus αPlus s) (-x) := funext fun x ↦ by
    change deriv (fun y ↦ mgfPlusSpatial αMinus αPlus s (-y)) x = _
    rw [deriv_comp_neg]
  rw [hd]
  have h := ((tendsto_deriv_mgfPlusSpatial_atBot hs').comp tendsto_neg_atTop_atBot).neg
  rwa [neg_zero] at h

private lemma deriv_deriv_mgfMinusSpatial_eq (αPlus αMinus s x₀ : ℝ) :
    deriv (deriv (mgfMinusSpatial αPlus αMinus s)) x₀ =
      deriv (deriv (mgfPlusSpatial αMinus αPlus s)) (-x₀) := by
  have hd : deriv (mgfMinusSpatial αPlus αMinus s) =
      fun y ↦ -deriv (mgfPlusSpatial αMinus αPlus s) (-y) := funext fun y ↦ by
    change deriv (fun z ↦ mgfPlusSpatial αMinus αPlus s (-z)) y = _
    rw [deriv_comp_neg]
  rw [hd, show (fun y ↦ -deriv (mgfPlusSpatial αMinus αPlus s) (-y)) =
      -(fun y ↦ deriv (mgfPlusSpatial αMinus αPlus s) (-y)) from rfl,
    deriv.neg, deriv_comp_neg, neg_neg]

/-- Backward Laplace differential equation (`eq:GMF` for $\phi_-$) on $(0, \infty)$. -/
theorem mgfMinusSpatial_ode_pos {αPlus αMinus s x₀ : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) (hx₀ : 0 < x₀) :
    s * mgfMinusSpatial αPlus αMinus s x₀ =
      deriv (deriv (mgfMinusSpatial αPlus αMinus s)) x₀ -
        (dimensionlessRate αPlus αMinus x₀) ^ 2 *
          (mgfMinusSpatial αPlus αMinus s x₀ - mgfMinusSpatial αPlus αMinus s 0) := by
  have hs' : -min (αMinus ^ 2) (αPlus ^ 2) < s := by simpa [min_comm] using hs
  rw [deriv_deriv_mgfMinusSpatial_eq, ← dimensionlessRate_neg_symm αPlus αMinus x₀,
    mgfMinusSpatial_apply, mgfMinusSpatial_apply, neg_zero]
  exact mgfPlusSpatial_ode_neg hs' (neg_lt_zero.mpr hx₀)

/-- Backward Laplace differential equation (`eq:GMF` for $\phi_-$) on $(-\infty, 0)$. -/
theorem mgfMinusSpatial_ode_neg {αPlus αMinus s x₀ : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) (hx₀ : x₀ < 0) :
    s * mgfMinusSpatial αPlus αMinus s x₀ =
      deriv (deriv (mgfMinusSpatial αPlus αMinus s)) x₀ -
        (dimensionlessRate αPlus αMinus x₀) ^ 2 *
          (mgfMinusSpatial αPlus αMinus s x₀ - mgfMinusSpatial αPlus αMinus s 0) := by
  have hs' : -min (αMinus ^ 2) (αPlus ^ 2) < s := by simpa [min_comm] using hs
  rw [deriv_deriv_mgfMinusSpatial_eq, ← dimensionlessRate_neg_symm αPlus αMinus x₀,
    mgfMinusSpatial_apply, mgfMinusSpatial_apply, neg_zero]
  exact mgfPlusSpatial_ode_pos hs' (neg_pos.mpr hx₀)

/-! ### Appendix A (`ap:backward`): Chapman–Kolmogorov to Backward Equation -/

/-- Integration-by-parts identity (`ap:backward`, lines 484–493) converting the differentiated
Chapman–Kolmogorov equation with forward dynamics `eq:forward-adim` and resetting flux jump at
$x' = 0$ into the integrated backward equation residual against $v$. -/
theorem chapmanKolmogorov_diff_identity
    {αPlus αMinus : ℝ} {u u' u'' u_t v v' v'' v_t : ℝ → ℝ}
    {v'_left0 v'_right0 v'_one : ℝ}
    (hu_cont1 : ContinuousWithinAt u (Iic 1) 1)
    (hu_deriv : ∀ x ∈ Iio 1, HasDerivAt u (u' x) x)
    (hu_one : u 1 = 0)
    (hu'_cont : Continuous u')
    (hu'_deriv_neg : ∀ x ∈ Iio 0, HasDerivAt u' (u'' x) x)
    (hu'_deriv_pos : ∀ x ∈ Ioo 0 1, HasDerivAt u' (u'' x) x)
    (hv_cont : ContinuousOn v (Iic 1))
    (hv_one : v 1 = 0)
    (hv_deriv_neg : ∀ x ∈ Iio 0, HasDerivAt v (v' x) x)
    (hv_deriv_pos : ∀ x ∈ Ioo 0 1, HasDerivAt v (v' x) x)
    (hv'_deriv_neg : ∀ x ∈ Iio 0, HasDerivAt v' (v'' x) x)
    (hv'_deriv_pos : ∀ x ∈ Ioo 0 1, HasDerivAt v' (v'' x) x)
    (hv'_left0 : Tendsto v' (𝓝[<] 0) (𝓝 v'_left0))
    (hv'_right0 : Tendsto v' (𝓝[>] 0) (𝓝 v'_right0))
    (hv'_one : Tendsto v' (𝓝[<] 1) (𝓝 v'_one))
    (hv_jump :
      v'_right0 - v'_left0 = -(∫ y in Iic 1, dimensionlessRate αPlus αMinus y ^ 2 * v y))
    (hbot : Tendsto (fun x ↦ u x * v' x - u' x * v x) atBot (𝓝 0))
    (hv_eq : ∀ x ∈ Iio 0 ∪ Ioo 0 1, v_t x = v'' x - dimensionlessRate αPlus αMinus x ^ 2 * v x)
    (hck : ∫ x' in Iic 1, (u_t x' * v x' + u x' * v_t x') = 0)
    (hint_utv : IntegrableOn (fun x ↦ u_t x * v x) (Iic 1))
    (hint_uv'' : IntegrableOn (fun x ↦ u x * v'' x) (Iic 1))
    (hint_u''v : IntegrableOn (fun x ↦ u'' x * v x) (Iic 1))
    (hint_auv : IntegrableOn (fun x ↦ dimensionlessRate αPlus αMinus x ^ 2 * u x * v x) (Iic 1))
    (hint_av : IntegrableOn (fun x ↦ dimensionlessRate αPlus αMinus x ^ 2 * v x) (Iic 1)) :
    ∫ x' in Iic 1,
      (u_t x' + u'' x' - dimensionlessRate αPlus αMinus x' ^ 2 * u x' +
        dimensionlessRate αPlus αMinus x' ^ 2 * u 0) * v x' = 0 := by
  let F : ℝ → ℝ := fun x ↦ u x * v' x - u' x * v x
  let dF : ℝ → ℝ := fun x ↦ u x * v'' x - u'' x * v x
  have hint_dF : IntegrableOn dF (Iic 1) := hint_uv''.sub hint_u''v
  have hu0 : ContinuousAt u 0 := (hu_deriv 0 (mem_Iio.mpr zero_lt_one)).continuousAt
  have hv0 : ContinuousWithinAt v (Iic 1) 0 := hv_cont 0 (mem_Iic.mpr zero_le_one)
  have hv1 : ContinuousWithinAt v (Iic 1) 1 := hv_cont 1 (mem_Iic.mpr le_rfl)
  have hdF_neg : ∀ x ∈ Iio 0, HasDerivAt F (dF x) x := fun x hx ↦
    (((hu_deriv x (lt_trans hx zero_lt_one)).mul (hv'_deriv_neg x hx)).sub
      ((hu'_deriv_neg x hx).mul (hv_deriv_neg x hx))).congr_deriv (by dsimp only [dF]; ring)
  have hdF_pos : ∀ x ∈ Ioo 0 1, HasDerivAt F (dF x) x := fun x hx ↦
    (((hu_deriv x hx.2).mul (hv'_deriv_pos x hx)).sub
      ((hu'_deriv_pos x hx).mul (hv_deriv_pos x hx))).congr_deriv (by dsimp only [dF]; ring)
  have hleft_int : ∫ x in Iic 0, dF x = u 0 * v'_left0 - u' 0 * v 0 := by
    let FL : ℝ → ℝ := fun x ↦ if x < 0 then F x else u 0 * v'_left0 - u' 0 * v 0
    have hFL_lim : Tendsto FL (𝓝[<] 0) (𝓝 (FL 0)) := by
      have hv0_lt : Tendsto v (𝓝[<] 0) (𝓝 (v 0)) :=
        hv0.tendsto.mono_left (nhdsWithin_mono _ fun _ hx ↦ le_trans (le_of_lt hx) zero_le_one)
      have hF_lim : Tendsto F (𝓝[<] 0) (𝓝 (u 0 * v'_left0 - u' 0 * v 0)) :=
        ((hu0.tendsto.mono_left nhdsWithin_le_nhds).mul hv'_left0).sub
          ((hu'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hv0_lt)
      have h0 : FL 0 = u 0 * v'_left0 - u' 0 * v 0 := by simp [FL]
      rw [h0]
      exact hF_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; simp [FL,
        mem_Iio.mp hx])
    have hFL_cont : ContinuousWithinAt FL (Iic 0) 0 := by
      have hsplit : Iic (0 : ℝ) = Iio 0 ∪ {0} := by ext x; simp [mem_Iic, le_iff_lt_or_eq]
      rw [ContinuousWithinAt, hsplit, nhdsWithin_union, nhdsWithin_singleton]
      exact hFL_lim.sup (tendsto_pure_nhds FL 0)
    have hFL_deriv : ∀ x ∈ Iio 0, HasDerivAt FL (dF x) x := fun x hx ↦
      (hdF_neg x hx).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hx] with y hy; simp [FL, F, mem_Iio.mp hy])
    have hFL_bot : Tendsto FL atBot (𝓝 0) := hbot.congr'
      (by filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx; simp [FL, F, mem_Iio.mp hx])
    simpa [FL] using integral_Iic_of_hasDerivAt_of_tendsto hFL_cont hFL_deriv
      (hint_dF.mono_set (Iic_subset_Iic.mpr zero_le_one)) hFL_bot
  have hright_int : ∫ x in Ioc 0 1, dF x = -(u 0 * v'_right0 - u' 0 * v 0) := by
    have hv0_gt : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
      hv0.tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact mem_Iic.mpr hx.2.le))
    have hF_right : Tendsto F (𝓝[>] 0) (𝓝 (u 0 * v'_right0 - u' 0 * v 0)) :=
      ((hu0.tendsto.mono_left nhdsWithin_le_nhds).mul hv'_right0).sub
        ((hu'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hv0_gt)
    have hF_one : Tendsto F (𝓝[<] 1) (𝓝 0) := by
      rw [show (0 : ℝ) = u 1 * v'_one - u' 1 * v 1 by simp [hu_one, hv_one]]
      exact ((hu_cont1.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)).mul hv'_one).sub
        ((hu'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hv1.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)))
    have hint_01 : IntervalIntegrable dF volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint_dF.mono_set Ioc_subset_Iic_self)
    have hI01 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hdF_pos
      hint_01 hF_right hF_one
    rw [intervalIntegral.integral_of_le zero_le_one] at hI01; simpa using hI01
  have hdF_tot :
      ∫ x in Iic 1, dF x = ∫ x in Iic 1, dimensionlessRate αPlus αMinus x ^ 2 * u 0 * v x := by
    have hsub : ∫ x in Iic 1, dF x = (∫ x in Iic 0, dF x) + (∫ x in Ioc 0 1, dF x) := by
      rw [← Iic_union_Ioc_eq_Iic zero_le_one]
      exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint_dF.mono_set (Iic_subset_Iic.mpr zero_le_one)) (hint_dF.mono_set Ioc_subset_Iic_self)
    rw [hsub, hleft_int, hright_int,
      show (u 0 * v'_left0 - u' 0 * v 0) + -(u 0 * v'_right0 - u' 0 * v 0) =
        -(u 0 * (v'_right0 - v'_left0)) by ring,
      hv_jump, mul_neg, neg_neg, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
  have hvt_ae : ∀ᵐ x ∂(volume.restrict (Iic (1 : ℝ))),
      u x * v_t x = u x * v'' x - dimensionlessRate αPlus αMinus x ^ 2 * u x * v x := by
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite {(0 : ℝ), 1}).measure_zero volume)] with
      x hx hx1
    have hmem : x ∈ Iio 0 ∪ Ioo 0 1 := by
      rcases lt_or_gt_of_ne (fun h ↦ hx (Or.inl h)) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, lt_of_le_of_ne (mem_Iic.mp hx1) (fun h ↦ hx (Or.inr h))⟩
    rw [hv_eq x hmem]; ring
  have hint_uvt : IntegrableOn (fun x ↦ u x * v_t x) (Iic 1) :=
    IntegrableOn.congr_fun_ae (hint_uv''.sub hint_auv) (hvt_ae.mono fun _ h ↦ h.symm)
  have hint_au0v :
      IntegrableOn (fun x ↦ dimensionlessRate αPlus αMinus x ^ 2 * u 0 * v x) (Iic 1) :=
    IntegrableOn.congr_fun (hint_av.const_mul (u 0)) (fun x _ ↦ by ring) measurableSet_Iic
  have h1 := integral_add hint_utv hint_uvt
  have h2 := integral_congr_ae (hvt_ae.mono fun x hx ↦
    show (u_t x * v x + u x * v_t x) = u_t x * v x +
      (u x * v'' x - dimensionlessRate αPlus αMinus x ^ 2 * u x * v x) by rw [hx])
  have h3 := integral_sub hint_uv'' hint_auv
  have h4 := integral_add hint_utv (hint_uv''.sub hint_auv)
  have hdF_sub := integral_sub hint_uv'' hint_u''v
  have h5 := integral_add hint_utv ((hint_u''v.sub hint_auv).add hint_au0v)
  have h6 := integral_add (hint_u''v.sub hint_auv) hint_au0v
  have h7 := integral_sub hint_u''v hint_auv
  have hgoal_eq :
      ∫ x' in Iic 1,
        (u_t x' + u'' x' - dimensionlessRate αPlus αMinus x' ^ 2 * u x' +
          dimensionlessRate αPlus αMinus x' ^ 2 * u 0) * v x' =
      ∫ x' in Iic 1, (u_t x' * v x' +
        ((u'' x' * v x' - dimensionlessRate αPlus αMinus x' ^ 2 * u x' * v x') +
          dimensionlessRate αPlus αMinus x' ^ 2 * u 0 * v x')) :=
    setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h3 h4 hdF_sub h5 h6 h7
  change ∫ x' in Iic 1, dF x' = _ at hdF_sub
  linarith [hck, hdF_tot, h1, h2, h3, h4, hdF_sub, h5, h6, h7, hgoal_eq]

private lemma hasDerivAt_witnessU (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.exp y) (-x * Real.exp x) x := by
  refine (((hasDerivAt_id x).const_sub 1).mul (Real.hasDerivAt_exp x)).congr_deriv ?_
  simp only [id_eq]; ring

private lemma hasDerivAt_witnessU' (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -y * Real.exp y) (-(1 + x) * Real.exp x) x := by
  refine (((hasDerivAt_id x).neg).mul (Real.hasDerivAt_exp x)).congr_deriv ?_
  dsimp only [Pi.neg_apply, id_eq]; ring

private lemma integrableOn_exp_Iic (a : ℝ) : IntegrableOn Real.exp (Iic a) :=
  IntegrableOn.congr_fun (integrableOn_exp_mul_Iic zero_lt_one a)
    (fun x _ ↦ by rw [one_mul]) measurableSet_Iic

private lemma integrableOn_mul_exp2_Iic0 :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (2 * x)) (Iic (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Iic zero_lt_one 0).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hbound : -x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (mem_Iic.mp hx),
    abs_of_pos (Real.exp_pos _), one_mul]
  calc -x * Real.exp (2 * x)
      ≤ Real.exp (-x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = Real.exp x := by rw [← Real.exp_add, show -x + 2 * x = x by ring]

private lemma integrableOn_witness_piecewise (f g : ℝ → ℝ) (a b c : ℝ)
    (hae : ∀ᵐ x ∂(volume.restrict (Iic (0 : ℝ))),
      f x = a * Real.exp (2 * x) + b * (x * Real.exp (2 * x)) + c * Real.exp x)
    (heq : EqOn f g (Ioc 0 1)) (hg : Continuous g) : IntegrableOn f (Iic 1) := by
  rw [← Iic_union_Ioc_eq_Iic zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h0 : IntegrableOn
        (fun x ↦ a * Real.exp (2 * x) + b * (x * Real.exp (2 * x)) + c * Real.exp x) (Iic 0) :=
      (((integrableOn_exp_mul_Iic zero_lt_two 0).const_mul a).add
        (integrableOn_mul_exp2_Iic0.const_mul b)).add
        ((integrableOn_exp_Iic 0).const_mul c)
    exact IntegrableOn.congr_fun_ae h0 (hae.mono fun _ h ↦ h.symm)
  · exact IntegrableOn.congr_fun (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun x hx ↦ (heq hx).symm) measurableSet_Ioc

private lemma integral_exp_Iic0 : ∫ x in Iic (0 : ℝ), Real.exp x = 1 := by
  simpa [Real.exp_zero] using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ Real.hasDerivAt_exp x) (integrableOn_exp_Iic 0) Real.tendsto_exp_atBot

private lemma integral_one_sub_sq_Ioc01 :
    ∫ x in Ioc (0 : ℝ) 1, (1 - x) ^ 2 = 1 / 3 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hanti : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -((1 - y) ^ 3 / 3)) ((1 - x) ^ 2) x := fun x _ ↦ by
    refine (((((hasDerivAt_id x).const_sub 1).pow 3).div_const 3).neg).congr_deriv ?_
    simp only [id_eq]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop : Continuous fun y : ℝ ↦ -((1 - y) ^ 3 / 3)).continuousOn hanti
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  norm_num at h; exact h

/-- Concrete non-zero witness verifying non-vacuity of `chapmanKolmogorov_diff_identity` with
$\alpha_+ = \alpha_- = 3/2$, $u(x) = (1 - x)e^x$, and strictly positive $v(x)$ on $(-\infty, 1)$. -/
theorem chapmanKolmogorov_diff_identity_witness :
    ∃ (αPlus αMinus : ℝ) (u u' u'' u_t v v' v'' v_t : ℝ → ℝ)
      (v'_left0 v'_right0 v'_one : ℝ),
      0 < αPlus ∧ 0 < αMinus ∧ (∀ x < 1, 0 < u x) ∧ (∀ x < 1, 0 < v x) ∧
      ContinuousWithinAt u (Iic 1) 1 ∧ (∀ x ∈ Iio 1, HasDerivAt u (u' x) x) ∧ u 1 = 0 ∧
      Continuous u' ∧ (∀ x ∈ Iio 0, HasDerivAt u' (u'' x) x) ∧
      (∀ x ∈ Ioo 0 1, HasDerivAt u' (u'' x) x) ∧
      ContinuousOn v (Iic 1) ∧ v 1 = 0 ∧
      (∀ x ∈ Iio 0, HasDerivAt v (v' x) x) ∧ (∀ x ∈ Ioo 0 1, HasDerivAt v (v' x) x) ∧
      (∀ x ∈ Iio 0, HasDerivAt v' (v'' x) x) ∧ (∀ x ∈ Ioo 0 1, HasDerivAt v' (v'' x) x) ∧
      Tendsto v' (𝓝[<] 0) (𝓝 v'_left0) ∧ Tendsto v' (𝓝[>] 0) (𝓝 v'_right0) ∧
      Tendsto v' (𝓝[<] 1) (𝓝 v'_one) ∧
      v'_right0 - v'_left0 = -(∫ y in Iic 1, dimensionlessRate αPlus αMinus y ^ 2 * v y) ∧
      Tendsto (fun x ↦ u x * v' x - u' x * v x) atBot (𝓝 0) ∧
      (∀ x ∈ Iio 0 ∪ Ioo 0 1, v_t x = v'' x - dimensionlessRate αPlus αMinus x ^ 2 * v x) ∧
      ∫ x' in Iic 1, (u_t x' * v x' + u x' * v_t x') = 0 ∧
      IntegrableOn (fun x ↦ u_t x * v x) (Iic 1) ∧
      IntegrableOn (fun x ↦ u x * v'' x) (Iic 1) ∧
      IntegrableOn (fun x ↦ u'' x * v x) (Iic 1) ∧
      IntegrableOn (fun x ↦ dimensionlessRate αPlus αMinus x ^ 2 * u x * v x) (Iic 1) ∧
      IntegrableOn (fun x ↦ dimensionlessRate αPlus αMinus x ^ 2 * v x) (Iic 1) := by
  let α : ℝ := 3 / 2
  let u : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp x
  let u' : ℝ → ℝ := fun x ↦ -x * Real.exp x
  let u'' : ℝ → ℝ := fun x ↦ -(1 + x) * Real.exp x
  let u_t : ℝ → ℝ := fun x ↦ -(u'' x - α ^ 2 * u x + α ^ 2 * u 0)
  let v : ℝ → ℝ := fun x ↦ if x ≤ 0 then Real.exp x else (1 - x) ^ 2
  let v' : ℝ → ℝ := fun x ↦ if x ≤ 0 then Real.exp x else -2 * (1 - x)
  let v'' : ℝ → ℝ := fun x ↦ if x ≤ 0 then Real.exp x else 2
  let v_t : ℝ → ℝ := fun x ↦ v'' x - dimensionlessRate α α x ^ 2 * v x
  have hnull0 : ∀ᵐ x : ℝ, x ≠ 0 :=
    compl_mem_ae_iff.mpr ((Set.finite_singleton (0 : ℝ)).measure_zero volume)
  have hexp2 : ∀ x : ℝ, Real.exp x * Real.exp x = Real.exp (2 * x) := fun x ↦ by
    rw [← Real.exp_add, two_mul]
  have hv_int_neg : ∀ᵐ y ∂(volume.restrict (Iic (0 : ℝ))),
      dimensionlessRate α α y ^ 2 * v y = α ^ 2 * Real.exp y := by
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hnull0] with y hy hy0
    have hlt : y < 0 := lt_of_le_of_ne (mem_Iic.mp hy0) hy
    rw [dimensionlessRate_of_neg hlt]; simp [v, hlt.le]
  refine ⟨α, α, u, u', u'', u_t, v, v', v'', v_t, 1, -2, 0, by norm_num [α], by norm_num [α],
    fun x hx ↦ mul_pos (sub_pos.mpr hx) (Real.exp_pos x),
    fun x hx ↦ by
      dsimp only [v]; split_ifs
      · exact Real.exp_pos x
      · exact sq_pos_of_pos (sub_pos.mpr hx),
    Continuous.continuousWithinAt (by fun_prop), fun x _ ↦ hasDerivAt_witnessU x,
    by simp [u], by dsimp only [u']; fun_prop,
    fun x _ ↦ hasDerivAt_witnessU' x, fun x _ ↦ hasDerivAt_witnessU' x, ?_, by norm_num [v],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Continuous.if (fun x hx ↦ ?_) (by fun_prop) (by fun_prop)).continuousOn
    change x ∈ frontier (Iic (0 : ℝ)) at hx; rw [frontier_Iic, mem_singleton_iff] at hx; simp [hx]
  · intro x hx
    exact ((Real.hasDerivAt_exp x).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with y hy; simp [v, hy.le])).congr_deriv
      (by simp [v', hx.le])
  · intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x := by
      refine (((hasDerivAt_id x).const_sub 1).pow 2).congr_deriv ?_; simp only [id_eq]; ring
    exact (hd.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx.1] with y hy; simp [v, not_le.mpr hy])).congr_deriv
      (by simp [v', not_le.mpr hx.1])
  · intro x hx
    exact ((Real.hasDerivAt_exp x).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with y hy; simp [v', hy.le])).congr_deriv
      (by simp [v'', hx.le])
  · intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * (1 - y)) 2 x :=
      (((hasDerivAt_id x).const_sub 1).const_mul (-2)).congr_deriv (by ring)
    exact (hd.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx.1] with y hy; simp [v', not_le.mpr hy])).congr_deriv
      (by simp [v'', not_le.mpr hx.1])
  · exact (Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy; simp [v', (mem_Iio.mp hy).le])
      |>.trans (by simp)
  · have hc : Continuous (fun y : ℝ ↦ -2 * (1 - y)) := by fun_prop
    exact ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          simp [v', not_le.mpr (mem_Ioi.mp hy)])).trans (by norm_num)
  · have hc : Continuous (fun y : ℝ ↦ -2 * (1 - y)) := by fun_prop
    exact ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
          simp [v', not_le.mpr hy.1])).trans (by norm_num)
  · have hIic0 := IntegrableOn.congr_fun_ae ((integrableOn_exp_Iic 0).const_mul (α ^ 2))
      (hv_int_neg.mono fun _ h ↦ h.symm)
    have heq1 : EqOn (fun y ↦ dimensionlessRate α α y ^ 2 * v y)
        (fun y ↦ α ^ 2 * (1 - y) ^ 2) (Ioc 0 1) := fun y hy ↦ by
      dsimp only; rw [dimensionlessRate_of_pos hy.1]; simp [v, not_le.mpr hy.1]
    have hIoc01 := IntegrableOn.congr_fun
      (((by fun_prop : Continuous fun y : ℝ ↦ α ^ 2 * (1 - y) ^ 2).integrableOn_Icc
        (μ := volume)).mono_set Ioc_subset_Icc_self)
      (fun y hy ↦ (heq1 hy).symm) measurableSet_Ioc
    have hsplit : ∫ y in Iic 1, dimensionlessRate α α y ^ 2 * v y =
        (∫ y in Iic 0, dimensionlessRate α α y ^ 2 * v y) +
          ∫ y in Ioc 0 1, dimensionlessRate α α y ^ 2 * v y := by
      rw [← Iic_union_Ioc_eq_Iic zero_le_one]
      exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hIic0 hIoc01
    have hval0 : ∫ y in Iic 0, dimensionlessRate α α y ^ 2 * v y = α ^ 2 := by
      rw [integral_congr_ae hv_int_neg, integral_const_mul, integral_exp_Iic0, mul_one]
    have hval1 : ∫ y in Ioc 0 1, dimensionlessRate α α y ^ 2 * v y = α ^ 2 * (1 / 3) := by
      rw [setIntegral_congr_fun measurableSet_Ioc heq1, integral_const_mul,
        integral_one_sub_sq_Ioc01]
    rw [hsplit, hval0, hval1]; norm_num [α]
  · refine (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two tendsto_id)).congr' ?_
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, id_eq]
    simp only [u, u', v, v', hx.le, ↓reduceIte]; rw [← hexp2 x]; ring
  · have hae0 : ∀ᵐ x ∂(volume.restrict (Iic (0 : ℝ))),
        u_t x * v x + u x * v_t x = 2 * Real.exp (2 * x) - α ^ 2 * Real.exp x := by
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards [hnull0] with x hx hx0
      have hlt : x < 0 := lt_of_le_of_ne (mem_Iic.mp hx0) hx
      simp only [u_t, v_t, u, u'', v, v'', hlt.le, ↓reduceIte, dimensionlessRate_of_neg hlt,
        sub_zero, Real.exp_zero, mul_one]
      rw [← hexp2 x]; ring
    have hint0 := IntegrableOn.congr_fun_ae
      (((integrableOn_exp_mul_Iic zero_lt_two 0).const_mul 2).sub
        ((integrableOn_exp_Iic 0).const_mul (α ^ 2))) (hae0.mono fun _ h ↦ h.symm)
    have heq1 : EqOn (fun x ↦ u_t x * v x + u x * v_t x)
        (fun x ↦ (2 * (1 - x) * Real.exp x + (1 + x) * Real.exp x * (1 - x) ^ 2) -
          α ^ 2 * (1 - x) ^ 2) (Ioc 0 1) := fun x hx ↦ by
      dsimp only
      simp only [u_t, v_t, u, u'', v, v'', not_le.mpr hx.1, ↓reduceIte,
        dimensionlessRate_of_pos hx.1, sub_zero, Real.exp_zero, mul_one]
      ring
    have hint1 := IntegrableOn.congr_fun
      (((by fun_prop : Continuous fun x : ℝ ↦
        (2 * (1 - x) * Real.exp x + (1 + x) * Real.exp x * (1 - x) ^ 2) -
          α ^ 2 * (1 - x) ^ 2).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      (fun x hx ↦ (heq1 hx).symm) measurableSet_Ioc
    have hsplit : ∫ x in Iic 1, (u_t x * v x + u x * v_t x) =
        (∫ x in Iic 0, (u_t x * v x + u x * v_t x)) +
          ∫ x in Ioc 0 1, (u_t x * v x + u x * v_t x) := by
      rw [← Iic_union_Ioc_eq_Iic zero_le_one]
      exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint0 hint1
    have h2e : ∫ x in Iic (0 : ℝ), 2 * Real.exp (2 * x) = 1 := by
      have hanti : ∀ x ∈ Iic (0 : ℝ),
          HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (2 * Real.exp (2 * x)) x := fun x _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
      simpa using integral_Iic_of_hasDerivAt_of_tendsto' hanti
        ((integrableOn_exp_mul_Iic zero_lt_two 0).const_mul 2)
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two tendsto_id))
    have hval0 : ∫ x in Iic 0, (u_t x * v x + u x * v_t x) = 1 - α ^ 2 := by
      rw [integral_congr_ae hae0,
        integral_sub ((integrableOn_exp_mul_Iic zero_lt_two 0).const_mul 2)
        ((integrableOn_exp_Iic 0).const_mul (α ^ 2)), h2e, integral_const_mul,
        integral_exp_Iic0, mul_one]
    have hval1 : ∫ x in Ioc 0 1, (u_t x * v x + u x * v_t x) = 2 - α ^ 2 * (1 / 3) := by
      have hcA : Continuous (fun x : ℝ ↦
          2 * (1 - x) * Real.exp x + (1 + x) * Real.exp x * (1 - x) ^ 2) := by fun_prop
      have hcB : Continuous (fun x : ℝ ↦ α ^ 2 * (1 - x) ^ 2) := by fun_prop
      rw [setIntegral_congr_fun measurableSet_Ioc heq1,
        integral_sub (hcA.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (hcB.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
        integral_const_mul, integral_one_sub_sq_Ioc01,
          ← intervalIntegral.integral_of_le zero_le_one]
      have hanti : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
          (fun y : ℝ ↦ (1 - y) * Real.exp y * (-2 * (1 - y)) - (-y * Real.exp y) * (1 - y) ^ 2)
          (2 * (1 - x) * Real.exp x + (1 + x) * Real.exp x * (1 - x) ^ 2) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ -2 * (1 - y)) 2 x :=
          (((hasDerivAt_id x).const_sub 1).const_mul (-2)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x := by
          refine (((hasDerivAt_id x).const_sub 1).pow 2).congr_deriv ?_; simp only [id_eq]; ring
        exact (((hasDerivAt_witnessU x).mul h1).sub ((hasDerivAt_witnessU' x).mul h2)).congr_deriv
          (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (Continuous.continuousOn (by fun_prop)) hanti (hcA.intervalIntegrable 0 1)
      norm_num at hftc; linarith
    rw [hsplit, hval0, hval1]; norm_num [α]
  · refine integrableOn_witness_piecewise _ (fun x ↦ u_t x * (1 - x) ^ 2)
      (1 + α ^ 2) (1 - α ^ 2) (-(α ^ 2)) ?_
      (fun x hx ↦ by simp [v, not_le.mpr hx.1]) (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Iic]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp only [u_t, u, u'', v, mem_Iic.mp hx, ↓reduceIte, sub_zero, Real.exp_zero, mul_one]
    rw [← hexp2 x]; ring
  · refine integrableOn_witness_piecewise _ (fun x ↦ u x * 2) 1 (-1) 0 ?_
      (fun x hx ↦ by simp [v'', not_le.mpr hx.1]) (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Iic]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp only [u, v'', mem_Iic.mp hx, ↓reduceIte]; rw [← hexp2 x]; ring
  · refine integrableOn_witness_piecewise _ (fun x ↦ u'' x * (1 - x) ^ 2) (-1) (-1) 0 ?_
      (fun x hx ↦ by simp [v, not_le.mpr hx.1]) (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Iic]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp only [u'', v, mem_Iic.mp hx, ↓reduceIte]; rw [← hexp2 x]; ring
  · refine integrableOn_witness_piecewise _ (fun x ↦ α ^ 2 * u x * (1 - x) ^ 2)
      (α ^ 2) (-(α ^ 2)) 0 ?_
      (fun x hx ↦ by dsimp only; rw [dimensionlessRate_of_pos hx.1]; simp [v, not_le.mpr hx.1])
      (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hnull0] with x hx hx0
    have hlt : x < 0 := lt_of_le_of_ne (mem_Iic.mp hx0) hx
    rw [dimensionlessRate_of_neg hlt]; simp only [u, v, hlt.le, ↓reduceIte]; rw [← hexp2 x]; ring
  · refine integrableOn_witness_piecewise _ (fun x ↦ α ^ 2 * (1 - x) ^ 2) 0 0 (α ^ 2) ?_
      (fun x hx ↦ by dsimp only; rw [dimensionlessRate_of_pos hx.1]; simp [v, not_le.mpr hx.1])
      (by fun_prop)
    filter_upwards [hv_int_neg] with x hx; rw [hx]; ring

/-! ### Appendix A (`eq:backward-adim`): Dirac-Delta Approximate Identity Limit -/

/-- Pointwise backward equation (`eq:backward-adim`, lines 494–500): if the integral of a
bounded continuous residual $R(t', x')$ against a nonnegative approximate-identity kernel
$K(t', x')$ concentrating at $x_0$ as $t' \to t_0^+$ vanishes for all $t' \in (t_0, t_1)$,
then $R(t_0, x_0) = 0$. -/
theorem backwardEquation_of_dirac_limit
    {t₀ t₁ x₀ : ℝ} {R K : ℝ → ℝ → ℝ}
    (ht : t₀ < t₁)
    (hR_bdd : ∃ M : ℝ, ∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Iic 1, |R t' x'| ≤ M)
    (hR_cont : ContinuousAt (Function.uncurry R) (t₀, x₀))
    (hK_nonneg : ∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Iic 1, 0 ≤ K t' x')
    (hK_int : ∀ t' ∈ Ioo t₀ t₁, IntegrableOn (K t') (Iic 1))
    (hRK_int : ∀ t' ∈ Ioo t₀ t₁, IntegrableOn (fun x' ↦ R t' x' * K t' x') (Iic 1))
    (hK_mass : Tendsto (fun t' ↦ ∫ x' in Iic 1, K t' x') (𝓝[>] t₀) (𝓝 1))
    (hK_tail : ∀ δ > 0, Tendsto (fun t' ↦ ∫ x' in Iic 1 \ Metric.ball x₀ δ, K t' x')
      (𝓝[>] t₀) (𝓝 0))
    (hzero : ∀ t' ∈ Ioo t₀ t₁, ∫ x' in Iic 1, R t' x' * K t' x' = 0) :
    R t₀ x₀ = 0 := by
  obtain ⟨M, hM⟩ := hR_bdd
  suffices h : ∀ ε > 0, |R t₀ x₀| ≤ ε by
    by_contra hne
    have hpos : 0 < |R t₀ x₀| := abs_pos.mpr hne
    linarith [h (|R t₀ x₀| / 2) (half_pos hpos)]
  intro ε hε
  obtain ⟨δ, hδ, hRδ⟩ := Metric.continuousAt_iff.mp hR_cont (ε / 2) (half_pos hε)
  have hball_bound : ∀ t' ∈ Ioo t₀ (min t₁ (t₀ + δ)),
      |R t₀ x₀| * ∫ x' in Iic 1, K t' x' ≤
        (ε / 2) * (∫ x' in Iic 1, K t' x') +
          (|R t₀ x₀| + M) * ∫ x' in Iic 1 \ Metric.ball x₀ δ, K t' x' := by
    intro t' ht'
    have ht'1 : t' ∈ Ioo t₀ t₁ := ⟨ht'.1, lt_of_lt_of_le ht'.2 (min_le_left _ _)⟩
    have ht'δ : |t' - t₀| < δ := by
      have : t' < t₀ + δ := lt_of_lt_of_le ht'.2 (min_le_right _ _)
      rw [abs_of_pos (sub_pos.mpr ht'.1)]; linarith
    have hint_diff : IntegrableOn (fun x' ↦ (R t₀ x₀ - R t' x') * K t' x') (Iic 1) :=
      IntegrableOn.congr_fun (((hK_int t' ht'1).const_mul _).sub (hRK_int t' ht'1))
        (fun x' _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Iic
    have heq : R t₀ x₀ * ∫ x' in Iic 1, K t' x' =
        ∫ x' in Iic 1, (R t₀ x₀ - R t' x') * K t' x' := by
      have h : (fun x' ↦ (R t₀ x₀ - R t' x') * K t' x') =
          fun x' ↦ R t₀ x₀ * K t' x' - R t' x' * K t' x' := by ext x'; ring
      rw [h, integral_sub ((hK_int t' ht'1).const_mul _) (hRK_int t' ht'1),
        integral_const_mul, hzero t' ht'1, sub_zero]
    conv_lhs =>
      rw [← abs_of_nonneg (setIntegral_nonneg measurableSet_Iic (hK_nonneg t' ht'1)),
        ← abs_mul, heq]
    set B := Iic (1 : ℝ) ∩ Metric.ball x₀ δ
    set T := Iic (1 : ℝ) \ Metric.ball x₀ δ
    have hsplit : ∫ x' in Iic 1, (R t₀ x₀ - R t' x') * K t' x' =
        (∫ x' in B, (R t₀ x₀ - R t' x') * K t' x') +
          ∫ x' in T, (R t₀ x₀ - R t' x') * K t' x' := by
      rw [← Set.inter_union_sdiff (Iic 1) (Metric.ball x₀ δ)]
      exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_Iic.diff Metric.isOpen_ball.measurableSet)
        (hint_diff.mono_set inter_subset_left) (hint_diff.mono_set Set.sdiff_subset)
    have hB_le : |∫ x' in B, (R t₀ x₀ - R t' x') * K t' x'| ≤
        (ε / 2) * ∫ x' in Iic 1, K t' x' := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ x' in B, (R t₀ x₀ - R t' x') * K t' x'‖ ≤ ∫ x' in B, (ε / 2) * K t' x' := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (hint_diff.mono_set inter_subset_left).norm
          (((hK_int t' ht'1).mono_set inter_subset_left).const_mul (ε / 2))
          (measurableSet_Iic.inter Metric.isOpen_ball.measurableSet) fun x' hx' ↦ ?_
        have hdist : dist (t', x') (t₀, x₀) < δ :=
          max_lt (by simpa [Real.dist_eq] using ht'δ) (Metric.mem_ball.mp hx'.2)
        have hRx : |R t' x' - R t₀ x₀| < ε / 2 := by
          simpa [Function.uncurry, Real.dist_eq] using hRδ hdist
        have hK0 : 0 ≤ K t' x' := hK_nonneg t' ht'1 x' hx'.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hRx.le hK0
      have h3 : ∫ x' in B, K t' x' ≤ ∫ x' in Iic 1, K t' x' :=
        setIntegral_mono_set (hK_int t' ht'1)
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall (hK_nonneg t' ht'1)))
          (Eventually.of_forall fun _ hx ↦ hx.1)
      exact h1.trans (by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h3 (half_pos hε).le)
    have hT_le : |∫ x' in T, (R t₀ x₀ - R t' x') * K t' x'| ≤
        (|R t₀ x₀| + M) * ∫ x' in T, K t' x' := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_diff.mono_set Set.sdiff_subset).norm
        (((hK_int t' ht'1).mono_set Set.sdiff_subset).const_mul (|R t₀ x₀| + M))
        (measurableSet_Iic.diff Metric.isOpen_ball.measurableSet) fun x' hx' ↦ ?_
      have hK0 : 0 ≤ K t' x' := hK_nonneg t' ht'1 x' hx'.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add le_rfl (hM t' ht'1 x' hx'.1))) hK0
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hB_le hT_le)
  have hlt_min : t₀ < min t₁ (t₀ + δ) := lt_min ht (by linarith)
  have hle : |R t₀ x₀| * 1 ≤ (ε / 2) * 1 + (|R t₀ x₀| + M) * 0 :=
    tendsto_le_of_eventuallyLE (hK_mass.const_mul |R t₀ x₀|)
      ((hK_mass.const_mul (ε / 2)).add ((hK_tail δ hδ).const_mul (|R t₀ x₀| + M)))
      (by filter_upwards [Ioo_mem_nhdsGT hlt_min] with t' ht'; exact hball_bound t' ht')
  linarith

private lemma integrableOn_exp_shift_Iic {c x₀ a : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x' ↦ c * Real.exp (c * (x' - x₀))) (Iic a) :=
  IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hc a).const_mul (c * Real.exp (-c * x₀)))
    (fun x _ ↦ by
      rw [mul_assoc, ← Real.exp_add, show -c * x₀ + c * x = c * (x - x₀) by ring])
    measurableSet_Iic

private lemma integral_exp_shift_Iic {c x₀ a : ℝ} (hc : 0 < c) :
    ∫ x' in Iic a, c * Real.exp (c * (x' - x₀)) = Real.exp (c * (a - x₀)) := by
  have hanti : ∀ x ∈ Iic a, HasDerivAt (fun y : ℝ ↦ Real.exp (c * (y - x₀)))
      (c * Real.exp (c * (x - x₀))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (y - x₀)) c x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul c
    simpa [mul_comm] using hlin.exp
  have hbot : Tendsto (fun y : ℝ ↦ Real.exp (c * (y - x₀))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Tendsto.const_mul_atBot hc (tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀)))).congr
        fun y ↦ by dsimp only [id_eq]; ring)
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hanti (integrableOn_exp_shift_Iic hc) hbot

/-- Non-zero exponential approximate-identity witness verifying non-vacuity of
`backwardEquation_of_dirac_limit` for any $t_0 < t_1$ and $x_0 < 1$. -/
theorem backwardEquation_of_dirac_limit_witness {t₀ t₁ x₀ : ℝ} (ht : t₀ < t₁) (hx₀ : x₀ < 1) :
    ∃ (R K : ℝ → ℝ → ℝ),
      R t₀ (x₀ - 1) ≠ 0 ∧ (∃ t' ∈ Ioo t₀ t₁, 0 < K t' x₀) ∧
      (∀ t' ∈ Ioo t₀ t₁, 0 < K t' x₀) ∧
      (∃ M : ℝ, ∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Iic 1, |R t' x'| ≤ M) ∧
      ContinuousAt (Function.uncurry R) (t₀, x₀) ∧
      (∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Iic 1, 0 ≤ K t' x') ∧
      (∀ t' ∈ Ioo t₀ t₁, IntegrableOn (K t') (Iic 1)) ∧
      (∀ t' ∈ Ioo t₀ t₁, IntegrableOn (fun x' ↦ R t' x' * K t' x') (Iic 1)) ∧
      Tendsto (fun t' ↦ ∫ x' in Iic 1, K t' x') (𝓝[>] t₀) (𝓝 1) ∧
      (∀ δ > 0, Tendsto (fun t' ↦ ∫ x' in Iic 1 \ Metric.ball x₀ δ, K t' x')
        (𝓝[>] t₀) (𝓝 0)) ∧
      (∀ t' ∈ Ioo t₀ t₁, ∫ x' in Iic 1, R t' x' * K t' x' = 0) := by
  let R : ℝ → ℝ → ℝ := fun t' x' ↦ Real.exp (x' - x₀) - (1 + (t' - t₀))⁻¹
  let K : ℝ → ℝ → ℝ := fun t' x' ↦
    if x' ≤ x₀ then (t' - t₀)⁻¹ * Real.exp ((x' - x₀) / (t' - t₀)) else 0
  have hK_int_aux : ∀ t', t₀ < t' → IntegrableOn (K t') (Iic 1) := fun t' ht' ↦ by
    rw [← Iic_union_Ioc_eq_Iic hx₀.le]
    refine IntegrableOn.union ?_
      (IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ by simp [K, not_le.mpr hx.1])
        measurableSet_Ioc)
    exact IntegrableOn.congr_fun
      (integrableOn_exp_shift_Iic (x₀ := x₀) (a := x₀) (inv_pos.mpr (sub_pos.mpr ht')))
      (fun x hx ↦ by simp [K, mem_Iic.mp hx, div_eq_inv_mul]) measurableSet_Iic
  refine ⟨R, K, ?_, ⟨(t₀ + t₁) / 2, ⟨by linarith, by linarith⟩, by
      simp [K, inv_pos.mpr (by linarith : 0 < (t₀ + t₁) / 2 - t₀)]⟩,
    fun t' ht' ↦ by simp [K, inv_pos.mpr (sub_pos.mpr ht'.1)],
    ⟨Real.exp (1 - x₀) + 1, fun t' ht' x' hx' ↦ ?_⟩, ?_, fun t' ht' x' _ ↦ ?_,
    fun t' ht' ↦ hK_int_aux t' ht'.1, fun t' ht' ↦ ?_, ?_, fun δ hδ ↦ ?_, fun t' ht' ↦ ?_⟩
  · simp only [R, sub_self, add_zero, inv_one]
    have hlt : Real.exp ((x₀ - 1) - x₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · have h1 : |Real.exp (x' - x₀)| ≤ Real.exp (1 - x₀) := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [mem_Iic.mp hx'])
    have h2 : |(1 + (t' - t₀))⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith [ht'.1]))]
      exact inv_le_one_of_one_le₀ (by linarith [ht'.1])
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · exact (by fun_prop : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (p.2 - x₀)) (t₀, x₀)).sub
      (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
  · dsimp only [K]; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ht'.1).le) (Real.exp_pos _).le
    · exact le_rfl
  · set ε := t' - t₀
    have hε : 0 < ε := sub_pos.mpr ht'.1
    have hc : 0 < 1 + ε⁻¹ := by positivity
    have hA : IntegrableOn (fun x' ↦ ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀))) (Iic x₀) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_shift_Iic (x₀ := x₀) (a := x₀) hc).const_mul (1 + ε)⁻¹)
        (fun x _ ↦ by
          have h1ε : 1 + ε ≠ 0 := by positivity
          rw [← mul_assoc]; congr 1; field_simp [h1ε, hε.ne']; ring)
        measurableSet_Iic
    have hB : IntegrableOn (fun x' ↦ (1 + ε)⁻¹ * (ε⁻¹ * Real.exp (ε⁻¹ * (x' - x₀)))) (Iic x₀) :=
      (integrableOn_exp_shift_Iic (x₀ := x₀) (a := x₀) (inv_pos.mpr hε)).const_mul _
    rw [← Iic_union_Ioc_eq_Iic hx₀.le]
    refine IntegrableOn.union (IntegrableOn.congr_fun (hA.sub hB) (fun x hx ↦ ?_) measurableSet_Iic)
      (IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ by simp [K, not_le.mpr hx.1])
        measurableSet_Ioc)
    simp only [R, K, mem_Iic.mp hx, ↓reduceIte, Pi.sub_apply]
    dsimp only [ε]
    rw [show (1 + (t' - t₀)⁻¹) * (x - x₀) = (x - x₀) + (x - x₀) / (t' - t₀) by
      field_simp [hε.ne'], Real.exp_add, div_eq_inv_mul (x - x₀)]
    ring
  · have hev : (fun t' ↦ ∫ x' in Iic 1, K t' x') =ᶠ[𝓝[>] t₀] fun _ ↦ 1 := by
      filter_upwards [self_mem_nhdsWithin] with t' ht'
      have ht'0 : t₀ < t' := mem_Ioi.mp ht'
      have hsplit : ∫ x' in Iic 1, K t' x' =
          (∫ x' in Iic x₀, K t' x') + ∫ x' in Ioc x₀ 1, K t' x' := by
        rw [← Iic_union_Ioc_eq_Iic hx₀.le]
        exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          ((hK_int_aux t' ht'0).mono_set (Iic_subset_Iic.mpr hx₀.le))
          ((hK_int_aux t' ht'0).mono_set Ioc_subset_Iic_self)
      have hI1 : ∫ x' in Iic x₀, K t' x' = 1 := by
        rw [show (∫ x' in Iic x₀, K t' x') =
            ∫ x' in Iic x₀, (t' - t₀)⁻¹ * Real.exp ((t' - t₀)⁻¹ * (x' - x₀)) from
            setIntegral_congr_fun measurableSet_Iic
              (fun x hx ↦ by simp [K, mem_Iic.mp hx, div_eq_inv_mul]),
          integral_exp_shift_Iic (x₀ := x₀) (a := x₀) (inv_pos.mpr (sub_pos.mpr ht'0)),
          sub_self, mul_zero, Real.exp_zero]
      have hI2 : ∫ x' in Ioc x₀ 1, K t' x' = 0 := by
        rw [show (∫ x' in Ioc x₀ 1, K t' x') = ∫ _ in Ioc x₀ 1, (0 : ℝ) from
          setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by simp [K, not_le.mpr hx.1])]; simp
      rw [hsplit, hI1, hI2, add_zero]
    exact tendsto_const_nhds.congr' hev.symm
  · have hlim : Tendsto (fun t' : ℝ ↦ Real.exp (-δ / (t' - t₀))) (𝓝[>] t₀) (𝓝 0) := by
      have hsub : Tendsto (fun t' : ℝ ↦ t' - t₀) (𝓝[>] t₀) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds |>.trans
            (by rw [sub_self]),
           by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.mpr (mem_Ioi.mp hy)⟩
      simpa [Function.comp_def, div_eq_mul_inv] using Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) (tendsto_inv_nhdsGT_zero.comp hsub))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    have ht'0 : t₀ < t' := mem_Ioi.mp ht'
    set T := Iic (1 : ℝ) \ Metric.ball x₀ δ
    have hsub : Iic (x₀ - δ) ⊆ T := fun x hx ↦
      ⟨mem_Iic.mpr (by linarith [mem_Iic.mp hx]), fun hb ↦ by
        have h1 : |x - x₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
        linarith [neg_abs_le (x - x₀), mem_Iic.mp hx]⟩
    have hsplit : ∫ x' in T, K t' x' =
        (∫ x' in Iic (x₀ - δ), K t' x') + ∫ x' in T \ Iic (x₀ - δ), K t' x' := by
      conv_lhs => rw [← Set.union_sdiff_cancel hsub]
      exact setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_Iic.diff Metric.isOpen_ball.measurableSet).diff measurableSet_Iic)
        ((hK_int_aux t' ht'0).mono_set (hsub.trans Set.sdiff_subset))
        ((hK_int_aux t' ht'0).mono_set (Set.sdiff_subset.trans Set.sdiff_subset))
    have hzero_rest : ∫ x' in T \ Iic (x₀ - δ), K t' x' = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx1 : x₀ - δ < x := not_le.mp (fun h ↦ hx.2 (mem_Iic.mpr h))
      have hx2 : δ ≤ |x - x₀| := by simpa [Real.dist_eq] using Metric.mem_ball.not.mp hx.1.2
      have hx_gt : x₀ < x := by
        rcases le_or_gt x x₀ with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx2; linarith
        · exact h
      simp [K, not_le.mpr hx_gt]
    rw [hsplit, hzero_rest, add_zero,
      show (∫ x' in Iic (x₀ - δ), K t' x') =
        ∫ x' in Iic (x₀ - δ), (t' - t₀)⁻¹ * Real.exp ((t' - t₀)⁻¹ * (x' - x₀)) from
        setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ by
          have hx_le : x ≤ x₀ := by linarith [mem_Iic.mp hx]
          simp [K, hx_le, div_eq_inv_mul]),
      integral_exp_shift_Iic (x₀ := x₀) (a := x₀ - δ) (inv_pos.mpr (sub_pos.mpr ht'0))]
    congr 1; ring
  · set ε := t' - t₀
    have hε : 0 < ε := sub_pos.mpr ht'.1
    have h1ε : 1 + ε ≠ 0 := by positivity
    have hc : 0 < 1 + ε⁻¹ := by positivity
    have hA_eq : ∀ x', (1 + ε)⁻¹ * ((1 + ε⁻¹) * Real.exp ((1 + ε⁻¹) * (x' - x₀))) =
        ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀)) := fun x' ↦ by
      rw [← mul_assoc]; congr 1; field_simp [h1ε, hε.ne']; ring
    have hA : IntegrableOn (fun x' ↦ ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀))) (Iic x₀) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_shift_Iic (x₀ := x₀) (a := x₀) hc).const_mul (1 + ε)⁻¹)
        (fun x _ ↦ hA_eq x) measurableSet_Iic
    have hB : IntegrableOn (fun x' ↦ (1 + ε)⁻¹ * (ε⁻¹ * Real.exp (ε⁻¹ * (x' - x₀)))) (Iic x₀) :=
      (integrableOn_exp_shift_Iic (x₀ := x₀) (a := x₀) (inv_pos.mpr hε)).const_mul _
    have hintL : IntegrableOn (fun x' ↦ R t' x' * K t' x') (Iic x₀) :=
      IntegrableOn.congr_fun (hA.sub hB) (fun x hx ↦ by
        simp only [R, K, mem_Iic.mp hx, ↓reduceIte, Pi.sub_apply]
        dsimp only [ε]
        rw [show (1 + (t' - t₀)⁻¹) * (x - x₀) = (x - x₀) + (x - x₀) / (t' - t₀) by
          field_simp [hε.ne'], Real.exp_add, div_eq_inv_mul (x - x₀)]
        ring) measurableSet_Iic
    have hintR : IntegrableOn (fun x' ↦ R t' x' * K t' x') (Ioc x₀ 1) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun x hx ↦ by simp [K, not_le.mpr hx.1]) measurableSet_Ioc
    have hsplit : ∫ x' in Iic 1, R t' x' * K t' x' =
        (∫ x' in Iic x₀, R t' x' * K t' x') + ∫ x' in Ioc x₀ 1, R t' x' * K t' x' := by
      rw [← Iic_union_Ioc_eq_Iic hx₀.le]
      exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hintL hintR
    have hI2 : ∫ x' in Ioc x₀ 1, R t' x' * K t' x' = 0 := by
      rw [show (∫ x' in Ioc x₀ 1, R t' x' * K t' x') = ∫ _ in Ioc x₀ 1, (0 : ℝ) from
        setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by simp [K, not_le.mpr hx.1])]; simp
    have hA_val : ∫ x' in Iic x₀, ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀)) = (1 + ε)⁻¹ := by
      rw [show (∫ x' in Iic x₀, ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀))) =
          ∫ x' in Iic x₀, (1 + ε)⁻¹ * ((1 + ε⁻¹) * Real.exp ((1 + ε⁻¹) * (x' - x₀))) from
          setIntegral_congr_fun measurableSet_Iic (fun x _ ↦ (hA_eq x).symm),
        integral_const_mul, integral_exp_shift_Iic hc, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hB_val : ∫ x' in Iic x₀, (1 + ε)⁻¹ * (ε⁻¹ * Real.exp (ε⁻¹ * (x' - x₀))) = (1 + ε)⁻¹ := by
      rw [integral_const_mul, integral_exp_shift_Iic (inv_pos.mpr hε),
        sub_self, mul_zero, Real.exp_zero, mul_one]
    have hI1 : ∫ x' in Iic x₀, R t' x' * K t' x' = 0 := by
      rw [show (∫ x' in Iic x₀, R t' x' * K t' x') =
          ∫ x' in Iic x₀, ε⁻¹ * Real.exp ((1 + ε⁻¹) * (x' - x₀)) -
            (1 + ε)⁻¹ * (ε⁻¹ * Real.exp (ε⁻¹ * (x' - x₀))) from
          setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ by
            simp only [R, K, mem_Iic.mp hx, ↓reduceIte]
            dsimp only [ε]
            rw [show (1 + (t' - t₀)⁻¹) * (x - x₀) = (x - x₀) + (x - x₀) / (t' - t₀) by
              field_simp [hε.ne'], Real.exp_add, div_eq_inv_mul (x - x₀)]
            ring),
        integral_sub hA hB, hA_val, hB_val, sub_self]
    rw [hsplit, hI1, hI2, add_zero]

/-! ### Section 3 & Appendix A: Time Homogeneity, Survival Probability, and FPT Laplace ODE -/

/-- Quenched survival probability $S(t \mid x_0) = \int_{-\infty}^1 p(x, t \mid x_0)\,dx$
(`eq:def_surv`). -/
def survivalProb (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  ∫ x in Iic (1 : ℝ), p x t x₀

theorem survivalProb_def (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) :
    survivalProb p t x₀ = ∫ x in Iic (1 : ℝ), p x t x₀ := by rfl

@[simp]
theorem survivalProb_apply (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) :
    survivalProb p t x₀ = ∫ x in Iic (1 : ℝ), p x t x₀ := by rfl

/-- Quenched first passage time distribution $f(t \mid x_0) = -\partial_t S(t \mid x_0)$
(`eq:def_FPTdist`). -/
def fptDensity (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  -deriv (fun τ ↦ survivalProb p τ x₀) t

theorem fptDensity_def (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) :
    fptDensity p t x₀ = -deriv (fun τ ↦ survivalProb p τ x₀) t := by rfl

@[simp]
theorem fptDensity_apply (p : ℝ → ℝ → ℝ → ℝ) (t x₀ : ℝ) :
    fptDensity p t x₀ = -deriv (fun τ ↦ survivalProb p τ x₀) t := by rfl

/-- Moment generating function (Laplace transform) $\phi(s \mid x_0) =
\int_0^\infty e^{-st} f(t \mid x_0)\,dt$ (`eq:GMF`). -/
def fptMGF (f : ℝ → ℝ → ℝ) (s x₀ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t x₀

theorem fptMGF_def (f : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    fptMGF f s x₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t x₀ := by rfl

@[simp]
theorem fptMGF_apply (f : ℝ → ℝ → ℝ) (s x₀ : ℝ) :
    fptMGF f s x₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t x₀ := by rfl

private lemma deriv_deriv_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G G_x G_xx : α → ℝ → ℝ} {bx bxx : α → ℝ} {x₀ r : ℝ} (hr : 0 < r)
    (hG_int : ∀ y ∈ Metric.ball x₀ r, Integrable (fun a ↦ G a y) μ)
    (hGx_int : ∀ y ∈ Metric.ball x₀ r, Integrable (fun a ↦ G_x a y) μ)
    (hGxx_meas : AEStronglyMeasurable (fun a ↦ G_xx a x₀) μ)
    (hbx_int : Integrable bx μ) (hbxx_int : Integrable bxx μ)
    (hbx : ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball x₀ r, ‖G_x a y‖ ≤ bx a)
    (hbxx : ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball x₀ r, ‖G_xx a y‖ ≤ bxx a)
    (hdG : ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball x₀ r, HasDerivAt (G a) (G_x a y) y)
    (hdGx : ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball x₀ r, HasDerivAt (G_x a) (G_xx a y) y) :
    deriv (deriv (fun y ↦ ∫ a, G a y ∂μ)) x₀ = ∫ a, G_xx a x₀ ∂μ := by
  have hd1 : ∀ y ∈ Metric.ball x₀ r,
      HasDerivAt (fun z ↦ ∫ a, G a z ∂μ) (∫ a, G_x a y ∂μ) y := fun y hy ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hy)
      (Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
        (hG_int z hz).aestronglyMeasurable)
      (hG_int y hy) (hGx_int y hy).aestronglyMeasurable hbx hbx_int hdG).2
  have heq : deriv (fun z ↦ ∫ a, G a z ∂μ) =ᶠ[𝓝 x₀] fun y ↦ ∫ a, G_x a y ∂μ :=
    Eventually.mono (Metric.ball_mem_nhds x₀ hr) fun y hy ↦ (hd1 y hy).deriv
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hr)
    (Eventually.mono (Metric.ball_mem_nhds x₀ hr) fun y hy ↦ (hGx_int y hy).aestronglyMeasurable)
    (hGx_int x₀ (Metric.mem_ball_self hr)) hGxx_meas hbxx hbxx_int hdGx).2
  exact (hd2.congr_of_eventuallyEq heq).deriv

private lemma hasDerivAt_mixed_partial_t_xx_comm {S : ℝ → ℝ → ℝ} {t x₀ : ℝ}
    (hS : ContDiffAt ℝ 3 (Function.uncurry S) (t, x₀)) :
    HasDerivAt (fun τ ↦ deriv (deriv (S τ)) x₀)
      (deriv (deriv (fun y ↦ deriv (fun τ ↦ S τ y) t)) x₀) t := by
  let g : ℝ × ℝ → ℝ := Function.uncurry S
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g p e₁
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g p e₂
  let g₁₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g₁ p e₂
  let g₂₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g₂ p e₁
  let g₂₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g₂ p e₂
  have hS' : ContDiffAt ℝ 3 g (t, x₀) := hS
  obtain ⟨u, hu, hgu⟩ := hS'.contDiffOn (m := 3) le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hu with ⟨ε, hε, hball⟩
  have hg_c3 : ∀ p ∈ Metric.ball (t, x₀) ε, ContDiffAt ℝ 3 g p := fun p hp ↦
    (hgu.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
  have hg₁_c2 : ∀ p ∈ Metric.ball (t, x₀) ε, ContDiffAt ℝ 2 g₁ p := fun p hp ↦
    ((ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.contDiffAt).comp p
      ((hg_c3 p hp).fderiv_right (m := 2) (by norm_num))
  have hg₂_c2 : ∀ p ∈ Metric.ball (t, x₀) ε, ContDiffAt ℝ 2 g₂ p := fun p hp ↦
    ((ContinuousLinearMap.apply ℝ ℝ e₂).contDiff.contDiffAt).comp p
      ((hg_c3 p hp).fderiv_right (m := 2) (by norm_num))
  have hdt : ∀ p ∈ Metric.ball (t, x₀) ε, deriv (fun τ' ↦ S τ' p.2) p.1 = g₁ p := fun p hp ↦ by
    have hd : HasDerivAt (g ∘ fun τ' ↦ (τ', p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
      ((hg_c3 p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
        (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))
    exact hd.deriv
  have hdx : ∀ p ∈ Metric.ball (t, x₀) ε, deriv (S p.1) p.2 = g₂ p := fun p hp ↦ by
    have hd : HasDerivAt (g ∘ fun y' ↦ (p.1, y')) (fderiv ℝ g p (0, 1)) p.2 :=
      ((hg_c3 p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))
    exact hd.deriv
  have hev_LHS : (fun τ ↦ deriv (deriv (S τ)) x₀) =ᶠ[𝓝 t] fun τ ↦ g₂₂ (τ, x₀) := by
    filter_upwards [Metric.ball_mem_nhds t hε] with τ hτ
    have hτ_ball : (τ, x₀) ∈ Metric.ball (t, x₀) ε :=
      Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hτ) (by simpa using hε))
    have hev_y : deriv (S τ) =ᶠ[𝓝 x₀] fun y' ↦ g₂ (τ, y') := by
      have hopen : IsOpen {y' : ℝ | (τ, y') ∈ Metric.ball (t, x₀) ε} :=
        Metric.isOpen_ball.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.mem_nhds hτ_ball] with y' hy'
      exact hdx (τ, y') hy'
    rw [hev_y.deriv_eq]
    have hd : HasDerivAt (g₂ ∘ fun y' ↦ (τ, y')) (fderiv ℝ g₂ (τ, x₀) (0, 1)) x₀ :=
      ((hg₂_c2 (τ, x₀) hτ_ball).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x₀
        (HasDerivAt.prodMk (hasDerivAt_const x₀ τ) (hasDerivAt_id' x₀))
    exact hd.deriv
  have hg₂₂_diff : HasDerivAt (fun τ ↦ g₂₂ (τ, x₀)) (fderiv ℝ g₂₂ (t, x₀) e₁) t := by
    have hD2 : DifferentiableAt ℝ g₂₂ (t, x₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₂).contDiff.contDiffAt.comp (t, x₀)
        ((hg₂_c2 (t, x₀) (Metric.mem_ball_self hε)).fderiv_right (m := 1)
          (by norm_num))).differentiableAt (by norm_num)
    exact hD2.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x₀))
  have hRHS : deriv (deriv (fun y ↦ deriv (fun τ ↦ S τ y) t)) x₀ = fderiv ℝ g₁₂ (t, x₀) e₂ := by
    have hev_y2 : deriv (fun y ↦ deriv (fun τ ↦ S τ y) t) =ᶠ[𝓝 x₀] fun y ↦ g₁₂ (t, y) := by
      filter_upwards [Metric.ball_mem_nhds x₀ hε] with y hy
      have hty_ball : (t, y) ∈ Metric.ball (t, x₀) ε :=
        Metric.mem_ball.mpr (max_lt (by simpa using hε) (Metric.mem_ball.mp hy))
      have hev_y' : (fun y' ↦ deriv (fun τ ↦ S τ y') t) =ᶠ[𝓝 y] fun y' ↦ g₁ (t, y') := by
        have hopen : IsOpen {y' : ℝ | (t, y') ∈ Metric.ball (t, x₀) ε} :=
          Metric.isOpen_ball.preimage (continuous_const.prodMk continuous_id)
        filter_upwards [hopen.mem_nhds hty_ball] with y' hy'
        exact hdt (t, y') hy'
      rw [hev_y'.deriv_eq]
      have hd : HasDerivAt (g₁ ∘ fun y' ↦ (t, y')) (fderiv ℝ g₁ (t, y) (0, 1)) y :=
        ((hg₁_c2 (t, y) hty_ball).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
          (HasDerivAt.prodMk (hasDerivAt_const y t) (hasDerivAt_id' y))
      exact hd.deriv
    rw [hev_y2.deriv_eq]
    have hD1 : DifferentiableAt ℝ g₁₂ (t, x₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₂).contDiff.contDiffAt.comp (t, x₀)
        ((hg₁_c2 (t, x₀) (Metric.mem_ball_self hε)).fderiv_right (m := 1)
          (by norm_num))).differentiableAt (by norm_num)
    exact (hD1.hasFDerivAt.comp_hasDerivAt x₀
      (HasDerivAt.prodMk (hasDerivAt_const x₀ t) (hasDerivAt_id' x₀))).deriv
  have hsymm_g : g₂₁ =ᶠ[𝓝 (t, x₀)] g₁₂ := by
    filter_upwards [Metric.ball_mem_nhds (t, x₀) hε] with p hp
    have hsym := ((hg_c3 p hp).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt
      (by norm_num) e₁ e₂
    have hDf := ((hg_c3 p hp).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hf1 : fderiv ℝ g₁ p =
        (ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ g) p) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp p hDf.hasFDerivAt).fderiv
    have hf2 : fderiv ℝ g₂ p =
        (ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ g) p) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp p hDf.hasFDerivAt).fderiv
    dsimp only [g₂₁, g₁₂]; rw [hf2, hf1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; exact hsym
  have hsym_g2 := (hg₂_c2 (t, x₀) (Metric.mem_ball_self hε)).isSymmSndFDerivAt (by norm_num) e₁ e₂
  have hD2_diff := ((hg₂_c2 (t, x₀) (Metric.mem_ball_self hε)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have hf22 : fderiv ℝ g₂₂ (t, x₀) =
      (ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ g₂) (t, x₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp (t, x₀) hD2_diff.hasFDerivAt).fderiv
  have hf21 : fderiv ℝ g₂₁ (t, x₀) =
      (ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ g₂) (t, x₀)) :=
    ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp (t, x₀) hD2_diff.hasFDerivAt).fderiv
  have hval : fderiv ℝ g₂₂ (t, x₀) e₁ =
      deriv (deriv (fun y ↦ deriv (fun τ ↦ S τ y) t)) x₀ := by
    rw [hRHS, hf22, ← hsymm_g.fderiv_eq, hf21]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; exact hsym_g2
  exact (hg₂₂_diff.congr_of_eventuallyEq hev_LHS).congr_deriv hval

/-- Time-homogeneity reduction (`ap:backward`, line 501): if $P(x, t \mid x_0, t_0) =
p(x, t - t_0 \mid x_0)$ satisfies the inhomogeneous backward equation (`eq:backward-adim`),
then $p$ satisfies the time-homogeneous backward equation (`eq:FPT-dist`). -/
theorem homogeneous_backward_eq
    {αPlus αMinus x t x₀ t₀ : ℝ} {P : ℝ → ℝ → ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ}
    (hhom : ∀ t₀' y, P x t y t₀' = p x (t - t₀') y)
    (hp_diff : DifferentiableAt ℝ (fun τ ↦ p x τ x₀) (t - t₀))
    (hback :
      -deriv (fun t₀' ↦ P x t x₀ t₀') t₀ =
        deriv (deriv (fun y ↦ P x t y t₀)) x₀ -
          dimensionlessRate αPlus αMinus x₀ ^ 2 * (P x t x₀ t₀ - P x t 0 t₀)) :
    deriv (fun τ ↦ p x τ x₀) (t - t₀) =
      deriv (deriv (p x (t - t₀))) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (p x (t - t₀) x₀ - p x (t - t₀) 0) := by
  have hderiv_t₀ : HasDerivAt (fun t₀' ↦ P x t x₀ t₀')
      (-deriv (fun τ ↦ p x τ x₀) (t - t₀)) t₀ := by
    rw [show (fun t₀' ↦ P x t x₀ t₀') =
      fun t₀' ↦ p x (t - t₀') x₀ from funext fun t₀' ↦ hhom t₀' x₀]
    exact (hp_diff.hasDerivAt.comp t₀ ((hasDerivAt_id t₀).const_sub t)).congr_deriv (by ring)
  rw [hderiv_t₀.deriv, neg_neg, show (fun y ↦ P x t y t₀) = p x (t - t₀) from
    funext fun y ↦ hhom t₀ y, hhom t₀ x₀, hhom t₀ 0] at hback
  exact hback

/-- Survival probability (`eq:def_surv`) satisfies the backward equation `eq:FPT-dist` under
dominated differentiation under the integral sign. -/
theorem survivalProb_backward_eq
    {αPlus αMinus t x₀ r δ : ℝ} {p p_t p_x p_xx : ℝ → ℝ → ℝ → ℝ}
    {bt bx bxx : ℝ → ℝ}
    (hδ : 0 < δ) (hr : 0 < r)
    (hp_int_t : ∀ τ ∈ Metric.ball t δ, IntegrableOn (fun x ↦ p x τ x₀) (Iic 1))
    (hp_int_0 : IntegrableOn (fun x ↦ p x t 0) (Iic 1))
    (hp_int_y : ∀ y ∈ Metric.ball x₀ r, IntegrableOn (fun x ↦ p x t y) (Iic 1))
    (hpx_int_y : ∀ y ∈ Metric.ball x₀ r, IntegrableOn (fun x ↦ p_x x t y) (Iic 1))
    (hpt_meas : AEStronglyMeasurable (fun x ↦ p_t x t x₀) (volume.restrict (Iic 1)))
    (hpxx_meas : AEStronglyMeasurable (fun x ↦ p_xx x t x₀) (volume.restrict (Iic 1)))
    (hbt_int : IntegrableOn bt (Iic 1)) (hbx_int : IntegrableOn bx (Iic 1))
    (hbxx_int : IntegrableOn bxx (Iic 1))
    (hbt : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ τ ∈ Metric.ball t δ, ‖p_t x τ x₀‖ ≤ bt x)
    (hbx : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ y ∈ Metric.ball x₀ r, ‖p_x x t y‖ ≤ bx x)
    (hbxx : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ y ∈ Metric.ball x₀ r, ‖p_xx x t y‖ ≤ bxx x)
    (hdt : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ τ ∈ Metric.ball t δ,
      HasDerivAt (fun τ' ↦ p x τ' x₀) (p_t x τ x₀) τ)
    (hdx : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ y ∈ Metric.ball x₀ r,
      HasDerivAt (p x t) (p_x x t y) y)
    (hdxx : ∀ᵐ x ∂(volume.restrict (Iic 1)), ∀ y ∈ Metric.ball x₀ r,
      HasDerivAt (p_x x t) (p_xx x t y) y)
    (hp_eq : ∀ x ∈ Iic (1 : ℝ),
      p_t x t x₀ = p_xx x t x₀ - dimensionlessRate αPlus αMinus x₀ ^ 2 * (p x t x₀ - p x t 0)) :
    deriv (fun τ ↦ survivalProb p τ x₀) t =
      deriv (deriv (survivalProb p t)) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (survivalProb p t x₀ - survivalProb p t 0) := by
  have hball_t : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  obtain ⟨hpt_int, hS_dt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_t
    (Eventually.mono hball_t fun τ hτ ↦ (hp_int_t τ hτ).aestronglyMeasurable)
    (hp_int_t t (Metric.mem_ball_self hδ)) hpt_meas hbt hbt_int hdt
  have hS_dxx : deriv (deriv (survivalProb p t)) x₀ = ∫ x in Iic 1, p_xx x t x₀ := by
    rw [show survivalProb p t = fun y ↦ ∫ x in Iic 1, p x t y from
      funext fun y ↦ survivalProb_apply p t y]
    exact deriv_deriv_integral_of_dominated hr hp_int_y hpx_int_y
      hpxx_meas hbx_int hbxx_int hbx hbxx hdx hdxx
  have hp_x₀ := hp_int_y x₀ (Metric.mem_ball_self hr)
  have hpxx_int : IntegrableOn (fun x ↦ p_xx x t x₀) (Iic 1) :=
    IntegrableOn.congr_fun
      (hpt_int.add ((hp_x₀.sub hp_int_0).const_mul (dimensionlessRate αPlus αMinus x₀ ^ 2)))
      (fun x hx ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [hp_eq x hx])
      measurableSet_Iic
  have h_congr : ∫ x in Iic 1, p_t x t x₀ =
      ∫ x in Iic 1, p_xx x t x₀ - dimensionlessRate αPlus αMinus x₀ ^ 2 * (p x t x₀ - p x t 0) :=
    setIntegral_congr_fun measurableSet_Iic hp_eq
  have h_sub1 := integral_sub hpxx_int
    ((hp_x₀.sub hp_int_0).const_mul (dimensionlessRate αPlus αMinus x₀ ^ 2))
  have h_cmul : ∫ x in Iic 1, dimensionlessRate αPlus αMinus x₀ ^ 2 * (p x t x₀ - p x t 0) =
      dimensionlessRate αPlus αMinus x₀ ^ 2 * ∫ x in Iic 1, (p x t x₀ - p x t 0) :=
    integral_const_mul _ _
  have h_sub2 := integral_sub hp_x₀ hp_int_0
  dsimp only [Pi.sub_apply] at h_sub1 h_sub2
  have hS_fn : (fun τ ↦ survivalProb p τ x₀) = fun τ ↦ ∫ x in Iic 1, p x τ x₀ :=
    funext fun τ ↦ survivalProb_apply p τ x₀
  rw [hS_fn, hS_dt.deriv, hS_dxx, survivalProb_apply, survivalProb_apply,
    h_congr, h_sub1, h_cmul, h_sub2]

/-- First passage time density $f(t \mid x_0) = -\partial_t S(t \mid x_0)$ (`eq:def_FPTdist`)
satisfies the backward equation `eq:FPT-dist` whenever $S$ satisfies `eq:FPT-dist` locally and
is $C^3$ near $(t, x_0)$. -/
theorem fptDensity_backward_eq_of_survival
    {αPlus αMinus t x₀ : ℝ} {p : ℝ → ℝ → ℝ → ℝ}
    (hS_eq : ∀ᶠ τ in 𝓝 t,
      deriv (fun τ' ↦ survivalProb p τ' x₀) τ =
        deriv (deriv (survivalProb p τ)) x₀ -
          dimensionlessRate αPlus αMinus x₀ ^ 2 * (survivalProb p τ x₀ - survivalProb p τ 0))
    (hS_c3 : ContDiffAt ℝ 3 (Function.uncurry (survivalProb p)) (t, x₀))
    (hS0_diff : DifferentiableAt ℝ (fun τ ↦ survivalProb p τ 0) t) :
    deriv (fun τ ↦ fptDensity p τ x₀) t =
      deriv (deriv (fptDensity p t)) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (fptDensity p t x₀ - fptDensity p t 0) := by
  let g : ℝ × ℝ → ℝ := Function.uncurry (survivalProb p)
  have hg_c3 : ContDiffAt ℝ 3 g (t, x₀) := hS_c3
  have hf_eq : ∀ᶠ τ in 𝓝 t,
      fptDensity p τ x₀ =
        -(deriv (deriv (survivalProb p τ)) x₀) +
          dimensionlessRate αPlus αMinus x₀ ^ 2 * (survivalProb p τ x₀ - survivalProb p τ 0) :=
    hS_eq.mono fun τ hτ ↦ by rw [fptDensity_apply, hτ]; ring
  have hSx₀_diff : DifferentiableAt ℝ (fun τ ↦ survivalProb p τ x₀) t :=
    ((hg_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hd_rhs := ((hasDerivAt_mixed_partial_t_xx_comm hS_c3).neg.add
    ((hSx₀_diff.hasDerivAt.sub hS0_diff.hasDerivAt).const_mul
      (dimensionlessRate αPlus αMinus x₀ ^ 2))).congr_of_eventuallyEq hf_eq
  have hf_dxx : deriv (deriv (fptDensity p t)) x₀ =
      -deriv (deriv (fun y ↦ deriv (fun τ ↦ survivalProb p τ y) t)) x₀ := by
    have hf_eq' : fptDensity p t = -(fun y ↦ deriv (fun τ ↦ survivalProb p τ y) t) :=
      funext fun y ↦ fptDensity_apply p t y
    have hneg_deriv : deriv (-(fun y ↦ deriv (fun τ ↦ survivalProb p τ y) t)) =
        -(deriv (fun y ↦ deriv (fun τ ↦ survivalProb p τ y) t)) :=
      funext fun y ↦ deriv.neg
    rw [hf_eq', hneg_deriv, deriv.neg]
  rw [hd_rhs.deriv, hf_dxx, fptDensity_apply, fptDensity_apply]; ring

/-- Fundamental theorem of calculus relation (`draft-njp-3.tex` line 250):
$\int_0^T f(t \mid x_0)\,dt = S(0 \mid x_0) - S(T \mid x_0)$. -/
theorem intervalIntegral_fptDensity_eq
    {p : ℝ → ℝ → ℝ → ℝ} {x₀ T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun τ ↦ survivalProb p τ x₀) (Icc 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun τ ↦ survivalProb p τ x₀) t)
    (hint : IntervalIntegrable (fun t ↦ fptDensity p t x₀) volume 0 T) :
    ∫ t in (0 : ℝ)..T, fptDensity p t x₀ = survivalProb p 0 x₀ - survivalProb p T x₀ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont.neg
    (fun t ht ↦ (hdiff t ht).hasDerivAt.neg) hint
  change ∫ t in (0 : ℝ)..T, fptDensity p t x₀ =
    -survivalProb p T x₀ - (-survivalProb p 0 x₀) at h
  linarith

/-- Normalization condition (`draft-njp-3.tex` line 250): if $S(0 \mid x_0) = 1$ and
$\lim_{t \to \infty} S(t \mid x_0) = 0$, then $\lim_{T \to \infty} \int_0^T f(t \mid x_0)\,dt =
  1$. -/
theorem tendsto_integral_fptDensity_one
    {p : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hS0 : survivalProb p 0 x₀ = 1)
    (hS_top : Tendsto (fun t ↦ survivalProb p t x₀) atTop (𝓝 0))
    (hcont : ∀ T ≥ 0, ContinuousOn (fun τ ↦ survivalProb p τ x₀) (Icc 0 T))
    (hdiff : ∀ T ≥ 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun τ ↦ survivalProb p τ x₀) t)
    (hint : ∀ T ≥ 0, IntervalIntegrable (fun t ↦ fptDensity p t x₀) volume 0 T) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, fptDensity p t x₀) atTop (𝓝 1) := by
  refine (by simpa using tendsto_const_nhds.sub hS_top :
    Tendsto (fun T ↦ 1 - survivalProb p T x₀) atTop (𝓝 1)).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral_fptDensity_eq hT (hcont T hT) (hdiff T hT) (hint T hT), hS0]

/-- Laplace transform (`eq:FPT-dist` $\to$ `eq:GMF`, line 275): for $s > 0$, if $f(0 \mid x_0) = 0$,
$e^{-st} f(t \mid x_0) \to 0$ as $t \to \infty$, and $f$ satisfies `eq:FPT-dist`, then
$\phi(s \mid x_0)$ satisfies $s \phi(s \mid x_0) = \partial_{x_0}^2 \phi(s \mid x_0) -
\alpha(x_0)^2 [\phi(s \mid x_0) - \phi(s \mid 0)]$. -/
theorem fptMGF_backward_eq
    {αPlus αMinus s x₀ r : ℝ} {f f_t f_x f_xx : ℝ → ℝ → ℝ} {bx bxx : ℝ → ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hf0 : f 0 x₀ = 0)
    (hf_cont0 : ContinuousWithinAt (fun t ↦ f t x₀) (Ici 0) 0)
    (hf_deriv_t : ∀ t ∈ Ioi 0, HasDerivAt (fun τ ↦ f τ x₀) (f_t t x₀) t)
    (hf_int_x₀ : IntegrableOn (fun t ↦ f t x₀) (Ioi 0))
    (hf_int_0 : IntegrableOn (fun t ↦ f t 0) (Ioi 0))
    (hft_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f_t t x₀) (Ioi 0))
    (hf_top : Tendsto (fun t ↦ Real.exp (-s * t) * f t x₀) atTop (𝓝 0))
    (hf_int_y : ∀ y ∈ Metric.ball x₀ r,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * f t y) (Ioi 0))
    (hfx_int_y : ∀ y ∈ Metric.ball x₀ r,
      IntegrableOn (fun t ↦ Real.exp (-s * t) * f_x t y) (Ioi 0))
    (hfxx_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-s * t) * f_xx t x₀)
      (volume.restrict (Ioi 0)))
    (hbx_int : IntegrableOn bx (Ioi 0)) (hbxx_int : IntegrableOn bxx (Ioi 0))
    (hbx : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r, ‖Real.exp (-s * t) * f_x t y‖ ≤ bx t)
    (hbxx : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r, ‖Real.exp (-s * t) * f_xx t y‖ ≤ bxx t)
    (hdx : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r, HasDerivAt (f t) (f_x t y) y)
    (hdxx : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r, HasDerivAt (f_x t) (f_xx t y) y)
    (hf_eq : ∀ t ∈ Ioi (0 : ℝ),
      f_t t x₀ = f_xx t x₀ - dimensionlessRate αPlus αMinus x₀ ^ 2 * (f t x₀ - f t 0)) :
    s * fptMGF f s x₀ =
      deriv (deriv (fptMGF f s)) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (fptMGF f s x₀ - fptMGF f s 0) := by
  have hint_exp_mul : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioi 0) →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0) := fun {g} hg ↦ by
    refine hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (mem_Ioi.mp ht).le)
  have hexp_f_int := hint_exp_mul hf_int_x₀
  have hexp_f0_int := hint_exp_mul hf_int_0
  have hibp : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f_t t x₀ = s * fptMGF f s x₀ := by
    have hcont : ContinuousWithinAt (fun t ↦ Real.exp (-s * t) * f t x₀) (Ici 0) 0 :=
      (Continuous.continuousWithinAt (by fun_prop)).mul hf_cont0
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun τ ↦ Real.exp (-s * τ) * f τ x₀)
          (Real.exp (-s * t) * f_t t x₀ - s * (Real.exp (-s * t) * f t x₀)) t := fun t ht ↦ by
      have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-s * τ)) (-s * Real.exp (-s * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
      exact (hexp_d.mul (hf_deriv_t t ht)).congr_deriv (by ring)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      (hft_int.sub (hexp_f_int.const_mul s)) hf_top
    rw [integral_sub hft_int (hexp_f_int.const_mul s), integral_const_mul] at hftc
    simp only [mul_zero, Real.exp_zero, hf0, sub_zero] at hftc
    rw [fptMGF_apply]; linarith
  have hd_space : deriv (deriv (fptMGF f s)) x₀ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f_xx t x₀ := by
    rw [show fptMGF f s = fun y ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t y from
      funext fun y ↦ fptMGF_apply f s y]
    refine deriv_deriv_integral_of_dominated hr hf_int_y hfx_int_y hfxx_meas hbx_int hbxx_int
      hbx hbxx
      (hdx.mono fun t ht y hy ↦ (ht y hy).const_mul (Real.exp (-s * t)))
      (hdxx.mono fun t ht y hy ↦ (ht y hy).const_mul (Real.exp (-s * t)))
  have hexp_fxx_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f_xx t x₀) (Ioi 0) :=
    IntegrableOn.congr_fun
      (hft_int.add ((hexp_f_int.sub hexp_f0_int).const_mul (dimensionlessRate αPlus αMinus x₀ ^ 2)))
      (fun t ht ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hf_eq t ht]; ring)
      measurableSet_Ioi
  have h_congr : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f_t t x₀ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f_xx t x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 *
          (Real.exp (-s * t) * f t x₀ - Real.exp (-s * t) * f t 0) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hf_eq t ht]; ring
  have h_sub1 := integral_sub hexp_fxx_int
    ((hexp_f_int.sub hexp_f0_int).const_mul (dimensionlessRate αPlus αMinus x₀ ^ 2))
  have h_cmul : ∫ t in Ioi (0 : ℝ), dimensionlessRate αPlus αMinus x₀ ^ 2 *
      (Real.exp (-s * t) * f t x₀ - Real.exp (-s * t) * f t 0) =
      dimensionlessRate αPlus αMinus x₀ ^ 2 *
        ∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) * f t x₀ - Real.exp (-s * t) * f t 0) :=
    integral_const_mul _ _
  have h_sub2 := integral_sub hexp_f_int hexp_f0_int
  dsimp only [Pi.sub_apply] at h_sub1 h_sub2
  rw [← hibp, h_congr, h_sub1, h_cmul, h_sub2, hd_space]
  simp_rw [fptMGF_apply]

/-- End-to-end derivation (`eq:backward-adim` $\to$ `eq:FPT-dist` $\to$
`eq:def_surv`/`eq:def_FPTdist` $\to$ `eq:GMF`, lines 225–280 and 501): given a time-homogeneous
propagator $P(x, t \mid x_0, t_0) = p(x, t - t_0 \mid x_0)$ satisfying the inhomogeneous backward
equation (`eq:backward-adim`), $p$ satisfies `eq:FPT-dist`, the survival probability `S` and FPT
distribution `f` satisfy `eq:FPT-dist`, $\int_0^T f(t \mid x_0)\,dt = S(0 \mid x_0) -
S(T \mid x_0) \to 1$, and the Laplace transform `fptMGF f s` satisfies `eq:GMF`. -/
theorem backwardEquation_homogeneous_fpt
    {αPlus αMinus x t x₀ t₀ s r δ r_f : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {p p_t p_x p_xx : ℝ → ℝ → ℝ → ℝ}
    {f_t f_x f_xx : ℝ → ℝ → ℝ} {bt bx bxx bx_f bxx_f : ℝ → ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hr : 0 < r) (hr_f : 0 < r_f)
    (hhom : ∀ x' t' t₀' y, P x' t' y t₀' = p x' (t' - t₀') y)
    (hp_diff : DifferentiableAt ℝ (fun τ ↦ p x τ x₀) (t - t₀))
    (hback :
      -deriv (fun t₀' ↦ P x t x₀ t₀') t₀ =
        deriv (deriv (fun y ↦ P x t y t₀)) x₀ -
          dimensionlessRate αPlus αMinus x₀ ^ 2 * (P x t x₀ t₀ - P x t 0 t₀))
    (hp_int_t : ∀ τ ∈ Metric.ball (t - t₀) δ, IntegrableOn (fun y ↦ p y τ x₀) (Iic 1))
    (hp_int_0 : ∀ τ ∈ Metric.ball (t - t₀) δ, IntegrableOn (fun y ↦ p y τ 0) (Iic 1))
    (hp_int_y : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ y ∈ Metric.ball x₀ r,
      IntegrableOn (fun z ↦ p z τ y) (Iic 1))
    (hpx_int_y : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ y ∈ Metric.ball x₀ r,
      IntegrableOn (fun z ↦ p_x z τ y) (Iic 1))
    (hpt_meas : ∀ τ ∈ Metric.ball (t - t₀) δ,
      AEStronglyMeasurable (fun z ↦ p_t z τ x₀) (volume.restrict (Iic 1)))
    (hpxx_meas : ∀ τ ∈ Metric.ball (t - t₀) δ,
      AEStronglyMeasurable (fun z ↦ p_xx z τ x₀) (volume.restrict (Iic 1)))
    (hbt_int : IntegrableOn bt (Iic 1)) (hbx_int : IntegrableOn bx (Iic 1))
    (hbxx_int : IntegrableOn bxx (Iic 1))
    (hbt : ∀ᵐ z ∂(volume.restrict (Iic 1)), ∀ τ ∈ Metric.ball (t - t₀) δ, ‖p_t z τ x₀‖ ≤ bt z)
    (hbx : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ᵐ z ∂(volume.restrict (Iic 1)),
      ∀ y ∈ Metric.ball x₀ r, ‖p_x z τ y‖ ≤ bx z)
    (hbxx : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ᵐ z ∂(volume.restrict (Iic 1)),
      ∀ y ∈ Metric.ball x₀ r, ‖p_xx z τ y‖ ≤ bxx z)
    (hdt : ∀ᵐ z ∂(volume.restrict (Iic 1)), ∀ τ ∈ Metric.ball (t - t₀) δ,
      HasDerivAt (fun τ' ↦ p z τ' x₀) (p_t z τ x₀) τ)
    (hdx : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ᵐ z ∂(volume.restrict (Iic 1)),
      ∀ y ∈ Metric.ball x₀ r, HasDerivAt (p z τ) (p_x z τ y) y)
    (hdxx : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ᵐ z ∂(volume.restrict (Iic 1)),
      ∀ y ∈ Metric.ball x₀ r, HasDerivAt (p_x z τ) (p_xx z τ y) y)
    (hp_eq : ∀ τ ∈ Metric.ball (t - t₀) δ, ∀ z ∈ Iic (1 : ℝ),
      p_t z τ x₀ = p_xx z τ x₀ - dimensionlessRate αPlus αMinus x₀ ^ 2 * (p z τ x₀ - p z τ 0))
    (hS_c3 : ContDiffAt ℝ 3 (Function.uncurry (survivalProb p)) (t - t₀, x₀))
    (hS0_diff : DifferentiableAt ℝ (fun τ ↦ survivalProb p τ 0) (t - t₀))
    (hS0 : survivalProb p 0 x₀ = 1)
    (hS_top : Tendsto (fun τ ↦ survivalProb p τ x₀) atTop (𝓝 0))
    (hS_cont : ∀ T ≥ 0, ContinuousOn (fun τ ↦ survivalProb p τ x₀) (Icc 0 T))
    (hS_diff : ∀ T ≥ 0, ∀ τ ∈ Ioo 0 T, DifferentiableAt ℝ (fun τ' ↦ survivalProb p τ' x₀) τ)
    (hf_int_I : ∀ T ≥ 0, IntervalIntegrable (fun τ ↦ fptDensity p τ x₀) volume 0 T)
    (hf0 : fptDensity p 0 x₀ = 0)
    (hf_cont0 : ContinuousWithinAt (fun τ ↦ fptDensity p τ x₀) (Ici 0) 0)
    (hf_deriv_t : ∀ τ ∈ Ioi 0, HasDerivAt (fun τ' ↦ fptDensity p τ' x₀) (f_t τ x₀) τ)
    (hf_int_x₀ : IntegrableOn (fun τ ↦ fptDensity p τ x₀) (Ioi 0))
    (hf_int_0 : IntegrableOn (fun τ ↦ fptDensity p τ 0) (Ioi 0))
    (hft_int : IntegrableOn (fun τ ↦ Real.exp (-s * τ) * f_t τ x₀) (Ioi 0))
    (hf_top : Tendsto (fun τ ↦ Real.exp (-s * τ) * fptDensity p τ x₀) atTop (𝓝 0))
    (hf_int_y : ∀ y ∈ Metric.ball x₀ r_f,
      IntegrableOn (fun τ ↦ Real.exp (-s * τ) * fptDensity p τ y) (Ioi 0))
    (hfx_int_y : ∀ y ∈ Metric.ball x₀ r_f,
      IntegrableOn (fun τ ↦ Real.exp (-s * τ) * f_x τ y) (Ioi 0))
    (hfxx_meas : AEStronglyMeasurable (fun τ ↦ Real.exp (-s * τ) * f_xx τ x₀)
      (volume.restrict (Ioi 0)))
    (hbx_f_int : IntegrableOn bx_f (Ioi 0)) (hbxx_f_int : IntegrableOn bxx_f (Ioi 0))
    (hbx_f : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r_f, ‖Real.exp (-s * τ) * f_x τ y‖ ≤ bx_f τ)
    (hbxx_f : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r_f, ‖Real.exp (-s * τ) * f_xx τ y‖ ≤ bxx_f τ)
    (hdx_f : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r_f, HasDerivAt (fptDensity p τ) (f_x τ y) y)
    (hdxx_f : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∀ y ∈ Metric.ball x₀ r_f, HasDerivAt (f_x τ) (f_xx τ y) y)
    (hf_eq_all : ∀ τ ∈ Ioi (0 : ℝ),
      f_t τ x₀ = f_xx τ x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (fptDensity p τ x₀ - fptDensity p τ 0)) :
    (deriv (fun τ ↦ p x τ x₀) (t - t₀) =
      deriv (deriv (p x (t - t₀))) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 * (p x (t - t₀) x₀ - p x (t - t₀) 0)) ∧
    (deriv (fun τ ↦ survivalProb p τ x₀) (t - t₀) =
      deriv (deriv (survivalProb p (t - t₀))) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 *
          (survivalProb p (t - t₀) x₀ - survivalProb p (t - t₀) 0)) ∧
    (deriv (fun τ ↦ fptDensity p τ x₀) (t - t₀) =
      deriv (deriv (fptDensity p (t - t₀))) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 *
          (fptDensity p (t - t₀) x₀ - fptDensity p (t - t₀) 0)) ∧
    (∀ T ≥ 0, ∫ τ in (0 : ℝ)..T, fptDensity p τ x₀ = survivalProb p 0 x₀ - survivalProb p T x₀) ∧
    Tendsto (fun T ↦ ∫ τ in (0 : ℝ)..T, fptDensity p τ x₀) atTop (𝓝 1) ∧
    (s * fptMGF (fptDensity p) s x₀ =
      deriv (deriv (fptMGF (fptDensity p) s)) x₀ -
        dimensionlessRate αPlus αMinus x₀ ^ 2 *
          (fptMGF (fptDensity p) s x₀ - fptMGF (fptDensity p) s 0)) := by
  have hS_eq : ∀ τ ∈ Metric.ball (t - t₀) δ,
      deriv (fun τ' ↦ survivalProb p τ' x₀) τ =
        deriv (deriv (survivalProb p τ)) x₀ -
          dimensionlessRate αPlus αMinus x₀ ^ 2 * (survivalProb p τ x₀ - survivalProb p τ 0) :=
    fun τ hτ ↦ by
      rcases Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hτ) with ⟨δ', hδ', hsub⟩
      exact survivalProb_backward_eq hδ' hr (fun σ hσ ↦ hp_int_t σ (hsub hσ)) (hp_int_0 τ hτ)
        (hp_int_y τ hτ) (hpx_int_y τ hτ) (hpt_meas τ hτ) (hpxx_meas τ hτ) hbt_int hbx_int
        hbxx_int (by filter_upwards [hbt] with z hz σ hσ; exact hz σ (hsub hσ))
        (hbx τ hτ) (hbxx τ hτ) (by filter_upwards [hdt] with z hz σ hσ; exact hz σ (hsub hσ))
        (hdx τ hτ) (hdxx τ hτ) (hp_eq τ hτ)
  exact ⟨homogeneous_backward_eq (fun t₀' y ↦ hhom x t t₀' y) hp_diff hback,
    hS_eq (t - t₀) (Metric.mem_ball_self hδ),
    fptDensity_backward_eq_of_survival (Eventually.mono (Metric.ball_mem_nhds (t - t₀) hδ) hS_eq)
      hS_c3 hS0_diff,
    fun T hT ↦ intervalIntegral_fptDensity_eq hT (hS_cont T hT) (hS_diff T hT) (hf_int_I T hT),
    tendsto_integral_fptDensity_one hS0 hS_top hS_cont hS_diff hf_int_I,
    fptMGF_backward_eq hs hr_f hf0 hf_cont0 hf_deriv_t hf_int_x₀ hf_int_0 hft_int
      hf_top hf_int_y hfx_int_y hfxx_meas hbx_f_int hbxx_f_int hbx_f hbxx_f hdx_f hdxx_f hf_eq_all⟩

end Papers.arxiv_2305_14245
