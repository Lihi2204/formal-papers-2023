module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.TimeZeroWeakDivCurl
public import Papers.arxiv_2305_15356.TimeZeroHalfImpulse
public import Papers.arxiv_2305_15356.SlitEulerLemma

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Density

/-!
# Main Weak Inhomogeneous 2D Euler Theorems for Time-Zero Limits of Kaden's Spirals

Formalization under standard Lean axioms of the two main theorems and necessity corollaries of
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`, Section 1 and Section 3):

* **Theorem 1.1 (`\label{tw_2/3}`, `\eqref{Euler_2/3}`)**: At $\mu = 2/3$ ($\alpha = 1/2$), the
  time-zero limit velocity field $v_{1/2}$ is locally $L^2$-integrable, distributionally
  divergence-free (`timeZeroVelocity_weak_div_zero`), satisfies $\mathrm{curl}\,v_{1/2} = \omega_0$
  (`timeZeroVelocity_weak_curl_eq`), and satisfies the inhomogeneous weak steady 2D Euler equation
  $(v \cdot \nabla) v + \nabla p = -Y \delta_{(0, 0)}$
  (`timeZeroVelocity_half_convectiveWeakPairing`, `timeZeroVelocity_half_distributional_euler`,
  `timeZeroVelocity_two_thirds_distributional_euler`), where
  $Y = (-\frac{\pi}{16}, 0) \ne 0$ is `timeZeroOriginImpulse`. Because $Y \ne 0$, $v_{1/2}$ is not
  a weak solution to the homogeneous steady 2D Euler equations
  (`timeZeroVelocity_half_not_isWeakSteadyEuler`,
  `timeZeroVelocity_two_thirds_not_isWeakSteadyEuler`), demonstrating the necessity of spherical
  $L^2$ average decay at the origin.
* **Theorem 1.2 (`\label{tw_wieksze}`, `\eqref{Euler_wieksze}`)**: For $\mu \in (2/3, 1)$
  ($\alpha \in (1/2, 1)$), $v_\alpha$ satisfies the inhomogeneous weak steady 2D Euler equation
  $(v \cdot \nabla) v + \nabla p = (-v_2^+, 0) \omega_0$ along the half-line slit $\Sigma$
  (`timeZeroVelocity_convectiveWeakPairing`, `timeZeroVelocity_distributional_euler`,
  `timeZeroVelocity_distributional_euler_measure`,
  `timeZeroVelocity_mu_gt_two_thirds_distributional_euler`). Because $v_2^+ < 0$ along
  $(0, \infty)$, $v_\alpha$ is not a weak solution to the homogeneous steady 2D Euler equations
  (`timeZeroVelocity_not_isWeakSteadyEuler`,
  `timeZeroVelocity_mu_gt_two_thirds_not_isWeakSteadyEuler`), demonstrating the necessity of the
  normal velocity matching condition $v_2^+ = 0$.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{tw_2/3}`, `\eqref{Euler_2/3}`), proved in Section 3:
  `timeZeroVelocity_half_convectiveWeakPairing`, `timeZeroVelocity_half_distributional_euler`,
  `timeZeroVelocity_two_thirds_distributional_euler`, `timeZeroVelocity_half_not_isWeakSteadyEuler`,
  `timeZeroVelocity_two_thirds_not_isWeakSteadyEuler`,
  `timeZeroVelocity_half_paper_sign_counterexample`.
* Section 1, Theorem 1.2 (`\label{tw_wieksze}`, `\eqref{Euler_wieksze}`), proved in Section 3:
  `timeZeroVelocity_convectiveWeakPairing`, `timeZeroVelocity_distributional_euler`,
  `timeZeroVelocity_distributional_euler_measure`,
  `timeZeroVelocity_mu_gt_two_thirds_distributional_euler`,
  `timeZeroVelocity_not_isWeakSteadyEuler`,
  `timeZeroVelocity_mu_gt_two_thirds_not_isWeakSteadyEuler`.

## Formalization notes

In Theorem 1.1 (`\label{tw_2/3}`, `\eqref{Euler_2/3}` at `main.tex:150`), the paper prints
$(v \cdot \nabla) v + \nabla p = +Y \delta_{(0,0)}$, omitting the minus sign arising from
integrating $(v \cdot \nabla) v \cdot \phi = -\sum_{i,j} v_i v_j \partial_i \phi_j$ by parts
(since $\int_{\mathbb{R}^2} \sum_{i,j} v_i v_j \partial_i \phi_j\,dx = +\langle Y, \phi(0) \rangle$
for divergence-free $\phi$, the distributional steady Euler operator satisfies
$(v \cdot \nabla) v + \nabla p = -Y \delta_{(0,0)}$). This sign discrepancy is verified directly by
`timeZeroVelocity_half_paper_sign_counterexample` (see `README.md` `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval Real ENNReal

/-! ### Slit symmetry, principal-value helpers, and explicit divergence-free bump field -/

private lemma norm_timeZeroVPlus_eq_norm_timeZeroVMinus (α s : ℝ) :
    ‖timeZeroVPlus α s‖ = ‖timeZeroVMinus α s‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [timeZeroVPlus_apply_zero, timeZeroVPlus_apply_one,
    timeZeroVMinus_apply_zero, timeZeroVMinus_apply_one]
  ring

private lemma timeZeroVPlus_half_apply_one {s : ℝ} (hs : 0 < s) :
    timeZeroVPlus (1 / 2) s 1 = 0 := by
  rw [timeZeroVPlus_apply_one, cauchyPVPos_timeZero_vertical_scale (by norm_num) (by norm_num) hs,
    cauchyPV_rpow_one_sub_eq_zero, mul_zero, mul_zero]

private lemma timeZeroVPlus_apply_one_lt_zero {α s : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (hs : 0 < s) : timeZeroVPlus α s 1 < 0 := by
  rw [timeZeroVPlus_apply_one,
    cauchyPVPos_timeZero_vertical_scale (by linarith) hα1 hs]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hs _)
      (cauchyPV_rpow_one_sub_lt_zero hα_half hα1))

private lemma circleMap_one_not_mem_halfLineSlit_aux {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 2 * Real.pi) :
    ofComplex (circleMap 0 1 θ) ∉ halfLineSlit := by
  rw [ofComplex_mem_halfLineSlit_iff, mem_halfLineSlitC_iff]
  rintro ⟨hre, him⟩
  have hcircle : circleMap 0 1 θ = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by simp [circleMap]
  rw [hcircle, Complex.exp_ofReal_mul_I_re] at hre
  rw [hcircle, Complex.exp_ofReal_mul_I_im] at him
  have hcos : Real.cos θ = 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [him] at hsq
    nlinarith
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, rfl⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left hθ0 Real.two_pi_pos.le
  have hk1 : k < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) Real.two_pi_pos.le
  omega

private lemma tendsto_setIntegral_Ioi_zero_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ ∫ s in Ioi r, f s) (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, f s)) := by
  have hev_eq :
      (fun r : ℝ ↦ ∫ s in Ioi r, f s) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ), (Ioi r).indicator f s := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hr.le)]
  rw [tendsto_congr' hev_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hf.norm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s (hs : 0 < s) ↦ (tendsto_const_nhds (x := f s)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs)] with r hrs
  exact (indicator_of_mem (mem_Ioi.mpr hrs) f).symm

private def slitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def slitStreamFunction : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  ⟨fun x ↦ -(x 1) * slitBump (x 0) * slitBump (x 1),
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg).mul
      (slitBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
      (slitBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) (by
      intro x hx
      rw [Function.mem_support, mul_ne_zero_iff, mul_ne_zero_iff] at hx
      have hx0 : x 0 ∈ Function.support (slitBump : ℝ → ℝ) := hx.1.2
      have hx1 : x 1 ∈ Function.support (slitBump : ℝ → ℝ) := hx.2
      rw [slitBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx0 hx1
      dsimp [slitBump] at hx0 hx1
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
      nlinarith [norm_nonneg x]),
    fun _ _ ↦ trivial⟩

private def slitBumpTestField :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)) :=
  perpGrad2DTestField slitStreamFunction

private lemma slitBumpTestField_div_zero (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv
      (slitBumpTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 :=
  pointwiseDiv_perpGrad2DTestField_eq_zero slitStreamFunction x

private lemma slitBumpTestField_apply_slit (s : ℝ) :
    (slitBumpTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] =
      !₂[slitBump s, 0] := by
  have he0 : ∀ t : ℝ, (!₂[s, 0] + t • EuclideanSpace.single (0 : Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2)) 1 = 0 := fun t ↦ by simp
  have hzero_line : (fun t : ℝ ↦
      (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ)
        (!₂[s, 0] + t • EuclideanSpace.single (0 : Fin 2) 1)) = fun _ ↦ 0 := by
    ext t
    change -((!₂[s, 0] + t • EuclideanSpace.single (0 : Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2)) 1) * _ * _ = 0
    rw [he0 t]
    simp
  have hd0 : fderiv ℝ (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0]
      (EuclideanSpace.single 0 1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ !₂[s, 0] + t • EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) 1)).const_add !₂[s, 0]
    have hfd : HasFDerivAt (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fderiv ℝ (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0])
        (!₂[s, 0] + (0 : ℝ) • EuclideanSpace.single 0 1) := by
      simpa using (slitStreamFunction.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt
    have hcomp := (hfd.comp_hasDerivAt 0 hline).deriv
    rw [Function.comp_def, hzero_line] at hcomp
    simpa using hcomp.symm
  have he1_0 : ∀ t : ℝ, (!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2)) 0 = s := fun t ↦ by simp
  have he1_1 : ∀ t : ℝ, (!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2)) 1 = t := fun t ↦ by simp
  have hev1 : (fun t : ℝ ↦
      (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ)
        (!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ -(slitBump s) * t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    have hmem : t ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨ht.1.le, ht.2.le⟩
    have hb : slitBump t = 1 := slitBump.one_of_mem_closedBall hmem
    change -((!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2)) 1) *
      slitBump ((!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
        EuclideanSpace ℝ (Fin 2)) 0) *
      slitBump ((!₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1 :
        EuclideanSpace ℝ (Fin 2)) 1) = -(slitBump s) * t
    rw [he1_0 t, he1_1 t, hb]
    ring
  have hd1 : fderiv ℝ (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0]
      (EuclideanSpace.single 1 1) = -slitBump s := by
    have hline : HasDerivAt (fun t : ℝ ↦ !₂[s, 0] + t • EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) 1)).const_add !₂[s, 0]
    have hfd : HasFDerivAt (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fderiv ℝ (slitStreamFunction : EuclideanSpace ℝ (Fin 2) → ℝ) !₂[s, 0])
        (!₂[s, 0] + (0 : ℝ) • EuclideanSpace.single 1 1) := by
      simpa using (slitStreamFunction.contDiff.differentiable (by simp) !₂[s, 0]).hasFDerivAt
    have hcomp := (hfd.comp_hasDerivAt 0 hline).deriv
    have hderiv_eq :
        deriv (⇑slitStreamFunction ∘ fun t : ℝ ↦ !₂[s, 0] + t • EuclideanSpace.single 1 1) 0 =
        deriv (fun t : ℝ ↦ -(slitBump s) * t) 0 :=
      hev1.deriv_eq
    have hlin : HasDerivAt (fun t : ℝ ↦ -(slitBump s) * t) (-slitBump s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-slitBump s))
    rw [hderiv_eq, hlin.deriv] at hcomp
    exact hcomp.symm
  apply euclideanFinTwo_ext
  · simp [slitBumpTestField, perpGrad2DTestField_apply, TauCeti.PDE.perpGrad2D_apply_zero,
      gradient_apply_one, hd1]
  · simp [slitBumpTestField, perpGrad2DTestField_apply, TauCeti.PDE.perpGrad2D_apply_one,
      gradient_apply_zero, hd0]

private lemma slitBumpTestField_zero :
    (slitBumpTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 =
      !₂[(1 : ℝ), 0] := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[(0 : ℝ), 0] :=
    euclideanFinTwo_ext rfl rfl
  rw [h0, slitBumpTestField_apply_slit 0,
    slitBump.one_of_mem_closedBall (by simp [slitBump])]

/-! ### Theorem 1.1: Critical exponent $\alpha = 1/2$ ($\mu = 2/3$) -/

/-- Exact convective weak pairing at the critical exponent $\alpha = 1/2$:
for every divergence-free test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$,
$\int_{\mathbb{R}^2} \sum_{i,j=1}^2 (v_{1/2})_i (v_{1/2})_j \partial_i \phi_j\,dx =
\langle Y, \phi(0) \rangle$,
where $Y = (-\frac{\pi}{16}, 0)$ is `timeZeroOriginImpulse`. -/
theorem timeZeroVelocity_half_convectiveWeakPairing
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    convectiveWeakPairing (timeZeroVelocity (1 / 2)) φ =
      ⟪timeZeroOriginImpulse, φ 0⟫_ℝ := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsheet := timeZeroVelocity_slitVortexSheet hα0 hα1
  have hlim := slit_convectiveWeakPairing_eq hsheet φ hdiv
  have hlim_circ : Tendsto (fun r : ℝ ↦
      circleMomentumFlux (timeZeroVelocity (1 / 2))
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r)
      (𝓝[>] 0) (𝓝 (convectiveWeakPairing (timeZeroVelocity (1 / 2)) φ)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hslit0 : (∫ s in Ioi r,
        ((1 / 2) * (‖timeZeroVPlus (1 / 2) s‖ ^ 2 - ‖timeZeroVMinus (1 / 2) s‖ ^ 2) *
            (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
          ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
            timeZeroVPlus (1 / 2) s - timeZeroVMinus (1 / 2) s⟫_ℝ *
            timeZeroVPlus (1 / 2) s 1)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hs_pos : 0 < s := hr.trans (mem_Ioi.mp hs)
      rw [norm_timeZeroVPlus_eq_norm_timeZeroVMinus (1 / 2) s, sub_self, mul_zero, zero_mul,
        zero_sub, timeZeroVPlus_half_apply_one hs_pos, mul_zero, neg_zero]
    rw [hslit0, add_zero]
  have hcirc_eq : ∀ {r : ℝ}, 0 < r →
      circleMomentumFlux (timeZeroVelocity (1 / 2))
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
        -(1 / 32 : ℝ) *
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (ofComplex (circleMap 0 r θ)) 0 := by
    intro r hr
    rw [circleMomentumFlux_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    set e := ofComplex (circleMap 0 1 θ)
    set x := ofComplex (circleMap 0 r θ)
    have he_not : e ∉ halfLineSlit := circleMap_one_not_mem_halfLineSlit_aux hθ.1 hθ.2
    have hx_smul : x = r • e := by
      have hc : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap]
      dsimp [x, e]
      rw [hc, ofComplex_real_mul]
    have hv_smul : timeZeroVelocity (1 / 2) x =
        (r ^ ((1 / 2 : ℝ) - 1)) • timeZeroVelocity (1 / 2) e := by
      rw [hx_smul]
      exact timeZeroVelocity_smul_pos hα0 hα1 hr he_not
    have hrpow : (r ^ ((1 / 2 : ℝ) - 1)) ^ 2 * r = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne',
        show ((1 / 2 : ℝ) - 1) * ((2 : ℕ) : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]
    have hinner_id :
        (⟪timeZeroVelocity (1 / 2) x, -e⟫_ℝ * ⟪timeZeroVelocity (1 / 2) x, φ x⟫_ℝ -
          (1 / 2 : ℝ) * ‖timeZeroVelocity (1 / 2) x‖ ^ 2 * ⟪-e, φ x⟫_ℝ) * r =
        ⟪((1 / 2 : ℝ) * ‖timeZeroVelocity (1 / 2) e‖ ^ 2) • e -
            ⟪timeZeroVelocity (1 / 2) e, e⟫_ℝ • timeZeroVelocity (1 / 2) e,
          φ x⟫_ℝ := by
      rw [hv_smul, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        inner_neg_right, inner_neg_left, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
        mul_pow, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      linear_combination
        (⟪timeZeroVelocity (1 / 2) e, e⟫_ℝ * ⟪timeZeroVelocity (1 / 2) e, φ x⟫_ℝ -
          (1 / 2 : ℝ) * ‖timeZeroVelocity (1 / 2) e‖ ^ 2 * ⟪e, φ x⟫_ℝ) * (-hrpow)
    rw [hinner_id, timeZeroOriginImpulse_integrand_eq hθ.1 hθ.2, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp; ring
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hcirc_tend : Tendsto (fun r : ℝ ↦
      circleMomentumFlux (timeZeroVelocity (1 / 2))
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r)
      (𝓝[>] 0) (𝓝 ⟪timeZeroOriginImpulse, φ 0⟫_ℝ) := by
    have htarget : ⟪timeZeroOriginImpulse, φ 0⟫_ℝ =
        ∫ _ in Ioo (0 : ℝ) (2 * Real.pi), -(1 / 32 : ℝ) * (φ 0 0) := by
      rw [timeZeroOriginImpulse_eq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [Measure.real, Real.volume_Ioo, smul_eq_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
      ring
    rw [htarget]
    refine Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact (hcirc_eq hr).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 32 : ℝ) * M₀)
      (Eventually.of_forall fun r ↦ ?_)
      (Eventually.of_forall fun r ↦ Eventually.of_forall fun θ ↦ ?_)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · have hcont : Continuous (fun θ : ℝ ↦ -(1 / 32 : ℝ) *
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (ofComplex (circleMap 0 r θ)) 0) := by
        refine continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (φ.continuous.comp (continuous_ofComplex.comp ?_)))
        change Continuous (fun θ : ℝ ↦ circleMap 0 r θ)
        have h : (fun θ : ℝ ↦ circleMap 0 r θ) =
            fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          funext θ; simp [circleMap]
        rw [h]
        fun_prop
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
      exact mul_le_mul_of_nonneg_left
        ((abs_coord_le_norm _ 0).trans ((hM _).trans (le_max_left _ _))) (by norm_num)
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun θ _ ↦ ?_
      have hcirc_0 : Tendsto (fun r : ℝ ↦ ofComplex (circleMap 0 r θ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ ofComplex (circleMap 0 r θ)) := by
          refine continuous_ofComplex.comp ?_
          have h : (fun r : ℝ ↦ circleMap 0 r θ) =
              fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            funext r; simp [circleMap]
          rw [h]
          fun_prop
        have h0 : ofComplex (circleMap 0 0 θ) = 0 := by simp [circleMap]
        simpa [h0] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto (φ 0)).comp
        ((φ.continuous.tendsto 0).comp hcirc_0)).const_mul (-(1 / 32 : ℝ))
  exact tendsto_nhds_unique hlim_circ hcirc_tend

/-- Distributional inhomogeneous steady 2D Euler equation for $v_{1/2}$:
$-\int_{\mathbb{R}^2} \sum_{i,j=1}^2 (v_{1/2})_i (v_{1/2})_j \partial_i \phi_j\,dx =
\langle -Y, \phi(0) \rangle$ for every divergence-free test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$, i.e.
$(v_{1/2} \cdot \nabla) v_{1/2} + \nabla p = -Y \delta_{(0,0)}$ in the sense of distributions. -/
theorem timeZeroVelocity_half_distributional_euler
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    -convectiveWeakPairing (timeZeroVelocity (1 / 2)) φ =
      ⟪-timeZeroOriginImpulse, φ 0⟫_ℝ := by
  rw [timeZeroVelocity_half_convectiveWeakPairing φ hdiv, inner_neg_left]

/-- Exact $\mu = 2/3$ (`kadenExponent (2 / 3) = 1 / 2`) restatement of the inhomogeneous steady 2D
Euler identity: $(v_\alpha \cdot \nabla) v_\alpha + \nabla p = -Y \delta_{(0,0)}$ in
$\mathcal{D}'(\mathbb{R}^2)$ at $\mu = 2/3$. -/
theorem timeZeroVelocity_two_thirds_distributional_euler
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    -convectiveWeakPairing (timeZeroVelocity (kadenExponent (2 / 3))) φ =
      ⟪-timeZeroOriginImpulse, φ 0⟫_ℝ := by
  rw [show kadenExponent (2 / 3) = 1 / 2 by rw [kadenExponent_def]; norm_num]
  exact timeZeroVelocity_half_distributional_euler φ hdiv

/-- Distributional sign counterexample at $\alpha = 1/2$: for the divergence-free bump test vector
field `slitBumpTestField` satisfying `φ 0 = (1, 0)`, the weak Euler operator
`-convectiveWeakPairing (timeZeroVelocity (1 / 2)) φ` equals
$+\frac{\pi}{16} = \langle -Y, \phi(0) \rangle$, whereas the opposite-sign expression
$+Y \delta_{(0,0)}$ evaluates to $-\frac{\pi}{16} = \langle Y, \phi(0) \rangle$. -/
theorem timeZeroVelocity_half_paper_sign_counterexample :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)),
      (∀ x, TauCeti.PDE.pointwiseDiv
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) ∧
      -convectiveWeakPairing (timeZeroVelocity (1 / 2)) φ ≠
        ⟪timeZeroOriginImpulse, φ 0⟫_ℝ := by
  refine ⟨slitBumpTestField, slitBumpTestField_div_zero, ?_⟩
  rw [timeZeroVelocity_half_distributional_euler slitBumpTestField slitBumpTestField_div_zero,
    timeZeroOriginImpulse_eq, slitBumpTestField_zero]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.neg_apply]
  intro h
  have hpi : Real.pi / 16 = -(Real.pi / 16) := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h
  linarith [Real.pi_pos]

/-- Non-Euler corollary at the critical exponent $\alpha = 1/2$: $v_{1/2}$ is not a
weak solution to the homogeneous steady 2D Euler equations because the origin impulse
$Y = (-\frac{\pi}{16}, 0)$ is nonzero. -/
theorem timeZeroVelocity_half_not_isWeakSteadyEuler :
    ¬ IsWeakSteadyEuler (timeZeroVelocity (1 / 2)) := by
  intro heuler
  have hconv := (isWeakSteadyEuler_iff _).mp heuler |>.2.1 slitBumpTestField
    slitBumpTestField_div_zero
  rw [timeZeroVelocity_half_convectiveWeakPairing slitBumpTestField slitBumpTestField_div_zero,
    timeZeroOriginImpulse_eq, slitBumpTestField_zero, PiLp.inner_apply, Fin.sum_univ_two] at hconv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    mul_zero, add_zero] at hconv
  linarith [Real.pi_pos]

/-- Exact $\mu = 2/3$ restatement of `timeZeroVelocity_half_not_isWeakSteadyEuler`. -/
theorem timeZeroVelocity_two_thirds_not_isWeakSteadyEuler :
    ¬ IsWeakSteadyEuler (timeZeroVelocity (kadenExponent (2 / 3))) := by
  rw [show kadenExponent (2 / 3) = 1 / 2 by rw [kadenExponent_def]; norm_num]
  exact timeZeroVelocity_half_not_isWeakSteadyEuler

/-! ### Theorem 1.2: Subcritical exponents $\alpha \in (1/2, 1)$ ($\mu \in (2/3, 1)$) -/

private lemma integrableOn_timeZero_slitFlux {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    IntegrableOn (fun s : ℝ ↦
        α * s ^ (α - 1) * timeZeroVPlus α s 1 *
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0)
      (Ioi (0 : ℝ)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp
    φ.hasCompactSupport.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_R : tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⊆
      Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let C_pv : ℝ := (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1
  have hcongr_pos : ∀ s : ℝ, 0 < s →
      α * s ^ (α - 1) * timeZeroVPlus α s 1 *
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 =
      (α * C_pv) * s ^ (2 * α - 2) *
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 := by
    intro s hs
    rw [timeZeroVPlus_apply_one, cauchyPVPos_timeZero_vertical_scale hα0 hα1 hs]
    have hrpow : s ^ (α - 1) * s ^ (α - 1) = s ^ (2 * α - 2) := by
      rw [← Real.rpow_add hs]
      congr 1; ring
    dsimp [C_pv]
    calc α * s ^ (α - 1) *
          (α / (2 * Real.pi) * (s ^ (α - 1) *
            cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1)) * φ !₂[s, 0] 0
        = α * (α / (2 * Real.pi) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1) *
            (s ^ (α - 1) * s ^ (α - 1)) * φ !₂[s, 0] 0 := by ring
      _ = α * (α / (2 * Real.pi) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1) *
            s ^ (2 * α - 2) * φ !₂[s, 0] 0 := by rw [hrpow]
  rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
  refine IntegrableOn.union ?_ ?_
  · have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := 2 * α - 2)
      (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le] at hi
    refine (hi.const_mul (α * |C_pv| * M)).mono' ?_ ?_
    · have hc : ContinuousOn (fun s : ℝ ↦ (α * C_pv) * s ^ (2 * α - 2) *
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0) (Ioc 0 R) := by
        refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ (hs : _ ∈ Ioc 0 R) ↦ Or.inl hs.1.ne')).mul ?_
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (φ.continuous.comp continuous_slitEmbed)).continuousOn
      have haesm := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioc
      refine haesm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hcongr_pos s hs.1).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hcongr_pos s hs.1, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hα0,
        abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      have hφ_le : |(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0| ≤ M :=
        (abs_coord_le_norm _ 0).trans ((hM₀ _).trans (le_max_left _ _))
      calc α * |C_pv| * s ^ (2 * α - 2) * |φ !₂[s, 0] 0|
          ≤ α * |C_pv| * s ^ (2 * α - 2) * M :=
            mul_le_mul_of_nonneg_left hφ_le
              (mul_nonneg (mul_nonneg hα0.le (abs_nonneg _)) (Real.rpow_nonneg hs.1.le _))
        _ = α * |C_pv| * M * s ^ (2 * α - 2) := by ring
  · refine (integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun
      (fun s (hs : R < s) ↦ ?_) measurableSet_Ioi
    have hnot : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      intro hmem
      have hb := htsupp_R hmem
      rw [Metric.mem_ball, dist_zero_right, norm_finTwo_fst,
        abs_of_nonneg (hR_pos.trans hs).le] at hb
      linarith
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- Exact convective weak pairing for $\alpha \in (1/2, 1)$:
for every divergence-free test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$,
$\int_{\mathbb{R}^2} \sum_{i,j=1}^2 (v_\alpha)_i (v_\alpha)_j \partial_i \phi_j\,dx =
\int_0^\infty \alpha s^{\alpha - 1} (v_\alpha^+)_2(s) \phi_1(s, 0)\,ds$. -/
theorem timeZeroVelocity_convectiveWeakPairing {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    convectiveWeakPairing (timeZeroVelocity α) φ =
      ∫ s in Ioi (0 : ℝ), α * s ^ (α - 1) * timeZeroVPlus α s 1 *
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 := by
  have hα0 : 0 < α := by linarith
  have hsheet := timeZeroVelocity_slitVortexSheet hα0 hα1
  have hlim := slit_convectiveWeakPairing_eq hsheet φ hdiv
  have hcirc_zero := tendsto_circleMomentumFlux_zero_of_decay hsheet
    (timeZeroVelocity_circle_l2_tendsto_zero hα_half hα1) φ
  have hslit_lim :=
    tendsto_setIntegral_Ioi_zero_of_integrableOn (integrableOn_timeZero_slitFlux hα_half hα1 φ)
  have hsum := hcirc_zero.add hslit_lim
  rw [zero_add] at hsum
  have hcongr : (fun r : ℝ ↦
      circleMomentumFlux (timeZeroVelocity α)
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
        ∫ s in Ioi r,
          ((1 / 2) * (‖timeZeroVPlus α s‖ ^ 2 - ‖timeZeroVMinus α s‖ ^ 2) *
              (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
            ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
              timeZeroVPlus α s - timeZeroVMinus α s⟫_ℝ * timeZeroVPlus α s 1)) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦
        circleMomentumFlux (timeZeroVelocity α)
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
          ∫ s in Ioi r, α * s ^ (α - 1) * timeZeroVPlus α s 1 *
            (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [norm_timeZeroVPlus_eq_norm_timeZeroVMinus α s, sub_self, mul_zero, zero_mul, zero_sub,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, timeZeroVPlus_apply_zero, timeZeroVMinus_apply_zero,
      timeZeroVPlus_apply_one, timeZeroVMinus_apply_one, RCLike.inner_apply, conj_trivial]
    ring
  exact tendsto_nhds_unique (hlim.congr' hcongr) hsum

/-- Distributional inhomogeneous steady 2D Euler equation for $\alpha \in (1/2, 1)$: for every
divergence-free test vector field $\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$,
$-\int_{\mathbb{R}^2} \sum_{i,j=1}^2 (v_\alpha)_i (v_\alpha)_j \partial_i \phi_j\,dx =
\int_0^\infty \langle (-v_{\alpha,2}^+(s), 0), \phi(s, 0) \rangle \alpha s^{\alpha - 1}\,ds$. -/
theorem timeZeroVelocity_distributional_euler {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    -convectiveWeakPairing (timeZeroVelocity α) φ =
      ∫ s in Ioi (0 : ℝ),
        ⟪(!₂[-(timeZeroVPlus α s 1), 0] : EuclideanSpace ℝ (Fin 2)),
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0]⟫_ℝ *
          (α * s ^ (α - 1)) := by
  rw [timeZeroVelocity_convectiveWeakPairing hα_half hα1 φ hdiv, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Measure-integral formulation of the inhomogeneous steady 2D Euler equation for
$\alpha \in (1/2, 1)$:
$-\int_{\mathbb{R}^2} \sum_{i,j=1}^2 (v_\alpha)_i (v_\alpha)_j \partial_i \phi_j\,dx =
\int_{\mathbb{R}^2} \langle (-v_{\alpha,2}^+(x_1), 0), \phi(x) \rangle\, d\omega_0(x)$
with respect to `timeZeroVorticityMeasure α`. -/
theorem timeZeroVelocity_distributional_euler_measure {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    -convectiveWeakPairing (timeZeroVelocity α) φ =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ⟪(!₂[-(timeZeroVPlus α (x 0) 1), 0] : EuclideanSpace ℝ (Fin 2)),
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ
          ∂(timeZeroVorticityMeasure α) := by
  have hα0 : 0 < α := by linarith
  let C_pv : ℝ := (α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -(C_pv * (x 0) ^ (α - 1)) *
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x 0
  have hg_meas : Measurable g := by
    have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hφ0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp φ.continuous |>.measurable
    exact (measurable_const.mul (h0.pow_const (α - 1))).neg.mul hφ0
  have hpos_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂(timeZeroVorticityMeasure α), 0 < x 0 := by
    rw [ae_iff, timeZeroVorticityMeasure_def]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ¬ 0 < x 0}
    have hSm : MeasurableSet S :=
      (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).compl
    rw [Measure.map_apply measurable_slitEmbed hSm, withDensity_apply _
      (hSm.preimage measurable_slitEmbed)]
    have hempty : Ioi (0 : ℝ) ∩ (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) ⁻¹' S = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_Ioi, mem_preimage, S, mem_ofPred_eq, Matrix.cons_val_zero,
        mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hs ↦ hs
    rw [Measure.restrict_restrict (hSm.preimage measurable_slitEmbed), Set.inter_comm, hempty,
      setLIntegral_empty]
  have hae_eq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪(!₂[-(timeZeroVPlus α (x 0) 1), 0] : EuclideanSpace ℝ (Fin 2)),
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ)
      =ᵐ[timeZeroVorticityMeasure α] g := by
    filter_upwards [hpos_ae] with x hx
    rw [PiLp.inner_apply, Fin.sum_univ_two, timeZeroVPlus_apply_one,
      cauchyPVPos_timeZero_vertical_scale hα0 hα1 hx]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, g, C_pv]
    ring
  have haesm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪(!₂[-(timeZeroVPlus α (x 0) 1), 0] : EuclideanSpace ℝ (Fin 2)),
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ)
      (timeZeroVorticityMeasure α) :=
    hg_meas.aestronglyMeasurable.congr hae_eq.symm
  rw [timeZeroVorticityMeasure_def] at haesm
  have hw_meas : AEMeasurable (fun s : ℝ ↦ α * s ^ (α - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_const.mul (measurable_id.pow_const (α - 1))).aemeasurable
  have hw_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ ↦ α * s ^ (α - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ hs
    exact mul_nonneg hα0.le (Real.rpow_nonneg hs.out.le _)
  rw [timeZeroVelocity_distributional_euler hα_half hα1 φ hdiv, timeZeroVorticityMeasure_def,
    integral_map measurable_slitEmbed.aemeasurable haesm,
    TauCeti.Probability.integral_withDensity_ofReal hw_meas hw_nn]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp only [Matrix.cons_val_zero]
  rw [smul_eq_mul, mul_comm]

/-- Exact $\mu \in (2/3, 1)$ (`α = kadenExponent μ`) restatement of the inhomogeneous steady 2D
Euler identity for $v_\alpha$. -/
theorem timeZeroVelocity_mu_gt_two_thirds_distributional_euler {μ : ℝ}
    (hμ1 : 2 / 3 < μ) (hμ2 : μ < 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    -convectiveWeakPairing (timeZeroVelocity (kadenExponent μ)) φ =
      ∫ s in Ioi (0 : ℝ),
        ⟪(!₂[-(timeZeroVPlus (kadenExponent μ) s 1), 0] : EuclideanSpace ℝ (Fin 2)),
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0]⟫_ℝ *
          (kadenExponent μ * s ^ (kadenExponent μ - 1)) := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 < 1 / μ := one_lt_one_div hμ0 hμ2
  have h2 : 1 / μ < 3 / 2 := by rw [div_lt_iff₀ hμ0]; linarith
  have h_half : 1 / 2 < kadenExponent μ := by rw [kadenExponent_def]; linarith
  have h_one : kadenExponent μ < 1 := by rw [kadenExponent_def]; linarith
  exact timeZeroVelocity_distributional_euler h_half h_one φ hdiv

/-- Non-Euler corollary for $\alpha \in (1/2, 1)$: $v_\alpha$ is not a weak solution
to the homogeneous steady 2D Euler equations because the normal slit trace $v_{\alpha, 2}^+(s)$ is
strictly negative along $(0, \infty)$. -/
theorem timeZeroVelocity_not_isWeakSteadyEuler {α : ℝ} (hα_half : 1 / 2 < α) (hα1 : α < 1) :
    ¬ IsWeakSteadyEuler (timeZeroVelocity α) := by
  intro heuler
  have hα0 : 0 < α := by linarith
  have hconv := (isWeakSteadyEuler_iff _).mp heuler |>.2.1 slitBumpTestField
    slitBumpTestField_div_zero
  rw [timeZeroVelocity_convectiveWeakPairing hα_half hα1 slitBumpTestField
    slitBumpTestField_div_zero] at hconv
  let h : ℝ → ℝ := fun s ↦
    α * s ^ (α - 1) * timeZeroVPlus α s 1 *
      (slitBumpTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 0
  have hint_neg : IntegrableOn (fun s ↦ -h s) (Ioi 0) :=
    (integrableOn_timeZero_slitFlux hα_half hα1 slitBumpTestField).neg
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ -h s := by
    intro s (hs : 0 < s)
    dsimp [h]
    rw [slitBumpTestField_apply_slit s]
    simp only [Matrix.cons_val_zero]
    have hpos1 : 0 ≤ α * s ^ (α - 1) := mul_nonneg hα0.le (Real.rpow_nonneg hs.le _)
    have hneg2 : timeZeroVPlus α s 1 < 0 := timeZeroVPlus_apply_one_lt_zero hα_half hα1 hs
    have hnn3 : 0 ≤ slitBump s := slitBump.nonneg' s
    have hprod_le : α * s ^ (α - 1) * timeZeroVPlus α s 1 * slitBump s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos1 hneg2.le) hnn3
    linarith
  have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun _ hs ↦ lt_trans (by norm_num) hs.1
  have hIoc_le : (∫ s in Ioc (1 / 2 : ℝ) 1, -h s) ≤ ∫ s in Ioi (0 : ℝ), -h s :=
    setIntegral_mono_set hint_neg (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
  have hinterval_pos : 0 < ∫ s in (1 / 2 : ℝ)..1, -h s := by
    let C_neg : ℝ := -((α / (2 * Real.pi)) * cauchyPVPos (fun t : ℝ ↦ t ^ (α - 1) / (1 - t)) 1)
    have hC_pos : 0 < C_neg := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity)
      (cauchyPV_rpow_one_sub_lt_zero hα_half hα1))
    have hcongr : EqOn (fun s ↦ -h s) (fun s ↦ (α * C_neg) * s ^ (2 * α - 2))
        (Icc (1 / 2 : ℝ) 1) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
      have hs_mem : s ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs_pos.le]
        exact hs.2
      have hb : slitBump s = 1 := slitBump.one_of_mem_closedBall hs_mem
      have hcoord : (slitBumpTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          !₂[s, 0] 0 = 1 := by
        rw [slitBumpTestField_apply_slit s, hb]
        rfl
      dsimp [h, C_neg]
      rw [hcoord, mul_one, timeZeroVPlus_apply_one,
        cauchyPVPos_timeZero_vertical_scale hα0 hα1 hs_pos,
        show 2 * α - 2 = (α - 1) + (α - 1) by ring, Real.rpow_add hs_pos]
      ring
    rw [intervalIntegral.integral_congr
      (fun s hs ↦ hcongr (by rwa [uIcc_of_le (by norm_num)] at hs))]
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    · exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (lt_of_lt_of_le (by norm_num) hs.1).ne'))
    · intro s hs
      exact mul_nonneg (mul_nonneg hα0.le hC_pos.le)
        (Real.rpow_nonneg (le_trans (by norm_num) hs.1.le) _)
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      simp only [Real.one_rpow, mul_one]
      exact mul_pos hα0 hC_pos
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hIoc_le
  have hneg_zero : (∫ s in Ioi (0 : ℝ), -h s) = 0 := by
    rw [integral_neg]
    exact neg_eq_zero.mpr hconv
  linarith

/-- Exact $\mu \in (2/3, 1)$ restatement of `timeZeroVelocity_not_isWeakSteadyEuler`. -/
theorem timeZeroVelocity_mu_gt_two_thirds_not_isWeakSteadyEuler {μ : ℝ}
    (hμ1 : 2 / 3 < μ) (hμ2 : μ < 1) :
    ¬ IsWeakSteadyEuler (timeZeroVelocity (kadenExponent μ)) := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 < 1 / μ := one_lt_one_div hμ0 hμ2
  have h2 : 1 / μ < 3 / 2 := by rw [div_lt_iff₀ hμ0]; linarith
  have h_half : 1 / 2 < kadenExponent μ := by rw [kadenExponent_def]; linarith
  have h_one : kadenExponent μ < 1 := by rw [kadenExponent_def]; linarith
  exact timeZeroVelocity_not_isWeakSteadyEuler h_half h_one

end Papers.arxiv_2305_15356
