module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.ConicalZeroJumpProfile

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of $\sigma \neq 0$ in Theorem 2: Counterexamples at $\sigma = 0$ for $\xi_0 < 0$

Constructs explicit single-point discontinuous weak solutions of the self-similar axisymmetric
Euler system `\eqref{theta-eq}`–`\eqref{p-eq}` on the conical domain $(-1, \infty)$ with a
genuine jump discontinuity at the interior equatorial plane $\sigma = 0 \in (-1, \infty)$, proving
that the condition $\sigma \neq 0$ in Theorem 2
(`theorem_2_no_single_point_discontinuous_conical_solution`) is sharp whenever $\xi_0 < 0$:

1. `theorem_2_counterexample_at_zero`: a two-cell weak solution in
   $W^{1,1}_{\mathrm{loc}}((-1, \infty)) \times (BV \cap L^\infty)^2$ with $\theta < 0$ on
   $(-1, 0)$, $\theta > 0$ on $(0, \infty)$, swirl jump $V(0-) = 0 \neq 1 = V(0+)$, and
   momentum-derivative jump
   $(\theta^2/2)'(0-) = -1 \neq \sqrt{2} + \frac{1}{2} = (\theta^2/2)'(0+)$.
2. `theorem_2_counterexample_at_zero_global_W11`: a compactly-supported weak solution in literal
   global $W^{1,1}((-1, \infty)) \times (BV \cap L^\infty)^2$ ($\theta, U \in L^1((-1, \infty))$)
   with $\theta > 0$ on $(-1, 0)$, $\theta = 0$ on $[0, \infty)$, swirl jump
   $V(0-) = 2 \neq \sqrt{4 - 2\sqrt{2}} = V(0+)$, and
   $(\theta^2/2)'(0-) = -1 \neq 0 = (\theta^2/2)'(0+)$.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 4.2,
  Theorem 2 (lines 333–339).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2: necessity of $\sigma \neq 0$ in Theorem 2
when $\xi_0 < 0$).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Non-vanishing two-cell $W^{1,1}_{\mathrm{loc}}$ counterexample at $\sigma = 0$ -/

/-- **Sharpness counterexample for Theorem 2 at $\sigma = 0$ ($W^{1,1}_{\mathrm{loc}}$,
$\theta \neq 0$ on both sides)**:
On the conical domain $(-1, \infty)$, there exists a genuine weak solution $(\theta, V, P, U)$
of `\eqref{theta-eq}`–`\eqref{p-eq}` in
$W^{1,1}_{\mathrm{loc}}((-1, \infty)) \times (BV \cap L^\infty)^2$ with a single-point jump
discontinuity at the interior equatorial plane $\sigma = 0 \in (-1, \infty)$ satisfying
`\eqref{th-con}` ($k_- = -1$, $k_+ = \sqrt{2} + \frac{1}{2}$), the ODEs on $(-1, 0)$ and
$(0, \infty)$, all boundary conditions of Theorem 2, the Rankine–Hugoniot jump conditions
`\eqref{jump}` at $0$, $V(0+) = 1 \neq 0 = V(0-)$, and
$(\theta^2/2)'(0+) = \sqrt{2} + \frac{1}{2} \neq -1 = (\theta^2/2)'(0-)$. -/
theorem theorem_2_counterexample_at_zero :
    ∃ (θ V P : ℝ → ℝ),
      IsWeakSelfSimilarEulerOn (-1) θ V P (radialProfileOfStream θ) ∧
      (∀ ξ ∈ Ioo (-1) 0, θ ξ < 0 ∧ (θ ξ) ^ 2 / 2 = (-1 : ℝ) * conicalAuxJ (-1) 0 ξ) ∧
      (∀ ξ ∈ Ioi 0, 0 < θ ξ ∧
        (θ ξ) ^ 2 / 2 = (Real.sqrt 2 + 1 / 2) * (eulerPhi ξ - eulerPhi 0)) ∧
      (∀ ξ ∈ Ioo (-1) 0, IsSelfSimilarEulerODEAt θ V P ξ) ∧
      (∀ ξ ∈ Ioi 0, IsSelfSimilarEulerODEAt θ V P ξ) ∧
      θ (-1) = 0 ∧
      Function.rightLim V (-1) = 0 ∧
      Function.rightLim P (-1) =
        conicalBoundaryPressure (-1) (conicalConstE0 (-1) 0 (Function.rightLim P (-1))) 0 ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      HasEulerJumpConditionsAt θ V P 0 ∧
      Function.rightLim V 0 ≠ Function.leftLim V 0 ∧
      Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 ≠
        Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 := by
  let yM := conicalZeroLeftProfile
  let kP : ℝ := Real.sqrt 2 + 1 / 2
  have hkP : 0 < kP := by dsimp [kP]; positivity
  let θL : ℝ → ℝ := fun ξ ↦ -Real.sqrt (2 * yM ξ)
  let θR : ℝ → ℝ := fun ξ ↦ Real.sqrt (2 * kP * eulerPhi ξ)
  let θ : ℝ → ℝ := fun ξ ↦ if ξ < 0 then θL ξ else θR ξ
  let V : ℝ → ℝ := fun ξ ↦ if ξ < 0 then 0 else 1
  let PL : ℝ → ℝ := fun ξ ↦ Real.sqrt 2 - 2 * yM ξ + ξ * deriv yM ξ
  let PR : ℝ → ℝ := fun ξ ↦ Real.sqrt 2 - 2 * kP * eulerPhi ξ + ξ * kP * deriv eulerPhi ξ
  let P : ℝ → ℝ := fun ξ ↦ if ξ < 0 then PL ξ else PR ξ
  let U : ℝ → ℝ := radialProfileOfStream θ
  have hθ_cont : Continuous θ := continuous_if_lt_zero
    ((continuous_const.mul differentiable_conicalZeroLeftProfile.continuous).sqrt.neg)
    ((continuous_const.mul differentiable_eulerPhi.continuous).sqrt)
    (by simp [θL, θR, yM])
  have hθ_neg : ∀ ξ ∈ Ioo (-1) 0, θ ξ < 0 := fun ξ hξ ↦ by
    rw [show θ ξ = θL ξ from ite_lt_zero_of_neg hξ.2]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (mul_pos zero_lt_two (conicalZeroLeftProfile_pos hξ)))
  have hθ_pos : ∀ ξ ∈ Ioi 0, 0 < θ ξ := fun ξ hξ ↦ by
    rw [show θ ξ = θR ξ from ite_lt_zero_of_nonneg hξ.le]
    exact Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hkP) (eulerPhi_pos hξ))
  have hsqL : ∀ ξ ∈ Ioo (-1) 0, (θ ξ) ^ 2 / 2 = yM ξ := fun ξ hξ ↦ by
    rw [show θ ξ = θL ξ from ite_lt_zero_of_neg hξ.2]
    dsimp [θL]
    rw [neg_sq, Real.sq_sqrt (mul_nonneg zero_le_two (conicalZeroLeftProfile_pos hξ).le)]; ring
  have hsqR : ∀ ξ ∈ Ioi 0, (θ ξ) ^ 2 / 2 = kP * eulerPhi ξ := fun ξ hξ ↦ by
    rw [show θ ξ = θR ξ from ite_lt_zero_of_nonneg hξ.le]
    dsimp [θR]
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hkP.le) (eulerPhi_pos hξ).le)]; ring
  have hθ_hdL : ∀ ξ ∈ Ioo (-1) 0, HasDerivAt θ (-(deriv yM ξ / Real.sqrt (2 * yM ξ))) ξ :=
    fun ξ hξ ↦ (hasDerivAt_sqrt_two_conicalZeroLeftProfile hξ).neg.congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hξ) fun s hs ↦ ite_lt_zero_of_neg hs.2)
  have hθ_hdR : ∀ ξ ∈ Ioi 0, HasDerivAt θ (kP * deriv eulerPhi ξ / θR ξ) ξ := fun ξ hξ ↦ by
    have hpos : 2 * kP * eulerPhi ξ ≠ 0 :=
      (mul_pos (mul_pos zero_lt_two hkP) (eulerPhi_pos hξ)).ne'
    have hsq : θR ξ ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hkP) (eulerPhi_pos hξ))).ne'
    have h1 : HasDerivAt θR (kP * deriv eulerPhi ξ / θR ξ) ξ := by
      refine (HasDerivAt.sqrt ((differentiable_eulerPhi ξ).hasDerivAt.const_mul (2 * kP))
        hpos).congr_deriv ?_
      dsimp [θR]; field_simp [hsq]
    exact h1.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦
      ite_lt_zero_of_nonneg hs.le)
  have hU_intL : IntegrableOn U (Ioo (-1) 0) volume := by
    refine integrableOn_deriv_sqrt_two_conicalZeroLeftProfile.congr_fun (fun ξ hξ ↦ ?_)
      measurableSet_Ioo
    rw [show U ξ = -deriv θ ξ from radialProfileOfStream_apply θ ξ,
      (hθ_hdL ξ hξ).deriv, (hasDerivAt_sqrt_two_conicalZeroLeftProfile hξ).deriv, neg_neg]
  have hU_intR : ∀ b : ℝ, 0 < b → IntegrableOn U (Ioo 0 b) volume := fun b hb ↦ by
    have hθR_cont : Continuous θR :=
      (continuous_const.mul differentiable_eulerPhi.continuous).sqrt
    have hR : IntegrableOn (deriv θR) (Ioc 0 b) volume := by
      refine intervalIntegral.integrableOn_deriv_of_nonneg hθR_cont.continuousOn
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hpos : 2 * kP * eulerPhi x ≠ 0 :=
          (mul_pos (mul_pos zero_lt_two hkP) (eulerPhi_pos hx.1)).ne'
        have h := HasDerivAt.sqrt ((differentiable_eulerPhi x).hasDerivAt.const_mul (2 * kP)) hpos
        rwa [← h.deriv] at h
      · have hpos : 2 * kP * eulerPhi x ≠ 0 :=
          (mul_pos (mul_pos zero_lt_two hkP) (eulerPhi_pos hx.1)).ne'
        have h := HasDerivAt.sqrt ((differentiable_eulerPhi x).hasDerivAt.const_mul (2 * kP)) hpos
        rw [h.deriv]
        exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hkP.le) (deriv_eulerPhi_pos x).le)
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    refine (hR.mono_set Ioo_subset_Ioc_self).neg.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
    have hloc : θ =ᶠ[𝓝 ξ] θR := Eventually.mono (isOpen_Ioi.mem_nhds hξ.1) fun s hs ↦
      ite_lt_zero_of_nonneg hs.le
    simp [U, radialProfileOfStream_apply, hloc.deriv_eq]
  have hU_loc : LocallyIntegrableOn U (Ioi (-1)) volume := by
    refine locallyIntegrableOn_Ioi_of_integrableOn_Ioo fun b hb ↦ ?_
    rcases le_or_gt b 0 with hle | hgt
    · exact hU_intL.mono_set (Ioo_subset_Ioo_right hle)
    · exact integrableOn_Ioo_split_zero hgt hU_intL (hU_intR b hgt)
  have hPR_hasDeriv : ∀ ξ : ℝ,
      HasDerivAt PR (kP * (-deriv eulerPhi ξ + ξ * deriv (deriv eulerPhi) ξ)) ξ := fun ξ ↦ by
    have h1 := ((hasDerivAt_const ξ (Real.sqrt 2)).fun_sub
      ((differentiable_eulerPhi ξ).hasDerivAt.const_mul (2 * kP))).fun_add
      (((hasDerivAt_id ξ).mul_const kP).mul (differentiable_deriv_eulerPhi ξ).hasDerivAt)
    refine h1.congr_deriv ?_; dsimp; ring
  have hPR_cont : Continuous PR :=
    continuous_iff_continuousAt.2 fun ξ ↦ (hPR_hasDeriv ξ).continuousAt
  have hPR_anti : AntitoneOn PR (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hPR_cont.continuousOn
      (fun ξ _ ↦ (hPR_hasDeriv ξ).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ ?_
    rw [(hPR_hasDeriv ξ).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hkP.le (by
      have h2 := mul_nonpos_of_nonneg_of_nonpos (interior_subset hξ) (deriv2_eulerPhi_neg ξ).le
      linarith [deriv_eulerPhi_pos ξ])
  have hPR_bd : ∀ ξ ∈ Ici (0 : ℝ), |PR ξ| ≤ max |PR 0| |Real.sqrt 2 - kP| := fun ξ hξ ↦ by
    have hu : PR ξ ≤ PR 0 := hPR_anti self_mem_Ici hξ hξ
    have hl : Real.sqrt 2 - kP ≤ PR ξ := by
      have ht := mul_nonneg (mul_nonneg hξ hkP.le) (deriv_eulerPhi_pos ξ).le
      dsimp [PR]; nlinarith [eulerPhi_lt_half ξ]
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.sqrt 2 - kP), le_max_right |PR 0| |Real.sqrt 2 - kP|],
      by linarith [le_abs_self (PR 0), le_max_left |PR 0| |Real.sqrt 2 - kP|]⟩
  have hPR_bv : BoundedVariationOn PR (Ici 0) := by
    have hmono : MonotoneOn (-PR) (Ici 0) := fun x hx y hy hxy ↦ neg_le_neg (hPR_anti hx hy hxy)
    have hneg : BoundedVariationOn (-PR) (Ici 0) :=
      hmono.boundedVariationOn (C := max |PR 0| |Real.sqrt 2 - kP|) fun ξ hξ ↦ by
        simp only [Pi.neg_apply, abs_neg]; exact hPR_bd ξ hξ
    simpa [Function.comp_def] using (isometry_neg.lipschitzWith.lipschitzOnWith
      (s := univ)).comp_boundedVariationOn (mapsTo_univ _ _) hneg
  obtain ⟨hP_bv, hP_mem⟩ := piecewisePressure_bv_memLp (Real.sqrt 2)
    (max |PR 0| |Real.sqrt 2 - kP|) (by simp [PR]) hPR_cont hPR_bv hPR_bd
  obtain ⟨hV_bv, hV_mem, hV_enLoc, hV_Rneg1, hV_L0, hV_R0⟩ := stepSwirl_props 0 1
  have hE_eqL : ∀ ξ ∈ Ioo (-1) 0, selfSimilarEnergyBracket θ P ξ = Real.sqrt 2 := fun ξ hξ ↦ by
    rw [selfSimilarEnergyBracket_apply, hsqL ξ hξ, show P ξ = PL ξ from ite_lt_zero_of_neg hξ.2]
    dsimp [PL, yM]; rw [conicalZeroLeftProfile_energy_identity]; ring
  have hE_eqR : ∀ ξ ∈ Ioi 0, selfSimilarEnergyBracket θ P ξ = Real.sqrt 2 - 1 / 2 * ξ ^ 2 :=
    fun ξ hξ ↦ by
      rw [selfSimilarEnergyBracket_apply, hsqR ξ hξ,
        show P ξ = PR ξ from ite_lt_zero_of_nonneg hξ.le]
      dsimp [PR, kP]
      linear_combination (Real.sqrt 2 + 1 / 2) * eulerPhi_ode_identity ξ
  have hE_cont : ContinuousOn (selfSimilarEnergyBracket θ P) (Ioi (-1)) := by
    have hcont :
        Continuous (fun ξ : ℝ ↦ if ξ < 0 then Real.sqrt 2 else Real.sqrt 2 - 1 / 2 * ξ ^ 2) :=
      continuous_if_lt_zero continuous_const
        (continuous_const.sub (continuous_const.mul (continuous_pow 2))) (by ring)
    refine hcont.continuousOn.congr fun ξ hξ ↦ ?_
    dsimp only
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · rw [ite_lt_zero_of_neg hlt]; exact hE_eqL ξ ⟨hξ, hlt⟩
    · rw [ite_lt_zero_of_nonneg le_rfl, selfSimilarEnergyBracket_apply]; simp [θ, θR, P, PR]
    · rw [ite_lt_zero_of_nonneg hgt.le]; exact hE_eqR ξ hgt
  have hd_halfL : ∀ ξ ∈ Ioo (-1) 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = deriv yM ξ := fun ξ hξ ↦ by
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] yM := Eventually.mono (isOpen_Ioo.mem_nhds hξ) hsqL
    exact hloc.deriv_eq
  have hd_halfR : ∀ ξ ∈ Ioi 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = kP * deriv eulerPhi ξ :=
    fun ξ hξ ↦ by
      have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ kP * eulerPhi s) :=
        Eventually.mono (isOpen_Ioi.mem_nhds hξ) hsqR
      rw [hloc.deriv_eq, ((differentiable_eulerPhi ξ).hasDerivAt.const_mul kP).deriv]
  have hM_ae : (fun _ : ℝ ↦ Real.sqrt 2) =ᵐ[volume.restrict (Ioi (-1 : ℝ))]
      selfSimilarMomentumFlux θ P := by
    have hzero : ∀ᵐ ξ ∂(volume.restrict (Ioi (-1 : ℝ))), ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hzero] with ξ hξ hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have h2 : (θ ξ) ^ 2 = 2 * yM ξ := by linarith [hsqL ξ ⟨hξ, hlt⟩]
      rw [selfSimilarMomentumFlux_apply, show P ξ = PL ξ from ite_lt_zero_of_neg hlt, h2,
        hd_halfL ξ ⟨hξ, hlt⟩]; dsimp [PL]; ring
    · have h2 : (θ ξ) ^ 2 = 2 * kP * eulerPhi ξ := by linarith [hsqR ξ hgt]
      rw [selfSimilarMomentumFlux_apply, show P ξ = PR ξ from ite_lt_zero_of_nonneg hgt.le, h2,
        hd_halfR ξ hgt]; dsimp [PR]; ring
  have hweak : IsWeakSelfSimilarEulerOn (-1) θ V P U :=
    { continuousOn_theta := hθ_cont.continuousOn
      locallyIntegrableOn_theta := hθ_cont.locallyIntegrable.locallyIntegrableOn _
      locallyIntegrableOn_u := hU_loc
      weakDeriv_theta := hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt
        hθ_cont.continuousOn hU_loc.neg (by norm_num : (-1 : ℝ) < 0)
        (fun ξ hξ ↦ by
          have h := hθ_hdL ξ hξ
          rwa [show (-U) ξ = -(deriv yM ξ / Real.sqrt (2 * yM ξ)) by
            simp [U, radialProfileOfStream_apply, h.deriv]])
        (fun ξ hξ ↦ by
          have h := hθ_hdR ξ hξ
          rwa [show (-U) ξ = kP * deriv eulerPhi ξ / θR ξ by
            simp [U, radialProfileOfStream_apply, h.deriv]])
      bv_swirl := hV_bv
      memLp_top_swirl := hV_mem
      bv_pressure := hP_bv
      memLp_top_pressure := hP_mem
      weakDeriv_energy := by
        refine hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt hE_cont hV_enLoc
          (by norm_num : (-1 : ℝ) < 0) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
        · rw [show -ξ * (V ξ) ^ 2 = 0 by simp [V, ite_lt_zero_of_neg hξ.2]]
          exact (hasDerivAt_const ξ (Real.sqrt 2)).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioo.mem_nhds hξ) hE_eqL)
        · rw [show -ξ * (V ξ) ^ 2 = -ξ by simp [V, ite_lt_zero_of_nonneg hξ.le]]
          have hd : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 - 1 / 2 * s ^ 2) (-ξ) ξ :=
            ((hasDerivAt_const ξ (Real.sqrt 2)).fun_sub
              (((hasDerivAt_id ξ).pow 2).const_mul (1 / 2))).congr_deriv (by dsimp; ring)
          exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hξ) hE_eqR)
      weakDeriv_swirl := by
        have hf_cont : ContinuousOn (fun ξ ↦ θ ξ * V ξ) (Ioi (-1)) := by
          have hc : Continuous (fun ξ : ℝ ↦ if ξ < 0 then 0 else θR ξ) :=
            continuous_if_lt_zero continuous_const
              ((continuous_const.mul differentiable_eulerPhi.continuous).sqrt) (by simp [θR])
          refine hc.continuousOn.congr fun ξ _ ↦ ?_
          dsimp [θ, V]; split_ifs <;> ring
        have hg_loc : LocallyIntegrableOn (fun ξ ↦ -U ξ * V ξ) (Ioi (-1)) volume := by
          refine locallyIntegrableOn_Ioi_of_integrableOn_Ioo fun b hb ↦ ?_
          rcases le_or_gt b 0 with hle | hgt
          · refine (integrableOn_zero (μ := volume) (s := Ioo (-1) b)).congr_fun (fun ξ hξ ↦ ?_)
              measurableSet_Ioo
            simp [V, ite_lt_zero_of_neg (hξ.2.trans_le hle)]
          · refine integrableOn_Ioo_split_zero hgt ?_ ?_
            · refine (integrableOn_zero (μ := volume) (s := Ioo (-1) 0)).congr_fun
                (fun ξ hξ ↦ by simp [V, ite_lt_zero_of_neg hξ.2]) measurableSet_Ioo
            · refine (hU_intR b hgt).neg.congr_fun (fun ξ hξ ↦ by
                simp [V, ite_lt_zero_of_nonneg hξ.1.le]) measurableSet_Ioo
        refine hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt hf_cont hg_loc
          (by norm_num : (-1 : ℝ) < 0) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
        · rw [show -U ξ * V ξ = 0 by simp [V, ite_lt_zero_of_neg hξ.2]]
          exact (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioo.mem_nhds hξ) fun s hs ↦ by
              simp [V, ite_lt_zero_of_neg hs.2])
        · rw [show -U ξ * V ξ = kP * deriv eulerPhi ξ / θR ξ by
            simp [U, V, radialProfileOfStream_apply, ite_lt_zero_of_nonneg hξ.le,
              (hθ_hdR ξ hξ).deriv]]
          exact (hθ_hdR ξ hξ).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦ by
              simp [V, ite_lt_zero_of_nonneg hs.le])
      weakDeriv_momentum := by
        refine (TauCeti.hasWeakLineDerivOn_const (Real.sqrt 2)).congr_ae ?_
        rw [coe_openHalfLine]; exact hM_ae
      exists_limits_half_sq_deriv := fun x hx ↦
        exists_limits_piecewise_deriv_half_sq continuous_deriv_conicalZeroLeftProfile
          (continuous_const.mul differentiable_deriv_eulerPhi.continuous) hd_halfL hd_halfR hx }
  refine ⟨θ, V, P, hweak,
    fun ξ hξ ↦ ⟨hθ_neg ξ hξ, by
      rw [hsqL ξ hξ]; dsimp [yM]; rw [conicalZeroLeftProfile_eq_neg_conicalAuxJ]; ring⟩,
    fun ξ hξ ↦ ⟨hθ_pos ξ hξ, by rw [hsqR ξ hξ, eulerPhi_zero, sub_zero]⟩,
    fun ξ hξ ↦ isSelfSimilarEulerODEAt_leftCell hξ (by norm_num)
      (fun s hs ↦ ite_lt_zero_of_neg hs.2) (fun s hs ↦ ite_lt_zero_of_neg hs.2) hsqL,
    fun ξ hξ ↦ ?_, by simp [θ, θL, yM], hV_Rneg1,
    (conicalBoundaryPressure_conicalConstE0 (-1) 0 _).symm, ?_,
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn hweak (by norm_num : (-1 : ℝ) < 0),
    by rw [hV_R0, hV_L0]; norm_num, ?_⟩
  · rw [isSelfSimilarEulerODEAt_iff]
    have hV_loc : V =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦ ite_lt_zero_of_nonneg hs.le
    have hM_loc : selfSimilarMomentumFlux θ P =ᶠ[𝓝 ξ] fun _ ↦ Real.sqrt 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
      have h2 : (θ s) ^ 2 = 2 * kP * eulerPhi s := by linarith [hsqR s hs]
      rw [selfSimilarMomentumFlux_apply, show P s = PR s from ite_lt_zero_of_nonneg hs.le, h2,
        hd_halfR s hs]; dsimp [PR]; ring
    have hE_loc : selfSimilarEnergyBracket θ P =ᶠ[𝓝 ξ] fun s ↦ Real.sqrt 2 - 1 / 2 * s ^ 2 :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) hE_eqR
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 - 1 / 2 * s ^ 2) (-ξ) ξ :=
      ((hasDerivAt_const ξ (Real.sqrt 2)).fun_sub
        (((hasDerivAt_id ξ).pow 2).const_mul (1 / 2))).congr_deriv (by dsimp; ring)
    refine ⟨?_, by rw [hV_loc.deriv_eq]; simp, by rw [hM_loc.deriv_eq]; simp⟩
    rw [hE_loc.deriv_eq, hd.deriv, show V ξ = 1 from ite_lt_zero_of_nonneg hξ.le]; ring
  · refine (tendsto_deriv_sqrt_eulerPhi_shift_atTop 0 kP hkP).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hloc : (fun s ↦ Real.sqrt (2 * kP * (eulerPhi s - eulerPhi 0))) =ᶠ[𝓝 ξ] θ := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
      rw [eulerPhi_zero, sub_zero, show θ s = θR s from ite_lt_zero_of_nonneg hs.le]
    exact hloc.deriv_eq
  · have hdR : Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 = kP := by
      refine rightLim_eq_of_tendsto ?_
      have hc : Continuous (fun s ↦ kP * deriv eulerPhi s) :=
        continuous_const.mul differentiable_deriv_eulerPhi.continuous
      have h0 : kP * deriv eulerPhi 0 = kP := by simp
      rw [← h0]
      refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun s hs ↦ (hd_halfR s hs).symm
    rw [hdR, leftLim_deriv_half_sq_leftCell_zero hd_halfL]; dsimp [kP]
    exact ne_of_gt (by linarith [Real.sqrt_nonneg 2])

/-! ### 2. Compactly-supported global $W^{1,1}((-1, \infty))$ counterexample at $\sigma = 0$ -/

/-- **Sharpness counterexample for Theorem 2 at $\sigma = 0$ (literal global
$W^{1,1}((-1, \infty))$)**:
On the conical domain $(-1, \infty)$, there exists a compactly-supported weak solution
$(\theta, V, P, U)$ of `\eqref{theta-eq}`–`\eqref{p-eq}` belonging to literal global
$W^{1,1}((-1, \infty)) \times (BV \cap L^\infty)^2$ ($\theta, U \in L^1((-1, \infty))$) with a
single-point jump discontinuity at $\sigma = 0 \in (-1, \infty)$, satisfying the ODEs on $(-1, 0)$
and $(0, \infty)$, all boundary conditions of Theorem 2, the Rankine–Hugoniot jump conditions
`\eqref{jump}` at $0$, $V(0+) = \sqrt{4 - 2\sqrt{2}} \neq 2 = V(0-)$, and
$(\theta^2/2)'(0+) = 0 \neq -1 = (\theta^2/2)'(0-)$. -/
theorem theorem_2_counterexample_at_zero_global_W11 :
    ∃ (θ V P : ℝ → ℝ),
      IntegrableOn θ (Ioi (-1)) volume ∧
      IntegrableOn (radialProfileOfStream θ) (Ioi (-1)) volume ∧
      IsWeakSelfSimilarEulerOn (-1) θ V P (radialProfileOfStream θ) ∧
      (∀ ξ ∈ Ioo (-1) 0, 0 < θ ξ ∧ (θ ξ) ^ 2 / 2 = (-1 : ℝ) * conicalAuxJ (-1) 0 ξ) ∧
      (∀ ξ ∈ Ioi 0, θ ξ = 0) ∧
      (∀ ξ ∈ Ioo (-1) 0, IsSelfSimilarEulerODEAt θ V P ξ) ∧
      (∀ ξ ∈ Ioi 0, IsSelfSimilarEulerODEAt θ V P ξ) ∧
      θ (-1) = 0 ∧
      Function.rightLim V (-1) = 2 ∧
      Function.rightLim P (-1) =
        conicalBoundaryPressure (-1) (conicalConstE0 (-1) 2 (Function.rightLim P (-1))) 2 ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      HasEulerJumpConditionsAt θ V P 0 ∧
      Function.rightLim V 0 ≠ Function.leftLim V 0 ∧
      Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 ≠
        Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 := by
  let yM := conicalZeroLeftProfile
  let Vp : ℝ := Real.sqrt (4 - 2 * Real.sqrt 2)
  have h4_pos : 0 < 4 - 2 * Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hVp_sq : Vp ^ 2 = 4 - 2 * Real.sqrt 2 := Real.sq_sqrt h4_pos.le
  have hVp_lt : Vp < 2 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith [Real.sqrt_nonneg (4 - 2 * Real.sqrt 2)]
  let C₁ : ℝ := Real.sqrt 2 - 2
  let θL : ℝ → ℝ := fun ξ ↦ Real.sqrt (2 * yM ξ)
  let θ : ℝ → ℝ := fun ξ ↦ if ξ ∈ Ioo (-1 : ℝ) 0 then θL ξ else 0
  let V : ℝ → ℝ := fun ξ ↦ if ξ < 0 then 2 else Vp
  let PL : ℝ → ℝ := fun ξ ↦ C₁ - 2 * yM ξ + ξ * deriv yM ξ
  let P : ℝ → ℝ := fun ξ ↦ if ξ < 0 then PL ξ else C₁
  let U : ℝ → ℝ := radialProfileOfStream θ
  have hθ_eqL : ∀ ξ ∈ Ioo (-1) 0, θ ξ = θL ξ := fun ξ hξ ↦
    ite_eq_left_iff.mpr fun h ↦ (h hξ).elim
  have hθ_zeroR : ∀ ξ ∈ Ioi 0, θ ξ = 0 := fun ξ hξ ↦
    ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hξ.le h.2).elim
  have hθ_contOn : ContinuousOn θ (Ioi (-1)) := by
    have hc : Continuous (fun ξ : ℝ ↦ if ξ < 0 then θL ξ else 0) :=
      continuous_if_lt_zero
        ((continuous_const.mul differentiable_conicalZeroLeftProfile.continuous).sqrt)
        continuous_const (by simp [θL, yM])
    refine hc.continuousOn.congr fun ξ hξ ↦ ?_
    dsimp only
    rcases lt_or_ge ξ 0 with hlt | hge
    · rw [hθ_eqL ξ ⟨hξ, hlt⟩, ite_lt_zero_of_neg hlt]
    · rw [ite_lt_zero_of_nonneg hge]
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hge h.2).elim
  have hθ_pos : ∀ ξ ∈ Ioo (-1) 0, 0 < θ ξ := fun ξ hξ ↦ by
    rw [hθ_eqL ξ hξ]; exact Real.sqrt_pos.2 (mul_pos zero_lt_two (conicalZeroLeftProfile_pos hξ))
  have hsqL : ∀ ξ ∈ Ioo (-1) 0, (θ ξ) ^ 2 / 2 = yM ξ := fun ξ hξ ↦ by
    rw [hθ_eqL ξ hξ]; dsimp [θL]
    rw [Real.sq_sqrt (mul_nonneg zero_le_two (conicalZeroLeftProfile_pos hξ).le)]; ring
  have hθ_hdL : ∀ ξ ∈ Ioo (-1) 0, HasDerivAt θ (deriv yM ξ / Real.sqrt (2 * yM ξ)) ξ :=
    fun ξ hξ ↦ (hasDerivAt_sqrt_two_conicalZeroLeftProfile hξ).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hξ) hθ_eqL)
  have hθ_hdR : ∀ ξ ∈ Ioi 0, HasDerivAt θ 0 ξ := fun ξ hξ ↦
    (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioi.mem_nhds hξ) hθ_zeroR)
  have hθ_int : IntegrableOn θ (Ioi (-1)) volume := by
    have hL : IntegrableOn θ (Ioo (-1) 0) volume :=
      (((continuous_const.mul differentiable_conicalZeroLeftProfile.continuous).sqrt).continuousOn
        |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun ξ hξ ↦ (hθ_eqL ξ hξ).symm) measurableSet_Ioo
    have hR : IntegrableOn θ (Ici 0) volume :=
      (integrableOn_zero (μ := volume) (s := Ici (0 : ℝ))).congr_fun
        (fun ξ hξ ↦ (ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hξ h.2).elim).symm) measurableSet_Ici
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ici (0 : ℝ) = Ioi (-1 : ℝ) := by
      ext s; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ by linarith),
        fun h ↦ (lt_or_ge s 0).imp (fun hlt ↦ ⟨h, hlt⟩) id⟩
    rw [← hunion]; exact hL.union hR
  have hU_int : IntegrableOn U (Ioi (-1)) volume := by
    have hL : IntegrableOn U (Ioo (-1) 0) volume := by
      refine integrableOn_deriv_sqrt_two_conicalZeroLeftProfile.neg.congr_fun (fun ξ hξ ↦ ?_)
        measurableSet_Ioo
      simp only [Pi.neg_apply]
      rw [show U ξ = -deriv θ ξ from radialProfileOfStream_apply θ ξ,
        (hθ_hdL ξ hξ).deriv, (hasDerivAt_sqrt_two_conicalZeroLeftProfile hξ).deriv]
    have hR : IntegrableOn U (Ioi 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun (fun ξ hξ ↦ ?_)
        measurableSet_Ioi
      simp [U, radialProfileOfStream_apply, (hθ_hdR ξ hξ).deriv]
    have hsub : Ioi (-1 : ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioi (0 : ℝ) := by
      have hdiff : Ioi (-1 : ℝ) \ (Ioo (-1 : ℝ) 0 ∪ Ioi (0 : ℝ)) = {0} := by
        ext s; simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨h1, hnot⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnot (Or.inl ⟨h1, hlt⟩)
          · exact hnot (Or.inr hgt)
        · rintro rfl; exact ⟨by norm_num, by simp⟩
      have hinc : Ioo (-1 : ℝ) 0 ∪ Ioi (0 : ℝ) ⊆ Ioi (-1 : ℝ) := by
        rintro s (⟨h1, _⟩ | h1)
        · exact h1
        · exact lt_trans (by norm_num) h1
      exact ae_eq_set.2 ⟨by rw [hdiff]; simp, by rw [Set.sdiff_eq_empty.2 hinc]; simp⟩
    exact (hL.union hR).congr_set_ae hsub
  obtain ⟨hP_bv, hP_mem⟩ := piecewisePressure_bv_memLp C₁ |C₁| rfl continuous_const
    (monotoneOn_const.boundedVariationOn (C := |C₁|) fun _ _ ↦ le_rfl) fun _ _ ↦ le_rfl
  obtain ⟨hV_bv, hV_mem, hV_enLoc, hV_Rneg1, hV_L0, hV_R0⟩ := stepSwirl_props 2 Vp
  have hE_eqL : ∀ ξ ∈ Ioo (-1) 0, selfSimilarEnergyBracket θ P ξ = C₁ - 2 * ξ ^ 2 := fun ξ hξ ↦ by
    rw [selfSimilarEnergyBracket_apply, hsqL ξ hξ, show P ξ = PL ξ from ite_lt_zero_of_neg hξ.2]
    dsimp [PL, C₁, yM]; rw [conicalZeroLeftProfile_energy_identity]; ring
  have hE_eqR : ∀ ξ ∈ Ioi 0, selfSimilarEnergyBracket θ P ξ = C₁ - Vp ^ 2 / 2 * ξ ^ 2 :=
    fun ξ hξ ↦ by
      rw [selfSimilarEnergyBracket_apply, hθ_zeroR ξ hξ,
        show P ξ = C₁ from ite_lt_zero_of_nonneg hξ.le]
      dsimp [C₁]; linear_combination ξ ^ 2 / 2 * hVp_sq
  have hE_cont : ContinuousOn (selfSimilarEnergyBracket θ P) (Ioi (-1)) := by
    have hc : Continuous (fun ξ : ℝ ↦ if ξ < 0 then C₁ - 2 * ξ ^ 2 else C₁ - Vp ^ 2 / 2 * ξ ^ 2) :=
      continuous_if_lt_zero (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
        (continuous_const.sub (continuous_const.mul (continuous_pow 2))) (by ring)
    refine hc.continuousOn.congr fun ξ hξ ↦ ?_
    dsimp only
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · rw [ite_lt_zero_of_neg hlt]; exact hE_eqL ξ ⟨hξ, hlt⟩
    · rw [ite_lt_zero_of_nonneg le_rfl, selfSimilarEnergyBracket_apply]; simp [θ, P]
    · rw [ite_lt_zero_of_nonneg hgt.le]; exact hE_eqR ξ hgt
  have hd_halfL : ∀ ξ ∈ Ioo (-1) 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = deriv yM ξ := fun ξ hξ ↦ by
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] yM := Eventually.mono (isOpen_Ioo.mem_nhds hξ) hsqL
    exact hloc.deriv_eq
  have hd_halfR : ∀ ξ ∈ Ioi 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = 0 := fun ξ hξ ↦ by
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦ by
        dsimp only; rw [hθ_zeroR s hs]; norm_num
    rw [hloc.deriv_eq]; simp
  have hM_ae : (fun _ : ℝ ↦ C₁) =ᵐ[volume.restrict (Ioi (-1 : ℝ))] selfSimilarMomentumFlux θ P := by
    have hzero : ∀ᵐ ξ ∂(volume.restrict (Ioi (-1 : ℝ))), ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hzero] with ξ hξ hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have h2 : (θ ξ) ^ 2 = 2 * yM ξ := by linarith [hsqL ξ ⟨hξ, hlt⟩]
      rw [selfSimilarMomentumFlux_apply, show P ξ = PL ξ from ite_lt_zero_of_neg hlt, h2,
        hd_halfL ξ ⟨hξ, hlt⟩]; dsimp [PL]; ring
    · rw [selfSimilarMomentumFlux_apply, show P ξ = C₁ from ite_lt_zero_of_nonneg hgt.le,
        hθ_zeroR ξ hgt, hd_halfR ξ hgt]; ring
  have hweak : IsWeakSelfSimilarEulerOn (-1) θ V P U :=
    { continuousOn_theta := hθ_contOn
      locallyIntegrableOn_theta := hθ_int.locallyIntegrableOn
      locallyIntegrableOn_u := hU_int.locallyIntegrableOn
      weakDeriv_theta := hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt
        hθ_contOn hU_int.neg.locallyIntegrableOn (by norm_num : (-1 : ℝ) < 0)
        (fun ξ hξ ↦ by
          have h := hθ_hdL ξ hξ
          rwa [show (-U) ξ = deriv yM ξ / Real.sqrt (2 * yM ξ) by
            simp [U, radialProfileOfStream_apply, h.deriv]])
        (fun ξ hξ ↦ by
          have h := hθ_hdR ξ hξ
          rwa [show (-U) ξ = 0 by simp [U, radialProfileOfStream_apply, h.deriv]])
      bv_swirl := hV_bv
      memLp_top_swirl := hV_mem
      bv_pressure := hP_bv
      memLp_top_pressure := hP_mem
      weakDeriv_energy := by
        refine hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt hE_cont hV_enLoc
          (by norm_num : (-1 : ℝ) < 0) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
        · rw [show -ξ * (V ξ) ^ 2 = -4 * ξ by simp [V, ite_lt_zero_of_neg hξ.2]; ring]
          have hd : HasDerivAt (fun s : ℝ ↦ C₁ - 2 * s ^ 2) (-4 * ξ) ξ :=
            ((hasDerivAt_const ξ C₁).fun_sub (((hasDerivAt_id ξ).pow 2).const_mul 2)).congr_deriv
              (by dsimp; ring)
          exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hξ) hE_eqL)
        · rw [show -ξ * (V ξ) ^ 2 = -ξ * Vp ^ 2 by simp [V, ite_lt_zero_of_nonneg hξ.le]]
          have hd : HasDerivAt (fun s : ℝ ↦ C₁ - Vp ^ 2 / 2 * s ^ 2) (-ξ * Vp ^ 2) ξ :=
            ((hasDerivAt_const ξ C₁).fun_sub
              (((hasDerivAt_id ξ).pow 2).const_mul (Vp ^ 2 / 2))).congr_deriv (by dsimp; ring)
          exact hd.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hξ) hE_eqR)
      weakDeriv_swirl := by
        have hf_cont : ContinuousOn (fun ξ ↦ θ ξ * V ξ) (Ioi (-1)) := by
          refine (hθ_contOn.mul_const 2).congr fun ξ hξ ↦ ?_
          rcases lt_or_ge ξ 0 with hlt | hge
          · simp [V, ite_lt_zero_of_neg hlt]
          · have h0 : θ ξ = 0 := ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hge h.2).elim
            simp [h0]
        have hg_int : IntegrableOn (fun ξ ↦ -U ξ * V ξ) (Ioi (-1)) volume := by
          refine (hU_int.neg.mul_const 2).congr ?_
          have hzero : ∀ᵐ ξ ∂(volume.restrict (Ioi (-1 : ℝ))), ξ ≠ 0 := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hzero] with ξ _ hne0
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · simp [V, ite_lt_zero_of_neg hlt]
          · simp [U, radialProfileOfStream_apply, (hθ_hdR ξ hgt).deriv]
        refine hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt hf_cont
          hg_int.locallyIntegrableOn (by norm_num : (-1 : ℝ) < 0) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
        · rw [show -U ξ * V ξ = 2 * (deriv yM ξ / Real.sqrt (2 * yM ξ)) by
            simp [U, V, radialProfileOfStream_apply, ite_lt_zero_of_neg hξ.2,
              (hθ_hdL ξ hξ).deriv]; ring]
          exact ((hθ_hdL ξ hξ).mul_const 2).congr_deriv (by ring) |>.congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioo.mem_nhds hξ) fun s hs ↦ by
              simp [V, ite_lt_zero_of_neg hs.2])
        · rw [show -U ξ * V ξ = 0 by simp [U, radialProfileOfStream_apply, (hθ_hdR ξ hξ).deriv]]
          exact (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦ by simp [hθ_zeroR s hs])
      weakDeriv_momentum := by
        refine (TauCeti.hasWeakLineDerivOn_const C₁).congr_ae ?_
        rw [coe_openHalfLine]; exact hM_ae
      exists_limits_half_sq_deriv := fun x hx ↦
        exists_limits_piecewise_deriv_half_sq continuous_deriv_conicalZeroLeftProfile
          continuous_const hd_halfL hd_halfR hx }
  refine ⟨θ, V, P, hθ_int, hU_int, hweak,
    fun ξ hξ ↦ ⟨hθ_pos ξ hξ, by
      rw [hsqL ξ hξ]; dsimp [yM]; rw [conicalZeroLeftProfile_eq_neg_conicalAuxJ]; ring⟩, hθ_zeroR,
    fun ξ hξ ↦ isSelfSimilarEulerODEAt_leftCell hξ (by dsimp [C₁]; ring)
      (fun s hs ↦ ite_lt_zero_of_neg hs.2) (fun s hs ↦ ite_lt_zero_of_neg hs.2) hsqL,
    fun ξ hξ ↦ ?_, by simp [θ], hV_Rneg1,
    (conicalBoundaryPressure_conicalConstE0 (-1) 2 _).symm,
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hθ_hdR s hs).deriv.symm),
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn hweak (by norm_num : (-1 : ℝ) < 0),
    by rw [hV_R0, hV_L0]; exact hVp_lt.ne, ?_⟩
  · rw [isSelfSimilarEulerODEAt_iff]
    have hV_loc : V =ᶠ[𝓝 ξ] fun _ ↦ Vp :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) fun s hs ↦ ite_lt_zero_of_nonneg hs.le
    have hM_loc : selfSimilarMomentumFlux θ P =ᶠ[𝓝 ξ] fun _ ↦ C₁ := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
      rw [selfSimilarMomentumFlux_apply, show P s = C₁ from ite_lt_zero_of_nonneg hs.le,
        hθ_zeroR s hs, hd_halfR s hs]; ring
    have hE_loc : selfSimilarEnergyBracket θ P =ᶠ[𝓝 ξ] fun s ↦ C₁ - Vp ^ 2 / 2 * s ^ 2 :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) hE_eqR
    have hd : HasDerivAt (fun s : ℝ ↦ C₁ - Vp ^ 2 / 2 * s ^ 2) (-ξ * Vp ^ 2) ξ :=
      ((hasDerivAt_const ξ C₁).fun_sub
        (((hasDerivAt_id ξ).pow 2).const_mul (Vp ^ 2 / 2))).congr_deriv (by dsimp; ring)
    refine ⟨?_, by rw [hV_loc.deriv_eq]; simp, by rw [hM_loc.deriv_eq]; simp⟩
    rw [hE_loc.deriv_eq, hd.deriv, show V ξ = Vp from ite_lt_zero_of_nonneg hξ.le]
  · have hdR : Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 = 0 :=
      rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        exact Eventually.of_forall fun s hs ↦ (hd_halfR s hs).symm))
    rw [hdR, leftLim_deriv_half_sq_leftCell_zero hd_halfL]; norm_num

end Papers.arxiv_2301_11090
end
