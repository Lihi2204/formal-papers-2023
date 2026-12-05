module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_08335.OuterIntegrals

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 5.1 Composite Outer Solution, Breakdown, and Appendix G Notes

Formalizes the two-term composite outer approximation $\phi_0(t) + \epsilon \phi_1(t / \sqrt{I})$
from Section 5.1, its $O(\epsilon)$ consistency and $O(\epsilon^2)$ ODE residual on compact
subintervals of $(-\sqrt{I}, \sqrt{I})$, the $\tau \to 1^-$ boundary limits and blow-up of
$J_2, J_3, J_{l2}, \phi_1, \phi_{\mathrm{out}}$, and counterexamples to printed expressions in
Appendix G.

## Main declarations

* `Papers.arxiv_2302_08335.outerCompositePhi`, `outerCompositePhi_zero`,
  `hasDerivAt_outerCompositePhi_zero`, `hasDerivAt_deriv_outerCompositePhi`,
  `outerCompositePhi_sub_outerPhi0_uniform_bound`, `outerCompositePhi_isBigO_sub`,
  `outerCompositePhi_ode_residual_isBigO`.
* `Papers.arxiv_2302_08335.tendsto_J1_nhdsLT_one`, `not_tendsto_J1_nhdsLT_one_atTop`,
  `tendsto_deriv_J1_nhdsLT_one`, `tendsto_J2_nhdsLT_one`, `tendsto_one_sub_sq_mul_J3`,
  `tendsto_one_sub_mul_J3`, `tendsto_J3_nhdsLT_one`, `tendsto_Jl2_nhdsLT_one`,
  `tendsto_one_sub_sq_mul_outerPhi1`, `tendsto_outerPhi1_nhdsLT_one`,
  `tendsto_outerCompositePhi_nhdsLT_sqrt`.
* `Papers.arxiv_2302_08335.printedJ3_deriv_ne_integrand`, `printedJl2_zero_ne`,
  `printedJl1_zero_ne`, `printedJll_zero_ne`.

## Source correspondence

* Section 5.1  (`main.tex`,
  lines 809–825; editorial note: lines 792 and 811 print dummy summation index `n = 0` for `i`).
* Appendix G  (`appendix.tex`,
  lines 210–240; editorial note: lines 211–216 omit the elementary entry `J_0(T) = T^2 / 2`).

## Formalization Notes

* `printedJ3_deriv_ne_integrand`: `appendix.tex` line 213 prints `T^2 / (8 T^2 - 8)` (opposite sign
  on the rational term, giving second derivative `1 / 2` at `0` rather than `1`).
* `printedJl2_zero_ne`, `printedJl1_zero_ne`, `printedJll_zero_ne`: `appendix.tex` lines 220–237
  omit the `J(0) = 0` integration constants, yielding strictly positive values at `0`.
* `not_tendsto_J1_nhdsLT_one_atTop` (`tendsto_J1_nhdsLT_one`, `tendsto_deriv_J1_nhdsLT_one`) vs
  `main.tex` line 822: `J1 τ` converges to `Real.log 2` (so does not diverge to `+∞`) as
  `τ → 1⁻`, while only `deriv J1 τ = Real.artanh τ` diverges (`J2 τ → +∞`, `J3 τ → +∞`,
  `Jl2 τ → -∞`).
-/

public section
noncomputable section

open scoped Topology Asymptotics

namespace Papers.arxiv_2302_08335

/-! ### Composite Outer Solution & Perturbation Residual -/

section CompositeOuterSolution

/-- Two-term composite outer approximation $\phi_0(t) + \epsilon \phi_1(t / \sqrt{I})$. -/
def outerCompositePhi (ε a3 a2 a1 a0 al2 al1 al0 all I t : ℝ) : ℝ :=
  outerPhi0 I t + ε * outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
    (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
    (outerBll all I) (t / Real.sqrt I)
theorem outerCompositePhi_def (ε a3 a2 a1 a0 al2 al1 al0 all I t : ℝ) :
    outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I t =
      outerPhi0 I t + ε * outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
        (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
        (outerBll all I) (t / Real.sqrt I) := by rfl

/-- Initial value $\phi_{\mathrm{out}}(0) = I / 2$. -/
theorem outerCompositePhi_zero (ε a3 a2 a1 a0 al2 al1 al0 all I : ℝ) :
    outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I 0 = I / 2 := by
  simp [outerCompositePhi_def, outerPhi0_zero]

/-- Initial slope $\phi_{\mathrm{out}}'(0) = 0$. -/
theorem hasDerivAt_outerCompositePhi_zero (ε a3 a2 a1 a0 al2 al1 al0 all I : ℝ) :
    HasDerivAt (outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I) 0 0 := by
  have hsc : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt I) (1 / Real.sqrt I) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).div_const (Real.sqrt I)
  have hφ0 : HasDerivAt (outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
      (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
      (outerBll all I)) 0 (0 / Real.sqrt I) := by
    simpa using hasDerivAt_outerPhi1_zero (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
      (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
      (outerBll all I)
  have h1 := (hφ0.comp (0 : ℝ) hsc).const_mul ε
  have h0 := (hasDerivAt_outerPhi0 I 0).fun_add h1
  have hEq : outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I = fun u : ℝ ↦
      outerPhi0 I u + ε * outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
        (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
        (outerBll all I) (u / Real.sqrt I) :=
    funext (outerCompositePhi_def ε a3 a2 a1 a0 al2 al1 al0 all I)
  rw [hEq]
  convert h0 using 1 <;> simp

/-- Second derivative of `outerCompositePhi` solves the perturbation expansion of
`eq01:Phi_reduced` about $\phi_0(t)$ on $|t| < \sqrt{I}$ ($0 < I$). -/
theorem hasDerivAt_deriv_outerCompositePhi (ε a3 a2 a1 a0 al2 al1 al0 all : ℝ)
    {I t : ℝ} (hI : 0 < I) (ht : |t| < Real.sqrt I) :
    HasDerivAt (deriv (outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I))
      (ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (outerPhi0 I t) - 1) t := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hτ : t / Real.sqrt I ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, lt_div_iff₀ hsI, div_lt_one hsI, neg_one_mul]
    exact abs_lt.mp ht
  have hτ_abs : |t / Real.sqrt I| < 1 := abs_lt.mpr hτ
  let b3 := outerB3 a3 I; let b2 := outerB2 a2 al2 I; let b1 := outerB1 a1 al1 I
  let b0 := outerB0 a0 al0 all I; let bl2 := outerBl2 al2 I; let bl1 := outerBl1 al1
  let bl0 := outerBl0 al0 all I; let bll := outerBll all I
  let φ₁ := outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll
  have hev : deriv (outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I) =ᶠ[𝓝 t]
      fun s ↦ -s + ε / Real.sqrt I * deriv φ₁ (s / Real.sqrt I) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s / Real.sqrt I) t := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2)] with s hs
    have hsc : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt I) (1 / Real.sqrt I) s := by
      simpa using (hasDerivAt_id' s).div_const (Real.sqrt I)
    have hdiff := (differentiableAt_outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll hs).hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦ ε * φ₁ (u / Real.sqrt I))
        (ε * (deriv φ₁ (s / Real.sqrt I) * (1 / Real.sqrt I))) s :=
      (hdiff.comp s hsc).const_mul ε
    have hcomp : HasDerivAt (fun u : ℝ ↦ outerPhi0 I u + ε * φ₁ (u / Real.sqrt I))
        (-s + ε * (deriv φ₁ (s / Real.sqrt I) * (1 / Real.sqrt I))) s :=
      (hasDerivAt_outerPhi0 I s).fun_add h1
    have hEq : outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I =
        fun u ↦ outerPhi0 I u + ε * φ₁ (u / Real.sqrt I) :=
      funext (outerCompositePhi_def ε a3 a2 a1 a0 al2 al1 al0 all I)
    rw [hEq, hcomp.deriv]
    ring
  have hderiv1 : HasDerivAt (fun s ↦ -s + ε / Real.sqrt I * deriv φ₁ (s / Real.sqrt I))
      (-1 + ε / Real.sqrt I * (outerOrder1RHS b3 b2 b1 b0 bl2 bl1 bl0 bll (t / Real.sqrt I) *
        (1 / Real.sqrt I))) t := by
    have hsc : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt I) (1 / Real.sqrt I) t := by
      simpa using (hasDerivAt_id' t).div_const (Real.sqrt I)
    exact (hasDerivAt_id' t).fun_neg.fun_add
      (((hasDerivAt_deriv_outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll hτ).comp t hsc).const_mul _)
  refine (hderiv1.congr_of_eventuallyEq hev).congr_deriv ?_
  have hres := rescaled_reducedPerturbRHS_eq_outerOrder1RHS a3 a2 a1 a0 al2 al1 al0 all hI hτ_abs
  rw [mul_div_cancel₀ _ hsI.ne'] at hres
  have hI0 := hI.ne'
  calc -1 + ε / Real.sqrt I * (outerOrder1RHS b3 b2 b1 b0 bl2 bl1 bl0 bll (t / Real.sqrt I) *
        (1 / Real.sqrt I))
      = ε * (outerOrder1RHS b3 b2 b1 b0 bl2 bl1 bl0 bll (t / Real.sqrt I) /
          (Real.sqrt I * Real.sqrt I)) - 1 := by ring
    _ = ε * ((I * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (outerPhi0 I t)) / I) - 1 := by
        rw [Real.mul_self_sqrt hI.le, ← hres]
    _ = ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (outerPhi0 I t) - 1 := by
        field_simp [hI0]

/-- Uniform $O(\epsilon)$ bound between `outerCompositePhi` and `outerPhi0` on compact subintervals
$[-r, r] \subset (-\sqrt{I}, \sqrt{I})$. -/
theorem outerCompositePhi_sub_outerPhi0_uniform_bound (a3 a2 a1 a0 al2 al1 al0 all : ℝ)
    {I r : ℝ} (hI : 0 < I) (hr0 : 0 ≤ r) (hr : r < Real.sqrt I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, ∀ t ∈ Set.Icc (-r) r,
      |outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I t - outerPhi0 I t| ≤ C * |ε| := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  let b3 := outerB3 a3 I; let b2 := outerB2 a2 al2 I; let b1 := outerB1 a1 al1 I
  let b0 := outerB0 a0 al0 all I; let bl2 := outerBl2 al2 I; let bl1 := outerBl1 al1
  let bl0 := outerBl0 al0 all I; let bll := outerBll all I
  let φ₁ := outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll
  have hcont : ContinuousOn (fun t : ℝ ↦ |φ₁ (t / Real.sqrt I)|) (Set.Icc (-r) r) := by
    refine ContinuousOn.abs fun t ht ↦ ?_
    have hτ : t / Real.sqrt I ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo, lt_div_iff₀ hsI, div_lt_one hsI, neg_one_mul]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsc : ContinuousAt (fun s : ℝ ↦ s / Real.sqrt I) t := by fun_prop
    have hcont1 : ContinuousAt φ₁ (t / Real.sqrt I) :=
      (differentiableAt_outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll hτ).continuousAt
    exact (hcont1.comp (f := fun s : ℝ ↦ s / Real.sqrt I) hsc).continuousWithinAt
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hcont
  refine ⟨|φ₁ (t₀ / Real.sqrt I)|, abs_nonneg _, fun ε t ht ↦ ?_⟩
  rw [outerCompositePhi_def, add_sub_cancel_left, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (ht₀ ht) (abs_nonneg ε)

/-- Pointwise $O(\epsilon)$ consistency with `outerPhi0` on $|t| < \sqrt{I}$. -/
theorem outerCompositePhi_isBigO_sub (a3 a2 a1 a0 al2 al1 al0 all : ℝ) (I t : ℝ) :
    (fun ε ↦ outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I t - outerPhi0 I t)
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε) := by
  refine Asymptotics.IsBigO.of_bound |outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I)
    (outerB1 a1 al1 I) (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1)
    (outerBl0 al0 all I) (outerBll all I) (t / Real.sqrt I)|
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  simp only [outerCompositePhi_def, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
  rw [mul_comm]

/-- $O(\epsilon^2)$ ODE residual of `outerCompositePhi` in `eq01:Phi_reduced` for fixed
$|t| < \sqrt{I}$ ($0 < I$). -/
theorem outerCompositePhi_ode_residual_isBigO (a3 a2 a1 a0 al2 al1 al0 all : ℝ)
    {I t : ℝ} (hI : 0 < I) (ht : |t| < Real.sqrt I) :
    (fun ε ↦ (ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (outerPhi0 I t) - 1) -
      (ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all
        (outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I t) - 1))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  let φ₀ := outerPhi0 I t
  let c := outerPhi1 (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
    (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
    (outerBll all I) (t / Real.sqrt I)
  have hφ₀ : φ₀ ≠ 0 := (outerPhi0_pos hI ht).ne'
  let g : ℝ → ℝ := fun φ ↦ reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all φ
  have hg_diff : DifferentiableAt ℝ g φ₀ := by
    have hlog : DifferentiableAt ℝ Real.log φ₀ := Real.differentiableAt_log hφ₀
    have h1 : DifferentiableAt ℝ (fun φ ↦ a3 / φ ^ 3) φ₀ :=
      (differentiableAt_const _).div (differentiableAt_id.pow 3) (pow_ne_zero 3 hφ₀)
    have h2 : DifferentiableAt ℝ (fun φ ↦ al2 * Real.log φ / φ ^ 2) φ₀ :=
      ((differentiableAt_const _).mul hlog).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hφ₀)
    have h3 : DifferentiableAt ℝ (fun φ ↦ a2 / φ ^ 2) φ₀ :=
      (differentiableAt_const _).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hφ₀)
    have h4 : DifferentiableAt ℝ (fun φ ↦ al1 * Real.log φ / φ) φ₀ :=
      ((differentiableAt_const _).mul hlog).div differentiableAt_id hφ₀
    have h5 : DifferentiableAt ℝ (fun φ ↦ a1 / φ) φ₀ :=
      (differentiableAt_const _).div differentiableAt_id hφ₀
    have h6 : DifferentiableAt ℝ (fun φ ↦ all * Real.log φ ^ 2) φ₀ :=
      (differentiableAt_const _).mul (hlog.pow 2)
    have h7 : DifferentiableAt ℝ (fun φ ↦ al0 * Real.log φ + a0) φ₀ :=
      ((differentiableAt_const _).mul hlog).add (differentiableAt_const _)
    have hg_eq : g = fun φ ↦
        a3 / φ ^ 3 + al2 * Real.log φ / φ ^ 2 + a2 / φ ^ 2 + al1 * Real.log φ / φ + a1 / φ +
          all * Real.log φ ^ 2 + (al0 * Real.log φ + a0) := by
      ext φ; simp only [g, reducedPerturbRHS_def]; ring
    rw [hg_eq]
    exact (((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add h6).fun_add h7
  have hcomp : HasDerivAt (fun ε ↦ g (φ₀ + ε * c)) (deriv g φ₀ * c) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ φ₀ + ε * c) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add φ₀
    have hg' : HasDerivAt g (deriv g φ₀) (φ₀ + 0 * c) := by simpa using hg_diff.hasDerivAt
    exact hg'.comp (0 : ℝ) hlin
  have hO := hcomp.isBigO_sub
  simp only [zero_mul, add_zero, sub_zero] at hO
  have hO2 := ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ))).mul hO).neg_left
  refine hO2.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun ε ↦ by ring)
  simp only [g, φ₀, c, outerCompositePhi_def]; ring

end CompositeOuterSolution

/-! ### Singularity Analysis & Boundary Limits as $\tau \to 1^-$ -/

section BoundaryBreakdown

private def oddDilogCore (τ : ℝ) : ℝ :=
  dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) + 2 * Real.log 2 * Real.artanh τ

private def logArtanhCore (τ : ℝ) : ℝ :=
  2 * oddDilogCore τ + (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2)

private lemma tendsto_one_sub_mul_log_one_sub :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ)) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ : ℝ)) 1 := by fun_prop
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def] using (Real.continuous_mul_log.continuousAt.tendsto.comp hlim)

private lemma tendsto_one_sub_mul_log_one_sub_sq :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ : ℝ)) 1 := by fun_prop
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ : ℝ)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < 1) ↦ sub_pos.mpr hτ⟩
  have hhalf := ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp hlim).pow 2
  have hsq : Filter.Tendsto (fun τ : ℝ ↦ (Real.log (1 - τ) * (1 - τ) ^ (1 / 2 : ℝ)) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by simpa [Function.comp_def] using hhalf
  refine hsq.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have hu : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [mul_pow, ← Real.rpow_natCast ((1 - τ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu.le]
  norm_num; ring

private lemma tendsto_artanh_nhdsLT_one :
    Filter.Tendsto Real.artanh (𝓝[<] 1) Filter.atTop := by
  have h1p : Filter.Tendsto (fun τ : ℝ ↦ Real.log (1 + τ)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ Real.log (1 + τ)) 1 :=
      (Real.continuousAt_log (by norm_num)).comp
        ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hc1m : ContinuousAt (fun τ : ℝ ↦ (1 - τ : ℝ)) 1 := by fun_prop
  have h1m : Filter.Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc1m.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < 1) ↦ sub_pos.mpr hτ⟩
  have hlogm : Filter.Tendsto (fun τ : ℝ ↦ -Real.log (1 - τ)) (𝓝[<] 1) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1m)
  have hcomb := (h1p.add_atTop hlogm).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self ⟨by linarith [hτ.1], hτ.2⟩),
    Real.log_div (by linarith [hτ.1]) (by linarith [hτ.2])]
  simp [sub_eq_add_neg]

private lemma tendsto_one_sub_mul_artanh :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.artanh τ) (𝓝[<] 1) (𝓝 0) := by
  have h1p : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ)) 1 :=
      ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).mul
        ((Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Filter.Tendsto
      (fun τ : ℝ ↦ ((1 - τ) * Real.log (1 + τ) - (1 - τ) * Real.log (1 - τ)) * (1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (h1p.sub tendsto_one_sub_mul_log_one_sub).mul_const (1 / 2 : ℝ)
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self ⟨by linarith [hτ.1], hτ.2⟩),
    Real.log_div (by linarith [hτ.1]) (by linarith [hτ.2])]
  ring

private lemma tendsto_dilogReal_sub_nhdsLT_one :
    Filter.Tendsto (fun τ : ℝ ↦ dilogReal ((1 - τ) / 2)) (𝓝[<] 1) (𝓝 (dilogReal 0)) := by
  have hc := TauCeti.Polylog.continuousOn_polylog_two_closedBall (0 : ℂ) (by simp)
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (((1 - τ) / 2 : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝[Metric.closedBall (0 : ℂ) 1] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun τ : ℝ ↦ (((1 - τ) / 2 : ℝ) : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp
          ((((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).div_const 2))
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hτ.2])]
      linarith [hτ.1]
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hc.tendsto.comp hlim)
  simp only [dilogReal_def]
  simpa [Function.comp_def] using hre

private lemma tendsto_dilogReal_add_nhdsLT_one :
    Filter.Tendsto (fun τ : ℝ ↦ dilogReal ((1 + τ) / 2)) (𝓝[<] 1) (𝓝 (dilogReal 1)) := by
  have hc := TauCeti.Polylog.continuousOn_polylog_two_closedBall (1 : ℂ) (by simp)
  have hlim : Filter.Tendsto (fun τ : ℝ ↦ (((1 + τ) / 2 : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝[Metric.closedBall (0 : ℂ) 1] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun τ : ℝ ↦ (((1 + τ) / 2 : ℝ) : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp
          ((((continuousAt_const (y := (1 : ℝ))).add continuousAt_id).div_const 2))
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hτ.1])]
      linarith [hτ.2]
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hc.tendsto.comp hlim)
  simp only [dilogReal_def]
  simpa [Function.comp_def] using hre

/-- Finite boundary limit $\lim_{\tau \to 1^-} J_1(\tau) = \log 2$. -/
theorem tendsto_J1_nhdsLT_one :
    Filter.Tendsto J1 (𝓝[<] 1) (𝓝 (Real.log 2)) := by
  have h1p : Filter.Tendsto (fun τ : ℝ ↦ (τ + 1) / 2 * Real.log (1 + τ))
      (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (τ + 1) / 2 * Real.log (1 + τ)) 1 :=
      ((continuousAt_id.add (continuousAt_const (y := (1 : ℝ)))).div_const 2).mul
        ((Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1m : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) / 2 * Real.log (1 - τ)) (𝓝[<] 1) (𝓝 0) := by
    have htmp : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ) / 2) (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_one_sub_mul_log_one_sub.div_const 2
    exact htmp.congr fun τ ↦ by ring
  have hsum : Filter.Tendsto
      (fun τ : ℝ ↦ (τ + 1) / 2 * Real.log (1 + τ) + (1 - τ) / 2 * Real.log (1 - τ))
      (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    simpa using h1p.add h1m
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have hp : 0 < 1 + τ := by linarith [hτ.1]
  have hm : 0 < 1 - τ := by linarith [hτ.2]
  rw [J1_def, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self ⟨by linarith [hτ.1], hτ.2⟩),
    Real.log_div hp.ne' hm.ne', show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
    Real.log_mul hm.ne' hp.ne']
  ring

/-- Counterexample to `main.tex` line 822: because $J_1(\tau) \to \log 2$ as $\tau \to 1^-$,
$J_1$ does not diverge to $+\infty$. -/
theorem not_tendsto_J1_nhdsLT_one_atTop :
    ¬ Filter.Tendsto J1 (𝓝[<] 1) Filter.atTop :=
  fun h ↦ not_tendsto_atTop_of_tendsto_nhds tendsto_J1_nhdsLT_one h

/-- Slope divergence $\lim_{\tau \to 1^-} J_1'(\tau) = +\infty$. -/
theorem tendsto_deriv_J1_nhdsLT_one :
    Filter.Tendsto (deriv J1) (𝓝[<] 1) Filter.atTop := by
  refine tendsto_artanh_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  exact (deriv_J1 ⟨by linarith [hτ.1], hτ.2⟩).symm

/-- Divergence $\lim_{\tau \to 1^-} J_2(\tau) = +\infty$. -/
theorem tendsto_J2_nhdsLT_one :
    Filter.Tendsto J2 (𝓝[<] 1) Filter.atTop := by
  have hh : Filter.Tendsto (fun τ : ℝ ↦ τ / 2) (𝓝[<] 1) (𝓝 (1 / 2)) :=
    ((continuousAt_id.div_const 2).tendsto).mono_left nhdsWithin_le_nhds
  exact (hh.pos_mul_atTop (by norm_num) tendsto_artanh_nhdsLT_one).congr fun τ ↦ (J2_def τ).symm

/-- Exact pole coefficient $\lim_{\tau \to 1^-} (1 - \tau^2) J_3(\tau) = 1 / 8$. -/
theorem tendsto_one_sub_sq_mul_J3 :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * J3 τ) (𝓝[<] 1) (𝓝 (1 / 8)) := by
  have h1 : Filter.Tendsto (fun τ : ℝ ↦ τ ^ 2 / 8) (𝓝[<] 1) (𝓝 (1 / 8)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ τ ^ 2 / 8) 1 := (continuousAt_id.pow 2).div_const 8
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun τ : ℝ ↦ (3 * τ / 8 * (1 + τ)) * ((1 - τ) * Real.artanh τ))
      (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ 3 * τ / 8 * (1 + τ)) 1 := by fun_prop
    simpa using ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_one_sub_mul_artanh)
  have hsum : Filter.Tendsto
      (fun τ : ℝ ↦ τ ^ 2 / 8 + (3 * τ / 8 * (1 + τ)) * ((1 - τ) * Real.artanh τ))
      (𝓝[<] 1) (𝓝 (1 / 8)) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  rw [J3_def]; field_simp [h1τ]; ring

/-- Equivalent linear pole coefficient $\lim_{\tau \to 1^-} (1 - \tau) J_3(\tau) = 1 / 16$. -/
theorem tendsto_one_sub_mul_J3 :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * J3 τ) (𝓝[<] 1) (𝓝 (1 / 16)) := by
  have hden : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ : ℝ)) (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ : ℝ)) 1 :=
      (continuousAt_const (y := (1 : ℝ))).add continuousAt_id
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * J3 τ / (1 + τ)) (𝓝[<] 1) (𝓝 (1 / 16)) := by
    have hq := tendsto_one_sub_sq_mul_J3.div hden (by norm_num)
    convert hq using 2; norm_num
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have hp : 1 + τ ≠ 0 := by linarith [hτ.1]
  rw [show (1 - τ) * J3 τ = (1 - τ ^ 2) * J3 τ / (1 + τ) by field_simp [hp]; ring]

private lemma tendsto_inv_one_sub_sq_nhdsLT_one :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2)⁻¹) (𝓝[<] 1) Filter.atTop := by
  have hc : ContinuousAt (fun τ : ℝ ↦ 1 - τ ^ 2) 1 := by fun_prop
  have h : Filter.Tendsto (fun τ : ℝ ↦ 1 - τ ^ 2) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun τ hτ ↦
        Set.mem_Ioi.mpr (by nlinarith [hτ.1, hτ.2])⟩
  exact tendsto_inv_nhdsGT_zero.comp h

/-- Divergence $\lim_{\tau \to 1^-} J_3(\tau) = +\infty$. -/
theorem tendsto_J3_nhdsLT_one :
    Filter.Tendsto J3 (𝓝[<] 1) Filter.atTop := by
  refine (tendsto_one_sub_sq_mul_J3.pos_mul_atTop (by norm_num)
    tendsto_inv_one_sub_sq_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  field_simp [h1τ]

/-- Divergence $\lim_{\tau \to 1^-} J_{l2}(\tau) = -\infty$. -/
theorem tendsto_Jl2_nhdsLT_one :
    Filter.Tendsto Jl2 (𝓝[<] 1) Filter.atBot := by
  have hc1m : ContinuousAt (fun τ : ℝ ↦ (1 - τ : ℝ)) 1 := by fun_prop
  have hlogm : Filter.Tendsto (fun τ : ℝ ↦ Real.log (1 - τ)) (𝓝[<] 1) Filter.atBot := by
    have h : Filter.Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc1m.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : τ < 1) ↦ sub_pos.mpr hτ⟩
    exact Real.tendsto_log_nhdsGT_zero.comp h
  have hB : Filter.Tendsto (fun τ : ℝ ↦
      τ / 4 * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2)) +
        ((τ / 4 * Real.log 2 - τ / 4 - 1 / 2) * Real.log (1 + τ) +
        τ / 8 * Real.log (1 + τ) ^ 2)) (𝓝[<] 1)
      (𝓝 ((1 / 4 * (dilogReal 0 - dilogReal 1)) + ((1 / 4 * Real.log 2 - 3 / 4) * Real.log 2 +
        1 / 8 * Real.log 2 ^ 2))) := by
    have hc1 : Filter.Tendsto (fun τ : ℝ ↦ τ / 4) (𝓝[<] 1) (𝓝 (1 / 4)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ τ / 4) 1 := continuousAt_id.div_const 4
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hc2 : Filter.Tendsto (fun τ : ℝ ↦
        (τ / 4 * Real.log 2 - τ / 4 - 1 / 2) * Real.log (1 + τ) + τ / 8 * Real.log (1 + τ) ^ 2)
        (𝓝[<] 1) (𝓝 ((1 / 4 * Real.log 2 - 3 / 4) * Real.log 2 + 1 / 8 * Real.log 2 ^ 2)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦
          (τ / 4 * Real.log 2 - τ / 4 - 1 / 2) * Real.log (1 + τ) + τ / 8 * Real.log (1 + τ) ^ 2)
          1 := by
        have hl : ContinuousAt (fun τ : ℝ ↦ Real.log (1 + τ)) 1 :=
          (Real.continuousAt_log (by norm_num)).comp
            ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id)
        exact (((((continuousAt_id.div_const 4).mul continuousAt_const).sub
          (continuousAt_id.div_const 4)).sub continuousAt_const).mul hl).add
          ((continuousAt_id.div_const 8).mul (hl.pow 2))
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num; ring
    exact (hc1.mul (tendsto_dilogReal_sub_nhdsLT_one.sub tendsto_dilogReal_add_nhdsLT_one)).add hc2
  have hS : Filter.Tendsto (fun τ : ℝ ↦
      -(τ / 8 * Real.log (1 - τ) + (τ / 4 * Real.log 2 - τ / 4 + 1 / 2)))
      (𝓝[<] 1) Filter.atTop := by
    have hτ8 : Filter.Tendsto (fun τ : ℝ ↦ τ / 8) (𝓝[<] 1) (𝓝 (1 / 8)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ τ / 8) 1 := continuousAt_id.div_const 8
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlin : Filter.Tendsto (fun τ : ℝ ↦ τ / 4 * Real.log 2 - τ / 4 + 1 / 2)
        (𝓝[<] 1) (𝓝 (1 / 4 * Real.log 2 + 1 / 4)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ τ / 4 * Real.log 2 - τ / 4 + 1 / 2) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
      ring
    exact Filter.tendsto_neg_atBot_atTop.comp
      ((hτ8.pos_mul_atBot (by norm_num) hlogm).atBot_add hlin)
  have hprod : Filter.Tendsto (fun τ : ℝ ↦
      -(-Real.log (1 - τ) *
        -(τ / 8 * Real.log (1 - τ) + (τ / 4 * Real.log 2 - τ / 4 + 1 / 2))))
      (𝓝[<] 1) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_neg_atBot_atTop.comp hlogm).atTop_mul_atTop₀ hS)
  refine (hprod.atBot_add hB).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have hp : 0 < 1 + τ := by linarith [hτ.1]
  have hm : 0 < 1 - τ := by linarith [hτ.2]
  rw [Jl2_def, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self ⟨by linarith [hτ.1], hτ.2⟩),
    Real.log_div hp.ne' hm.ne', show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
    Real.log_mul hm.ne' hp.ne']
  ring

private lemma tendsto_one_sub_mul_log_one_sub_sq_full :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ ^ 2) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hc : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ) ^ 2) 1 :=
      ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).mul
        (((Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id)).pow 2)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have h1p : Filter.Tendsto (fun τ : ℝ ↦ Real.log (1 + τ)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have h : ContinuousAt (fun τ : ℝ ↦ Real.log (1 + τ)) 1 :=
      (Real.continuousAt_log (by norm_num)).comp
        ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hmid : Filter.Tendsto (fun τ : ℝ ↦ 2 * ((1 - τ) * Real.log (1 - τ) * Real.log (1 + τ)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_one_sub_mul_log_one_sub.mul h1p).const_mul 2
  have htot : Filter.Tendsto (fun τ : ℝ ↦
      (1 - τ) * Real.log (1 - τ) ^ 2 + 2 * ((1 - τ) * Real.log (1 - τ) * Real.log (1 + τ)) +
        (1 - τ) * Real.log (1 + τ) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_one_sub_mul_log_one_sub_sq.add hmid).add hc
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
    Real.log_mul (by linarith [hτ.2]) (by linarith [hτ.1])]
  ring

private lemma tendsto_one_sub_mul_logArtanhCore :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * logArtanhCore τ) (𝓝[<] 1) (𝓝 0) := by
  have h1m : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ : ℝ)) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcP : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ) ^ 2) 1 :=
      ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).mul
        (((Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id)).pow 2)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hO : Filter.Tendsto (fun τ : ℝ ↦
      2 * ((1 - τ) * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2)) +
        2 * Real.log 2 * ((1 - τ) * Real.artanh τ))) (𝓝[<] 1) (𝓝 0) := by
    have hd := tendsto_dilogReal_sub_nhdsLT_one.sub tendsto_dilogReal_add_nhdsLT_one
    simpa using ((h1m.mul hd).add
      (tendsto_one_sub_mul_artanh.const_mul (2 * Real.log 2))).const_mul 2
  have htot : Filter.Tendsto (fun τ : ℝ ↦
      2 * ((1 - τ) * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2)) +
        2 * Real.log 2 * ((1 - τ) * Real.artanh τ)) +
        ((1 - τ) * Real.log (1 + τ) ^ 2 - (1 - τ) * Real.log (1 - τ) ^ 2))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using hO.add (hcP.sub tendsto_one_sub_mul_log_one_sub_sq)
  refine htot.congr fun τ ↦ ?_
  simp only [logArtanhCore, oddDilogCore]; ring

/-- Leading $(1 - \tau^2)^{-1}$ pole coefficient of $\phi_1(\tau)$:
$\lim_{\tau \to 1^-} (1 - \tau^2)\,\phi_1(\tau) = b_3 / 8$. -/
theorem tendsto_one_sub_sq_mul_outerPhi1 (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ) :
    Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll τ)
      (𝓝[<] 1) (𝓝 (b3 / 8)) := by
  have h1τ0 : Filter.Tendsto (fun τ : ℝ ↦ 1 - τ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ 1 - τ ^ 2) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hL : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ)) (𝓝[<] 1) (𝓝 0) := by
      have h : ContinuousAt (fun τ : ℝ ↦ (1 - τ) * Real.log (1 + τ)) 1 :=
        ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).mul
          ((Real.continuousAt_log (by norm_num)).comp
            ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hadd : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ) * Real.log (1 - τ) + (1 - τ) * Real.log (1 + τ))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_one_sub_mul_log_one_sub.add hc
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
    rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
      Real.log_mul (by linarith [hτ.2]) (by linarith [hτ.1])]
    ring
  have hJ0 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * J0 τ) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ ^ 2) * (τ ^ 2 / 2)) 1 := by fun_prop
    simpa [J0_def] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hJ1 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * J1 τ) (𝓝[<] 1) (𝓝 0) := by
    simpa using h1τ0.mul tendsto_J1_nhdsLT_one
  have hJ2 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * J2 τ) (𝓝[<] 1) (𝓝 0) := by
    have hτ : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ / 2)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ / 2)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hmul : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ / 2) * ((1 - τ) * Real.artanh τ))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using hτ.mul tendsto_one_sub_mul_artanh
    refine hmul.congr fun τ ↦ ?_
    rw [J2_def]; ring
  have hJl0 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * Jl0 τ) (𝓝[<] 1) (𝓝 0) := by
    have hcP : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * (-3 * τ ^ 2) / 2) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ ^ 2) * (-3 * τ ^ 2) / 2) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hτ2 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ ^ 2 + 1) / 2) (𝓝[<] 1) (𝓝 2) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ ^ 2 + 1) / 2) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hτA : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (2 * τ)) (𝓝[<] 1) (𝓝 4) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (2 * τ)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have htot : Filter.Tendsto (fun τ : ℝ ↦
        (1 - τ ^ 2) * (-3 * τ ^ 2) / 2 +
          (1 + τ) * (τ ^ 2 + 1) / 2 * ((1 - τ) * Real.log (1 - τ ^ 2)) +
          (1 + τ) * (2 * τ) * ((1 - τ) * Real.artanh τ)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hcP.add (hτ2.mul hL)).add (hτA.mul tendsto_one_sub_mul_artanh)
    refine htot.congr fun τ ↦ ?_
    rw [Jl0_def]; ring
  have hJl1 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * Jl1 τ) (𝓝[<] 1) (𝓝 0) := by
    have hτ4 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ / 4)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ / 4)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have h4 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) / 4) (𝓝[<] 1) (𝓝 (1 / 2)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) / 4) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have htot : Filter.Tendsto (fun τ : ℝ ↦
        (1 + τ) * (τ / 4) * ((1 - τ) * logArtanhCore τ) +
          (1 + τ) / 4 * ((1 - τ) * Real.log (1 - τ ^ 2) ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hτ4.mul tendsto_one_sub_mul_logArtanhCore).add
        (h4.mul tendsto_one_sub_mul_log_one_sub_sq_full)
    refine htot.congr fun τ ↦ ?_
    simp only [Jl1_def, logArtanhCore, oddDilogCore]; ring
  have hJl2 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * Jl2 τ) (𝓝[<] 1) (𝓝 0) := by
    have hτ8 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ / 8)) (𝓝[<] 1) (𝓝 (1 / 4)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ / 8)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hτ2 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ / 2)) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ / 2)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have h2 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) / 2) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) / 2) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have htot : Filter.Tendsto (fun τ : ℝ ↦
        (1 + τ) * (τ / 8) * ((1 - τ) * logArtanhCore τ) -
          (1 + τ) * (τ / 2) * ((1 - τ) * Real.artanh τ) -
          (1 + τ) / 2 * ((1 - τ) * Real.log (1 - τ ^ 2))) (𝓝[<] 1) (𝓝 0) := by
      simpa using ((hτ8.mul tendsto_one_sub_mul_logArtanhCore).sub
        (hτ2.mul tendsto_one_sub_mul_artanh)).sub (h2.mul hL)
    refine htot.congr fun τ ↦ ?_
    simp only [Jl2_def, logArtanhCore, oddDilogCore]; ring
  have hJll : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * Jll τ) (𝓝[<] 1) (𝓝 0) := by
    have hτ1 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * τ) (𝓝[<] 1) (𝓝 2) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * τ) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have h2 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (τ ^ 2 + 1) / 2) (𝓝[<] 1) (𝓝 2) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (τ ^ 2 + 1) / 2) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have h3 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (3 * τ ^ 2 + 1)) (𝓝[<] 1) (𝓝 8) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (3 * τ ^ 2 + 1)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have h7 : Filter.Tendsto (fun τ : ℝ ↦ (1 - τ ^ 2) * (7 * τ ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ ^ 2) * (7 * τ ^ 2)) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h8 : Filter.Tendsto (fun τ : ℝ ↦ (1 + τ) * (8 * τ)) (𝓝[<] 1) (𝓝 16) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ (1 + τ) * (8 * τ)) 1 := by fun_prop
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have htot : Filter.Tendsto (fun τ : ℝ ↦
        (1 + τ) * τ * ((1 - τ) * logArtanhCore τ) +
          (1 + τ) * (τ ^ 2 + 1) / 2 * ((1 - τ) * Real.log (1 - τ ^ 2) ^ 2) -
          (1 + τ) * (3 * τ ^ 2 + 1) * ((1 - τ) * Real.log (1 - τ ^ 2)) +
          (1 - τ ^ 2) * (7 * τ ^ 2) - (1 + τ) * (8 * τ) * ((1 - τ) * Real.artanh τ))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using ((((hτ1.mul tendsto_one_sub_mul_logArtanhCore).add
        (h2.mul tendsto_one_sub_mul_log_one_sub_sq_full)).sub (h3.mul hL)).add h7).sub
        (h8.mul tendsto_one_sub_mul_artanh)
    refine htot.congr fun τ ↦ ?_
    simp only [Jll_def, logArtanhCore, oddDilogCore]; ring
  have hsum := (((((hJ0.const_mul b0).add (hJ1.const_mul b1)).add (hJ2.const_mul b2)).add
    (tendsto_one_sub_sq_mul_J3.const_mul b3)).add ((((hJl0.const_mul bl0).add
    (hJl1.const_mul bl1)).add (hJl2.const_mul bl2)).add (hJll.const_mul bll)))
  have hlim : Filter.Tendsto (fun τ : ℝ ↦
      (b0 * ((1 - τ ^ 2) * J0 τ) + b1 * ((1 - τ ^ 2) * J1 τ) + b2 * ((1 - τ ^ 2) * J2 τ) +
        b3 * ((1 - τ ^ 2) * J3 τ)) +
        (bl0 * ((1 - τ ^ 2) * Jl0 τ) + bl1 * ((1 - τ ^ 2) * Jl1 τ) +
          bl2 * ((1 - τ ^ 2) * Jl2 τ) + bll * ((1 - τ ^ 2) * Jll τ)))
      (𝓝[<] 1) (𝓝 (b3 / 8)) := by
    convert hsum using 2; ring
  refine hlim.congr fun τ ↦ ?_
  rw [outerPhi1_def]; ring

/-- Blow-up $\lim_{\tau \to 1^-} \phi_1(\tau) = +\infty$ when $b_3 > 0$. -/
theorem tendsto_outerPhi1_nhdsLT_one {b3 : ℝ} (hb3 : 0 < b3)
    (b2 b1 b0 bl2 bl1 bl0 bll : ℝ) :
    Filter.Tendsto (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll) (𝓝[<] 1) Filter.atTop := by
  refine ((tendsto_one_sub_sq_mul_outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll).pos_mul_atTop
    (by positivity) tendsto_inv_one_sub_sq_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  field_simp [h1τ]

/-- Breakdown $\lim_{t \to \sqrt{I}^-} \phi_{\mathrm{out}}(t) = +\infty$
when $I, \epsilon, a_3 > 0$. -/
theorem tendsto_outerCompositePhi_nhdsLT_sqrt {ε a3 I : ℝ}
    (hε : 0 < ε) (ha3 : 0 < a3) (hI : 0 < I) (a2 a1 a0 al2 al1 al0 all : ℝ) :
    Filter.Tendsto (outerCompositePhi ε a3 a2 a1 a0 al2 al1 al0 all I)
      (𝓝[<] Real.sqrt I) Filter.atTop := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hb3 : 0 < outerB3 a3 I := by rw [outerB3_def]; positivity
  have hscaled : Filter.Tendsto (fun t : ℝ ↦ t / Real.sqrt I) (𝓝[<] Real.sqrt I) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : ContinuousAt (fun t : ℝ ↦ t / Real.sqrt I) (Real.sqrt I) :=
        continuousAt_id.div_const _
      simpa [div_self hsI.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t < Real.sqrt I) ↦
        (div_lt_one hsI).mpr ht⟩
  have h1 := ((tendsto_outerPhi1_nhdsLT_one hb3 (outerB2 a2 al2 I) (outerB1 a1 al1 I)
    (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1) (outerBl0 al0 all I)
    (outerBll all I)).comp hscaled).const_mul_atTop hε
  have h0 : Filter.Tendsto (outerPhi0 I) (𝓝[<] Real.sqrt I) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (I - t ^ 2) / 2) (Real.sqrt I) := by fun_prop
    rw [show outerPhi0 I = fun t : ℝ ↦ (I - t ^ 2) / 2 from funext (outerPhi0_def I)]
    simpa [Real.sq_sqrt hI.le] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb := h1.atTop_add h0
  refine hcomb.congr fun t ↦ ?_
  simp only [outerCompositePhi_def, Function.comp_apply]; ring

end BoundaryBreakdown

/-! ### Appendix G Source Notes and Counterexamples -/

section AppendixGNotes

private lemma hasDerivAt_mul_artanh_loc {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t * Real.artanh t) (Real.artanh τ + τ / (1 - τ ^ 2)) τ := by
  refine ((hasDerivAt_id' τ).fun_mul (Real.hasDerivAt_artanh hτ)).congr_deriv ?_
  simp [div_eq_mul_inv]

private lemma hasDerivAt_deriv_on_Ioo_loc {f f' g : ℝ → ℝ}
    (hf : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hf' : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (g τ) τ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv f) (g τ) τ := by
  refine (hf' τ hτ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
  exact (hf s hs).deriv

/-- Printed expression for $J_3$ in `appendix.tex` line 213 (`8 T^2 - 8` denominator). -/
def printedJ3 (τ : ℝ) : ℝ := τ ^ 2 / (8 * τ ^ 2 - 8) + 3 * τ / 8 * Real.artanh τ
theorem printedJ3_def (τ : ℝ) :
    printedJ3 τ = τ ^ 2 / (8 * τ ^ 2 - 8) + 3 * τ / 8 * Real.artanh τ := by rfl

/-- Printed $J_3$ has second derivative $1/2 \ne 1 = (1 - 0^2)^{-3}$ at $\tau = 0$ and
disagrees with $J_3$ at $\tau = 1 / 2$. -/
theorem printedJ3_deriv_ne_integrand :
    deriv (deriv printedJ3) 0 = 1 / 2 ∧
      deriv (deriv printedJ3) 0 ≠ (1 - (0 : ℝ) ^ 2)⁻¹ ^ 3 ∧
      printedJ3 (1 / 2) ≠ J3 (1 / 2) := by
  have hd1 : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt printedJ3
      (-τ / (4 * (1 - τ ^ 2) ^ 2) + 3 / 8 * Real.artanh τ + 3 * τ / (8 * (1 - τ ^ 2))) τ := by
    intro τ hτ
    have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
    have hden : 8 * τ ^ 2 - 8 ≠ 0 := by nlinarith [hτ.1, hτ.2]
    have hdR := (hasDerivAt_pow 2 τ).fun_div
      (((hasDerivAt_pow 2 τ).const_mul 8).sub_const 8) hden
    have hdA := (hasDerivAt_mul_artanh_loc hτ).const_mul (3 / 8 : ℝ)
    rw [show printedJ3 = fun t ↦ t ^ 2 / (8 * t ^ 2 - 8) + (3 / 8) * (t * Real.artanh t) by
      ext t; rw [printedJ3_def]; ring]
    refine (hdR.fun_add hdA).congr_deriv ?_
    rw [show 8 * τ ^ 2 - 8 = -(8 * (1 - τ ^ 2)) by ring]
    field_simp [h1τ]; ring
  have hdd' : HasDerivAt (deriv printedJ3) (1 / 2) 0 := by
    have hf : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt
        (fun t : ℝ ↦
          -t / (4 * (1 - t ^ 2) ^ 2) + 3 / 8 * Real.artanh t + 3 * t / (8 * (1 - t ^ 2)))
        ((1 - 3 * τ ^ 2) / (2 * (1 - τ ^ 2) ^ 3)) τ := by
      intro τ hτ
      have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
      have h4τ : 4 * (1 - τ ^ 2) ^ 2 ≠ 0 := by positivity
      have h8τ : 8 * (1 - τ ^ 2) ≠ 0 := by nlinarith [hτ.1, hτ.2]
      have hden := (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)
      have hA := (hasDerivAt_id' τ).fun_neg.fun_div ((hden.fun_pow 2).const_mul 4) h4τ
      have hB := (Real.hasDerivAt_artanh hτ).const_mul (3 / 8 : ℝ)
      have hC := ((hasDerivAt_id' τ).const_mul 3).fun_div (hden.const_mul 8) h8τ
      refine ((hA.fun_add hB).fun_add hC).congr_deriv ?_
      field_simp [h1τ]; ring
    convert hasDerivAt_deriv_on_Ioo_loc hd1 hf (τ := 0) ⟨by norm_num, by norm_num⟩ using 1
    norm_num
  have hdd_eq : deriv (deriv printedJ3) 0 = 1 / 2 := hdd'.deriv
  refine ⟨hdd_eq, by rw [hdd_eq]; norm_num, ?_⟩
  intro h
  rw [printedJ3_def, J3_def] at h
  have hrat : (1 / 2 : ℝ) ^ 2 / (8 * (1 / 2) ^ 2 - 8) =
      (1 / 2 : ℝ) ^ 2 / (8 * (1 - (1 / 2) ^ 2)) := by linarith
  norm_num at hrat

/-- Printed Mathematica expression for $J_{l2}$ in `appendix.tex` lines 220–223. -/
def printedJl2 (τ : ℝ) : ℝ :=
  (2 * (τ + 1) * dilogReal ((1 - τ) / 2) - 2 * (τ - 1) * dilogReal ((τ + 1) / 2) -
    τ * Real.log (1 - τ) ^ 2 + τ * Real.log (τ + 1) ^ 2 -
    4 * (Real.log 8 * Real.log (1 - τ) + Real.log (τ + 1) + Real.log (8 - 8 * τ) - 3 +
      2 * Real.log 2 ^ 2) +
    4 * Real.log 4 * Real.log (1 - τ) + 2 * Real.log (τ + 1) * Real.log (1 - τ) +
    (τ * (Real.log 16 - 4) - 2 * Real.log 4) * Real.artanh τ) / 8
theorem printedJl2_def (τ : ℝ) : printedJl2 τ =
    (2 * (τ + 1) * dilogReal ((1 - τ) / 2) - 2 * (τ - 1) * dilogReal ((τ + 1) / 2) -
      τ * Real.log (1 - τ) ^ 2 + τ * Real.log (τ + 1) ^ 2 -
      4 * (Real.log 8 * Real.log (1 - τ) + Real.log (τ + 1) + Real.log (8 - 8 * τ) - 3 +
        2 * Real.log 2 ^ 2) +
      4 * Real.log 4 * Real.log (1 - τ) + 2 * Real.log (τ + 1) * Real.log (1 - τ) +
      (τ * (Real.log 16 - 4) - 2 * Real.log 4) * Real.artanh τ) / 8 := by rfl

/-- Printed $J_{l2}(0) > 0$, violating the initial condition $J_{l2}(0) = 0$. -/
theorem printedJl2_zero_ne :
    printedJl2 0 = Real.pi ^ 2 / 24 - 5 / 4 * Real.log 2 ^ 2 - 3 / 2 * Real.log 2 + 3 / 2 ∧
      0 < printedJl2 0 ∧ printedJl2 0 ≠ Jl2 0 := by
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hval : printedJl2 0 =
      Real.pi ^ 2 / 24 - 5 / 4 * Real.log 2 ^ 2 - 3 / 2 * Real.log 2 + 3 / 2 := by
    simp only [printedJl2_def, zero_add, zero_sub, sub_zero, mul_zero, zero_mul, Real.log_one,
      Real.artanh_zero, mul_one, mul_neg, dilogReal_half, hlog8]
    ring
  have hpos : 0 < printedJl2 0 := by
    rw [hval]
    nlinarith [Real.pi_gt_d2, Real.pi_pos, Real.log_two_lt_d9, Real.log_two_gt_d9]
  exact ⟨hval, hpos, by rw [Jl2_zero]; exact hpos.ne'⟩

/-- Printed Mathematica expression for $J_{l1}$ in `appendix.tex` lines 225–228. -/
def printedJl1 (τ : ℝ) : ℝ :=
  (2 * (τ - 1) * dilogReal ((1 - τ) / 2) - 2 * (τ + 1) * dilogReal ((τ + 1) / 2) -
    2 * (τ - 1) * Real.log (1 - τ) ^ 2 + Real.log (1 - τ) ^ 2 +
    (τ + 1) * Real.log (τ + 1) ^ 2 +
    (2 * (τ - 1) * Real.log (1 - τ) + Real.log 4) * Real.log (1 - τ) -
    τ * Real.log (1 - τ) * Real.log (4 * (1 - τ)) +
    (τ + 1) * Real.log 4 * Real.log (τ + 1) + 8 - 2 * Real.log 4) / 4
theorem printedJl1_def (τ : ℝ) : printedJl1 τ =
    (2 * (τ - 1) * dilogReal ((1 - τ) / 2) - 2 * (τ + 1) * dilogReal ((τ + 1) / 2) -
      2 * (τ - 1) * Real.log (1 - τ) ^ 2 + Real.log (1 - τ) ^ 2 +
      (τ + 1) * Real.log (τ + 1) ^ 2 +
      (2 * (τ - 1) * Real.log (1 - τ) + Real.log 4) * Real.log (1 - τ) -
      τ * Real.log (1 - τ) * Real.log (4 * (1 - τ)) +
      (τ + 1) * Real.log 4 * Real.log (τ + 1) + 8 - 2 * Real.log 4) / 4 := by rfl

/-- Printed $J_{l1}(0) > 0$, violating the initial condition $J_{l1}(0) = 0$. -/
theorem printedJl1_zero_ne :
    printedJl1 0 = -Real.pi ^ 2 / 12 + Real.log 2 ^ 2 / 2 - Real.log 2 + 2 ∧
      0 < printedJl1 0 ∧ printedJl1 0 ≠ Jl1 0 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hval : printedJl1 0 = -Real.pi ^ 2 / 12 + Real.log 2 ^ 2 / 2 - Real.log 2 + 2 := by
    simp only [printedJl1_def, zero_sub, zero_add, sub_zero, zero_mul, Real.log_one,
      mul_zero, dilogReal_half, hlog4]
    ring
  have hpos : 0 < printedJl1 0 := by
    rw [hval]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.log_two_lt_d9, Real.log_two_gt_d9]
  exact ⟨hval, hpos, by rw [Jl1_zero]; exact hpos.ne'⟩

/-- Printed Mathematica expression for $J_{ll}$ in `appendix.tex` lines 233–237. -/
def printedJll (τ : ℝ) : ℝ :=
  (4 * (τ - 1) * dilogReal ((1 - τ) / 2) - 4 * (τ + 1) * dilogReal ((τ + 1) / 2) + 14 * τ ^ 2 +
    Real.log (1 - τ) * (-6 * τ ^ 2 + 2 * (τ ^ 2 - 1) * Real.log (τ + 1) +
      4 * (τ - 1) * Real.log (1 - τ) - 2 + Real.log 16) +
    (τ - 3) * (τ - 1) * Real.log (1 - τ) ^ 2 - 2 * (τ - 1) * Real.log (1 - τ) ^ 2 +
    (τ + 1) ^ 2 * Real.log (τ + 1) ^ 2 - 4 * τ * (Real.log 2 - 2) * Real.log (1 - τ) -
    2 * (τ + 1) * (3 * τ + 1 - Real.log 4) * Real.log (τ + 1) + 16 - 8 * Real.log 2) / 2
theorem printedJll_def (τ : ℝ) : printedJll τ =
    (4 * (τ - 1) * dilogReal ((1 - τ) / 2) - 4 * (τ + 1) * dilogReal ((τ + 1) / 2) +
      14 * τ ^ 2 + Real.log (1 - τ) * (-6 * τ ^ 2 + 2 * (τ ^ 2 - 1) * Real.log (τ + 1) +
        4 * (τ - 1) * Real.log (1 - τ) - 2 + Real.log 16) +
      (τ - 3) * (τ - 1) * Real.log (1 - τ) ^ 2 - 2 * (τ - 1) * Real.log (1 - τ) ^ 2 +
      (τ + 1) ^ 2 * Real.log (τ + 1) ^ 2 - 4 * τ * (Real.log 2 - 2) * Real.log (1 - τ) -
      2 * (τ + 1) * (3 * τ + 1 - Real.log 4) * Real.log (τ + 1) + 16 - 8 * Real.log 2) / 2 := by
  rfl

/-- Printed $J_{ll}(0) > 0$, violating the initial condition $J_{ll}(0) = 0$. -/
theorem printedJll_zero_ne :
    printedJll 0 = -Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2 - 4 * Real.log 2 + 8 ∧
      0 < printedJll 0 ∧ printedJll 0 ≠ Jll 0 := by
  have hval : printedJll 0 = -Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2 - 4 * Real.log 2 + 8 := by
    simp only [printedJll_def, zero_sub, zero_add, sub_zero, zero_mul, Real.log_one,
      mul_zero, dilogReal_half]
    ring
  have hpos : 0 < printedJll 0 := by
    rw [hval, show -Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2 - 4 * Real.log 2 + 8 =
      4 * (-Real.pi ^ 2 / 12 + Real.log 2 ^ 2 / 2 - Real.log 2 + 2) by ring]
    linarith [printedJl1_zero_ne.1, printedJl1_zero_ne.2.1]
  exact ⟨hval, hpos, by rw [Jll_zero]; exact hpos.ne'⟩

end AppendixGNotes

end Papers.arxiv_2302_08335
