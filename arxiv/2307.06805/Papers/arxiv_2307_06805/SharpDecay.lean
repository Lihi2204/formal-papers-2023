module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankar A. Deka, Sriram S. K. S. Narayanan, Umesh Vaidya,
"Path-Integral Formula for Computing Koopman Eigenfunctions",
arXiv:2307.06805, https://arxiv.org/abs/2307.06805.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2307_06805.Defs

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Sharp Exponential Decay Near Hurwitz Equilibria and Quadratic Taylor Bounds

This module provides the analytic decay and Taylor estimates underpinning the path-integral
convergence theorems for principal Koopman eigenfunctions:

1. **Sharp linear exponential bound**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_norm_exp_smul_le_of_re_le`):
   if every complex root of the characteristic polynomial of `A : E →L[ℝ] E` has real part at most
   `μ`, then for every `ε > 0` there exists `K > 0` such that
   `‖exp (t • A)‖ ≤ K * exp ((μ + ε) * t)` for all `t ≥ 0`.
2. **Sharp nonlinear local exponential decay**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_ball_sharpExpDecay_of_hasFDerivAt`): for a
   `C¹`-at-`0` vector field `f : E → E` with `f 0 = 0`, `HasFDerivAt f A 0`, and all eigenvalues of
   `A` having real part at most `μ < 0`, every decay rate `γ ∈ (μ, 0)` holds uniformly on a small
   ball around `0`: there exist `δ > 0` and `C > 0` such that every forward solution starting in
   `‖x 0‖ < δ` satisfies `‖x t‖ ≤ C * exp (γ * t) * ‖x 0‖` for all `t ≥ 0`. This is proved under
   standard Lean axioms via variation of constants and Gronwall's inequality, without invoking
   Hartman–Grobman.
3. **Global sharp decay on the domain of attraction**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_exp_decay_on_domainOfAttraction`): for
   every `x₀` in the domain of attraction of `0` and every `γ ∈ (μ, 0)`, there exists `C > 0` such
   that `‖s t x₀‖ ≤ C * exp (γ * t)` for all `t ≥ 0`.
4. **Quadratic Taylor bound for `C²` purely nonlinear functions**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_norm_le_const_mul_norm_sq_of_contDiffOn`):
   if `h : E → F` is `C²` on an open neighborhood `X` of `0` with `h 0 = 0` and
   `HasFDerivAt h (0 : E →L[ℝ] F) 0`, then there exist `ε > 0` and `c > 0` such that
   `‖h x‖ ≤ c * ‖x‖ ^ 2` for all `‖x‖ ≤ ε`.

## Main declarations

- `Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_norm_exp_smul_le_of_re_le`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_ball_sharpExpDecay_of_hasFDerivAt`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_exp_decay_on_domainOfAttraction`
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.exists_norm_le_const_mul_norm_sq_of_contDiffOn`

## Source correspondence

Supports the proofs of Theorem 2 and Theorem 3 in Section III-A of Deka, Narayanan, and Vaidya
(arXiv:2307.06805v1).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2307_06805.KoopmanPathIntegral

section LinearSharpBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sharp linear semigroup norm bound**: if every complex eigenvalue `z` of `A : E →L[ℝ] E`
satisfies `z.re ≤ μ`, then for every `ε > 0` there exists `K > 0` such that
`‖exp (t • A)‖ ≤ K * Real.exp ((μ + ε) * t)` for all `t ≥ 0`. -/
theorem exists_norm_exp_smul_le_of_re_le (A : E →L[ℝ] E) {μ : ℝ}
    (hμ : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖exp (t • A)‖ ≤ K * Real.exp ((μ + ε) * t) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hchar : aeval A (A : E →ₗ[ℝ] E).charpoly = 0 :=
    ContinuousLinearMap.coe_injective (by
      rw [ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.toLinearMap_zero]
      exact LinearMap.aeval_self_charpoly _)
  let γ : ℝ := μ + ε
  let B : E →L[ℝ] E := A - γ • (1 : E →L[ℝ] E)
  let q : ℝ[X] := (A : E →ₗ[ℝ] E).charpoly.comp (X + C γ)
  have hBq : aeval B q = 0 := by
    rw [show q = (A : E →ₗ[ℝ] E).charpoly.comp (X + C γ) from rfl, aeval_comp, map_add, aeval_X,
      aeval_C, Algebra.algebraMap_eq_smul_one]
    have hadd : B + γ • (1 : E →L[ℝ] E) = A := sub_add_cancel A _
    rw [hadd, hchar]
  have hq_roots : ∀ z : ℂ, aeval z q = 0 → z.re < 0 := by
    intro z hz
    rw [show q = (A : E →ₗ[ℝ] E).charpoly.comp (X + C γ) from rfl, aeval_comp, map_add, aeval_X,
      aeval_C, Complex.coe_algebraMap] at hz
    have hre := hμ (z + γ) hz
    rw [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  obtain ⟨K, α, hK, hα, hdecay⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hBq hq_roots
  refine ⟨K, hK, fun t ht ↦ ?_⟩
  have hsplit : t • A = t • B + (γ * t) • (1 : E →L[ℝ] E) := by
    change t • A = t • (A - γ • (1 : E →L[ℝ] E)) + (γ * t) • (1 : E →L[ℝ] E)
    rw [smul_sub, smul_smul, mul_comm t γ, sub_add_cancel]
  rw [hsplit, exp_add_of_commute ((Commute.one_right _).smul_right _),
    NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  have hBt : ‖exp (t • B)‖ ≤ K := by
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (hdecay t ht).trans (by nlinarith)
  exact mul_le_mul_of_nonneg_right hBt (Real.exp_nonneg _)

end LinearSharpBound

section NonlinearSharpDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Variation-of-constants formula** on `[0, t]` for a forward solution `x` of `x' = f(x)`
written as `x' = A x + (f x - A x)` with `f` continuous along `x`. -/
private lemma variation_of_constants_Icc {f : E → E} {A : E →L[ℝ] E} {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x τ)) (Ici 0) τ)
    (hfx_cont : ContinuousOn (fun τ ↦ f (x τ)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t = exp (t • A) (x 0) +
      ∫ s in (0 : ℝ)..t, exp ((t - s) • A) (nonlinearPart f A (x s)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g : ℝ → E := fun s ↦ nonlinearPart f A (x s)
  let u : ℝ → E := fun s ↦ exp ((t - s) • A) (x s)
  have hu_cont : ContinuousOn u (Icc 0 t) := by
    have hexp_c : Continuous (fun τ : ℝ ↦ exp ((t - τ) • A)) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    exact hexp_c.continuousOn.clm_apply (hx_cont.mono Icc_subset_Ici_self)
  have hu_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivWithinAt u (exp ((t - s) • A) (g s)) (Ioi s) s := by
    intro s hs
    have h1 : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun τ : ℝ ↦ exp ((t - τ) • A))
        (-(exp ((t - s) • A) * A)) s := by
      have hcomp := HasDerivAt.scomp s (hasDerivAt_exp_smul_const A (t - s)) h1
      simpa only [Function.comp_def, neg_one_smul, neg_smul, one_smul] using hcomp
    have hx' : HasDerivWithinAt x (f (x s)) (Ioi s) s :=
      (hx_deriv s hs.1.le).mono fun r (hr : s < r) ↦ le_of_lt (hs.1.trans hr)
    have hclm := (h2.hasDerivWithinAt (s := Ioi s)).clm_apply hx'
    refine hclm.congr_deriv ?_
    simp only [g, nonlinearPart_apply, neg_apply, mul_apply_eq_comp, map_sub]
    abel
  have hint : IntervalIntegrable (fun s ↦ exp ((t - s) • A) (g s)) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ exp ((t - s) • A) (g s)) (Icc 0 t) := by
      have hexp_cont : Continuous (fun s : ℝ ↦ exp ((t - s) • A)) :=
        (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        (hfx_cont.mono Icc_subset_Ici_self).sub
          (A.continuous.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self))
      exact hexp_cont.continuousOn.clm_apply hg_cont
    exact hcont.intervalIntegrable_of_Icc ht
  have hftc : ∫ s in (0 : ℝ)..t, exp ((t - s) • A) (g s) = u t - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hu_cont hu_deriv hint
  have hut : u t = x t := by simp [u]
  have hu0 : u 0 = exp (t • A) (x 0) := by simp [u]
  rw [hftc, hut, hu0, add_sub_cancel]

/-- **Sharp nonlinear local exponential decay near a Hurwitz equilibrium**: let `f : E → E` be
continuous on an open neighborhood `X` of `0` with `f 0 = 0`, `HasFDerivAt f A 0`, and every
complex eigenvalue `z` of `A` satisfying `z.re ≤ μ < 0`. Then for every `γ ∈ (μ, 0)` there exist
`δ > 0` and `C > 0` such that every forward solution `x : ℝ → E` of `x' = f(x)` on `[0, ∞)` with
`‖x 0‖ < δ` satisfies `‖x t‖ ≤ C * Real.exp (γ * t) * ‖x 0‖` for all `t ≥ 0`. -/
theorem exists_ball_sharpExpDecay_of_hasFDerivAt {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) {μ : ℝ}
    (hμ : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ μ) (hμ_neg : μ < 0)
    {γ : ℝ} (hμγ : μ < γ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t) →
        ‖x 0‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (γ * t) * ‖x 0‖ := by
  have hA_hurwitz : A.IsHurwitzStable :=
    ContinuousLinearMap.isHurwitzStable_iff.mpr fun z hz ↦ (hμ z hz).trans_lt hμ_neg
  let γ₁ : ℝ := (μ + γ) / 2
  have hμγ₁ : 0 < γ₁ - μ := by dsimp [γ₁]; linarith
  obtain ⟨K, hK, hKexp⟩ := exists_norm_exp_smul_le_of_re_le A hμ hμγ₁
  have hγ₁_eq : μ + (γ₁ - μ) = γ₁ := by ring
  rw [hγ₁_eq] at hKexp
  let η : ℝ := (γ - γ₁) / (2 * K)
  have hη : 0 < η := by
    have : 0 < γ - γ₁ := by dsimp [γ₁]; linarith
    positivity
  obtain ⟨r₁, hr₁, hball_X⟩ := Metric.isOpen_iff.mp hX 0 h0X
  obtain ⟨r₂, hr₂, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfA.isLittleO hη)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨δ, ⟨hδ_pos, _⟩, _, _, _, _, hlocal⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hf0 hfA hA_hurwitz
  refine ⟨δ, hδ_pos, K, hK, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  have hball : ∀ t ≥ (0 : ℝ), ‖x t‖ < r := fun t ht ↦ by
    have := (hlocal x hx_cont hx_deriv (by simpa using hx0) t ht).1
    simpa using this
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ X := fun t ht ↦ hball_X
    (by rw [Metric.mem_ball, dist_zero_right]; exact (hball t ht).trans_le (min_le_left _ _))
  have hfx_cont : ContinuousOn (fun τ ↦ f (x τ)) (Ici 0) :=
    hf_cont.comp hx_cont fun t ht ↦ hx_mem t ht
  have hrem_x : ∀ s ≥ (0 : ℝ), ‖nonlinearPart f A (x s)‖ ≤ η * ‖x s‖ := fun s hs ↦ by
    have hs2 : dist (x s) 0 < r₂ := by
      rw [dist_zero_right]; exact (hball s hs).trans_le (min_le_right _ _)
    simpa only [nonlinearPart_apply, hf0, sub_zero] using hrem hs2
  let v : ℝ → ℝ := fun t ↦ Real.exp (-γ₁ * t) * ‖x t‖
  have hv_cont : ContinuousOn v (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hx_cont.norm
  have hv_le : ∀ t ≥ (0 : ℝ), v t ≤ K * ‖x 0‖ + (K * η) * ∫ s in (0 : ℝ)..t, v s := by
    intro t ht
    have hvoc := variation_of_constants_Icc (A := A) hx_cont hx_deriv hfx_cont ht
    have hnorm_voc : ‖x t‖ ≤ ‖exp (t • A) (x 0)‖ +
        ‖∫ s in (0 : ℝ)..t, exp ((t - s) • A) (nonlinearPart f A (x s))‖ := by
      rw [hvoc]; exact norm_add_le _ _
    have hterm1 : ‖exp (t • A) (x 0)‖ ≤ K * Real.exp (γ₁ * t) * ‖x 0‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hKexp t ht) (norm_nonneg _))
    have hterm2 : ‖∫ s in (0 : ℝ)..t, exp ((t - s) • A) (nonlinearPart f A (x s))‖ ≤
        ∫ s in (0 : ℝ)..t, (K * η * Real.exp (γ₁ * t)) * v s := by
      have hint_rhs : IntervalIntegrable
          (fun s ↦ (K * η * Real.exp (γ₁ * t)) * v s) volume 0 t :=
        ((hv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht).const_mul _
      refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hint_rhs
      filter_upwards with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      calc ‖exp ((t - s) • A) (nonlinearPart f A (x s))‖
          ≤ ‖exp ((t - s) • A)‖ * ‖nonlinearPart f A (x s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (γ₁ * (t - s))) * (η * ‖x s‖) :=
            mul_le_mul (hKexp (t - s) hts) (hrem_x s hs0) (norm_nonneg _) (by positivity)
        _ = (K * η * Real.exp (γ₁ * t)) * (Real.exp (-γ₁ * s) * ‖x s‖) := by
            have hexp : Real.exp (γ₁ * (t - s)) = Real.exp (γ₁ * t) * Real.exp (-γ₁ * s) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
        _ = (K * η * Real.exp (γ₁ * t)) * v s := rfl
    rw [intervalIntegral.integral_const_mul] at hterm2
    have hxt : ‖x t‖ ≤ K * Real.exp (γ₁ * t) * ‖x 0‖ +
        (K * η * Real.exp (γ₁ * t)) * ∫ s in (0 : ℝ)..t, v s :=
      hnorm_voc.trans (add_le_add hterm1 hterm2)
    have hmul := mul_le_mul_of_nonneg_left hxt (Real.exp_nonneg (-γ₁ * t))
    have hcancel : Real.exp (-γ₁ * t) * Real.exp (γ₁ * t) = 1 := by
      rw [← Real.exp_add]
      have hz : -γ₁ * t + γ₁ * t = 0 := by ring
      rw [hz, Real.exp_zero]
    calc v t = Real.exp (-γ₁ * t) * ‖x t‖ := rfl
      _ ≤ Real.exp (-γ₁ * t) * (K * Real.exp (γ₁ * t) * ‖x 0‖ +
            (K * η * Real.exp (γ₁ * t)) * ∫ s in (0 : ℝ)..t, v s) := hmul
      _ = K * (Real.exp (-γ₁ * t) * Real.exp (γ₁ * t)) * ‖x 0‖ +
            (K * η) * (Real.exp (-γ₁ * t) * Real.exp (γ₁ * t)) * (∫ s in (0 : ℝ)..t, v s) := by
          ring
      _ = K * ‖x 0‖ + (K * η) * ∫ s in (0 : ℝ)..t, v s := by rw [hcancel, mul_one, mul_one]
  intro t ht
  have hvt : v t ≤ K * ‖x 0‖ * Real.exp ((K * η) * t) := by
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := t)
      (c := K * ‖x 0‖) (K := K * η) (hv_cont.mono Icc_subset_Ici_self) (by positivity)
      (fun u hu ↦ hv_le u hu.1) t ⟨ht, le_rfl⟩
    simpa only [sub_zero] using hgr
  have hKη : γ₁ + K * η ≤ γ := by
    have h1 : K * η = (γ - γ₁) / 2 := by dsimp [η]; field_simp [hK.ne']
    rw [h1]; dsimp [γ₁]; linarith
  calc ‖x t‖ = Real.exp (γ₁ * t) * v t := by
        dsimp [v]; rw [← mul_assoc, ← Real.exp_add]
        have : γ₁ * t + -γ₁ * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (γ₁ * t) * (K * ‖x 0‖ * Real.exp ((K * η) * t)) :=
        mul_le_mul_of_nonneg_left hvt (Real.exp_nonneg _)
    _ = K * (Real.exp (γ₁ * t) * Real.exp ((K * η) * t)) * ‖x 0‖ := by ring
    _ = K * Real.exp ((γ₁ + K * η) * t) * ‖x 0‖ := by
        have hexp_eq : Real.exp (γ₁ * t) * Real.exp ((K * η) * t) =
            Real.exp ((γ₁ + K * η) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
    _ ≤ K * Real.exp (γ * t) * ‖x 0‖ := by
        gcongr

/-- **Global sharp exponential decay on the domain of attraction**: for a forward flow `s` of
`x' = f(x)` on an open set `X ∋ 0` with `f` continuous on `X`, `f 0 = 0`, `HasFDerivAt f A 0`, and
all eigenvalues of `A` having real part at most `μ < 0`, every `x₀ ∈ domainOfAttraction s X` and
every decay rate `γ ∈ (μ, 0)` admit `C > 0` such that `‖s t x₀‖ ≤ C * Real.exp (γ * t)` for all
`t ≥ 0`. -/
theorem exists_exp_decay_on_domainOfAttraction {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) {μ : ℝ}
    (hμ : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ μ) (hμ_neg : μ < 0)
    {s : ℝ → E → E} (hs : IsForwardFlowOf f X s) {x₀ : E}
    (hx₀ : x₀ ∈ domainOfAttraction s X) {γ : ℝ} (hμγ : μ < γ) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖s t x₀‖ ≤ C * Real.exp (γ * t) := by
  obtain ⟨δ, hδ, K, hK, hlocal⟩ :=
    exists_ball_sharpExpDecay_of_hasFDerivAt hX h0X hf_cont hf0 hfA hμ hμ_neg hμγ
  have hev : ∀ᶠ t : ℝ in atTop, ‖s t x₀‖ < δ := by
    have hnorm : Tendsto (fun t ↦ ‖s t x₀‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hx₀.2.norm
    exact hnorm.eventually (Iio_mem_nhds hδ)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  let T : ℝ := max 0 T₀
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTsT : ‖s T x₀‖ < δ := hT₀ T (le_max_right _ _)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-γ * t) * ‖s t x₀‖
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hs.continuousOn_orbit hx₀.1).mono Icc_subset_Ici_self).norm
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    hg_cont).isBounded.subset_closedBall (0 : ℝ)
  let C₁ : ℝ := max M 1
  let C₂ : ℝ := K * ‖s T x₀‖ * Real.exp (-γ * T)
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    (le_max_left C₁ C₂)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · have hg_mem : g t ∈ closedBall (0 : ℝ) M := hM ⟨t, ⟨ht, htT⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hg_mem
    have hgle : g t ≤ C := ((le_abs_self _).trans hg_mem).trans
      ((le_max_left M 1).trans (le_max_left C₁ C₂))
    calc ‖s t x₀‖ = g t * Real.exp (γ * t) := by
          dsimp [g]; rw [mul_right_comm, ← Real.exp_add]
          have : -γ * t + γ * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
      _ ≤ C * Real.exp (γ * t) := mul_le_mul_of_nonneg_right hgle (Real.exp_nonneg _)
  · let y : ℝ → E := fun τ ↦ s (τ + T) x₀
    have hy_eq : ∀ τ ≥ (0 : ℝ), y τ = s τ (s T x₀) := fun τ hτ ↦ hs.map_add hx₀.1 hτ hT0
    have hy_cont : ContinuousOn y (Ici 0) :=
      (hs.continuousOn_orbit (hs.mapsTo hx₀.1 hT0)).congr fun τ hτ ↦ hy_eq τ hτ
    have hy_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y (f (y τ)) (Ici 0) τ := fun τ hτ ↦ by
      have h1 := hs.hasDerivWithinAt (hs.mapsTo hx₀.1 hT0) hτ
      exact (h1.congr (fun u hu ↦ hy_eq u hu) (hy_eq τ hτ)).congr_deriv (by rw [hy_eq τ hτ])
    have hy0 : ‖y 0‖ < δ := by simpa only [y, zero_add] using hTsT
    have hdec := hlocal y hy_cont hy_deriv hy0 (t - T) (sub_nonneg.mpr hTt.le)
    have hyt : y (t - T) = s t x₀ := by simp [y]
    have hy0_eq : y 0 = s T x₀ := by simp [y]
    rw [hyt, hy0_eq] at hdec
    have hC2_le : C₂ ≤ C := le_max_right C₁ C₂
    calc ‖s t x₀‖ ≤ K * Real.exp (γ * (t - T)) * ‖s T x₀‖ := hdec
      _ = C₂ * Real.exp (γ * t) := by
          dsimp [C₂]
          have hexp : Real.exp (γ * (t - T)) = Real.exp (-γ * T) * Real.exp (γ * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      _ ≤ C * Real.exp (γ * t) := mul_le_mul_of_nonneg_right hC2_le (Real.exp_nonneg _)

end NonlinearSharpDecay

section QuadraticTaylorBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Quadratic Taylor bound for `C²` purely nonlinear functions**: if `h : E → F` is `C²` on an
open neighborhood `X` of `0` with `h 0 = 0` and `HasFDerivAt h (0 : E →L[ℝ] F) 0`, then there exist
`ε > 0` and `c > 0` such that `closedBall 0 ε ⊆ X` and `‖h x‖ ≤ c * ‖x‖ ^ 2` for all `x` with
`‖x‖ ≤ ε`. -/
theorem exists_norm_le_const_mul_norm_sq_of_contDiffOn {h : E → F} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hh : ContDiffOn ℝ 2 h X) (hh0 : h 0 = 0)
    (hh'0 : HasFDerivAt h (0 : E →L[ℝ] F) 0) :
    ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      closedBall (0 : E) ε ⊆ X ∧ ∀ x : E, ‖x‖ ≤ ε → ‖h x‖ ≤ c * ‖x‖ ^ 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hX 0 h0X
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hsub : closedBall (0 : E) ε ⊆ X :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ h) X := by
    have h2 : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞) := by norm_num
    exact hh.fderiv_of_isOpen hX h2
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ h)) (closedBall 0 ε) :=
    (hfd_c1.continuousOn_fderiv_of_isOpen hX le_rfl).mono hsub
  have hcomp : IsCompact (closedBall (0 : E) ε) := isCompact_closedBall 0 ε
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hfd2_cont).isBounded.subset_closedBall 0
  let c : ℝ := max M 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hfd2_le : ∀ z ∈ closedBall (0 : E) ε, ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ c := fun z hz ↦ by
    have hmem : fderiv ℝ (fderiv ℝ h) z ∈ closedBall 0 M := hM ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left M 1)
  have hfd1_le : ∀ z ∈ closedBall (0 : E) ε, ‖fderiv ℝ h z‖ ≤ c * ‖z‖ := fun z hz ↦ by
    have hdiff : ∀ w ∈ closedBall (0 : E) ε, DifferentiableAt ℝ (fderiv ℝ h) w := fun w hw ↦
      (hfd_c1.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds (hsub hw))
    have hmvt := (convex_closedBall (0 : E) ε).norm_image_sub_le_of_norm_fderiv_le
      hdiff hfd2_le (mem_closedBall_self hε.le) hz
    simpa only [hh'0.fderiv, sub_zero] using hmvt
  refine ⟨ε, hε, c, hc, hsub, fun x hx ↦ ?_⟩
  have hsub_x : closedBall (0 : E) ‖x‖ ⊆ closedBall (0 : E) ε := closedBall_subset_closedBall hx
  have hdiff_h : ∀ z ∈ closedBall (0 : E) ‖x‖, DifferentiableAt ℝ h z := fun z hz ↦
    (hh.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds (hsub (hsub_x hz)))
  have hbound_h : ∀ z ∈ closedBall (0 : E) ‖x‖, ‖fderiv ℝ h z‖ ≤ c * ‖x‖ := fun z hz ↦ by
    have h1 := hfd1_le z (hsub_x hz)
    have hz_le : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact h1.trans (mul_le_mul_of_nonneg_left hz_le hc.le)
  have hx_mem : x ∈ closedBall (0 : E) ‖x‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hmvt_h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    hdiff_h hbound_h (mem_closedBall_self (norm_nonneg x)) hx_mem
  rw [hh0, sub_zero, sub_zero] at hmvt_h
  exact hmvt_h.trans_eq (by ring)

end QuadraticTaylorBound

end Papers.arxiv_2307_06805.KoopmanPathIntegral
