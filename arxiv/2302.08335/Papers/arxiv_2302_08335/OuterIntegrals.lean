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

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.1 Outer Problem Rescaling and Appendix G Exact Double Integrals

Formalizes the leading-order and $O(\epsilon)$ outer expansion setup for the reduced nutation ODE,
the Appendix F time-rescaled coefficients, and the exact closed-form double integrals $J_0$–$J_3$,
$J_{l0}$–$J_{l2}$, $J_{ll}$ of Appendix G vanishing with zero slope at $\tau = 0$.

## Main declarations

* `Papers.arxiv_2302_08335.outerPhi0`, `reducedPerturbRHS`, `outerOrder1RHS`, `outerB3`–`outerB0`,
  `outerBl2`–`outerBll`, `rescaled_reducedPerturbRHS_eq_outerOrder1RHS`.
* `Papers.arxiv_2302_08335.dilogReal`, `J0`–`J3`, `Jl0`–`Jl2`, `Jll`, with second-derivative and
  iterated `intervalIntegral` characterizations on `(-1, 1)`.
* `Papers.arxiv_2302_08335.outerPhi1`, `outerPhi1_zero`, `differentiableAt_outerPhi1`,
  `hasDerivAt_outerPhi1_zero`, `deriv_outerPhi1_zero`, `hasDerivAt_deriv_outerPhi1`.

## Source correspondence

* Section 5.1 , ,
  , ,
  (`main.tex`, lines 757–812).
* Appendix F  and Appendix G
  (`appendix.tex`, lines 198–240).
-/

public section
noncomputable section

namespace Papers.arxiv_2302_08335

/-! ### Leading-Order Outer Problem & Appendix F Time Rescaling -/

section LeadingOrderAndRescaling

/-- Leading-order outer nutation angle $\phi_0(t) = (I - t^2) / 2$. -/
def outerPhi0 (I t : ℝ) : ℝ := (I - t ^ 2) / 2
theorem outerPhi0_def (I t : ℝ) : outerPhi0 I t = (I - t ^ 2) / 2 := by rfl

/-- First derivative $\phi_0'(t) = -t$. -/
theorem hasDerivAt_outerPhi0 (I t : ℝ) : HasDerivAt (outerPhi0 I) (-t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (I - s ^ 2) / 2) (-t) t := by
    convert (((hasDerivAt_const t I).fun_sub (hasDerivAt_pow 2 t)).div_const (2 : ℝ)) using 1
    ring
  rw [show outerPhi0 I = fun s : ℝ ↦ (I - s ^ 2) / 2 from funext (outerPhi0_def I)]
  exact h

/-- Explicit `deriv (outerPhi0 I) t = -t`. -/
theorem deriv_outerPhi0 (I t : ℝ) : deriv (outerPhi0 I) t = -t :=
  (hasDerivAt_outerPhi0 I t).deriv

/-- Leading-order outer ODE $\phi_0''(t) = -1$. -/
theorem hasDerivAt_deriv_outerPhi0 (I t : ℝ) : HasDerivAt (deriv (outerPhi0 I)) (-1) t := by
  rw [show deriv (outerPhi0 I) = fun s : ℝ ↦ -s from funext (deriv_outerPhi0 I)]
  exact (hasDerivAt_id' t).fun_neg

/-- Initial value $\phi_0(0) = I / 2$. -/
theorem outerPhi0_zero (I : ℝ) : outerPhi0 I 0 = I / 2 := by simp [outerPhi0_def]

/-- Initial slope $\phi_0'(0) = 0$. -/
theorem deriv_outerPhi0_zero (I : ℝ) : deriv (outerPhi0 I) 0 = 0 := by
  simp [deriv_outerPhi0]

/-- Leading-order outer touchdown $\phi_0(\sqrt{I}) = 0$ for $0 \le I$. -/
theorem outerPhi0_sqrt {I : ℝ} (hI : 0 ≤ I) : outerPhi0 I (Real.sqrt I) = 0 := by
  rw [outerPhi0_def, Real.sq_sqrt hI, sub_self, zero_div]

/-- Positivity $\phi_0(t) > 0$ on $|t| < \sqrt{I}$ for $I > 0$. -/
theorem outerPhi0_pos {I t : ℝ} (hI : 0 < I) (ht : |t| < Real.sqrt I) : 0 < outerPhi0 I t := by
  rw [outerPhi0_def]
  have hsq : t ^ 2 < I := by
    have := sq_lt_sq' (by linarith [abs_lt.mp ht]) (abs_lt.mp ht).2
    rwa [Real.sq_sqrt hI.le] at this
  linarith

/-- Scaled leading-order outer angle $\phi_0(\sqrt{I}\,\tau) = (I / 2)(1 - \tau^2)$. -/
theorem outerPhi0_rescaled {I : ℝ} (hI : 0 ≤ I) (τ : ℝ) :
    outerPhi0 I (Real.sqrt I * τ) = (I / 2) * (1 - τ ^ 2) := by
  rw [outerPhi0_def, mul_pow, Real.sq_sqrt hI]; ring

/-- Perturbation right-hand side of the reduced $\phi$-ODE divided by $\epsilon$. -/
def reducedPerturbRHS (a3 a2 a1 a0 al2 al1 al0 all φ : ℝ) : ℝ :=
  a3 / φ ^ 3 + al2 * Real.log φ / φ ^ 2 + a2 / φ ^ 2 + al1 * Real.log φ / φ + a1 / φ +
    all * Real.log φ ^ 2 + al0 * Real.log φ + a0
theorem reducedPerturbRHS_def (a3 a2 a1 a0 al2 al1 al0 all φ : ℝ) :
    reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all φ =
      a3 / φ ^ 3 + al2 * Real.log φ / φ ^ 2 + a2 / φ ^ 2 + al1 * Real.log φ / φ + a1 / φ +
        all * Real.log φ ^ 2 + al0 * Real.log φ + a0 := by rfl

/-- Rescaled order-$\epsilon$ outer ODE right-hand side in $\tau = t / \sqrt{I}$. -/
def outerOrder1RHS (b3 b2 b1 b0 bl2 bl1 bl0 bll τ : ℝ) : ℝ :=
  b3 / (1 - τ ^ 2) ^ 3 + bl2 * Real.log (1 - τ ^ 2) / (1 - τ ^ 2) ^ 2 +
    b2 / (1 - τ ^ 2) ^ 2 + bl1 * Real.log (1 - τ ^ 2) / (1 - τ ^ 2) + b1 / (1 - τ ^ 2) +
    bll * Real.log (1 - τ ^ 2) ^ 2 + bl0 * Real.log (1 - τ ^ 2) + b0
theorem outerOrder1RHS_def (b3 b2 b1 b0 bl2 bl1 bl0 bll τ : ℝ) :
    outerOrder1RHS b3 b2 b1 b0 bl2 bl1 bl0 bll τ =
      b3 / (1 - τ ^ 2) ^ 3 + bl2 * Real.log (1 - τ ^ 2) / (1 - τ ^ 2) ^ 2 +
        b2 / (1 - τ ^ 2) ^ 2 + bl1 * Real.log (1 - τ ^ 2) / (1 - τ ^ 2) + b1 / (1 - τ ^ 2) +
        bll * Real.log (1 - τ ^ 2) ^ 2 + bl0 * Real.log (1 - τ ^ 2) + b0 := by rfl

/-- Appendix F coefficient $b_3 = 8 a_3 / I^2$. -/
def outerB3 (a3 I : ℝ) : ℝ := 8 * a3 / I ^ 2
theorem outerB3_def (a3 I : ℝ) : outerB3 a3 I = 8 * a3 / I ^ 2 := by rfl
/-- Appendix F coefficient $b_{l2} = 4 a_{l2} / I$. -/
def outerBl2 (al2 I : ℝ) : ℝ := 4 * al2 / I
theorem outerBl2_def (al2 I : ℝ) : outerBl2 al2 I = 4 * al2 / I := by rfl
/-- Appendix F coefficient $b_2 = 4 a_2 / I + 4 a_{l2} \log(I / 2) / I$. -/
def outerB2 (a2 al2 I : ℝ) : ℝ := 4 * a2 / I + 4 * al2 * Real.log (I / 2) / I
theorem outerB2_def (a2 al2 I : ℝ) :
    outerB2 a2 al2 I = 4 * a2 / I + 4 * al2 * Real.log (I / 2) / I := by rfl
/-- Appendix F coefficient $b_{l1} = 2 a_{l1}$. -/
def outerBl1 (al1 : ℝ) : ℝ := 2 * al1
theorem outerBl1_def (al1 : ℝ) : outerBl1 al1 = 2 * al1 := by rfl
/-- Appendix F coefficient $b_1 = 2 a_1 + 2 a_{l1} \log(I / 2)$. -/
def outerB1 (a1 al1 I : ℝ) : ℝ := 2 * a1 + 2 * al1 * Real.log (I / 2)
theorem outerB1_def (a1 al1 I : ℝ) :
    outerB1 a1 al1 I = 2 * a1 + 2 * al1 * Real.log (I / 2) := by rfl
/-- Appendix F coefficient $b_{ll} = a_{ll} I$. -/
def outerBll (all I : ℝ) : ℝ := all * I
theorem outerBll_def (all I : ℝ) : outerBll all I = all * I := by rfl
/-- Appendix F coefficient $b_{l0} = a_{l0} I + 2 a_{ll} I \log(I / 2)$. -/
def outerBl0 (al0 all I : ℝ) : ℝ := al0 * I + 2 * all * I * Real.log (I / 2)
theorem outerBl0_def (al0 all I : ℝ) :
    outerBl0 al0 all I = al0 * I + 2 * all * I * Real.log (I / 2) := by rfl
/-- Appendix F coefficient $b_0 = a_0 I + a_{l0} I \log(I / 2) + a_{ll} I \log^2(I / 2)$. -/
def outerB0 (a0 al0 all I : ℝ) : ℝ :=
  a0 * I + al0 * I * Real.log (I / 2) + all * I * Real.log (I / 2) ^ 2
theorem outerB0_def (a0 al0 all I : ℝ) :
    outerB0 a0 al0 all I =
      a0 * I + al0 * I * Real.log (I / 2) + all * I * Real.log (I / 2) ^ 2 := by rfl

/-- Exact Appendix F time-rescaling identity for $t = \sqrt{I}\,\tau$ ($0 < I$, $|\tau| < 1$). -/
theorem rescaled_reducedPerturbRHS_eq_outerOrder1RHS
    (a3 a2 a1 a0 al2 al1 al0 all : ℝ) {I τ : ℝ} (hI : 0 < I) (hτ : |τ| < 1) :
    I * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (outerPhi0 I (Real.sqrt I * τ)) =
      outerOrder1RHS (outerB3 a3 I) (outerB2 a2 al2 I) (outerB1 a1 al1 I)
        (outerB0 a0 al0 all I) (outerBl2 al2 I) (outerBl1 al1)
        (outerBl0 al0 all I) (outerBll all I) τ := by
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith [(abs_lt.mp hτ).1, (abs_lt.mp hτ).2]
  have hlog : Real.log (I / 2 * (1 - τ ^ 2)) = Real.log (I / 2) + Real.log (1 - τ ^ 2) :=
    Real.log_mul (by positivity) h1τ.ne'
  rw [outerPhi0_rescaled hI.le, reducedPerturbRHS_def, outerOrder1RHS_def, outerB3_def,
    outerBl2_def, outerB2_def, outerBl1_def, outerB1_def, outerBll_def, outerBl0_def, outerB0_def,
    hlog]
  have hI0 := hI.ne'; have h1τ0 := h1τ.ne'
  field_simp; ring

end LeadingOrderAndRescaling

/-! ### Real Dilogarithm and Exact Appendix G Double Integrals -/

section RealDilogAndDoubleIntegrals

/-- Real dilogarithm $\mathrm{Li}_2(x)$ on $\mathbb{R}$ as the real part of
`TauCeti.Polylog.polylog 2 (x : ℂ)`. -/
def dilogReal (x : ℝ) : ℝ := (TauCeti.Polylog.polylog 2 (x : ℂ)).re
theorem dilogReal_def (x : ℝ) : dilogReal x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by rfl

/-- Value $\mathrm{Li}_2(0) = 0$. -/
@[simp] theorem dilogReal_zero : dilogReal 0 = 0 := by simp [dilogReal_def]

/-- Basel reflection value $\mathrm{Li}_2(1/2) = \pi^2 / 12 - \log^2(2) / 2$. -/
theorem dilogReal_half : dilogReal (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hsub : 1 - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have h12' : 1 - ((1 / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by rw [hsub]; exact h12
  have href := TauCeti.Polylog.polylog_two_add_polylog_two_one_sub h12 h12'
  rw [hsub] at href
  have hlog : Complex.log ((1 / 2 : ℝ) : ℂ) = (-(Real.log 2) : ℝ) := by
    rw [← Complex.ofReal_log (by norm_num), one_div, Real.log_inv]
  have hre := congrArg Complex.re href
  rw [Complex.add_re, Complex.sub_re, hlog] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [← dilogReal_def] at hre
  have hpi : ((Real.pi ^ 2 / 6 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hpi] at hre
  linarith

/-- Derivative $\frac{d}{dx}\mathrm{Li}_2(x) = -\log(1 - x) / x$ on $(0, 1)$. -/
theorem hasDerivAt_dilogReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt dilogReal (-Real.log (1 - x) / x) x := by
  have h1x : 1 - (x : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [hx.2])
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hC := (TauCeti.Polylog.hasDerivAt_polylog_two h1x hx0).hasFDerivAt.restrictScalars ℝ
  have hR := (Complex.reCLM.hasFDerivAt.comp x (hC.comp x Complex.ofRealCLM.hasFDerivAt)).hasDerivAt
  refine hR.congr_deriv ?_
  have hlog : Complex.log (1 - (x : ℂ)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_log (by linarith [hx.2])]
  simp only [Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hlog]
  rw [show (-((Real.log (1 - x) : ℝ) : ℂ) / (x : ℂ)) =
    ((-Real.log (1 - x) / x : ℝ) : ℂ) by push_cast; rfl,
    ContinuousLinearMap.toSpanSingleton_apply]
  simp [Complex.ofReal_re]

private def oddDilogCore (τ : ℝ) : ℝ :=
  dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) + 2 * Real.log 2 * Real.artanh τ

private lemma oddDilogCore_zero : oddDilogCore 0 = 0 := by
  simp [oddDilogCore]

private lemma hasDerivAt_oddDilogCore {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt oddDilogCore (Real.log (1 + τ) / (1 - τ) + Real.log (1 - τ) / (1 + τ)) τ := by
  have hm : (1 - τ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hp : (1 + τ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hlinM : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-1 / 2) τ := by
    convert (((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ)).div_const (2 : ℝ)) using 1
    ring
  have hlinP : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) τ := by
    convert (((hasDerivAt_const τ (1 : ℝ)).fun_add (hasDerivAt_id' τ)).div_const (2 : ℝ)) using 1
    ring
  have hdM := (hasDerivAt_dilogReal hm).comp τ hlinM
  have hdP := (hasDerivAt_dilogReal hp).comp τ hlinP
  have hdA := (Real.hasDerivAt_artanh hτ).const_mul (2 * Real.log 2)
  rw [show oddDilogCore = fun t ↦
      dilogReal ((1 - t) / 2) - dilogReal ((1 + t) / 2) + 2 * Real.log 2 * Real.artanh t from rfl]
  refine ((hdM.fun_sub hdP).fun_add hdA).congr_deriv ?_
  have h1m : 1 - (1 - τ) / 2 = (1 + τ) / 2 := by ring
  have h1p : 1 - (1 + τ) / 2 = (1 - τ) / 2 := by ring
  have hp_pos : 0 < 1 + τ := by linarith [hτ.1]
  have hm_pos : 0 < 1 - τ := by linarith [hτ.2]
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  rw [h1m, h1p, Real.log_div hp_pos.ne' two_ne_zero, Real.log_div hm_pos.ne' two_ne_zero]
  field_simp [hp_pos.ne', hm_pos.ne', h1τ]; ring

private def logArtanhCore (τ : ℝ) : ℝ :=
  2 * oddDilogCore τ + (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2)

private lemma logArtanhCore_zero : logArtanhCore 0 = 0 := by
  simp [logArtanhCore, oddDilogCore_zero]

private lemma hasDerivAt_logArtanhCore {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt logArtanhCore (4 * Real.log (1 - τ ^ 2) / (1 - τ ^ 2)) τ := by
  have hp : 0 < 1 + τ := by linarith [hτ.1]
  have hm : 0 < 1 - τ := by linarith [hτ.2]
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hdP := ((hasDerivAt_const τ (1 : ℝ)).fun_add (hasDerivAt_id' τ)).log hp.ne'
  have hdM := ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ)).log hm.ne'
  have hdO := (hasDerivAt_oddDilogCore hτ).const_mul 2
  have hdQ := (hdP.fun_pow 2).fun_sub (hdM.fun_pow 2)
  rw [show logArtanhCore = fun t ↦
      2 * oddDilogCore t + (Real.log (1 + t) ^ 2 - Real.log (1 - t) ^ 2) from rfl]
  refine (hdO.fun_add hdQ).congr_deriv ?_
  have hlog : Real.log (1 - τ ^ 2) = Real.log (1 - τ) + Real.log (1 + τ) := by
    rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring, Real.log_mul hm.ne' hp.ne']
  rw [hlog]; field_simp [hp.ne', hm.ne', h1τ]; ring

private lemma hasDerivAt_log_one_sub_sq {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) (-2 * τ / (1 - τ ^ 2)) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  refine (((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)).log h1τ).congr_deriv ?_
  ring

private lemma hasDerivAt_mul_artanh {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t * Real.artanh t) (Real.artanh τ + τ / (1 - τ ^ 2)) τ := by
  refine ((hasDerivAt_id' τ).fun_mul (Real.hasDerivAt_artanh hτ)).congr_deriv ?_
  simp [div_eq_mul_inv]

private lemma hasDerivAt_deriv_on_Ioo {f f' g : ℝ → ℝ}
    (hf : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hf' : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (g τ) τ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv f) (g τ) τ := by
  refine (hf' τ hτ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
  exact (hf s hs).deriv

private lemma double_integral_eq_of_hasDerivAt {f f' g : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hf' : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (g τ) τ)
    (hg : ContinuousOn g (Set.Ioo (-1 : ℝ) 1))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    f τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, g u := by
  have hsub : Set.uIcc (0 : ℝ) τ ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro s hs
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hinner : ∀ s ∈ Set.uIcc (0 : ℝ) τ, (∫ u in (0 : ℝ)..s, g u) = f' s := by
    intro s hs
    have hsubs : Set.uIcc (0 : ℝ) s ⊆ Set.Ioo (-1 : ℝ) 1 :=
      (Set.uIcc_subset_uIcc_left hs).trans hsub
    have hint : IntervalIntegrable g MeasureTheory.volume 0 s :=
      (hg.mono hsubs).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hf' u (hsubs hu)) hint,
      hf'0, sub_zero]
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 τ) :=
    fun s hs ↦ (hf' s (hsub hs)).continuousAt.continuousWithinAt
  have houter := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hf s (hsub hs)) hf'_cont.intervalIntegrable
  rw [intervalIntegral.integral_congr hinner, houter, hf0, sub_zero]

/-- Double integral $J_0(\tau) = \tau^2 / 2$. -/
def J0 (τ : ℝ) : ℝ := τ ^ 2 / 2
theorem J0_def (τ : ℝ) : J0 τ = τ ^ 2 / 2 := by rfl
@[simp] theorem J0_zero : J0 0 = 0 := by simp [J0_def]

/-- First derivative $J_0'(\tau) = \tau$. -/
theorem hasDerivAt_J0 (τ : ℝ) : HasDerivAt J0 τ τ := by
  rw [show J0 = fun s : ℝ ↦ s ^ 2 / 2 from funext J0_def]
  refine (((hasDerivAt_pow 2 τ).div_const (2 : ℝ)).congr_deriv ?_)
  ring

/-- Initial slope $J_0'(0) = 0$. -/
theorem hasDerivAt_J0_zero : HasDerivAt J0 0 0 := hasDerivAt_J0 0

/-- Second derivative $J_0''(\tau) = 1$. -/
theorem hasDerivAt_deriv_J0 (τ : ℝ) : HasDerivAt (deriv J0) 1 τ := by
  rw [show deriv J0 = fun s ↦ s from funext fun s ↦ (hasDerivAt_J0 s).deriv]
  exact hasDerivAt_id' τ

/-- Double-integral characterization of $J_0$. -/
theorem J0_eq_double_integral (τ : ℝ) :
    J0 τ = ∫ s in (0 : ℝ)..τ, ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
  simp [J0_def]

/-- Double integral $J_1(\tau) = \tau\mathrm{artanh}\tau + \frac{1}{2}\log(1 - \tau^2)$. -/
def J1 (τ : ℝ) : ℝ := τ * Real.artanh τ + Real.log (1 - τ ^ 2) / 2
theorem J1_def (τ : ℝ) : J1 τ = τ * Real.artanh τ + Real.log (1 - τ ^ 2) / 2 := by rfl
@[simp] theorem J1_zero : J1 0 = 0 := by simp [J1_def]

/-- First derivative $J_1'(\tau) = \mathrm{artanh}\tau$ on $(-1, 1)$. -/
theorem hasDerivAt_J1 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt J1 (Real.artanh τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hd := (hasDerivAt_mul_artanh hτ).fun_add ((hasDerivAt_log_one_sub_sq hτ).div_const 2)
  rw [show J1 = fun t ↦ t * Real.artanh t + Real.log (1 - t ^ 2) / 2 from funext J1_def]
  refine hd.congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_1'(0) = 0$. -/
theorem hasDerivAt_J1_zero : HasDerivAt J1 0 0 := by
  simpa using hasDerivAt_J1 (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Exact `deriv J1 τ = Real.artanh τ` on $(-1, 1)$. -/
theorem deriv_J1 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) : deriv J1 τ = Real.artanh τ :=
  (hasDerivAt_J1 hτ).deriv

/-- Second derivative $J_1''(\tau) = (1 - \tau^2)^{-1}$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_J1 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv J1) (1 / (1 - τ ^ 2)) τ := by
  refine hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_J1 ht)
    (fun t ht ↦ (Real.hasDerivAt_artanh ht).congr_deriv (one_div (1 - t ^ 2)).symm) hτ

/-- Double-integral characterization of $J_1$ on $(-1, 1)$. -/
theorem J1_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    J1 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, 1 / (1 - u ^ 2) :=
  double_integral_eq_of_hasDerivAt J1_zero Real.artanh_zero
    (fun _ ht ↦ hasDerivAt_J1 ht)
    (fun t ht ↦ (Real.hasDerivAt_artanh ht).congr_deriv (one_div (1 - t ^ 2)).symm)
    (show ContinuousOn (fun u : ℝ ↦ 1 / (1 - u ^ 2)) (Set.Ioo (-1 : ℝ) 1) from fun u hu ↦
      ((continuousAt_const (y := (1 : ℝ))).div
        ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2))
        (by dsimp; nlinarith [hu.1, hu.2])).continuousWithinAt) hτ

/-- Double integral $J_2(\tau) = \frac{\tau}{2}\mathrm{artanh}\tau$. -/
def J2 (τ : ℝ) : ℝ := τ / 2 * Real.artanh τ
theorem J2_def (τ : ℝ) : J2 τ = τ / 2 * Real.artanh τ := by rfl
@[simp] theorem J2_zero : J2 0 = 0 := by simp [J2_def]

private def J2Deriv (τ : ℝ) : ℝ := Real.artanh τ / 2 + τ / (2 * (1 - τ ^ 2))

private lemma hasDerivAt_J2_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt J2 (J2Deriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  rw [show J2 = fun t ↦ (t * Real.artanh t) / 2 by ext t; rw [J2_def]; ring]
  refine ((hasDerivAt_mul_artanh hτ).div_const 2).congr_deriv ?_
  rw [J2Deriv]; field_simp [h1τ]

private lemma hasDerivAt_J2Deriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt J2Deriv (1 / (1 - τ ^ 2) ^ 2) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have h2τ : 2 * (1 - τ ^ 2) ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hdQ := (hasDerivAt_id' τ).fun_div
    (((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)).const_mul 2) h2τ
  rw [show J2Deriv = fun t ↦ Real.artanh t / 2 + t / (2 * (1 - t ^ 2)) from rfl]
  refine (((Real.hasDerivAt_artanh hτ).div_const 2).fun_add hdQ).congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_2'(0) = 0$. -/
theorem hasDerivAt_J2_zero : HasDerivAt J2 0 0 := by
  simpa [J2Deriv] using hasDerivAt_J2_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_2''(\tau) = (1 - \tau^2)^{-2}$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_J2 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv J2) (1 / (1 - τ ^ 2) ^ 2) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_J2_aux ht)
    (fun _ ht ↦ hasDerivAt_J2Deriv ht) hτ

/-- Double-integral characterization of $J_2$ on $(-1, 1)$. -/
theorem J2_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    J2 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, 1 / (1 - u ^ 2) ^ 2 :=
  double_integral_eq_of_hasDerivAt J2_zero (by simp [J2Deriv])
    (fun _ ht ↦ hasDerivAt_J2_aux ht) (fun _ ht ↦ hasDerivAt_J2Deriv ht)
    (show ContinuousOn (fun u : ℝ ↦ 1 / (1 - u ^ 2) ^ 2) (Set.Ioo (-1 : ℝ) 1) from fun u hu ↦
      ((continuousAt_const (y := (1 : ℝ))).div
        (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).pow 2)
        (pow_ne_zero 2 (by dsimp; nlinarith [hu.1, hu.2]))).continuousWithinAt) hτ

/-- Double integral $J_3(\tau) = \frac{\tau^2}{8(1 - \tau^2)} + \frac{3\tau}{8}\mathrm{artanh}\tau$.
-/
def J3 (τ : ℝ) : ℝ := τ ^ 2 / (8 * (1 - τ ^ 2)) + 3 * τ / 8 * Real.artanh τ
theorem J3_def (τ : ℝ) : J3 τ = τ ^ 2 / (8 * (1 - τ ^ 2)) + 3 * τ / 8 * Real.artanh τ := by rfl
@[simp] theorem J3_zero : J3 0 = 0 := by simp [J3_def]

private def J3Deriv (τ : ℝ) : ℝ :=
  τ / (4 * (1 - τ ^ 2) ^ 2) + 3 / 8 * Real.artanh τ + 3 * τ / (8 * (1 - τ ^ 2))

private lemma hasDerivAt_J3_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt J3 (J3Deriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have h8τ : 8 * (1 - τ ^ 2) ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hdR := (hasDerivAt_pow 2 τ).fun_div
    (((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)).const_mul 8) h8τ
  have hdA := (hasDerivAt_mul_artanh hτ).const_mul (3 / 8 : ℝ)
  rw [show J3 = fun t ↦ t ^ 2 / (8 * (1 - t ^ 2)) + (3 / 8) * (t * Real.artanh t) by
    ext t; rw [J3_def]; ring]
  refine (hdR.fun_add hdA).congr_deriv ?_
  rw [J3Deriv]; field_simp [h1τ]; ring

private lemma hasDerivAt_J3Deriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt J3Deriv (1 / (1 - τ ^ 2) ^ 3) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have h4τ : 4 * (1 - τ ^ 2) ^ 2 ≠ 0 := by positivity
  have h8τ : 8 * (1 - τ ^ 2) ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hden := (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)
  have hd1 := (hasDerivAt_id' τ).fun_div ((hden.fun_pow 2).const_mul 4) h4τ
  have hd2 := (Real.hasDerivAt_artanh hτ).const_mul (3 / 8 : ℝ)
  have hd3 := ((hasDerivAt_id' τ).const_mul 3).fun_div (hden.const_mul 8) h8τ
  rw [show J3Deriv = fun t ↦
      t / (4 * (1 - t ^ 2) ^ 2) + 3 / 8 * Real.artanh t + 3 * t / (8 * (1 - t ^ 2)) from rfl]
  refine ((hd1.fun_add hd2).fun_add hd3).congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_3'(0) = 0$. -/
theorem hasDerivAt_J3_zero : HasDerivAt J3 0 0 := by
  simpa [J3Deriv] using hasDerivAt_J3_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_3''(\tau) = (1 - \tau^2)^{-3}$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_J3 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv J3) (1 / (1 - τ ^ 2) ^ 3) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_J3_aux ht)
    (fun _ ht ↦ hasDerivAt_J3Deriv ht) hτ

/-- Double-integral characterization of $J_3$ on $(-1, 1)$. -/
theorem J3_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    J3 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, 1 / (1 - u ^ 2) ^ 3 :=
  double_integral_eq_of_hasDerivAt J3_zero (by simp [J3Deriv])
    (fun _ ht ↦ hasDerivAt_J3_aux ht) (fun _ ht ↦ hasDerivAt_J3Deriv ht)
    (show ContinuousOn (fun u : ℝ ↦ 1 / (1 - u ^ 2) ^ 3) (Set.Ioo (-1 : ℝ) 1) from fun u hu ↦
      ((continuousAt_const (y := (1 : ℝ))).div
        (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).pow 3)
        (pow_ne_zero 3 (by dsimp; nlinarith [hu.1, hu.2]))).continuousWithinAt) hτ

/-- Double integral $J_{l0}(\tau) = \frac{1}{2}(-3\tau^2 + (\tau^2 + 1)\log(1 - \tau^2) +
4\tau\mathrm{artanh}\tau)$. -/
def Jl0 (τ : ℝ) : ℝ :=
  (-3 * τ ^ 2 + (τ ^ 2 + 1) * Real.log (1 - τ ^ 2) + 4 * τ * Real.artanh τ) / 2
theorem Jl0_def (τ : ℝ) : Jl0 τ =
    (-3 * τ ^ 2 + (τ ^ 2 + 1) * Real.log (1 - τ ^ 2) + 4 * τ * Real.artanh τ) / 2 := by rfl
@[simp] theorem Jl0_zero : Jl0 0 = 0 := by simp [Jl0_def]

private def Jl0Deriv (τ : ℝ) : ℝ := -2 * τ + τ * Real.log (1 - τ ^ 2) + 2 * Real.artanh τ

private lemma hasDerivAt_Jl0_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl0 (Jl0Deriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hdP := ((hasDerivAt_pow 2 τ).const_mul (-3 : ℝ)).fun_add
    (((hasDerivAt_pow 2 τ).add_const 1).fun_mul (hasDerivAt_log_one_sub_sq hτ))
  have hd := (hdP.fun_add ((hasDerivAt_mul_artanh hτ).const_mul 4)).div_const 2
  rw [show Jl0 = fun t ↦
      (-3 * t ^ 2 + (t ^ 2 + 1) * Real.log (1 - t ^ 2) + 4 * (t * Real.artanh t)) / 2 by
    ext t; rw [Jl0_def]; ring]
  refine hd.congr_deriv ?_
  rw [Jl0Deriv]; field_simp [h1τ]; ring

private lemma hasDerivAt_Jl0Deriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl0Deriv (Real.log (1 - τ ^ 2)) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hd := (((hasDerivAt_id' τ).const_mul (-2 : ℝ)).fun_add
    ((hasDerivAt_id' τ).fun_mul (hasDerivAt_log_one_sub_sq hτ))).fun_add
    ((Real.hasDerivAt_artanh hτ).const_mul 2)
  rw [show Jl0Deriv = fun t ↦ -2 * t + t * Real.log (1 - t ^ 2) + 2 * Real.artanh t from rfl]
  refine hd.congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_{l0}'(0) = 0$. -/
theorem hasDerivAt_Jl0_zero : HasDerivAt Jl0 0 0 := by
  simpa [Jl0Deriv] using hasDerivAt_Jl0_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_{l0}''(\tau) = \log(1 - \tau^2)$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_Jl0 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv Jl0) (Real.log (1 - τ ^ 2)) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_Jl0_aux ht)
    (fun _ ht ↦ hasDerivAt_Jl0Deriv ht) hτ

/-- Double-integral characterization of $J_{l0}$ on $(-1, 1)$. -/
theorem Jl0_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    Jl0 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, Real.log (1 - u ^ 2) :=
  double_integral_eq_of_hasDerivAt Jl0_zero (by simp [Jl0Deriv])
    (fun _ ht ↦ hasDerivAt_Jl0_aux ht) (fun _ ht ↦ hasDerivAt_Jl0Deriv ht)
    (ContinuousOn.log (by fun_prop) fun t ht ↦ by nlinarith [ht.1, ht.2]) hτ

/-- True double integral $J_{l1}$ vanishing with zero slope at $\tau = 0$. -/
def Jl1 (τ : ℝ) : ℝ :=
  τ / 2 * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
    2 * Real.log 2 * Real.artanh τ) +
    τ / 4 * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) + Real.log (1 - τ ^ 2) ^ 2 / 4
theorem Jl1_def (τ : ℝ) : Jl1 τ =
    τ / 2 * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
      2 * Real.log 2 * Real.artanh τ) +
      τ / 4 * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) +
      Real.log (1 - τ ^ 2) ^ 2 / 4 := by rfl
@[simp] theorem Jl1_zero : Jl1 0 = 0 := by simp [Jl1_def]

private def Jl1Deriv (τ : ℝ) : ℝ := logArtanhCore τ / 4

private lemma hasDerivAt_Jl1_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl1 (Jl1Deriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hEq : Jl1 = fun t ↦ t / 4 * logArtanhCore t + Real.log (1 - t ^ 2) ^ 2 / 4 := by
    ext t; simp [Jl1_def, logArtanhCore, oddDilogCore]; ring
  rw [hEq]
  have hd1 := ((hasDerivAt_id' τ).div_const 4).fun_mul (hasDerivAt_logArtanhCore hτ)
  have hd2 := ((hasDerivAt_log_one_sub_sq hτ).fun_pow 2).div_const 4
  refine (hd1.fun_add hd2).congr_deriv ?_
  rw [Jl1Deriv]; field_simp [h1τ]; ring

private lemma hasDerivAt_Jl1Deriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl1Deriv (Real.log (1 - τ ^ 2) / (1 - τ ^ 2)) τ := by
  rw [show Jl1Deriv = fun t ↦ logArtanhCore t / 4 from rfl]
  refine ((hasDerivAt_logArtanhCore hτ).div_const 4).congr_deriv ?_
  ring

/-- Initial slope $J_{l1}'(0) = 0$. -/
theorem hasDerivAt_Jl1_zero : HasDerivAt Jl1 0 0 := by
  simpa [Jl1Deriv, logArtanhCore_zero] using hasDerivAt_Jl1_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_{l1}''(\tau) = \log(1 - \tau^2) / (1 - \tau^2)$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_Jl1 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv Jl1) (Real.log (1 - τ ^ 2) / (1 - τ ^ 2)) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_Jl1_aux ht)
    (fun _ ht ↦ hasDerivAt_Jl1Deriv ht) hτ

/-- Double-integral characterization of $J_{l1}$ on $(-1, 1)$. -/
theorem Jl1_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    Jl1 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, Real.log (1 - u ^ 2) / (1 - u ^ 2) :=
  double_integral_eq_of_hasDerivAt Jl1_zero (by simp [Jl1Deriv, logArtanhCore_zero])
    (fun _ ht ↦ hasDerivAt_Jl1_aux ht) (fun _ ht ↦ hasDerivAt_Jl1Deriv ht)
    (show ContinuousOn (fun u : ℝ ↦ Real.log (1 - u ^ 2) / (1 - u ^ 2))
        (Set.Ioo (-1 : ℝ) 1) from fun u hu ↦
      ((ContinuousAt.log ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2))
        (by dsimp; nlinarith [hu.1, hu.2])).div
        ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2))
        (by dsimp; nlinarith [hu.1, hu.2])).continuousWithinAt) hτ

/-- True double integral $J_{l2}$ vanishing with zero slope at $\tau = 0$. -/
def Jl2 (τ : ℝ) : ℝ :=
  τ / 4 * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
    2 * Real.log 2 * Real.artanh τ) +
    τ / 8 * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) -
    τ / 2 * Real.artanh τ - Real.log (1 - τ ^ 2) / 2
theorem Jl2_def (τ : ℝ) : Jl2 τ =
    τ / 4 * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
      2 * Real.log 2 * Real.artanh τ) +
      τ / 8 * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) -
      τ / 2 * Real.artanh τ - Real.log (1 - τ ^ 2) / 2 := by rfl
@[simp] theorem Jl2_zero : Jl2 0 = 0 := by simp [Jl2_def]

private def Jl2Deriv (τ : ℝ) : ℝ :=
  logArtanhCore τ / 8 - Real.artanh τ / 2 + τ * (Real.log (1 - τ ^ 2) + 1) / (2 * (1 - τ ^ 2))

private lemma hasDerivAt_Jl2_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl2 (Jl2Deriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hEq : Jl2 = fun t ↦
      t / 8 * logArtanhCore t - (t * Real.artanh t) / 2 - Real.log (1 - t ^ 2) / 2 := by
    ext t; simp [Jl2_def, logArtanhCore, oddDilogCore]; ring
  rw [hEq]
  have hd1 := ((hasDerivAt_id' τ).div_const 8).fun_mul (hasDerivAt_logArtanhCore hτ)
  have hd2 := (hasDerivAt_mul_artanh hτ).div_const 2
  have hd3 := (hasDerivAt_log_one_sub_sq hτ).div_const 2
  refine ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv ?_
  rw [Jl2Deriv]; field_simp [h1τ]; ring

private lemma hasDerivAt_Jl2Deriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jl2Deriv (Real.log (1 - τ ^ 2) / (1 - τ ^ 2) ^ 2) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have h2τ : 2 * (1 - τ ^ 2) ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hnum := (hasDerivAt_id' τ).fun_mul ((hasDerivAt_log_one_sub_sq hτ).add_const 1)
  have hden := ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 τ)).const_mul 2
  have hdQ := hnum.fun_div hden h2τ
  rw [show Jl2Deriv = fun t ↦
      logArtanhCore t / 8 - Real.artanh t / 2 +
        t * (Real.log (1 - t ^ 2) + 1) / (2 * (1 - t ^ 2)) from rfl]
  refine ((((hasDerivAt_logArtanhCore hτ).div_const 8).fun_sub
    ((Real.hasDerivAt_artanh hτ).div_const 2)).fun_add hdQ).congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_{l2}'(0) = 0$. -/
theorem hasDerivAt_Jl2_zero : HasDerivAt Jl2 0 0 := by
  simpa [Jl2Deriv, logArtanhCore_zero] using hasDerivAt_Jl2_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_{l2}''(\tau) = \log(1 - \tau^2) / (1 - \tau^2)^2$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_Jl2 {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv Jl2) (Real.log (1 - τ ^ 2) / (1 - τ ^ 2) ^ 2) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_Jl2_aux ht)
    (fun _ ht ↦ hasDerivAt_Jl2Deriv ht) hτ

/-- Double-integral characterization of $J_{l2}$ on $(-1, 1)$. -/
theorem Jl2_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    Jl2 τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, Real.log (1 - u ^ 2) / (1 - u ^ 2) ^ 2 :=
  double_integral_eq_of_hasDerivAt Jl2_zero (by simp [Jl2Deriv, logArtanhCore_zero])
    (fun _ ht ↦ hasDerivAt_Jl2_aux ht) (fun _ ht ↦ hasDerivAt_Jl2Deriv ht)
    (show ContinuousOn (fun u : ℝ ↦ Real.log (1 - u ^ 2) / (1 - u ^ 2) ^ 2)
        (Set.Ioo (-1 : ℝ) 1) from fun u hu ↦
      ((ContinuousAt.log ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2))
        (by dsimp; nlinarith [hu.1, hu.2])).div
        (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).pow 2)
        (pow_ne_zero 2 (by dsimp; nlinarith [hu.1, hu.2]))).continuousWithinAt) hτ

/-- True double integral $J_{ll}$ vanishing with zero slope at $\tau = 0$. -/
def Jll (τ : ℝ) : ℝ :=
  2 * τ * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
    2 * Real.log 2 * Real.artanh τ) +
    τ * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) +
    (τ ^ 2 + 1) / 2 * Real.log (1 - τ ^ 2) ^ 2 - (3 * τ ^ 2 + 1) * Real.log (1 - τ ^ 2) +
    7 * τ ^ 2 - 8 * τ * Real.artanh τ
theorem Jll_def (τ : ℝ) : Jll τ =
    2 * τ * (dilogReal ((1 - τ) / 2) - dilogReal ((1 + τ) / 2) +
      2 * Real.log 2 * Real.artanh τ) +
      τ * (Real.log (1 + τ) ^ 2 - Real.log (1 - τ) ^ 2) +
      (τ ^ 2 + 1) / 2 * Real.log (1 - τ ^ 2) ^ 2 - (3 * τ ^ 2 + 1) * Real.log (1 - τ ^ 2) +
      7 * τ ^ 2 - 8 * τ * Real.artanh τ := by rfl
@[simp] theorem Jll_zero : Jll 0 = 0 := by simp [Jll_def]

private def JllDeriv (τ : ℝ) : ℝ :=
  logArtanhCore τ + τ * Real.log (1 - τ ^ 2) ^ 2 - 4 * τ * Real.log (1 - τ ^ 2) +
    8 * τ - 8 * Real.artanh τ

private lemma hasDerivAt_Jll_aux {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Jll (JllDeriv τ) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hEq : Jll = fun t ↦
      t * logArtanhCore t + (t ^ 2 + 1) / 2 * Real.log (1 - t ^ 2) ^ 2 -
        (3 * t ^ 2 + 1) * Real.log (1 - t ^ 2) + 7 * t ^ 2 - 8 * (t * Real.artanh t) := by
    ext t; simp [Jll_def, logArtanhCore, oddDilogCore]; ring
  rw [hEq]
  have hL := hasDerivAt_log_one_sub_sq hτ
  have hd1 := (hasDerivAt_id' τ).fun_mul (hasDerivAt_logArtanhCore hτ)
  have hd2 := (((hasDerivAt_pow 2 τ).add_const 1).div_const 2).fun_mul (hL.fun_pow 2)
  have hd3 := (((hasDerivAt_pow 2 τ).const_mul 3).add_const 1).fun_mul hL
  have hd4 := (hasDerivAt_pow 2 τ).const_mul 7
  have hd5 := (hasDerivAt_mul_artanh hτ).const_mul 8
  refine ((((hd1.fun_add hd2).fun_sub hd3).fun_add hd4).fun_sub hd5).congr_deriv ?_
  rw [JllDeriv]; field_simp [h1τ]; ring

private lemma hasDerivAt_JllDeriv {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt JllDeriv (Real.log (1 - τ ^ 2) ^ 2) τ := by
  have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
  have hL := hasDerivAt_log_one_sub_sq hτ
  have hd1 := (hasDerivAt_logArtanhCore hτ).fun_add ((hasDerivAt_id' τ).fun_mul (hL.fun_pow 2))
  have hd2 := ((hasDerivAt_id' τ).const_mul 4).fun_mul hL
  have hd3 := (hasDerivAt_id' τ).const_mul 8
  have hd4 := (Real.hasDerivAt_artanh hτ).const_mul 8
  rw [show JllDeriv = fun t ↦
      logArtanhCore t + t * Real.log (1 - t ^ 2) ^ 2 - 4 * t * Real.log (1 - t ^ 2) +
        8 * t - 8 * Real.artanh t by
    ext t; simp [JllDeriv]]
  refine ((((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4)).congr_deriv ?_
  field_simp [h1τ]; ring

/-- Initial slope $J_{ll}'(0) = 0$. -/
theorem hasDerivAt_Jll_zero : HasDerivAt Jll 0 0 := by
  simpa [JllDeriv, logArtanhCore_zero] using hasDerivAt_Jll_aux (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Second derivative $J_{ll}''(\tau) = \log^2(1 - \tau^2)$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_Jll {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv Jll) (Real.log (1 - τ ^ 2) ^ 2) τ :=
  hasDerivAt_deriv_on_Ioo (fun _ ht ↦ hasDerivAt_Jll_aux ht)
    (fun _ ht ↦ hasDerivAt_JllDeriv ht) hτ

/-- Double-integral characterization of $J_{ll}$ on $(-1, 1)$. -/
theorem Jll_eq_double_integral {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    Jll τ = ∫ s in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..s, Real.log (1 - u ^ 2) ^ 2 :=
  double_integral_eq_of_hasDerivAt Jll_zero (by simp [JllDeriv, logArtanhCore_zero])
    (fun _ ht ↦ hasDerivAt_Jll_aux ht) (fun _ ht ↦ hasDerivAt_JllDeriv ht)
    (show ContinuousOn (fun u : ℝ ↦ Real.log (1 - u ^ 2) ^ 2) (Set.Ioo (-1 : ℝ) 1) from
      fun u hu ↦ ((ContinuousAt.log ((continuousAt_const (y := (1 : ℝ))).sub
        (continuousAt_id.pow 2)) (by dsimp; nlinarith [hu.1, hu.2])).pow 2).continuousWithinAt)
    hτ

end RealDilogAndDoubleIntegrals

/-! ### Order-$\epsilon$ Outer Correction $\phi_1$ -/

section OuterPhi1

/-- Order-$\epsilon$ outer correction $\phi_1(\tau) = \sum_{i=0}^3 b_i J_i(\tau) +
\sum_{i=0}^2 b_{li} J_{li}(\tau) + b_{ll} J_{ll}(\tau)$. -/
def outerPhi1 (b3 b2 b1 b0 bl2 bl1 bl0 bll τ : ℝ) : ℝ :=
  b0 * J0 τ + b1 * J1 τ + b2 * J2 τ + b3 * J3 τ +
    bl0 * Jl0 τ + bl1 * Jl1 τ + bl2 * Jl2 τ + bll * Jll τ
theorem outerPhi1_def (b3 b2 b1 b0 bl2 bl1 bl0 bll τ : ℝ) :
    outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll τ =
      b0 * J0 τ + b1 * J1 τ + b2 * J2 τ + b3 * J3 τ +
        bl0 * Jl0 τ + bl1 * Jl1 τ + bl2 * Jl2 τ + bll * Jll τ := by rfl

/-- Initial value $\phi_1(0) = 0$. -/
@[simp] theorem outerPhi1_zero (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ) :
    outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll 0 = 0 := by simp [outerPhi1_def]

private def outerPhi1Deriv (b3 b2 b1 b0 bl2 bl1 bl0 bll τ : ℝ) : ℝ :=
  b0 * τ + b1 * Real.artanh τ + b2 * J2Deriv τ + b3 * J3Deriv τ +
    bl0 * Jl0Deriv τ + bl1 * Jl1Deriv τ + bl2 * Jl2Deriv τ + bll * JllDeriv τ

private lemma hasDerivAt_outerPhi1_aux (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll)
      (outerPhi1Deriv b3 b2 b1 b0 bl2 bl1 bl0 bll τ) τ := by
  have hS := (((((hasDerivAt_J0 τ).const_mul b0).fun_add
    ((hasDerivAt_J1 hτ).const_mul b1)).fun_add
    ((hasDerivAt_J2_aux hτ).const_mul b2)).fun_add
    ((hasDerivAt_J3_aux hτ).const_mul b3)).fun_add
    (((((hasDerivAt_Jl0_aux hτ).const_mul bl0).fun_add
    ((hasDerivAt_Jl1_aux hτ).const_mul bl1)).fun_add
    ((hasDerivAt_Jl2_aux hτ).const_mul bl2)).fun_add
    ((hasDerivAt_Jll_aux hτ).const_mul bll))
  have hEq : outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll = fun t ↦
      (b0 * J0 t + b1 * J1 t + b2 * J2 t + b3 * J3 t) +
        (bl0 * Jl0 t + bl1 * Jl1 t + bl2 * Jl2 t + bll * Jll t) := by
    ext t; simp [outerPhi1_def, add_assoc]
  rw [hEq, outerPhi1Deriv]
  simpa only [add_assoc] using hS

/-- Differentiability of $\phi_1$ on $(-1, 1)$. -/
theorem differentiableAt_outerPhi1 (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll) τ :=
  (hasDerivAt_outerPhi1_aux b3 b2 b1 b0 bl2 bl1 bl0 bll hτ).differentiableAt

/-- Initial slope $\phi_1'(0) = 0$. -/
theorem hasDerivAt_outerPhi1_zero (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ) :
    HasDerivAt (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll) 0 0 := by
  simpa [outerPhi1Deriv, J2Deriv, J3Deriv, Jl0Deriv, Jl1Deriv, Jl2Deriv, JllDeriv,
    logArtanhCore_zero] using
    hasDerivAt_outerPhi1_aux b3 b2 b1 b0 bl2 bl1 bl0 bll (τ := 0) ⟨by norm_num, by norm_num⟩

/-- Exact `deriv (outerPhi1 ...) 0 = 0`. -/
theorem deriv_outerPhi1_zero (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ) :
    deriv (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll) 0 = 0 :=
  (hasDerivAt_outerPhi1_zero b3 b2 b1 b0 bl2 bl1 bl0 bll).deriv

/-- Order-$\epsilon$ outer ODE $\phi_1''(\tau) = \mathrm{outerOrder1RHS}(\tau)$ on $(-1, 1)$. -/
theorem hasDerivAt_deriv_outerPhi1 (b3 b2 b1 b0 bl2 bl1 bl0 bll : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll))
      (outerOrder1RHS b3 b2 b1 b0 bl2 bl1 bl0 bll τ) τ := by
  refine hasDerivAt_deriv_on_Ioo
    (fun _ ht ↦ hasDerivAt_outerPhi1_aux b3 b2 b1 b0 bl2 bl1 bl0 bll ht) (fun t ht ↦ ?_) hτ
  have hS := (((((hasDerivAt_id' t).const_mul b0).fun_add
    ((Real.hasDerivAt_artanh ht).const_mul b1)).fun_add
    ((hasDerivAt_J2Deriv ht).const_mul b2)).fun_add
    ((hasDerivAt_J3Deriv ht).const_mul b3)).fun_add
    (((((hasDerivAt_Jl0Deriv ht).const_mul bl0).fun_add
    ((hasDerivAt_Jl1Deriv ht).const_mul bl1)).fun_add
    ((hasDerivAt_Jl2Deriv ht).const_mul bl2)).fun_add
    ((hasDerivAt_JllDeriv ht).const_mul bll))
  have hEq : outerPhi1Deriv b3 b2 b1 b0 bl2 bl1 bl0 bll = fun u ↦
      (b0 * u + b1 * Real.artanh u + b2 * J2Deriv u + b3 * J3Deriv u) +
        (bl0 * Jl0Deriv u + bl1 * Jl1Deriv u + bl2 * Jl2Deriv u + bll * JllDeriv u) := by
    ext u; simp [outerPhi1Deriv, add_assoc]
  rw [hEq]
  refine hS.congr_deriv ?_
  rw [outerOrder1RHS_def]; ring

end OuterPhi1

end Papers.arxiv_2302_08335
