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

public import PaperLib.Analysis.ODE.ErmakovPinney
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2302_08335.OuterSolution

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sections 5.2–5.4: Inner Solution, Van Dyke Matching, and State Reconstruction

Formalizes the boundary-layer inner scaling, leading-order Ermakov–Pinney inner ODE and general
solution (Section 5.2), Van Dyke asymptotic matching, uniformly valid composite solution, bounce
minimum, and the $I^{5/2}$ vs $I^{3/2}$ outer-in-inner pole discrepancy (Section 5.3), as well as
the missing-$\sqrt{a_p}$ antiderivative discrepancy (Section 5.4).

## Source correspondence

* Section 5.2 – (`main.tex`,
  lines 826–858).
* Section 5.3 – (`main.tex`,
  lines 859–935).
* Section 5.4  (`main.tex`, lines 936–973).

## Formalization Notes

* `printedOuterInInner_ne_true`: `main.tex` line 894 prints
  $-\epsilon a_p / (2 I^{5/2}(t-\sqrt{I}))$ instead of $-\epsilon a_p / (2 I^{3/2}(t-\sqrt{I}))$
  (using $8 a_p / I^3$ rather than $b_3 = 8 a_3 / I^2$ from Appendix F).
* `hasDerivAt_innerPsi`, `hasDerivAt_innerTheta`, `deriv_innerPsi_ne_innerPsiDeriv`: `main.tex`
  lines 962 and 966 (`eq01:psi_inner`, `eq01:theta_inner`) omit $\sqrt{a_p}$ in the denominator,
  printing $\sqrt{a_p + 1}\,\mathrm{sign}(B_{-2}) / a_p$ instead of
  $\sqrt{a_p + 1}\,\mathrm{sign}(B_{-2}) / \sqrt{a_p}$.
-/

public section
noncomputable section

open scoped Topology Asymptotics

namespace Papers.arxiv_2302_08335

/-! ### Section 5.2: Inner Scalings and Leading-Order Ermakov–Pinney Solution -/

section InnerProblem

/-- Full boundary-layer inner ODE right-hand side (`eq01:inner_full`). -/
def innerFullRHS (ε aP a2 a1 a0 al2 al1 al0 all φ : ℝ) : ℝ :=
  aP / φ ^ 3 + Real.sqrt ε * (al2 * Real.log (Real.sqrt ε * φ) / φ ^ 2) +
    Real.sqrt ε * (a2 / φ ^ 2) + ε * (al1 * Real.log (Real.sqrt ε * φ) / φ) +
    ε * (a1 / φ) + ε ^ (3 / 2 : ℝ) * (all * Real.log (Real.sqrt ε * φ) ^ 2) +
    ε ^ (3 / 2 : ℝ) * (al0 * Real.log (Real.sqrt ε * φ)) + ε ^ (3 / 2 : ℝ) * a0 - Real.sqrt ε
theorem innerFullRHS_def (ε aP a2 a1 a0 al2 al1 al0 all φ : ℝ) :
    innerFullRHS ε aP a2 a1 a0 al2 al1 al0 all φ =
      aP / φ ^ 3 + Real.sqrt ε * (al2 * Real.log (Real.sqrt ε * φ) / φ ^ 2) +
        Real.sqrt ε * (a2 / φ ^ 2) + ε * (al1 * Real.log (Real.sqrt ε * φ) / φ) +
        ε * (a1 / φ) + ε ^ (3 / 2 : ℝ) * (all * Real.log (Real.sqrt ε * φ) ^ 2) +
        ε ^ (3 / 2 : ℝ) * (al0 * Real.log (Real.sqrt ε * φ)) +
        ε ^ (3 / 2 : ℝ) * a0 - Real.sqrt ε := by rfl

/-- Exact algebraic rescaling between `reducedPerturbRHS` and `innerFullRHS` for `0 < ε`. -/
theorem rescaled_reducedPerturbRHS_eq_innerFullRHS {ε : ℝ} (hε : 0 < ε)
    (aP a2 a1 a0 al2 al1 al0 all φ : ℝ) :
    Real.sqrt ε *
        (ε * reducedPerturbRHS aP a2 a1 a0 al2 al1 al0 all (Real.sqrt ε * φ) - 1) =
      innerFullRHS ε aP a2 a1 a0 al2 al1 al0 all φ := by
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, s ^ 2 = ε :=
    ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, Real.sq_sqrt hε.le⟩
  have hrpow : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 3]
    norm_num
  rw [reducedPerturbRHS_def, innerFullRHS_def, Real.sqrt_sq hs.le, hrpow]
  field_simp [hs.ne']

private lemma deriv_const_mul_affine (c a b : ℝ) (ha : a ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ c * f (a * s + b)) t = c * a * deriv f (a * t + b) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have haff : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id' t).const_mul a).add_const b
    have hiff : DifferentiableAt ℝ (fun s ↦ c * f (a * s + b)) t ↔
        DifferentiableAt ℝ f (a * t + b) := by
      refine ⟨fun h ↦ ?_, fun h ↦ (h.hasDerivAt.comp t haff).const_mul c |>.differentiableAt⟩
      have hpt : a⁻¹ * (a * t + b) - b / a = t := by field_simp [ha]; ring
      have h1 := h.const_mul c⁻¹
      rw [← hpt] at h1
      refine (h1.comp (a * t + b)
        ((differentiableAt_id.const_mul a⁻¹).sub_const (b / a))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]
      rw [show a * (a⁻¹ * u - b / a) + b = u by field_simp [ha]; ring, inv_mul_cancel_left₀ hc]
    by_cases hf : DifferentiableAt ℝ f (a * t + b)
    · have hd := ((hf.hasDerivAt.comp t haff).const_mul c).deriv
      dsimp only [Function.comp_apply] at hd
      rw [hd]; ring
    · rw [deriv_zero_of_not_differentiableAt hf,
        deriv_zero_of_not_differentiableAt (mt hiff.mp hf), mul_zero]

/-- Exact second-order ODE rescaling equivalence for
$\phi_{\mathrm{out}}(t) = \sqrt{\epsilon}\,\varphi_{\mathrm{in}}((t - \sqrt{I}) / \sqrt{\epsilon})$
(`0 < ε`). -/
theorem inner_ode_rescaling_iff {ε : ℝ} (hε : 0 < ε)
    (aP a2 a1 a0 al2 al1 al0 all I : ℝ) (φInner : ℝ → ℝ) (t : ℝ) :
    let φOuter : ℝ → ℝ := fun s ↦ Real.sqrt ε * φInner ((s - Real.sqrt I) / Real.sqrt ε)
    deriv (deriv φOuter) t =
        ε * reducedPerturbRHS aP a2 a1 a0 al2 al1 al0 all (φOuter t) - 1 ↔
      deriv (deriv φInner) ((t - Real.sqrt I) / Real.sqrt ε) =
        innerFullRHS ε aP a2 a1 a0 al2 al1 al0 all
          (φInner ((t - Real.sqrt I) / Real.sqrt ε)) := by
  intro φOuter
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hinv : (Real.sqrt ε)⁻¹ ≠ 0 := inv_ne_zero hs
  have hφ_eq : φOuter =
      fun s ↦ Real.sqrt ε * φInner ((Real.sqrt ε)⁻¹ * s + (-Real.sqrt I / Real.sqrt ε)) := by
    ext s; simp only [φOuter]; ring_nf
  have hd1 : deriv φOuter =
      fun s ↦ 1 * deriv φInner ((Real.sqrt ε)⁻¹ * s + (-Real.sqrt I / Real.sqrt ε)) := by
    ext s
    rw [hφ_eq, deriv_const_mul_affine (Real.sqrt ε) (Real.sqrt ε)⁻¹ (-Real.sqrt I / Real.sqrt ε)
      hinv φInner s, mul_inv_cancel₀ hs]
  have hd2 : deriv (deriv φOuter) t =
      (Real.sqrt ε)⁻¹ * deriv (deriv φInner) ((t - Real.sqrt I) / Real.sqrt ε) := by
    rw [hd1, deriv_const_mul_affine 1 (Real.sqrt ε)⁻¹ (-Real.sqrt I / Real.sqrt ε)
      hinv (deriv φInner) t, one_mul, show (Real.sqrt ε)⁻¹ * t + -Real.sqrt I / Real.sqrt ε =
        (t - Real.sqrt I) / Real.sqrt ε by ring]
  rw [hd2, ← rescaled_reducedPerturbRHS_eq_innerFullRHS hε]
  dsimp only [φOuter]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hs], fun h ↦ by rw [h]; field_simp [hs]⟩

/-- Inner-time form of `inner_ode_rescaling_iff` evaluated at
$t = \sqrt{I} + \sqrt{\epsilon}\,T$ (`0 < ε`). -/
theorem inner_ode_rescaling_iff_innerTime {ε : ℝ} (hε : 0 < ε)
    (aP a2 a1 a0 al2 al1 al0 all I : ℝ) (φInner : ℝ → ℝ) (T : ℝ) :
    let φOuter : ℝ → ℝ := fun s ↦ Real.sqrt ε * φInner ((s - Real.sqrt I) / Real.sqrt ε)
    deriv (deriv φOuter) (Real.sqrt I + Real.sqrt ε * T) =
        ε * reducedPerturbRHS aP a2 a1 a0 al2 al1 al0 all
          (φOuter (Real.sqrt I + Real.sqrt ε * T)) - 1 ↔
      deriv (deriv φInner) T = innerFullRHS ε aP a2 a1 a0 al2 al1 al0 all (φInner T) := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hT : (Real.sqrt I + Real.sqrt ε * T - Real.sqrt I) / Real.sqrt ε = T := by
    field_simp [hs]; ring
  simpa only [hT] using
    inner_ode_rescaling_iff hε aP a2 a1 a0 al2 al1 al0 all I φInner (Real.sqrt I + Real.sqrt ε * T)

/-- Leading-order inner Ermakov–Pinney general solution (`eq01:inner_solution`):
$\varphi_0(T) = \sqrt{P^2 + (\sqrt{a_p}\,T - Q)^2 / P^2}$. -/
def innerGeneralPhi (aP P Q T : ℝ) : ℝ :=
  Real.sqrt (P ^ 2 + (Real.sqrt aP * T - Q) ^ 2 / P ^ 2)
theorem innerGeneralPhi_def (aP P Q T : ℝ) :
    innerGeneralPhi aP P Q T = Real.sqrt (P ^ 2 + (Real.sqrt aP * T - Q) ^ 2 / P ^ 2) := by rfl

/-- Uniform positive lower bound $P \le \varphi_0(T)$ (`0 < aP`, `0 < P`). -/
theorem le_innerGeneralPhi {aP P : ℝ} (_haP : 0 < aP) (hP : 0 < P) (Q T : ℝ) :
    P ≤ innerGeneralPhi aP P Q T := by
  rw [innerGeneralPhi_def]
  calc P = Real.sqrt (P ^ 2) := (Real.sqrt_sq hP.le).symm
    _ ≤ Real.sqrt (P ^ 2 + (Real.sqrt aP * T - Q) ^ 2 / P ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- Strict positivity $0 < \varphi_0(T)$ (`0 < aP`, `0 < P`). -/
theorem innerGeneralPhi_pos {aP P : ℝ} (haP : 0 < aP) (hP : 0 < P) (Q T : ℝ) :
    0 < innerGeneralPhi aP P Q T :=
  lt_of_lt_of_le hP (le_innerGeneralPhi haP hP Q T)

private lemma innerGeneralPhi_eq_pinney {aP P : ℝ} (haP : 0 < aP) (hP : 0 < P) (Q : ℝ) :
    innerGeneralPhi aP P Q =
      fun T ↦ Real.sqrt (P ^ 2 + aP * (T / P - Q / (Real.sqrt aP * P)) ^ 2) := by
  ext T; rw [innerGeneralPhi_def]; congr 1
  have hs : Real.sqrt aP ≠ 0 := (Real.sqrt_pos.mpr haP).ne'
  have hsq : Real.sqrt aP ^ 2 = aP := Real.sq_sqrt haP.le
  field_simp [hs, hP.ne']; rw [hsq]; ring

/-- `innerGeneralPhi aP P Q` is a global Ermakov–Pinney solution for $f \equiv 0$ and coupling
$c = a_p$ (`0 < aP`, `0 < P`). -/
theorem isErmakovPinneySol_innerGeneralPhi {aP P : ℝ} (haP : 0 < aP) (hP : 0 < P) (Q : ℝ) :
    ODE.IsErmakovPinneySol (fun _ ↦ 0) aP (innerGeneralPhi aP P Q) := by
  let u : ℝ → ℝ := fun _ ↦ P; let u' : ℝ → ℝ := fun _ ↦ 0
  let v : ℝ → ℝ := fun T ↦ T / P - Q / (Real.sqrt aP * P); let v' : ℝ → ℝ := fun _ ↦ 1 / P
  have hu : ∀ T, HasDerivAt u (u' T) T := fun T ↦ hasDerivAt_const T P
  have hu' : ∀ T, HasDerivAt u' (-0 * u T) T := fun T ↦ by
    simpa using hasDerivAt_const T (0 : ℝ)
  have hv : ∀ T, HasDerivAt v (v' T) T := fun T ↦ by
    simpa [v, v'] using ((hasDerivAt_id' T).div_const P).sub_const (Q / (Real.sqrt aP * P))
  have hv' : ∀ T, HasDerivAt v' (-0 * v T) T := fun T ↦ by
    simpa [v'] using hasDerivAt_const T (1 / P)
  have hW : u 0 * v' 0 - u' 0 * v 0 = 1 := by
    simp only [u, u', v']; field_simp [hP.ne']; ring
  have hpin := (ODE.isErmakovPinneySol_sqrt_sq_add_mul_sq continuous_const haP hu hu' hv hv' hW).1
  rwa [← innerGeneralPhi_eq_pinney haP hP Q] at hpin

/-- First derivative of `innerGeneralPhi aP P Q` (`0 < aP`, `0 < P`). -/
theorem hasDerivAt_innerGeneralPhi {aP P : ℝ} (haP : 0 < aP) (hP : 0 < P) (Q T : ℝ) :
    HasDerivAt (innerGeneralPhi aP P Q)
      (Real.sqrt aP * (Real.sqrt aP * T - Q) / (P ^ 2 * innerGeneralPhi aP P Q T)) T := by
  have hs_pos : 0 < Real.sqrt aP := Real.sqrt_pos.mpr haP
  have hpos : 0 < P ^ 2 + (Real.sqrt aP * T - Q) ^ 2 / P ^ 2 := by positivity
  have hlin : HasDerivAt (fun τ : ℝ ↦ Real.sqrt aP * τ - Q) (Real.sqrt aP) T := by
    simpa using ((hasDerivAt_id' T).const_mul (Real.sqrt aP)).sub_const Q
  have hrad : HasDerivAt (fun τ : ℝ ↦ P ^ 2 + (Real.sqrt aP * τ - Q) ^ 2 / P ^ 2)
      (2 * (Real.sqrt aP * T - Q) * Real.sqrt aP / P ^ 2) T :=
    (((hlin.pow 2).div_const (P ^ 2)).const_add (P ^ 2)).congr_deriv (by ring)
  rw [show innerGeneralPhi aP P Q =
      fun τ ↦ Real.sqrt (P ^ 2 + (Real.sqrt aP * τ - Q) ^ 2 / P ^ 2) from
    funext (innerGeneralPhi_def aP P Q)]
  refine (hrad.sqrt hpos.ne').congr_deriv ?_
  have hw0 : Real.sqrt (P ^ 2 + (Real.sqrt aP * T - Q) ^ 2 / P ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hP.ne', hw0]

/-- Second derivative of `innerGeneralPhi aP P Q` solving `eq01:inner_problem`
$\varphi_0''(T) = a_p / \varphi_0(T)^3$ (`0 < aP`, `0 < P`). -/
theorem hasDerivAt_deriv_innerGeneralPhi {aP P : ℝ} (haP : 0 < aP) (hP : 0 < P) (Q T : ℝ) :
    HasDerivAt (deriv (innerGeneralPhi aP P Q)) (aP / innerGeneralPhi aP P Q T ^ 3) T := by
  have hsol := isErmakovPinneySol_innerGeneralPhi haP hP Q
  have hode := hsol.ode T
  simp only [zero_mul, add_zero] at hode
  exact hode ▸ hsol.hasDerivAt_deriv T

end InnerProblem

/-! ### Section 5.3: Van Dyke Asymptotic Matching and Uniformly Valid Solution -/

section AsymptoticMatching

private lemma sqrt_sq_add_sub_self {L A : ℝ} (hA : 0 ≤ A) (hL : 0 < L) :
    Real.sqrt (L ^ 2 + A) - L = A / (Real.sqrt (L ^ 2 + A) + L) := by
  have hD : 0 < Real.sqrt (L ^ 2 + A) + L := by linarith [Real.sqrt_nonneg (L ^ 2 + A)]
  refine eq_div_of_mul_eq hD.ne' ?_
  calc (Real.sqrt (L ^ 2 + A) - L) * (Real.sqrt (L ^ 2 + A) + L)
      = Real.sqrt (L ^ 2 + A) * Real.sqrt (L ^ 2 + A) - L ^ 2 := by ring
    _ = A := by rw [Real.mul_self_sqrt (by positivity)]; ring

/-- Inner-in-outer two-term asymptotic expansion (`main.tex` line 890):
$\sqrt{\epsilon}\,\varphi_0((t - \sqrt{I})/\sqrt{\epsilon}) =
\frac{\sqrt{a_p}(\sqrt{I} - t)}{P} + \epsilon^{1/2}\frac{Q}{P} + O(\epsilon)$
as $\epsilon \to 0^+$ for $0 < a_p$, $0 < P$, and $t < \sqrt{I}$. -/
theorem innerGeneralPhi_in_outer_isBigO {aP P I t : ℝ}
    (haP : 0 < aP) (hP : 0 < P) (ht : t < Real.sqrt I) (Q : ℝ) :
    (fun ε ↦ Real.sqrt ε * innerGeneralPhi aP P Q ((t - Real.sqrt I) / Real.sqrt ε) -
      (Real.sqrt aP * (Real.sqrt I - t) / P + Real.sqrt ε * Q / P))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hs_pos : 0 < Real.sqrt aP := Real.sqrt_pos.mpr haP
  have hd_pos : 0 < Real.sqrt I - t := sub_pos.mpr ht
  let c₀ : ℝ := Real.sqrt aP * (Real.sqrt I - t) / (2 * P)
  have hc₀ : 0 < c₀ := by positivity
  let L : ℝ → ℝ := fun ε ↦ Real.sqrt aP * (Real.sqrt I - t) / P + Real.sqrt ε * Q / P
  have hL_cont : ContinuousAt L 0 := by fun_prop
  have hL0 : L 0 = 2 * c₀ := by
    simp only [L, c₀, Real.sqrt_zero, zero_mul, zero_div, add_zero]; ring
  have hL_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₀ ≤ L ε :=
    ((hL0 ▸ hL_cont.tendsto).mono_left nhdsWithin_le_nhds).eventually
      (eventually_ge_nhds (by linarith))
  refine Asymptotics.isBigO_iff.mpr ⟨P ^ 2 / c₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hL_ev] with ε (hε : 0 < ε) hLε
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hrad_eq : Real.sqrt ε * innerGeneralPhi aP P Q ((t - Real.sqrt I) / Real.sqrt ε) =
      Real.sqrt (L ε ^ 2 + ε * P ^ 2) := by
    rw [innerGeneralPhi_def, ← Real.sqrt_mul hε.le]
    congr 1; simp only [L]; field_simp [hsε, hP.ne']; rw [hsq]; ring
  have hD : 0 < Real.sqrt (L ε ^ 2 + ε * P ^ 2) + L ε := by
    linarith [Real.sqrt_nonneg (L ε ^ 2 + ε * P ^ 2)]
  rw [hrad_eq, sqrt_sq_add_sub_self (by positivity) (by linarith), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hD.le), abs_of_pos hε]
  calc ε * P ^ 2 / (Real.sqrt (L ε ^ 2 + ε * P ^ 2) + L ε)
      ≤ ε * P ^ 2 / c₀ := div_le_div_of_nonneg_left (by positivity) hc₀
        (by linarith [Real.sqrt_nonneg (L ε ^ 2 + ε * P ^ 2)])
    _ = P ^ 2 / c₀ * ε := by ring

/-- Exact singular pole coefficient of the outer-in-inner expansion as $t \to \sqrt{I}^-$ ($0 < I$):
$\lim_{t \to \sqrt{I}^-} (\sqrt{I} - t)(\phi_{\mathrm{out}}(t) - \phi_0(t)) =
\frac{\epsilon a_p}{2 I^{3/2}}$. -/
theorem tendsto_outerInInner_pole (ε aP a2 a1 a0 al2 al1 al0 all : ℝ)
    {I : ℝ} (hI : 0 < I) :
    Filter.Tendsto
      (fun t ↦ (Real.sqrt I - t) *
        (outerCompositePhi ε aP a2 a1 a0 al2 al1 al0 all I t - outerPhi0 I t))
      (𝓝[<] Real.sqrt I) (𝓝 (ε * aP / (2 * I ^ (3 / 2 : ℝ)))) := by
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  let b3 := outerB3 aP I; let b2 := outerB2 a2 al2 I; let b1 := outerB1 a1 al1 I
  let b0 := outerB0 a0 al0 all I; let bl2 := outerBl2 al2 I; let bl1 := outerBl1 al1
  let bl0 := outerBl0 al0 all I; let bll := outerBll all I
  let φ₁ := outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll
  have hscaled : Filter.Tendsto (fun t : ℝ ↦ t / Real.sqrt I) (𝓝[<] Real.sqrt I) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : ContinuousAt (fun t : ℝ ↦ t / Real.sqrt I) (Real.sqrt I) :=
        continuousAt_id.div_const _
      simpa [div_self hsI.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ (div_lt_one hsI).mpr ht⟩
  have hpole : Filter.Tendsto (fun t : ℝ ↦ (1 - (t / Real.sqrt I) ^ 2) * φ₁ (t / Real.sqrt I))
      (𝓝[<] Real.sqrt I) (𝓝 (b3 / 8)) :=
    (tendsto_one_sub_sq_mul_outerPhi1 b3 b2 b1 b0 bl2 bl1 bl0 bll).comp hscaled
  have hpref : Filter.Tendsto (fun t : ℝ ↦ ε * Real.sqrt I / (1 + t / Real.sqrt I))
      (𝓝[<] Real.sqrt I) (𝓝 (ε * Real.sqrt I / 2)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ε * Real.sqrt I / (1 + t / Real.sqrt I))
        (Real.sqrt I) :=
      ContinuousAt.div continuousAt_const (continuousAt_const.add (continuousAt_id.div_const _))
        (by rw [div_self hsI.ne']; norm_num)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; rw [div_self hsI.ne']; norm_num
  have hmul := hpref.mul hpole
  have hlim_eq : (ε * Real.sqrt I / 2) * (b3 / 8) = ε * aP / (2 * I ^ (3 / 2 : ℝ)) := by
    have hrpow : I ^ (3 / 2 : ℝ) = I * Real.sqrt I := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hI, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow]; simp only [b3, outerB3_def]
    field_simp [hsI.ne', hI.ne']; rw [Real.sq_sqrt hI.le]; ring
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -Real.sqrt I < Real.sqrt I)] with t ht
  have hsum0 : Real.sqrt I + t ≠ 0 := by linarith [ht.1]
  simp only [outerCompositePhi_def, add_sub_cancel_left]
  field_simp [hsum0, hsI.ne']; ring

/-- Discrepancy in `main.tex` line 894: the printed outer-in-inner singular coefficient uses
$I^{5/2}$ in the denominator instead of $I^{3/2}$, disagreeing with the true limit when
$\epsilon > 0$, $a_p > 0$, $I > 0$, $I \ne 1$. -/
theorem printedOuterInInner_ne_true {ε aP I : ℝ}
    (hε : 0 < ε) (haP : 0 < aP) (hI : 0 < I) (hI1 : I ≠ 1) :
    ε * aP / (2 * I ^ (5 / 2 : ℝ)) ≠ ε * aP / (2 * I ^ (3 / 2 : ℝ)) := by
  intro h
  have hnum : ε * aP ≠ 0 := mul_ne_zero hε.ne' haP.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hden : 2 * I ^ (5 / 2 : ℝ) = 2 * I ^ (3 / 2 : ℝ) := mul_left_cancel₀ hnum h.symm
  have hrpow : I ^ (5 / 2 : ℝ) = I ^ (3 / 2 : ℝ) * I := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hI, Real.rpow_one]
  have h32 : I ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hI _).ne'
  rw [hrpow] at hden
  exact hI1 (mul_left_cancel₀ (mul_ne_zero two_ne_zero h32)
    (by linarith [mul_one (2 * I ^ (3 / 2 : ℝ))]))

/-- Instantiation of `printedOuterInInner_ne_true` at $I = \pi / 50$ (`main.tex` line 932). -/
theorem printedOuterInInner_ne_true_benchmark {ε aP : ℝ} (hε : 0 < ε) (haP : 0 < aP) :
    ε * aP / (2 * (Real.pi / 50) ^ (5 / 2 : ℝ)) ≠
      ε * aP / (2 * (Real.pi / 50) ^ (3 / 2 : ℝ)) :=
  printedOuterInInner_ne_true hε haP (by positivity) (by linarith [Real.pi_lt_four])

/-- The outer-in-inner singular limit does not converge to the printed $I^{5/2}$ expression
(`main.tex` line 894) whenever $\epsilon > 0$, $a_p > 0$, $I > 0$, and $I \ne 1$. -/
theorem not_tendsto_printedOuterInInner {ε aP I : ℝ}
    (hε : 0 < ε) (haP : 0 < aP) (hI : 0 < I) (hI1 : I ≠ 1)
    (a2 a1 a0 al2 al1 al0 all : ℝ) :
    ¬ Filter.Tendsto
        (fun t ↦ (Real.sqrt I - t) *
          (outerCompositePhi ε aP a2 a1 a0 al2 al1 al0 all I t - outerPhi0 I t))
        (𝓝[<] Real.sqrt I) (𝓝 (ε * aP / (2 * I ^ (5 / 2 : ℝ)))) := by
  intro hbad
  exact printedOuterInInner_ne_true hε haP hI hI1
    (tendsto_nhds_unique hbad (tendsto_outerInInner_pole ε aP a2 a1 a0 al2 al1 al0 all hI))

/-- Van Dyke asymptotic matching uniqueness (`main.tex` line 896): equating the inner-in-outer
and outer-in-inner expansions uniquely determines $P = \sqrt{a_p / I}$ and $Q = 0$ for
$0 < a_p$, $0 < I$, $0 < P$. -/
theorem vanDyke_matching_iff {aP I P : ℝ} (haP : 0 < aP) (hI : 0 < I) (hP : 0 < P) (Q : ℝ) :
    (∀ t < Real.sqrt I, Real.sqrt aP * (Real.sqrt I - t) / P = Real.sqrt I * (Real.sqrt I - t)) ∧
        Q / P = 0 ↔
      P = Real.sqrt (aP / I) ∧ Q = 0 := by
  have hsP : Real.sqrt (aP / I) = Real.sqrt aP / Real.sqrt I := Real.sqrt_div haP.le I
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hsaP : 0 < Real.sqrt aP := Real.sqrt_pos.mpr haP
  constructor
  · rintro ⟨h1, h2⟩
    have hQ : Q = 0 := (div_eq_zero_iff.mp h2).resolve_right hP.ne'
    have ht1 := h1 (Real.sqrt I - 1) (by linarith)
    rw [show Real.sqrt I - (Real.sqrt I - 1) = 1 by ring, mul_one, mul_one] at ht1
    refine ⟨?_, hQ⟩
    rw [hsP]
    exact (eq_div_iff hsI.ne').mpr (by rw [(div_eq_iff hP.ne').mp ht1, mul_comm])
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun t _ ↦ ?_, zero_div _⟩
    rw [hsP]; field_simp [hsaP.ne', hsI.ne']

/-- One-term matched inner solution (`eq01:phi_inner`):
$\varphi(T) = \sqrt{a_p / I + I T^2}$. -/
def innerMatchedPhi (aP I T : ℝ) : ℝ := Real.sqrt (aP / I + I * T ^ 2)
theorem innerMatchedPhi_def (aP I T : ℝ) :
    innerMatchedPhi aP I T = Real.sqrt (aP / I + I * T ^ 2) := by rfl

/-- Substituting $P = \sqrt{a_p / I}$ and $Q = 0$ into `innerGeneralPhi` yields
`innerMatchedPhi` (`0 < aP`, `0 < I`). -/
theorem innerGeneralPhi_matched {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) :
    innerGeneralPhi aP (Real.sqrt (aP / I)) 0 = innerMatchedPhi aP I := by
  ext T
  rw [innerGeneralPhi_def, innerMatchedPhi_def, sub_zero, mul_pow, Real.sq_sqrt haP.le,
    Real.sq_sqrt (div_pos haP hI).le]
  congr 1; field_simp [haP.ne', hI.ne']

/-- `innerMatchedPhi aP I` is a global Ermakov–Pinney solution for $f \equiv 0$ and coupling
$c = a_p$ (`0 < aP`, `0 < I`). -/
theorem isErmakovPinneySol_innerMatchedPhi {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) :
    ODE.IsErmakovPinneySol (fun _ ↦ 0) aP (innerMatchedPhi aP I) := by
  rw [← innerGeneralPhi_matched haP hI]
  exact isErmakovPinneySol_innerGeneralPhi haP (Real.sqrt_pos.mpr (div_pos haP hI)) 0

/-- Uniformly valid composite approximation (`eq01:uniformly_valid_solution`):
$\phi_{\mathrm{unif}}(t) = -\frac{(\sqrt{I} - t)^2}{2} + \sqrt{\frac{\epsilon a_p}{I} +
I(t - \sqrt{I})^2}$. -/
def uniformCompositePhi (ε aP I t : ℝ) : ℝ :=
  -(Real.sqrt I - t) ^ 2 / 2 + Real.sqrt (ε * aP / I + I * (t - Real.sqrt I) ^ 2)
theorem uniformCompositePhi_def (ε aP I t : ℝ) :
    uniformCompositePhi ε aP I t =
      -(Real.sqrt I - t) ^ 2 / 2 + Real.sqrt (ε * aP / I + I * (t - Real.sqrt I) ^ 2) := by rfl

/-- Additive composite construction: outer plus inner minus common overlap equals
`uniformCompositePhi` (`0 < ε`, `0 < I`). -/
theorem uniformCompositePhi_eq_additive {ε aP I : ℝ} (hε : 0 < ε) (hI : 0 < I) (t : ℝ) :
    outerPhi0 I t + Real.sqrt ε * innerMatchedPhi aP I ((t - Real.sqrt I) / Real.sqrt ε) -
        Real.sqrt I * (Real.sqrt I - t) =
      uniformCompositePhi ε aP I t := by
  rw [outerPhi0_def, innerMatchedPhi_def, uniformCompositePhi_def, ← Real.sqrt_mul hε.le]
  obtain ⟨sε, hsε, rfl⟩ : ∃ s > 0, s ^ 2 = ε :=
    ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, Real.sq_sqrt hε.le⟩
  obtain ⟨sI, hsI, rfl⟩ : ∃ s > 0, s ^ 2 = I :=
    ⟨Real.sqrt I, Real.sqrt_pos.mpr hI, Real.sq_sqrt hI.le⟩
  rw [Real.sqrt_sq hsε.le, Real.sqrt_sq hsI.le]
  have hin : sε ^ 2 * (aP / sI ^ 2 + sI ^ 2 * ((t - sI) / sε) ^ 2) =
      sε ^ 2 * aP / sI ^ 2 + sI ^ 2 * (t - sI) ^ 2 := by
    field_simp [hsε.ne', hsI.ne']
  rw [hin]; ring

/-- Outer $O(\epsilon)$ consistency of `uniformCompositePhi` with `outerPhi0` as $\epsilon \to 0^+$
for $0 < a_p$, $0 < I$, $t < \sqrt{I}$. -/
theorem uniformCompositePhi_sub_outerPhi0_isBigO {aP I t : ℝ}
    (haP : 0 < aP) (hI : 0 < I) (ht : t < Real.sqrt I) :
    (fun ε ↦ uniformCompositePhi ε aP I t - outerPhi0 I t) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  obtain ⟨sI, hsI, rfl⟩ : ∃ s > 0, s ^ 2 = I :=
    ⟨Real.sqrt I, Real.sqrt_pos.mpr hI, Real.sq_sqrt hI.le⟩
  rw [Real.sqrt_sq hsI.le] at ht
  let L : ℝ := sI * (sI - t)
  have hL : 0 < L := mul_pos hsI (sub_pos.mpr ht)
  refine Asymptotics.isBigO_iff.mpr ⟨aP / (sI ^ 2 * L), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsub : uniformCompositePhi ε aP (sI ^ 2) t - outerPhi0 (sI ^ 2) t =
      Real.sqrt (L ^ 2 + ε * aP / sI ^ 2) - L := by
    rw [uniformCompositePhi_def, outerPhi0_def, Real.sqrt_sq hsI.le,
      show ε * aP / sI ^ 2 + sI ^ 2 * (t - sI) ^ 2 = L ^ 2 + ε * aP / sI ^ 2 by
        simp only [L]; ring]
    simp only [L]; ring
  have hD : 0 < Real.sqrt (L ^ 2 + ε * aP / sI ^ 2) + L := by
    linarith [Real.sqrt_nonneg (L ^ 2 + ε * aP / sI ^ 2)]
  rw [hsub, sqrt_sq_add_sub_self (by positivity) hL, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by positivity) hD.le), abs_of_pos hε]
  calc (ε * aP / sI ^ 2) / (Real.sqrt (L ^ 2 + ε * aP / sI ^ 2) + L)
      ≤ (ε * aP / sI ^ 2) / L := div_le_div_of_nonneg_left (by positivity) hL
        (by linarith [Real.sqrt_nonneg (L ^ 2 + ε * aP / sI ^ 2)])
    _ = aP / (sI ^ 2 * L) * ε := by ring

/-- Exact inner remainder in boundary-layer coordinates $t = \sqrt{I} + \sqrt{\epsilon}\,T$
(`0 ≤ ε`, `0 < I`):
$\phi_{\mathrm{unif}}(\sqrt{I} + \sqrt{\epsilon}\,T) - \sqrt{\epsilon}\,\varphi(T) =
-\epsilon T^2 / 2$. -/
theorem uniformCompositePhi_sub_inner_eq {ε aP I : ℝ} (hε : 0 ≤ ε) (_hI : 0 < I) (T : ℝ) :
    uniformCompositePhi ε aP I (Real.sqrt I + Real.sqrt ε * T) -
        Real.sqrt ε * innerMatchedPhi aP I T =
      -ε * T ^ 2 / 2 := by
  have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  rw [uniformCompositePhi_def, innerMatchedPhi_def, ← Real.sqrt_mul hε,
    show ε * aP / I + I * (Real.sqrt I + Real.sqrt ε * T - Real.sqrt I) ^ 2 =
      ε * (aP / I + I * T ^ 2) by
      rw [show Real.sqrt I + Real.sqrt ε * T - Real.sqrt I = Real.sqrt ε * T by ring,
        mul_pow, hsqε]; ring,
    add_sub_cancel_right, show Real.sqrt I - (Real.sqrt I + Real.sqrt ε * T) =
      -(Real.sqrt ε * T) by ring, neg_sq, mul_pow, hsqε]
  ring

/-- Bounce value $\phi_{\mathrm{unif}}(\sqrt{I}) = \sqrt{\epsilon a_p / I}$
(`0 ≤ ε`, `0 ≤ aP`, `0 < I`). -/
theorem uniformCompositePhi_bounce_min_val {ε aP I : ℝ}
    (_hε : 0 ≤ ε) (_haP : 0 ≤ aP) (_hI : 0 < I) :
    uniformCompositePhi ε aP I (Real.sqrt I) = Real.sqrt (ε * aP / I) := by
  simp [uniformCompositePhi_def]

/-- Local bounce minimum property: $\phi_{\mathrm{unif}}(\sqrt{I}) \le \phi_{\mathrm{unif}}(t)$
whenever $(t - \sqrt{I})^2 \le 4 (I - \sqrt{\epsilon a_p / I})$
(`0 ≤ ε`, `0 ≤ aP`, `0 < I`). -/
theorem uniformCompositePhi_bounce_min_le {ε aP I t : ℝ}
    (hε : 0 ≤ ε) (haP : 0 ≤ aP) (hI : 0 < I)
    (ht : (t - Real.sqrt I) ^ 2 ≤ 4 * (I - Real.sqrt (ε * aP / I))) :
    uniformCompositePhi ε aP I (Real.sqrt I) ≤ uniformCompositePhi ε aP I t := by
  rw [uniformCompositePhi_bounce_min_val hε haP hI, uniformCompositePhi_def]
  let m : ℝ := Real.sqrt (ε * aP / I); let u : ℝ := (t - Real.sqrt I) ^ 2
  have hm2 : m ^ 2 = ε * aP / I := Real.sq_sqrt (by positivity)
  have hsq_le : (m + u / 2) ^ 2 ≤ m ^ 2 + I * u := by
    have hdiff : (m ^ 2 + I * u) - (m + u / 2) ^ 2 = u * (4 * (I - m) - u) / 4 := by ring
    have hnonneg : 0 ≤ u * (4 * (I - m) - u) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith
  have hsqrt : m + u / 2 ≤ Real.sqrt (ε * aP / I + I * u) := by
    rw [← hm2]; exact Real.le_sqrt_of_sq_le hsq_le
  rw [show (Real.sqrt I - t) ^ 2 = u from by simp only [u]; ring]
  linarith

end AsymptoticMatching

/-! ### Section 5.4: Reconstructing the State Variables in the Inner Region -/

section InnerStateReconstruction

/-- Leading-order inner precession rate $\psi'(T)$ (`eq01:Psi_inner`), with $s = \mathrm{sign}(B_2)$
and $a_3 = a_p$. -/
def innerPsiDeriv (aP I s T : ℝ) : ℝ := Real.sqrt (aP + 1) * s / (aP / I + I * T ^ 2)
theorem innerPsiDeriv_def (aP I s T : ℝ) :
    innerPsiDeriv aP I s T = Real.sqrt (aP + 1) * s / (aP / I + I * T ^ 2) := by rfl

/-- Leading-order inner spin rate $\theta'(T) = -\psi'(T)$ (`eq01:Theta_inner`). -/
def innerThetaDeriv (aP I s T : ℝ) : ℝ := -innerPsiDeriv aP I s T
theorem innerThetaDeriv_def (aP I s T : ℝ) :
    innerThetaDeriv aP I s T = -innerPsiDeriv aP I s T := by rfl

/-- Maximum outer-time precession rate $\left.\frac{d\psi}{dt}\right|_{\max} =
\frac{I \sqrt{a_p + 1}\,s}{\epsilon^{1/2} a_p}$ (`eq01:dpsi_max`). -/
def innerPsiMaxRate (ε aP I s : ℝ) : ℝ := I * Real.sqrt (aP + 1) * s / (Real.sqrt ε * aP)
theorem innerPsiMaxRate_def (ε aP I s : ℝ) :
    innerPsiMaxRate ε aP I s = I * Real.sqrt (aP + 1) * s / (Real.sqrt ε * aP) := by rfl

/-- Printed inner precession antiderivative $\psi(T)$ (`eq01:psi_inner`, `main.tex` line 962). -/
def innerPsi (aP I s Cψ T : ℝ) : ℝ :=
  (Real.sqrt (aP + 1) * s / aP) * Real.arctan (I * T / Real.sqrt aP) + Cψ
theorem innerPsi_def (aP I s Cψ T : ℝ) :
    innerPsi aP I s Cψ T =
      (Real.sqrt (aP + 1) * s / aP) * Real.arctan (I * T / Real.sqrt aP) + Cψ := by rfl

/-- Printed inner spin antiderivative $\theta(T)$ (`eq01:theta_inner`, `main.tex` line 966). -/
def innerTheta (aP I s Cθ T : ℝ) : ℝ :=
  -(Real.sqrt (aP + 1) * s / aP) * Real.arctan (I * T / Real.sqrt aP) + Cθ
theorem innerTheta_def (aP I s Cθ T : ℝ) :
    innerTheta aP I s Cθ T =
      -(Real.sqrt (aP + 1) * s / aP) * Real.arctan (I * T / Real.sqrt aP) + Cθ := by rfl

/-- Leading-order inner nutation rate $\varphi'(T) = \frac{I T}{\sqrt{a_p / I + I T^2}}$
(`main.tex` line 970). -/
def innerPhiDeriv (aP I T : ℝ) : ℝ := I * T / Real.sqrt (aP / I + I * T ^ 2)
theorem innerPhiDeriv_def (aP I T : ℝ) :
    innerPhiDeriv aP I T = I * T / Real.sqrt (aP / I + I * T ^ 2) := by rfl

/-- Derivative of `innerPsi aP I s Cψ` with respect to $T$ (`0 < aP`, `0 < I`), revealing the
missing $1 / \sqrt{a_p}$ factor in `main.tex` line 962 (`eq01:psi_inner`). -/
theorem hasDerivAt_innerPsi {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cψ T : ℝ) :
    HasDerivAt (innerPsi aP I s Cψ) (innerPsiDeriv aP I s T / Real.sqrt aP) T := by
  obtain ⟨sa, hsa, rfl⟩ : ∃ s > 0, s ^ 2 = aP :=
    ⟨Real.sqrt aP, Real.sqrt_pos.mpr haP, Real.sq_sqrt haP.le⟩
  have hden : sa ^ 2 / I + I * T ^ 2 ≠ 0 := by positivity
  have harg : HasDerivAt (fun τ : ℝ ↦ I * τ / sa) (I / sa) T := by
    simpa using ((hasDerivAt_id' T).const_mul I).div_const sa
  have hfull := (((Real.hasDerivAt_arctan (I * T / sa)).comp T harg).const_mul
    (Real.sqrt (sa ^ 2 + 1) * s / sa ^ 2)).add_const Cψ
  rw [show innerPsi (sa ^ 2) I s Cψ = fun τ ↦
      (Real.sqrt (sa ^ 2 + 1) * s / sa ^ 2) * Real.arctan (I * τ / Real.sqrt (sa ^ 2)) + Cψ from
    funext (innerPsi_def (sa ^ 2) I s Cψ), Real.sqrt_sq hsa.le]
  refine hfull.congr_deriv ?_
  rw [innerPsiDeriv_def]
  field_simp [hsa.ne', hI.ne', hden]

/-- Derivative of `innerTheta aP I s Cθ` with respect to $T$ (`0 < aP`, `0 < I`), revealing the
missing $1 / \sqrt{a_p}$ factor in `main.tex` line 966 (`eq01:theta_inner`). -/
theorem hasDerivAt_innerTheta {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cθ T : ℝ) :
    HasDerivAt (innerTheta aP I s Cθ) (innerThetaDeriv aP I s T / Real.sqrt aP) T := by
  have h := (hasDerivAt_innerPsi haP hI s (-Cθ) T).neg
  rw [show innerTheta aP I s Cθ = fun τ ↦ -innerPsi aP I s (-Cθ) τ from by
    ext τ; rw [innerTheta_def, innerPsi_def]; ring, innerThetaDeriv_def, neg_div]
  exact h

/-- Scaling `innerPsi` by $\sqrt{a_p}$ yields an exact antiderivative of `innerPsiDeriv`
(`0 < aP`, `0 < I`). -/
theorem hasDerivAt_innerPsi_scaled {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cψ T : ℝ) :
    HasDerivAt (fun τ ↦ Real.sqrt aP * (innerPsi aP I s Cψ τ - Cψ))
      (innerPsiDeriv aP I s T) T := by
  have hs : Real.sqrt aP ≠ 0 := (Real.sqrt_pos.mpr haP).ne'
  exact (((hasDerivAt_innerPsi haP hI s Cψ T).sub_const Cψ).const_mul (Real.sqrt aP)).congr_deriv
    (by field_simp [hs])

/-- Discrepancy in `main.tex` line 962 (`eq01:psi_inner`): the derivative of `innerPsi` disagrees
with `innerPsiDeriv` whenever $a_p > 0$, $a_p \ne 1$, $I > 0$, and $s \ne 0$. -/
theorem deriv_innerPsi_ne_innerPsiDeriv {aP I : ℝ}
    (haP : 0 < aP) (haP1 : aP ≠ 1) (hI : 0 < I) {s : ℝ} (hs : s ≠ 0) (Cψ T : ℝ) :
    deriv (innerPsi aP I s Cψ) T ≠ innerPsiDeriv aP I s T := by
  rw [(hasDerivAt_innerPsi haP hI s Cψ T).deriv]
  have hnum : innerPsiDeriv aP I s T ≠ 0 := by
    rw [innerPsiDeriv_def]
    have h1 : Real.sqrt (aP + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    positivity
  intro h
  have h1 := (div_eq_iff (Real.sqrt_pos.mpr haP).ne').mp h
  conv_lhs at h1 => rw [← mul_one (innerPsiDeriv aP I s T)]
  have hs1 : Real.sqrt aP = 1 := (mul_left_cancel₀ hnum h1).symm
  exact haP1 (by rw [← Real.sq_sqrt haP.le, hs1]; norm_num)

/-- Scaling `innerTheta` by $\sqrt{a_p}$ yields an exact antiderivative of `innerThetaDeriv`
(`0 < aP`, `0 < I`). -/
theorem hasDerivAt_innerTheta_scaled {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s Cθ T : ℝ) :
    HasDerivAt (fun τ ↦ Real.sqrt aP * (innerTheta aP I s Cθ τ - Cθ))
      (innerThetaDeriv aP I s T) T := by
  have hs : Real.sqrt aP ≠ 0 := (Real.sqrt_pos.mpr haP).ne'
  exact (((hasDerivAt_innerTheta haP hI s Cθ T).sub_const Cθ).const_mul (Real.sqrt aP)).congr_deriv
    (by field_simp [hs])

/-- Discrepancy in `main.tex` line 966 (`eq01:theta_inner`): the derivative of `innerTheta`
disagrees with `innerThetaDeriv` whenever $a_p > 0$, $a_p \ne 1$, $I > 0$, and $s \ne 0$. -/
theorem deriv_innerTheta_ne_innerThetaDeriv {aP I : ℝ}
    (haP : 0 < aP) (haP1 : aP ≠ 1) (hI : 0 < I) {s : ℝ} (hs : s ≠ 0) (Cθ T : ℝ) :
    deriv (innerTheta aP I s Cθ) T ≠ innerThetaDeriv aP I s T := by
  rw [(hasDerivAt_innerTheta haP hI s Cθ T).deriv]
  have hnum : innerThetaDeriv aP I s T ≠ 0 := by
    rw [innerThetaDeriv_def, innerPsiDeriv_def, neg_ne_zero]
    have h1 : Real.sqrt (aP + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    positivity
  intro h
  have h1 := (div_eq_iff (Real.sqrt_pos.mpr haP).ne').mp h
  conv_lhs at h1 => rw [← mul_one (innerThetaDeriv aP I s T)]
  have hs1 : Real.sqrt aP = 1 := (mul_left_cancel₀ hnum h1).symm
  exact haP1 (by rw [← Real.sq_sqrt haP.le, hs1]; norm_num)

/-- Derivative $\varphi'(T) = \frac{I T}{\sqrt{a_p / I + I T^2}}$ of `innerMatchedPhi`
(`0 < aP`, `0 < I`, `main.tex` line 970). -/
theorem hasDerivAt_innerMatchedPhi {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (T : ℝ) :
    HasDerivAt (innerMatchedPhi aP I) (innerPhiDeriv aP I T) T := by
  have hpos : 0 < aP / I + I * T ^ 2 := by positivity
  have hrad : HasDerivAt (fun τ : ℝ ↦ aP / I + I * τ ^ 2) (2 * I * T) T :=
    ((((hasDerivAt_id' T).pow 2).const_mul I).const_add (aP / I)).congr_deriv (by ring)
  rw [show innerMatchedPhi aP I = fun τ ↦ Real.sqrt (aP / I + I * τ ^ 2) from
    funext (innerMatchedPhi_def aP I)]
  refine (hrad.sqrt hpos.ne').congr_deriv ?_
  rw [innerPhiDeriv_def]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- Peak precession rate bound $|\psi'(T)| \le |\psi'(0)|$ (`0 < aP`, `0 < I`,
`main.tex` line 951). -/
theorem abs_innerPsiDeriv_le_zero {aP I : ℝ} (haP : 0 < aP) (hI : 0 < I) (s T : ℝ) :
    |innerPsiDeriv aP I s T| ≤ |innerPsiDeriv aP I s 0| := by
  rw [innerPsiDeriv_def, innerPsiDeriv_def]
  have h0 : 0 < aP / I + I * (0 : ℝ) ^ 2 := by positivity
  have hT : 0 < aP / I + I * T ^ 2 := by positivity
  have hle : aP / I + I * (0 : ℝ) ^ 2 ≤ aP / I + I * T ^ 2 := by
    simp only [zero_pow two_ne_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  rw [abs_div, abs_div, abs_of_pos hT, abs_of_pos h0]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h0 hle

/-- Outer-time maximum precession rate scaling (`eq01:dpsi_max`, `main.tex` line 953):
$\psi'(0) / \sqrt{\epsilon} = \left.\frac{d\psi}{dt}\right|_{\max}$ (`0 < ε`, `0 < aP`, `0 < I`). -/
theorem innerPsiDeriv_zero_div_sqrt {ε aP I : ℝ}
    (_hε : 0 < ε) (_haP : 0 < aP) (_hI : 0 < I) (s : ℝ) :
    innerPsiDeriv aP I s 0 / Real.sqrt ε = innerPsiMaxRate ε aP I s := by
  simp only [innerPsiDeriv_def, innerPsiMaxRate_def, zero_pow two_ne_zero, mul_zero,
    add_zero, div_div_eq_mul_div, div_div]
  ring

end InnerStateReconstruction

end Papers.arxiv_2302_08335
