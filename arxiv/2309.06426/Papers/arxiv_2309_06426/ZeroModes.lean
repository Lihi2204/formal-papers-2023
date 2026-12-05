module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.FourierBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Mode Streak Propagator and Exact ODE Solution (Section 3)

Exact solution and branch-free hyperbolic matrix exponential for the streamwise-independent
($k = 0$) streak system (`eq:k=0modeFou`, Section 3 of `CZDZ-Linear3DBoussinesq.tex`), covering
both the decoupled 1D heat evolution at $l = 0$ (line 415) and the coupled $4 \times 4$
oscillatory system for $z$-mean-free streak modes ($l \neq 0$, `eq:SimVarZero`–`eq:expMt`).
Uniform-in-$(\nu,\kappa)$ entry bounds and Theorem 2 (`thm:noliftup`) are proved in
`Papers.«arxiv-2309.06426».StreakBounds`.

## Main declarations

* `Papers.«arxiv-2309.06426».zeroModeHeatSolution`,
  `Papers.«arxiv-2309.06426».isZeroFourierSol_zeroModeHeatSolution`: decoupled 1D heat evolution
  for $(k, l) = (0, 0)$ (Section 3, line 415).
* `Papers.«arxiv-2309.06426».streakRescaled`,
  `Papers.«arxiv-2309.06426».hasDerivAt_streakRescaled`: symmetric rescaled variables
  $(f_0, h_0, g_0, \gamma_0)$ (`eq:SimVarZero`–`eq:SimVarZero2`) and their $4 \times 4$ block
  upper-triangular ODE system (lines 426–464).
* `Papers.«arxiv-2309.06426».streakCos`,
  `Papers.«arxiv-2309.06426».streakSinc`,
  `Papers.«arxiv-2309.06426».streakM11`,
  `Papers.«arxiv-2309.06426».streakM12`,
  `Papers.«arxiv-2309.06426».streakM22`: branch-free entire hyperbolic propagator and explicit
  matrix-exponential entries (`eq:expMt`–`eq:solutionZero`, lines 512–548).
* `Papers.«arxiv-2309.06426».streakRescaledSolution`,
  `Papers.«arxiv-2309.06426».hasDerivAt_streakRescaledSolution`,
  `Papers.«arxiv-2309.06426».eq_streakRescaledSolution_of_ode`: existence and uniqueness of the
  exact rescaled streak solution for $l \neq 0$.
* `Papers.«arxiv-2309.06426».exp_neg_mul_norm_streakCos_le`,
  `Papers.«arxiv-2309.06426».exp_neg_mul_norm_streakSinc_le`,
  `Papers.«arxiv-2309.06426».exp_neg_mul_norm_streakPhi_le`: core oscillatory decay bounds
  (`eq:stimecoshsinh1`, line 568).

## Source correspondence

* Section 3 (`eq:k=0modeFou`–`eq:stimecoshsinh1`, lines 407–570) of
  `CZDZ-Linear3DBoussinesq.tex` (`arXiv:2309.06426`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace Papers.arxiv_2309_06426

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_conj_comp {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (z s)) (starRingEnd ℂ z') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_re_comp {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ (z s).re) z'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_ofReal_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
  refine ((hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul c).congr_deriv ?_
  simp

private lemma hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ ‖z s‖ ^ 2) (2 * (z' * starRingEnd ℂ (z t)).re) t := by
  have hprod := hz.mul (hasDerivAt_conj_comp hz)
  have hre := hasDerivAt_re_comp hprod
  have heq : (fun s : ℝ ↦ (z s * starRingEnd ℂ (z s)).re) = (fun s : ℝ ↦ ‖z s‖ ^ 2) := by
    ext s
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change HasDerivAt (fun s : ℝ ↦ (z s * starRingEnd ℂ (z s)).re) _ t at hre
  rw [heq] at hre
  refine hre.congr_deriv ?_
  have hconj_eq : (z t * starRingEnd ℂ z').re = (z' * starRingEnd ℂ (z t)).re := by
    have : starRingEnd ℂ (z t * starRingEnd ℂ z') = z' * starRingEnd ℂ (z t) := by
      simp [mul_comm]
    rw [← Complex.conj_re, this]
  rw [Complex.add_re, hconj_eq, two_mul]

/-! ### Special case $l = 0$: decoupled 1D heat equations -/

/-- Explicit decoupled 1D heat solution at $(k, l) = (0, 0)$ (Section 3, line 415):
$u^1_{0,0}(t) = e^{-\nu \eta^2 t} u^1_{0,0}(0)$, $u^2_{0,0}(t) = 0$,
$u^3_{0,0}(t) = e^{-\nu \eta^2 t} u^3_{0,0}(0)$,
$\theta_{0,0}(t) = e^{-\kappa \eta^2 t} \theta_{0,0}(0)$. -/
noncomputable def zeroModeHeatSolution (ν κ η : ℝ) (u1_0 u3_0 θ_0 : ℂ) (t : ℝ) :
    ℂ × ℂ × ℂ × ℂ :=
  (Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u1_0,
    0,
    Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u3_0,
    Complex.exp (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * θ_0)

/-- Unfolding lemma for `zeroModeHeatSolution`. -/
theorem zeroModeHeatSolution_def (ν κ η : ℝ) (u1_0 u3_0 θ_0 : ℂ) (t : ℝ) :
    zeroModeHeatSolution ν κ η u1_0 u3_0 θ_0 t =
      (Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u1_0,
        0,
        Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u3_0,
        Complex.exp (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * θ_0) :=
  rfl

/-- `zeroModeHeatSolution` solves `IsZeroFourierSol` at $l = 0$
for any $\beta, \nu, \kappa, \eta$. -/
theorem isZeroFourierSol_zeroModeHeatSolution (β ν κ η : ℝ) (u1_0 u3_0 θ_0 : ℂ) :
    IsZeroFourierSol β ν κ η 0
      (fun t ↦ (zeroModeHeatSolution ν κ η u1_0 u3_0 θ_0 t).1)
      (fun t ↦ (zeroModeHeatSolution ν κ η u1_0 u3_0 θ_0 t).2.1)
      (fun t ↦ (zeroModeHeatSolution ν κ η u1_0 u3_0 θ_0 t).2.2.1)
      (fun t ↦ (zeroModeHeatSolution ν κ η u1_0 u3_0 θ_0 t).2.2.2) := by
  have hyz : yzNormSq η 0 = η ^ 2 := by
    rw [yzNormSq_def]
    ring
  have h1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (s : ℂ)) * u1_0)
        (-(0 : ℂ) - (ν : ℂ) * (yzNormSq η 0 : ℂ) *
          (Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u1_0)) t := by
    intro t
    have hid := hasDerivAt_ofReal_mul (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ)) t
    refine (((Complex.hasDerivAt_exp _).comp t hid).mul_const u1_0).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  have h3 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (s : ℂ)) * u3_0)
        ((β : ℂ) * ((η * ((0 : ℤ) : ℝ) / yzNormSq η 0 : ℝ) : ℂ) *
            (Complex.exp (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * θ_0) -
          (ν : ℂ) * (yzNormSq η 0 : ℂ) *
            (Complex.exp (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * u3_0)) t := by
    intro t
    have hid := hasDerivAt_ofReal_mul (-(ν : ℂ) * ((η ^ 2 : ℝ) : ℂ)) t
    refine (((Complex.hasDerivAt_exp _).comp t hid).mul_const u3_0).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  have h4 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (s : ℂ)) * θ_0)
        ((β : ℂ) * (0 : ℂ) - (κ : ℂ) * (yzNormSq η 0 : ℂ) *
          (Complex.exp (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (t : ℂ)) * θ_0)) t := by
    intro t
    have hid := hasDerivAt_ofReal_mul (-(κ : ℂ) * ((η ^ 2 : ℝ) : ℂ)) t
    refine (((Complex.hasDerivAt_exp _).comp t hid).mul_const θ_0).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  refine ⟨fun t _ ↦ h1 t, fun t _ ↦ ?_, fun t _ ↦ h3 t, fun t _ ↦ h4 t⟩
  dsimp only [zeroModeHeatSolution]
  refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
  push_cast
  ring

/-- Uniqueness for a scalar linear ODE $y'(t) = -c y(t)$ on $t \ge 0$:
$y(t) = e^{-c t} y(0)$ for all $t \ge 0$. -/
theorem eq_exp_neg_mul_of_hasDerivAt {c : ℝ} {y : ℝ → ℂ}
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (-(c : ℂ) * y t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = Complex.exp (-(c : ℂ) * (t : ℂ)) * y 0 := by
  let w : ℝ → ℂ := fun s ↦ Complex.exp ((c : ℂ) * (s : ℂ)) * y s
  have hw_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt w 0 s := by
    intro s hs
    have hid := hasDerivAt_ofReal_mul (c : ℂ) s
    refine (((Complex.hasDerivAt_exp _).comp s hid).fun_mul (hy s hs.1)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hw_re_const : (w t).re = (w 0).re := by
    have hre : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun r ↦ (w r).re) 0 s := fun s hs ↦
      hasDerivAt_re_comp (hw_deriv s hs)
    have hanti : AntitoneOn (fun r ↦ (w r).re) (Set.Icc (0 : ℝ) t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hre s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hre s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hre s (interior_subset hs)).deriv])
    have hmono : MonotoneOn (fun r ↦ (w r).re) (Set.Icc (0 : ℝ) t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hre s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hre s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hre s (interior_subset hs)).deriv])
    exact le_antisymm
      (hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
      (hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
  have hw_im_const : (w t).im = (w 0).im := by
    have him : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun r ↦ (w r).im) 0 s := fun s hs ↦
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hw_deriv s hs)
    have hanti : AntitoneOn (fun r ↦ (w r).im) (Set.Icc (0 : ℝ) t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (him s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (him s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(him s (interior_subset hs)).deriv])
    have hmono : MonotoneOn (fun r ↦ (w r).im) (Set.Icc (0 : ℝ) t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (him s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (him s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(him s (interior_subset hs)).deriv])
    exact le_antisymm
      (hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
      (hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht)
  have hw_const : w t = w 0 := Complex.ext hw_re_const hw_im_const
  have hw0 : w 0 = y 0 := by simp [w]
  calc
    y t = Complex.exp (-(c : ℂ) * (t : ℂ)) * (Complex.exp ((c : ℂ) * (t : ℂ)) * y t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have : -(c : ℂ) * (t : ℂ) + (c : ℂ) * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (-(c : ℂ) * (t : ℂ)) * w t := rfl
    _ = Complex.exp (-(c : ℂ) * (t : ℂ)) * y 0 := by rw [hw_const, hw0]

/-- Uniqueness of the decoupled heat evolution at $l = 0$ when $u^2_{0,0} \equiv 0$. -/
theorem eq_zeroModeHeatSolution_of_u2_zero {β ν κ η : ℝ} {u1 u3 θ : ℝ → ℂ}
    (hsol : IsZeroFourierSol β ν κ η 0 u1 (fun _ ↦ 0) u3 θ) {t : ℝ} (ht : 0 ≤ t) :
    u1 t = (zeroModeHeatSolution ν κ η (u1 0) (u3 0) (θ 0) t).1 ∧
    u3 t = (zeroModeHeatSolution ν κ η (u1 0) (u3 0) (θ 0) t).2.2.1 ∧
    θ t = (zeroModeHeatSolution ν κ η (u1 0) (u3 0) (θ 0) t).2.2.2 := by
  have hyz : yzNormSq η 0 = η ^ 2 := by
    rw [yzNormSq_def]
    ring
  have hu1 : ∀ s : ℝ, 0 ≤ s → HasDerivAt u1 (-((ν * η ^ 2 : ℝ) : ℂ) * u1 s) s := by
    intro s hs
    refine (hsol.1 s hs).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  have hu3 : ∀ s : ℝ, 0 ≤ s → HasDerivAt u3 (-((ν * η ^ 2 : ℝ) : ℂ) * u3 s) s := by
    intro s hs
    refine (hsol.2.2.1 s hs).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  have hθ : ∀ s : ℝ, 0 ≤ s → HasDerivAt θ (-((κ * η ^ 2 : ℝ) : ℂ) * θ s) s := by
    intro s hs
    refine (hsol.2.2.2 s hs).congr_deriv ?_
    rw [hyz]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [zeroModeHeatSolution] using eq_exp_neg_mul_of_hasDerivAt hu1 ht
  · simpa [zeroModeHeatSolution] using eq_exp_neg_mul_of_hasDerivAt hu3 ht
  · simpa [zeroModeHeatSolution] using eq_exp_neg_mul_of_hasDerivAt hθ ht

/-! ### Rescaled streak variables $(f_0, h_0, g_0, \gamma_0)$ for $l \neq 0$
(`eq:SimVarZero`–`eq:SimVarZero2`) -/

/-- Rescaled streak variables (`eq:SimVarZero`–`eq:SimVarZero2`, lines 419–423):
$f_0 = -\frac{|\eta,l|^{3/2}}{|l|^{1/2}} u^1_0$,
$h_0 = \frac{|\eta,l|^{5/2}|l|^{1/2}}{\beta l} u^3_0$,
$g_0 = \frac{|\eta,l|^{3/2}}{|l|^{1/2}} u^2_0$,
$\gamma_0 = |\eta,l|^{1/2}|l|^{1/2} \theta_0$. -/
noncomputable def streakRescaled (β η : ℝ) (l : ℤ) (u1 u2 u3 θ : ℂ) :
    ℂ × ℂ × ℂ × ℂ :=
  let a := yzNorm η l
  let b := |(l : ℝ)|
  (-((a ^ (3 / 2 : ℝ) / b ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1,
    ((a ^ (5 / 2 : ℝ) * b ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) * u3,
    ((a ^ (3 / 2 : ℝ) / b ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2,
    ((a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ)

/-- Unfolding lemma for `streakRescaled`. -/
theorem streakRescaled_def (β η : ℝ) (l : ℤ) (u1 u2 u3 θ : ℂ) :
    streakRescaled β η l u1 u2 u3 θ =
      (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u1,
        ((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) * u3,
        ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2,
        ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ) :=
  rfl

/-- Exact $4 \times 4$ block upper-triangular ODE system satisfied by `streakRescaled` when
$\beta \neq 0$ and $l \neq 0$ (`lines 426–464`):
$\partial_t f_0 = g_0 - \nu|\eta,l|^2 f_0$,
$\partial_t h_0 = \eta \gamma_0 - \nu|\eta,l|^2 h_0$,
$\partial_t g_0 = -\beta\frac{|l|}{|\eta,l|}\gamma_0 - \nu|\eta,l|^2 g_0$,
$\partial_t \gamma_0 = \beta\frac{|l|}{|\eta,l|}g_0 - \kappa|\eta,l|^2 \gamma_0$. -/
theorem hasDerivAt_streakRescaled {β ν κ η : ℝ} (hβ : β ≠ 0) {l : ℤ} (hl : l ≠ 0)
    {u1 u2 u3 θ : ℝ → ℂ} (hsol : IsZeroFourierSol β ν κ η l u1 u2 u3 θ)
    {t : ℝ} (ht : 0 ≤ t) :
    let fhgg := fun s ↦ streakRescaled β η l (u1 s) (u2 s) (u3 s) (θ s)
    HasDerivAt (fun s ↦ (fhgg s).1)
      ((fhgg t).2.2.1 - (ν : ℂ) * (yzNormSq η l : ℂ) * (fhgg t).1) t ∧
    HasDerivAt (fun s ↦ (fhgg s).2.1)
      ((η : ℂ) * (fhgg t).2.2.2 - (ν : ℂ) * (yzNormSq η l : ℂ) * (fhgg t).2.1) t ∧
    HasDerivAt (fun s ↦ (fhgg s).2.2.1)
      (-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * (fhgg t).2.2.2 -
        (ν : ℂ) * (yzNormSq η l : ℂ) * (fhgg t).2.2.1) t ∧
    HasDerivAt (fun s ↦ (fhgg s).2.2.2)
      ((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * (fhgg t).2.2.1 -
        (κ : ℂ) * (yzNormSq η l : ℂ) * (fhgg t).2.2.2) t := by
  have ha : 0 < yzNorm η l := yzNorm_pos_of_ne_zero η hl
  have ha_ne : yzNorm η l ≠ 0 := ne_of_gt ha
  have ha2 : yzNorm η l ^ 2 = yzNormSq η l := yzNorm_sq η l
  have hyz_ne : yzNormSq η l ≠ 0 := ne_of_gt (yzNormSq_pos_of_ne_zero η hl)
  have hl_ne : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hb : 0 < |(l : ℝ)| := abs_pos.mpr hl_ne
  have hb_ne : |(l : ℝ)| ≠ 0 := ne_of_gt hb
  have hb_sq : |(l : ℝ)| ^ 2 = (l : ℝ) ^ 2 := sq_abs (l : ℝ)
  have ha_rpow1 : yzNorm η l ^ (1 / 2 : ℝ) * yzNorm η l ^ (1 / 2 : ℝ) = yzNorm η l := by
    rw [← Real.rpow_add ha]
    norm_num
  have ha_rpow3 : yzNorm η l ^ (3 / 2 : ℝ) = yzNorm η l * yzNorm η l ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have ha_rpow5 : yzNorm η l ^ (5 / 2 : ℝ) = yzNorm η l ^ 2 * yzNorm η l ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add ha]
    norm_cast
  have hb_rpow1 : |(l : ℝ)| ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) = |(l : ℝ)| := by
    rw [← Real.rpow_add hb]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((hsol.1 t ht).const_mul
      (-((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr_deriv ?_
    dsimp only [streakRescaled]
    ring
  · refine ((hsol.2.2.1 t ht).const_mul
      (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ))).congr_deriv
      ?_
    dsimp only [streakRescaled]
    have hcoeff :
        (yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ))) *
            (β * (η * (l : ℝ) / yzNormSq η l)) =
          η * (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) := by
      rw [ha_rpow5, ← ha2]
      field_simp [hβ, hl_ne, ha_ne]
    calc
      ((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
          ((β : ℂ) * ((η * (l : ℝ) / yzNormSq η l : ℝ) : ℂ) * θ t -
            (ν : ℂ) * (yzNormSq η l : ℂ) * u3 t)
        = (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ))) *
              (β * (η * (l : ℝ) / yzNormSq η l)) : ℝ) : ℂ) * θ t -
            (ν : ℂ) * (yzNormSq η l : ℂ) *
              (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                u3 t) := by
          push_cast
          ring
      _ = (η : ℂ) * (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ t) -
            (ν : ℂ) * (yzNormSq η l : ℂ) *
              (((yzNorm η l ^ (5 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) / (β * (l : ℝ)) : ℝ) : ℂ) *
                u3 t) := by
          rw [hcoeff]
          push_cast
          ring
  · refine ((hsol.2.1 t ht).const_mul
      (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr_deriv ?_
    dsimp only [streakRescaled]
    have hcoeff :
        (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
            (β * ((l : ℝ) ^ 2 / yzNormSq η l)) =
          β * (|(l : ℝ)| / yzNorm η l) * (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) := by
      conv_lhs => rw [ha_rpow3]
      rw [← ha2, ← hb_sq]
      field_simp [ha_ne, hb_ne]
      rw [sq]
      exact hb_rpow1.symm
    calc
      ((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (-(β : ℂ) * (((l : ℝ) ^ 2 / yzNormSq η l : ℝ) : ℂ) * θ t -
            (ν : ℂ) * (yzNormSq η l : ℂ) * u2 t)
        = -(((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) *
              (β * ((l : ℝ) ^ 2 / yzNormSq η l)) : ℝ) : ℂ) * θ t -
            (ν : ℂ) * (yzNormSq η l : ℂ) *
              (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 t) := by
          push_cast
          ring
      _ = -(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) *
            (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ t) -
          (ν : ℂ) * (yzNormSq η l : ℂ) *
            (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 t) := by
          rw [hcoeff]
          push_cast
          ring
  · refine ((hsol.2.2.2 t ht).const_mul
      (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr_deriv ?_
    dsimp only [streakRescaled]
    have hcoeff :
        (yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * β =
          β * (|(l : ℝ)| / yzNorm η l) *
            (yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ)) := by
      rw [ha_rpow3]
      field_simp [ha_ne, hb_ne]
      rw [sq]
      exact hb_rpow1
    calc
      ((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((β : ℂ) * u2 t - (κ : ℂ) * (yzNormSq η l : ℂ) * θ t)
        = (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ)) * β : ℝ) : ℂ) * u2 t -
            (κ : ℂ) * (yzNormSq η l : ℂ) *
              (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ t) := by
          push_cast
          ring
      _ = (β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) *
            (((yzNorm η l ^ (3 / 2 : ℝ) / |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * u2 t) -
          (κ : ℂ) * (yzNormSq η l : ℂ) *
            (((yzNorm η l ^ (1 / 2 : ℝ) * |(l : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ t) := by
          rw [hcoeff]
          push_cast
          ring

/-! ### Branch-free entire hyperbolic propagator and explicit matrix exponential
(`eq:abc`–`eq:solutionZero`) -/

/-- Signed viscous-diffusive anisotropy parameter
$\mathfrak{d} := \frac{(\nu - \kappa)|\eta, l|^2}{2}$. -/
noncomputable def streakParamD (ν κ η : ℝ) (l : ℤ) : ℝ :=
  ((ν - κ) * yzNormSq η l) / 2

/-- Modulus $\mathfrak{a} := |\mathfrak{d}| = \frac{|\nu - \kappa||\eta, l|^2}{2}$ (`eq:abc`). -/
noncomputable def streakParamA (ν κ η : ℝ) (l : ℤ) : ℝ :=
  |streakParamD ν κ η l|

/-- Stratification coupling frequency $\mathfrak{b} := \frac{\beta |l|}{|\eta, l|}$ (`eq:abc`). -/
noncomputable def streakParamB (β η : ℝ) (l : ℤ) : ℝ :=
  β * |(l : ℝ)| / yzNorm η l

/-- Unfolding lemma for `streakParamB`. -/
theorem streakParamB_def (β η : ℝ) (l : ℤ) :
    streakParamB β η l = β * |(l : ℝ)| / yzNorm η l :=
  rfl

/-- Discriminant $\mathfrak{c}^2 := \mathfrak{d}^2 - \mathfrak{b}^2 =
\mathfrak{a}^2 - \mathfrak{b}^2$. -/
noncomputable def streakDiscSq (β ν κ η : ℝ) (l : ℤ) : ℝ :=
  streakParamD ν κ η l ^ 2 - streakParamB β η l ^ 2

/-- Complex frequency $\mathfrak{c} \in \mathbb{C}$ satisfying
$\mathfrak{c}^2 = \mathfrak{a}^2 - \mathfrak{b}^2$ (`eq:abc`). -/
noncomputable def streakDiscC (β ν κ η : ℝ) (l : ℤ) : ℂ :=
  if 0 ≤ streakDiscSq β ν κ η l then
    (Real.sqrt (streakDiscSq β ν κ η l) : ℂ)
  else
    (Real.sqrt (-streakDiscSq β ν κ η l) : ℂ) * Complex.I

/-- $\mathfrak{c}^2 = \mathfrak{d}^2 - \mathfrak{b}^2$ in $\mathbb{C}$. -/
theorem streakDiscC_sq (β ν κ η : ℝ) (l : ℤ) :
    streakDiscC β ν κ η l ^ 2 = (streakDiscSq β ν κ η l : ℂ) := by
  unfold streakDiscC
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith), Complex.ofReal_neg, neg_neg]

/-- Entire propagator cosine $\cosh(\mathfrak{c} t)$. -/
noncomputable def streakCos (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  Complex.cosh (streakDiscC β ν κ η l * (t : ℂ))

/-- Entire propagator sine cardinal
$t\,\mathrm{sinhc}(\mathfrak{c} t) = \frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$
(continuously extended by $t$ at $\mathfrak{c} = 0$). -/
noncomputable def streakSinc (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  if streakDiscC β ν κ η l = 0 then (t : ℂ)
  else Complex.sinh (streakDiscC β ν κ η l * (t : ℂ)) / streakDiscC β ν κ η l

/-- Propagator combination $\phi_-(\mathfrak{c} t) =
\cosh(\mathfrak{c} t) - \frac{\nu-\kappa}{2}|\eta,l|^2 \frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$
(`line 538`). -/
noncomputable def streakPhiMinus (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  streakCos β ν κ η l t - (streakParamD ν κ η l : ℂ) * streakSinc β ν κ η l t

/-- Propagator combination $\phi_+(\mathfrak{c} t) =
\cosh(\mathfrak{c} t) + \frac{\nu-\kappa}{2}|\eta,l|^2 \frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$
(`line 538`). -/
noncomputable def streakPhiPlus (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  streakCos β ν κ η l t + (streakParamD ν κ η l : ℂ) * streakSinc β ν κ η l t

@[simp]
theorem streakCos_zero (β ν κ η : ℝ) (l : ℤ) : streakCos β ν κ η l 0 = 1 := by
  simp [streakCos]

@[simp]
theorem streakSinc_zero (β ν κ η : ℝ) (l : ℤ) : streakSinc β ν κ η l 0 = 0 := by
  unfold streakSinc
  split_ifs <;> simp

@[simp]
theorem streakPhiMinus_zero (β ν κ η : ℝ) (l : ℤ) : streakPhiMinus β ν κ η l 0 = 1 := by
  simp [streakPhiMinus]

@[simp]
theorem streakPhiPlus_zero (β ν κ η : ℝ) (l : ℤ) : streakPhiPlus β ν κ η l 0 = 1 := by
  simp [streakPhiPlus]

/-- Time derivative
$\partial_t \cosh(\mathfrak{c} t) = \mathfrak{c}^2 \frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$,
valid unconditionally including at $\mathfrak{c} = 0$. -/
theorem hasDerivAt_streakCos (β ν κ η : ℝ) (l : ℤ) (t : ℝ) :
    HasDerivAt (streakCos β ν κ η l)
      ((streakDiscSq β ν κ η l : ℂ) * streakSinc β ν κ η l t) t := by
  have hid := hasDerivAt_ofReal_mul (streakDiscC β ν κ η l) t
  have hcosh := (Complex.hasDerivAt_cosh _).comp t hid
  refine hcosh.congr_deriv ?_
  rw [← streakDiscC_sq]
  unfold streakSinc
  split_ifs with hc
  · simp [hc]
  · field_simp [hc]

/-- Time derivative
$\partial_t \left(\frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}\right) = \cosh(\mathfrak{c} t)$,
valid unconditionally including at $\mathfrak{c} = 0$. -/
theorem hasDerivAt_streakSinc (β ν κ η : ℝ) (l : ℤ) (t : ℝ) :
    HasDerivAt (streakSinc β ν κ η l) (streakCos β ν κ η l t) t := by
  unfold streakSinc
  split_ifs with hc
  · have hcos1 : streakCos β ν κ η l t = 1 := by simp [streakCos, hc]
    rw [hcos1]
    exact hasDerivAt_ofReal_comp (hasDerivAt_id t)
  · have hid := hasDerivAt_ofReal_mul (streakDiscC β ν κ η l) t
    have hsinh := ((Complex.hasDerivAt_sinh _).comp t hid).div_const (streakDiscC β ν κ η l)
    refine hsinh.congr_deriv ?_
    dsimp only [streakCos]
    field_simp [hc]

/-- Uniform propagator bound (`eq:stimecoshsinh1`, line 568):
$e^{-\mathfrak{a} t} \|\cosh(\mathfrak{c} t)\| \le 1$ for all $t \ge 0$. -/
theorem exp_neg_mul_norm_streakCos_le (β ν κ η : ℝ) (l : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-streakParamA ν κ η l * t) * ‖streakCos β ν κ η l t‖ ≤ 1 := by
  have ha : 0 ≤ streakParamA ν κ η l := abs_nonneg _
  have hexp_le_one : Real.exp (-streakParamA ν κ η l * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold streakCos streakDiscC
  split_ifs with hdisc
  · set cr : ℝ := Real.sqrt (streakDiscSq β ν κ η l)
    have hcr_nonneg : 0 ≤ cr := Real.sqrt_nonneg _
    have hcr_le_a : cr ≤ streakParamA ν κ η l := by
      have hsq : cr ^ 2 ≤ streakParamA ν κ η l ^ 2 := by
        rw [Real.sq_sqrt hdisc]
        unfold streakDiscSq streakParamA
        rw [sq_abs]
        linarith [sq_nonneg (streakParamB β η l)]
      nlinarith
    have hcos_real : Complex.cosh ((cr : ℂ) * (t : ℂ)) = (Real.cosh (cr * t) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_cosh]
    rw [hcos_real, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hcosh_le : Real.cosh (cr * t) ≤ Real.exp (streakParamA ν κ η l * t) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (cr * t) ≤ Real.exp (streakParamA ν κ η l * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcr_le_a ht)
      have h2 : Real.exp (-(cr * t)) ≤ Real.exp (streakParamA ν κ η l * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    calc
      Real.exp (-streakParamA ν κ η l * t) * Real.cosh (cr * t)
        ≤ Real.exp (-streakParamA ν κ η l * t) * Real.exp (streakParamA ν κ η l * t) := by gcongr
      _ = 1 := by
          rw [← Real.exp_add]
          have : -streakParamA ν κ η l * t + streakParamA ν κ η l * t = 0 := by ring
          rw [this, Real.exp_zero]
  · set ω : ℝ := Real.sqrt (-streakDiscSq β ν κ η l)
    have hcos_trig : Complex.cosh ((ω : ℂ) * Complex.I * (t : ℂ)) = (Real.cos (ω * t) : ℂ) := by
      have harg : (ω : ℂ) * Complex.I * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.cosh_mul_I, Complex.ofReal_cos]
    rw [hcos_trig, Complex.norm_real, Real.norm_eq_abs]
    calc
      Real.exp (-streakParamA ν κ η l * t) * |Real.cos (ω * t)|
        ≤ 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = 1 := one_mul 1

/-- Uniform propagator bound (`eq:stimecoshsinh1`, line 568):
$e^{-\mathfrak{a} t} \left\|\frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}\right\| \le
\frac{2}{\max\{\mathfrak{a}, \mathfrak{b}\}}$ for $\beta > 0, l \neq 0, t \ge 0$. -/
theorem exp_neg_mul_norm_streakSinc_le {β : ℝ} (hβ : 0 < β) (ν κ η : ℝ) {l : ℤ} (hl : l ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖ ≤
      2 / max (streakParamA ν κ η l) (streakParamB β η l) := by
  have ha : 0 ≤ streakParamA ν κ η l := abs_nonneg _
  have hb : 0 < streakParamB β η l := by
    unfold streakParamB
    have hl_abs : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
    have hyz : 0 < yzNorm η l := yzNorm_pos_of_ne_zero η hl
    positivity
  have hmax : 0 < max (streakParamA ν κ η l) (streakParamB β η l) := lt_max_of_lt_right hb
  have hexp_le_one : Real.exp (-streakParamA ν κ η l * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  unfold streakSinc streakDiscC
  split_ifs with hdisc hc1 hc2
  · -- Case 1: $\mathfrak{c} = 0$, so $\mathfrak{a} = \mathfrak{b} > 0$
    have ha_eq_b : streakParamA ν κ η l = streakParamB β η l := by
      have hsq : streakParamA ν κ η l ^ 2 = streakParamB β η l ^ 2 := by
        have h0 : streakDiscSq β ν κ η l = 0 := by
          have : (Real.sqrt (streakDiscSq β ν κ η l) : ℂ) = 0 := hc1
          have hs0 : Real.sqrt (streakDiscSq β ν κ η l) = 0 := Complex.ofReal_eq_zero.mp this
          nlinarith [Real.sq_sqrt hdisc]
        unfold streakDiscSq streakParamA at *
        rw [sq_abs]
        linarith
      nlinarith
    have ha_pos : 0 < streakParamA ν κ η l := by linarith
    have hmax_eq : max (streakParamA ν κ η l) (streakParamB β η l) = streakParamA ν κ η l := by
      rw [ha_eq_b, max_self]
    rw [Complex.norm_real, Real.norm_of_nonneg ht, hmax_eq]
    have hlin : streakParamA ν κ η l * t ≤ Real.exp (streakParamA ν κ η l * t) := by
      linarith [Real.add_one_le_exp (streakParamA ν κ η l * t)]
    have ht_le : t ≤ Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l := by
      rw [le_div_iff₀ ha_pos]
      linarith
    calc
      Real.exp (-streakParamA ν κ η l * t) * t
        ≤ Real.exp (-streakParamA ν κ η l * t) *
            (Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l) := by gcongr
      _ = (Real.exp (-streakParamA ν κ η l * t) * Real.exp (streakParamA ν κ η l * t)) /
            streakParamA ν κ η l := by ring
      _ = 1 / streakParamA ν κ η l := by
          rw [← Real.exp_add]
          have : -streakParamA ν κ η l * t + streakParamA ν κ η l * t = 0 := by ring
          rw [this, Real.exp_zero]
      _ ≤ 2 / streakParamA ν κ η l := by gcongr; norm_num
  · -- Case 2: $\mathfrak{c} = \sqrt{\mathfrak{a}^2 - \mathfrak{b}^2} > 0$,
    -- so $\mathfrak{a} > \mathfrak{b}$
    set cr : ℝ := Real.sqrt (streakDiscSq β ν κ η l)
    have hcr_ne : cr ≠ 0 := fun h0 ↦ hc1 (by simp [cr, h0])
    have hcr_pos : 0 < cr := lt_of_le_of_ne (Real.sqrt_nonneg _) hcr_ne.symm
    have hdisc_pos : 0 < streakDiscSq β ν κ η l := by
      have : 0 < cr ^ 2 := sq_pos_of_pos hcr_pos
      linarith [Real.sq_sqrt hdisc]
    have hsq_lt : cr ^ 2 < streakParamA ν κ η l ^ 2 := by
      rw [Real.sq_sqrt hdisc]
      unfold streakDiscSq streakParamA
      rw [sq_abs]
      nlinarith [sq_pos_of_pos hb]
    have hcr_lt_a : cr < streakParamA ν κ η l := by nlinarith
    have ha_gt_b : streakParamB β η l < streakParamA ν κ η l := by
      have hsq_b : streakParamB β η l ^ 2 < streakParamA ν κ η l ^ 2 := by
        unfold streakDiscSq streakParamA at *
        rw [sq_abs]
        linarith
      nlinarith
    have ha_pos : 0 < streakParamA ν κ η l := lt_trans hb ha_gt_b
    have hmax_eq : max (streakParamA ν κ η l) (streakParamB β η l) = streakParamA ν κ η l :=
      max_eq_left ha_gt_b.le
    have hsinh_real :
        Complex.sinh ((cr : ℂ) * (t : ℂ)) / (cr : ℂ) =
          ((Real.sinh (cr * t) / cr : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_div]
      congr 1
      exact (Complex.ofReal_sinh (cr * t)).symm
    rw [hsinh_real, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg hcr_pos.le ht)) hcr_pos.le), hmax_eq]
    have hmono : MonotoneOn
        (fun s : ℝ ↦ Real.exp (streakParamA ν κ η l * s) / streakParamA ν κ η l -
          Real.sinh (cr * s) / cr)
        (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ ((((hasDerivAt_id s).const_mul (streakParamA ν κ η l)).exp.div_const _).sub
          (((hasDerivAt_id s).const_mul cr).sinh.div_const _)).continuousAt.continuousWithinAt)
        (fun s _ ↦ ((((hasDerivAt_id s).const_mul (streakParamA ν κ η l)).exp.div_const _).sub
          (((hasDerivAt_id s).const_mul cr).sinh.div_const _)).differentiableAt
          |>.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Ici] at hs
      have hd : HasDerivAt
          (fun τ : ℝ ↦ Real.exp (streakParamA ν κ η l * τ) / streakParamA ν κ η l -
            Real.sinh (cr * τ) / cr)
          (Real.exp (streakParamA ν κ η l * s) - Real.cosh (cr * s)) s := by
        have h1 := (((hasDerivAt_id s).const_mul (streakParamA ν κ η l)).exp.div_const
          (streakParamA ν κ η l))
        have h2 := (((hasDerivAt_id s).const_mul cr).sinh.div_const cr)
        refine (h1.sub h2).congr_deriv ?_
        field_simp [ne_of_gt ha_pos, hcr_ne]
        simp only [id_eq, mul_comm s cr]
      rw [hd.deriv]
      have h1 : Real.cosh (cr * s) ≤ Real.exp (cr * s) := by
        rw [Real.cosh_eq]
        have hcs : 0 ≤ cr * s := mul_nonneg hcr_pos.le hs.le
        have : Real.exp (-(cr * s)) ≤ Real.exp (cr * s) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have h2 : Real.exp (cr * s) ≤ Real.exp (streakParamA ν κ η l * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcr_lt_a.le hs.le)
      linarith
    have hval := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [mul_zero, Real.exp_zero, Real.sinh_zero, zero_div, sub_zero, one_div] at hval
    have hsinh_le : Real.sinh (cr * t) / cr ≤
        Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l := by
      rw [← one_div] at hval
      linarith [one_div_nonneg.mpr ha_pos.le]
    calc
      Real.exp (-streakParamA ν κ η l * t) * (Real.sinh (cr * t) / cr)
        ≤ Real.exp (-streakParamA ν κ η l * t) *
            (Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l) := by gcongr
      _ = (Real.exp (-streakParamA ν κ η l * t) * Real.exp (streakParamA ν κ η l * t)) /
            streakParamA ν κ η l := by ring
      _ = 1 / streakParamA ν κ η l := by
          rw [← Real.exp_add]
          have : -streakParamA ν κ η l * t + streakParamA ν κ η l * t = 0 := by ring
          rw [this, Real.exp_zero]
      _ ≤ 2 / streakParamA ν κ η l := by gcongr; norm_num
  · -- Impossible subcase: $\mathfrak{c} = i\omega = 0$ with $\omega > 0$
    have hdisc_neg : streakDiscSq β ν κ η l < 0 := lt_of_not_ge hdisc
    have hω_pos : 0 < Real.sqrt (-streakDiscSq β ν κ η l) := Real.sqrt_pos.mpr (by linarith)
    exfalso
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hω_pos)) Complex.I_ne_zero hc2
  · -- Case 3: $\mathfrak{c} = i \omega$ with $\omega = \sqrt{\mathfrak{b}^2 - \mathfrak{a}^2} > 0$,
    -- so $\mathfrak{a} < \mathfrak{b}$
    have hdisc_neg : streakDiscSq β ν κ η l < 0 := lt_of_not_ge hdisc
    set ω : ℝ := Real.sqrt (-streakDiscSq β ν κ η l)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    have ha_lt_b : streakParamA ν κ η l < streakParamB β η l := by
      have hsq : streakParamA ν κ η l ^ 2 < streakParamB β η l ^ 2 := by
        unfold streakDiscSq streakParamA at *
        rw [sq_abs]
        linarith
      nlinarith
    have hmax_eq : max (streakParamA ν κ η l) (streakParamB β η l) = streakParamB β η l :=
      max_eq_right ha_lt_b.le
    have hsinh_trig :
        Complex.sinh ((ω : ℂ) * Complex.I * (t : ℂ)) / ((ω : ℂ) * Complex.I) =
          ((Real.sin (ω * t) / ω : ℝ) : ℂ) := by
      have harg : (ω : ℂ) * Complex.I * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
      have hIc : Complex.I ≠ 0 := Complex.I_ne_zero
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
      push_cast
      field_simp [hIc, hωc]
    rw [hsinh_trig, Complex.norm_real, Real.norm_eq_abs, hmax_eq, abs_div, abs_of_pos hω_pos]
    by_cases ha_half : streakParamA ν κ η l ≤ streakParamB β η l / 2
    · have hω_ge : streakParamB β η l / 2 ≤ ω := by
        have hd_sq : streakParamD ν κ η l ^ 2 ≤ (streakParamB β η l / 2) ^ 2 := by
          unfold streakParamA at ha_half
          have h1 : |streakParamD ν κ η l| ^ 2 ≤ (streakParamB β η l / 2) ^ 2 := by
            nlinarith [abs_nonneg (streakParamD ν κ η l)]
          rwa [sq_abs] at h1
        have hsq : (streakParamB β η l / 2) ^ 2 ≤ ω ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          unfold streakDiscSq
          nlinarith [sq_nonneg (streakParamB β η l)]
        nlinarith
      have hsin_le : |Real.sin (ω * t)| / ω ≤ 2 / streakParamB β η l := by
        calc
          |Real.sin (ω * t)| / ω ≤ 1 / ω := by gcongr; exact Real.abs_sin_le_one _
          _ ≤ 1 / (streakParamB β η l / 2) := by gcongr
          _ = 2 / streakParamB β η l := by field_simp [ne_of_gt hb]
      calc
        Real.exp (-streakParamA ν κ η l * t) * (|Real.sin (ω * t)| / ω)
          ≤ 1 * (2 / streakParamB β η l) := by gcongr
        _ = 2 / streakParamB β η l := one_mul _
    · have ha_gt : streakParamB β η l / 2 < streakParamA ν κ η l := lt_of_not_ge ha_half
      have ha_pos : 0 < streakParamA ν κ η l := by linarith
      have hsin_le_t : |Real.sin (ω * t)| / ω ≤ t := by
        have hωt : 0 ≤ ω * t := mul_nonneg hω_pos.le ht
        have hupper : Real.sin (ω * t) ≤ ω * t := by
          have hanti : AntitoneOn (fun x : ℝ ↦ Real.sin x - x) (Set.Ici (0 : ℝ)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
              (fun x _ ↦
                ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt)
              (fun x _ ↦ ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).differentiableAt
                |>.differentiableWithinAt)
              (fun x _ ↦ ?_)
            have hd : HasDerivAt (fun r : ℝ ↦ Real.sin r - r) (Real.cos x - 1) x :=
              (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
            rw [hd.deriv]
            linarith [Real.cos_le_one x]
          have hv := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hωt) hωt
          simp only [Real.sin_zero, sub_zero] at hv
          linarith
        have hlower : -(ω * t) ≤ Real.sin (ω * t) := by
          have hanti : AntitoneOn (fun x : ℝ ↦ -x - Real.sin x) (Set.Ici (0 : ℝ)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
              (fun x _ ↦ ((hasDerivAt_id x).neg.sub
                (Real.hasDerivAt_sin x)).continuousAt.continuousWithinAt)
              (fun x _ ↦ ((hasDerivAt_id x).neg.sub
                (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt)
              (fun x _ ↦ ?_)
            have hd : HasDerivAt (fun r : ℝ ↦ -r - Real.sin r) (-1 - Real.cos x) x :=
              (hasDerivAt_id x).neg.sub (Real.hasDerivAt_sin x)
            rw [hd.deriv]
            linarith [Real.neg_one_le_cos x]
          have hv := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hωt) hωt
          simp only [neg_zero, Real.sin_zero, sub_zero] at hv
          linarith
        have h1 : |Real.sin (ω * t)| ≤ ω * t := abs_le.mpr ⟨hlower, hupper⟩
        rw [div_le_iff₀ hω_pos]
        linarith
      have hlin : streakParamA ν κ η l * t ≤ Real.exp (streakParamA ν κ η l * t) := by
        linarith [Real.add_one_le_exp (streakParamA ν κ η l * t)]
      have ht_le : t ≤ Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l := by
        rw [le_div_iff₀ ha_pos]
        linarith
      calc
        Real.exp (-streakParamA ν κ η l * t) * (|Real.sin (ω * t)| / ω)
          ≤ Real.exp (-streakParamA ν κ η l * t) * t := by gcongr
        _ ≤ Real.exp (-streakParamA ν κ η l * t) *
              (Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l) := by gcongr
        _ = 1 / streakParamA ν κ η l := by
            have : Real.exp (-streakParamA ν κ η l * t) *
                (Real.exp (streakParamA ν κ η l * t) / streakParamA ν κ η l) =
                (Real.exp (-streakParamA ν κ η l * t) * Real.exp (streakParamA ν κ η l * t)) /
                  streakParamA ν κ η l := by ring
            rw [this, ← Real.exp_add]
            have h0 : -streakParamA ν κ η l * t + streakParamA ν κ η l * t = 0 := by ring
            rw [h0, Real.exp_zero]
        _ ≤ 2 / streakParamB β η l := by
            rw [div_le_div_iff₀ ha_pos hb]
            linarith

/-! ### Explicit entries $\mathfrak{m}_{11}, \mathfrak{m}_{12}, \mathfrak{m}_{22}$ and exact
streak solution (`eq:solutionZero`, lines 524–585) -/

/-- Explicit upper-right block entry $\mathfrak{m}_{11}(t)$ of
$(N - M)^{-1}(e^{Nt} - e^{Mt})$ (`eq:solutionZero`, line 531):
$\mathfrak{m}_{11}(t) = \frac{\nu - \kappa}{\mathfrak{b}^2}|\eta, l|^2
\left(e^{-\frac{\nu+\kappa}{2}|\eta,l|^2 t}\phi_-(\mathfrak{c} t) - e^{-\nu |\eta,l|^2 t}\right) +
e^{-\frac{\nu+\kappa}{2}|\eta,l|^2 t}\frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$. -/
noncomputable def streakM11 (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  (((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ) *
    (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
        streakPhiMinus β ν κ η l t -
      Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) +
  Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
    streakSinc β ν κ η l t

/-- Explicit upper-right block entry $\mathfrak{m}_{12}(t)$ (`eq:solutionZero`, line 533):
$\mathfrak{m}_{12}(t) = \frac{1}{\mathfrak{b}}
\left(e^{-\frac{\nu+\kappa}{2}|\eta,l|^2 t}\phi_-(\mathfrak{c} t) -
e^{-\nu |\eta,l|^2 t}\right)$. -/
noncomputable def streakM12 (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  ((1 / streakParamB β η l : ℝ) : ℂ) *
    (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
        streakPhiMinus β ν κ η l t -
      Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)))

/-- Explicit upper-right block entry $\mathfrak{m}_{22}(t)$ (`eq:solutionZero`, line 534):
$\mathfrak{m}_{22}(t) =
e^{-\frac{\nu+\kappa}{2}|\eta,l|^2 t}\frac{\sinh(\mathfrak{c} t)}{\mathfrak{c}}$. -/
noncomputable def streakM22 (β ν κ η : ℝ) (l : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
    streakSinc β ν κ η l t

/-- Unfolding lemma for `streakM11`. -/
theorem streakM11_def (β ν κ η : ℝ) (l : ℤ) (t : ℝ) :
    streakM11 β ν κ η l t =
      (((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ) *
        (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiMinus β ν κ η l t -
          Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) +
      Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
        streakSinc β ν κ η l t :=
  rfl

/-- Unfolding lemma for `streakM12`. -/
theorem streakM12_def (β ν κ η : ℝ) (l : ℤ) (t : ℝ) :
    streakM12 β ν κ η l t =
      ((1 / streakParamB β η l : ℝ) : ℂ) *
        (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiMinus β ν κ η l t -
          Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) :=
  rfl

/-- Unfolding lemma for `streakM22`. -/
theorem streakM22_def (β ν κ η : ℝ) (l : ℤ) (t : ℝ) :
    streakM22 β ν κ η l t =
      Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
        streakSinc β ν κ η l t :=
  rfl

@[simp]
theorem streakM11_zero (β ν κ η : ℝ) (l : ℤ) : streakM11 β ν κ η l 0 = 0 := by
  simp [streakM11]

@[simp]
theorem streakM12_zero (β ν κ η : ℝ) (l : ℤ) : streakM12 β ν κ η l 0 = 0 := by
  simp [streakM12]

@[simp]
theorem streakM22_zero (β ν κ η : ℝ) (l : ℤ) : streakM22 β ν κ η l 0 = 0 := by
  simp [streakM22]

/-- Explicit time-evolution of the rescaled streak variables $(f_0, h_0, g_0, \gamma_0)$
(`lines 580–585`). -/
noncomputable def streakRescaledSolution (β ν κ η : ℝ) (l : ℤ)
    (f0 h0 g0 γ0 : ℂ) (t : ℝ) : ℂ × ℂ × ℂ × ℂ :=
  let eν := Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))
  let em := Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))
  let b := (streakParamB β η l : ℂ)
  (eν * f0 + streakM11 β ν κ η l t * g0 + streakM12 β ν κ η l t * γ0,
    eν * h0 - (η : ℂ) * streakM12 β ν κ η l t * g0 + (η : ℂ) * streakM22 β ν κ η l t * γ0,
    em * streakPhiMinus β ν κ η l t * g0 - em * b * streakSinc β ν κ η l t * γ0,
    em * b * streakSinc β ν κ η l t * g0 + em * streakPhiPlus β ν κ η l t * γ0)

/-- Unfolding lemma for `streakRescaledSolution`. -/
theorem streakRescaledSolution_def (β ν κ η : ℝ) (l : ℤ)
    (f0 h0 g0 γ0 : ℂ) (t : ℝ) :
    streakRescaledSolution β ν κ η l f0 h0 g0 γ0 t =
      (Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) * f0 +
          streakM11 β ν κ η l t * g0 + streakM12 β ν κ η l t * γ0,
        Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) * h0 -
          (η : ℂ) * streakM12 β ν κ η l t * g0 + (η : ℂ) * streakM22 β ν κ η l t * γ0,
        Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiMinus β ν κ η l t * g0 -
          Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            (streakParamB β η l : ℂ) * streakSinc β ν κ η l t * γ0,
        Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            (streakParamB β η l : ℂ) * streakSinc β ν κ η l t * g0 +
          Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
            streakPhiPlus β ν κ η l t * γ0) :=
  rfl

@[simp]
theorem streakRescaledSolution_zero (β ν κ η : ℝ) (l : ℤ) (f0 h0 g0 γ0 : ℂ) :
    streakRescaledSolution β ν κ η l f0 h0 g0 γ0 0 = (f0, h0, g0, γ0) := by
  simp [streakRescaledSolution]

/-- `streakRescaledSolution` solves the $4 \times 4$ rescaled streak ODE system (`lines 426–464`)
for all $t \in \mathbb{R}$, $\beta \neq 0$, and $l \neq 0$. -/
theorem hasDerivAt_streakRescaledSolution {β ν κ η : ℝ} (hβ : β ≠ 0) {l : ℤ} (hl : l ≠ 0)
    (f0 h0 g0 γ0 : ℂ) (t : ℝ) :
    let sol := streakRescaledSolution β ν κ η l f0 h0 g0 γ0
    HasDerivAt (fun s ↦ (sol s).1)
      ((sol t).2.2.1 - (ν : ℂ) * (yzNormSq η l : ℂ) * (sol t).1) t ∧
    HasDerivAt (fun s ↦ (sol s).2.1)
      ((η : ℂ) * (sol t).2.2.2 - (ν : ℂ) * (yzNormSq η l : ℂ) * (sol t).2.1) t ∧
    HasDerivAt (fun s ↦ (sol s).2.2.1)
      (-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * (sol t).2.2.2 -
        (ν : ℂ) * (yzNormSq η l : ℂ) * (sol t).2.2.1) t ∧
    HasDerivAt (fun s ↦ (sol s).2.2.2)
      ((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * (sol t).2.2.1 -
        (κ : ℂ) * (yzNormSq η l : ℂ) * (sol t).2.2.2) t := by
  have ha_ne : yzNorm η l ≠ 0 := ne_of_gt (yzNorm_pos_of_ne_zero η hl)
  have hl_ne : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hb_ne : streakParamB β η l ≠ 0 := by
    unfold streakParamB
    exact div_ne_zero (mul_ne_zero hβ (abs_ne_zero.mpr hl_ne)) ha_ne
  have hbc_ne : (streakParamB β η l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  have heν : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (s : ℂ)))
      (-((ν * yzNormSq η l : ℝ) : ℂ) *
        Complex.exp (-((ν * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) t := by
    have hid := hasDerivAt_ofReal_mul (-((ν * yzNormSq η l : ℝ) : ℂ)) t
    refine ((Complex.hasDerivAt_exp _).comp t hid).congr_deriv ?_
    ring
  have hem : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (s : ℂ)))
      (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) *
        Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ))) t := by
    have hid := hasDerivAt_ofReal_mul (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ)) t
    refine ((Complex.hasDerivAt_exp _).comp t hid).congr_deriv ?_
    ring
  have hcos := hasDerivAt_streakCos β ν κ η l t
  have hsin := hasDerivAt_streakSinc β ν κ η l t
  have hφm : HasDerivAt (streakPhiMinus β ν κ η l)
      ((streakDiscSq β ν κ η l : ℂ) * streakSinc β ν κ η l t -
        (streakParamD ν κ η l : ℂ) * streakCos β ν κ η l t) t :=
    hcos.sub (hsin.const_mul _)
  have hφp : HasDerivAt (streakPhiPlus β ν κ η l)
      ((streakDiscSq β ν κ η l : ℂ) * streakSinc β ν κ η l t +
        (streakParamD ν κ η l : ℂ) * streakCos β ν κ η l t) t :=
    hcos.add (hsin.const_mul _)
  have hm11 : HasDerivAt (streakM11 β ν κ η l)
      (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
          streakPhiMinus β ν κ η l t -
        (ν : ℂ) * (yzNormSq η l : ℂ) * streakM11 β ν κ η l t) t := by
    have hd := (((hem.fun_mul hφm).fun_sub heν).const_mul
      (((ν - κ) / streakParamB β η l ^ 2 * yzNormSq η l : ℝ) : ℂ)).fun_add (hem.fun_mul hsin)
    refine hd.congr_deriv ?_
    dsimp only [streakM11, streakPhiMinus, streakDiscSq, streakParamD]
    push_cast
    field_simp [hbc_ne]
    ring
  have hm12 : HasDerivAt (streakM12 β ν κ η l)
      (-Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
          (streakParamB β η l : ℂ) * streakSinc β ν κ η l t -
        (ν : ℂ) * (yzNormSq η l : ℂ) * streakM12 β ν κ η l t) t := by
    have hd := ((hem.fun_mul hφm).fun_sub heν).const_mul ((1 / streakParamB β η l : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    dsimp only [streakM12, streakPhiMinus, streakDiscSq, streakParamD]
    push_cast
    field_simp [hbc_ne]
    ring
  have hm22 : HasDerivAt (streakM22 β ν κ η l)
      (Complex.exp (-(((ν + κ) / 2 * yzNormSq η l : ℝ) : ℂ) * (t : ℂ)) *
          streakPhiPlus β ν κ η l t -
        (ν : ℂ) * (yzNormSq η l : ℂ) * streakM22 β ν κ η l t) t := by
    have hd := hem.fun_mul hsin
    refine hd.congr_deriv ?_
    dsimp only [streakM22, streakPhiPlus, streakParamD]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [streakRescaledSolution]
    refine (((heν.mul_const f0).fun_add (hm11.mul_const g0)).fun_add
      (hm12.mul_const γ0)).congr_deriv ?_
    push_cast
    ring
  · dsimp only [streakRescaledSolution]
    refine (((heν.mul_const h0).fun_sub ((hm12.const_mul (η : ℂ)).mul_const g0)).fun_add
      ((hm22.const_mul (η : ℂ)).mul_const γ0)).congr_deriv ?_
    push_cast
    ring
  · dsimp only [streakRescaledSolution]
    refine (((hem.fun_mul hφm).mul_const g0).fun_sub
      (((hem.mul_const (streakParamB β η l : ℂ)).fun_mul hsin).mul_const γ0)).congr_deriv ?_
    dsimp only [streakPhiMinus, streakPhiPlus, streakDiscSq, streakParamD, streakParamB]
    push_cast
    ring
  · dsimp only [streakRescaledSolution]
    refine ((((hem.mul_const (streakParamB β η l : ℂ)).fun_mul hsin).mul_const g0).fun_add
      ((hem.fun_mul hφp).mul_const γ0)).congr_deriv ?_
    dsimp only [streakPhiMinus, streakPhiPlus, streakDiscSq, streakParamD, streakParamB]
    push_cast
    ring

/-- Uniqueness for the $4 \times 4$ rescaled streak ODE system on $t \ge 0$: any solution agrees
with `streakRescaledSolution` evaluated at its initial data `(f 0, h 0, g 0, γ 0)`. -/
theorem eq_streakRescaledSolution_of_ode {β ν κ η : ℝ} (hβ : β ≠ 0) {l : ℤ} (hl : l ≠ 0)
    {f h g γ : ℝ → ℂ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (g t - (ν : ℂ) * (yzNormSq η l : ℂ) * f t) t)
    (hh : ∀ t : ℝ, 0 ≤ t → HasDerivAt h ((η : ℂ) * γ t - (ν : ℂ) * (yzNormSq η l : ℂ) * h t) t)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g
      (-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * γ t -
        (ν : ℂ) * (yzNormSq η l : ℂ) * g t) t)
    (hγ : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ
      ((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * g t -
        (κ : ℂ) * (yzNormSq η l : ℂ) * γ t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (f t, h t, g t, γ t) = streakRescaledSolution β ν κ η l (f 0) (h 0) (g 0) (γ 0) t := by
  let sol := streakRescaledSolution β ν κ η l (f 0) (h 0) (g 0) (γ 0)
  let df : ℝ → ℂ := fun s ↦ f s - (sol s).1
  let dh : ℝ → ℂ := fun s ↦ h s - (sol s).2.1
  let dg : ℝ → ℂ := fun s ↦ g s - (sol s).2.2.1
  let dγ : ℝ → ℂ := fun s ↦ γ s - (sol s).2.2.2
  have hdf : ∀ s : ℝ, 0 ≤ s → HasDerivAt df (dg s - (ν : ℂ) * (yzNormSq η l : ℂ) * df s) s := by
    intro s hs
    refine ((hf s hs).sub
      (hasDerivAt_streakRescaledSolution hβ hl (f 0) (h 0) (g 0) (γ 0) s).1).congr_deriv ?_
    dsimp only [df, dg]
    ring
  have hdh : ∀ s : ℝ, 0 ≤ s → HasDerivAt dh
      ((η : ℂ) * dγ s - (ν : ℂ) * (yzNormSq η l : ℂ) * dh s) s := by
    intro s hs
    refine ((hh s hs).sub
      (hasDerivAt_streakRescaledSolution hβ hl (f 0) (h 0) (g 0) (γ 0) s).2.1).congr_deriv ?_
    dsimp only [dh, dγ]
    ring
  have hdg : ∀ s : ℝ, 0 ≤ s → HasDerivAt dg
      (-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dγ s -
        (ν : ℂ) * (yzNormSq η l : ℂ) * dg s) s := by
    intro s hs
    refine ((hg s hs).sub
      (hasDerivAt_streakRescaledSolution hβ hl (f 0) (h 0) (g 0) (γ 0) s).2.2.1).congr_deriv ?_
    dsimp only [dg, dγ]
    ring
  have hdγ : ∀ s : ℝ, 0 ≤ s → HasDerivAt dγ
      ((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dg s -
        (κ : ℂ) * (yzNormSq η l : ℂ) * dγ s) s := by
    intro s hs
    refine ((hγ s hs).sub
      (hasDerivAt_streakRescaledSolution hβ hl (f 0) (h 0) (g 0) (γ 0) s).2.2.2).congr_deriv ?_
    dsimp only [dg, dγ]
    ring
  have hdg_zero : ∀ s : ℝ, 0 ≤ s → dg s = 0 ∧ dγ s = 0 := by
    intro s hs
    let E : ℝ → ℝ := fun τ ↦
      Real.exp (2 * (min ν κ * yzNormSq η l) * τ) * (‖dg τ‖ ^ 2 + ‖dγ τ‖ ^ 2)
    have hE_deriv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivAt E
          (2 * (min ν κ * yzNormSq η l) * E τ +
            Real.exp (2 * (min ν κ * yzNormSq η l) * τ) *
              (2 * ((-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dγ τ -
                  (ν : ℂ) * (yzNormSq η l : ℂ) * dg τ) * starRingEnd ℂ (dg τ)).re +
                2 * (((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dg τ -
                  (κ : ℂ) * (yzNormSq η l : ℂ) * dγ τ) * starRingEnd ℂ (dγ τ)).re)) τ := by
      intro τ hτ
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * (min ν κ * yzNormSq η l) * r))
          (Real.exp (2 * (min ν κ * yzNormSq η l) * τ) * (2 * (min ν κ * yzNormSq η l) * 1)) τ :=
        ((hasDerivAt_id τ).const_mul (2 * (min ν κ * yzNormSq η l))).exp
      have hg_re := hasDerivAt_norm_sq_complex (hdg τ hτ)
      have hγ_re := hasDerivAt_norm_sq_complex (hdγ τ hτ)
      refine (hexp.fun_mul (hg_re.fun_add hγ_re)).congr_deriv ?_
      dsimp only [E]
      ring
    have hE_anti : AntitoneOn E (Set.Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun τ hτ ↦ (hE_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hE_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ ?_)
      rw [interior_Ici] at hτ
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      rw [(hE_deriv τ hτ0).deriv]
      have hsym_re : (dg τ * starRingEnd ℂ (dγ τ)).re = (dγ τ * starRingEnd ℂ (dg τ)).re := by
        have : starRingEnd ℂ (dg τ * starRingEnd ℂ (dγ τ)) = dγ τ * starRingEnd ℂ (dg τ) := by
          simp [mul_comm]
        rw [← Complex.conj_re, this]
      have hre1 :
          ((-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dγ τ -
              (ν : ℂ) * (yzNormSq η l : ℂ) * dg τ) * starRingEnd ℂ (dg τ)).re =
            -(β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
              ν * yzNormSq η l * ‖dg τ‖ ^ 2 := by
        have hm :
            (-(β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dγ τ -
              (ν : ℂ) * (yzNormSq η l : ℂ) * dg τ) * starRingEnd ℂ (dg τ) =
            -((β * (|(l : ℝ)| / yzNorm η l) : ℝ) : ℂ) * (dγ τ * starRingEnd ℂ (dg τ)) -
              ((ν * yzNormSq η l : ℝ) : ℂ) * (dg τ * starRingEnd ℂ (dg τ)) := by
          push_cast
          ring
        rw [hm, Complex.sub_re]
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, sq]
      have hre2 :
          (((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dg τ -
              (κ : ℂ) * (yzNormSq η l : ℂ) * dγ τ) * starRingEnd ℂ (dγ τ)).re =
            (β * (|(l : ℝ)| / yzNorm η l)) * (dg τ * starRingEnd ℂ (dγ τ)).re -
              κ * yzNormSq η l * ‖dγ τ‖ ^ 2 := by
        have hm :
            ((β : ℂ) * ((|(l : ℝ)| / yzNorm η l : ℝ) : ℂ) * dg τ -
              (κ : ℂ) * (yzNormSq η l : ℂ) * dγ τ) * starRingEnd ℂ (dγ τ) =
            ((β * (|(l : ℝ)| / yzNorm η l) : ℝ) : ℂ) * (dg τ * starRingEnd ℂ (dγ τ)) -
              ((κ * yzNormSq η l : ℝ) : ℂ) * (dγ τ * starRingEnd ℂ (dγ τ)) := by
          push_cast
          ring
        rw [hm, Complex.sub_re]
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, sq]
      rw [hre1, hre2, hsym_re]
      have hν_le : min ν κ * yzNormSq η l ≤ ν * yzNormSq η l :=
        mul_le_mul_of_nonneg_right (min_le_left ν κ) (yzNormSq_nonneg η l)
      have hκ_le : min ν κ * yzNormSq η l ≤ κ * yzNormSq η l :=
        mul_le_mul_of_nonneg_right (min_le_right ν κ) (yzNormSq_nonneg η l)
      have hexp_pos : 0 < Real.exp (2 * (min ν κ * yzNormSq η l) * τ) := Real.exp_pos _
      have hnonpos :
          2 * (min ν κ * yzNormSq η l) * (‖dg τ‖ ^ 2 + ‖dγ τ‖ ^ 2) +
            (2 * (-(β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                ν * yzNormSq η l * ‖dg τ‖ ^ 2) +
              2 * ((β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                κ * yzNormSq η l * ‖dγ τ‖ ^ 2)) ≤ 0 := by
        have h1 : min ν κ * yzNormSq η l * ‖dg τ‖ ^ 2 ≤ ν * yzNormSq η l * ‖dg τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hν_le (sq_nonneg ‖dg τ‖)
        have h2 : min ν κ * yzNormSq η l * ‖dγ τ‖ ^ 2 ≤ κ * yzNormSq η l * ‖dγ τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hκ_le (sq_nonneg ‖dγ τ‖)
        have hcancel_br :
            2 * (min ν κ * yzNormSq η l) * (‖dg τ‖ ^ 2 + ‖dγ τ‖ ^ 2) +
              (2 * (-(β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  ν * yzNormSq η l * ‖dg τ‖ ^ 2) +
                2 * ((β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  κ * yzNormSq η l * ‖dγ τ‖ ^ 2)) =
              2 * (min ν κ * yzNormSq η l * ‖dg τ‖ ^ 2) - 2 * (ν * yzNormSq η l * ‖dg τ‖ ^ 2) +
                (2 * (min ν κ * yzNormSq η l * ‖dγ τ‖ ^ 2) -
                  2 * (κ * yzNormSq η l * ‖dγ τ‖ ^ 2)) := by
          ring
        rw [hcancel_br]
        linarith
      have hfac :
          2 * (min ν κ * yzNormSq η l) * E τ +
            Real.exp (2 * (min ν κ * yzNormSq η l) * τ) *
              (2 * (-(β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  ν * yzNormSq η l * ‖dg τ‖ ^ 2) +
                2 * ((β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  κ * yzNormSq η l * ‖dγ τ‖ ^ 2)) =
          Real.exp (2 * (min ν κ * yzNormSq η l) * τ) *
            (2 * (min ν κ * yzNormSq η l) * (‖dg τ‖ ^ 2 + ‖dγ τ‖ ^ 2) +
              (2 * (-(β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  ν * yzNormSq η l * ‖dg τ‖ ^ 2) +
                2 * ((β * (|(l : ℝ)| / yzNorm η l)) * (dγ τ * starRingEnd ℂ (dg τ)).re -
                  κ * yzNormSq η l * ‖dγ τ‖ ^ 2))) := by
        dsimp only [E]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hnonpos
    have hEs : E s ≤ E 0 := hE_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hE0 : E 0 = 0 := by simp [E, dg, dγ, sol]
    have hEs_nonneg : 0 ≤ E s := by
      dsimp only [E]
      positivity
    have hsum0 : ‖dg s‖ ^ 2 + ‖dγ s‖ ^ 2 = 0 := by
      have hexp_pos : 0 < Real.exp (2 * (min ν κ * yzNormSq η l) * s) := Real.exp_pos _
      have hmul0 : Real.exp (2 * (min ν κ * yzNormSq η l) * s) * (‖dg s‖ ^ 2 + ‖dγ s‖ ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hexp_pos)
    have hdg0 : ‖dg s‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖dg s‖, sq_nonneg ‖dγ s‖]
    have hdγ0 : ‖dγ s‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖dg s‖, sq_nonneg ‖dγ s‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hdg0), norm_eq_zero.mp (sq_eq_zero_iff.mp hdγ0)⟩
  have hdf_ode : ∀ s : ℝ, 0 ≤ s → HasDerivAt df (-((ν * yzNormSq η l : ℝ) : ℂ) * df s) s := by
    intro s hs
    refine (hdf s hs).congr_deriv ?_
    rw [(hdg_zero s hs).1]
    push_cast
    ring
  have hdh_ode : ∀ s : ℝ, 0 ≤ s → HasDerivAt dh (-((ν * yzNormSq η l : ℝ) : ℂ) * dh s) s := by
    intro s hs
    refine (hdh s hs).congr_deriv ?_
    rw [(hdg_zero s hs).2]
    push_cast
    ring
  have hdf_t : df t = 0 := by
    rw [eq_exp_neg_mul_of_hasDerivAt hdf_ode ht]
    simp [df, sol]
  have hdh_t : dh t = 0 := by
    rw [eq_exp_neg_mul_of_hasDerivAt hdh_ode ht]
    simp [dh, sol]
  obtain ⟨hdg_t, hdγ_t⟩ := hdg_zero t ht
  exact Prod.ext (sub_eq_zero.mp hdf_t)
    (Prod.ext (sub_eq_zero.mp hdh_t)
      (Prod.ext (sub_eq_zero.mp hdg_t) (sub_eq_zero.mp hdγ_t)))

/-! ### Uniform-in-$(\nu,\kappa)$ entry bounds (`eq:stimecoshsinh2`, lines 572–599) -/

/-- Dissipation splitting identity (`line 554`):
$\frac{\nu + \kappa}{2} |\eta, l|^2 = \min\{\nu, \kappa\} |\eta, l|^2 + \mathfrak{a}$. -/
theorem half_add_mul_yzNormSq_eq (ν κ η : ℝ) (l : ℤ) :
    (ν + κ) / 2 * yzNormSq η l = min ν κ * yzNormSq η l + streakParamA ν κ η l := by
  unfold streakParamA streakParamD
  have h1 : (ν + κ) / 2 = min ν κ + |ν - κ| / 2 := by
    rcases le_total ν κ with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hyz : 0 ≤ yzNormSq η l := yzNormSq_nonneg η l
  calc
    (ν + κ) / 2 * yzNormSq η l
      = (min ν κ + |ν - κ| / 2) * yzNormSq η l := by rw [h1]
    _ = min ν κ * yzNormSq η l + (|ν - κ| * yzNormSq η l) / 2 := by ring
    _ = min ν κ * yzNormSq η l + |((ν - κ) * yzNormSq η l) / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg hyz]

/-- Uniform bound $e^{-\mathfrak{a} t} \|\phi_\pm(\mathfrak{c} t)\| \le 3$ (`line 562`). -/
theorem exp_neg_mul_norm_streakPhi_le {β : ℝ} (hβ : 0 < β) (ν κ η : ℝ) {l : ℤ} (hl : l ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-streakParamA ν κ η l * t) * ‖streakPhiMinus β ν κ η l t‖ ≤ 3 ∧
    Real.exp (-streakParamA ν κ η l * t) * ‖streakPhiPlus β ν κ η l t‖ ≤ 3 := by
  have ha : 0 ≤ streakParamA ν κ η l := abs_nonneg _
  have hb : 0 < streakParamB β η l := by
    unfold streakParamB
    have hl_abs : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
    have hyz : 0 < yzNorm η l := yzNorm_pos_of_ne_zero η hl
    positivity
  have hmax : 0 < max (streakParamA ν κ η l) (streakParamB β η l) := lt_max_of_lt_right hb
  have hcos := exp_neg_mul_norm_streakCos_le β ν κ η l ht
  have hsin := exp_neg_mul_norm_streakSinc_le hβ ν κ η hl ht
  have hd_le :
      |streakParamD ν κ η l| * (2 / max (streakParamA ν κ η l) (streakParamB β η l)) ≤ 2 := by
    change streakParamA ν κ η l * (2 / max (streakParamA ν κ η l) (streakParamB β η l)) ≤ 2
    rw [mul_div_assoc', div_le_iff₀ hmax]
    nlinarith [le_max_left (streakParamA ν κ η l) (streakParamB β η l)]
  have hexp_pos : 0 ≤ Real.exp (-streakParamA ν κ η l * t) := (Real.exp_pos _).le
  have hterm : Real.exp (-streakParamA ν κ η l * t) *
      ‖(streakParamD ν κ η l : ℂ) * streakSinc β ν κ η l t‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      Real.exp (-streakParamA ν κ η l * t) *
          (|streakParamD ν κ η l| * ‖streakSinc β ν κ η l t‖)
        = |streakParamD ν κ η l| *
            (Real.exp (-streakParamA ν κ η l * t) * ‖streakSinc β ν κ η l t‖) := by ring
      _ ≤ |streakParamD ν κ η l| *
            (2 / max (streakParamA ν κ η l) (streakParamB β η l)) := by gcongr
      _ ≤ 2 := hd_le
  constructor
  · have htri : ‖streakPhiMinus β ν κ η l t‖ ≤
        ‖streakCos β ν κ η l t‖ + ‖(streakParamD ν κ η l : ℂ) * streakSinc β ν κ η l t‖ :=
      norm_sub_le _ _
    nlinarith
  · have htri : ‖streakPhiPlus β ν κ η l t‖ ≤
        ‖streakCos β ν κ η l t‖ + ‖(streakParamD ν κ η l : ℂ) * streakSinc β ν κ η l t‖ :=
      norm_add_le _ _
    nlinarith

end Papers.arxiv_2309_06426
