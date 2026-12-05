module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ConfiningPotential.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2308_11648.QuantumODEs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Schrödinger Reductions, $L^2(\mathbb{R})$ Unitary Equivalence, and Asymptotic Decay

Formalization of Section 5a (`article2-v5.tex:602-714`) of Yu-Qi Chen and Zhao-Feng Ge,
*A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using standard Lean axioms only:
coordinate transformation $x = a \sinh u$ (`x-u` L186, `D-u` L612), hyperbolic ODEs and
Schrödinger reductions (`eq:1-2` L618, `eq:1-3` L625, `V-1` L634, `2-2` L640, `V-2` L647,
`3-2` L655, `3-3` L662, `V-3` L671), $L^2(\mathbb{R})$ unitary equivalence `sinhLiouvilleUnitary`,
potential bounds (`fig:4` L678 with $a = \sqrt{2}$ in v2, $e^{2|u|}$ growth L685) and
`TauCeti.IsConfiningPotential` compactness, decay at `±∞` (`wave-u-bound` L708), and the v2
`Wave-u-inf` / `wave-u-inf-pm` asymptotic equivalence (`L693, 699`, with $e^{\pm a^2\cosh u}$
and $e^{-a^2\cosh u}$).
-/

public section

namespace Papers.arxiv_2308_11648

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

section CoordinateTransformation

/-- Forward hyperbolic substitution $x(u) = a \sinh u$ (`article2-v5.tex:186`, `x-u`; recalled at
`L609`). -/
def coordXOfU (a u : ℝ) : ℝ := a * Real.sinh u

theorem coordXOfU_def (a : ℝ) : coordXOfU a = fun u ↦ a * Real.sinh u := by rfl
@[simp] theorem coordXOfU_apply (a u : ℝ) : coordXOfU a u = a * Real.sinh u := by rfl

/-- Inverse hyperbolic substitution $u(x) = \mathrm{arsinh}(x / a)$. -/
def coordUOfX (a x : ℝ) : ℝ := Real.arsinh (x / a)

theorem coordUOfX_def (a : ℝ) : coordUOfX a = fun x ↦ Real.arsinh (x / a) := by rfl
@[simp] theorem coordUOfX_apply (a x : ℝ) : coordUOfX a x = Real.arsinh (x / a) := by rfl

theorem coordUOfX_coordXOfU {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    coordUOfX a (coordXOfU a u) = u := by simp [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]

theorem coordXOfU_coordUOfX {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    coordXOfU a (coordUOfX a x) = x := by simp [Real.sinh_arsinh, mul_div_cancel₀ _ ha]

/-- First derivative transformation along $x = a \sinh u$ (`article2-v5.tex:612`, `D-u`). -/
theorem deriv_comp_sinh_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    {φ : ℝ → F} {u : ℝ} (hφ : DifferentiableAt ℝ φ (a * Real.sinh u)) :
    deriv (fun t ↦ φ (a * Real.sinh t)) u = (a * Real.cosh u) • deriv φ (a * Real.sinh u) :=
  (HasDerivAt.scomp u hφ.hasDerivAt ((Real.hasDerivAt_sinh u).const_mul a)).deriv

/-- Inverse form of Eq. (`D-u`): expressing `φ'(a sinh u)` via `d/du (φ(a sinh u))`. -/
theorem deriv_eq_inv_cosh_smul_deriv_comp_sinh {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : ℝ} (ha : a ≠ 0) {φ : ℝ → F} {u : ℝ}
    (hφ : DifferentiableAt ℝ φ (a * Real.sinh u)) :
    deriv φ (a * Real.sinh u) =
      (a * Real.cosh u)⁻¹ • deriv (fun t ↦ φ (a * Real.sinh t)) u := by
  rw [deriv_comp_sinh_eq a hφ, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero ha (Real.cosh_pos u).ne'), one_smul]

private lemma hasDerivAt_arsinh_div (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.arsinh (y / a)) ((a * Real.cosh (Real.arsinh (x / a)))⁻¹) x := by
  have h0 := (Real.hasDerivAt_arsinh (x / a)).comp x
    (by simpa [one_div] using (hasDerivAt_id' x).div_const a)
  rwa [← Real.cosh_arsinh, ← mul_inv_rev] at h0

/-- First derivative chain rule for $u(x) = \mathrm{arsinh}(x / a)$ (`D-u`). -/
theorem deriv_comp_arsinh_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    {g : ℝ → F} {x : ℝ} (hg : DifferentiableAt ℝ g (Real.arsinh (x / a))) :
    deriv (fun y ↦ g (Real.arsinh (y / a))) x =
      (a * Real.cosh (Real.arsinh (x / a)))⁻¹ • deriv g (Real.arsinh (x / a)) :=
  (HasDerivAt.scomp x hg.hasDerivAt (hasDerivAt_arsinh_div a x)).deriv

/-- Evaluation of `deriv_comp_arsinh_div` at $x = a \sinh u$. -/
theorem deriv_comp_arsinh_div_at_sinh {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : a ≠ 0) {g : ℝ → F} {u : ℝ} (hg : DifferentiableAt ℝ g u) :
    deriv (fun y ↦ g (Real.arsinh (y / a))) (a * Real.sinh u) =
      (a * Real.cosh u)⁻¹ • deriv g u := by
  have hu : Real.arsinh (a * Real.sinh u / a) = u := by
    rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh]
  rw [deriv_comp_arsinh_div a (by rwa [hu]), hu]

/-- Second derivative transformation along $x = a \sinh u$ (`a ≠ 0`, `ContDiff ℝ 2 φ`). -/
theorem deriv_deriv_comp_sinh_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ}
    (ha : a ≠ 0) {φ : ℝ → F} (hφ : ContDiff ℝ 2 φ) (u : ℝ) :
    ((a * Real.sinh u) ^ 2 + a ^ 2) • deriv (deriv φ) (a * Real.sinh u) =
      deriv (deriv (fun t ↦ φ (a * Real.sinh t))) u -
        Real.tanh u • deriv (fun t ↦ φ (a * Real.sinh t)) u := by
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ'1 := hφ.deriv'.differentiable one_ne_zero
  have hfun : deriv (fun t ↦ φ (a * Real.sinh t)) =
      fun t ↦ (a * Real.cosh t) • deriv φ (a * Real.sinh t) :=
    funext fun t ↦ deriv_comp_sinh_eq a (hφ1 (a * Real.sinh t))
  have hd2 : deriv (deriv (fun t ↦ φ (a * Real.sinh t))) u =
      (a * Real.cosh u) • ((a * Real.cosh u) • deriv (deriv φ) (a * Real.sinh u)) +
        (a * Real.sinh u) • deriv φ (a * Real.sinh u) := by
    rw [hfun]
    exact (((Real.hasDerivAt_cosh u).const_mul a).smul
      (HasDerivAt.scomp u (hφ'1 (a * Real.sinh u)).hasDerivAt
        ((Real.hasDerivAt_sinh u).const_mul a) :
        HasDerivAt (deriv φ ∘ fun t ↦ a * Real.sinh t) _ u)).deriv
  have h1 : (a * Real.sinh u) • deriv φ (a * Real.sinh u) =
      Real.tanh u • deriv (fun t ↦ φ (a * Real.sinh t)) u := by
    rw [deriv_eq_inv_cosh_smul_deriv_comp_sinh ha (hφ1 (a * Real.sinh u)), smul_smul,
      Real.tanh_eq_sinh_div_cosh]
    congr 1; have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'; field_simp
  have h2 : (a * Real.cosh u) • ((a * Real.cosh u) • deriv (deriv φ) (a * Real.sinh u)) =
      ((a * Real.sinh u) ^ 2 + a ^ 2) • deriv (deriv φ) (a * Real.sinh u) := by
    rw [smul_smul]; congr 1; rw [mul_mul_mul_comm, ← sq, ← sq, Real.cosh_sq]; ring
  rw [hd2, h1, h2]; abel

end CoordinateTransformation

section HyperbolicODEsAndSchrodinger

/-- Effective potential for Form I (`article2-v5.tex:634`, `V-1`). -/
def potentialV1 (a u : ℝ) : ℝ := -1 / 2 - (1 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2
theorem potentialV1_def (a : ℝ) : potentialV1 a =
    fun u ↦ -1 / 2 - (1 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2 := by rfl
theorem potentialV1_apply (a u : ℝ) :
    potentialV1 a u = -1 / 2 - (1 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2 := by rfl

/-- Effective potential for Form II (`article2-v5.tex:647`, `V-2`): $V_2(u) = a^4\sinh^2 u$. -/
def potentialV2 (a u : ℝ) : ℝ := a ^ 4 * Real.sinh u ^ 2
theorem potentialV2_def (a : ℝ) : potentialV2 a = fun u ↦ a ^ 4 * Real.sinh u ^ 2 := by rfl
theorem potentialV2_apply (a u : ℝ) : potentialV2 a u = a ^ 4 * Real.sinh u ^ 2 := by rfl

/-- Effective potential for Form III (`article2-v5.tex:671`, `V-3`). -/
def potentialV3 (a u : ℝ) : ℝ := -1 / 2 + (3 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2
theorem potentialV3_def (a : ℝ) : potentialV3 a =
    fun u ↦ -1 / 2 + (3 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2 := by rfl
theorem potentialV3_apply (a u : ℝ) :
    potentialV3 a u = -1 / 2 + (3 / 4) * Real.tanh u ^ 2 + a ^ 4 * Real.sinh u ^ 2 := by rfl

/-- Unified effective potential $V_I(u)$ indexed by `I : Fin 3`. -/
def potentialV (I : Fin 3) (a u : ℝ) : ℝ :=
  match I with | 0 => potentialV1 a u | 1 => potentialV2 a u | 2 => potentialV3 a u
theorem potentialV_def (I : Fin 3) (a u : ℝ) : potentialV I a u =
    match I with | 0 => potentialV1 a u | 1 => potentialV2 a u | 2 => potentialV3 a u := by rfl
@[simp] theorem potentialV_zero (a : ℝ) : potentialV 0 a = potentialV1 a := by rfl
@[simp] theorem potentialV_one (a : ℝ) : potentialV 1 a = potentialV2 a := by rfl
@[simp] theorem potentialV_two (a : ℝ) : potentialV 2 a = potentialV3 a := by rfl

/-- Hyperbolic Form I ODE (`article2-v5.tex:618`, `eq:1-2`). -/
def odeForm1Hyperbolic (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  deriv (deriv f) u + (Real.tanh u : ℂ) * deriv f u +
    ((E ^ 2 + 1 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u
theorem odeForm1Hyperbolic_def (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : odeForm1Hyperbolic a E f u =
    deriv (deriv f) u + (Real.tanh u : ℂ) * deriv f u +
      ((E ^ 2 + 1 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u := by rfl

/-- Hyperbolic Form II ODE (`article2-v5.tex:640`, `2-2`). -/
def odeForm2Hyperbolic (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  deriv (deriv f) u + ((E ^ 2 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u
theorem odeForm2Hyperbolic_def (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : odeForm2Hyperbolic a E f u =
    deriv (deriv f) u + ((E ^ 2 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u := by rfl

/-- Real-valued hyperbolic Form II ODE (`2-2`). -/
def odeForm2HyperbolicReal (a E : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv f) u + (E ^ 2 - a ^ 4 * Real.sinh u ^ 2) * f u
theorem odeForm2HyperbolicReal_def (a E : ℝ) (f : ℝ → ℝ) (u : ℝ) : odeForm2HyperbolicReal a E f u =
    deriv (deriv f) u + (E ^ 2 - a ^ 4 * Real.sinh u ^ 2) * f u := by rfl

/-- Hyperbolic Form III ODE (`article2-v5.tex:655`, `3-2`). -/
def odeForm3Hyperbolic (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  deriv (deriv f) u - (Real.tanh u : ℂ) * deriv f u +
    ((E ^ 2 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u
theorem odeForm3Hyperbolic_def (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) : odeForm3Hyperbolic a E f u =
    deriv (deriv f) u - (Real.tanh u : ℂ) * deriv f u +
      ((E ^ 2 - a ^ 4 * Real.sinh u ^ 2 : ℝ) : ℂ) * f u := by rfl

/-- 1D Schrödinger operator $-\varphi''(u) + V(u)\varphi(u)$. -/
def schrodingerOp (V : ℝ → ℝ) (φ : ℝ → ℂ) (u : ℝ) : ℂ := -deriv (deriv φ) u + (V u : ℂ) * φ u
theorem schrodingerOp_def (V : ℝ → ℝ) (φ : ℝ → ℂ) (u : ℝ) :
    schrodingerOp V φ u = -deriv (deriv φ) u + (V u : ℂ) * φ u := by rfl

/-- Real-valued 1D Schrödinger operator $-\varphi''(u) + V(u)\varphi(u)$. -/
def schrodingerOpReal (V : ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ := -deriv (deriv φ) u + V u * φ u
theorem schrodingerOpReal_def (V : ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    schrodingerOpReal V φ u = -deriv (deriv φ) u + V u * φ u := by rfl

/-- 1D Schrödinger eigenvalue ODE $-\varphi''(u) + (V(u) - E^2)\varphi(u) = 0$. -/
def schrodingerODE (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℂ) (u : ℝ) : ℂ :=
  -deriv (deriv φ) u + ((V u - E ^ 2 : ℝ) : ℂ) * φ u
theorem schrodingerODE_def (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℂ) (u : ℝ) :
    schrodingerODE V E φ u = -deriv (deriv φ) u + ((V u - E ^ 2 : ℝ) : ℂ) * φ u := by rfl

/-- Real-valued 1D Schrödinger eigenvalue ODE $-\varphi''(u) + (V(u) - E^2)\varphi(u) = 0$. -/
def schrodingerODEReal (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  -deriv (deriv φ) u + (V u - E ^ 2) * φ u
theorem schrodingerODEReal_def (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    schrodingerODEReal V E φ u = -deriv (deriv φ) u + (V u - E ^ 2) * φ u := by rfl

private lemma deriv_ofReal_local (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun h ↦ by
      have hc : (fun y : ℝ ↦ Complex.reCLM (f y : ℂ)) = f := funext fun _ ↦ rfl
      rw [← hc] at hf; exact hf (Complex.reCLM.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma deriv_deriv_ofReal_local (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y ↦ (f y : ℂ))) x = ((deriv (deriv f) x : ℝ) : ℂ) := by
  rw [show deriv (fun y ↦ (f y : ℂ)) = fun y ↦ ((deriv f y : ℝ) : ℂ) from
    funext (deriv_ofReal_local f), deriv_ofReal_local (deriv f) x]

theorem odeForm2Hyperbolic_ofReal (a E : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    odeForm2Hyperbolic a E (fun y ↦ (f y : ℂ)) u = (odeForm2HyperbolicReal a E f u : ℂ) := by
  rw [odeForm2Hyperbolic_def, odeForm2HyperbolicReal_def, deriv_deriv_ofReal_local]; push_cast; ring

theorem schrodingerOp_ofReal (V : ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    schrodingerOp V (fun y ↦ (φ y : ℂ)) u = (schrodingerOpReal V φ u : ℂ) := by
  rw [schrodingerOp_def, schrodingerOpReal_def, deriv_deriv_ofReal_local]; push_cast; ring

theorem schrodingerODE_ofReal (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    schrodingerODE V E (fun y ↦ (φ y : ℂ)) u = (schrodingerODEReal V E φ u : ℂ) := by
  rw [schrodingerODE_def, schrodingerODEReal_def, deriv_deriv_ofReal_local]; push_cast; ring

theorem schrodingerODEReal_iff_schrodingerODE (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    schrodingerODEReal V E φ u = 0 ↔ schrodingerODE V E (fun y ↦ (φ y : ℂ)) u = 0 := by
  rw [schrodingerODE_ofReal, Complex.ofReal_eq_zero]

theorem schrodingerOp_eigen_iff_schrodingerODE (V : ℝ → ℝ) (E : ℝ) (φ : ℝ → ℂ) (u : ℝ) :
    schrodingerOp V φ u = ((E ^ 2 : ℝ) : ℂ) * φ u ↔ schrodingerODE V E φ u = 0 := by
  have h : schrodingerOp V φ u - ((E ^ 2 : ℝ) : ℂ) * φ u = schrodingerODE V E φ u := by
    rw [schrodingerOp_def, schrodingerODE_def]; push_cast; ring
  rw [← h, sub_eq_zero]

/-- Form II hyperbolic ODE (`2-2`) equals `-schrodingerODE (potentialV2 a) E f u`. -/
theorem odeForm2Hyperbolic_eq_neg_schrodingerODE (a E : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    odeForm2Hyperbolic a E f u = -schrodingerODE (potentialV2 a) E f u := by
  rw [odeForm2Hyperbolic_def, schrodingerODE_def, potentialV2_apply]; push_cast; ring

/-- Real Form II hyperbolic ODE equals `-schrodingerODEReal (potentialV2 a) E f u`. -/
theorem odeForm2HyperbolicReal_eq_neg_schrodingerODEReal (a E : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    odeForm2HyperbolicReal a E f u = -schrodingerODEReal (potentialV2 a) E f u := by
  rw [odeForm2HyperbolicReal_def, schrodingerODEReal_def, potentialV2_apply]; ring

/-- Transformation of `unifiedODE` (`eq:123`) under $x = a \sinh u$ (`a ≠ 0`, `ContDiff ℝ 2 φ`). -/
theorem unifiedODE_comp_sinh {a : ℝ} (ha : a ≠ 0) (I : Fin 3) (E : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (u : ℝ) :
    unifiedODE I a E φ (a * Real.sinh u) =
      match I with
      | 0 => odeForm1Hyperbolic a E (fun t ↦ φ (a * Real.sinh t)) u
      | 1 => odeForm2Hyperbolic a E (fun t ↦ φ (a * Real.sinh t)) u
      | 2 => odeForm3Hyperbolic a E (fun t ↦ φ (a * Real.sinh t)) u := by
  have hd1 := deriv_eq_inv_cosh_smul_deriv_comp_sinh ha (hφ.differentiable (by norm_num) _) (u := u)
  have hd2 := deriv_deriv_comp_sinh_eq ha hφ u
  rw [Complex.real_smul] at hd2
  have hxt : (a * Real.sinh u : ℂ) * ((a * Real.cosh u : ℝ) : ℂ)⁻¹ = (Real.tanh u : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh]; push_cast; field_simp [ha, (Real.cosh_pos u).ne']
  have hmul : (((2 - (I : ℝ)) * (a * Real.sinh u) : ℝ) : ℂ) * deriv φ (a * Real.sinh u) =
      (((2 - (I : ℝ)) : ℝ) : ℂ) * (Real.tanh u : ℂ) * deriv (fun t ↦ φ (a * Real.sinh t)) u := by
    rw [hd1, Complex.real_smul, ← hxt]; push_cast; ring
  rw [unifiedODE_def, hd2, hmul, Complex.real_smul]
  fin_cases I <;>
    simp only [odeForm1Hyperbolic_def, odeForm2Hyperbolic_def, odeForm3Hyperbolic_def,
      Fin.reduceFinMk, ite_true, Fin.reduceEq, ite_false] <;> (push_cast; ring)

private lemma deriv_cosh_rpow (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh s ^ r) (r * Real.tanh t * Real.cosh t ^ r) t := by
  have hpos : 0 < Real.cosh t := Real.cosh_pos t
  convert (Real.hasDerivAt_cosh t).rpow_const (Or.inl hpos.ne') using 1
  rw [Real.tanh_eq_sinh_div_cosh, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  field_simp [hpos.ne']

private lemma deriv_deriv_cosh_rpow_mul (r : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (u : ℝ) :
    deriv (deriv (fun t ↦ ((Real.cosh t ^ r : ℝ) : ℂ) * f t)) u =
      ((Real.cosh u ^ r : ℝ) : ℂ) * (deriv (deriv f) u +
        2 * (r : ℂ) * (Real.tanh u : ℂ) * deriv f u +
        (((r + (r ^ 2 - r) * Real.tanh u ^ 2 : ℝ) : ℂ)) * f u) := by
  let w : ℝ → ℝ := fun t ↦ Real.cosh t ^ r
  have hf1 := hf.differentiable (by norm_num)
  have hf'1 := hf.deriv'.differentiable one_ne_zero
  have hw' : ∀ t, HasDerivAt (fun s ↦ (w s : ℂ)) (((r * Real.tanh t * w t : ℝ) : ℂ)) t :=
    fun t ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (deriv_cosh_rpow r t)
  have hd1 : deriv (fun t ↦ (w t : ℂ) * f t) =
      fun t ↦ (((r * Real.tanh t * w t : ℝ) : ℂ)) * f t + (w t : ℂ) * deriv f t :=
    funext fun t ↦ ((hw' t).mul (hf1 t).hasDerivAt).deriv
  have h1c : 1 / Real.cosh u ^ 2 = 1 - Real.tanh u ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 (Real.cosh_pos u).ne'),
      Real.cosh_sq]; ring
  have hta : HasDerivAt (fun t : ℝ ↦ r * Real.tanh t) (r * (1 - Real.tanh u ^ 2)) u := by
    rw [← h1c]; exact (Real.hasDerivAt_tanh u).const_mul r
  have hcoef := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hta.mul (deriv_cosh_rpow r u))
  have hd2 : deriv (deriv (fun t ↦ (w t : ℂ) * f t)) u =
      (((r * (1 - Real.tanh u ^ 2) * w u + r * Real.tanh u * (r * Real.tanh u * w u) : ℝ) : ℂ) *
          f u + ((r * Real.tanh u * w u : ℝ) : ℂ) * deriv f u) +
        (((r * Real.tanh u * w u : ℝ) : ℂ) * deriv f u + (w u : ℂ) * deriv (deriv f) u) := by
    rw [hd1]; exact ((hcoef.mul (hf1 u).hasDerivAt).add ((hw' u).mul (hf'1 u).hasDerivAt)).deriv
  rw [hd2]; dsimp only [w]; push_cast; ring

/-- Exact identity for the Form I Liouville substitution (`article2-v5.tex:625`, `eq:1-3`):
$\varphi_1(u) = \sqrt{\cosh u}\,f_1(u)$. -/
theorem schrodingerODE_potentialV1_eq (a E : ℝ) {f₁ : ℝ → ℂ} (hf₁ : ContDiff ℝ 2 f₁) (u : ℝ) :
    schrodingerODE (potentialV1 a) E (fun t ↦ (√(Real.cosh t) : ℂ) * f₁ t) u =
      -(√(Real.cosh u) : ℂ) * odeForm1Hyperbolic a E f₁ u := by
  have hfn : (fun t ↦ (√(Real.cosh t) : ℂ) * f₁ t) =
      fun t ↦ ((Real.cosh t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f₁ t := by ext t; rw [Real.sqrt_eq_rpow]
  rw [schrodingerODE_def, hfn, deriv_deriv_cosh_rpow_mul (1 / 2 : ℝ) hf₁ u,
    odeForm1Hyperbolic_def, potentialV1_apply, ← Real.sqrt_eq_rpow]; push_cast; ring

/-- Equivalence between `schrodingerODE (potentialV1 a)` and `odeForm1Hyperbolic`
(`article2-v5.tex:625`, `eq:1-3`). -/
theorem schrodingerODE_potentialV1_iff (a E : ℝ) {f₁ : ℝ → ℂ} (hf₁ : ContDiff ℝ 2 f₁) (u : ℝ) :
    schrodingerODE (potentialV1 a) E (fun t ↦ (√(Real.cosh t) : ℂ) * f₁ t) u = 0 ↔
      odeForm1Hyperbolic a E f₁ u = 0 := by
  rw [schrodingerODE_potentialV1_eq a E hf₁ u, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (Real.cosh_pos u)).ne'))

/-- Exact identity for the Form III Liouville substitution (`article2-v5.tex:662`, `3-3`):
$\varphi_3(u) = (\cosh u)^{-1/2} f_3(u)$. -/
theorem schrodingerODE_potentialV3_eq (a E : ℝ) {f₃ : ℝ → ℂ} (hf₃ : ContDiff ℝ 2 f₃) (u : ℝ) :
    schrodingerODE (potentialV3 a) E (fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * f₃ t) u =
      -((Real.cosh u ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * odeForm3Hyperbolic a E f₃ u := by
  rw [schrodingerODE_def, deriv_deriv_cosh_rpow_mul (-1 / 2 : ℝ) hf₃ u,
    odeForm3Hyperbolic_def, potentialV3_apply]; push_cast; ring

/-- Equivalence between `schrodingerODE (potentialV3 a)` and `odeForm3Hyperbolic`
(`article2-v5.tex:662`, `3-3`). -/
theorem schrodingerODE_potentialV3_iff (a E : ℝ) {f₃ : ℝ → ℂ} (hf₃ : ContDiff ℝ 2 f₃) (u : ℝ) :
    schrodingerODE (potentialV3 a) E (fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * f₃ t) u =
        0 ↔ odeForm3Hyperbolic a E f₃ u = 0 := by
  rw [schrodingerODE_potentialV3_eq a E hf₃ u, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (Real.cosh_pos u) _).ne'))

/-- Canonical $L^2(\mathbb{R}, dx) \to L^2(\mathbb{R}, du)$ Liouville pullback
$\Phi_a(\psi)(u) = \sqrt{|a|\cosh u}\,\psi(a\sinh u)$. -/
def sinhLiouvilleFun (a : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : ℂ :=
  (√(|a| * Real.cosh u) : ℂ) * ψ (a * Real.sinh u)
theorem sinhLiouvilleFun_def (a : ℝ) (ψ : ℝ → ℂ) :
    sinhLiouvilleFun a ψ = fun u ↦ (√(|a| * Real.cosh u) : ℂ) * ψ (a * Real.sinh u) := by rfl
@[simp] theorem sinhLiouvilleFun_apply (a : ℝ) (ψ : ℝ → ℂ) (u : ℝ) :
    sinhLiouvilleFun a ψ u = (√(|a| * Real.cosh u) : ℂ) * ψ (a * Real.sinh u) := by rfl

private lemma sinh_sq_add_a_sq_eq (a u : ℝ) :
    (a * Real.sinh u) ^ 2 + a ^ 2 = (|a| * Real.cosh u) ^ 2 := by
  calc (a * Real.sinh u) ^ 2 + a ^ 2 = a ^ 2 * (Real.sinh u ^ 2 + 1) := by ring
    _ = a ^ 2 * Real.cosh u ^ 2 := by rw [← Real.cosh_sq]
    _ = _ := by rw [mul_pow, sq_abs]

private lemma rpow_quarter_at_sinh (a u : ℝ) :
    ((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) = √(|a| * Real.cosh u) := by
  rw [sinh_sq_add_a_sq_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (|a| * Real.cosh u) 2, ← Real.rpow_mul (by positivity)]; norm_num

private lemma rpow_half_at_sinh (a u : ℝ) :
    ((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) = |a| * Real.cosh u := by
  rw [sinh_sq_add_a_sq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

private lemma schrodingerODE_const_mul {V : ℝ → ℝ} {E : ℝ} {c : ℂ} {φ : ℝ → ℂ} (u : ℝ) :
    schrodingerODE V E (fun t ↦ c * φ t) u = c * schrodingerODE V E φ u := by
  rw [schrodingerODE_def, schrodingerODE_def,
    show deriv (fun t ↦ c * φ t) = fun t ↦ c * deriv φ t from
      funext fun t ↦ deriv_const_mul_field c, deriv_const_mul_field c]; ring

private lemma contDiff_comp_sinh {a : ℝ} {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (fun t ↦ ψ (a * Real.sinh t)) :=
  hψ.comp (contDiff_const.mul (Real.contDiff_sinh.of_le le_top))

private lemma contDiff_sq_add_rpow_mul (a r : ℝ) {ψ : ℝ → ℂ} (ha : a ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ r : ℝ) : ℂ) * ψ z) :=
  (Complex.ofRealCLM.contDiff.comp (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
    fun z ↦ by positivity)).of_le le_top |>.mul hψ

/-- End-to-end equivalence for Form I
(`Q-Wave` `article2-v5.tex:427` $\leftrightarrow$ `schrodingerODE V₁`). -/
theorem qHam1_eigen_comp_sinh_iff_schrodingerODE {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (u : ℝ) :
    qHam1 a ψ (a * Real.sinh u) = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ (a * Real.sinh u) ↔
      schrodingerODE (potentialV1 a) E
        (fun t ↦ (√(Real.cosh t) : ℂ) * ψ (a * Real.sinh t)) u = 0 := by
  rw [qHam1_eigen_iff_odeForm1, ← unifiedODE_zero, unifiedODE_comp_sinh ha 0 E hψ u,
    schrodingerODE_potentialV1_iff a E (contDiff_comp_sinh hψ) u]

/-- End-to-end equivalence for Form II
(`Q-Wave` `article2-v5.tex:427` $\leftrightarrow$ `schrodingerODE V₂`). -/
theorem qHam2_eigen_comp_sinh_iff_schrodingerODE {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (u : ℝ) :
    qHam2 a ψ (a * Real.sinh u) = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ (a * Real.sinh u) ↔
      schrodingerODE (potentialV2 a) E (sinhLiouvilleFun a ψ) u = 0 := by
  have hf_eq : (fun t ↦ (((((a * Real.sinh t) ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ψ (a * Real.sinh t))) = sinhLiouvilleFun a ψ := by
    ext t; rw [rpow_quarter_at_sinh, sinhLiouvilleFun_apply]
  rw [qHam2_eigen_iff_odeForm2, odeForm2_iff_odeForm2Reduced ha E hψ, ← unifiedODE_one,
    unifiedODE_comp_sinh ha 1 E (contDiff_sq_add_rpow_mul a (1 / 4) ha hψ) u, hf_eq,
    odeForm2Hyperbolic_eq_neg_schrodingerODE, neg_eq_zero]

/-- End-to-end equivalence for Form III
(`Q-Wave` `article2-v5.tex:427` $\leftrightarrow$ `schrodingerODE V₃`). -/
theorem qHam3_eigen_comp_sinh_iff_schrodingerODE {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (u : ℝ) :
    qHam3 a ψ (a * Real.sinh u) = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ (a * Real.sinh u) ↔
      schrodingerODE (potentialV3 a) E
        (fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          ((((a * Real.sinh t) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ψ (a * Real.sinh t)) u = 0 := by
  have hcd := contDiff_sq_add_rpow_mul a (1 / 2) ha hψ
  have hf_eq : (fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      (((((a * Real.sinh t) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ (a * Real.sinh t))) =
      fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((a * Real.sinh t) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ψ (a * Real.sinh t) := by ext t; ring
  rw [qHam3_eigen_iff_odeForm3, odeForm3_iff_odeForm3Reduced ha, ← unifiedODE_two,
    unifiedODE_comp_sinh ha 2 E hcd u,
    ← schrodingerODE_potentialV3_iff a E (contDiff_comp_sinh hcd) u, hf_eq]

private lemma liouville1_fn_eq (a : ℝ) (ψ : ℝ → ℂ) : sinhLiouvilleFun a ψ =
    fun t ↦ (√|a| : ℂ) * ((√(Real.cosh t) : ℂ) * ψ (a * Real.sinh t)) := by
  ext t; rw [sinhLiouvilleFun_apply, Real.sqrt_mul (abs_nonneg a)]; push_cast; ring

private lemma liouville3_fn_eq (a : ℝ) (ψ : ℝ → ℂ) :
    (fun t ↦ ((Real.cosh t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((a * Real.sinh t) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ (a * Real.sinh t)) =
      fun t ↦ (√|a| : ℂ) * sinhLiouvilleFun a ψ t := by
  ext t; rw [rpow_half_at_sinh, sinhLiouvilleFun_apply, Real.sqrt_mul (abs_nonneg a)]
  have hpow : Real.cosh t ^ (-1 / 2 : ℝ) * Real.cosh t = √(Real.cosh t) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (Real.cosh t)]
    rw [← Real.rpow_add (Real.cosh_pos t)]; norm_num
  have hreal : Real.cosh t ^ (-1 / 2 : ℝ) * (|a| * Real.cosh t) =
      √|a| * (√|a| * √(Real.cosh t)) := by
    calc Real.cosh t ^ (-1 / 2 : ℝ) * (|a| * Real.cosh t)
        = (Real.cosh t ^ (-1 / 2 : ℝ) * Real.cosh t) * |a| := by ring
      _ = √(Real.cosh t) * (√|a| * √|a|) := by rw [hpow, Real.mul_self_sqrt (abs_nonneg a)]
      _ = _ := by ring
  simpa [mul_assoc] using congrArg (fun r : ℝ ↦ (r : ℂ) * ψ (a * Real.sinh t)) hreal

/-- Unified global eigenvalue equivalence across all three forms (`a ≠ 0`, `ψ ∈ C^2`). -/
theorem qHam_eigen_iff_schrodingerODE_sinhLiouvilleFun (I : Fin 3) {a : ℝ} (ha : a ≠ 0) (E : ℝ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    (∀ x : ℝ, (match I with | 0 => qHam1 a ψ x | 1 => qHam2 a ψ x | 2 => qHam3 a ψ x) =
        ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) ↔
      ∀ u : ℝ, schrodingerODE (potentialV I a) E (sinhLiouvilleFun a ψ) u = 0 := by
  have ha_sq : (√|a| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (abs_pos.2 ha)).ne'
  have hsurj (P : ℝ → Prop) : (∀ x : ℝ, P x) ↔ ∀ u : ℝ, P (a * Real.sinh u) :=
    ⟨fun h u ↦ h _, fun h x ↦ by rw [← coordXOfU_coordUOfX ha x]; exact h _⟩
  fin_cases I <;> simp only [Fin.reduceFinMk] <;> rw [hsurj] <;> refine forall_congr' fun u ↦ ?_
  · rw [qHam1_eigen_comp_sinh_iff_schrodingerODE ha E hψ u, potentialV_zero,
      liouville1_fn_eq a ψ, schrodingerODE_const_mul, mul_eq_zero]
    exact (or_iff_right ha_sq).symm
  · rw [potentialV_one]; exact qHam2_eigen_comp_sinh_iff_schrodingerODE ha E hψ u
  · rw [qHam3_eigen_comp_sinh_iff_schrodingerODE ha E hψ u, potentialV_two,
      liouville3_fn_eq a ψ, schrodingerODE_const_mul, mul_eq_zero]
    exact or_iff_right ha_sq

end HyperbolicODEsAndSchrodinger

section L2UnitaryEquivalence

private lemma lintegral_image_bijective (e e_inv e' : ℝ → ℝ) (hleft : ∀ x, e_inv (e x) = x)
    (hright : ∀ y, e (e_inv y) = y) (hderiv : ∀ x, HasDerivAt e (e' x) x) (g : ℝ → ENNReal) :
    ∫⁻ x : ℝ, g x = ∫⁻ u : ℝ, ENNReal.ofReal (|e' u|) * g (e u) := by
  have himg : e '' Set.univ = Set.univ :=
    Set.eq_univ_iff_forall.2 fun y ↦ ⟨e_inv y, Set.mem_univ _, hright y⟩
  have hinj : Set.InjOn e Set.univ := fun u₁ _ u₂ _ h ↦ by
    have h0 := congrArg e_inv h; rwa [hleft, hleft] at h0
  simpa only [himg, MeasureTheory.setLIntegral_univ] using
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) hinj g

private lemma ae_comp_bijective (e e_inv e' : ℝ → ℝ) (hleft : ∀ x, e_inv (e x) = x)
    (hright : ∀ y, e (e_inv y) = y) (hcont : Continuous e) (hcont' : Continuous e')
    (hderiv : ∀ x, HasDerivAt e (e' x) x) (hne : ∀ x, e' x ≠ 0)
    {P : ℝ → Prop} (hP : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ x ∂(volume : Measure ℝ), P (e x) := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hmeas : Measurable (fun u ↦ ENNReal.ofReal (|e' u|) * M.indicator 1 (e u)) :=
    (continuous_abs.comp hcont').measurable.ennreal_ofReal.mul
      ((measurable_indicator_const_iff 1).2 (hMm.preimage hcont.measurable))
  have hint0 : ∫⁻ u : ℝ, ENNReal.ofReal (|e' u|) * M.indicator 1 (e u) = 0 := by
    rw [← lintegral_image_bijective e e_inv e' hleft hright hderiv (M.indicator 1),
      lintegral_indicator_one hMm, hM0]
  refine ((lintegral_eq_zero_iff hmeas).1 hint0).mono fun u hu ↦ ?_
  by_contra hnu
  have hpos : ENNReal.ofReal (|e' u|) ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 (hne u))).ne'
  simp [Set.indicator_of_mem (hNM hnu), hpos] at hu

private lemma ae_comp_sinh {a : ℝ} (ha : a ≠ 0) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) : ∀ᵐ u ∂(volume : Measure ℝ), P (a * Real.sinh u) :=
  ae_comp_bijective _ (fun x ↦ Real.arsinh (x / a)) (fun u ↦ a * Real.cosh u)
    (fun u ↦ by simp [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh])
    (fun x ↦ by simp [Real.sinh_arsinh, mul_div_cancel₀ _ ha])
    (continuous_const.mul Real.continuous_sinh) (continuous_const.mul Real.continuous_cosh)
    (fun u ↦ (Real.hasDerivAt_sinh u).const_mul a)
    (fun u ↦ mul_ne_zero ha (Real.cosh_pos u).ne') hP

private lemma ae_comp_arsinh {a : ℝ} (ha : a ≠ 0) {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂(volume : Measure ℝ), P u) :
    ∀ᵐ x ∂(volume : Measure ℝ), P (Real.arsinh (x / a)) :=
  ae_comp_bijective _ (fun u ↦ a * Real.sinh u)
    (fun x ↦ (a * Real.cosh (Real.arsinh (x / a)))⁻¹)
    (fun x ↦ by simp [Real.sinh_arsinh, mul_div_cancel₀ _ ha])
    (fun u ↦ by simp [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh])
    (Real.continuous_arsinh.comp (continuous_id.div_const a))
    ((continuous_const.mul (Real.continuous_cosh.comp
      (Real.continuous_arsinh.comp (continuous_id.div_const a)))).inv₀
        fun x ↦ mul_ne_zero ha (Real.cosh_pos _).ne')
    (hasDerivAt_arsinh_div a)
    (fun x ↦ inv_ne_zero (mul_ne_zero ha (Real.cosh_pos _).ne')) hP

/-- Weighted Jacobian identity under $x = a \sinh u$ (`a ≠ 0`). -/
theorem lintegral_norm_sq_comp_sinh_weight {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    ∫⁻ u : ℝ, ENNReal.ofReal
        (‖(((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u))‖ ^ 2) =
      ∫⁻ x : ℝ, ENNReal.ofReal (‖ψ x‖ ^ 2) := by
  symm
  refine (lintegral_image_bijective (fun u ↦ a * Real.sinh u) (fun x ↦ Real.arsinh (x / a))
    (fun u ↦ a * Real.cosh u)
    (fun u ↦ by simp [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh])
    (fun x ↦ by simp [Real.sinh_arsinh, mul_div_cancel₀ _ ha])
    (fun u ↦ (Real.hasDerivAt_sinh u).const_mul a)
    (fun x ↦ ENNReal.ofReal (‖ψ x‖ ^ 2))).trans (lintegral_congr fun u ↦ ?_)
  have h1 : ‖(((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u))‖ ^ 2 =
      |a * Real.cosh u| * ‖ψ (a * Real.sinh u)‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (by positivity), abs_mul, abs_of_pos (Real.cosh_pos u)]
  rw [h1, ENNReal.ofReal_mul (abs_nonneg _)]

private lemma aestronglyMeasurable_comp_sinh_iff {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    AEStronglyMeasurable ψ volume ↔
      AEStronglyMeasurable
        (fun u ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u)) volume := by
  have hw_cont : Continuous (fun u : ℝ ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul Real.continuous_cosh).sqrt)
  constructor
  · intro hψ
    exact hw_cont.aestronglyMeasurable.mul
      ⟨fun u ↦ hψ.aemeasurable.mk ψ (a * Real.sinh u),
        (hψ.aemeasurable.measurable_mk.comp
          (continuous_const.mul Real.continuous_sinh).measurable).stronglyMeasurable,
        ae_comp_sinh ha hψ.aemeasurable.ae_eq_mk⟩
  · intro hφ
    have hcomp : AEStronglyMeasurable (fun u ↦ ψ (a * Real.sinh u)) volume := by
      refine ((hw_cont.inv₀ fun u ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
        (mul_pos (abs_pos.2 ha) (Real.cosh_pos u))).ne').aestronglyMeasurable.mul
        hφ).congr (Eventually.of_forall fun u ↦ ?_)
      have hnz : ((√(|a| * Real.cosh u) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos u))).ne'
      dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    let g := hcomp.aemeasurable.mk (fun u ↦ ψ (a * Real.sinh u))
    refine ⟨fun x ↦ g (Real.arsinh (x / a)), (hcomp.aemeasurable.measurable_mk.comp
      (Real.continuous_arsinh.comp (continuous_id.div_const a)).measurable).stronglyMeasurable,
      (ae_comp_arsinh ha hcomp.aemeasurable.ae_eq_mk).mono fun x hx ↦ ?_⟩
    dsimp only [g] at hx ⊢; rw [← hx, Real.sinh_arsinh, mul_div_cancel₀ _ ha]

private lemma eLpNorm_two_eq_ofReal_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]

/-- `L²(ℝ)` membership equivalence under the unitary Liouville substitution $x = a \sinh u$
(`a ≠ 0`). -/
theorem memLp_two_comp_sinh_weight_iff {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    MemLp ψ 2 volume ↔
      MemLp (fun u ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u)) 2 volume := by
  have heq : ∀ (h1 : AEStronglyMeasurable ψ volume)
      (h2 : AEStronglyMeasurable (fun u ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ) *
        ψ (a * Real.sinh u)) volume),
      eLpNorm (fun u ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u)) 2 volume =
        eLpNorm ψ 2 volume := fun h1 h2 ↦ by
    rw [eLpNorm_two_eq_ofReal_sq h2, eLpNorm_two_eq_ofReal_sq h1,
      lintegral_norm_sq_comp_sinh_weight ha]
  constructor
  · intro hψ
    have h2 := (aestronglyMeasurable_comp_sinh_iff ha ψ).1 hψ.aestronglyMeasurable
    change eLpNorm _ 2 volume < ⊤; rw [heq hψ.aestronglyMeasurable h2]; exact hψ.eLpNorm_lt_top
  · intro hφ
    have h1 := (aestronglyMeasurable_comp_sinh_iff ha ψ).2 hφ.aestronglyMeasurable
    change eLpNorm _ 2 volume < ⊤; rw [← heq h1 hφ.aestronglyMeasurable]; exact hφ.eLpNorm_lt_top

private lemma memLp_sinhLiouvilleFun {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (sinhLiouvilleFun a ψ) 2 volume := (memLp_two_comp_sinh_weight_iff ha ψ).1 hψ

private def sinhLiouvilleInvFun (a : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((√(|a| * Real.cosh (Real.arsinh (x / a))) : ℝ) : ℂ)⁻¹ * φ (Real.arsinh (x / a))

private lemma memLp_two_sinhLiouvilleInvFun {a : ℝ} (ha : a ≠ 0) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) : MemLp (sinhLiouvilleInvFun a φ) 2 volume := by
  refine (memLp_two_comp_sinh_weight_iff ha (sinhLiouvilleInvFun a φ)).2 (hφ.ae_eq ?_)
  refine Eventually.of_forall fun u ↦ ?_
  have hnz : ((√(|a| * Real.cosh u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos u))).ne'
  dsimp only [sinhLiouvilleInvFun]
  rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]

private def sinhLiouvilleFwd {a : ℝ} (ha : a ≠ 0)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_sinhLiouvilleFun ha (Lp.memLp f)).toLp (sinhLiouvilleFun a (f : ℝ → ℂ))

private def sinhLiouvilleBwd {a : ℝ} (ha : a ≠ 0)
    (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_sinhLiouvilleInvFun ha (Lp.memLp g)).toLp (sinhLiouvilleInvFun a (g : ℝ → ℂ))

/-- Canonical unitary equivalence `Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume` induced by
$\Phi_a(\psi)(u) = \sqrt{|a|\cosh u}\,\psi(a\sinh u)$ (`a ≠ 0`). -/
def sinhLiouvilleUnitary {a : ℝ} (ha : a ≠ 0) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) where
  toFun := sinhLiouvilleFwd ha
  invFun := sinhLiouvilleBwd ha
  map_add' f g := by
    refine (MemLp.toLp_congr _ _ ((ae_comp_sinh ha (Lp.coeFn_add f g)).mono fun u hu ↦ ?_)).trans
      (MemLp.toLp_add _ _)
    dsimp only [Pi.add_apply, sinhLiouvilleFun]; rw [hu, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine (MemLp.toLp_congr _ _ ((ae_comp_sinh ha (Lp.coeFn_smul c f)).mono fun u hu ↦ ?_)).trans
      (MemLp.toLp_const_smul _ _)
    simp only [Pi.smul_apply, smul_eq_mul, sinhLiouvilleFun, RingHom.id_apply, hu]; ring
  left_inv f := by
    refine Lp.ext ?_
    have h1 := (memLp_two_sinhLiouvilleInvFun ha (Lp.memLp (sinhLiouvilleFwd ha f))).coeFn_toLp
    have h2 := (memLp_sinhLiouvilleFun ha (Lp.memLp f)).coeFn_toLp
    filter_upwards [h1, ae_comp_arsinh ha h2] with x hx1 hx2
    dsimp only [sinhLiouvilleBwd, sinhLiouvilleFwd, sinhLiouvilleInvFun] at *
    rw [hx1, hx2, sinhLiouvilleFun_apply, Real.sinh_arsinh, mul_div_cancel₀ _ ha]
    have hnz : ((√(|a| * Real.cosh (Real.arsinh (x / a))) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos _))).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  right_inv g := by
    refine Lp.ext ?_
    have h1 := (memLp_sinhLiouvilleFun ha (Lp.memLp (sinhLiouvilleBwd ha g))).coeFn_toLp
    have h2 := (memLp_two_sinhLiouvilleInvFun ha (Lp.memLp g)).coeFn_toLp
    filter_upwards [h1, ae_comp_sinh ha h2] with u hu1 hu2
    dsimp only [sinhLiouvilleBwd, sinhLiouvilleFwd, sinhLiouvilleInvFun] at *
    rw [hu1, sinhLiouvilleFun_apply, hu2]
    have hnz : ((√(|a| * Real.cosh u) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos u))).ne'
    rw [mul_div_cancel_left₀ _ ha, Real.arsinh_sinh, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  norm_map' f := by
    change ‖(memLp_sinhLiouvilleFun ha (Lp.memLp f)).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have h1 := (Lp.memLp f).aestronglyMeasurable
    have h2 := (aestronglyMeasurable_comp_sinh_iff ha (f : ℝ → ℂ)).1 h1
    congr 1; rw [sinhLiouvilleFun_def, eLpNorm_two_eq_ofReal_sq h2, eLpNorm_two_eq_ofReal_sq h1]
    congr 1; exact lintegral_norm_sq_comp_sinh_weight ha (f : ℝ → ℂ)

/-- Almost-everywhere evaluation of `sinhLiouvilleUnitary ha f`. -/
theorem coeFn_sinhLiouvilleUnitary {a : ℝ} (ha : a ≠ 0)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (sinhLiouvilleUnitary ha f : ℝ → ℂ) =ᵐ[volume] sinhLiouvilleFun a (f : ℝ → ℂ) :=
  (memLp_sinhLiouvilleFun ha (Lp.memLp f)).coeFn_toLp

private lemma memLp_const_mul_iff {c : ℂ} (hc : c ≠ 0) (f : ℝ → ℂ) :
    MemLp f 2 volume ↔ MemLp (fun u ↦ c * f u) 2 volume :=
  ⟨fun h ↦ h.const_smul c, fun h ↦ (h.const_smul c⁻¹).ae_eq (Eventually.of_forall fun u ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])⟩

/-- `L²(ℝ)` membership equivalence for Form I Liouville transform. -/
theorem memLp_two_form1_iff {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    MemLp ψ 2 volume ↔ MemLp (fun u ↦ (√(Real.cosh u) : ℂ) * ψ (a * Real.sinh u)) 2 volume := by
  have hc : (√|a| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (abs_pos.2 ha)).ne'
  rw [memLp_two_comp_sinh_weight_iff ha ψ, ← sinhLiouvilleFun_def, liouville1_fn_eq a ψ]
  exact (memLp_const_mul_iff hc _).symm

/-- `L²(ℝ)` membership equivalence for Form II Liouville transform. -/
theorem memLp_two_form2_iff {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    MemLp ψ 2 volume ↔
      MemLp (fun u ↦ ((((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ψ (a * Real.sinh u)) 2 volume := by
  have hfn : (fun u ↦ ((((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ψ (a * Real.sinh u)) = fun u ↦ ((√(|a| * Real.cosh u) : ℝ) : ℂ) * ψ (a * Real.sinh u) := by
    ext u; rw [rpow_quarter_at_sinh]
  rw [hfn]; exact memLp_two_comp_sinh_weight_iff ha ψ

/-- `L²(ℝ)` membership equivalence for Form III Liouville transform. -/
theorem memLp_two_form3_iff {a : ℝ} (ha : a ≠ 0) (ψ : ℝ → ℂ) :
    MemLp ψ 2 volume ↔
      MemLp (fun u ↦ ((Real.cosh u ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ψ (a * Real.sinh u)) 2 volume := by
  have hc : (√|a| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (abs_pos.2 ha)).ne'
  rw [memLp_two_comp_sinh_weight_iff ha ψ, ← sinhLiouvilleFun_def, liouville3_fn_eq a ψ]
  exact (memLp_const_mul_iff hc _)

end L2UnitaryEquivalence

section PotentialBoundsAndConfinement

private lemma tanh_sq_lt_one (u : ℝ) : Real.tanh u ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one (Real.tanh u)).2 (Real.abs_tanh_lt_one u)

/-- Evenness of `potentialV I a`. -/
theorem potentialV_neg (I : Fin 3) (a u : ℝ) : potentialV I a (-u) = potentialV I a u := by
  fin_cases I <;>
    simp [potentialV1_apply, potentialV2_apply, potentialV3_apply, Real.tanh_neg, Real.sinh_neg]

/-- Values of the three effective potentials at `u = 0` (`article2-v5.tex:678`, `fig:4`, plotted
with $a = \sqrt{2}$ in v2). -/
theorem potentialV_zero_vals (a : ℝ) :
    potentialV1 a 0 = -1 / 2 ∧ potentialV2 a 0 = 0 ∧ potentialV3 a 0 = -1 / 2 := by
  simp [potentialV1_apply, potentialV2_apply, potentialV3_apply]

/-- Pairwise comparison (`article2-v5.tex:678`, `fig:4`): `V₁(u) ≤ V₃(u)`. -/
theorem potentialV1_le_potentialV3 (a u : ℝ) : potentialV1 a u ≤ potentialV3 a u := by
  rw [potentialV1_apply, potentialV3_apply]; linarith [sq_nonneg (Real.tanh u)]

/-- Pairwise comparison (`article2-v5.tex:678`, `fig:4`): `V₁(u) < V₂(u)`. -/
theorem potentialV1_lt_potentialV2 (a u : ℝ) : potentialV1 a u < potentialV2 a u := by
  rw [potentialV1_apply, potentialV2_apply]; linarith [sq_nonneg (Real.tanh u)]

/-- Crossing locus (`article2-v5.tex:678`, `fig:4`): `V₂(u) < V₃(u)` iff `2 / 3 < tanh² u`. -/
theorem potentialV2_lt_potentialV3_iff (a u : ℝ) :
    potentialV2 a u < potentialV3 a u ↔ 2 / 3 < Real.tanh u ^ 2 := by
  rw [potentialV2_apply, potentialV3_apply]; constructor <;> intro h <;> linarith

/-- Uniform difference bound (`article2-v5.tex:678, 684`, `fig:4`): `|V_I(u) - V_J(u)| ≤ 1`. -/
theorem abs_potentialV_sub_le_one (I J : Fin 3) (a u : ℝ) :
    |potentialV I a u - potentialV J a u| ≤ 1 := by
  have ht0 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
  have ht1 : Real.tanh u ^ 2 < 1 := tanh_sq_lt_one u
  fin_cases I <;> fin_cases J <;>
    simp only [Fin.reduceFinMk, potentialV_zero, potentialV_one, potentialV_two,
      potentialV1_apply, potentialV2_apply, potentialV3_apply] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- Uniform lower bound `-(3 / 4) ≤ potentialV I a u`. -/
theorem neg_three_fourths_le_potentialV (I : Fin 3) (a u : ℝ) :
    -(3 / 4 : ℝ) ≤ potentialV I a u := by
  have ht0 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
  have ht1 : Real.tanh u ^ 2 < 1 := tanh_sq_lt_one u
  have hs0 : 0 ≤ a ^ 4 * Real.sinh u ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  fin_cases I <;>
    simp only [Fin.reduceFinMk, potentialV_zero, potentialV_one, potentialV_two,
      potentialV1_apply, potentialV2_apply, potentialV3_apply] <;> linarith

/-- Constant asymptotic difference `V₁(u) - V₂(u) → -3 / 4` as `u → +∞`. -/
theorem tendsto_potentialV1_sub_potentialV2_atTop (a : ℝ) :
    Tendsto (fun u ↦ potentialV1 a u - potentialV2 a u) atTop (𝓝 (-3 / 4)) := by
  have hfn : (fun u ↦ potentialV1 a u - potentialV2 a u) =
      fun u ↦ -1 / 2 - (1 / 4) * Real.tanh u ^ 2 := by
    ext u; rw [potentialV1_apply, potentialV2_apply]; ring
  rw [hfn, show (-3 / 4 : ℝ) = -1 / 2 - (1 / 4) * 1 ^ 2 by norm_num]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.tendsto_tanh_atTop.pow 2))

/-- Constant asymptotic difference `V₁(u) - V₂(u) → -3 / 4` as `u → -∞`. -/
theorem tendsto_potentialV1_sub_potentialV2_atBot (a : ℝ) :
    Tendsto (fun u ↦ potentialV1 a u - potentialV2 a u) atBot (𝓝 (-3 / 4)) :=
  ((tendsto_potentialV1_sub_potentialV2_atTop a).comp tendsto_neg_atBot_atTop).congr fun u ↦ by
    dsimp only [Function.comp_apply]
    rw [← potentialV_zero, ← potentialV_one, potentialV_neg, potentialV_neg]

/-- Constant asymptotic difference `V₃(u) - V₂(u) → 1 / 4` as `u → +∞`. -/
theorem tendsto_potentialV3_sub_potentialV2_atTop (a : ℝ) :
    Tendsto (fun u ↦ potentialV3 a u - potentialV2 a u) atTop (𝓝 (1 / 4)) := by
  have hfn : (fun u ↦ potentialV3 a u - potentialV2 a u) =
      fun u ↦ -1 / 2 + (3 / 4) * Real.tanh u ^ 2 := by
    ext u; rw [potentialV3_apply, potentialV2_apply]; ring
  rw [hfn, show (1 / 4 : ℝ) = -1 / 2 + (3 / 4) * 1 ^ 2 by norm_num]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_tanh_atTop.pow 2))

/-- Constant asymptotic difference `V₃(u) - V₂(u) → 1 / 4` as `u → -∞`. -/
theorem tendsto_potentialV3_sub_potentialV2_atBot (a : ℝ) :
    Tendsto (fun u ↦ potentialV3 a u - potentialV2 a u) atBot (𝓝 (1 / 4)) :=
  ((tendsto_potentialV3_sub_potentialV2_atTop a).comp tendsto_neg_atBot_atTop).congr fun u ↦ by
    dsimp only [Function.comp_apply]
    rw [← potentialV_two, ← potentialV_one, potentialV_neg, potentialV_neg]

private lemma tendsto_exp_two_abs_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp (2 * |u|)) atTop atTop :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [abs_of_nonneg hu])

/-- Exponential asymptotic growth (`article2-v5.tex:685`, $e^{2|u|}$):
`V_I(u) / ((a^4 / 4) * exp (2 |u|)) → 1` as `u → +∞` (`a ≠ 0`). -/
theorem tendsto_potentialV_div_exp_atTop (I : Fin 3) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun u ↦ potentialV I a u / ((a ^ 4 / 4) * Real.exp (2 * |u|))) atTop (𝓝 1) := by
  have ha4 : 0 < a ^ 4 / 4 := by positivity
  have hrem : Tendsto
      (fun u ↦ (potentialV I a u - potentialV2 a u) / ((a ^ 4 / 4) * Real.exp (2 * |u|)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_exp_two_abs_atTop.const_mul_atTop ha4)))
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha4 (Real.exp_pos _)), ← one_div]
    gcongr; exact abs_potentialV_sub_le_one I 1 a u
  have hv2 : Tendsto (fun u ↦ potentialV2 a u / ((a ^ 4 / 4) * Real.exp (2 * |u|)))
      atTop (𝓝 1) := by
    have he2 : Tendsto (fun u : ℝ ↦ Real.exp (-(2 * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
    have hlim : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-(2 * u))) ^ 2) atTop (𝓝 1) := by
      convert (tendsto_const_nhds.sub he2).pow 2; norm_num
    refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    have hsinh : Real.sinh u = Real.exp u * (1 - Real.exp (-(2 * u))) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show u + -(2 * u) = -u by ring]
    have hex2 : Real.exp u ^ 2 = Real.exp (2 * u) := by
      rw [sq, ← Real.exp_add, show u + u = 2 * u by ring]
    dsimp only; rw [potentialV2_apply, abs_of_nonneg hu, hsinh]
    have hne : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
    have hex : Real.exp (2 * u) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_pow, mul_pow, hex2]; field_simp [hne, hex]; ring
  have hsum := hv2.add hrem; rw [add_zero] at hsum; exact hsum.congr fun u ↦ by ring

/-- Exponential asymptotic growth (`article2-v5.tex:685`, $e^{2|u|}$):
`V_I(u) / ((a^4 / 4) * exp (2 |u|)) → 1` as `u → -∞` (`a ≠ 0`). -/
theorem tendsto_potentialV_div_exp_atBot (I : Fin 3) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun u ↦ potentialV I a u / ((a ^ 4 / 4) * Real.exp (2 * |u|))) atBot (𝓝 1) :=
  ((tendsto_potentialV_div_exp_atTop I ha).comp tendsto_neg_atBot_atTop).congr fun u ↦ by
    dsimp only [Function.comp_apply]; rw [potentialV_neg, abs_neg]

/-- Coercivity of `potentialV I a` at `+∞` (`a ≠ 0`). -/
theorem tendsto_potentialV_atTop (I : Fin 3) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (potentialV I a) atTop atTop := by
  have ha4 : 0 < a ^ 4 / 4 := by positivity
  exact ((tendsto_potentialV_div_exp_atTop I ha).pos_mul_atTop zero_lt_one
    (tendsto_exp_two_abs_atTop.const_mul_atTop ha4)).congr fun u ↦
      div_mul_cancel₀ _ (mul_pos ha4 (Real.exp_pos _)).ne'

/-- Coercivity of `potentialV I a` at `-∞` (`a ≠ 0`). -/
theorem tendsto_potentialV_atBot (I : Fin 3) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (potentialV I a) atBot atTop :=
  ((tendsto_potentialV_atTop I ha).comp tendsto_neg_atBot_atTop).congr fun u ↦ by
    dsimp only [Function.comp_apply]; exact potentialV_neg I a u

private lemma continuous_potentialV (I : Fin 3) (a : ℝ) : Continuous (potentialV I a) := by
  have hth : Continuous Real.tanh := by
    rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'
  fin_cases I
  · exact (continuous_const.sub (continuous_const.mul (hth.pow 2))).add
      (continuous_const.mul (Real.continuous_sinh.pow 2))
  · exact continuous_const.mul (Real.continuous_sinh.pow 2)
  · exact (continuous_const.add (continuous_const.mul (hth.pow 2))).add
      (continuous_const.mul (Real.continuous_sinh.pow 2))

/-- For `a ≠ 0` and `c > 3 / 4`, `potentialV I a + c` is a `TauCeti.IsConfiningPotential`
on `(ℝ, volume)` with uniform lower bound `c - 3 / 4 > 0`. -/
theorem isConfiningPotential_potentialV_add_const (I : Fin 3) {a c : ℝ} (ha : a ≠ 0)
    (hc : 3 / 4 < c) :
    TauCeti.IsConfiningPotential (volume : Measure ℝ)
      (fun u ↦ potentialV I a u + c) (c - 3 / 4) := by
  refine TauCeti.IsConfiningPotential.of_continuous (sub_pos.2 hc)
    ((continuous_potentialV I a).add continuous_const)
    (fun u ↦ by linarith [neg_three_fourths_le_potentialV I a u]) ?_
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_potentialV_atTop I ha).eventually (eventually_ge_atTop (M - c)))
  refine Filter.mem_cocompact.2 ⟨Metric.closedBall (0 : ℝ) (max R 0),
    isCompact_closedBall _ _, fun u hu ↦ ?_⟩
  have hgt : max R 0 < |u| := by simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using hu
  have hle : potentialV I a |u| ≥ M - c := hR |u| ((le_max_left R 0).trans hgt.le)
  change M ≤ potentialV I a u + c
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hle; linarith
  · rw [abs_of_nonpos hu0, potentialV_neg] at hle; linarith

section ConfinedCompactness

open TopologicalSpace
open TauCeti (ConfinedH1 IsConfiningPotential W1p coeFn_extendByZeroLpₗᵢ extendByZeroLpₗᵢ)
open TauCeti.ConfinedH1 (ae_of_restrict_top coeFn_lpTopₗᵢ lpTopₗᵢ
  norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq toLpL toLpL_apply_ae toW1p toW1pL
  toW1pL_apply weightedValue weightedValue_apply_ae)

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private def ballValRes (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    W1p μ ⊤ 2 →L[ℝ] Lp ℝ 2 (μ.restrict (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E)) :=
  (W1p.valueL (mu := μ) (Omega := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩) (p := 2)).comp
    (W1p.restrictL (le_top : (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E) ≤ ⊤))

private def ballExt (μ : Measure E) (R : ℝ) :
    Lp ℝ 2 (μ.restrict (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ : Opens E)) →L[ℝ]
      Lp ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E)) :=
  (extendByZeroLpₗᵢ ℝ μ Metric.isOpen_ball.measurableSet.nullMeasurableSet
    (subset_univ _)).toContinuousLinearMap

private def ballApprox (μ : Measure E) [μ.IsAddHaarMeasure] (V : E → ℝ) {a₀ : ℝ}
    [IsConfiningPotential μ V a₀] (R : ℝ) : ConfinedH1 μ V →L[ℝ] Lp ℝ 2 μ :=
  (lpTopₗᵢ μ 2).toContinuousLinearMap.comp
    ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V)))

private theorem isCompactOperator_ballApprox {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ}
    {a₀ : ℝ} [IsConfiningPotential μ V a₀] (R : ℝ) :
    IsCompactOperator (ballApprox μ V R) := by
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure ((B : Opens E) : Set E)) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have h1 : IsCompactOperator ((ballValRes μ R).comp (toW1pL μ V)) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (W1p.isCompactOperator_valueL_restrictL (mu := μ) (Omega := ⊤) (V := B) (p := 2)
      hVc (subset_univ _)).comp_clm (toW1pL μ V)
  have h2 : IsCompactOperator ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V))) := by
    rw [ContinuousLinearMap.coe_comp]; exact h1.clm_comp (ballExt μ R)
  change IsCompactOperator ((lpTopₗᵢ μ 2).toContinuousLinearMap.comp
    ((ballExt μ R).comp ((ballValRes μ R).comp (toW1pL μ V))))
  rw [ContinuousLinearMap.coe_comp]; exact h2.clm_comp (lpTopₗᵢ μ 2).toContinuousLinearMap

private theorem ballApprox_apply_ae {μ : Measure E} [μ.IsAddHaarMeasure] {V : E → ℝ}
    {a₀ : ℝ} [IsConfiningPotential μ V a₀] (R : ℝ) (u : ConfinedH1 μ V) :
    (ballApprox μ V R u : E → ℝ) =ᵐ[μ] (Metric.ball (0 : E) R).indicator (W1p.value (toW1p u)) := by
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hres : (ballValRes μ R (toW1p u) : E → ℝ) =ᵐ[μ.restrict B]
      (W1p.value (toW1p u) : E → ℝ) := by
    dsimp only [ballValRes]; rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    exact W1p.value_restrictL_ae (le_top : B ≤ ⊤) (toW1p u)
  have hind : (ballExt μ R (ballValRes μ R (toW1p u)) : E → ℝ) =ᵐ[μ]
      (Metric.ball (0 : E) R).indicator (W1p.value (toW1p u)) :=
    Filter.EventuallyEq.trans
      (ae_of_restrict_top (coeFn_extendByZeroLpₗᵢ ℝ
        Metric.isOpen_ball.measurableSet.nullMeasurableSet (subset_univ _)
        (ballValRes μ R (toW1p u))))
      ((ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).1 hres)
  have heval : ballApprox μ V R u = lpTopₗᵢ μ 2 (ballExt μ R (ballValRes μ R (toW1p u))) := by
    dsimp only [ballApprox]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, toW1pL_apply]; rfl
  rw [heval]; exact (coeFn_lpTopₗᵢ _).trans hind

private theorem isCompactOperator_confinedH1_toLpL {μ : Measure E} [μ.IsAddHaarMeasure]
    {V : E → ℝ} {a₀ : ℝ} [hV : IsConfiningPotential μ V a₀] :
    IsCompactOperator (toLpL μ V) := by
  choose R hR using fun n : ℕ ↦ hV.coercive ((n : ℝ) + 1)
  have hnorm_le (n : ℕ) : ‖toLpL μ V - ballApprox μ V (R n)‖ ≤ √(((n : ℝ) + 1)⁻¹) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_apply, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (inv_nonneg.2 hn.le)]
    have hmul : ((n : ℝ) + 1) * ‖toLpL μ V u - ballApprox μ V (R n) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hle : ((n : ℝ) + 1) * ‖toLpL μ V u - ballApprox μ V (R n) u‖ ^ 2 ≤
          ‖weightedValue u‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
          ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq.const_mul _)
          (Lp.memLp _).norm.integrable_sq ?_
        filter_upwards [Lp.coeFn_sub (toLpL μ V u) (ballApprox μ V (R n) u), toLpL_apply_ae u,
          ballApprox_apply_ae (R n) u, weightedValue_apply_ae u, hR n, hV.ae_nonneg]
          with x hsub htl hba hw hRn hVx
        rw [hsub, Pi.sub_apply, htl, hba, hw, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
          mul_pow, Real.sq_sqrt hVx]
        by_cases hx : x ∈ Metric.ball (0 : E) (R n)
        · simp only [indicator_of_mem hx, sub_self, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg hVx (sq_nonneg _)
        · rw [indicator_of_notMem hx, sub_zero]
          exact mul_le_mul_of_nonneg_right
            (hRn (by simpa [Metric.mem_ball, dist_zero_right] using hx)) (sq_nonneg _)
      rw [norm_sq_eq_norm_gradient_sq_add_norm_weightedValue_sq]
      linarith [sq_nonneg ‖W1p.gradient (toW1p u)‖]
    have hdiv := div_le_div_of_nonneg_right hmul hn.le
    rwa [mul_div_cancel_left₀ _ hn.ne', div_eq_inv_mul] at hdiv
  have htend : Tendsto (fun n ↦ ballApprox μ V (R n)) atTop (𝓝 (toLpL μ V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev (ballApprox μ V (R n)) (toLpL μ V)).le.trans (hnorm_le n)) ?_
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun n ↦ isCompactOperator_ballApprox (R n))

end ConfinedCompactness

/-- Confined Rellich--Kondrachov compactness of the weighted Sobolev embedding:
`ConfinedH1 volume (V_I + c) →L[ℝ] L²(ℝ)` is compact for `a ≠ 0` and `c > 3 / 4`. -/
theorem isCompactOperator_toLpL_potentialV_add_const (I : Fin 3) {a c : ℝ} (ha : a ≠ 0)
    (hc : 3 / 4 < c) :
    IsCompactOperator
      (@TauCeti.ConfinedH1.toLpL ℝ _ _ _ _ _ (volume : Measure ℝ) _
        (fun u ↦ potentialV I a u + c) (c - 3 / 4)
        (isConfiningPotential_potentialV_add_const I ha hc)) :=
  @isCompactOperator_confinedH1_toLpL ℝ _ _ _ _ _ (volume : Measure ℝ) _
    (fun u ↦ potentialV I a u + c) (c - 3 / 4)
    (isConfiningPotential_potentialV_add_const I ha hc)

end PotentialBoundsAndConfinement

section AsymptoticDecayAndWaveUInf

private lemma hasDerivAt_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (u : ℝ) :
    HasDerivAt (fun t ↦ φ t ^ 2) (2 * φ u * deriv φ u) u :=
  ((hφ.differentiable (by norm_num) u).hasDerivAt.fun_pow 2).congr_deriv (by ring)

private lemma hasDerivAt_deriv_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (u : ℝ) :
    HasDerivAt (deriv (fun t ↦ φ t ^ 2)) (2 * deriv φ u ^ 2 + 2 * φ u * deriv (deriv φ) u) u := by
  rw [show deriv (fun t ↦ φ t ^ 2) = fun t ↦ 2 * φ t * deriv φ t from
    funext fun t ↦ (hasDerivAt_sq hφ t).deriv]
  exact (((hφ.differentiable (by norm_num) u).hasDerivAt.const_mul 2).fun_mul
    (hφ.deriv'.differentiable one_ne_zero u).hasDerivAt).congr_deriv (by ring)

private lemma deriv_deriv_sq_ge {φ q : ℝ → ℝ} {R : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u) {u : ℝ}
    (hu : R ≤ u) : φ u ^ 2 ≤ deriv (deriv (fun t ↦ φ t ^ 2)) u := by
  rw [(hasDerivAt_deriv_sq hφ u).deriv, hq_eq u hu]
  nlinarith [sq_nonneg (deriv φ u), sq_nonneg (φ u), hq_ge u hu]

private lemma mvt_sq_lower_bound {φ q : ℝ → ℝ} {R : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u) {u t : ℝ}
    (hu : R ≤ u) (hut : u ≤ t) :
    φ u ^ 2 + deriv (fun s ↦ φ s ^ 2) u * (t - u) ≤ φ t ^ 2 := by
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun s ↦ φ s ^ 2
    have hg1 : Differentiable ℝ g := fun s ↦ (hasDerivAt_sq hφ s).differentiableAt
    have hg'1 : Differentiable ℝ (deriv g) := fun s ↦ (hasDerivAt_deriv_sq hφ s).differentiableAt
    have hmono : MonotoneOn (deriv g) (Set.Ici R) :=
      monotoneOn_of_deriv_nonneg (convex_Ici R) hg'1.continuous.continuousOn
        hg'1.differentiableOn fun s hs ↦
          (sq_nonneg (φ s)).trans (deriv_deriv_sq_ge hφ hq_eq hq_ge (_root_.interior_subset hs))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      hg1.continuous.continuousOn fun x _ ↦ (hg1 x).hasDerivAt
    have hle := hmono hu (hu.trans hc.1.le) hc.1.le
    rw [hslope] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.2 hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul; linarith

private lemma deriv_sq_nonpos_of_bdd {φ q : ℝ → ℝ} {R M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hbdd : ∀ u ≥ R, |φ u| ≤ M) {u : ℝ} (hu : R ≤ u) : deriv (fun t ↦ φ t ^ 2) u ≤ 0 := by
  by_contra hpos; push Not at hpos
  let d : ℝ := deriv (fun s ↦ φ s ^ 2) u
  let t : ℝ := max u (u + (M ^ 2 + 1) / d)
  have hut : u ≤ t := le_max_left u (u + (M ^ 2 + 1) / d)
  have hmvt := mvt_sq_lower_bound hφ hq_eq hq_ge hu hut
  have hgt : φ t ^ 2 ≤ M ^ 2 := by
    have := abs_le.1 (hbdd t (hu.trans hut)); nlinarith [abs_nonneg (φ t)]
  have h1 : (M ^ 2 + 1) / d ≤ t - u := by
    have := le_max_right u (u + (M ^ 2 + 1) / d); linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_div_cancel₀ _ hpos.ne'] at hmul
  linarith [sq_nonneg (φ u)]

private lemma deriv_sq_add_sq_nonpos_of_bdd {φ q : ℝ → ℝ} {R M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hbdd : ∀ u ≥ R, |φ u| ≤ M) {u : ℝ} (hu : R ≤ u) :
    deriv (fun t ↦ φ t ^ 2) u + φ u ^ 2 ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ φ t ^ 2
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) * (deriv g t + g t)
  have hg1 : ∀ t, HasDerivAt g (deriv g t) t := fun t ↦
    (hasDerivAt_sq hφ t).congr_deriv (hasDerivAt_sq hφ t).deriv.symm
  have hh : ∀ t, HasDerivAt h (Real.exp (-t) * (deriv (deriv g) t - g t)) t := fun t ↦ by
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
    refine (he.fun_mul ((hasDerivAt_deriv_sq hφ t).fun_add (hg1 t))).congr_deriv ?_
    rw [(hasDerivAt_deriv_sq hφ t).deriv]; ring
  have hmono : MonotoneOn h (Set.Ici R) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R) (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh t).deriv]
        exact mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.2 (deriv_deriv_sq_ge hφ hq_eq hq_ge (_root_.interior_subset ht)))
  by_contra hpos; push Not at hpos
  have hh0 : 0 < h u := mul_pos (Real.exp_pos _) hpos
  let t : ℝ := max u (Real.log ((M ^ 2 + 1) / h u))
  have hut : u ≤ t := le_max_left _ _
  have hRt : R ≤ t := hu.trans hut
  have hex_mul : h u * Real.exp t ≤ deriv g t + g t := calc
    h u * Real.exp t ≤ h t * Real.exp t := mul_le_mul_of_nonneg_right (hmono hu hRt hut)
      (Real.exp_pos t).le
    _ = Real.exp (-t) * Real.exp t * (deriv g t + g t) := by dsimp only [h]; ring
    _ = deriv g t + g t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hg't := deriv_sq_nonpos_of_bdd hφ hq_eq hq_ge hbdd hRt
  have hgt : g t ≤ M ^ 2 := by
    have := abs_le.1 (hbdd t hRt); dsimp only [g]; nlinarith [abs_nonneg (φ t)]
  have harg : 0 < (M ^ 2 + 1) / h u := div_pos (by positivity) hh0
  have hlog : (M ^ 2 + 1) / h u ≤ Real.exp t := calc
    (M ^ 2 + 1) / h u = Real.exp (Real.log ((M ^ 2 + 1) / h u)) := (Real.exp_log harg).symm
    _ ≤ Real.exp t := Real.exp_le_exp.2 (le_max_right _ _)
  have hexp := mul_le_mul_of_nonneg_left hlog hh0.le
  rw [mul_div_cancel₀ _ hh0.ne'] at hexp; linarith

/-- Exponential decay bound for bounded $C^2$ solutions (`article2-v5.tex:687-714`):
if $\varphi'' = q\varphi$ with $q \ge 1$ and $|\varphi| \le M$ on $[R, \infty)$, then
$\varphi(u)^2 \le \varphi(R)^2 e^{-(u - R)}$ for all $u \ge R$. -/
theorem sq_le_exp_of_deriv_deriv_eq_mul_bdd {φ q : ℝ → ℝ} {R M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hbdd : ∀ u ≥ R, |φ u| ≤ M) {u : ℝ} (hu : R ≤ u) :
    φ u ^ 2 ≤ φ R ^ 2 * Real.exp (-(u - R)) := by
  let k : ℝ → ℝ := fun t ↦ Real.exp t * φ t ^ 2
  have hg1 : ∀ t, HasDerivAt (fun s ↦ φ s ^ 2) (deriv (fun s ↦ φ s ^ 2) t) t := fun t ↦
    (hasDerivAt_sq hφ t).congr_deriv (hasDerivAt_sq hφ t).deriv.symm
  have hk : ∀ t, HasDerivAt k (Real.exp t * (deriv (fun s ↦ φ s ^ 2) t + φ t ^ 2)) t :=
    fun t ↦ ((Real.hasDerivAt_exp t).fun_mul (hg1 t)).congr_deriv (by ring)
  have hant : AntitoneOn k (Set.Ici R) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R) (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hk t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (deriv_sq_add_sq_nonpos_of_bdd hφ hq_eq hq_ge hbdd (_root_.interior_subset ht))
  calc φ u ^ 2 = Real.exp (-u) * (Real.exp u * φ u ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-u) * (Real.exp R * φ R ^ 2) :=
        mul_le_mul_of_nonneg_left (hant (le_refl R) hu hu) (Real.exp_pos (-u)).le
    _ = φ R ^ 2 * Real.exp (-(u - R)) := by
        rw [mul_left_comm, ← mul_assoc, ← Real.exp_add, show R + -u = -(u - R) by ring, mul_comm]

/-- Integrability on `[0, ∞)` of `φ u ^ 2` for bounded solutions
(`sq_le_exp_of_deriv_deriv_eq_mul_bdd`). -/
theorem integrableOn_sq_of_deriv_deriv_eq_mul_bdd {φ q : ℝ → ℝ} {R M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hbdd : ∀ u ≥ R, |φ u| ≤ M) : IntegrableOn (fun u ↦ φ u ^ 2) (Set.Ici 0) := by
  have hcont : Continuous (fun u ↦ φ u ^ 2) := hφ.continuous.pow 2
  have hexp : IntegrableOn (fun u ↦ (φ R ^ 2 * Real.exp R) * Real.exp (-1 * u)) (Set.Ici R) :=
    IntegrableOn.mono_set
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (R - 1)).const_mul
        (φ R ^ 2 * Real.exp R))
      (Set.Ici_subset_Ioi.2 (by linarith))
  have htail : IntegrableOn (fun u ↦ φ u ^ 2) (Set.Ici R) := by
    refine hexp.mono' hcont.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ici).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbd := sq_le_exp_of_deriv_deriv_eq_mul_bdd hφ hq_eq hq_ge hbdd hu
    rwa [show -(u - R) = R + -1 * u by ring, Real.exp_add, ← mul_assoc] at hbd
  rcases le_or_gt R 0 with hR | hR
  · exact htail.mono_set (Set.Ici_subset_Ici.2 hR)
  · exact (hcont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := R) |>.union htail).mono_set
      fun u hu ↦ (le_or_gt u R).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ h.le)

private lemma tendsto_deriv_atTop_zero_of_monotone {φ : ℝ → ℝ} {R : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ'' : ∀ u ≥ R, 0 ≤ deriv (deriv φ) u) (hφ' : ∀ u ≥ R, deriv φ u ≤ 0)
    (hlim : Tendsto φ atTop (𝓝 0)) : Tendsto (deriv φ) atTop (𝓝 0) := by
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ'1 := hφ.deriv'.differentiable one_ne_zero
  have hmono : MonotoneOn (deriv φ) (Set.Ici R) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R) hφ'1.continuous.continuousOn
      hφ'1.differentiableOn fun t ht ↦ hφ'' t (_root_.interior_subset ht)
  have hlow : ∀ᶠ u in atTop, φ u - φ (u - 1) ≤ deriv φ u := by
    refine (eventually_ge_atTop (R + 1)).mono fun u hu ↦ ?_
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith : u - 1 < u)
      hφ1.continuous.continuousOn fun x _ ↦ (hφ1 x).hasDerivAt
    have hle := hmono (Set.mem_Ici.2 (by linarith [hξ.1])) (Set.mem_Ici.2 (by linarith)) hξ.2.le
    rw [hslope, sub_sub_cancel, div_one] at hle; exact hle
  have hshift : Tendsto (fun u ↦ φ (u - 1)) atTop (𝓝 0) :=
    (hlim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr fun u ↦ by
      dsimp only [Function.comp_apply]; rw [id_eq, ← sub_eq_add_neg]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.sub hshift)
    tendsto_const_nhds hlow ((eventually_ge_atTop R).mono fun u hu ↦ hφ' u hu)

private lemma tendsto_deriv_atTop_zero_of_sq_nonpos {φ q : ℝ → ℝ} {R : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hg' : ∀ u ≥ R, deriv (fun t ↦ φ t ^ 2) u ≤ 0) (hlim : Tendsto φ atTop (𝓝 0)) :
    Tendsto (deriv φ) atTop (𝓝 0) := by
  have hφ1 := hφ.differentiable (by norm_num)
  by_cases hzero : ∃ u₀ ≥ R, φ u₀ = 0
  · obtain ⟨u₀, hu₀, hφ0⟩ := hzero
    have hant : AntitoneOn (fun t ↦ φ t ^ 2) (Set.Ici R) :=
      antitoneOn_of_deriv_nonpos (convex_Ici R) (hφ1.continuous.pow 2).continuousOn
        (fun t _ ↦ (hasDerivAt_sq hφ t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ hg' t (_root_.interior_subset ht)
    have hvan : ∀ u ≥ u₀, φ u = 0 := fun u hu ↦ by
      have hle : φ u ^ 2 ≤ φ u₀ ^ 2 := hant hu₀ (hu₀.trans hu) hu
      rw [hφ0, zero_pow two_ne_zero] at hle
      exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop u₀).mono fun u hu ↦ ?_)
    have heq : φ =ᶠ[𝓝 u] 0 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Ioi u₀, Ioi_mem_nhds hu, fun t ht ↦ hvan t ht.le⟩
    simpa [deriv_const'] using heq.deriv_eq.symm
  · push Not at hzero
    rcases lt_or_gt_of_ne (hzero R (le_refl R)) with hneg | hpos
    · have hall : ∀ u ≥ R, φ u < 0 := fun u hu ↦ by
        by_contra hle; push Not at hle
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hu hφ1.continuous.continuousOn
          ⟨hneg.le, (lt_of_le_of_ne hle (hzero u hu).symm).le⟩
        exact hzero c hc.1 hc0
      let ψ : ℝ → ℝ := fun t ↦ -φ t
      have hψ : ContDiff ℝ 2 ψ := contDiff_neg.comp hφ
      have hdn : ∀ u, deriv (deriv ψ) u = -deriv (deriv φ) u := fun u ↦ by
        rw [show deriv ψ = fun t ↦ -deriv φ t from
          funext fun t ↦ (hφ1 t).hasDerivAt.fun_neg.deriv]
        exact (hφ.deriv'.differentiable one_ne_zero u).hasDerivAt.fun_neg.deriv
      have hneg_d := tendsto_deriv_atTop_zero_of_monotone hψ
        (fun u hu ↦ by
          rw [hdn u, hq_eq u hu]
          exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith [hq_ge u hu])
            (hall u hu).le))
        (fun u hu ↦ by
          have hsq := hg' u hu; rw [(hasDerivAt_sq hφ u).deriv] at hsq
          rw [(hφ1 u).hasDerivAt.fun_neg.deriv]
          exact neg_nonpos.2 (nonneg_of_mul_nonpos_right hsq (by linarith [hall u hu])))
        (by simpa [ψ] using hlim.neg)
      rw [show deriv φ = fun u ↦ -deriv ψ u from
        funext fun u ↦ by rw [(hφ1 u).hasDerivAt.fun_neg.deriv, neg_neg]]
      simpa using hneg_d.neg
    · have hall : ∀ u ≥ R, 0 < φ u := fun u hu ↦ by
        by_contra hle; push Not at hle
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu hφ1.continuous.continuousOn
          ⟨(lt_of_le_of_ne hle (hzero u hu)).le, hpos.le⟩
        exact hzero c hc.1 hc0
      exact tendsto_deriv_atTop_zero_of_monotone hφ
        (fun u hu ↦ by rw [hq_eq u hu]; exact mul_nonneg (by linarith [hq_ge u hu]) (hall u hu).le)
        (fun u hu ↦ by
          have hsq := hg' u hu; rw [(hasDerivAt_sq hφ u).deriv] at hsq
          exact nonpos_of_mul_nonpos_right hsq (by linarith [hall u hu])) hlim

/-- Decay of bounded $C^2$ solutions and their derivatives at `+∞`
(`article2-v5.tex:708`, `wave-u-bound`). -/
theorem tendsto_atTop_zero_of_deriv_deriv_eq_mul_bdd {φ q : ℝ → ℝ} {R M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u ≥ R, deriv (deriv φ) u = q u * φ u) (hq_ge : ∀ u ≥ R, 1 ≤ q u)
    (hbdd : ∀ u ≥ R, |φ u| ≤ M) : Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) := by
  have hlim_sq : Tendsto (fun u ↦ φ u ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop R).mono fun u hu ↦
        sq_le_exp_of_deriv_deriv_eq_mul_bdd hφ hq_eq hq_ge hbdd hu) ?_
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (-R) tendsto_id)).const_mul (φ R ^ 2)
    simpa [sub_eq_add_neg] using he.congr fun u ↦ by
      simp only [Function.comp_apply, id_eq]; ring_nf
  have hlim : Tendsto φ atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero φ).2
      (by simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hlim_sq.sqrt)
  refine ⟨hlim, tendsto_deriv_atTop_zero_of_sq_nonpos hφ hq_eq hq_ge
    (fun u hu ↦ deriv_sq_nonpos_of_bdd hφ hq_eq hq_ge hbdd hu) hlim⟩

/-- Decay of $C^2 \cap L^2(\mathbb{R})$ solutions and their derivatives at `+∞`
(`wave-u-bound`, `article2-v5.tex:687-714`, L708). -/
theorem tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp {φ q : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u, deriv (deriv φ) u = q u * φ u) (hq_ge : ∃ R, ∀ u ≥ R, 1 ≤ q u)
    (hmem : MemLp φ 2 volume) : Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hq_ge
  have hint : IntegrableOn (fun u ↦ φ u ^ 2) (Set.Ici R) :=
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem).congr
      (Eventually.of_forall fun u ↦ by simp) |>.integrableOn
  have hg' : ∀ u ≥ R, deriv (fun t ↦ φ t ^ 2) u ≤ 0 := fun u hu ↦ by
    by_contra hpos; push Not at hpos
    have hlow : ∀ t ∈ Set.Ici (u + 1), ‖deriv (fun s ↦ φ s ^ 2) u‖ ≤ φ t ^ 2 := fun t ht ↦ by
      have hmvt := mvt_sq_lower_bound (R := R) hφ (fun t _ ↦ hq_eq t) hR (u := u) (t := t)
        hu (by linarith [Set.mem_Ici.1 ht])
      have hle : deriv (fun s ↦ φ s ^ 2) u ≤ deriv (fun s ↦ φ s ^ 2) u * (t - u) :=
        le_mul_of_one_le_right hpos.le (by linarith [Set.mem_Ici.1 ht])
      rw [Real.norm_eq_abs, abs_of_pos hpos]; linarith [sq_nonneg (φ u)]
    have hc : IntegrableOn (fun _ : ℝ ↦ deriv (fun s ↦ φ s ^ 2) u) (Set.Ici (u + 1)) :=
      (hint.mono_set (Set.Ici_subset_Ici.2 (by linarith))).mono'
        aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ici).mono hlow)
    rcases (integrableOn_const_iff).1 hc with h0 | hvol
    · simp only [eNorm_eq_zero] at h0; exact hpos.ne' h0
    · rw [Real.volume_Ici] at hvol; exact hvol.ne rfl
  have hant : AntitoneOn (fun t ↦ φ t ^ 2) (Set.Ici R) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R) (hφ.continuous.pow 2).continuousOn
      (fun t _ ↦ (hasDerivAt_sq hφ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ hg' t (_root_.interior_subset ht)
  exact tendsto_atTop_zero_of_deriv_deriv_eq_mul_bdd hφ (fun u _ ↦ hq_eq u) hR
    fun u hu ↦ sq_le_sq.1 (hant (le_refl R) hu hu)

/-- Symmetric decay at `-∞` for $C^2 \cap L^2(\mathbb{R})$ solutions
(`article2-v5.tex:708`, `wave-u-bound`). -/
theorem tendsto_atBot_zero_of_deriv_deriv_eq_mul_memLp {φ q : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hq_eq : ∀ u, deriv (deriv φ) u = q u * φ u) (hq_ge : ∃ R, ∀ u ≤ R, 1 ≤ q u)
    (hmem : MemLp φ 2 volume) : Tendsto φ atBot (𝓝 0) ∧ Tendsto (deriv φ) atBot (𝓝 0) := by
  let ψ : ℝ → ℝ := fun u ↦ φ (-u)
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ'1 := hφ.deriv'.differentiable one_ne_zero
  have hdψ : deriv ψ = fun u ↦ -deriv φ (-u) := funext fun u ↦
    ((hφ1 (-u)).hasDerivAt.scomp u (hasDerivAt_id' u).neg).deriv.trans (by ring)
  have hd2ψ : ∀ u, deriv (deriv ψ) u = q (-u) * ψ u := fun u ↦ by
    have h0 : HasDerivAt (fun t ↦ deriv φ (-t)) (-deriv (deriv φ) (-u)) u :=
      ((hφ'1 (-u)).hasDerivAt.scomp u (hasDerivAt_id' u).neg).congr_deriv (by ring)
    rw [hdψ, h0.fun_neg.deriv, neg_neg, hq_eq (-u)]
  obtain ⟨R, hR⟩ := hq_ge
  obtain ⟨h1, h2⟩ := tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp (hφ.comp contDiff_neg) hd2ψ
    ⟨-R, fun u hu ↦ hR (-u) (by linarith)⟩
    (hmem.comp_measurePreserving (Measure.measurePreserving_neg volume))
  refine ⟨(h1.comp tendsto_neg_atBot_atTop).congr fun u ↦ by
      dsimp only [Function.comp_apply, ψ]; rw [neg_neg], ?_⟩
  have h2' : Tendsto (fun u ↦ -deriv φ (-u)) atTop (𝓝 0) := by rwa [← hdψ]
  have h2'' : Tendsto (fun u ↦ deriv φ (-u)) atTop (𝓝 0) := by
    simpa using h2'.neg
  exact (h2''.comp tendsto_neg_atBot_atTop).congr fun u ↦ by
    dsimp only [Function.comp_apply]; rw [neg_neg]

private lemma tendsto_complex_parts_zero {l : Filter ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (h1 : Tendsto (fun t ↦ (φ t).re) l (𝓝 0)) (h2 : Tendsto (deriv fun t ↦ (φ t).re) l (𝓝 0))
    (h3 : Tendsto (fun t ↦ (φ t).im) l (𝓝 0)) (h4 : Tendsto (deriv fun t ↦ (φ t).im) l (𝓝 0)) :
    Tendsto φ l (𝓝 0) ∧ Tendsto (deriv φ) l (𝓝 0) := by
  have hφ1 := hφ.differentiable (by norm_num)
  have hd_re : ∀ t, deriv (fun s ↦ (φ s).re) t = (deriv φ t).re := fun t ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
  have hd_im : ∀ t, deriv (fun s ↦ (φ s).im) t = (deriv φ t).im := fun t ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
  refine ⟨?_, ?_⟩
  · convert (Complex.continuous_ofReal.tendsto 0 |>.comp h1).add
      ((Complex.continuous_ofReal.tendsto 0 |>.comp h3).mul_const Complex.I) using 1
    · ext u; simp [Complex.re_add_im]
    · simp
  · convert (Complex.continuous_ofReal.tendsto 0 |>.comp (h2.congr hd_re)).add
      ((Complex.continuous_ofReal.tendsto 0 |>.comp (h4.congr hd_im)).mul_const Complex.I) using 1
    · ext u; simp [Complex.re_add_im]
    · simp

private lemma schrodingerODE_re_im_parts {I : Fin 3} {a E : ℝ} (ha : a ≠ 0) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hode : ∀ u, schrodingerODE (potentialV I a) E φ u = 0)
    (hmem : MemLp φ 2 volume) :
    (ContDiff ℝ 2 (fun u ↦ (φ u).re) ∧ ContDiff ℝ 2 (fun u ↦ (φ u).im)) ∧
      ((∀ u, deriv (deriv (fun t ↦ (φ t).re)) u = (potentialV I a u - E ^ 2) * (φ u).re) ∧
       (∀ u, deriv (deriv (fun t ↦ (φ t).im)) u = (potentialV I a u - E ^ 2) * (φ u).im)) ∧
      (MemLp (fun u ↦ (φ u).re) 2 volume ∧ MemLp (fun u ↦ (φ u).im) 2 volume) ∧
      ((∃ R, ∀ u ≥ R, 1 ≤ potentialV I a u - E ^ 2) ∧
       (∃ R, ∀ u ≤ R, 1 ≤ potentialV I a u - E ^ 2)) := by
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ'1 := hφ.deriv'.differentiable one_ne_zero
  have hd_re : deriv (fun t ↦ (φ t).re) = fun t ↦ (deriv φ t).re :=
    funext fun t ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
  have hd_im : deriv (fun t ↦ (φ t).im) = fun t ↦ (deriv φ t).im :=
    funext fun t ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
  have hd2_eq : ∀ u, deriv (deriv φ) u = ((potentialV I a u - E ^ 2 : ℝ) : ℂ) * φ u := fun u ↦ by
    have := hode u; rw [schrodingerODE_def] at this; exact eq_of_neg_add_eq_zero this
  have htop := eventually_atTop.1
    ((tendsto_potentialV_atTop I ha).eventually (eventually_ge_atTop (E ^ 2 + 1)))
  have hbot := eventually_atBot.1
    ((tendsto_potentialV_atBot I ha).eventually (eventually_ge_atTop (E ^ 2 + 1)))
  refine ⟨⟨(Complex.reCLM.contDiff.of_le le_top).comp hφ,
    (Complex.imCLM.contDiff.of_le le_top).comp hφ⟩, ⟨fun u ↦ ?_, fun u ↦ ?_⟩,
    ⟨Complex.reCLM.comp_memLp' hmem, Complex.imCLM.comp_memLp' hmem⟩,
    ⟨⟨htop.choose, fun u hu ↦ by linarith [htop.choose_spec u hu]⟩,
     ⟨hbot.choose, fun u hu ↦ by linarith [hbot.choose_spec u hu]⟩⟩⟩
  · have hd2_re : deriv (fun t ↦ (deriv φ t).re) u = (deriv (deriv φ) u).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hφ'1 u).hasDerivAt).deriv
    rw [hd_re, hd2_re, congrArg Complex.re (hd2_eq u), Complex.re_ofReal_mul]
  · have hd2_im : deriv (fun t ↦ (deriv φ t).im) u = (deriv (deriv φ) u).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hφ'1 u).hasDerivAt).deriv
    rw [hd_im, hd2_im, congrArg Complex.im (hd2_eq u), Complex.im_ofReal_mul]

/-- Complex $C^2 \cap L^2(\mathbb{R})$ solutions of `schrodingerODE (potentialV I a) E` decay with
their derivatives to `0` at `+∞` (`a ≠ 0`, `article2-v5.tex:708`, `wave-u-bound`). -/
theorem tendsto_atTop_zero_of_schrodingerODE_memLp {I : Fin 3} {a E : ℝ} (ha : a ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hode : ∀ u, schrodingerODE (potentialV I a) E φ u = 0)
    (hmem : MemLp φ 2 volume) : Tendsto φ atTop (𝓝 0) ∧ Tendsto (deriv φ) atTop (𝓝 0) := by
  obtain ⟨⟨hrc, hic⟩, ⟨hre_eq, him_eq⟩, ⟨hrm, him⟩, ⟨hr, _⟩⟩ :=
    schrodingerODE_re_im_parts ha hφ hode hmem
  obtain ⟨h1, h2⟩ := tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp hrc hre_eq hr hrm
  obtain ⟨h3, h4⟩ := tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp hic him_eq hr him
  exact tendsto_complex_parts_zero hφ h1 h2 h3 h4

/-- Complex $C^2 \cap L^2(\mathbb{R})$ solutions of `schrodingerODE (potentialV I a) E` decay with
their derivatives to `0` at `-∞` (`a ≠ 0`, `article2-v5.tex:708`, `wave-u-bound`). -/
theorem tendsto_atBot_zero_of_schrodingerODE_memLp {I : Fin 3} {a E : ℝ} (ha : a ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hode : ∀ u, schrodingerODE (potentialV I a) E φ u = 0)
    (hmem : MemLp φ 2 volume) : Tendsto φ atBot (𝓝 0) ∧ Tendsto (deriv φ) atBot (𝓝 0) := by
  obtain ⟨⟨hrc, hic⟩, ⟨hre_eq, him_eq⟩, ⟨hrm, him⟩, ⟨_, hb⟩⟩ :=
    schrodingerODE_re_im_parts ha hφ hode hmem
  obtain ⟨h1, h2⟩ := tendsto_atBot_zero_of_deriv_deriv_eq_mul_memLp hrc hre_eq hb hrm
  obtain ⟨h3, h4⟩ := tendsto_atBot_zero_of_deriv_deriv_eq_mul_memLp hic him_eq hb him
  exact tendsto_complex_parts_zero hφ h1 h2 h3 h4

/-- Asymptotic equivalence in `Wave-u-inf` (`article2-v5.tex:693`) and `wave-u-inf-pm`
(`article2-v5.tex:699`), where v2 fixed the missing $a^2$ factor to give $e^{\pm a^2\cosh u}$
and $e^{-a^2\cosh u}$: under $x = a \sinh u$, $e^{-|a x|} \sim e^{-a^2 \cosh u}$ as
$u \to \pm\infty$, and $e^{-a^2 \cosh u} \to 0$ as $u \to \pm\infty$ for $a \ne 0$. -/
theorem waveUInf_asymptotic_equiv (a : ℝ) :
    Tendsto (fun u ↦ Real.exp (-|a * coordXOfU a u|) / Real.exp (-a ^ 2 * Real.cosh u))
        atTop (𝓝 1) ∧
      Tendsto (fun u ↦ Real.exp (-|a * coordXOfU a u|) / Real.exp (-a ^ 2 * Real.cosh u))
        atBot (𝓝 1) ∧
      (a ≠ 0 →
        Tendsto (fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)) atTop (𝓝 0) ∧
          Tendsto (fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)) atBot (𝓝 0)) := by
  have hcosh : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun u ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)])
      (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  have htop_rat :
      Tendsto (fun u ↦ Real.exp (-|a * coordXOfU a u|) / Real.exp (-a ^ 2 * Real.cosh u))
        atTop (𝓝 1) := by
    have hlim : Tendsto (fun u ↦ Real.exp (a ^ 2 * Real.exp (-u))) atTop (𝓝 1) := by
      rw [show (1 : ℝ) = Real.exp (a ^ 2 * 0) by simp]
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (a ^ 2))
    refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    have hsinh_nn : 0 ≤ a ^ 2 * Real.sinh u :=
      mul_nonneg (sq_nonneg a) (Real.sinh_nonneg_iff.mpr hu)
    have habs : |a * coordXOfU a u| = a ^ 2 * Real.sinh u := by
      rw [coordXOfU_apply, ← mul_assoc, ← sq, abs_of_nonneg hsinh_nn]
    dsimp only
    rw [← Real.exp_sub, habs]
    congr 1
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hbot_rat :
      Tendsto (fun u ↦ Real.exp (-|a * coordXOfU a u|) / Real.exp (-a ^ 2 * Real.cosh u))
        atBot (𝓝 1) :=
    (htop_rat.comp tendsto_neg_atBot_atTop).congr fun u ↦ by
      dsimp only [Function.comp_apply]
      simp only [coordXOfU_apply, Real.sinh_neg, Real.cosh_neg, mul_neg, abs_neg]
  refine ⟨htop_rat, hbot_rat, fun ha ↦ ?_⟩
  have htop_decay : Tendsto (fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)) atTop (𝓝 0) := by
    have hneg : (fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)) =
        fun u ↦ Real.exp (-(a ^ 2 * Real.cosh u)) := funext fun u ↦ by rw [neg_mul]
    rw [hneg]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hcosh.const_mul_atTop (sq_pos_of_ne_zero ha))
  have hbot_decay : Tendsto (fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)) atBot (𝓝 0) :=
    (htop_decay.comp tendsto_neg_atBot_atTop).congr fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.cosh_neg]
  exact ⟨htop_decay, hbot_decay⟩

/-- Non-vacuity witness for Section 5a constructions (`a = 1, 2`, `c = 1`). -/
theorem schrodingerReduction_witness (I : Fin 3) :
    (∀ u : ℝ, coordUOfX 1 (coordXOfU 1 u) = u) ∧
      (potentialV 0 1 0 = -1 / 2 ∧ potentialV 1 1 0 = 0 ∧ potentialV 2 1 0 = -1 / 2) ∧
      IsCompactOperator
        (@TauCeti.ConfinedH1.toLpL ℝ _ _ _ _ _ (volume : Measure ℝ) _
          (fun u ↦ potentialV I 1 u + 1) (1 - 3 / 4)
          (isConfiningPotential_potentialV_add_const I one_ne_zero (by norm_num))) ∧
      Tendsto (fun u ↦ Real.exp (-(2 : ℝ) ^ 2 * Real.cosh u)) atTop (𝓝 0) :=
  ⟨coordUOfX_coordXOfU one_ne_zero, potentialV_zero_vals 1,
    isCompactOperator_toLpL_potentialV_add_const I one_ne_zero (by norm_num),
    (waveUInf_asymptotic_equiv 2).2.2 two_ne_zero |>.1⟩

end AsymptoticDecayAndWaveUInf

end

end Papers.arxiv_2308_11648
