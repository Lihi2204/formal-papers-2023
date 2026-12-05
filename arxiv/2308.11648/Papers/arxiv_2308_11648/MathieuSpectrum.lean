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

public import PaperLib.Analysis.SpecialFunctions.Mathieu
public import Papers.arxiv_2308_11648.CanonicalTransform
public import Papers.arxiv_2308_11648.SchrodingerReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mathieu Spectral Characterization and Sharp Exponential Asymptotics

Formalization of Section 5b (`article2-v5.tex:715-752`, plus `H-uv` at `L193`, `Wave-inf` at
`L436`, and `wave-inf-pm` at `L447`) of Yu-Qi Chen and Zhao-Feng Ge, *A Regularized $(XP)^2$
Model* (`arXiv:2308.11648v2`), using standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`): Mathieu-function treatment of the Form II Schrödinger equation (`psi-2s`, `psi-2c`,
`L731-732`, where v2 fixed the parameters to $c = -(E^2 + a^4/2)$, $q = -a^4/4$), remaining v2
discrepancies (`mathieu_unit_mass_two_cos_counterexample` at `L721`,
`mathieu_continuation_param_counterexample` at `L725`, and simultaneous vanishing `m-sc-bound` at
`L739-740`), exact $L^2(\mathbb{R})$ eigenvalue characterization, and sharp super-exponential /
exponential decay and growth dichotomy.
-/

public section

namespace Papers.arxiv_2308_11648

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

section PotentialBridge

/-- The transformed Hamiltonian `uvHamiltonian a (u, v)` equals $v^2 + V_2(u) + a^4$, matching
the effective potential $V_2(u) = a^4 \sinh^2 u$ (`article2-v5.tex:193, 647`, `H-uv`, `V-2`). -/
theorem uvHamiltonian_eq_sq_add_potentialV2_add_pow_four (a u v : ℝ) :
    uvHamiltonian a (u, v) = v ^ 2 + potentialV2 a u + a ^ 4 := by
  rw [uvHamiltonian_eq_sinh, potentialV2_apply]

/-- For `a ≠ 0`, pulling back `classicalHamiltonian a` along `canonicalUVMap a (u, v)` yields
$v^2 + V_2(u) + a^4$ (`article2-v5.tex:186-194, 647`). -/
theorem classicalHamiltonian_canonicalUVMap_eq_potentialV2 {a : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    classicalHamiltonian a (canonicalUVMap a (u, v)) = v ^ 2 + potentialV2 a u + a ^ 4 := by
  rw [classicalHamiltonian_canonicalUVMap ha, uvHamiltonian_eq_sq_add_potentialV2_add_pow_four]

end PotentialBridge

section MathieuEquation

/-- The canonical complex Mathieu functions `Complex.mathieuEven` and `Complex.mathieuOdd`
solve $y''(z) + (c - 2 q \cos(2 z))\, y(z) = 0$ on $\mathbb{C}$
(`article2-v5.tex:718`, Eq. `Mathieu`). -/
theorem mathieu_ode_complex (c q z : ℂ) :
    (deriv (deriv (Complex.mathieuEven c q)) z +
        (c - 2 * q * Complex.cos (2 * z)) * Complex.mathieuEven c q z = 0) ∧
      (deriv (deriv (Complex.mathieuOdd c q)) z +
        (c - 2 * q * Complex.cos (2 * z)) * Complex.mathieuOdd c q z = 0) :=
  ⟨Complex.deriv_deriv_mathieuEven c q z, Complex.deriv_deriv_mathieuOdd c q z⟩

/-- The canonical real Mathieu functions `Real.mathieuEven` and `Real.mathieuOdd`
solve $y''(x) + (c - 2 q \cos(2 x))\, y(x) = 0$ on $\mathbb{R}$
(`article2-v5.tex:718`, Eq. `Mathieu`). -/
theorem mathieu_ode_real (c q x : ℝ) :
    (deriv (deriv (Real.mathieuEven c q)) x +
        (c - 2 * q * Real.cos (2 * x)) * Real.mathieuEven c q x = 0) ∧
      (deriv (deriv (Real.mathieuOdd c q)) x +
        (c - 2 * q * Real.cos (2 * x)) * Real.mathieuOdd c q x = 0) :=
  ⟨Real.deriv_deriv_mathieuEven c q x, Real.deriv_deriv_mathieuOdd c q x⟩

/-- Equivalence between the half-unit-mass Schrödinger form
$-y''(x) + 2 q \cos(2 x)\, y(x) = c\, y(x)$ and the standard Mathieu ODE
$y''(x) + (c - 2 q \cos(2 x))\, y(x) = 0$ (`article2-v5.tex:718`, Eq. `Mathieu`). -/
theorem mathieu_schrodinger_equiv_iff (c q : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    -deriv (deriv y) x + (2 * q * Real.cos (2 * x)) * y x = c * y x ↔
      deriv (deriv y) x + (c - 2 * q * Real.cos (2 * x)) * y x = 0 := by
  constructor <;> intro h <;> linarith

/-- Counterexample refuting the prose claim (`article2-v5.tex:721`, Eq. `Mathieu`) that
$y'' + (c - 2 q \cos(2 w))\, y = 0$ is the Schrödinger equation with unit mass and periodic
potential $2 \cos(2 w)$, witnessed at $c = 0, q = 1, w = 0$. -/
theorem mathieu_unit_mass_two_cos_counterexample :
    -(1 / 2 : ℝ) * deriv (deriv (Real.mathieuEven 0 1)) 0 +
        (2 * Real.cos (2 * 0)) * Real.mathieuEven 0 1 0 ≠
      0 * Real.mathieuEven 0 1 0 := by
  have h := Real.deriv_deriv_mathieuEven 0 1 0
  simp only [Real.mathieuEven_zero, mul_zero, Real.cos_zero, mul_one, zero_sub] at h ⊢
  linarith

end MathieuEquation

section Form2MathieuSolutions

/-- Real even Mathieu solution for Form II, matching v2 Eq. (`psi-2c`, `article2-v5.tex:732`)
where the authors fixed the parameters to $c = -(E^2 + a^4 / 2)$ and $q = -a^4 / 4$ (noting that
prose line `744` still has a copy-paste `\mathcal{M}s` for $\varphi_2^+$). -/
def form2MathieuEven (a E u : ℝ) : ℝ :=
  Real.mathieuEvenModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u

theorem form2MathieuEven_def (a E : ℝ) : form2MathieuEven a E =
    fun u ↦ Real.mathieuEvenModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u := by rfl
@[simp] theorem form2MathieuEven_apply (a E u : ℝ) : form2MathieuEven a E u =
    Real.mathieuEvenModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u := by rfl

/-- Real odd Mathieu solution for Form II, matching v2 Eq. (`psi-2s`, `article2-v5.tex:731`)
where the authors fixed the parameters to $c = -(E^2 + a^4 / 2)$ and $q = -a^4 / 4$ (noting that
prose line `744` still has a copy-paste `\mathcal{M}s` for $\varphi_2^+$). -/
def form2MathieuOdd (a E u : ℝ) : ℝ :=
  Real.mathieuOddModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u

theorem form2MathieuOdd_def (a E : ℝ) : form2MathieuOdd a E =
    fun u ↦ Real.mathieuOddModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u := by rfl
@[simp] theorem form2MathieuOdd_apply (a E u : ℝ) : form2MathieuOdd a E u =
    Real.mathieuOddModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u := by rfl

/-- Complex even Mathieu solution for Form II along the imaginary axis $i u$, matching v2
Eq. (`psi-2c`, `article2-v5.tex:732`) with parameters $c = -(E^2 + a^4 / 2)$ and $q = -a^4 / 4$
(noting that prose line `744` still has a copy-paste `\mathcal{M}s` for $\varphi_2^+$). -/
def form2MathieuEvenComplex (a E u : ℝ) : ℂ :=
  Complex.mathieuEven (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ)) (Complex.I * u)

theorem form2MathieuEvenComplex_def (a E : ℝ) : form2MathieuEvenComplex a E = fun u : ℝ ↦
    Complex.mathieuEven (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ))
      (Complex.I * u) := by rfl
@[simp] theorem form2MathieuEvenComplex_apply (a E u : ℝ) : form2MathieuEvenComplex a E u =
    Complex.mathieuEven (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ))
      (Complex.I * u) := by rfl

/-- Complex odd Mathieu solution for Form II along the imaginary axis $i u$, matching v2
Eq. (`psi-2s`, `article2-v5.tex:731`) with parameters $c = -(E^2 + a^4 / 2)$ and $q = -a^4 / 4$
(noting that prose line `744` still has a copy-paste `\mathcal{M}s` for $\varphi_2^+$). -/
def form2MathieuOddComplex (a E u : ℝ) : ℂ :=
  Complex.mathieuOdd (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ)) (Complex.I * u)

theorem form2MathieuOddComplex_def (a E : ℝ) : form2MathieuOddComplex a E = fun u : ℝ ↦
    Complex.mathieuOdd (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ))
      (Complex.I * u) := by rfl
@[simp] theorem form2MathieuOddComplex_apply (a E u : ℝ) : form2MathieuOddComplex a E u =
    Complex.mathieuOdd (-((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ)) (-((a ^ 4 / 4 : ℝ) : ℂ))
      (Complex.I * u) := by rfl

/-- Even Form II eigenfunction candidate in position space:
$\psi_2^+(x) = (x^2 + a^2)^{-1/4} \varphi_2^+(\mathrm{arsinh}(x / a))$. -/
def form2EigenfunctionEven (a E x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (form2MathieuEven a E (coordUOfX a x) : ℂ)

theorem form2EigenfunctionEven_def (a E : ℝ) : form2EigenfunctionEven a E = fun x : ℝ ↦
    (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      (form2MathieuEven a E (coordUOfX a x) : ℂ) := by rfl
@[simp] theorem form2EigenfunctionEven_apply (a E x : ℝ) : form2EigenfunctionEven a E x =
    (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      (form2MathieuEven a E (coordUOfX a x) : ℂ) := by rfl

/-- Odd Form II eigenfunction candidate in position space:
$\psi_2^-(x) = (x^2 + a^2)^{-1/4} \varphi_2^-(\mathrm{arsinh}(x / a))$. -/
def form2EigenfunctionOdd (a E x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (form2MathieuOdd a E (coordUOfX a x) : ℂ)

theorem form2EigenfunctionOdd_def (a E : ℝ) : form2EigenfunctionOdd a E = fun x : ℝ ↦
    (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      (form2MathieuOdd a E (coordUOfX a x) : ℂ) := by rfl
@[simp] theorem form2EigenfunctionOdd_apply (a E x : ℝ) : form2EigenfunctionOdd a E x =
    (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      (form2MathieuOdd a E (coordUOfX a x) : ℂ) := by rfl

/-- Compatibility between complex and real Form II even Mathieu solutions. -/
theorem form2MathieuEvenComplex_eq (a E u : ℝ) :
    form2MathieuEvenComplex a E u = (form2MathieuEven a E u : ℂ) := by
  rw [form2MathieuEvenComplex_apply, form2MathieuEven_apply]
  have hc : -((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ) = ((-(E ^ 2 + a ^ 4 / 2) : ℝ) : ℂ) := by push_cast; rfl
  have hq : -((a ^ 4 / 4 : ℝ) : ℂ) = ((-(a ^ 4 / 4) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, hq, Complex.mathieuEven_I_mul_ofReal]

/-- Compatibility between complex and real Form II odd Mathieu solutions:
`form2MathieuOddComplex a E u = Complex.I * form2MathieuOdd a E u`. -/
theorem form2MathieuOddComplex_eq (a E u : ℝ) :
    form2MathieuOddComplex a E u = Complex.I * (form2MathieuOdd a E u : ℂ) := by
  rw [form2MathieuOddComplex_apply, form2MathieuOdd_apply]
  have hc : -((E ^ 2 + a ^ 4 / 2 : ℝ) : ℂ) = ((-(E ^ 2 + a ^ 4 / 2) : ℝ) : ℂ) := by push_cast; rfl
  have hq : -((a ^ 4 / 4 : ℝ) : ℂ) = ((-(a ^ 4 / 4) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, hq]
  have h := congrArg (Complex.I * ·)
    (Complex.neg_I_mul_mathieuOdd_I_mul_ofReal (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u)
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at h
  exact h

theorem contDiff_form2MathieuEven (a E : ℝ) : ContDiff ℝ ⊤ (form2MathieuEven a E) := by
  rw [form2MathieuEven_def]; exact Real.contDiff_mathieuEvenModified _ _
theorem differentiable_form2MathieuEven (a E : ℝ) : Differentiable ℝ (form2MathieuEven a E) :=
  (contDiff_form2MathieuEven a E).differentiable (by simp)
theorem differentiable_deriv_form2MathieuEven (a E : ℝ) :
    Differentiable ℝ (deriv (form2MathieuEven a E)) := by
  rw [form2MathieuEven_def]; exact Real.differentiable_deriv_mathieuEvenModified _ _

theorem contDiff_form2MathieuOdd (a E : ℝ) : ContDiff ℝ ⊤ (form2MathieuOdd a E) := by
  rw [form2MathieuOdd_def]; exact Real.contDiff_mathieuOddModified _ _
theorem differentiable_form2MathieuOdd (a E : ℝ) : Differentiable ℝ (form2MathieuOdd a E) :=
  (contDiff_form2MathieuOdd a E).differentiable (by simp)
theorem differentiable_deriv_form2MathieuOdd (a E : ℝ) :
    Differentiable ℝ (deriv (form2MathieuOdd a E)) := by
  rw [form2MathieuOdd_def]; exact Real.differentiable_deriv_mathieuOddModified _ _

theorem contDiff_form2MathieuEvenComplex (a E : ℝ) :
    ContDiff ℝ ⊤ (form2MathieuEvenComplex a E) := by
  rw [funext (form2MathieuEvenComplex_eq a E)]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_form2MathieuEven a E)
theorem differentiable_form2MathieuEvenComplex (a E : ℝ) :
    Differentiable ℝ (form2MathieuEvenComplex a E) :=
  (contDiff_form2MathieuEvenComplex a E).differentiable (by simp)
theorem differentiable_deriv_form2MathieuEvenComplex (a E : ℝ) :
    Differentiable ℝ (deriv (form2MathieuEvenComplex a E)) :=
  ((contDiff_form2MathieuEvenComplex a E).of_le le_top).deriv'.differentiable one_ne_zero

theorem contDiff_form2MathieuOddComplex (a E : ℝ) :
    ContDiff ℝ ⊤ (form2MathieuOddComplex a E) := by
  rw [funext (form2MathieuOddComplex_eq a E)]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_form2MathieuOdd a E))
theorem differentiable_form2MathieuOddComplex (a E : ℝ) :
    Differentiable ℝ (form2MathieuOddComplex a E) :=
  (contDiff_form2MathieuOddComplex a E).differentiable (by simp)
theorem differentiable_deriv_form2MathieuOddComplex (a E : ℝ) :
    Differentiable ℝ (deriv (form2MathieuOddComplex a E)) :=
  ((contDiff_form2MathieuOddComplex a E).of_le le_top).deriv'.differentiable one_ne_zero

private lemma contDiff_eigenWeight_mul {a : ℝ} (ha : a ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦
      (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (g (coordUOfX a x) : ℂ)) := by
  have hw : ContDiff ℝ ⊤ (fun x : ℝ ↦ (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun x ↦ by positivity)
  have hu : ContDiff ℝ ⊤ (coordUOfX a) := by
    rw [coordUOfX_def]; exact Real.contDiff_arsinh.comp (contDiff_id.div_const a)
  exact hw.mul (Complex.ofRealCLM.contDiff.comp (hg.comp hu))

theorem contDiff_form2EigenfunctionEven {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ContDiff ℝ ⊤ (form2EigenfunctionEven a E) := by
  rw [form2EigenfunctionEven_def]; exact contDiff_eigenWeight_mul ha (contDiff_form2MathieuEven a E)
theorem differentiable_form2EigenfunctionEven {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Differentiable ℝ (form2EigenfunctionEven a E) :=
  (contDiff_form2EigenfunctionEven ha E).differentiable (by simp)

theorem contDiff_form2EigenfunctionOdd {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ContDiff ℝ ⊤ (form2EigenfunctionOdd a E) := by
  rw [form2EigenfunctionOdd_def]; exact contDiff_eigenWeight_mul ha (contDiff_form2MathieuOdd a E)
theorem differentiable_form2EigenfunctionOdd {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Differentiable ℝ (form2EigenfunctionOdd a E) :=
  (contDiff_form2EigenfunctionOdd ha E).differentiable (by simp)

theorem form2MathieuEven_zero (a E : ℝ) : form2MathieuEven a E 0 = 1 := by
  rw [form2MathieuEven_apply, Real.mathieuEvenModified_zero]
theorem deriv_form2MathieuEven_zero (a E : ℝ) : deriv (form2MathieuEven a E) 0 = 0 := by
  rw [form2MathieuEven_def, Real.deriv_mathieuEvenModified_zero]
theorem form2MathieuOdd_zero (a E : ℝ) : form2MathieuOdd a E 0 = 0 := by
  rw [form2MathieuOdd_apply, Real.mathieuOddModified_zero]
theorem deriv_form2MathieuOdd_zero (a E : ℝ) : deriv (form2MathieuOdd a E) 0 = 1 := by
  rw [form2MathieuOdd_def, Real.deriv_mathieuOddModified_zero]

theorem form2MathieuEvenComplex_zero (a E : ℝ) : form2MathieuEvenComplex a E 0 = 1 := by
  rw [form2MathieuEvenComplex_eq, form2MathieuEven_zero, Complex.ofReal_one]
theorem deriv_form2MathieuEvenComplex_zero (a E : ℝ) :
    deriv (form2MathieuEvenComplex a E) 0 = 0 := by
  rw [funext (form2MathieuEvenComplex_eq a E),
    ((differentiable_form2MathieuEven a E 0).hasDerivAt.ofReal_comp).deriv,
    deriv_form2MathieuEven_zero, Complex.ofReal_zero]
theorem form2MathieuOddComplex_zero (a E : ℝ) : form2MathieuOddComplex a E 0 = 0 := by
  rw [form2MathieuOddComplex_eq, form2MathieuOdd_zero, Complex.ofReal_zero, mul_zero]
theorem deriv_form2MathieuOddComplex_zero (a E : ℝ) :
    deriv (form2MathieuOddComplex a E) 0 = Complex.I := by
  rw [funext (form2MathieuOddComplex_eq a E), deriv_const_mul_field Complex.I,
    ((differentiable_form2MathieuOdd a E 0).hasDerivAt.ofReal_comp).deriv,
    deriv_form2MathieuOdd_zero, Complex.ofReal_one, mul_one]

theorem form2MathieuEven_neg (a E u : ℝ) : form2MathieuEven a E (-u) = form2MathieuEven a E u := by
  rw [form2MathieuEven_apply, form2MathieuEven_apply, Real.mathieuEvenModified_neg]
theorem form2MathieuOdd_neg (a E u : ℝ) : form2MathieuOdd a E (-u) = -form2MathieuOdd a E u := by
  rw [form2MathieuOdd_apply, form2MathieuOdd_apply, Real.mathieuOddModified_neg]
theorem form2MathieuEvenComplex_neg (a E u : ℝ) :
    form2MathieuEvenComplex a E (-u) = form2MathieuEvenComplex a E u := by
  rw [form2MathieuEvenComplex_eq, form2MathieuEvenComplex_eq, form2MathieuEven_neg]
theorem form2MathieuOddComplex_neg (a E u : ℝ) :
    form2MathieuOddComplex a E (-u) = -form2MathieuOddComplex a E u := by
  rw [form2MathieuOddComplex_eq, form2MathieuOddComplex_eq, form2MathieuOdd_neg]; push_cast; ring

theorem form2EigenfunctionEven_neg (a E x : ℝ) :
    form2EigenfunctionEven a E (-x) = form2EigenfunctionEven a E x := by
  rw [form2EigenfunctionEven_apply, form2EigenfunctionEven_apply, coordUOfX_apply, coordUOfX_apply,
    show -x / a = -(x / a) by ring, Real.arsinh_neg, form2MathieuEven_neg, neg_sq]
theorem form2EigenfunctionOdd_neg (a E x : ℝ) :
    form2EigenfunctionOdd a E (-x) = -form2EigenfunctionOdd a E x := by
  rw [form2EigenfunctionOdd_apply, form2EigenfunctionOdd_apply, coordUOfX_apply, coordUOfX_apply,
    show -x / a = -(x / a) by ring, Real.arsinh_neg, form2MathieuOdd_neg, neg_sq]
  push_cast; ring

/-- The real even function `form2MathieuEven a E` solves `odeForm2HyperbolicReal a E`. -/
theorem odeForm2HyperbolicReal_form2MathieuEven (a E u : ℝ) :
    odeForm2HyperbolicReal a E (form2MathieuEven a E) u = 0 := by
  rw [odeForm2HyperbolicReal_def, form2MathieuEven_def]
  convert Real.deriv_deriv_mathieuEvenModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u using 2
  ring

/-- The real odd function `form2MathieuOdd a E` solves `odeForm2HyperbolicReal a E`. -/
theorem odeForm2HyperbolicReal_form2MathieuOdd (a E u : ℝ) :
    odeForm2HyperbolicReal a E (form2MathieuOdd a E) u = 0 := by
  rw [odeForm2HyperbolicReal_def, form2MathieuOdd_def]
  convert Real.deriv_deriv_mathieuOddModified (-(E ^ 2 + a ^ 4 / 2)) (-(a ^ 4 / 4)) u using 2
  ring

/-- The real even function `form2MathieuEven a E` solves `schrodingerODEReal (potentialV2 a) E`. -/
theorem schrodingerODEReal_potentialV2_form2MathieuEven (a E u : ℝ) :
    schrodingerODEReal (potentialV2 a) E (form2MathieuEven a E) u = 0 := by
  rw [← neg_zero, ← odeForm2HyperbolicReal_form2MathieuEven a E u,
    odeForm2HyperbolicReal_eq_neg_schrodingerODEReal, neg_neg]

/-- The real odd function `form2MathieuOdd a E` solves `schrodingerODEReal (potentialV2 a) E`. -/
theorem schrodingerODEReal_potentialV2_form2MathieuOdd (a E u : ℝ) :
    schrodingerODEReal (potentialV2 a) E (form2MathieuOdd a E) u = 0 := by
  rw [← neg_zero, ← odeForm2HyperbolicReal_form2MathieuOdd a E u,
    odeForm2HyperbolicReal_eq_neg_schrodingerODEReal, neg_neg]

private lemma odeForm2Hyperbolic_const_mul (a E : ℝ) (c : ℂ) (f : ℝ → ℂ) (u : ℝ) :
    odeForm2Hyperbolic a E (fun t ↦ c * f t) u = c * odeForm2Hyperbolic a E f u := by
  rw [odeForm2Hyperbolic_def, odeForm2Hyperbolic_def,
    show deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t from
      funext fun t ↦ deriv_const_mul_field c, deriv_const_mul_field c]
  ring

/-- The complex even function `form2MathieuEvenComplex a E` solves `odeForm2Hyperbolic a E`. -/
theorem odeForm2Hyperbolic_form2MathieuEvenComplex (a E u : ℝ) :
    odeForm2Hyperbolic a E (form2MathieuEvenComplex a E) u = 0 := by
  rw [funext (form2MathieuEvenComplex_eq a E), odeForm2Hyperbolic_ofReal,
    odeForm2HyperbolicReal_form2MathieuEven, Complex.ofReal_zero]

/-- The complex odd function `form2MathieuOddComplex a E` solves `odeForm2Hyperbolic a E`. -/
theorem odeForm2Hyperbolic_form2MathieuOddComplex (a E u : ℝ) :
    odeForm2Hyperbolic a E (form2MathieuOddComplex a E) u = 0 := by
  rw [funext (form2MathieuOddComplex_eq a E), odeForm2Hyperbolic_const_mul,
    odeForm2Hyperbolic_ofReal, odeForm2HyperbolicReal_form2MathieuOdd, Complex.ofReal_zero,
    mul_zero]

private lemma sinhLiouvilleFun_eigen_eq {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) :
    sinhLiouvilleFun a (fun x : ℝ ↦
      (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (g (coordUOfX a x) : ℂ)) =
      fun u ↦ (g u : ℂ) := by
  ext u; rw [sinhLiouvilleFun_apply]
  have hsq : (a * Real.sinh u) ^ 2 + a ^ 2 = (|a| * Real.cosh u) ^ 2 := by
    calc (a * Real.sinh u) ^ 2 + a ^ 2 = a ^ 2 * (Real.sinh u ^ 2 + 1) := by ring
      _ = a ^ 2 * Real.cosh u ^ 2 := by rw [← Real.cosh_sq]
      _ = (|a| * Real.cosh u) ^ 2 := by rw [mul_pow, sq_abs]
  have hpos : 0 < |a| * Real.cosh u := mul_pos (abs_pos.2 ha) (Real.cosh_pos u)
  have hrpow : √(|a| * Real.cosh u) * ((a * Real.sinh u) ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) = 1 := by
    rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast (|a| * Real.cosh u) 2,
      ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; norm_num
  have hu : coordUOfX a (a * Real.sinh u) = u := by
    rw [← coordXOfU_apply a u, coordUOfX_coordXOfU ha u]
  rw [hu]; calc
    (√(|a| * Real.cosh u) : ℂ) *
        (((((a * Real.sinh u) ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (g u : ℂ)) =
      ((√(|a| * Real.cosh u) * ((a * Real.sinh u) ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
        (g u : ℂ) := by push_cast; ring
    _ = (g u : ℂ) := by rw [hrpow, Complex.ofReal_one, one_mul]

private lemma sinhLiouvilleFun_form2EigenfunctionEven {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    sinhLiouvilleFun a (form2EigenfunctionEven a E) = fun u ↦ (form2MathieuEven a E u : ℂ) := by
  rw [form2EigenfunctionEven_def]; exact sinhLiouvilleFun_eigen_eq ha (form2MathieuEven a E)

private lemma sinhLiouvilleFun_form2EigenfunctionOdd {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    sinhLiouvilleFun a (form2EigenfunctionOdd a E) = fun u ↦ (form2MathieuOdd a E u : ℂ) := by
  rw [form2EigenfunctionOdd_def]; exact sinhLiouvilleFun_eigen_eq ha (form2MathieuOdd a E)

private lemma qHam2_form2Eigen_aux {a : ℝ} (ha : a ≠ 0) (E x : ℝ) {ψ : ℝ → ℂ} {g : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hliouv : sinhLiouvilleFun a ψ = fun u ↦ (g u : ℂ))
    (hode : ∀ u, schrodingerODEReal (potentialV2 a) E g u = 0) :
    qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x := by
  have hx : x = a * Real.sinh (coordUOfX a x) := by
    rw [← coordXOfU_apply a (coordUOfX a x), coordXOfU_coordUOfX ha x]
  rw [hx, qHam2_eigen_comp_sinh_iff_schrodingerODE ha E hψ_cd (coordUOfX a x), hliouv,
    ← schrodingerODEReal_iff_schrodingerODE]
  exact hode _

/-- For `a ≠ 0`, `form2EigenfunctionEven a E` solves the position-space Form II eigenvalue
equation `qHam2 a ψ x = (E^2 + a^4) ψ x` everywhere on `ℝ`. -/
theorem qHam2_form2EigenfunctionEven {a : ℝ} (ha : a ≠ 0) (E x : ℝ) :
    qHam2 a (form2EigenfunctionEven a E) x =
      ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * form2EigenfunctionEven a E x :=
  qHam2_form2Eigen_aux ha E x ((contDiff_form2EigenfunctionEven ha E).of_le le_top)
    (sinhLiouvilleFun_form2EigenfunctionEven ha E)
    (schrodingerODEReal_potentialV2_form2MathieuEven a E)

/-- For `a ≠ 0`, `form2EigenfunctionOdd a E` solves the position-space Form II eigenvalue
equation `qHam2 a ψ x = (E^2 + a^4) ψ x` everywhere on `ℝ`. -/
theorem qHam2_form2EigenfunctionOdd {a : ℝ} (ha : a ≠ 0) (E x : ℝ) :
    qHam2 a (form2EigenfunctionOdd a E) x =
      ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * form2EigenfunctionOdd a E x :=
  qHam2_form2Eigen_aux ha E x ((contDiff_form2EigenfunctionOdd ha E).of_le le_top)
    (sinhLiouvilleFun_form2EigenfunctionOdd ha E)
    (schrodingerODEReal_potentialV2_form2MathieuOdd a E)

/-- Constant unit Wronskian for the real Form II Mathieu solutions. -/
theorem wronskian_form2Mathieu (a E u : ℝ) :
    form2MathieuEven a E u * deriv (form2MathieuOdd a E) u -
      deriv (form2MathieuEven a E) u * form2MathieuOdd a E u = 1 := by
  rw [form2MathieuEven_def, form2MathieuOdd_def]
  exact Real.wronskian_mathieuEvenModified_mathieuOddModified _ _ u

/-- Real linear independence of `form2MathieuEven a E` and `form2MathieuOdd a E`. -/
theorem linearIndependent_form2Mathieu (a E : ℝ) :
    LinearIndependent ℝ ![form2MathieuEven a E, form2MathieuOdd a E] := by
  rw [form2MathieuEven_def, form2MathieuOdd_def]
  exact Real.linearIndependent_mathieuEvenModified_mathieuOddModified _ _

/-- Every real twice-differentiable solution of `odeForm2HyperbolicReal a E` is a unique
linear combination of `form2MathieuEven a E` and `form2MathieuOdd a E`. -/
theorem eq_mul_form2MathieuEven_add_mul_form2MathieuOdd {a E : ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hode : ∀ u : ℝ, odeForm2HyperbolicReal a E f u = 0) (u : ℝ) :
    f u = f 0 * form2MathieuEven a E u + deriv f 0 * form2MathieuOdd a E u := by
  rw [form2MathieuEven_def, form2MathieuOdd_def]
  refine Real.eq_mul_mathieuEvenModified_add_mul_mathieuOddModified_of_deriv_deriv_eq
    (c := -(E ^ 2 + a ^ 4 / 2)) (q := -(a ^ 4 / 4)) hf hf' (fun t ↦ ?_) u
  have ht := hode t; rw [odeForm2HyperbolicReal_def] at ht; convert ht using 2; ring

private lemma odeForm2Hyperbolic_re_im {a E : ℝ} {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) (hode : ∀ u : ℝ, odeForm2Hyperbolic a E φ u = 0) :
    (Differentiable ℝ (fun u ↦ (φ u).re) ∧ Differentiable ℝ (deriv fun u ↦ (φ u).re) ∧
        ∀ u : ℝ, odeForm2HyperbolicReal a E (fun t ↦ (φ t).re) u = 0) ∧
      (Differentiable ℝ (fun u ↦ (φ u).im) ∧ Differentiable ℝ (deriv fun u ↦ (φ u).im) ∧
        ∀ u : ℝ, odeForm2HyperbolicReal a E (fun t ↦ (φ t).im) u = 0) := by
  have hd_re : deriv (fun u ↦ (φ u).re) = fun u ↦ (deriv φ u).re :=
    funext fun u ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hφ u).hasDerivAt).deriv
  have hd_im : deriv (fun u ↦ (φ u).im) = fun u ↦ (deriv φ u).im :=
    funext fun u ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hφ u).hasDerivAt).deriv
  refine ⟨⟨fun u ↦ Complex.reCLM.differentiableAt.comp u (hφ u), ?_, fun u ↦ ?_⟩,
    ⟨fun u ↦ Complex.imCLM.differentiableAt.comp u (hφ u), ?_, fun u ↦ ?_⟩⟩
  · rw [hd_re]; exact fun u ↦ Complex.reCLM.differentiableAt.comp u (hφ' u)
  · have hd2 : deriv (deriv fun t ↦ (φ t).re) u = (deriv (deriv φ) u).re := by
      rw [hd_re]; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hφ' u).hasDerivAt).deriv
    rw [odeForm2HyperbolicReal_def, hd2]
    have h0 := congrArg Complex.re (hode u)
    rwa [odeForm2Hyperbolic_def, Complex.add_re, Complex.re_ofReal_mul] at h0
  · rw [hd_im]; exact fun u ↦ Complex.imCLM.differentiableAt.comp u (hφ' u)
  · have hd2 : deriv (deriv fun t ↦ (φ t).im) u = (deriv (deriv φ) u).im := by
      rw [hd_im]; exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hφ' u).hasDerivAt).deriv
    rw [odeForm2HyperbolicReal_def, hd2]
    have h0 := congrArg Complex.im (hode u)
    rwa [odeForm2Hyperbolic_def, Complex.add_im, Complex.im_ofReal_mul] at h0

/-- Every complex twice-differentiable solution of `odeForm2Hyperbolic a E` is a unique
$\mathbb{C}$-linear combination of `form2MathieuEven a E` and `form2MathieuOdd a E`. -/
theorem eq_mul_form2MathieuEven_add_mul_form2MathieuOdd_complex {a E : ℝ} {φ : ℝ → ℂ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hode : ∀ u : ℝ, odeForm2Hyperbolic a E φ u = 0) (u : ℝ) :
    φ u = φ 0 * (form2MathieuEven a E u : ℂ) + deriv φ 0 * (form2MathieuOdd a E u : ℂ) := by
  obtain ⟨⟨hrd, hr'd, hrode⟩, ⟨hid, hi'd, hiode⟩⟩ := odeForm2Hyperbolic_re_im hφ hφ' hode
  have hre := eq_mul_form2MathieuEven_add_mul_form2MathieuOdd hrd hr'd hrode u
  have him := eq_mul_form2MathieuEven_add_mul_form2MathieuOdd hid hi'd hiode u
  have hd_re : deriv (fun t ↦ (φ t).re) 0 = (deriv φ 0).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hφ 0).hasDerivAt).deriv
  have hd_im : deriv (fun t ↦ (φ t).im) 0 = (deriv φ 0).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hφ 0).hasDerivAt).deriv
  rw [hd_re] at hre; rw [hd_im] at him
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal] <;> assumption

private lemma deriv_zero_eq_zero_of_even {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (heven : ∀ u, f (-u) = f u) : deriv f 0 = 0 := by
  have hneg : (fun u ↦ f (-u)) = f := funext heven
  have hc : deriv f 0 = -deriv f 0 := by
    have h0 := deriv_comp_neg f 0; rw [hneg, neg_zero] at h0; exact h0
  exact (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hc :
    (2 : ℝ) • deriv f 0 = 0)).resolve_left two_ne_zero

/-- Even real solutions of `odeForm2HyperbolicReal a E` are scalar multiples of
`form2MathieuEven a E`. -/
theorem eq_mul_form2MathieuEven_of_even {a E : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hode : ∀ u : ℝ, odeForm2HyperbolicReal a E f u = 0)
    (heven : ∀ u : ℝ, f (-u) = f u) (u : ℝ) : f u = f 0 * form2MathieuEven a E u := by
  have h := eq_mul_form2MathieuEven_add_mul_form2MathieuOdd hf hf' hode u
  rwa [deriv_zero_eq_zero_of_even heven, zero_mul, add_zero] at h

/-- Odd real solutions of `odeForm2HyperbolicReal a E` are scalar multiples of
`form2MathieuOdd a E`. -/
theorem eq_mul_form2MathieuOdd_of_odd {a E : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hode : ∀ u : ℝ, odeForm2HyperbolicReal a E f u = 0)
    (hodd : ∀ u : ℝ, f (-u) = -f u) (u : ℝ) : f u = deriv f 0 * form2MathieuOdd a E u := by
  have h0 : f 0 = 0 := by have hz := hodd 0; rw [neg_zero] at hz; linarith
  have h := eq_mul_form2MathieuEven_add_mul_form2MathieuOdd hf hf' hode u
  rwa [h0, zero_mul, zero_add] at h

end Form2MathieuSolutions

section Section5bCounterexamples

/-- Counterexample refuting the prose claim (`article2-v5.tex:725`) that Eq. (`3-3`) relates to
Eq. (`Mathieu`) via $w = i u$, $a^4 = q$, $E^2 = c$: $V_3(0) \neq V_2(0)$ and
`Real.mathieuEvenModified (E ^ 2) (a ^ 4)` fails to solve `odeForm2HyperbolicReal a E`. -/
theorem mathieu_continuation_param_counterexample {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    potentialV3 a 0 ≠ potentialV2 a 0 ∧
      ∃ u : ℝ, odeForm2HyperbolicReal a E (Real.mathieuEvenModified (E ^ 2) (a ^ 4)) u ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h0 := potentialV_zero_vals a; rw [h0.2.1, h0.2.2]; norm_num
  · let f : ℝ → ℝ := Real.mathieuEvenModified (E ^ 2) (a ^ 4)
    have hf0 : f 0 = 1 := Real.mathieuEvenModified_zero _ _
    have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ), f u ≠ 0 :=
      (Real.continuous_mathieuEvenModified _ _).continuousAt.eventually_ne
        (by change f 0 ≠ 0; rw [hf0]; exact one_ne_zero)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 hnhds
    by_contra! hzero
    have heq : ∀ u : ℝ, (2 * E ^ 2 - 2 * a ^ 4 - 5 * a ^ 4 * Real.sinh u ^ 2) * f u = 0 := by
      intro u; have h1 := hzero u
      have h2 := Real.deriv_deriv_mathieuEvenModified (E ^ 2) (a ^ 4) u
      rw [odeForm2HyperbolicReal_def] at h1
      change deriv (deriv f) u + (-E ^ 2 + 2 * a ^ 4 + 4 * a ^ 4 * Real.sinh u ^ 2) * f u = 0 at h2
      linarith
    have h0 := heq 0
    simp only [hf0, Real.sinh_zero, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one] at h0
    have hfd : f (δ / 2) ≠ 0 := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
    have h2 := mul_eq_zero.1 (heq (δ / 2))
    have hsin : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.2 (half_pos hδ_pos)
    have hpos : 0 < 5 * a ^ 4 * Real.sinh (δ / 2) ^ 2 := by positivity
    linarith [h2.resolve_right hfd]

private lemma exists_potentialV_sub_sq_ge_one (I : Fin 3) {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ∃ R : ℝ, ∀ u ≥ R, 1 ≤ potentialV I a u - E ^ 2 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_potentialV_atTop I ha).eventually (eventually_ge_atTop (E ^ 2 + 1)))
  exact ⟨R, fun u hu ↦ by linarith [hR u hu]⟩

private lemma deriv_deriv_eq_of_odeForm2HyperbolicReal {a E : ℝ} {f : ℝ → ℝ}
    (hode : ∀ u, odeForm2HyperbolicReal a E f u = 0) (u : ℝ) :
    deriv (deriv f) u = (potentialV 1 a u - E ^ 2) * f u := by
  have h := hode u; rw [odeForm2HyperbolicReal_def] at h
  rw [potentialV_one, potentialV2_apply]; linarith

/-- Counterexample to the simultaneous boundary condition (`article2-v5.tex:739-740`, Eq.
`m-sc-bound`): the canonical even and odd Form II Mathieu solutions cannot both vanish at
$+\infty$ when `a ≠ 0`. -/
theorem not_both_form2Mathieu_tendsto_zero {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ¬ (Tendsto (form2MathieuEven a E) atTop (𝓝 0) ∧
        Tendsto (form2MathieuOdd a E) atTop (𝓝 0)) := by
  rintro ⟨hE_lim, hO_lim⟩
  obtain ⟨R, hR⟩ := exists_potentialV_sub_sq_ge_one 1 ha E
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    (hE_lim.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (hO_lim.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
  let R' := max R (max R₁ R₂)
  have hq' : ∀ u ≥ R', 1 ≤ potentialV 1 a u - E ^ 2 := fun u hu ↦ hR u ((le_max_left _ _).trans hu)
  have hE' := tendsto_atTop_zero_of_deriv_deriv_eq_mul_bdd
    ((contDiff_form2MathieuEven a E).of_le le_top)
    (fun u _ ↦ deriv_deriv_eq_of_odeForm2HyperbolicReal
      (odeForm2HyperbolicReal_form2MathieuEven a E) u) hq'
    (fun u hu ↦ (hR₁ u ((le_max_left R₁ R₂).trans ((le_max_right R _).trans hu))).le)
  have hO' := tendsto_atTop_zero_of_deriv_deriv_eq_mul_bdd
    ((contDiff_form2MathieuOdd a E).of_le le_top)
    (fun u _ ↦ deriv_deriv_eq_of_odeForm2HyperbolicReal
      (odeForm2HyperbolicReal_form2MathieuOdd a E) u) hq'
    (fun u hu ↦ (hR₂ u ((le_max_right R₁ R₂).trans ((le_max_right R _).trans hu))).le)
  have hW_lim : Tendsto (fun u ↦ form2MathieuEven a E u * deriv (form2MathieuOdd a E) u -
      deriv (form2MathieuEven a E) u * form2MathieuOdd a E u) atTop (𝓝 0) := by
    simpa using (hE'.1.mul hO'.2).sub (hE'.2.mul hO'.1)
  have hW_one : Tendsto (fun u ↦ form2MathieuEven a E u * deriv (form2MathieuOdd a E) u -
      deriv (form2MathieuEven a E) u * form2MathieuOdd a E u) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun u ↦ (wronskian_form2Mathieu a E u).symm
  exact zero_ne_one (tendsto_nhds_unique hW_lim hW_one)

/-- Consequence for Eq. (`m-sc-bound`, `article2-v5.tex:739-740`): the canonical even and odd
Form II Mathieu solutions cannot both belong to $L^2(\mathbb{R})$ when `a ≠ 0`. -/
theorem not_both_form2Mathieu_memLp {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ¬ (MemLp (form2MathieuEven a E) 2 volume ∧ MemLp (form2MathieuOdd a E) 2 volume) := by
  rintro ⟨hE_mem, hO_mem⟩
  obtain ⟨R, hR⟩ := exists_potentialV_sub_sq_ge_one 1 ha E
  exact not_both_form2Mathieu_tendsto_zero ha E
    ⟨(tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp ((contDiff_form2MathieuEven a E).of_le le_top)
        (deriv_deriv_eq_of_odeForm2HyperbolicReal (odeForm2HyperbolicReal_form2MathieuEven a E))
        ⟨R, hR⟩ hE_mem).1,
     (tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp ((contDiff_form2MathieuOdd a E).of_le le_top)
        (deriv_deriv_eq_of_odeForm2HyperbolicReal (odeForm2HyperbolicReal_form2MathieuOdd a E))
        ⟨R, hR⟩ hO_mem).1⟩

/-- Distinctness of the even and odd Form II Mathieu solutions. -/
theorem form2MathieuEven_ne_form2MathieuOdd (a E : ℝ) :
    form2MathieuEven a E ≠ form2MathieuOdd a E := by
  intro h; have h0 := congr_fun h 0
  rw [form2MathieuEven_zero, form2MathieuOdd_zero] at h0; exact one_ne_zero h0

end Section5bCounterexamples

section L2Characterization

private lemma memLp_real_iff_ofReal (f : ℝ → ℝ) (p : ENNReal) :
    MemLp f p volume ↔ MemLp (fun u ↦ (f u : ℂ)) p volume :=
  ⟨fun hf ↦ Complex.ofRealCLM.comp_memLp' hf, fun hf ↦ Complex.reCLM.comp_memLp' hf⟩

private lemma integrable_sq_of_integrableOn_Ici_of_neg_sq {f : ℝ → ℝ}
    (hpos : IntegrableOn (fun u ↦ f u ^ 2) (Set.Ici 0))
    (hsym : ∀ u : ℝ, f (-u) ^ 2 = f u ^ 2) :
    Integrable (fun u ↦ f u ^ 2) volume := by
  let g : ℝ → ℝ := fun u ↦ f u ^ 2
  have hind_pos : Integrable ((Set.Ici (0 : ℝ)).indicator g) volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ici).2 hpos
  have hind_neg_eq : (fun u : ℝ ↦ (Set.Ici (0 : ℝ)).indicator g (-u)) =
      (Set.Iic (0 : ℝ)).indicator g := by
    ext u; by_cases hu : u ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 (neg_nonneg.2 hu)),
        Set.indicator_of_mem (Set.mem_Iic.2 hu)]; exact hsym u
    · rw [Set.indicator_of_notMem (by simp [Set.mem_Ici]; linarith),
        Set.indicator_of_notMem (Set.mem_Iic.not.2 hu)]
  have hind_neg : Integrable ((Set.Iic (0 : ℝ)).indicator g) volume := by
    rw [← hind_neg_eq]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.2 hind_pos
  have hneg : IntegrableOn g (Set.Iic 0) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Iic).1 hind_neg
  have huniv : IntegrableOn g (Set.Iic 0 ∪ Set.Ici 0) := hneg.union hpos
  rw [Set.Iic_union_Ici] at huniv; exact integrableOn_univ.1 huniv

private lemma tendsto_atTop_zero_iff_memLp_of_parity_ode {a : ℝ} (ha : a ≠ 0) (E : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hode : ∀ u, odeForm2HyperbolicReal a E f u = 0)
    (hsym : ∀ u, f (-u) ^ 2 = f u ^ 2) :
    Tendsto f atTop (𝓝 0) ↔ MemLp f 2 volume := by
  obtain ⟨R, hR⟩ := exists_potentialV_sub_sq_ge_one 1 ha E
  have hq : ∀ u : ℝ, deriv (deriv f) u = (potentialV 1 a u - E ^ 2) * f u := fun u ↦ by
    have h := hode u; rw [odeForm2HyperbolicReal_def] at h
    rw [potentialV_one, potentialV2_apply]; linarith
  constructor
  · intro hlim
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
      (hlim.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
    have hpos : IntegrableOn (fun u ↦ f u ^ 2) (Set.Ici 0) :=
      integrableOn_sq_of_deriv_deriv_eq_mul_bdd hf (fun u _ ↦ hq u)
        (fun u hu ↦ hR u ((le_max_left R R₁).trans hu))
        (fun u hu ↦ (hR₁ u ((le_max_right R R₁).trans hu)).le)
    refine (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).2 ?_
    exact (integrable_sq_of_integrableOn_Ici_of_neg_sq hpos hsym).congr
      (Eventually.of_forall fun u ↦ by simp [Real.norm_eq_abs])
  · intro hmem
    exact (tendsto_atTop_zero_of_deriv_deriv_eq_mul_memLp hf hq ⟨R, hR⟩ hmem).1

/-- Exact equivalence between vanishing at $+\infty$ and $L^2(\mathbb{R})$ membership for
`form2MathieuEven a E` (`a ≠ 0`). -/
theorem tendsto_form2MathieuEven_iff_memLp {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Tendsto (form2MathieuEven a E) atTop (𝓝 0) ↔ MemLp (form2MathieuEven a E) 2 volume :=
  tendsto_atTop_zero_iff_memLp_of_parity_ode ha E ((contDiff_form2MathieuEven a E).of_le le_top)
    (odeForm2HyperbolicReal_form2MathieuEven a E) (fun u ↦ by rw [form2MathieuEven_neg])

/-- Exact equivalence between vanishing at $+\infty$ and $L^2(\mathbb{R})$ membership for
`form2MathieuOdd a E` (`a ≠ 0`). -/
theorem tendsto_form2MathieuOdd_iff_memLp {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Tendsto (form2MathieuOdd a E) atTop (𝓝 0) ↔ MemLp (form2MathieuOdd a E) 2 volume :=
  tendsto_atTop_zero_iff_memLp_of_parity_ode ha E ((contDiff_form2MathieuOdd a E).of_le le_top)
    (odeForm2HyperbolicReal_form2MathieuOdd a E) (fun u ↦ by rw [form2MathieuOdd_neg, neg_sq])

private lemma sinhLiouvilleFun_eq_zero_imp {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℂ}
    (hzero : sinhLiouvilleFun a ψ = 0) : ψ = 0 := by
  ext x
  have hu := congr_fun hzero (coordUOfX a x)
  rw [Pi.zero_apply, sinhLiouvilleFun_apply, ← coordXOfU_apply a (coordUOfX a x),
    coordXOfU_coordUOfX ha x, mul_eq_zero] at hu
  exact hu.resolve_left (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos _))).ne')

private lemma contDiff_sinhLiouvilleFun {a : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (sinhLiouvilleFun a ψ) := by
  rw [sinhLiouvilleFun_def]
  have hw : ContDiff ℝ 2 (fun u : ℝ ↦ (√(|a| * Real.cosh u) : ℂ)) := by
    have hfn : (fun u : ℝ ↦ √(|a| * Real.cosh u)) = fun u ↦ (|a| * Real.cosh u) ^ (1 / 2 : ℝ) :=
      funext fun u ↦ Real.sqrt_eq_rpow _
    have hsqrt : ContDiff ℝ ⊤ (fun u : ℝ ↦ √(|a| * Real.cosh u)) := by
      rw [hfn]
      exact (contDiff_const.mul Real.contDiff_cosh).rpow_const_of_ne
        fun u ↦ (mul_pos (abs_pos.2 ha) (Real.cosh_pos u)).ne'
    exact (Complex.ofRealCLM.contDiff.comp hsqrt).of_le le_top
  exact hw.mul (hψ.comp (contDiff_const.mul (Real.contDiff_sinh.of_le le_top)))

private lemma memLp_const_mul_iff_nonzero {c : ℂ} (hc : c ≠ 0) (f : ℝ → ℂ) :
    MemLp (fun u ↦ c * f u) 2 volume ↔ MemLp f 2 volume :=
  ⟨fun h ↦ (h.const_smul c⁻¹).ae_eq (Eventually.of_forall fun u ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]),
   fun h ↦ h.const_smul c⟩

private lemma form2_eigen_expansion_memLp {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ : ℝ → ℂ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_mem : MemLp ψ 2 volume)
    (hψ_eig : ∀ x, qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) :
    (∀ u, sinhLiouvilleFun a ψ u =
        sinhLiouvilleFun a ψ 0 * (form2MathieuEven a E u : ℂ) +
          deriv (sinhLiouvilleFun a ψ) 0 * (form2MathieuOdd a E u : ℂ)) ∧
      MemLp (fun u ↦ sinhLiouvilleFun a ψ 0 * (form2MathieuEven a E u : ℂ)) 2 volume ∧
      MemLp (fun u ↦ deriv (sinhLiouvilleFun a ψ) 0 * (form2MathieuOdd a E u : ℂ)) 2 volume := by
  let φ := sinhLiouvilleFun a ψ
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_sinhLiouvilleFun ha hψ_cd
  have hφ_mem : MemLp φ 2 volume := by
    change MemLp (sinhLiouvilleFun a ψ) 2 volume; rw [sinhLiouvilleFun_def]
    exact (memLp_two_comp_sinh_weight_iff ha ψ).1 hψ_mem
  have hφ_ode : ∀ u, odeForm2Hyperbolic a E φ u = 0 := fun u ↦ by
    have h0 := (qHam2_eigen_comp_sinh_iff_schrodingerODE ha E hψ_cd u).1
      (hψ_eig (a * Real.sinh u))
    rw [odeForm2Hyperbolic_eq_neg_schrodingerODE, h0, neg_zero]
  have hexp : ∀ u, φ u = φ 0 * (form2MathieuEven a E u : ℂ) +
      deriv φ 0 * (form2MathieuOdd a E u : ℂ) :=
    eq_mul_form2MathieuEven_add_mul_form2MathieuOdd_complex
      (hφ_cd.differentiable (by norm_num)) (hφ_cd.deriv'.differentiable one_ne_zero) hφ_ode
  have hφ_neg_mem : MemLp (fun u ↦ φ (-u)) 2 volume :=
    hφ_mem.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hev_mem : MemLp (fun u ↦ (1 / 2 : ℂ) * (φ u + φ (-u))) 2 volume :=
    ((hφ_mem.add hφ_neg_mem).const_smul (1 / 2 : ℂ)).ae_eq
      (Eventually.of_forall fun u ↦ by simp [smul_eq_mul])
  have hodd_mem : MemLp (fun u ↦ (1 / 2 : ℂ) * (φ u - φ (-u))) 2 volume :=
    ((hφ_mem.sub hφ_neg_mem).const_smul (1 / 2 : ℂ)).ae_eq
      (Eventually.of_forall fun u ↦ by simp [smul_eq_mul])
  have hev_eq : (fun u ↦ (1 / 2 : ℂ) * (φ u + φ (-u))) =
      fun u ↦ φ 0 * (form2MathieuEven a E u : ℂ) := by
    ext u; rw [hexp u, hexp (-u), form2MathieuEven_neg, form2MathieuOdd_neg]; push_cast; ring
  have hodd_eq : (fun u ↦ (1 / 2 : ℂ) * (φ u - φ (-u))) =
      fun u ↦ deriv φ 0 * (form2MathieuOdd a E u : ℂ) := by
    ext u; rw [hexp u, hexp (-u), form2MathieuEven_neg, form2MathieuOdd_neg]; push_cast; ring
  exact ⟨hexp, hev_eq ▸ hev_mem, hodd_eq ▸ hodd_mem⟩

/-- Exact characterization of even $L^2(\mathbb{R})$ eigenfunctions of `qHam2 a` at eigenvalue
$E^2 + a^4$ (`a ≠ 0`). -/
theorem qHam2_even_eigen_iff_tendsto_form2MathieuEven {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    (∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ (∀ x, ψ (-x) = ψ x) ∧ ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧
        ∀ x, qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) ↔
      Tendsto (form2MathieuEven a E) atTop (𝓝 0) := by
  constructor
  · rintro ⟨ψ, hψ_ne, hψ_even, hψ_cd, hψ_mem, hψ_eig⟩
    obtain ⟨hexp, hev_mem, _⟩ := form2_eigen_expansion_memLp ha E hψ_cd hψ_mem hψ_eig
    have hφ_even : ∀ u, sinhLiouvilleFun a ψ (-u) = sinhLiouvilleFun a ψ u := fun u ↦ by
      simp only [sinhLiouvilleFun_apply, Real.cosh_neg, Real.sinh_neg, mul_neg, hψ_even]
    have hd0 : deriv (sinhLiouvilleFun a ψ) 0 = 0 := deriv_zero_eq_zero_of_even hφ_even
    have hφ0 : sinhLiouvilleFun a ψ 0 ≠ 0 := fun h0 ↦ hψ_ne <| sinhLiouvilleFun_eq_zero_imp ha <|
      funext fun u ↦ by rw [hexp u, h0, hd0, zero_mul, zero_mul, add_zero]; rfl
    rw [tendsto_form2MathieuEven_iff_memLp ha E, memLp_real_iff_ofReal]
    exact (memLp_const_mul_iff_nonzero hφ0 _).1 hev_mem
  · intro hlim
    refine ⟨form2EigenfunctionEven a E, ?_, form2EigenfunctionEven_neg a E,
      (contDiff_form2EigenfunctionEven ha E).of_le le_top, ?_, qHam2_form2EigenfunctionEven ha E⟩
    · intro h0; have hval := congr_fun h0 0
      rw [form2EigenfunctionEven_apply, coordUOfX_apply, zero_div, Real.arsinh_zero,
        form2MathieuEven_zero, Complex.ofReal_one, mul_one, Pi.zero_apply] at hval
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne' hval
    · rwa [memLp_two_comp_sinh_weight_iff ha, ← sinhLiouvilleFun_def,
        sinhLiouvilleFun_form2EigenfunctionEven ha E, ← memLp_real_iff_ofReal,
        ← tendsto_form2MathieuEven_iff_memLp ha E]

/-- Exact characterization of odd $L^2(\mathbb{R})$ eigenfunctions of `qHam2 a` at eigenvalue
$E^2 + a^4$ (`a ≠ 0`). -/
theorem qHam2_odd_eigen_iff_tendsto_form2MathieuOdd {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    (∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ (∀ x, ψ (-x) = -ψ x) ∧ ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧
        ∀ x, qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) ↔
      Tendsto (form2MathieuOdd a E) atTop (𝓝 0) := by
  constructor
  · rintro ⟨ψ, hψ_ne, hψ_odd, hψ_cd, hψ_mem, hψ_eig⟩
    obtain ⟨hexp, _, hodd_mem⟩ := form2_eigen_expansion_memLp ha E hψ_cd hψ_mem hψ_eig
    have hφ0 : sinhLiouvilleFun a ψ 0 = 0 := by
      have h0 := hψ_odd 0; rw [neg_zero] at h0
      have hz : ψ 0 = 0 := (mul_eq_zero.mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h0))
        |>.resolve_left two_ne_zero
      rw [sinhLiouvilleFun_apply, Real.sinh_zero, mul_zero, hz, mul_zero]
    have hd0 : deriv (sinhLiouvilleFun a ψ) 0 ≠ 0 := fun hd ↦ hψ_ne <|
      sinhLiouvilleFun_eq_zero_imp ha <| funext fun u ↦ by
        rw [hexp u, hφ0, hd, zero_mul, zero_mul, add_zero]; rfl
    rw [tendsto_form2MathieuOdd_iff_memLp ha E, memLp_real_iff_ofReal]
    exact (memLp_const_mul_iff_nonzero hd0 _).1 hodd_mem
  · intro hlim
    refine ⟨form2EigenfunctionOdd a E, ?_, form2EigenfunctionOdd_neg a E,
      (contDiff_form2EigenfunctionOdd ha E).of_le le_top, ?_, qHam2_form2EigenfunctionOdd ha E⟩
    · intro h0
      have hliouv := congrArg (sinhLiouvilleFun a) h0
      rw [sinhLiouvilleFun_form2EigenfunctionOdd ha E] at hliouv
      have hzero : form2MathieuOdd a E = 0 := funext fun u ↦ by
        have hu := congr_fun hliouv u
        rwa [sinhLiouvilleFun_apply, Pi.zero_apply, mul_zero, Complex.ofReal_eq_zero] at hu
      have hd : deriv (form2MathieuOdd a E) 0 = deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
        rw [hzero]; rfl
      rw [deriv_form2MathieuOdd_zero, deriv_const] at hd; exact one_ne_zero hd
    · rwa [memLp_two_comp_sinh_weight_iff ha, ← sinhLiouvilleFun_def,
        sinhLiouvilleFun_form2EigenfunctionOdd ha E, ← memLp_real_iff_ofReal,
        ← tendsto_form2MathieuOdd_iff_memLp ha E]

/-- Exact $L^2(\mathbb{R})$ eigenvalue characterization for `qHam2 a` (`a ≠ 0`), replacing the
simultaneous condition in Eq. (`m-sc-bound`, `article2-v5.tex:739-740`) by the disjunction:
$E^2 + a^4$ has a nontrivial $C^2 \cap L^2(\mathbb{R})$ eigenfunction if and only if
either `form2MathieuEven a E` or `form2MathieuOdd a E` tends to $0$ at $+\infty$. -/
theorem qHam2_eigen_iff_tendsto_form2Mathieu {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    (∃ ψ : ℝ → ℂ, ψ ≠ 0 ∧ ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧
        ∀ x, qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) ↔
      Tendsto (form2MathieuEven a E) atTop (𝓝 0) ∨
        Tendsto (form2MathieuOdd a E) atTop (𝓝 0) := by
  constructor
  · rintro ⟨ψ, hψ_ne, hψ_cd, hψ_mem, hψ_eig⟩
    obtain ⟨hexp, hev_mem, hodd_mem⟩ := form2_eigen_expansion_memLp ha E hψ_cd hψ_mem hψ_eig
    by_cases hφ0 : sinhLiouvilleFun a ψ 0 = 0
    · right
      have hd0 : deriv (sinhLiouvilleFun a ψ) 0 ≠ 0 := fun hd ↦ hψ_ne <|
        sinhLiouvilleFun_eq_zero_imp ha <| funext fun u ↦ by
          rw [hexp u, hφ0, hd, zero_mul, zero_mul, add_zero]; rfl
      rw [tendsto_form2MathieuOdd_iff_memLp ha E, memLp_real_iff_ofReal]
      exact (memLp_const_mul_iff_nonzero hd0 _).1 hodd_mem
    · left; rw [tendsto_form2MathieuEven_iff_memLp ha E, memLp_real_iff_ofReal]
      exact (memLp_const_mul_iff_nonzero hφ0 _).1 hev_mem
  · rintro (hE | hO)
    · obtain ⟨ψ, hψ_ne, _, hψ_cd, hψ_mem, hψ_eig⟩ :=
        (qHam2_even_eigen_iff_tendsto_form2MathieuEven ha E).2 hE
      exact ⟨ψ, hψ_ne, hψ_cd, hψ_mem, hψ_eig⟩
    · obtain ⟨ψ, hψ_ne, _, hψ_cd, hψ_mem, hψ_eig⟩ :=
        (qHam2_odd_eigen_iff_tendsto_form2MathieuOdd ha E).2 hO
      exact ⟨ψ, hψ_ne, hψ_cd, hψ_mem, hψ_eig⟩

/-- Non-degeneracy (simplicity) of the $L^2(\mathbb{R})$ spectrum of `qHam2 a`: any two
$C^2 \cap L^2(\mathbb{R})$ eigenfunctions at the same energy $E^2 + a^4$ are linearly
dependent over $\mathbb{C}$ (`a ≠ 0`). -/
theorem qHam2_eigenspace_linearDependent {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ₁ ψ₂ : ℝ → ℂ}
    (hψ₁_cd : ContDiff ℝ 2 ψ₁) (hψ₂_cd : ContDiff ℝ 2 ψ₂)
    (hψ₁_mem : MemLp ψ₁ 2 volume) (hψ₂_mem : MemLp ψ₂ 2 volume)
    (hψ₁_eig : ∀ x, qHam2 a ψ₁ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ₁ x)
    (hψ₂_eig : ∀ x, qHam2 a ψ₂ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ₂ x) :
    ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ ∀ x, c₁ * ψ₁ x + c₂ * ψ₂ x = 0 := by
  obtain ⟨hexp₁, hev₁, hodd₁⟩ := form2_eigen_expansion_memLp ha E hψ₁_cd hψ₁_mem hψ₁_eig
  obtain ⟨hexp₂, hev₂, hodd₂⟩ := form2_eigen_expansion_memLp ha E hψ₂_cd hψ₂_mem hψ₂_eig
  let φ₁ := sinhLiouvilleFun a ψ₁
  let φ₂ := sinhLiouvilleFun a ψ₂
  have hcomb : ∀ c₁ c₂ : ℂ, (∀ u, c₁ * φ₁ u + c₂ * φ₂ u = 0) →
      ∀ x, c₁ * ψ₁ x + c₂ * ψ₂ x = 0 := fun c₁ c₂ hφ x ↦ by
    have h0 := hφ (coordUOfX a x)
    dsimp only [φ₁, φ₂] at h0
    rw [sinhLiouvilleFun_apply, sinhLiouvilleFun_apply,
      ← coordXOfU_apply a (coordUOfX a x), coordXOfU_coordUOfX ha x] at h0
    have hnz : (√(|a| * Real.cosh (coordUOfX a x)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 (mul_pos (abs_pos.2 ha) (Real.cosh_pos _))).ne'
    exact (mul_eq_zero.mp (by linear_combination h0 :
      (√(|a| * Real.cosh (coordUOfX a x)) : ℂ) * (c₁ * ψ₁ x + c₂ * ψ₂ x) = 0)).resolve_left hnz
  by_cases hodd_mem : MemLp (form2MathieuOdd a E) 2 volume
  · have heven_nmem : ¬ MemLp (form2MathieuEven a E) 2 volume :=
      fun h ↦ not_both_form2Mathieu_memLp ha E ⟨h, hodd_mem⟩
    have hφ₁0 : φ₁ 0 = 0 := by_contra fun hne ↦ heven_nmem <|
      (memLp_real_iff_ofReal _ 2).2 ((memLp_const_mul_iff_nonzero hne _).1 hev₁)
    have hφ₂0 : φ₂ 0 = 0 := by_contra fun hne ↦ heven_nmem <|
      (memLp_real_iff_ofReal _ 2).2 ((memLp_const_mul_iff_nonzero hne _).1 hev₂)
    by_cases hd₁ : deriv φ₁ 0 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, hcomb 1 0 fun u ↦ ?_⟩
      dsimp only [φ₁] at *; rw [hexp₁ u, hφ₁0, hd₁]; ring
    · refine ⟨deriv φ₂ 0, -deriv φ₁ 0, Or.inr (neg_ne_zero.mpr hd₁), hcomb _ _ fun u ↦ ?_⟩
      dsimp only [φ₁, φ₂] at *; rw [hexp₁ u, hexp₂ u, hφ₁0, hφ₂0]; ring
  · have hd₁ : deriv φ₁ 0 = 0 := by_contra fun hne ↦ hodd_mem <|
      (memLp_real_iff_ofReal _ 2).2 ((memLp_const_mul_iff_nonzero hne _).1 hodd₁)
    have hd₂ : deriv φ₂ 0 = 0 := by_contra fun hne ↦ hodd_mem <|
      (memLp_real_iff_ofReal _ 2).2 ((memLp_const_mul_iff_nonzero hne _).1 hodd₂)
    by_cases hφ₁0 : φ₁ 0 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, hcomb 1 0 fun u ↦ ?_⟩
      dsimp only [φ₁] at *; rw [hexp₁ u, hφ₁0, hd₁]; ring
    · refine ⟨φ₂ 0, -φ₁ 0, Or.inr (neg_ne_zero.mpr hφ₁0), hcomb _ _ fun u ↦ ?_⟩
      dsimp only [φ₁, φ₂] at *; rw [hexp₁ u, hexp₂ u, hd₁, hd₂]; ring

end L2Characterization

section SharpAsymptoticDecayAndDichotomy

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop :=
  tendsto_atTop_mono (fun u ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)])
    (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)

private lemma potentialV_ge_sinh_sub_three_fourths (I : Fin 3) (a u : ℝ) :
    a ^ 4 * Real.sinh u ^ 2 - 3 / 4 ≤ potentialV I a u := by
  have ht0 : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
  have ht1 : Real.tanh u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one u)
  fin_cases I <;> simp only [Fin.reduceFinMk, potentialV_zero, potentialV_one, potentialV_two,
    potentialV1_apply, potentialV2_apply, potentialV3_apply] <;> linarith

private lemma hasDerivAt_exp_neg_a_sq_cosh (a u : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-a ^ 2 * Real.cosh t))
      (-a ^ 2 * Real.sinh u * Real.exp (-a ^ 2 * Real.cosh u)) u := by
  convert ((Real.hasDerivAt_cosh u).const_mul (-a ^ 2)).exp using 1; ring

private lemma deriv_deriv_exp_neg_a_sq_cosh (a u : ℝ) :
    deriv (deriv fun t ↦ Real.exp (-a ^ 2 * Real.cosh t)) u =
      (a ^ 4 * Real.sinh u ^ 2 - a ^ 2 * Real.cosh u) *
        Real.exp (-a ^ 2 * Real.cosh u) := by
  rw [show deriv (fun t ↦ Real.exp (-a ^ 2 * Real.cosh t)) =
      fun t ↦ -a ^ 2 * Real.sinh t * Real.exp (-a ^ 2 * Real.cosh t) from
    funext fun t ↦ (hasDerivAt_exp_neg_a_sq_cosh a t).deriv]
  rw [(((Real.hasDerivAt_sinh u).const_mul (-a ^ 2)).fun_mul
    (hasDerivAt_exp_neg_a_sq_cosh a u)).deriv]; ring

private lemma barrier_le_zero_of_ode_tendsto_zero {R C : ℝ} {h q b : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (hb : Differentiable ℝ b) (hb' : Differentiable ℝ (deriv b))
    (hh_ode : ∀ u ≥ R, deriv (deriv h) u = q u * h u)
    (hb_ineq : ∀ u ≥ R, deriv (deriv b) u ≤ q u * b u)
    (hq_ge : ∀ u ≥ R, 1 ≤ q u) (hC : 0 ≤ C)
    (hR : h R ≤ C * b R) (hh_lim : Tendsto h atTop (𝓝 0)) (hb_lim : Tendsto b atTop (𝓝 0)) :
    ∀ u ≥ R, h u ≤ C * b u := by
  let g : ℝ → ℝ := fun u ↦ h u - C * b u
  have hg : Differentiable ℝ g := hh.sub (hb.const_mul C)
  have hg1 : ∀ u, deriv g u = deriv h u - C * deriv b u := fun u ↦
    ((hh u).hasDerivAt.sub ((hb u).hasDerivAt.const_mul C)).deriv
  have hg' : Differentiable ℝ (deriv g) := by rw [funext hg1]; exact hh'.sub (hb'.const_mul C)
  have hg2 : ∀ u, deriv (deriv g) u = deriv (deriv h) u - C * deriv (deriv b) u := fun u ↦ by
    rw [funext hg1]; exact ((hh' u).hasDerivAt.sub ((hb' u).hasDerivAt.const_mul C)).deriv
  have hg_lim : Tendsto g atTop (𝓝 0) := by simpa [g] using hh_lim.sub (hb_lim.const_mul C)
  by_contra! hcontra
  obtain ⟨u₀, hu₀_ge, hu₀_lt_h⟩ := hcontra
  have hu₀_pos : 0 < g u₀ := sub_pos.2 hu₀_lt_h
  obtain ⟨R₂_raw, hR₂_raw⟩ := eventually_atTop.1 (hg_lim.eventually (gt_mem_nhds hu₀_pos))
  let R₂ := max (u₀ + 1) R₂_raw
  have hu₀_lt : u₀ < R₂ := lt_of_lt_of_le (lt_add_one u₀) (le_max_left _ _)
  have hgR₂ : g R₂ < g u₀ := hR₂_raw R₂ (le_max_right _ _)
  obtain ⟨u_max, hu_max_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u₀, hu₀_ge, hu₀_lt.le⟩ hg.continuous.continuousOn
  have hgumax_pos : 0 < g u_max := hu₀_pos.trans_le (hu_max ⟨hu₀_ge, hu₀_lt.le⟩)
  have hne_R : u_max ≠ R := fun heq ↦ by
    rw [heq] at hgumax_pos; change 0 < h R - C * b R at hgumax_pos; linarith
  have hne_R₂ : u_max ≠ R₂ := fun heq ↦ by
    have hle : g u₀ ≤ g u_max := hu_max ⟨hu₀_ge, hu₀_lt.le⟩; rw [heq] at hle; linarith
  have hu_max_Ioo : u_max ∈ Set.Ioo R R₂ :=
    ⟨lt_of_le_of_ne hu_max_mem.1 hne_R.symm, lt_of_le_of_ne hu_max_mem.2 hne_R₂⟩
  have hloc : IsLocalMax g u_max := hu_max.isLocalMax (Icc_mem_nhds hu_max_Ioo.1 hu_max_Ioo.2)
  have hd_zero : deriv g u_max = 0 := hloc.deriv_eq_zero
  have hdd_pos : 0 < deriv (deriv g) u_max := by
    rw [hg2 u_max, hh_ode u_max hu_max_mem.1]
    have hqb := mul_le_mul_of_nonneg_left (hb_ineq u_max hu_max_mem.1) hC
    have hq1 := hq_ge u_max hu_max_mem.1
    have hpos_rhs : 0 < q u_max * g u_max := mul_pos (by linarith) hgumax_pos
    change 0 < q u_max * h u_max - C * deriv (deriv b) u_max
    have : q u_max * (C * b u_max) = C * (q u_max * b u_max) := by ring
    dsimp only [g] at hpos_rhs; linarith
  have hslope_pos : ∀ᶠ t in 𝓝[>] u_max, 0 < slope (deriv g) u_max t :=
    ((hasDerivAt_iff_tendsto_slope.1 (hg' u_max).hasDerivAt).mono_left
      (nhdsWithin_mono u_max fun _ ht ↦ ne_of_gt ht)).eventually (lt_mem_nhds hdd_pos)
  obtain ⟨t₀, ht₀_gt, ht₀_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hslope_pos.and (nhdsWithin_le_nhds hloc))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht₀_gt
    hg.continuous.continuousOn fun x _ ↦ (hg x).hasDerivAt
  have hslope_ξ : 0 < slope (deriv g) u_max ξ := (ht₀_sub ⟨hξ_mem.1, hξ_mem.2.le⟩).1
  rw [slope_def_field, hd_zero, sub_zero, div_pos_iff] at hslope_ξ
  have hd_ξ_pos : 0 < deriv g ξ :=
    hslope_ξ.elim And.left fun ⟨_, h2⟩ ↦ absurd hξ_mem.1 (by linarith)
  have ht₀_le : g t₀ ≤ g u_max := (ht₀_sub ⟨ht₀_gt, le_rfl⟩).2
  have hdiv_nonpos : (g t₀ - g u_max) / (t₀ - u_max) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht₀_le) (sub_pos.2 ht₀_gt).le
  linarith

/-- Super-exponential decay bound for $C^2$ real solutions of the Schrödinger ODE
$-f'' + (V_I - E^2) f = 0$ that vanish at $+\infty$ (`I : Fin 3`, `a ≠ 0`):
$|f(u)| \le C e^{-a^2 \cosh u}$ for $u \ge R$. -/
theorem abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero (I : Fin 3) {a : ℝ}
    (ha : a ≠ 0) (E : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ u : ℝ, schrodingerODEReal (potentialV I a) E f u = 0)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ u ≥ R, |f u| ≤ C * Real.exp (-a ^ 2 * Real.cosh u) := by
  obtain ⟨R₁, hR₁⟩ := exists_potentialV_sub_sq_ge_one I ha E
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    ((tendsto_cosh_atTop.const_mul_atTop (sq_pos_of_ne_zero ha)).eventually
      (eventually_ge_atTop (3 / 4 + E ^ 2)))
  let R := max R₁ R₂
  let b : ℝ → ℝ := fun u ↦ Real.exp (-a ^ 2 * Real.cosh u)
  have hb_diff : Differentiable ℝ b := fun u ↦ (hasDerivAt_exp_neg_a_sq_cosh a u).differentiableAt
  have hb_deriv : deriv b = fun u ↦ -a ^ 2 * Real.sinh u * b u :=
    funext fun u ↦ (hasDerivAt_exp_neg_a_sq_cosh a u).deriv
  have hb'_diff : Differentiable ℝ (deriv b) := by
    rw [hb_deriv]; exact ((differentiable_const _).mul Real.differentiable_sinh).mul hb_diff
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hrew : b = fun u ↦ Real.exp (-(a ^ 2 * Real.cosh u)) := funext fun u ↦ by
      dsimp only [b]; rw [neg_mul]
    rw [hrew]; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_cosh_atTop.const_mul_atTop (sq_pos_of_ne_zero ha))
  have hq_ge : ∀ u ≥ R, 1 ≤ potentialV I a u - E ^ 2 :=
    fun u hu ↦ hR₁ u ((le_max_left R₁ R₂).trans hu)
  have hb_ineq : ∀ u ≥ R, deriv (deriv b) u ≤ (potentialV I a u - E ^ 2) * b u := fun u hu ↦ by
    rw [show deriv (deriv b) u = (a ^ 4 * Real.sinh u ^ 2 - a ^ 2 * Real.cosh u) * b u from
      deriv_deriv_exp_neg_a_sq_cosh a u]
    have hV := potentialV_ge_sinh_sub_three_fourths I a u
    have hch := hR₂ u ((le_max_right R₁ R₂).trans hu)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  let C : ℝ := |f R| / b R
  have hC : 0 ≤ C := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hCR : |f R| ≤ C * b R := by dsimp only [C]; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := hf.deriv'.differentiable one_ne_zero
  have hf_ode : ∀ u ≥ R, deriv (deriv f) u = (potentialV I a u - E ^ 2) * f u := fun u _ ↦ by
    have h := hode u; rw [schrodingerODEReal_def] at h; linarith
  have htop := barrier_le_zero_of_ode_tendsto_zero hf_diff hf'_diff hb_diff hb'_diff
    hf_ode hb_ineq hq_ge hC ((le_abs_self (f R)).trans hCR) hlim hb_lim
  let nf : ℝ → ℝ := fun u ↦ -f u
  have hnf_diff : Differentiable ℝ nf := fun u ↦ (hf_diff u).neg
  have hnf_deriv : deriv nf = fun u ↦ -deriv f u :=
    funext fun u ↦ (hf_diff u).hasDerivAt.fun_neg.deriv
  have hnf'_diff : Differentiable ℝ (deriv nf) := by
    rw [hnf_deriv]; exact fun u ↦ (hf'_diff u).neg
  have hnf_ode : ∀ u ≥ R, deriv (deriv nf) u = (potentialV I a u - E ^ 2) * nf u := fun u hu ↦ by
    rw [hnf_deriv, (hf'_diff u).hasDerivAt.fun_neg.deriv, hf_ode u hu]; dsimp only [nf]; ring
  have hbot := barrier_le_zero_of_ode_tendsto_zero hnf_diff hnf'_diff hb_diff hb'_diff
    hnf_ode hb_ineq hq_ge hC ((neg_le_abs (f R)).trans hCR)
    (by simpa [nf] using hlim.neg) hb_lim
  exact ⟨R, C, hC, fun u hu ↦ abs_le.2 ⟨by linarith [hbot u hu], htop u hu⟩⟩

private lemma schrodingerODE_re_im {I : Fin 3} {a E : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ u : ℝ, schrodingerODE (potentialV I a) E φ u = 0) :
    (ContDiff ℝ 2 (fun u ↦ (φ u).re) ∧
        ∀ u : ℝ, schrodingerODEReal (potentialV I a) E (fun t ↦ (φ t).re) u = 0) ∧
      (ContDiff ℝ 2 (fun u ↦ (φ u).im) ∧
        ∀ u : ℝ, schrodingerODEReal (potentialV I a) E (fun t ↦ (φ t).im) u = 0) := by
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ'1 := hφ.deriv'.differentiable one_ne_zero
  have hd_re : deriv (fun u ↦ (φ u).re) = fun u ↦ (deriv φ u).re :=
    funext fun u ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hφ1 u).hasDerivAt).deriv
  have hd_im : deriv (fun u ↦ (φ u).im) = fun u ↦ (deriv φ u).im :=
    funext fun u ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hφ1 u).hasDerivAt).deriv
  refine ⟨⟨(Complex.reCLM.contDiff.of_le le_top).comp hφ, fun u ↦ ?_⟩,
    ⟨(Complex.imCLM.contDiff.of_le le_top).comp hφ, fun u ↦ ?_⟩⟩
  · have hd2 : deriv (deriv fun t ↦ (φ t).re) u = (deriv (deriv φ) u).re := by
      rw [hd_re]; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hφ'1 u).hasDerivAt).deriv
    rw [schrodingerODEReal_def, hd2]
    have h0 := congrArg Complex.re (hode u)
    rwa [schrodingerODE_def, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul] at h0
  · have hd2 : deriv (deriv fun t ↦ (φ t).im) u = (deriv (deriv φ) u).im := by
      rw [hd_im]; exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hφ'1 u).hasDerivAt).deriv
    rw [schrodingerODEReal_def, hd2]
    have h0 := congrArg Complex.im (hode u)
    rwa [schrodingerODE_def, Complex.add_im, Complex.neg_im, Complex.im_ofReal_mul] at h0

/-- Sharp asymptotic vanishing and global exponential decay $O(e^{-|a x|})$ (`article2-v5.tex:436,
447`, `Wave-inf`, `wave-inf-pm`) for every $C^2 \cap L^2(\mathbb{R})$ eigenfunction $\psi$ of the
position-space Hamiltonian `qHamI` (`I : Fin 3`, `a ≠ 0`) at energy $E^2 + a^4$. -/
theorem norm_le_mul_exp_neg_abs_mul_of_qHam_eigen_memLp (I : Fin 3) {a : ℝ} (ha : a ≠ 0) (E : ℝ)
    {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_mem : MemLp ψ 2 volume)
    (hψ_eig : ∀ x : ℝ, (match I with
      | 0 => qHam1 a ψ x | 1 => qHam2 a ψ x | 2 => qHam3 a ψ x) =
      ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) :
    (Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-|a| * |x|) := by
  let φ := sinhLiouvilleFun a ψ
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_sinhLiouvilleFun ha hψ_cd
  have hφ_mem : MemLp φ 2 volume := by
    change MemLp (sinhLiouvilleFun a ψ) 2 volume; rw [sinhLiouvilleFun_def]
    exact (memLp_two_comp_sinh_weight_iff ha ψ).1 hψ_mem
  have hφ_ode : ∀ u, schrodingerODE (potentialV I a) E φ u = 0 :=
    (qHam_eigen_iff_schrodingerODE_sinhLiouvilleFun I ha E hψ_cd).1 hψ_eig
  have hφ_top := (tendsto_atTop_zero_of_schrodingerODE_memLp ha hφ_cd hφ_ode hφ_mem).1
  have hφ_bot := (tendsto_atBot_zero_of_schrodingerODE_memLp ha hφ_cd hφ_ode hφ_mem).1
  let φn : ℝ → ℂ := fun u ↦ φ (-u)
  have hφn_cd : ContDiff ℝ 2 φn := hφ_cd.comp contDiff_neg
  have hφn_ode : ∀ u, schrodingerODE (potentialV I a) E φn u = 0 := fun u ↦ by
    have hd1 : deriv φn = fun t ↦ -deriv φ (-t) := funext (deriv_comp_neg φ)
    have hd2 : deriv (deriv φn) u = deriv (deriv φ) (-u) := by
      rw [hd1, deriv.fun_neg, deriv_comp_neg (deriv φ) u, neg_neg]
    have h := hφ_ode (-u)
    rw [schrodingerODE_def, potentialV_neg] at h; rw [schrodingerODE_def, hd2]; exact h
  have hφn_top : Tendsto φn atTop (𝓝 0) := hφ_bot.comp tendsto_neg_atTop_atBot
  obtain ⟨⟨hre_cd, hre_ode⟩, ⟨him_cd, him_ode⟩⟩ := schrodingerODE_re_im hφ_cd hφ_ode
  obtain ⟨⟨hren_cd, hren_ode⟩, ⟨himn_cd, himn_ode⟩⟩ := schrodingerODE_re_im hφn_cd hφn_ode
  obtain ⟨R₁, C₁, _, hbd₁⟩ := abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero
    I ha E hre_cd hre_ode (Complex.continuous_re.continuousAt.tendsto.comp hφ_top)
  obtain ⟨R₂, C₂, _, hbd₂⟩ := abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero
    I ha E him_cd him_ode (Complex.continuous_im.continuousAt.tendsto.comp hφ_top)
  obtain ⟨R₃, C₃, _, hbd₃⟩ := abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero
    I ha E hren_cd hren_ode (Complex.continuous_re.continuousAt.tendsto.comp hφn_top)
  obtain ⟨R₄, C₄, _, hbd₄⟩ := abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero
    I ha E himn_cd himn_ode (Complex.continuous_im.continuousAt.tendsto.comp hφn_top)
  let R := max (max (max R₁ R₂) (max R₃ R₄)) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  let w : ℝ → ℝ := fun u ↦ ‖φ u‖ * Real.exp (a ^ 2 * Real.cosh u)
  have hw_cont : Continuous w :=
    hφ_cd.continuous.norm.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))
  obtain ⟨u_m, _, hu_m⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), Set.mem_Icc.2 ⟨neg_nonpos.2 hR0, hR0⟩⟩ hw_cont.continuousOn
  let M := w u_m
  let Cφ := max (max (C₁ + C₂) (C₃ + C₄)) (max M 1)
  have hCφ_pos : 0 < Cφ := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_right _ _))
  have hφ_bd : ∀ u : ℝ, ‖φ u‖ ≤ Cφ * Real.exp (-a ^ 2 * Real.cosh u) := fun u ↦ by
    rcases le_or_gt R u with huR | huR
    · have h1 := hbd₁ u ((le_max_left R₁ R₂).trans ((le_max_left _ _).trans
        ((le_max_left _ (0 : ℝ)).trans huR)))
      have h2 := hbd₂ u ((le_max_right R₁ R₂).trans ((le_max_left _ _).trans
        ((le_max_left _ (0 : ℝ)).trans huR)))
      have hnorm := Complex.norm_le_abs_re_add_abs_im (φ u)
      have hC_le : C₁ + C₂ ≤ Cφ := (le_max_left _ (C₃ + C₄)).trans (le_max_left _ _)
      calc ‖φ u‖ ≤ (C₁ + C₂) * Real.exp (-a ^ 2 * Real.cosh u) := by linarith
        _ ≤ Cφ * Real.exp (-a ^ 2 * Real.cosh u) :=
          mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    · rcases le_or_gt u (-R) with humR | humR
      · have h3 := hbd₃ (-u) ((le_max_left R₃ R₄).trans ((le_max_right _ _).trans
          ((le_max_left _ (0 : ℝ)).trans (by linarith))))
        have h4 := hbd₄ (-u) ((le_max_right R₃ R₄).trans ((le_max_right _ _).trans
          ((le_max_left _ (0 : ℝ)).trans (by linarith))))
        have hnorm : ‖φ u‖ ≤ |(φ (-(-u))).re| + |(φ (-(-u))).im| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (φ u)
        have hC_le : C₃ + C₄ ≤ Cφ := (le_max_right (C₁ + C₂) _).trans (le_max_left _ _)
        rw [Real.cosh_neg] at h3 h4
        calc ‖φ u‖ ≤ (C₃ + C₄) * Real.exp (-a ^ 2 * Real.cosh u) := by linarith
          _ ≤ Cφ * Real.exp (-a ^ 2 * Real.cosh u) :=
            mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      · have hwm : w u ≤ M := hu_m ⟨humR.le, huR.le⟩
        have hexp_mul : Real.exp (a ^ 2 * Real.cosh u) * Real.exp (-a ^ 2 * Real.cosh u) = 1 := by
          rw [← Real.exp_add]; simp
        have hM_le : M ≤ Cφ := (le_max_left M 1).trans (le_max_right _ _)
        calc ‖φ u‖ = w u * Real.exp (-a ^ 2 * Real.cosh u) := by
              dsimp only [w]; rw [mul_assoc, hexp_mul, mul_one]
          _ ≤ M * Real.exp (-a ^ 2 * Real.cosh u) :=
              mul_le_mul_of_nonneg_right hwm (Real.exp_pos _).le
          _ ≤ Cφ * Real.exp (-a ^ 2 * Real.cosh u) :=
              mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
  let C := Cφ / √|a|
  have hsqa_pos : 0 < √|a| := Real.sqrt_pos.2 (abs_pos.2 ha)
  have hC_pos : 0 < C := div_pos hCφ_pos hsqa_pos
  have hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-|a| * |x|) := fun x ↦ by
    let u := coordUOfX a x
    have hx : a * Real.sinh u = x := by rw [← coordXOfU_apply a u, coordXOfU_coordUOfX ha x]
    have hsqrt_le : √|a| ≤ √(|a| * Real.cosh u) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (abs_nonneg a) (Real.one_le_cosh u))
    have hnorm_φ : ‖φ u‖ = √(|a| * Real.cosh u) * ‖ψ x‖ := by
      dsimp only [φ]
      rw [sinhLiouvilleFun_apply, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsinh_le : |Real.sinh u| ≤ Real.cosh u := by
      have h := sq_lt_sq.1 (by linarith [Real.cosh_sq_sub_sinh_sq u] :
        Real.sinh u ^ 2 < Real.cosh u ^ 2)
      rw [abs_of_pos (Real.cosh_pos u)] at h; exact h.le
    have hexp_le : -a ^ 2 * Real.cosh u ≤ -|a| * |x| := by
      have hx_eq : |a| * |x| = a ^ 2 * |Real.sinh u| := by
        rw [← hx, abs_mul, ← mul_assoc, ← sq, sq_abs]
      linarith [mul_le_mul_of_nonneg_left hsinh_le (sq_nonneg a)]
    have h1 : √|a| * ‖ψ x‖ ≤ Cφ * Real.exp (-|a| * |x|) := calc
      √|a| * ‖ψ x‖ ≤ √(|a| * Real.cosh u) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)
      _ = ‖φ u‖ := hnorm_φ.symm
      _ ≤ Cφ * Real.exp (-a ^ 2 * Real.cosh u) := hφ_bd u
      _ ≤ Cφ * Real.exp (-|a| * |x|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hCφ_pos.le
    exact (le_div_iff₀' hsqa_pos).2 h1 |>.trans_eq (by dsimp only [C]; ring)
  have hexp_top : Tendsto (fun x : ℝ ↦ C * Real.exp (-|a| * |x|)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ C * Real.exp (-(|a| * x))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (abs_pos.2 ha))).const_mul C
    exact h0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [abs_of_nonneg hx, neg_mul])
  have hexp_bot : Tendsto (fun x : ℝ ↦ C * Real.exp (-|a| * |x|)) atBot (𝓝 0) :=
    (hexp_top.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
      dsimp only [Function.comp_apply]; rw [abs_neg]
  refine ⟨⟨tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hψ_bd hexp_top),
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hψ_bd hexp_bot)⟩, C, hC_pos, hψ_bd⟩

/-- Corollary of `norm_le_mul_exp_neg_abs_mul_of_qHam_eigen_memLp` matching $e^{-|a x|}$ verbatim
(`article2-v5.tex:436, 447`, `Wave-inf`, `wave-inf-pm`). -/
theorem norm_le_mul_exp_neg_abs_of_qHam_eigen_memLp (I : Fin 3) {a : ℝ} (ha : a ≠ 0) (E : ℝ)
    {ψ : ℝ → ℂ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_mem : MemLp ψ 2 volume)
    (hψ_eig : ∀ x : ℝ, (match I with
      | 0 => qHam1 a ψ x | 1 => qHam2 a ψ x | 2 => qHam3 a ψ x) =
      ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) :
    (Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-|a * x|) := by
  obtain ⟨ht, C, hC, hbd⟩ :=
    norm_le_mul_exp_neg_abs_mul_of_qHam_eigen_memLp I ha E hψ_cd hψ_mem hψ_eig
  exact ⟨ht, C, hC, fun x ↦ (hbd x).trans_eq (by rw [abs_mul, neg_mul])⟩

/-- Exact $+\infty$ dichotomy for $C^2$ real solutions of `schrodingerODEReal (potentialV I a) E`:
every solution either vanishes super-exponentially as $O(e^{-a^2 \cosh u})$ or satisfies
$f(u)^2 \to +\infty$ as $u \to +\infty$ (`I : Fin 3`, `a ≠ 0`). -/
theorem schrodingerODEReal_atTop_dichotomy (I : Fin 3) {a : ℝ} (ha : a ≠ 0) (E : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hode : ∀ u : ℝ, schrodingerODEReal (potentialV I a) E f u = 0) :
    (Tendsto f atTop (𝓝 0) ∧
        ∃ R C : ℝ, 0 ≤ C ∧ ∀ u ≥ R, |f u| ≤ C * Real.exp (-a ^ 2 * Real.cosh u)) ∨
      Tendsto (fun u ↦ f u ^ 2) atTop atTop := by
  obtain ⟨R₀, hR₀⟩ := exists_potentialV_sub_sq_ge_one I ha E
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1 : Differentiable ℝ (deriv f) := hf.deriv'.differentiable one_ne_zero
  let g : ℝ → ℝ := fun t ↦ f t ^ 2
  have hg1 : ∀ t, HasDerivAt g (2 * f t * deriv f t) t := fun t ↦
    ((hf1 t).hasDerivAt.fun_pow 2).congr_deriv (by ring)
  have hg_deriv : deriv g = fun t ↦ 2 * f t * deriv f t := funext fun t ↦ (hg1 t).deriv
  have hg2 : ∀ t, HasDerivAt (deriv g) (2 * deriv f t ^ 2 + 2 * f t * deriv (deriv f) t) t := by
    intro t; rw [hg_deriv]
    exact (((hf1 t).hasDerivAt.const_mul 2).fun_mul (hf'1 t).hasDerivAt).congr_deriv (by ring)
  have hf_ode : ∀ u : ℝ, deriv (deriv f) u = (potentialV I a u - E ^ 2) * f u := fun u ↦ by
    have h := hode u; rw [schrodingerODEReal_def] at h; linarith
  by_cases hnonpos : ∀ u ≥ R₀, deriv g u ≤ 0
  · left
    have hant : AntitoneOn g (Set.Ici R₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici R₀) (hf.continuous.pow 2).continuousOn
        (fun t _ ↦ (hg1 t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ hnonpos t (_root_.interior_subset ht)
    have hbdd : ∀ u ≥ R₀, |f u| ≤ |f R₀| := fun u hu ↦ sq_le_sq.1 (hant (le_refl R₀) hu hu)
    have hlim := (tendsto_atTop_zero_of_deriv_deriv_eq_mul_bdd hf (fun u _ ↦ hf_ode u)
      hR₀ hbdd).1
    exact ⟨hlim,
      abs_le_mul_exp_neg_a_sq_cosh_of_schrodingerODEReal_tendsto_zero I ha E hf hode hlim⟩
  · right
    push Not at hnonpos
    obtain ⟨u₀, hu₀_ge, hu₀_pos⟩ := hnonpos
    have hg'_diff : Differentiable ℝ (deriv g) := fun t ↦ (hg2 t).differentiableAt
    have hmono : MonotoneOn (deriv g) (Set.Ici R₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici R₀) hg'_diff.continuous.continuousOn
        hg'_diff.differentiableOn fun t ht ↦ by
          rw [(hg2 t).deriv, hf_ode t]
          nlinarith [sq_nonneg (deriv f t), sq_nonneg (f t), hR₀ t (_root_.interior_subset ht)]
    have hlin : ∀ u ≥ u₀, deriv g u₀ * (u - u₀) ≤ g u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · simp [g, sq_nonneg]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
          (hf.continuous.pow 2).continuousOn fun x _ ↦ (hg1 x).congr_deriv (hg1 x).deriv.symm
        have hle := hmono hu₀_ge (hu₀_ge.trans hξ.1.le) hξ.1.le
        rw [hslope] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.2 hlt).le
        rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul
        linarith [sq_nonneg (f u₀)]
    have htend : Tendsto (fun u ↦ deriv g u₀ * (u - u₀)) atTop atTop :=
      ((tendsto_atTop_add_const_right atTop (-u₀) tendsto_id).const_mul_atTop hu₀_pos).congr
        fun u ↦ by dsimp only [id_eq]; rw [sub_eq_add_neg]
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop u₀).mono hlin) htend

end SharpAsymptoticDecayAndDichotomy

section NonVacuityWitness

/-- Non-vacuity witness at `a = 1, E = 3` verifying initial conditions, ODE satisfaction,
unit Wronskian, `not_both_form2Mathieu_memLp`, `not_both_form2Mathieu_tendsto_zero`,
`mathieu_continuation_param_counterexample`, and the position-space Form II eigenfunction
equation on `form2EigenfunctionEven 1 3`. -/
theorem mathieuSpectrum_witness_one :
    form2MathieuEven 1 3 0 = 1 ∧
      deriv (form2MathieuEven 1 3) 0 = 0 ∧
      form2MathieuOdd 1 3 0 = 0 ∧
      deriv (form2MathieuOdd 1 3) 0 = 1 ∧
      (∀ u : ℝ, odeForm2HyperbolicReal 1 3 (form2MathieuEven 1 3) u = 0) ∧
      (∀ u : ℝ, odeForm2HyperbolicReal 1 3 (form2MathieuOdd 1 3) u = 0) ∧
      (∀ u : ℝ, form2MathieuEven 1 3 u * deriv (form2MathieuOdd 1 3) u -
        deriv (form2MathieuEven 1 3) u * form2MathieuOdd 1 3 u = 1) ∧
      ¬ (MemLp (form2MathieuEven 1 3) 2 volume ∧ MemLp (form2MathieuOdd 1 3) 2 volume) ∧
      ¬ (Tendsto (form2MathieuEven 1 3) atTop (𝓝 0) ∧
        Tendsto (form2MathieuOdd 1 3) atTop (𝓝 0)) ∧
      (potentialV3 1 0 ≠ potentialV2 1 0 ∧
        ∃ u : ℝ, odeForm2HyperbolicReal 1 3 (Real.mathieuEvenModified (3 ^ 2) (1 ^ 4)) u ≠ 0) ∧
      (∀ x : ℝ, qHam2 1 (form2EigenfunctionEven 1 3) x =
        ((3 ^ 2 + 1 ^ 4 : ℝ) : ℂ) * form2EigenfunctionEven 1 3 x) :=
  ⟨form2MathieuEven_zero 1 3, deriv_form2MathieuEven_zero 1 3,
    form2MathieuOdd_zero 1 3, deriv_form2MathieuOdd_zero 1 3,
    odeForm2HyperbolicReal_form2MathieuEven 1 3,
    odeForm2HyperbolicReal_form2MathieuOdd 1 3,
    wronskian_form2Mathieu 1 3,
    not_both_form2Mathieu_memLp one_ne_zero 3,
    not_both_form2Mathieu_tendsto_zero one_ne_zero 3,
    mathieu_continuation_param_counterexample one_ne_zero 3,
    qHam2_form2EigenfunctionEven one_ne_zero 3⟩

end NonVacuityWitness

end

end Papers.arxiv_2308_11648
