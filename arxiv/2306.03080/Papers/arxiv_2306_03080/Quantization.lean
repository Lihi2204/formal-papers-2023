module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Valenzuela, "Quantization of
   counterexamples to Dirac's conjecture", arXiv:2306.03080 (v2),
   https://arxiv.org/abs/2306.03080. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03080.ExpCounterexample
public import Papers.arxiv_2306_03080.CawleyCounterexample
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantization of Counterexamples to Dirac's Conjecture

Formalizes Sections 3.2 and 4.2 of Mauricio Valenzuela, *Quantization of counterexamples to Dirac's
conjecture* (`arXiv:2306.03080v2`) under standard Lean axioms.

## Source correspondence & discrepancy notes (`main.tex`)

* Lines 302–325: `posOpX`, `momOpX`, `expHermitianHamiltonian` (Eq. (27)),
  `expSandwichHamiltonian` (Eq. (26) symmetric ordering), `commutator_posOpX_momOpX`,
  `expHermitianHamiltonian_hermitian`, `expSandwichHamiltonian_hermitian`, `momOpX_eq_zero_iff`,
  `exp_hermitian_linear_gauge_not_zero_energy` (discrepancy under Eq. (27)),
  `exp_hermitian_linear_gauge_nonzero_time_deriv`,
  `expHermitianHamiltonian_const_gauge_stationary`, `expSandwichHamiltonian_stationary`,
  `exp_classical_quantum_energy_agreement`.
* Lines 381, 402–425: `posOpCawleyX`, `momOpCawleyPz`, `momOpCawleyPx`, `posOpCawleyZ`,
  `cawleyQuantumHamiltonian` (`main.tex:409–411`), canonical and cross commutators and
  `cawley_commutators_eq_diracBracket` (lines 381, 405–407),
  `cawleyQuantumHamiltonian_hermitian`, `IsCawleyPhysicalState` (repairing missing `= 0` at line
  416), `isCawleyPhysicalState_iff_exists_const`, `cawleyQuantumHamiltonian_linear_stationary`,
  `cawleyQuantumHamiltonian_quad_not_stationary`, `cawley_classical_quantum_link`,
  `nonvacuous_quantization_witness`.
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Helper Calculus and Integrability Lemmas -/

private lemma hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp
private lemma contDiff_star_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ starRingEnd ℂ (f x)) :=
  Complex.conjCLE.contDiff.comp hf
private lemma contDiff_ofReal_fun {n : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (fun x ↦ (a x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ha
private lemma deriv_fst_eq_fderiv_e1_complex {f : ℝ × ℝ → ℂ} {x p : ℝ}
    (hf : DifferentiableAt ℝ f (x, p)) :
    deriv (fun u ↦ f (u, p)) x = fderiv ℝ f (x, p) (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x p))).deriv
private lemma deriv_snd_eq_fderiv_e2_complex {f : ℝ × ℝ → ℂ} {x p : ℝ}
    (hf : DifferentiableAt ℝ f (x, p)) :
    deriv (fun v ↦ f (x, v)) p = fderiv ℝ f (x, p) (0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt p
    (HasDerivAt.prodMk (hasDerivAt_const p x) (hasDerivAt_id p))).deriv
private lemma cont_mul_fun {E : Type*} [TopologicalSpace E] {f g : E → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) :=
  hf.mul hg
private lemma int_star_mul_of_cont {R : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun x ↦ star (f x) * g x) volume (-R) R :=
  ((Complex.conjCLE.continuous.comp hf).mul hg).intervalIntegrable (-R) R
private lemma integrableOn_rect_of_continuous {R : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : Continuous F.uncurry) : IntegrableOn F.uncurry (uIoc (-R) R ×ˢ uIoc (-R) R) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
private lemma intervalIntegrable_integral_of_continuous {R : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : Continuous F.uncurry) :
    IntervalIntegrable (fun x ↦ ∫ p in -R..R, F x p) volume (-R) R := by
  have hint : Integrable F.uncurry
      ((volume.restrict (uIoc (-R) R)).prod (volume.restrict (uIoc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact integrableOn_rect_of_continuous hF
  rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hint.integral_prod_left.smul _
private lemma int_slice_of_cont {R : ℝ} {F : ℝ → ℝ → ℂ} (hF : Continuous F.uncurry) (x : ℝ) :
    IntervalIntegrable (F x) volume (-R) R :=
  (hF.comp (continuous_const.prodMk continuous_id) : Continuous (F x)).intervalIntegrable (-R) R

/-! ### Schrödinger Realization for the Exponential Counterexample -/

section ExpQuantization

/-- Position operator `x̂ f(x) = x f(x)` in the 1D Schrödinger realization. -/
@[nolint defsWithUnderscore]
def posOpX (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * f x
theorem posOpX_def (f : ℝ → ℂ) : posOpX f = fun x : ℝ ↦ (x : ℂ) * f x := (rfl)
@[simp] theorem posOpX_apply (f : ℝ → ℂ) (x : ℝ) : posOpX f x = (x : ℂ) * f x := (rfl)

/-- Momentum operator `p̂_x f(x) = -i ℏ ∂_x f(x)` in the 1D Schrödinger realization. -/
@[nolint defsWithUnderscore]
def momOpX (ℏ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * (ℏ : ℂ) * deriv f x
theorem momOpX_def (ℏ : ℝ) (f : ℝ → ℂ) :
    momOpX ℏ f = fun x ↦ -Complex.I * (ℏ : ℂ) * deriv f x := (rfl)
@[simp] theorem momOpX_apply (ℏ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    momOpX ℏ f x = -Complex.I * (ℏ : ℂ) * deriv f x := (rfl)

/-- Symmetrized Hermitian ordering `(1/4) (e^{-a} p̂_x^2 + p̂_x^2 e^{-a^*})` of the gauge-fixed
exponential Hamiltonian. -/
@[nolint defsWithUnderscore]
def expHermitianHamiltonian (ℏ : ℝ) (a : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (Complex.exp (-a x) * momOpX ℏ (momOpX ℏ f) x +
    momOpX ℏ (momOpX ℏ (fun y ↦ Complex.exp (-starRingEnd ℂ (a y)) * f y)) x)
theorem expHermitianHamiltonian_def (ℏ : ℝ) (a f : ℝ → ℂ) :
    expHermitianHamiltonian ℏ a f = fun x ↦
      (1 / 4 : ℂ) * (Complex.exp (-a x) * momOpX ℏ (momOpX ℏ f) x +
        momOpX ℏ (momOpX ℏ (fun y ↦ Complex.exp (-starRingEnd ℂ (a y)) * f y)) x) := (rfl)
@[simp] theorem expHermitianHamiltonian_apply (ℏ : ℝ) (a f : ℝ → ℂ) (x : ℝ) :
    expHermitianHamiltonian ℏ a f x =
      (1 / 4 : ℂ) * (Complex.exp (-a x) * momOpX ℏ (momOpX ℏ f) x +
        momOpX ℏ (momOpX ℏ (fun y ↦ Complex.exp (-starRingEnd ℂ (a y)) * f y)) x) := (rfl)

/-- Symmetric sandwich ordering `(1/2) p̂_x (e^{-a} p̂_x)` of the gauge-fixed exponential
Hamiltonian. -/
@[nolint defsWithUnderscore]
def expSandwichHamiltonian (ℏ : ℝ) (a : ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * momOpX ℏ (fun y ↦ Complex.exp (-a y) * momOpX ℏ f y) x
theorem expSandwichHamiltonian_def (ℏ : ℝ) (a f : ℝ → ℂ) :
    expSandwichHamiltonian ℏ a f = fun x ↦
      (1 / 2 : ℂ) * momOpX ℏ (fun y ↦ Complex.exp (-a y) * momOpX ℏ f y) x := (rfl)
@[simp] theorem expSandwichHamiltonian_apply (ℏ : ℝ) (a f : ℝ → ℂ) (x : ℝ) :
    expSandwichHamiltonian ℏ a f x =
      (1 / 2 : ℂ) * momOpX ℏ (fun y ↦ Complex.exp (-a y) * momOpX ℏ f y) x := (rfl)

/-- Time-dependent 1D Schrödinger equation `i ℏ ∂_t ψ(t, x) = H(ψ(t))(x)`. -/
@[nolint defsWithUnderscore]
def IsSchrodinger1DSol (ℏ : ℝ) (H : (ℝ → ℂ) → ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x, Complex.I * (ℏ : ℂ) * deriv (fun s ↦ ψ s x) t = H (ψ t) x
theorem isSchrodinger1DSol_iff (ℏ : ℝ) (H : (ℝ → ℂ) → ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) :
    IsSchrodinger1DSol ℏ H ψ ↔
      ∀ t x, Complex.I * (ℏ : ℂ) * deriv (fun s ↦ ψ s x) t = H (ψ t) x := Iff.rfl

/-- Canonical commutation relation `[x̂, p̂_x] f(x) = i ℏ f(x)`. -/
theorem commutator_posOpX_momOpX (ℏ : ℝ) {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    posOpX (momOpX ℏ f) x - momOpX ℏ (posOpX f) x = Complex.I * (ℏ : ℂ) * f x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    (hasDerivAt_ofReal_id x).mul hf.hasDerivAt
  rw [posOpX_apply, momOpX_apply, momOpX_apply, posOpX_def, hd.deriv]; ring

/-- Canonical commutator equals `i ℏ {x, p_x}_D` for the exponential gauge-fixed Dirac bracket. -/
theorem commutator_posOpX_momOpX_eq_diracBracket (ℏ : ℝ) {a : ℝ → ℝ} {x₀ : ℝ}
    (ha : DifferentiableAt ℝ a x₀) {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    posOpX (momOpX ℏ f) x - momOpX ℏ (posOpX f) x =
      Complex.I * (ℏ : ℂ) *
        (expSymp.diracBracket (expGaugeConstraints a) (fun z ↦ z.1.1) (fun z ↦ z.1.2)
          ((x₀, 0), (0, 0)) : ℂ) * f x := by
  have hdb : expSymp.diracBracket (expGaugeConstraints a) (fun z ↦ z.1.1) (fun z ↦ z.1.2)
      ((x₀, 0), (0, 0)) = 1 := by
    change expSymp.diracBracket (expGaugeConstraints a) (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)
      ((x₀, 0), (0, 0)) = 1
    rw [diracBracket_expGaugeConstraints_coords a ha differentiableAt_fst differentiableAt_snd]
    simp
  rw [hdb, Complex.ofReal_one, mul_one, commutator_posOpX_momOpX ℏ hf]

private lemma contDiff_momOpX {ℏ : ℝ} {n : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (momOpX ℏ f) := by
  rw [momOpX_def]; exact contDiff_const.mul (by simpa using hf.deriv')

private lemma cont_momOpX {ℏ : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (momOpX ℏ f) :=
  (contDiff_momOpX (n := 0) hf).continuous

private lemma momOpX_sq_const (ℏ : ℝ) (c : ℂ) (x : ℝ) :
    momOpX ℏ (momOpX ℏ (fun _ ↦ c)) x = 0 := by
  have h0 : momOpX ℏ (fun _ ↦ c) = fun _ ↦ 0 := by ext y; simp [momOpX_apply]
  rw [h0, momOpX_apply, deriv_const', mul_zero]

/-- Formal Hermiticity of `momOpX ℏ` on `[-R, R]` when either `u` or `v` vanishes at `±R`. -/
theorem integral_momOpX_hermitian (ℏ R : ℝ) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hbdL : u (-R) = 0 ∨ v (-R) = 0) (hbdR : u R = 0 ∨ v R = 0) :
    ∫ x in -R..R, star (u x) * momOpX ℏ v x = ∫ x in -R..R, star (momOpX ℏ u x) * v x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x ↦ star (u x)) (u' := fun x ↦ star (deriv u x)) (v := v) (v' := deriv v)
    (a := -R) (b := R) (fun x _ ↦ ((hu.differentiable one_ne_zero) x).hasDerivAt.star)
    (fun x _ ↦ ((hv.differentiable one_ne_zero) x).hasDerivAt)
    ((Complex.conjCLE.continuous.comp (hu.continuous_deriv le_rfl)).intervalIntegrable (-R) R)
    ((hv.continuous_deriv le_rfl).intervalIntegrable (-R) R)
  have hbR : star (u R) * v R = 0 := by rcases hbdR with h | h <;> simp [h]
  have hbL : star (u (-R)) * v (-R) = 0 := by rcases hbdL with h | h <;> simp [h]
  rw [hbR, hbL, sub_zero, zero_sub] at hibp
  rw [show (∫ x in -R..R, star (u x) * momOpX ℏ v x) =
        (-Complex.I * (ℏ : ℂ)) * ∫ x in -R..R, star (u x) * deriv v x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [momOpX_apply]; ring,
    hibp,
    show (∫ x in -R..R, star (momOpX ℏ u x) * v x) =
        (Complex.I * (ℏ : ℂ)) * ∫ x in -R..R, star (deriv u x) * v x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [momOpX_apply, star_mul, star_neg, Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal]; ring]
  ring

private lemma integral_sq_sandwich_hermitian (ℏ R : ℝ) {a φ ψ : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφb : φ (-R) = 0 ∧ φ R = 0) (hψb : ψ (-R) = 0 ∧ ψ R = 0) :
    ∫ x in -R..R, star (φ x) * (a x * momOpX ℏ (momOpX ℏ ψ) x +
        momOpX ℏ (momOpX ℏ (fun y ↦ starRingEnd ℂ (a y) * ψ y)) x) =
      ∫ x in -R..R, star (a x * momOpX ℏ (momOpX ℏ φ) x +
        momOpX ℏ (momOpX ℏ (fun y ↦ starRingEnd ℂ (a y) * φ y)) x) * ψ x := by
  let aφ : ℝ → ℂ := fun y ↦ starRingEnd ℂ (a y) * φ y
  let aψ : ℝ → ℂ := fun y ↦ starRingEnd ℂ (a y) * ψ y
  have haφ : ContDiff ℝ 2 aφ := (contDiff_star_fun ha).mul hφ
  have haψ : ContDiff ℝ 2 aψ := (contDiff_star_fun ha).mul hψ
  have hpφ := contDiff_momOpX (n := 1) (ℏ := ℏ) hφ
  have hpψ := contDiff_momOpX (n := 1) (ℏ := ℏ) hψ
  have hpaφ := contDiff_momOpX (n := 1) (ℏ := ℏ) haφ
  have hpaψ := contDiff_momOpX (n := 1) (ℏ := ℏ) haψ
  have h1 : ∫ x in -R..R, star (φ x) * (a x * momOpX ℏ (momOpX ℏ ψ) x) =
      ∫ x in -R..R, star (momOpX ℏ (momOpX ℏ aφ) x) * ψ x :=
    (intervalIntegral.integral_congr fun x _ ↦ by
      simp only [aφ, star_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring).trans
      ((integral_momOpX_hermitian ℏ R (haφ.of_le (by norm_num)) hpψ
          (Or.inl (by simp [aφ, hφb.1])) (Or.inl (by simp [aφ, hφb.2]))).trans
        (integral_momOpX_hermitian ℏ R hpaφ (hψ.of_le (by norm_num))
          (Or.inr hψb.1) (Or.inr hψb.2)))
  have h2 : ∫ x in -R..R, star (φ x) * momOpX ℏ (momOpX ℏ aψ) x =
      ∫ x in -R..R, star (a x * momOpX ℏ (momOpX ℏ φ) x) * ψ x :=
    (integral_momOpX_hermitian ℏ R (hφ.of_le (by norm_num)) hpaψ (Or.inl hφb.1)
        (Or.inl hφb.2)).trans
      ((integral_momOpX_hermitian ℏ R hpφ (haψ.of_le (by norm_num))
          (Or.inr (by simp [aψ, hψb.1])) (Or.inr (by simp [aψ, hψb.2]))).trans
        (intervalIntegral.integral_congr fun x _ ↦ by
          simp only [aψ, star_mul, Complex.star_def]; ring))
  rw [show (∫ x in -R..R, star (φ x) * (a x * momOpX ℏ (momOpX ℏ ψ) x +
          momOpX ℏ (momOpX ℏ aψ) x)) =
        (∫ x in -R..R, star (φ x) * (a x * momOpX ℏ (momOpX ℏ ψ) x)) +
          ∫ x in -R..R, star (φ x) * momOpX ℏ (momOpX ℏ aψ) x by
      rw [← intervalIntegral.integral_add
        (int_star_mul_of_cont hφ.continuous (cont_mul_fun ha.continuous (cont_momOpX hpψ)))
        (int_star_mul_of_cont hφ.continuous (cont_momOpX hpaψ))]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring,
    h1, h2, add_comm,
    ← intervalIntegral.integral_add
      (int_star_mul_of_cont (cont_mul_fun ha.continuous (cont_momOpX hpφ)) hψ.continuous)
      (int_star_mul_of_cont (cont_momOpX hpaφ) hψ.continuous)]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp only [star_add]; ring

/-- Formal Hermiticity of `expHermitianHamiltonian` on `[-R, R]` when `φ, ψ` vanish at `±R`. -/
theorem expHermitianHamiltonian_hermitian (ℏ R : ℝ) {a φ ψ : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφb : φ (-R) = 0 ∧ φ R = 0) (hψb : ψ (-R) = 0 ∧ ψ R = 0) :
    ∫ x in -R..R, star (φ x) * expHermitianHamiltonian ℏ a ψ x =
      ∫ x in -R..R, star (expHermitianHamiltonian ℏ a φ x) * ψ x := by
  have hexp : ContDiff ℝ 2 (fun x ↦ Complex.exp (-a x)) := Complex.contDiff_exp.comp ha.neg
  have hstar_exp : ∀ y, starRingEnd ℂ (Complex.exp (-a y)) = Complex.exp (-starRingEnd ℂ (a y)) :=
    fun y ↦ by rw [← Complex.exp_conj, map_neg]
  have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [show (∫ x in -R..R, star (φ x) * expHermitianHamiltonian ℏ a ψ x) = (1 / 4 : ℂ) *
        ∫ x in -R..R, star (φ x) * (Complex.exp (-a x) * momOpX ℏ (momOpX ℏ ψ) x +
          momOpX ℏ (momOpX ℏ (fun y ↦ starRingEnd ℂ (Complex.exp (-a y)) * ψ y)) x) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [expHermitianHamiltonian_apply, hstar_exp]; ring,
    integral_sq_sandwich_hermitian ℏ R hexp hφ hψ hφb hψb, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [expHermitianHamiltonian_apply, star_mul, h14, hstar_exp]; ring

/-- Formal Hermiticity of the symmetric sandwich ordering `expSandwichHamiltonian` on `[-R, R]` for
real `a : ℝ → ℝ` when `φ, ψ` vanish at `±R`. -/
theorem expSandwichHamiltonian_hermitian (ℏ R : ℝ) {a : ℝ → ℝ} {φ ψ : ℝ → ℂ}
    (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφb : φ (-R) = 0 ∧ φ R = 0) (hψb : ψ (-R) = 0 ∧ ψ R = 0) :
    ∫ x in -R..R, star (φ x) * expSandwichHamiltonian ℏ (fun y ↦ (a y : ℂ)) ψ x =
      ∫ x in -R..R, star (expSandwichHamiltonian ℏ (fun y ↦ (a y : ℂ)) φ x) * ψ x := by
  let aC : ℝ → ℂ := fun y ↦ (a y : ℂ)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-aC y)
  have he : ContDiff ℝ 1 e := Complex.contDiff_exp.comp (contDiff_ofReal_fun ha).neg
  have he_star : ∀ y, star (e y) = e y := fun y ↦ by simp [e, aC, ← Complex.exp_conj]
  have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [show (∫ x in -R..R, star (φ x) * expSandwichHamiltonian ℏ aC ψ x) = (1 / 2 : ℂ) *
        ∫ x in -R..R, star (φ x) * momOpX ℏ (fun y ↦ e y * momOpX ℏ ψ y) x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [expSandwichHamiltonian_apply, e, aC]; ring,
    integral_momOpX_hermitian ℏ R (hφ.of_le (by norm_num))
      (he.mul (contDiff_momOpX (n := 1) hψ)) (Or.inl hφb.1) (Or.inl hφb.2),
    show (∫ x in -R..R, star (momOpX ℏ φ x) * (e x * momOpX ℏ ψ x)) =
        ∫ x in -R..R, star (e x * momOpX ℏ φ x) * momOpX ℏ ψ x from
      intervalIntegral.integral_congr fun x _ ↦ by simp only [star_mul, he_star]; ring,
    integral_momOpX_hermitian ℏ R (he.mul (contDiff_momOpX (n := 1) hφ))
      (hψ.of_le (by norm_num)) (Or.inr hψb.1) (Or.inr hψb.2),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [expSandwichHamiltonian_apply, star_mul, h12, e, aC]; ring

/-- Constant wave functions have vanishing momentum. -/
theorem momOpX_const (ℏ : ℝ) (c : ℂ) : momOpX ℏ (fun _ ↦ c) = 0 := by ext x; simp [momOpX_apply]

/-- Physical state characterization: for `ℏ ≠ 0`, `p̂_x ψ₀ = 0` iff `ψ₀` is constant. -/
theorem momOpX_eq_zero_iff (ℏ : ℝ) (hℏ : ℏ ≠ 0) {ψ₀ : ℝ → ℂ} (hψ₀ : Differentiable ℝ ψ₀) :
    momOpX ℏ ψ₀ = 0 ↔ ∃ c : ℂ, ψ₀ = fun _ ↦ c := by
  refine ⟨fun h ↦ ⟨ψ₀ 0, funext fun x ↦ ?_⟩, ?_⟩
  · have hd : ∀ y, deriv ψ₀ y = 0 := fun y ↦
      (mul_eq_zero.1 (by simpa [momOpX_apply] using congrFun h y)).resolve_left
        (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hℏ))
    exact is_const_of_deriv_eq_zero hψ₀ hd x 0
  · rintro ⟨c, rfl⟩; exact momOpX_const ℏ c

/-- Exact action of `expHermitianHamiltonian` on a constant state under affine `a(x) = α x + β`. -/
theorem expHermitianHamiltonian_affine_const (ℏ α β : ℝ) (c : ℂ) (x : ℝ) :
    expHermitianHamiltonian ℏ (fun y ↦ ((α * y + β : ℝ) : ℂ)) (fun _ ↦ c) x =
      -(1 / 4 : ℂ) * (ℏ : ℂ) ^ 2 * (α : ℂ) ^ 2 * c *
        Complex.exp (-((α * x + β : ℝ) : ℂ)) := by
  let e : ℝ → ℂ := fun y ↦ Complex.exp (-((α * y + β : ℝ) : ℂ)) * c
  have he1 : ∀ y, HasDerivAt e (-(α : ℂ) * e y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(α * z + β)) (-α) y :=
      ((((hasDerivAt_id' y).const_mul α).add_const β).neg).congr_deriv (by ring)
    convert hlin.ofReal_comp.cexp.mul_const c using 1
    · ext z; simp [e]
    · simp only [e, Complex.ofReal_neg]; ring
  have he2 : HasDerivAt (momOpX ℏ e) (-(Complex.I * (ℏ : ℂ) * (α : ℂ) ^ 2 * e x)) x := by
    rw [show momOpX ℏ e = fun y ↦ Complex.I * (ℏ : ℂ) * (α : ℂ) * e y from
      funext fun y ↦ by simp only [momOpX_apply, (he1 y).deriv]; ring]
    convert (he1 x).const_mul (Complex.I * (ℏ : ℂ) * (α : ℂ)) using 1; ring
  have hstar : (fun y : ℝ ↦ Complex.exp (-starRingEnd ℂ ((α * y + β : ℝ) : ℂ)) * c) = e :=
    funext fun y ↦ by simp [e, Complex.conj_ofReal]
  rw [expHermitianHamiltonian_apply, momOpX_sq_const, mul_zero, zero_add, hstar, momOpX_apply,
    he2.deriv]
  calc (1 / 4 : ℂ) * (-Complex.I * (ℏ : ℂ) * -(Complex.I * (ℏ : ℂ) * (α : ℂ) ^ 2 * e x))
      = (1 / 4 : ℂ) * (Complex.I ^ 2) * (ℏ : ℂ) ^ 2 * (α : ℂ) ^ 2 * e x := by ring
    _ = -(1 / 4 : ℂ) * (ℏ : ℂ) ^ 2 * (α : ℂ) ^ 2 * c *
          Complex.exp (-((α * x + β : ℝ) : ℂ)) := by rw [Complex.I_sq]; simp only [e]; ring

/-- Discrepancy disproof for the symmetrized exponential Hamiltonian under affine gauge
`a(x) = α x + β` (`α ≠ 0`, `ℏ ≠ 0`): any nonzero constant physical state `ψ₀` has strictly
nonzero energy `-(1/4) ℏ² α² c exp(-a(x))` and is not a stationary Schrödinger solution. -/
theorem exp_hermitian_linear_gauge_not_zero_energy (ℏ α β : ℝ) (hℏ : ℏ ≠ 0) (hα : α ≠ 0)
    (c : ℂ) (hc : c ≠ 0) :
    let a : ℝ → ℂ := fun x ↦ ((α * x + β : ℝ) : ℂ)
    let ψ₀ : ℝ → ℂ := fun _ ↦ c
    (∀ x, expHermitianHamiltonian ℏ a ψ₀ x =
        -(1 / 4 : ℂ) * (ℏ : ℂ) ^ 2 * (α : ℂ) ^ 2 * c * Complex.exp (-a x)) ∧
      (∀ x, expHermitianHamiltonian ℏ a ψ₀ x ≠ 0) ∧
      momOpX ℏ ψ₀ = 0 ∧
      ¬ IsSchrodinger1DSol ℏ (expHermitianHamiltonian ℏ a) (fun _ ↦ ψ₀) := by
  intro a ψ₀
  have hform := expHermitianHamiltonian_affine_const ℏ α β c
  have hne : ∀ x, expHermitianHamiltonian ℏ a ψ₀ x ≠ 0 := fun x ↦ by
    rw [hform x]; simp [hℏ, hα, hc, Complex.exp_ne_zero]
  refine ⟨hform, hne, momOpX_const ℏ c, fun hsol ↦ hne 0 (by simpa using (hsol 0 0).symm)⟩

/-- Any Schrödinger solution of `expHermitianHamiltonian` for affine gauge `a(x) = α x + β`
(`α ≠ 0`) initialized at a nonzero constant state has nonzero initial time derivative. -/
theorem exp_hermitian_linear_gauge_nonzero_time_deriv (ℏ α β : ℝ) (hℏ : ℏ ≠ 0) (hα : α ≠ 0)
    (c : ℂ) (hc : c ≠ 0) {ψ : ℝ → ℝ → ℂ}
    (hsol : IsSchrodinger1DSol ℏ (expHermitianHamiltonian ℏ fun x ↦ ((α * x + β : ℝ) : ℂ)) ψ)
    (h0 : ψ 0 = fun _ ↦ c) (x : ℝ) :
    deriv (fun s ↦ ψ s x) 0 ≠ 0 := by
  intro hd; have heq := hsol 0 x; rw [hd, mul_zero, h0] at heq
  exact (exp_hermitian_linear_gauge_not_zero_energy ℏ α β hℏ hα c hc).2.1 x heq.symm

/-- Sharp repair 1 (constant gauge under the symmetrized exponential ordering): when `a` is
constant, `expHermitianHamiltonian` annihilates every constant state, yielding a stationary
physical Schrödinger solution. -/
theorem expHermitianHamiltonian_const_gauge_stationary (ℏ : ℝ) (β c : ℂ) :
    let a : ℝ → ℂ := fun _ ↦ β
    let ψ : ℝ → ℝ → ℂ := fun _ _ ↦ c
    expHermitianHamiltonian ℏ a (ψ 0) = 0 ∧
      IsSchrodinger1DSol ℏ (expHermitianHamiltonian ℏ a) ψ ∧
      momOpX ℏ (ψ 0) = 0 ∧ (∀ t, momOpX ℏ (ψ t) = 0) := by
  intro a ψ
  have hH : expHermitianHamiltonian ℏ a (ψ 0) = 0 := by
    ext x
    rw [expHermitianHamiltonian_apply, momOpX_sq_const ℏ c x, mul_zero, zero_add]
    exact mul_eq_zero_of_right _ (momOpX_sq_const ℏ (Complex.exp (-starRingEnd ℂ β) * c) x)
  exact ⟨hH, fun t x ↦ by rw [show ψ t = ψ 0 from rfl, hH]; simp [ψ], momOpX_const ℏ c,
    fun _ ↦ momOpX_const ℏ c⟩

/-- The symmetric sandwich Hamiltonian vanishes on every constant state for any `a`. -/
theorem expSandwichHamiltonian_const_eq_zero (ℏ : ℝ) (a : ℝ → ℂ) (c : ℂ) :
    expSandwichHamiltonian ℏ a (fun _ ↦ c) = 0 := by
  ext x; simp [expSandwichHamiltonian_apply]

/-- Sharp repair 2 (symmetric sandwich ordering for arbitrary `a : ℝ → ℝ`): every constant state has
zero energy and evolves as a stationary physical state, independent of the gauge `a`. -/
theorem expSandwichHamiltonian_stationary (ℏ : ℝ) (a : ℝ → ℝ) (c : ℂ) :
    let aC : ℝ → ℂ := fun x ↦ (a x : ℂ)
    let ψ : ℝ → ℝ → ℂ := fun _ _ ↦ c
    expSandwichHamiltonian ℏ aC (ψ 0) = 0 ∧
      IsSchrodinger1DSol ℏ (expSandwichHamiltonian ℏ aC) ψ ∧
      momOpX ℏ (ψ 0) = 0 ∧ (∀ t, momOpX ℏ (ψ t) = 0) := by
  intro aC ψ
  have hH := expSandwichHamiltonian_const_eq_zero ℏ aC c
  exact ⟨hH, fun t x ↦ by rw [show ψ t = ψ 0 from rfl, hH]; simp [ψ], momOpX_const ℏ c,
    fun _ ↦ momOpX_const ℏ c⟩

/-- Classical-to-quantum energy agreement for the exponential counterexample: along any
differentiable gauge-fixed classical trajectory with `p_x(0) = 0`, classical `H_f = 0`, matching
the zero quantum energy of constant physical states under `expSandwichHamiltonian`. -/
theorem exp_classical_quantum_energy_agreement {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    {γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ (expSymp.diracVectorField (expGaugeConstraints a)
      (expGaugeFixedHamiltonian a ∘ Prod.fst) (γ t)) t)
    (hp0 : (γ 0).1.2 = 0) (ℏ : ℝ) (c : ℂ) :
    (∀ t, expGaugeFixedHamiltonian a (γ t).1 = 0) ∧
      expSandwichHamiltonian ℏ (fun x ↦ (a x : ℂ)) (fun _ ↦ c) = 0 ∧
      IsSchrodinger1DSol ℏ (expSandwichHamiltonian ℏ (fun x ↦ (a x : ℂ))) (fun _ _ ↦ c) :=
  ⟨(exp_gaugeFixed_global_solution ha hγ hp0).1, expSandwichHamiltonian_const_eq_zero ℏ _ c,
    (expSandwichHamiltonian_stationary ℏ a c).2.1⟩

end ExpQuantization

/-! ### Schrödinger Realization for Cawley's Counterexample -/

section CawleyQuantization

/-- Position operator `x̂ f(x, p_z) = x f(x, p_z)` in Cawley's realization. -/
@[nolint defsWithUnderscore]
def posOpCawleyX (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) : ℂ := (xp.1 : ℂ) * f xp
theorem posOpCawleyX_def (f : ℝ × ℝ → ℂ) : posOpCawleyX f = fun xp ↦ (xp.1 : ℂ) * f xp := (rfl)
@[simp] theorem posOpCawleyX_apply (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    posOpCawleyX f xp = (xp.1 : ℂ) * f xp := (rfl)

/-- Momentum operator `p̂_z f(x, p_z) = p_z f(x, p_z)` in Cawley's realization. -/
@[nolint defsWithUnderscore]
def momOpCawleyPz (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) : ℂ := (xp.2 : ℂ) * f xp
theorem momOpCawleyPz_def (f : ℝ × ℝ → ℂ) : momOpCawleyPz f = fun xp ↦ (xp.2 : ℂ) * f xp := (rfl)
@[simp] theorem momOpCawleyPz_apply (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    momOpCawleyPz f xp = (xp.2 : ℂ) * f xp := (rfl)

/-- Momentum operator `p̂_x f(x, p_z) = -i ℏ ∂_x f(x, p_z)` in Cawley's realization. -/
@[nolint defsWithUnderscore]
def momOpCawleyPx (ℏ : ℝ) (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) : ℂ :=
  -Complex.I * (ℏ : ℂ) * deriv (fun u ↦ f (u, xp.2)) xp.1
theorem momOpCawleyPx_def (ℏ : ℝ) (f : ℝ × ℝ → ℂ) :
    momOpCawleyPx ℏ f = fun xp ↦ -Complex.I * (ℏ : ℂ) * deriv (fun u ↦ f (u, xp.2)) xp.1 := (rfl)
@[simp] theorem momOpCawleyPx_apply (ℏ : ℝ) (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    momOpCawleyPx ℏ f xp = -Complex.I * (ℏ : ℂ) * deriv (fun u ↦ f (u, xp.2)) xp.1 := (rfl)

/-- Position operator `ẑ f(x, p_z) = i ℏ ∂_{p_z} f(x, p_z)` in Cawley's realization. -/
@[nolint defsWithUnderscore]
def posOpCawleyZ (ℏ : ℝ) (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) : ℂ :=
  Complex.I * (ℏ : ℂ) * deriv (fun v ↦ f (xp.1, v)) xp.2
theorem posOpCawleyZ_def (ℏ : ℝ) (f : ℝ × ℝ → ℂ) :
    posOpCawleyZ ℏ f = fun xp ↦ Complex.I * (ℏ : ℂ) * deriv (fun v ↦ f (xp.1, v)) xp.2 := (rfl)
@[simp] theorem posOpCawleyZ_apply (ℏ : ℝ) (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    posOpCawleyZ ℏ f xp = Complex.I * (ℏ : ℂ) * deriv (fun v ↦ f (xp.1, v)) xp.2 := (rfl)

/-- Cawley gauge-fixed quantum Hamiltonian `p_z p̂_x - (1/4) (a ẑ^2 + ẑ^2 a^\dagger)`. -/
@[nolint defsWithUnderscore]
def cawleyQuantumHamiltonian (ℏ : ℝ) (a : ℝ × ℝ → ℂ) (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) : ℂ :=
  (xp.2 : ℂ) * momOpCawleyPx ℏ f xp -
    (1 / 4 : ℂ) * (a xp * posOpCawleyZ ℏ (posOpCawleyZ ℏ f) xp +
      posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * f u)) xp)
theorem cawleyQuantumHamiltonian_def (ℏ : ℝ) (a f : ℝ × ℝ → ℂ) :
    cawleyQuantumHamiltonian ℏ a f = fun xp ↦
      (xp.2 : ℂ) * momOpCawleyPx ℏ f xp -
        (1 / 4 : ℂ) * (a xp * posOpCawleyZ ℏ (posOpCawleyZ ℏ f) xp +
          posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * f u)) xp) := (rfl)
@[simp] theorem cawleyQuantumHamiltonian_apply (ℏ : ℝ) (a f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    cawleyQuantumHamiltonian ℏ a f xp =
      (xp.2 : ℂ) * momOpCawleyPx ℏ f xp -
        (1 / 4 : ℂ) * (a xp * posOpCawleyZ ℏ (posOpCawleyZ ℏ f) xp +
          posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * f u)) xp) := (rfl)

/-- Time-dependent Schrödinger equation on `(x, p_z)` wave functions. -/
@[nolint defsWithUnderscore]
def IsSchrodingerCawleySol (ℏ : ℝ) (H : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ)
    (ψ : ℝ → ℝ × ℝ → ℂ) : Prop :=
  ∀ t xp, Complex.I * (ℏ : ℂ) * deriv (fun s ↦ ψ s xp) t = H (ψ t) xp
theorem isSchrodingerCawleySol_iff (ℏ : ℝ) (H : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ)
    (ψ : ℝ → ℝ × ℝ → ℂ) :
    IsSchrodingerCawleySol ℏ H ψ ↔
      ∀ t xp, Complex.I * (ℏ : ℂ) * deriv (fun s ↦ ψ s xp) t = H (ψ t) xp := Iff.rfl

/-- Physical initial-state predicate for Cawley's system (`p̂_x ψ₀ = 0 ∧ ẑ ψ₀ = 0`). -/
@[nolint defsWithUnderscore]
def IsCawleyPhysicalState (ℏ : ℝ) (ψ₀ : ℝ × ℝ → ℂ) : Prop :=
  momOpCawleyPx ℏ ψ₀ = 0 ∧ posOpCawleyZ ℏ ψ₀ = 0
theorem isCawleyPhysicalState_iff (ℏ : ℝ) (ψ₀ : ℝ × ℝ → ℂ) :
    IsCawleyPhysicalState ℏ ψ₀ ↔ momOpCawleyPx ℏ ψ₀ = 0 ∧ posOpCawleyZ ℏ ψ₀ = 0 := Iff.rfl

/-- Canonical commutator `[x̂, p̂_x] = i ℏ` in Cawley's `(x, p_z)` Schrödinger realization. -/
theorem commutator_cawley_x_px (ℏ : ℝ) {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, xp.2)) xp.1) :
    posOpCawleyX (momOpCawleyPx ℏ f) xp - momOpCawleyPx ℏ (posOpCawleyX f) xp =
      Complex.I * (ℏ : ℂ) * f xp := by
  have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * f (u, xp.2))
      (1 * f xp + (xp.1 : ℂ) * deriv (fun u ↦ f (u, xp.2)) xp.1) xp.1 :=
    (hasDerivAt_ofReal_id xp.1).mul hf.hasDerivAt
  rw [posOpCawleyX_apply, momOpCawleyPx_apply, momOpCawleyPx_apply, posOpCawleyX_def, hd.deriv]
  ring

/-- Canonical commutator `[ẑ, p̂_z] = i ℏ` in Cawley's `(x, p_z)` Schrödinger realization. -/
theorem commutator_cawley_z_pz (ℏ : ℝ) {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (xp.1, v)) xp.2) :
    posOpCawleyZ ℏ (momOpCawleyPz f) xp - momOpCawleyPz (posOpCawleyZ ℏ f) xp =
      Complex.I * (ℏ : ℂ) * f xp := by
  have hd : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * f (xp.1, v))
      (1 * f xp + (xp.2 : ℂ) * deriv (fun v ↦ f (xp.1, v)) xp.2) xp.2 :=
    (hasDerivAt_ofReal_id xp.2).mul hf.hasDerivAt
  simp only [posOpCawleyZ_apply, momOpCawleyPz_apply]; rw [hd.deriv]; ring

/-- Cross commutator `[x̂, ẑ] = 0`. -/
theorem commutator_cawley_x_z (ℏ : ℝ) {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f (xp.1, v)) xp.2) :
    posOpCawleyX (posOpCawleyZ ℏ f) xp - posOpCawleyZ ℏ (posOpCawleyX f) xp = 0 := by
  simp only [posOpCawleyX_apply, posOpCawleyZ_apply, posOpCawleyX_def]
  rw [deriv_const_mul (xp.1 : ℂ) hf]; ring

/-- Cross commutator `[x̂, p̂_z] = 0`. -/
theorem commutator_cawley_x_pz (f : ℝ × ℝ → ℂ) (xp : ℝ × ℝ) :
    posOpCawleyX (momOpCawleyPz f) xp - momOpCawleyPz (posOpCawleyX f) xp = 0 := by
  simp only [posOpCawleyX_apply, momOpCawleyPz_apply]; ring

/-- Cross commutator `[p̂_z, p̂_x] = 0`. -/
theorem commutator_cawley_pz_px (ℏ : ℝ) {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (u, xp.2)) xp.1) :
    momOpCawleyPz (momOpCawleyPx ℏ f) xp - momOpCawleyPx ℏ (momOpCawleyPz f) xp = 0 := by
  simp only [momOpCawleyPz_apply, momOpCawleyPx_apply, momOpCawleyPz_def]
  rw [deriv_const_mul (xp.2 : ℂ) hf]; ring

/-- Cross commutator `[p̂_x, ẑ] = 0` on `C²(ℝ × ℝ, ℂ)` by Clairaut's theorem. -/
theorem commutator_cawley_px_z (ℏ : ℝ) {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f xp) :
    momOpCawleyPx ℏ (posOpCawleyZ ℏ f) xp - posOpCawleyZ ℏ (momOpCawleyPx ℏ f) xp = 0 := by
  have hnb : ∀ᶠ y in 𝓝 xp, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) xp :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let f'' := fderiv ℝ (fderiv ℝ f) xp
  have hsym := second_derivative_symmetric_of_eventually_of_real
    (hnb.mono fun _ hy ↦ hy.hasFDerivAt) hf'_diff.hasFDerivAt (1, (0 : ℝ)) (0, (1 : ℝ))
  have hx_deriv : HasDerivAt (fun u ↦ deriv (fun v ↦ f (u, v)) xp.2) (f'' (1, 0) (0, 1)) xp.1 :=
    ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt xp.1
      (hf'_diff.hasFDerivAt.comp_hasDerivAt xp.1 (HasDerivAt.prodMk
        (hasDerivAt_id xp.1) (hasDerivAt_const xp.1 xp.2)))).congr_of_eventuallyEq
      (((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hnb).mono fun _ hu ↦
        deriv_snd_eq_fderiv_e2_complex hu)
  have hp_deriv : HasDerivAt (fun v ↦ deriv (fun u ↦ f (u, v)) xp.1) (f'' (0, 1) (1, 0)) xp.2 :=
    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt xp.2
      (hf'_diff.hasFDerivAt.comp_hasDerivAt xp.2 (HasDerivAt.prodMk
        (hasDerivAt_const xp.2 xp.1) (hasDerivAt_id xp.2)))).congr_of_eventuallyEq
      (((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hnb).mono fun _ hv ↦
        deriv_fst_eq_fderiv_e1_complex hv)
  simp only [momOpCawleyPx_apply, posOpCawleyZ_apply]
  rw [(hx_deriv.const_mul _).deriv, (hp_deriv.const_mul _).deriv, hsym]; ring

/-- All six canonical and cross commutators in Cawley's `(x, p_z)` Schrödinger realization match
`i ℏ {·, ·}_D` under `cawleyGaugeConstraints a`. -/
theorem cawley_commutators_eq_diracBracket (ℏ : ℝ) {a : ℝ × ℝ → ℝ}
    {u : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)} (ha : DifferentiableAt ℝ a (u.1.1.1, u.1.2.2))
    {f : ℝ × ℝ → ℂ} {xp : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f xp) :
    (posOpCawleyX (momOpCawleyPx ℏ f) xp - momOpCawleyPx ℏ (posOpCawleyX f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.1.1) (fun w ↦ w.1.1.2) u : ℂ) * f xp) ∧
    (posOpCawleyZ ℏ (momOpCawleyPz f) xp - momOpCawleyPz (posOpCawleyZ ℏ f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.2.1) (fun w ↦ w.1.2.2) u : ℂ) * f xp) ∧
    (posOpCawleyX (posOpCawleyZ ℏ f) xp - posOpCawleyZ ℏ (posOpCawleyX f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.1.1) (fun w ↦ w.1.2.1) u : ℂ) * f xp) ∧
    (posOpCawleyX (momOpCawleyPz f) xp - momOpCawleyPz (posOpCawleyX f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.1.1) (fun w ↦ w.1.2.2) u : ℂ) * f xp) ∧
    (momOpCawleyPz (momOpCawleyPx ℏ f) xp - momOpCawleyPx ℏ (momOpCawleyPz f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.2.2) (fun w ↦ w.1.1.2) u : ℂ) * f xp) ∧
    (momOpCawleyPx ℏ (posOpCawleyZ ℏ f) xp - posOpCawleyZ ℏ (momOpCawleyPx ℏ f) xp =
      Complex.I * (ℏ : ℂ) *
        (cawleySymp.diracBracket (cawleyGaugeConstraints a)
          (fun w ↦ w.1.1.2) (fun w ↦ w.1.2.1) u : ℂ) * f xp) := by
  have hf1 : DifferentiableAt ℝ f xp := hf.differentiableAt (by norm_num)
  have hfx : DifferentiableAt ℝ (fun u ↦ f (u, xp.2)) xp.1 :=
    hf1.comp xp.1 (differentiableAt_id.prodMk (differentiableAt_const xp.2))
  have hfz : DifferentiableAt ℝ (fun v ↦ f (xp.1, v)) xp.2 :=
    hf1.comp xp.2 ((differentiableAt_const xp.1).prodMk differentiableAt_id)
  have h1 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.1.1) (fun w ↦ w.1.1.2) u = 1 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.1.1) (g := fun v ↦ v.1.2)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  have h2 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.2.1) (fun w ↦ w.1.2.2) u = 1 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.2.1) (g := fun v ↦ v.2.2)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  have h3 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.1.1) (fun w ↦ w.1.2.1) u = 0 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.1.1) (g := fun v ↦ v.2.1)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  have h4 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.1.1) (fun w ↦ w.1.2.2) u = 0 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.1.1) (g := fun v ↦ v.2.2)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  have h5 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.2.2) (fun w ↦ w.1.1.2) u = 0 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.2.2) (g := fun v ↦ v.1.2)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  have h6 : cawleySymp.diracBracket (cawleyGaugeConstraints a)
      (fun w ↦ w.1.1.2) (fun w ↦ w.1.2.1) u = 0 :=
    (diracBracket_cawleyGaugeConstraints_eq a ha (f := fun v ↦ v.1.2) (g := fun v ↦ v.2.1)
      (by fun_prop) (by fun_prop)).trans
      (by rw [cawleyBaseSymp_poissonBracket_eq_coords (by fun_prop) (by fun_prop)]; simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Complex.ofReal_one, mul_one, commutator_cawley_x_px ℏ hfx]
  · rw [h2, Complex.ofReal_one, mul_one, commutator_cawley_z_pz ℏ hfz]
  · rw [h3, Complex.ofReal_zero, mul_zero, zero_mul, commutator_cawley_x_z ℏ hfz]
  · rw [h4, Complex.ofReal_zero, mul_zero, zero_mul, commutator_cawley_x_pz f xp]
  · rw [h5, Complex.ofReal_zero, mul_zero, zero_mul, commutator_cawley_pz_px ℏ hfx]
  · rw [h6, Complex.ofReal_zero, mul_zero, zero_mul, commutator_cawley_px_z ℏ hf]

private lemma posOpCawleyZ_sq_eq_momOpX_sq (ℏ : ℝ) (f : ℝ × ℝ → ℂ) (x p : ℝ) :
    posOpCawleyZ ℏ (posOpCawleyZ ℏ f) (x, p) = momOpX ℏ (momOpX ℏ (fun v ↦ f (x, v))) p := by
  have h0 : ∀ g : ℝ × ℝ → ℂ, ∀ q, posOpCawleyZ ℏ g (x, q) = -momOpX ℏ (fun v ↦ g (x, v)) q :=
    fun g q ↦ by simp only [posOpCawleyZ_apply, momOpX_apply]; ring
  rw [h0, show (fun v ↦ posOpCawleyZ ℏ f (x, v)) = -momOpX ℏ (fun w ↦ f (x, w)) from
    funext (h0 f), momOpX_apply, momOpX_apply, deriv.neg]; ring

private lemma continuous_momOpCawleyPx_of_contDiff_one {ℏ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) : Continuous (momOpCawleyPx ℏ f) := by
  rw [show momOpCawleyPx ℏ f = fun xp ↦ -Complex.I * (ℏ : ℂ) * fderiv ℝ f xp (1, 0) from
    funext fun ⟨x, p⟩ ↦ by simp only [momOpCawleyPx_apply,
      deriv_fst_eq_fderiv_e1_complex (hf.differentiable one_ne_zero (x, p))]]
  exact continuous_const.mul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma continuous_posOpCawleyZ_sq_of_contDiff_two {ℏ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) : Continuous (posOpCawleyZ ℏ (posOpCawleyZ ℏ f)) := by
  have hz1 : ContDiff ℝ 1 (posOpCawleyZ ℏ f) := by
    rw [show posOpCawleyZ ℏ f = fun xp ↦ Complex.I * (ℏ : ℂ) * fderiv ℝ f xp (0, 1) from
      funext fun ⟨x, p⟩ ↦ by simp only [posOpCawleyZ_apply,
        deriv_snd_eq_fderiv_e2_complex (hf.differentiable (by norm_num) (x, p))]]
    exact contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (by norm_num)))
  rw [show posOpCawleyZ ℏ (posOpCawleyZ ℏ f) =
      fun xp ↦ Complex.I * (ℏ : ℂ) * fderiv ℝ (posOpCawleyZ ℏ f) xp (0, 1) from
    funext fun ⟨x, p⟩ ↦ by rw [posOpCawleyZ_apply,
      deriv_snd_eq_fderiv_e2_complex (hz1.differentiable one_ne_zero (x, p))]]
  exact continuous_const.mul ((hz1.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Formal Hermiticity of `p_z p̂_x` along each horizontal slice `[-R, R] × {p}`. -/
theorem cawley_pz_px_slice_hermitian (ℏ R p : ℝ) {φ ψ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hbd : φ (-R, p) = 0 ∧ φ (R, p) = 0 ∧ ψ (-R, p) = 0 ∧ ψ (R, p) = 0) :
    ∫ x in -R..R, star (φ (x, p)) * ((p : ℂ) * momOpCawleyPx ℏ ψ (x, p)) =
      ∫ x in -R..R, star ((p : ℂ) * momOpCawleyPx ℏ φ (x, p)) * ψ (x, p) := by
  have sl : ∀ {g : ℝ × ℝ → ℂ}, ContDiff ℝ 1 g → ContDiff ℝ 1 (fun u ↦ g (u, p)) :=
    fun hg ↦ hg.comp ((contDiff_id (E := ℝ)).prodMk (contDiff_const (c := p)))
  rw [show (∫ x in -R..R, star (φ (x, p)) * ((p : ℂ) * momOpCawleyPx ℏ ψ (x, p))) =
        (p : ℂ) * ∫ x in -R..R, star (φ (x, p)) * momOpX ℏ (fun u ↦ ψ (u, p)) x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [momOpCawleyPx_apply, momOpX_apply]; ring,
    integral_momOpX_hermitian ℏ R (sl hφ) (sl hψ) (Or.inl hbd.1) (Or.inl hbd.2.1),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [momOpCawleyPx_apply, momOpX_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]; ring

/-- Formal Hermiticity of `a ẑ² + ẑ² a†` along each vertical slice `{x} × [-R, R]`. -/
theorem cawley_az2_slice_hermitian (ℏ R x : ℝ) {a φ ψ : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hbd : φ (x, -R) = 0 ∧ φ (x, R) = 0 ∧ ψ (x, -R) = 0 ∧ ψ (x, R) = 0) :
    ∫ p in -R..R, star (φ (x, p)) * (a (x, p) * posOpCawleyZ ℏ (posOpCawleyZ ℏ ψ) (x, p) +
        posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * ψ u)) (x, p)) =
      ∫ p in -R..R, star (a (x, p) * posOpCawleyZ ℏ (posOpCawleyZ ℏ φ) (x, p) +
        posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * φ u)) (x, p)) * ψ (x, p) := by
  have sl : ∀ {g : ℝ × ℝ → ℂ}, ContDiff ℝ 2 g → ContDiff ℝ 2 (fun v ↦ g (x, v)) :=
    fun hg ↦ hg.comp ((contDiff_const (c := x)).prodMk (contDiff_id (E := ℝ)))
  have hsq := integral_sq_sandwich_hermitian ℏ R (sl ha) (sl hφ) (sl hψ)
    ⟨hbd.1, hbd.2.1⟩ ⟨hbd.2.2.1, hbd.2.2.2⟩
  refine (intervalIntegral.integral_congr fun p _ ↦ ?_).trans
    (hsq.trans (intervalIntegral.integral_congr fun p _ ↦ ?_)) <;>
    simp only [posOpCawleyZ_sq_eq_momOpX_sq]

/-- Formal Hermiticity of `cawleyQuantumHamiltonian` on the rectangle `[-R, R] × [-R, R]` when
`φ, ψ` vanish on all four sides of the boundary. -/
theorem cawleyQuantumHamiltonian_hermitian (ℏ R : ℝ) {a φ ψ : ℝ × ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hbdX : ∀ p ∈ uIcc (-R) R, φ (-R, p) = 0 ∧ φ (R, p) = 0 ∧ ψ (-R, p) = 0 ∧ ψ (R, p) = 0)
    (hbdZ : ∀ x ∈ uIcc (-R) R, φ (x, -R) = 0 ∧ φ (x, R) = 0 ∧ ψ (x, -R) = 0 ∧ ψ (x, R) = 0) :
    ∫ x in -R..R, ∫ p in -R..R, star (φ (x, p)) * cawleyQuantumHamiltonian ℏ a ψ (x, p) =
      ∫ x in -R..R, ∫ p in -R..R, star (cawleyQuantumHamiltonian ℏ a φ (x, p)) * ψ (x, p) := by
  let TkinL : ℝ → ℝ → ℂ := fun x p ↦ star (φ (x, p)) * ((p : ℂ) * momOpCawleyPx ℏ ψ (x, p))
  let TkinR : ℝ → ℝ → ℂ := fun x p ↦ star ((p : ℂ) * momOpCawleyPx ℏ φ (x, p)) * ψ (x, p)
  let TpotL : ℝ → ℝ → ℂ := fun x p ↦ star (φ (x, p)) * ((1 / 4 : ℂ) *
    (a (x, p) * posOpCawleyZ ℏ (posOpCawleyZ ℏ ψ) (x, p) +
      posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * ψ u)) (x, p)))
  let TpotR : ℝ → ℝ → ℂ := fun x p ↦ star ((1 / 4 : ℂ) *
    (a (x, p) * posOpCawleyZ ℏ (posOpCawleyZ ℏ φ) (x, p) +
      posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * φ u)) (x, p))) * ψ (x, p)
  have hc_kinL : Continuous TkinL.uncurry := (Complex.conjCLE.continuous.comp hφ.continuous).mul
    ((Complex.ofRealCLM.continuous.comp continuous_snd).mul
      (continuous_momOpCawleyPx_of_contDiff_one (hψ.of_le (by norm_num))))
  have hc_kinR : Continuous TkinR.uncurry :=
    (Complex.conjCLE.continuous.comp ((Complex.ofRealCLM.continuous.comp continuous_snd).mul
      (continuous_momOpCawleyPx_of_contDiff_one (hφ.of_le (by norm_num))))).mul hψ.continuous
  have hc_potL : Continuous TpotL.uncurry :=
    (Complex.conjCLE.continuous.comp hφ.continuous).mul (continuous_const.mul
      ((ha.continuous.mul (continuous_posOpCawleyZ_sq_of_contDiff_two hψ)).add
        (continuous_posOpCawleyZ_sq_of_contDiff_two ((contDiff_star_fun ha).mul hψ))))
  have hc_potR : Continuous TpotR.uncurry :=
    (Complex.conjCLE.continuous.comp (continuous_const.mul
      ((ha.continuous.mul (continuous_posOpCawleyZ_sq_of_contDiff_two hφ)).add
        (continuous_posOpCawleyZ_sq_of_contDiff_two ((contDiff_star_fun ha).mul hφ))))).mul
      hψ.continuous
  have hsplit : ∀ (H K P : ℝ → ℝ → ℂ), Continuous K.uncurry → Continuous P.uncurry →
      (∀ x p, H x p = K x p - P x p) → ∫ x in -R..R, ∫ p in -R..R, H x p =
        (∫ x in -R..R, ∫ p in -R..R, K x p) - ∫ x in -R..R, ∫ p in -R..R, P x p :=
    fun H K P hK hP hEq ↦ by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_integral_of_continuous hK)
        (intervalIntegrable_integral_of_continuous hP)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← intervalIntegral.integral_sub (int_slice_of_cont hK x) (int_slice_of_cont hP x)]
      exact intervalIntegral.integral_congr fun p _ ↦ hEq x p
  have hkin_eq : ∫ x in -R..R, ∫ p in -R..R, TkinL x p =
      ∫ x in -R..R, ∫ p in -R..R, TkinR x p := by
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_rect_of_continuous hc_kinL),
      intervalIntegral_intervalIntegral_swap (integrableOn_rect_of_continuous hc_kinR)]
    exact intervalIntegral.integral_congr fun p hp ↦ cawley_pz_px_slice_hermitian ℏ R p
      (hφ.of_le (by norm_num)) (hψ.of_le (by norm_num)) (hbdX p hp)
  have hpot_eq : ∫ x in -R..R, ∫ p in -R..R, TpotL x p =
      ∫ x in -R..R, ∫ p in -R..R, TpotR x p :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [show (∫ p in -R..R, TpotL x p) = (1 / 4 : ℂ) * ∫ p in -R..R, star (φ (x, p)) *
            (a (x, p) * posOpCawleyZ ℏ (posOpCawleyZ ℏ ψ) (x, p) +
              posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦ starRingEnd ℂ (a u) * ψ u)) (x, p)) by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun p _ ↦ by simp only [TpotL]; ring,
        cawley_az2_slice_hermitian ℏ R x ha hφ hψ (hbdZ x hx),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun p _ ↦ by simp only [TpotR, star_mul, h14]; ring
  have hL := hsplit (fun x p ↦ star (φ (x, p)) * cawleyQuantumHamiltonian ℏ a ψ (x, p))
    TkinL TpotL hc_kinL hc_potL fun x p ↦ by
      simp only [cawleyQuantumHamiltonian_apply, TkinL, TpotL]; ring
  have hR := hsplit (fun x p ↦ star (cawleyQuantumHamiltonian ℏ a φ (x, p)) * ψ (x, p))
    TkinR TpotR hc_kinR hc_potR fun x p ↦ by
      simp only [cawleyQuantumHamiltonian_apply, TkinR, TpotR, star_sub]; ring
  rw [hL, hR, hkin_eq, hpot_eq]

/-- Physical initial-state characterization: for `ℏ ≠ 0` and differentiable `ψ₀`,
`p̂_x ψ₀ = 0 ∧ ẑ ψ₀ = 0` holds iff `ψ₀` is constant. -/
theorem isCawleyPhysicalState_iff_exists_const (ℏ : ℝ) (hℏ : ℏ ≠ 0) {ψ₀ : ℝ × ℝ → ℂ}
    (hψ₀ : Differentiable ℝ ψ₀) :
    IsCawleyPhysicalState ℏ ψ₀ ↔ ∃ c : ℂ, ψ₀ = fun _ ↦ c := by
  refine ⟨fun ⟨hpx, hz⟩ ↦ ⟨ψ₀ (0, 0), funext fun xp ↦ ?_⟩, ?_⟩
  · have hc_x : ∀ y, deriv (fun u ↦ ψ₀ (u, xp.2)) y = 0 := fun y ↦
      (mul_eq_zero.1 (by simpa [momOpCawleyPx_apply] using congrFun hpx (y, xp.2))).resolve_left
        (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hℏ))
    have hc_z : ∀ v, deriv (fun w ↦ ψ₀ (0, w)) v = 0 := fun v ↦
      (mul_eq_zero.1 (by simpa [posOpCawleyZ_apply] using congrFun hz (0, v))).resolve_left
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hℏ))
    exact (is_const_of_deriv_eq_zero
      (hψ₀.comp (differentiable_id.prodMk (differentiable_const xp.2))) hc_x xp.1 0).trans
      (is_const_of_deriv_eq_zero
        (hψ₀.comp ((differentiable_const (0 : ℝ)).prodMk differentiable_id)) hc_z xp.2 0)
  · rintro ⟨c, rfl⟩; refine ⟨funext fun xp ↦ ?_, funext fun xp ↦ ?_⟩ <;> simp

/-- For any affine gauge `a(x, p_z) = α x + β p_z + γ`, Cawley's quantum Hamiltonian vanishes
identically on every constant wave function. -/
theorem cawleyQuantumHamiltonian_affine_const (ℏ : ℝ) (α β γ c : ℂ) :
    cawleyQuantumHamiltonian ℏ (fun xp ↦ α * (xp.1 : ℂ) + β * (xp.2 : ℂ) + γ)
      (fun _ ↦ c) = 0 := by
  ext ⟨x, p⟩
  have h1 : ∀ v, deriv (fun w : ℝ ↦
      starRingEnd ℂ (α * (x : ℂ) + β * (w : ℂ) + γ) * c) v = starRingEnd ℂ β * c := fun v ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦
        (starRingEnd ℂ α * (x : ℂ) + starRingEnd ℂ β * (w : ℂ) + starRingEnd ℂ γ) * c)
        (starRingEnd ℂ β * c) v := by
      convert ((((hasDerivAt_ofReal_id v).const_mul (starRingEnd ℂ β)).const_add
        (starRingEnd ℂ α * (x : ℂ))).add_const (starRingEnd ℂ γ)).mul_const c using 1; ring
    convert hd.deriv using 2; ext w; simp only [map_add, map_mul, Complex.conj_ofReal]
  have hz_a : posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun u ↦
      starRingEnd ℂ (α * (u.1 : ℂ) + β * (u.2 : ℂ) + γ) * c)) (x, p) = 0 := by
    rw [posOpCawleyZ_apply]; simp only [posOpCawleyZ_apply, h1, deriv_const', mul_zero]
  have hz_c : posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun _ ↦ c)) (x, p) = 0 := by simp
  rw [cawleyQuantumHamiltonian_apply, momOpCawleyPx_apply, deriv_const', mul_zero, mul_zero,
    zero_sub, hz_a, hz_c]; simp

/-- Stationary physical Schrödinger solution for any real affine gauge
`a(x, p_z) = α x + β p_z + γ`. -/
theorem cawleyQuantumHamiltonian_linear_stationary (ℏ α β γ : ℝ) (c : ℂ) :
    let a : ℝ × ℝ → ℂ := fun xp ↦ ((α * xp.1 + β * xp.2 + γ : ℝ) : ℂ)
    let ψ : ℝ → ℝ × ℝ → ℂ := fun _ _ ↦ c
    cawleyQuantumHamiltonian ℏ a (ψ 0) = 0 ∧
      IsSchrodingerCawleySol ℏ (cawleyQuantumHamiltonian ℏ a) ψ ∧
      IsCawleyPhysicalState ℏ (ψ 0) ∧
      (∀ t, IsCawleyPhysicalState ℏ (ψ t) ∧ ψ t = ψ 0) := by
  intro a ψ
  have hH : cawleyQuantumHamiltonian ℏ a (ψ 0) = 0 := by
    rw [show a = fun xp : ℝ × ℝ ↦ (α : ℂ) * (xp.1 : ℂ) + (β : ℂ) * (xp.2 : ℂ) + (γ : ℂ) from
      funext fun xp ↦ by simp [a]]
    exact cawleyQuantumHamiltonian_affine_const ℏ (α : ℂ) (β : ℂ) (γ : ℂ) c
  have hphys : IsCawleyPhysicalState ℏ (fun _ ↦ c) :=
    ⟨funext fun xp ↦ by simp, funext fun xp ↦ by simp⟩
  exact ⟨hH, fun t xp ↦ by rw [show ψ t = ψ 0 from rfl, hH]; simp [ψ], hphys, fun t ↦ ⟨hphys, rfl⟩⟩

/-- Quadratic gauge `a(x, p_z) = p_z^2` produces the nonzero eigenvalue `(1/2) ℏ² c` on any
constant wave function. -/
theorem cawleyQuantumHamiltonian_quad_const (ℏ : ℝ) (c : ℂ) (xp : ℝ × ℝ) :
    cawleyQuantumHamiltonian ℏ (fun u ↦ ((u.2 ^ 2 : ℝ) : ℂ)) (fun _ ↦ c) xp =
      (1 / 2 : ℂ) * (ℏ : ℂ) ^ 2 * c := by
  rcases xp with ⟨x, p⟩
  have h1 : ∀ v, deriv (fun w : ℝ ↦ starRingEnd ℂ ((w ^ 2 : ℝ) : ℂ) * c) v =
      (2 : ℂ) * (v : ℂ) * c := fun v ↦ by
    have hsq : HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ 2 * c) (2 * (v : ℂ) * c) v := by
      convert (((hasDerivAt_ofReal_id v).pow 2).mul_const c) using 1; norm_num
    convert hsq.deriv using 2; ext w; simp [Complex.conj_ofReal]
  have h2 : deriv (fun v : ℝ ↦ Complex.I * (ℏ : ℂ) *
      deriv (fun w : ℝ ↦ starRingEnd ℂ ((w ^ 2 : ℝ) : ℂ) * c) v) p =
      Complex.I * (ℏ : ℂ) * ((2 : ℂ) * c) := by
    simp only [h1]
    exact ((by convert (((hasDerivAt_ofReal_id p).const_mul (2 : ℂ)).mul_const c) using 1; ring :
      HasDerivAt (fun v : ℝ ↦ (2 : ℂ) * (v : ℂ) * c) ((2 : ℂ) * c) p).const_mul _).deriv
  have hz_c : posOpCawleyZ ℏ (posOpCawleyZ ℏ (fun _ ↦ c)) (x, p) = 0 := by simp
  rw [cawleyQuantumHamiltonian_apply, momOpCawleyPx_apply, deriv_const', mul_zero, mul_zero,
    zero_sub, hz_c, mul_zero, zero_add]
  simp only [posOpCawleyZ_apply]; rw [h2, ← mul_assoc]
  calc -((1 / 4 : ℂ) * (Complex.I * (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ) * ((2 : ℂ) * c)))
      = -(1 / 2 : ℂ) * (Complex.I ^ 2) * (ℏ : ℂ) ^ 2 * c := by ring
    _ = (1 / 2 : ℂ) * (ℏ : ℂ) ^ 2 * c := by rw [Complex.I_sq]; ring

/-- Non-stationarity of constant physical states under Cawley's quadratic gauge `a(x, p_z) = p_z^2`
when `ℏ ≠ 0` and `c ≠ 0`. -/
theorem cawleyQuantumHamiltonian_quad_not_stationary (ℏ : ℝ) (hℏ : ℏ ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    let a : ℝ × ℝ → ℂ := fun u ↦ ((u.2 ^ 2 : ℝ) : ℂ)
    let ψ₀ : ℝ × ℝ → ℂ := fun _ ↦ c
    (∀ xp, cawleyQuantumHamiltonian ℏ a ψ₀ xp = (1 / 2 : ℂ) * (ℏ : ℂ) ^ 2 * c) ∧
      (∀ xp, cawleyQuantumHamiltonian ℏ a ψ₀ xp ≠ 0) ∧
      IsCawleyPhysicalState ℏ ψ₀ ∧
      ¬ IsSchrodingerCawleySol ℏ (cawleyQuantumHamiltonian ℏ a) (fun _ ↦ ψ₀) := by
  intro a ψ₀
  have hval := cawleyQuantumHamiltonian_quad_const ℏ c
  have hne : ∀ xp, cawleyQuantumHamiltonian ℏ a ψ₀ xp ≠ 0 := fun xp ↦ by
    rw [hval xp]; simp [hℏ, hc]
  exact ⟨hval, hne, ⟨funext fun xp ↦ by simp [ψ₀], funext fun xp ↦ by simp [ψ₀]⟩,
    fun hsol ↦ hne (0, 0) (by simpa using (hsol 0 (0, 0)).symm)⟩

/-- Classical-to-quantum link for any affine gauge `a(x, p_z) = α x + β p_z + γ`: every
gauge-fixed classical trajectory starting with `z(0) = 0, p_x(0) = 0` evolves freely while both
classical `H_f` and quantum `Ĥ_f` vanish on the physical solutions. -/
theorem cawley_classical_traj_quantum_link (ℏ α β γ : ℝ) (c : ℂ)
    {γ_traj : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hγ : ∀ t, HasDerivAt γ_traj (cawleyBaseSymp.hamiltonianVectorField
      (cawleyGaugeFixedHamiltonian (fun xp : ℝ × ℝ ↦ α * xp.1 + β * xp.2 + γ)) (γ_traj t)) t)
    (hz0 : (γ_traj 0).2.1 = 0) (hpx0 : (γ_traj 0).1.2 = 0) :
    let a_real : ℝ × ℝ → ℝ := fun xp ↦ α * xp.1 + β * xp.2 + γ
    let a_cplx : ℝ × ℝ → ℂ := fun xp ↦ (a_real xp : ℂ)
    let ψ : ℝ → ℝ × ℝ → ℂ := fun _ _ ↦ c
    (∀ t, (γ_traj t).1.1 = t * (γ_traj 0).2.2 + (γ_traj 0).1.1 ∧
        (γ_traj t).1.2 = 0 ∧ (γ_traj t).2.1 = 0 ∧ (γ_traj t).2.2 = (γ_traj 0).2.2) ∧
      ((γ_traj 0).2.2 ≠ 0 → (γ_traj 1).1.1 - (γ_traj 0).1.1 ≠ 0) ∧
      (∀ t, cawleyGaugeFixedHamiltonian a_real (γ_traj t) = 0) ∧
      cawleyQuantumHamiltonian ℏ a_cplx (ψ 0) = 0 ∧
      IsSchrodingerCawleySol ℏ (cawleyQuantumHamiltonian ℏ a_cplx) ψ ∧
      (∀ t, IsCawleyPhysicalState ℏ (ψ t) ∧ ψ t = ψ 0) := by
  intro a_real a_cplx ψ
  have ha1 : ContDiff ℝ 1 a_real :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const
  have hsol := cawleyGaugeFixed_solution ha1 hγ hz0 hpx0
  obtain ⟨hHq, hschr, _, hst⟩ := cawleyQuantumHamiltonian_linear_stationary ℏ α β γ c
  exact ⟨hsol, fun hpz ↦ by rw [(hsol 1).1]; simpa using hpz, fun t ↦ by
    obtain ⟨_, hpx, hz, _⟩ := hsol t; simp [cawleyGaugeFixedHamiltonian_apply, hpx, hz],
    hHq, hschr, hst⟩

/-- Explicit classical-to-quantum correspondence for arbitrary initial `(x₀, p₀z)` and affine gauge
`a(x, p_z) = α x + β p_z + γ`. -/
theorem cawley_classical_quantum_link (ℏ α β γ x₀ p₀z : ℝ) (c : ℂ) :
    let a_real : ℝ × ℝ → ℝ := fun xp ↦ α * xp.1 + β * xp.2 + γ
    let a_cplx : ℝ × ℝ → ℂ := fun xp ↦ (a_real xp : ℂ)
    let γ_base : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t ↦ ((t * p₀z + x₀, 0), (0, p₀z))
    let ψ : ℝ → ℝ × ℝ → ℂ := fun _ _ ↦ c
    (∀ t, HasDerivAt γ_base
        (cawleyBaseSymp.hamiltonianVectorField (cawleyGaugeFixedHamiltonian a_real)
          (γ_base t)) t) ∧
      (∀ t, (γ_base t).1.1 = t * p₀z + x₀ ∧ (γ_base t).1.2 = 0 ∧
        (γ_base t).2.1 = 0 ∧ (γ_base t).2.2 = p₀z) ∧
      (p₀z ≠ 0 → (γ_base 1).1.1 - (γ_base 0).1.1 ≠ 0) ∧
      (∀ t, cawleyGaugeFixedHamiltonian a_real (γ_base t) = 0) ∧
      (∀ xp, cawleyQuantumHamiltonian ℏ a_cplx (ψ 0) xp = 0) ∧
      IsSchrodingerCawleySol ℏ (cawleyQuantumHamiltonian ℏ a_cplx) ψ ∧
      (∀ t, IsCawleyPhysicalState ℏ (ψ t) ∧ ψ t = ψ 0) := by
  intro a_real a_cplx γ_base ψ
  have ha1 : ContDiff ℝ 1 a_real :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const
  have hbase := (cawley_gaugeFixed_lift_isTotalHamiltonianTraj ha1 x₀ p₀z).2.2.1
  have hlink := cawley_classical_traj_quantum_link ℏ α β γ c hbase rfl rfl
  refine ⟨hbase, fun t ↦ by simp [γ_base], fun hpz ↦ by simp [γ_base, hpz],
    hlink.2.2.1, fun xp ↦ by rw [hlink.2.2.2.1]; rfl, hlink.2.2.2.2.1, hlink.2.2.2.2.2⟩

/-- Concrete non-vacuity witness jointly inhabiting both quantum systems with `ℏ = 1`, `c = 1`,
`a_exp(x) = 2x + 1`, and `a_cawley(x, p_z) = 3x - 2p_z + 1`. -/
theorem nonvacuous_quantization_witness :
    let a_exp_real : ℝ → ℝ := fun x ↦ 2 * x + 1
    let a_exp : ℝ → ℂ := fun x ↦ (a_exp_real x : ℂ)
    let a_cawley_real : ℝ × ℝ → ℝ := fun xp ↦ 3 * xp.1 - 2 * xp.2 + 1
    let a_cawley : ℝ × ℝ → ℂ := fun xp ↦ (a_cawley_real xp : ℂ)
    let ψ_exp : ℝ → ℝ → ℂ := fun _ _ ↦ 1
    let ψ_cawley : ℝ → ℝ × ℝ → ℂ := fun _ _ ↦ 1
    let γ_cawley : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t ↦ ((t * 2 + 1, 0), (0, 2))
    (expHermitianHamiltonian 1 a_exp (ψ_exp 0) 0 = -Complex.exp (-1) ∧
        expHermitianHamiltonian 1 a_exp (ψ_exp 0) 0 ≠ 0 ∧
        ¬ IsSchrodinger1DSol 1 (expHermitianHamiltonian 1 a_exp) ψ_exp) ∧
      (expHermitianHamiltonian 1 (fun _ ↦ (1 : ℂ)) (ψ_exp 0) = 0 ∧
        IsSchrodinger1DSol 1 (expHermitianHamiltonian 1 (fun _ ↦ (1 : ℂ))) ψ_exp) ∧
      (expSandwichHamiltonian 1 a_exp (ψ_exp 0) = 0 ∧
        IsSchrodinger1DSol 1 (expSandwichHamiltonian 1 a_exp) ψ_exp ∧
        expGaugeFixedHamiltonian a_exp_real (1, 0) = 0) ∧
      (IsCawleyPhysicalState 1 (ψ_cawley 0) ∧
        cawleyQuantumHamiltonian 1 a_cawley (ψ_cawley 0) = 0 ∧
        IsSchrodingerCawleySol 1 (cawleyQuantumHamiltonian 1 a_cawley) ψ_cawley ∧
        (γ_cawley 1).1.1 - (γ_cawley 0).1.1 = 2 ∧
        (∀ t, cawleyGaugeFixedHamiltonian a_cawley_real (γ_cawley t) = 0)) ∧
      (cawleyQuantumHamiltonian 1 (fun u ↦ ((u.2 ^ 2 : ℝ) : ℂ)) (ψ_cawley 0) =
        fun _ ↦ (1 / 2 : ℂ)) := by
  intro a_exp_real a_exp a_cawley_real a_cawley ψ_exp ψ_cawley γ_cawley
  have herr := exp_hermitian_linear_gauge_not_zero_energy 1 2 1 one_ne_zero (by norm_num) 1
    one_ne_zero
  have hr1 := expHermitianHamiltonian_const_gauge_stationary 1 (1 : ℂ) 1
  have hr2 := expSandwichHamiltonian_stationary 1 a_exp_real 1
  have hcl := cawley_classical_quantum_link 1 3 (-2) 1 1 2 1
  have ha_sub : (fun xp : ℝ × ℝ ↦ 3 * xp.1 + (-2) * xp.2 + 1) = a_cawley_real :=
    funext fun xp ↦ by simp only [a_cawley_real]; ring
  have ha_cplx : (fun xp : ℝ × ℝ ↦ ((3 * xp.1 + (-2) * xp.2 + 1 : ℝ) : ℂ)) = a_cawley :=
    funext fun xp ↦ by simp only [a_cawley, a_cawley_real]; push_cast; ring
  refine ⟨⟨?_, herr.2.1 0, herr.2.2.2⟩, ⟨hr1.1, hr1.2.1⟩, ⟨?_, hr2.2.1, ?_⟩,
    ⟨(hcl.2.2.2.2.2.2 0).1, ?_, ?_, by simp [γ_cawley], ?_⟩, ?_⟩
  · have h0 := herr.1 0; simp only [a_exp, a_exp_real, ψ_exp] at h0 ⊢; rw [h0]; norm_num
  · simpa [a_exp, a_exp_real, ψ_exp] using hr2.1
  · simp [expGaugeFixedHamiltonian_apply]
  · ext xp; have hx := hcl.2.2.2.2.1 xp; rw [ha_cplx] at hx; exact hx
  · have hs := hcl.2.2.2.2.2.1; rw [ha_cplx] at hs; exact hs
  · intro t; have ht := hcl.2.2.2.1 t; rw [ha_sub] at ht; exact ht
  · ext xp; rw [cawleyQuantumHamiltonian_quad_const 1 1 xp]; norm_num

end CawleyQuantization

end

end Papers.arxiv_2306_03080
