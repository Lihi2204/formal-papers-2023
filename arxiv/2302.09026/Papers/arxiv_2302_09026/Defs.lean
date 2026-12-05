module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Maschke, Jonas Kirchhoff, "Port
   maps of Irreversible Port Hamiltonian Systems", arXiv:2302.09026v1,
   https://arxiv.org/abs/2302.09026v1. Original paper copyright (c) 2023 Bernhard Maschke, Jonas
   Kirchhoff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Irreversible Port-Hamiltonian Operators and Interface Port-Map Structures

In Lean under standard Lean axioms, coordinate algebraic and thermodynamic definitions for
`arXiv:2302.09026v1` (*Port maps of Irreversible Port Hamiltonian Systems* by Bernhard Maschke
and Jonas Kirchhoff): constant-matrix Poisson brackets, affine-input Irreversible Port-Hamiltonian
control structures on $\mathbb{R}^n$ (`Fin n → ℝ`), separable linear environment energy and
entropy potentials on $\mathbb{R}^n \times \mathbb{R}^m$, interface driving brackets, and
nonlinear irreversible interface port maps.

## Main declarations

- **Constant Poisson bracket, internal drift & affine-input formulation**:
  `Papers.arxiv_2302_09026.iphsPoissonBracket`,
  `Papers.arxiv_2302_09026.iphsInternalDrift`,
  `Papers.arxiv_2302_09026.affineIPHSDrift`,
  `Papers.arxiv_2302_09026.internalEntropyProduction`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.bracket`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.internalDrift`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.drift`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.internalEntropyProd`.
- **Linear environment potentials & irreversible interface port maps**:
  `Papers.arxiv_2302_09026.totalPortHamiltonian`,
  `Papers.arxiv_2302_09026.totalPortEntropy`,
  `Papers.arxiv_2302_09026.interfaceDrivingBracket`,
  `Papers.arxiv_2302_09026.irreversiblePortInput`,
  `Papers.arxiv_2302_09026.irreversiblePortOutput`,
  `Papers.arxiv_2302_09026.portIPHSDrift`,
  `Papers.arxiv_2302_09026.portIPHSOperatorMatrix`,
  `Papers.arxiv_2302_09026.portEntropyProduction`.
- **Bundled irreversible interface port-Hamiltonian structures**:
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonian`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.drift`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.output`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.operatorMatrix`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.internalEntropyProd`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.portEntropyProd`.

## Source correspondence

From `PortMapIPHS_arxiv.tex` (`arXiv:2302.09026v1`):
- : `Papers.arxiv_2302_09026.iphsPoissonBracket`,
  `Papers.arxiv_2302_09026.iphsPoissonBracket_def`,
  `Papers.arxiv_2302_09026.iphsPoissonBracket_apply`.
- , : `Papers.arxiv_2302_09026.iphsInternalDrift`,
  `Papers.arxiv_2302_09026.affineIPHSDrift`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.bracket`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.internalDrift`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.drift`,
  `Papers.arxiv_2302_09026.AffineIrreversiblePortHamiltonian.internalEntropyProd`.
- : `Papers.arxiv_2302_09026.internalEntropyProduction`,
  `Papers.arxiv_2302_09026.internalEntropyProduction_def`,
  `Papers.arxiv_2302_09026.internalEntropyProduction_apply`.
- , :
  `Papers.arxiv_2302_09026.totalPortHamiltonian`,
  `Papers.arxiv_2302_09026.totalPortEntropy`,
  `Papers.arxiv_2302_09026.interfaceDrivingBracket`,
  `Papers.arxiv_2302_09026.irreversiblePortInput`,
  `Papers.arxiv_2302_09026.irreversiblePortOutput`.
- , , :
  `Papers.arxiv_2302_09026.portIPHSDrift`,
  `Papers.arxiv_2302_09026.portIPHSOperatorMatrix`,
  `Papers.arxiv_2302_09026.portEntropyProduction`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonian`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.drift`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.output`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.operatorMatrix`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.internalEntropyProd`,
  `Papers.arxiv_2302_09026.IrreversiblePortHamiltonianOn.portEntropyProd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics

open scoped Matrix

section Calculus

variable {n : ℕ}

/-- Coordinate partial derivative of a scalar function `f : (Fin n → ℝ) → ℝ` along `i`. -/
noncomputable def partialDeriv (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv_apply (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- Coordinate gradient of a scalar function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f x

theorem grad_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    grad f x i = partialDeriv i f x := rfl

private lemma pi_eq_sum_single {m : ℕ} (v : Fin m → ℝ) :
    v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem fderiv_apply_eq_dotProduct_grad (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, grad_apply, partialDeriv_apply, mul_comm]

theorem partialDeriv_add (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_add hf hg, add_apply]

theorem partialDeriv_const_mul (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : Fin n → ℝ ↦ (0 : ℝ) * f y) = fun _ ↦ 0 := by ext y; ring
    rw [h0, partialDeriv_apply, fderiv_const_apply, zero_apply, zero_mul]
  · by_cases hf : DifferentiableAt ℝ f x
    · rw [partialDeriv_apply, fderiv_const_mul hf, smul_apply, smul_eq_mul, partialDeriv_apply]
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf <| by
        have h1 : f = fun y ↦ c⁻¹ * (c * f y) := by
          ext y; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [h1]
        exact h.const_mul c⁻¹
      rw [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hcf, partialDeriv_apply,
        fderiv_zero_of_not_differentiableAt hf, zero_apply, mul_zero]

theorem partialDeriv_mul (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_comp_real (i : Fin n) {g : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (g ∘ f) x = deriv g (f x) * partialDeriv i f x := by
  have hcomp : HasFDerivAt (g ∘ f)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (f x))).comp (fderiv ℝ f x)) x :=
    hg.hasDerivAt.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    ← partialDeriv_apply, mul_comm]

theorem partialDeriv_coord_self (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y i) x = 1 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same]

theorem partialDeriv_coord_of_ne {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = 0 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv,
    ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hij.symm]

theorem grad_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y + g y) x = grad f x + grad g x := by
  ext i
  exact partialDeriv_add i hf hg

theorem grad_const_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    grad (fun y ↦ c * f y) x = c • grad f x := by
  ext i
  exact partialDeriv_const_mul i c f x

theorem grad_coord (j : Fin n) (x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ y j) x = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h
    rw [grad_apply, partialDeriv_coord_self, Pi.single_eq_same]
  · rw [grad_apply, partialDeriv_coord_of_ne h, Pi.single_eq_of_ne h]

end Calculus

section SkewSymmetry

theorem dotProduct_mulVec_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJ : J.transpose = -J) (v w : ι → ℝ) :
    dotProduct v (J.mulVec w) = -dotProduct w (J.mulVec v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

theorem dotProduct_mulVec_self_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJ : J.transpose = -J) (v : ι → ℝ) :
    dotProduct v (J.mulVec v) = 0 := by
  have h := dotProduct_mulVec_of_transpose_eq_neg hJ v v
  linarith

/-- Standard $2 \times 2$ symplectic matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def stdSymplecticMatrix2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem stdSymplecticMatrix2D_apply (i j : Fin 2) :
    stdSymplecticMatrix2D i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

theorem stdSymplecticMatrix2D_transpose :
    stdSymplecticMatrix2D.transpose = -stdSymplecticMatrix2D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdSymplecticMatrix2D_apply]

end SkewSymmetry

section PoissonBrackets

variable {n m : ℕ}

/-- Noncanonical bracket $\{f, h\}_J(x) = \nabla f(x) \cdot (J(x)\,\nabla h(x))$. -/
noncomputable def noncanonicalBracket (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad f x) ((J x).mulVec (grad h x))

theorem noncanonicalBracket_mul_left (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    noncanonicalBracket J (fun y ↦ f y * g y) h x =
      noncanonicalBracket J f h x * g x + f x * noncanonicalBracket J g h x := by
  have hgrad : grad (fun y ↦ f y * g y) x = g x • grad f x + f x • grad g x := by
    ext i
    rw [grad_apply, partialDeriv_mul i hf hg, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, grad_apply, grad_apply]
    ring
  rw [noncanonicalBracket, hgrad, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, noncanonicalBracket, noncanonicalBracket]
  ring

theorem noncanonicalBracket_mul_right (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    noncanonicalBracket J f (fun y ↦ g y * h y) x =
      noncanonicalBracket J f g x * h x + g x * noncanonicalBracket J f h x := by
  have hgrad : grad (fun y ↦ g y * h y) x = h x • grad g x + g x • grad h x := by
    ext i
    rw [grad_apply, partialDeriv_mul i hg hh, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, grad_apply, grad_apply]
    ring
  rw [noncanonicalBracket, hgrad, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    noncanonicalBracket, noncanonicalBracket]
  ring

/-- Jacobiator of the bracket induced by `J` on observables `f₁`, `f₂`, `f₃` at `x`. -/
noncomputable def jacobiator (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f₁ f₂ f₃ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  noncanonicalBracket J f₁ (noncanonicalBracket J f₂ f₃) x +
    noncanonicalBracket J f₂ (noncanonicalBracket J f₃ f₁) x +
    noncanonicalBracket J f₃ (noncanonicalBracket J f₁ f₂) x

/-- Pointwise skew-symmetry of an operator field `J`. -/
def IsSkewSymmetricOperatorField (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, (J x).transpose = -J x

/-- Jacobi identity for `J` on all `C^2` observables. -/
def SatisfiesJacobiIdentity (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ f₁ f₂ f₃ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ → ContDiff ℝ 2 f₃ → ∀ x, jacobiator J f₁ f₂ f₃ x = 0

theorem satisfiesJacobiIdentity_iff (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesJacobiIdentity J ↔
      ∀ f₁ f₂ f₃ : (Fin n → ℝ) → ℝ,
        ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ → ContDiff ℝ 2 f₃ →
          ∀ x, jacobiator J f₁ f₂ f₃ x = 0 := Iff.rfl

/-- A Poisson operator field is a skew-symmetric operator field satisfying the Jacobi identity. -/
def IsPoissonOperatorField (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J

theorem isPoissonOperatorField_iff (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    IsPoissonOperatorField J ↔
      IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J := Iff.rfl

private lemma partialDeriv_differentiableAt {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin n) (x : Fin n → ℝ) : DifferentiableAt ℝ (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).differentiableAt.comp x hfd

private lemma partialDeriv_comm_of_contDiff {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : ∀ a b : Fin n, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := fun a b ↦ by
    let ev := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : Fin n → ℝ)
    have hcomp : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    have hfn : partialDeriv b f = ev ∘ fderiv ℝ f := rfl
    rw [partialDeriv_apply, hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [h1 i j, h1 j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single i 1) (Pi.single j 1)

private lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, partialDeriv i (F k) x := by
  have hfd : HasFDerivAt (fun y ↦ ∑ k ∈ s, F k y) (∑ k ∈ s, fderiv ℝ (F k) x) x :=
    HasFDerivAt.fun_sum fun k hk ↦ (hF k hk).hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv, sum_apply]
  rfl

private lemma nested_const_bracket_expand (J : Matrix (Fin n) (Fin n) ℝ)
    {f₁ f₂ f₃ : (Fin n → ℝ) → ℝ} (hf₂ : ContDiff ℝ 2 f₂) (hf₃ : ContDiff ℝ 2 f₃)
    (x : Fin n → ℝ) :
    noncanonicalBracket (fun _ ↦ J) f₁ (noncanonicalBracket (fun _ ↦ J) f₂ f₃) x =
      (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 f₁ x *
          partialDeriv p.1.2 (partialDeriv p.2.1 f₂) x * partialDeriv p.2.2 f₃ x) +
      (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 f₁ x *
          partialDeriv p.2.1 f₂ x * partialDeriv p.1.2 (partialDeriv p.2.2 f₃) x) := by
  have hbr_eq : noncanonicalBracket (fun _ ↦ J) f₂ f₃ =
      fun y ↦ ∑ a : Fin n, ∑ b : Fin n, J a b * (partialDeriv a f₂ y * partialDeriv b f₃ y) := by
    ext y
    simp only [noncanonicalBracket, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hpd_br : ∀ j, partialDeriv j (noncanonicalBracket (fun _ ↦ J) f₂ f₃) x =
      ∑ a : Fin n, ∑ b : Fin n, J a b *
        (partialDeriv j (partialDeriv a f₂) x * partialDeriv b f₃ x +
          partialDeriv a f₂ x * partialDeriv j (partialDeriv b f₃) x) := fun j ↦ by
    rw [hbr_eq, partialDeriv_sum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [partialDeriv_sum]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [partialDeriv_const_mul,
          partialDeriv_mul j (partialDeriv_differentiableAt hf₂ a x)
            (partialDeriv_differentiableAt hf₃ b x)]
      · intro b _
        exact ((partialDeriv_differentiableAt hf₂ a x).fun_mul
          (partialDeriv_differentiableAt hf₃ b x)).const_mul (J a b)
    · intro a _
      exact DifferentiableAt.fun_sum fun b _ ↦
        ((partialDeriv_differentiableAt hf₂ a x).fun_mul
          (partialDeriv_differentiableAt hf₃ b x)).const_mul (J a b)
  simp only [noncanonicalBracket, dotProduct, Matrix.mulVec, grad_apply, hpd_br, Finset.mul_sum,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem isPoissonOperatorField_const_of_transpose_eq_neg {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.transpose = -J) : IsPoissonOperatorField (fun _ ↦ J) := by
  refine ⟨fun _ ↦ hJ, fun f₁ f₂ f₃ hf₁ hf₂ hf₃ x ↦ ?_⟩
  have hJ_skew : ∀ a b, J b a = -J a b := fun a b ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hJ a) b
  rw [jacobiator, nested_const_bracket_expand J hf₂ hf₃ x,
    nested_const_bracket_expand J hf₃ hf₁ x, nested_const_bracket_expand J hf₁ hf₂ x]
  let σ : ((Fin n × Fin n) × (Fin n × Fin n)) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := fun p ↦ ((p.2.2, p.2.1), (p.1.1, p.1.2))
      invFun := fun p ↦ ((p.2.1, p.2.2), (p.1.2, p.1.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcancel : ∀ (g₁ g₂ g₃ : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 g₂ →
      (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 g₁ x *
          partialDeriv p.1.2 (partialDeriv p.2.1 g₂) x * partialDeriv p.2.2 g₃ x) +
      (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 g₃ x *
          partialDeriv p.2.1 g₁ x * partialDeriv p.1.2 (partialDeriv p.2.2 g₂) x) = 0 :=
    fun g₁ g₂ g₃ hg₂ ↦ by
      have hre : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
          J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 g₃ x *
            partialDeriv p.2.1 g₁ x * partialDeriv p.1.2 (partialDeriv p.2.2 g₂) x) =
          ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
            -(J p.1.1 p.1.2 * J p.2.1 p.2.2 * partialDeriv p.1.1 g₁ x *
              partialDeriv p.1.2 (partialDeriv p.2.1 g₂) x * partialDeriv p.2.2 g₃ x) := by
        refine (Fintype.sum_equiv σ _ _ fun p ↦ ?_).symm
        simp only [σ, Equiv.coe_fn_mk]
        rw [hJ_skew p.2.1 p.2.2, partialDeriv_comm_of_contDiff hg₂ p.2.1 p.1.2 x]
        ring
      rw [hre, Finset.sum_neg_distrib, add_neg_cancel]
  have h1 := hcancel f₁ f₂ f₃ hf₂
  have h2 := hcancel f₂ f₃ f₁ hf₃
  have h3 := hcancel f₃ f₁ f₂ hf₁
  linarith

theorem exists_isSkewSymmetricOperatorField_not_satisfiesJacobiIdentity :
    ∃ J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      IsSkewSymmetricOperatorField J ∧ ¬ SatisfiesJacobiIdentity J := by
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then x 1 else if i = 1 ∧ j = 0 then -x 1
      else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0
  refine ⟨J, fun x ↦ ?_, fun hJac ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  · let f₁ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0
    let f₂ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1
    let f₃ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 2
    have h0 := hJac f₁ f₂ f₃ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1) (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2) 0
    have h23 : noncanonicalBracket J f₂ f₃ = fun _ ↦ 1 := by
      ext y
      simp only [noncanonicalBracket, f₂, f₃, grad_coord, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, J]
      simp
    have h31 : noncanonicalBracket J f₃ f₁ = fun _ ↦ 0 := by
      ext y
      simp only [noncanonicalBracket, f₃, f₁, grad_coord, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, J]
      simp
    have h12 : noncanonicalBracket J f₁ f₂ = fun y ↦ y 1 := by
      ext y
      simp only [noncanonicalBracket, f₁, f₂, grad_coord, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, J]
      simp
    have hgrad_const : ∀ (c : ℝ) (y : Fin 3 → ℝ), grad (fun _ : Fin 3 → ℝ ↦ c) y = 0 := by
      intro c y; ext i
      rw [grad_apply, partialDeriv_apply, fderiv_const_apply, zero_apply, Pi.zero_apply]
    rw [jacobiator, h23, h31, h12] at h0
    simp only [noncanonicalBracket, hgrad_const, f₃, grad_coord, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, J] at h0
    norm_num at h0

end PoissonBrackets

section PortStructures

variable {n m : ℕ}

/-- Separable observable $H(x) + H_c(\xi)$ on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def separableObservable (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  H z.1 + Hc z.2

theorem separableObservable_apply (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    separableObservable H Hc z = H z.1 + Hc z.2 := rfl

theorem grad_separableObservable_fst (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun y ↦ separableObservable H Hc (y, ξ)) x = grad H x := by
  ext i
  rw [grad_apply, partialDeriv_apply, grad_apply, partialDeriv_apply]
  change fderiv ℝ (fun y ↦ H y + Hc ξ) x (Pi.single i 1) = fderiv ℝ H x (Pi.single i 1)
  rw [fderiv_add_const]

theorem grad_separableObservable_snd (H : (Fin n → ℝ) → ℝ) (Hc : (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun η ↦ separableObservable H Hc (x, η)) ξ = grad Hc ξ := by
  ext i
  rw [grad_apply, partialDeriv_apply, grad_apply, partialDeriv_apply]
  change fderiv ℝ (fun η ↦ H x + Hc η) ξ (Pi.single i 1) = fderiv ℝ Hc ξ (Pi.single i 1)
  rw [fderiv_const_add]

/-- Linear environment potential $\xi \mapsto u \cdot \xi$ on `Fin m → ℝ`. -/
def linearPortPotential (u : Fin m → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  dotProduct u ξ

theorem linearPortPotential_apply (u ξ : Fin m → ℝ) :
    linearPortPotential u ξ = dotProduct u ξ := rfl

private noncomputable def linearPortPotentialCLM (u : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ where
  toFun ξ := dotProduct u ξ
  map_add' ξ₁ ξ₂ := dotProduct_add u ξ₁ ξ₂
  map_smul' c ξ := by simp only [dotProduct_smul, RingHom.id_apply]
  cont := by unfold dotProduct; fun_prop

theorem differentiable_linearPortPotential (u : Fin m → ℝ) :
    Differentiable ℝ (linearPortPotential u) :=
  (linearPortPotentialCLM u).differentiable

theorem grad_linearPortPotential (u ξ : Fin m → ℝ) :
    grad (linearPortPotential u) ξ = u := by
  ext k
  have hfn : linearPortPotential u = linearPortPotentialCLM u := rfl
  rw [grad_apply, partialDeriv_apply, hfn, (linearPortPotentialCLM u).hasFDerivAt.fderiv]
  simp [linearPortPotentialCLM, dotProduct_single]

/-- Linear equivalence identifying `u : Fin m → ℝ` with the linear functional `ξ ↦ u · ξ`. -/
def linearPortPotentialEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] ((Fin m → ℝ) →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun ξ ↦ dotProduct u ξ
      map_add' := fun ξ₁ ξ₂ ↦ dotProduct_add u ξ₁ ξ₂
      map_smul' := fun c ξ ↦ by simp only [dotProduct_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := LinearMap.ext fun ξ ↦ add_dotProduct u₁ u₂ ξ
  map_smul' c u := LinearMap.ext fun ξ ↦ smul_dotProduct c u ξ
  invFun L i := L (Pi.single i 1)
  left_inv u := by ext i; simp [dotProduct_single]
  right_inv L := LinearMap.ext fun ξ ↦ by
    conv_rhs => rw [pi_eq_sum_single ξ]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, dotProduct,
      mul_comm]

theorem linearPortPotentialEquiv_apply (u ξ : Fin m → ℝ) :
    linearPortPotentialEquiv m u ξ = dotProduct u ξ := rfl

/-- Skew-symmetric anti-diagonal interface coupling block matrix
$\begin{pmatrix} 0 & g \\ -g^\top & 0 \end{pmatrix}$ on `Fin n ⊕ Fin m`. -/
def interfacePortMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 g (-g.transpose) 0

@[simp] theorem interfacePortMatrix_inl_inl (g : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    interfacePortMatrix g (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] theorem interfacePortMatrix_inl_inr (g : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (k : Fin m) :
    interfacePortMatrix g (Sum.inl i) (Sum.inr k) = g i k := rfl

@[simp] theorem interfacePortMatrix_inr_inl (g : Matrix (Fin n) (Fin m) ℝ) (k : Fin m)
    (i : Fin n) :
    interfacePortMatrix g (Sum.inr k) (Sum.inl i) = -g i k := rfl

@[simp] theorem interfacePortMatrix_inr_inr (g : Matrix (Fin n) (Fin m) ℝ) (k l : Fin m) :
    interfacePortMatrix g (Sum.inr k) (Sum.inr l) = 0 := rfl

theorem interfacePortMatrix_transpose (g : Matrix (Fin n) (Fin m) ℝ) :
    (interfacePortMatrix g).transpose = -interfacePortMatrix g := by
  ext (i | k) (j | l) <;> simp

theorem isPoissonOperatorField_const_interfacePortMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    IsPoissonOperatorField
      (fun _ : Fin (n + m) → ℝ ↦
        Matrix.reindex finSumFinEquiv finSumFinEquiv (interfacePortMatrix g)) := by
  refine isPoissonOperatorField_const_of_transpose_eq_neg ?_
  ext p q
  simpa only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply] using
    congrFun (congrFun (interfacePortMatrix_transpose g) (finSumFinEquiv.symm p))
      (finSumFinEquiv.symm q)

theorem dotProduct_interfacePortMatrix_mulVec_elim (g : Matrix (Fin n) (Fin m) ℝ)
    (a b : Fin n → ℝ) (c d : Fin m → ℝ) :
    dotProduct (Sum.elim a c) ((interfacePortMatrix g).mulVec (Sum.elim b d)) =
      dotProduct (g.transpose.mulVec a) d - dotProduct c (g.transpose.mulVec b) := by
  have hmv : (interfacePortMatrix g).mulVec (Sum.elim b d) =
      Sum.elim (g.mulVec d) (-g.transpose.mulVec b) := by
    ext (i | k)
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  rw [hmv]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  change dotProduct a (g.mulVec d) = dotProduct (g.transpose.mulVec a) d
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Extended skew-symmetric block matrix $\begin{pmatrix} J & g \\ -g^\top & 0 \end{pmatrix}$
on `Fin n ⊕ Fin m`. -/
def extendedPortMatrix (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks J g (-g.transpose) 0

@[simp] theorem extendedPortMatrix_inl_inl (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    extendedPortMatrix J g (Sum.inl i) (Sum.inl j) = J i j := rfl

@[simp] theorem extendedPortMatrix_inl_inr (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (k : Fin m) :
    extendedPortMatrix J g (Sum.inl i) (Sum.inr k) = g i k := rfl

@[simp] theorem extendedPortMatrix_inr_inl (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) (i : Fin n) :
    extendedPortMatrix J g (Sum.inr k) (Sum.inl i) = -g i k := rfl

@[simp] theorem extendedPortMatrix_inr_inr (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (k l : Fin m) :
    extendedPortMatrix J g (Sum.inr k) (Sum.inr l) = 0 := rfl

theorem extendedPortMatrix_transpose_of_skew {J : Matrix (Fin n) (Fin n) ℝ}
    {g : Matrix (Fin n) (Fin m) ℝ} (hJ : J.transpose = -J) :
    (extendedPortMatrix J g).transpose = -extendedPortMatrix J g := by
  ext (i | k) (j | l)
  · simpa [Matrix.transpose_apply] using congrFun (congrFun hJ i) j
  · simp
  · simp
  · simp

/-- Lossless Port-Hamiltonian drift $J(x)\,\nabla H(x) + g(x)\,u$. -/
noncomputable def losslessPortDrift (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (J x).mulVec (grad H x) + (g x).mulVec u

theorem losslessPortDrift_def (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    losslessPortDrift J g H x u = (J x).mulVec (grad H x) + (g x).mulVec u := rfl

/-- Conjugate lossless Port-Hamiltonian output $g(x)^\top \nabla H(x)$. -/
noncomputable def portOutput (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  (g x).transpose.mulVec (grad H x)

theorem portOutput_def (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    portOutput g H x = (g x).transpose.mulVec (grad H x) := rfl

theorem extendedPortMatrix_mulVec_elim (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (extendedPortMatrix (J x) (g x)).mulVec (Sum.elim (grad H x) u) =
      Sum.elim (losslessPortDrift J g H x u) (-portOutput g H x) := by
  ext (i | k)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, losslessPortDrift]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, portOutput, Finset.sum_neg_distrib]

/-- Extended port linear map $(p, u) \mapsto (J p + g u, -g^\top p)$. -/
def extendedPortLinearMap (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) where
  toFun p := (J.mulVec p.1 + g.mulVec p.2, -g.transpose.mulVec p.1)
  map_add' p q := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.neg_apply, Pi.add_apply]; ring
  map_smul' c p := by
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring

theorem extendedPortLinearMap_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : Fin n → ℝ) (u : Fin m → ℝ) :
    extendedPortLinearMap J g (p, u) = (J.mulVec p + g.mulVec u, -g.transpose.mulVec p) := rfl

theorem extendedPortLinearMap_grad_separable_linear
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u ξ : Fin m → ℝ) :
    extendedPortLinearMap (J x) (g x)
        (grad (fun y ↦ separableObservable H (linearPortPotential u) (y, ξ)) x,
          grad (fun η ↦ separableObservable H (linearPortPotential u) (x, η)) ξ) =
      (losslessPortDrift J g H x u, -portOutput g H x) := by
  rw [grad_separableObservable_fst, grad_separableObservable_snd, grad_linearPortPotential,
    extendedPortLinearMap_apply, losslessPortDrift_def, portOutput_def]

/-- Port-bundle linear map $(p, u) \mapsto (J p + g u, g^\top p)$. -/
def portBundleLinearMap (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) where
  toFun p := (J.mulVec p.1 + g.mulVec p.2, g.transpose.mulVec p.1)
  map_add' p q := by
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c p := by
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

theorem portBundleLinearMap_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : Fin n → ℝ) (u : Fin m → ℝ) :
    portBundleLinearMap J g (p, u) = (J.mulVec p + g.mulVec u, g.transpose.mulVec p) := rfl

theorem portBundleLinearMap_grad (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portBundleLinearMap (J x) (g x) (grad H x, u) =
      (losslessPortDrift J g H x u, portOutput g H x) := rfl

/-- Bundled lossless Port-Hamiltonian structure on `Fin n → ℝ` with `m`-dimensional port. -/
@[ext]
structure PortHamiltonian (n m : ℕ) where
  /-- Smooth Hamiltonian energy function. -/
  H : (Fin n → ℝ) → ℝ
  /-- State-dependent skew-symmetric interconnection matrix field. -/
  J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- State-dependent input-port matrix field. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Smoothness of the Hamiltonian function `H`. -/
  smooth_H : ContDiff ℝ (⊤ : ℕ∞) H
  /-- Pointwise skew-symmetry `J(x)ᵀ = -J(x)`. -/
  skew_J : ∀ x, (J x).transpose = -J x

/-- Lossless drift vector field of a bundled `PortHamiltonian`. -/
noncomputable def PortHamiltonian.drift (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  losslessPortDrift P.J P.g P.H x u

theorem PortHamiltonian.drift_def (P : PortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = losslessPortDrift P.J P.g P.H x u := rfl

/-- Conjugate output of a bundled `PortHamiltonian`. -/
noncomputable def PortHamiltonian.output (P : PortHamiltonian n m) (x : Fin n → ℝ) : Fin m → ℝ :=
  portOutput P.g P.H x

theorem PortHamiltonian.output_def (P : PortHamiltonian n m) (x : Fin n → ℝ) :
    P.output x = portOutput P.g P.H x := rfl

theorem PortHamiltonian.hasDerivAt_energy_balance (P : PortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x) (dotProduct (P.output (x t)) (u t)) t := by
  have hH : DifferentiableAt ℝ P.H (x t) := (P.smooth_H.differentiable (by simp)) (x t)
  have hdot : dotProduct (grad P.H (x t)) (P.drift (x t) (u t)) =
      dotProduct (P.output (x t)) (u t) := by
    rw [P.drift_def, losslessPortDrift_def, P.output_def, portOutput_def, dotProduct_add,
      dotProduct_mulVec_self_of_transpose_eq_neg (P.skew_J (x t)) (grad P.H (x t)), zero_add,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [← hdot, ← fderiv_apply_eq_dotProduct_grad P.H (x t) (P.drift (x t) (u t))]
  exact hH.hasFDerivAt.comp_hasDerivAt t hx

end PortStructures

end Dynamics

end

public section

namespace Papers.arxiv_2302_09026

open Dynamics
open scoped Matrix

/-! ### Section 2.1: Constant Poisson bracket, internal drift, and affine-input formulation -/

section AffineIPHS

variable {n m : ℕ}

/-- Constant-matrix Poisson bracket $\{f, h\}_J(x) = \nabla f(x) \cdot (J\,\nabla h(x))$ on
`Fin n → ℝ`, defined via `Dynamics.noncanonicalBracket` for the constant operator field
`fun _ ↦ J`. -/
noncomputable def iphsPoissonBracket (J : Matrix (Fin n) (Fin n) ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  noncanonicalBracket (fun _ ↦ J) f h x

/-- Definitional expansion of `iphsPoissonBracket` via `Dynamics.noncanonicalBracket`. -/
theorem iphsPoissonBracket_def (J : Matrix (Fin n) (Fin n) ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J f h x = noncanonicalBracket (fun _ ↦ J) f h x := by rfl

@[simp, grind =] theorem iphsPoissonBracket_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (f h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iphsPoissonBracket J f h x = dotProduct (grad f x) (J.mulVec (grad h x)) := by rfl

/-- Internal irreversible drift vector field
$\gamma(x, \nabla H(x))\,\{S, H\}_J(x)\,J\,\nabla H(x)$ on `Fin n → ℝ`. -/
noncomputable def iphsInternalDrift (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (γ x (grad H x) * iphsPoissonBracket J S H x) • J.mulVec (grad H x)

/-- Definitional expansion of `iphsInternalDrift`. -/
theorem iphsInternalDrift_def (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    iphsInternalDrift J γ S H x =
      (γ x (grad H x) * iphsPoissonBracket J S H x) • J.mulVec (grad H x) := by rfl

@[simp, grind =] theorem iphsInternalDrift_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    iphsInternalDrift J γ S H x i =
      γ x (grad H x) * dotProduct (grad S x) (J.mulVec (grad H x)) *
        (J.mulVec (grad H x)) i := by rfl

/-- Full state-velocity vector field
$\gamma(x, \nabla H(x))\,\{S, H\}_J(x)\,J\,\nabla H(x) + W(x, \nabla H(x)) + g(x, \nabla H(x))\,u$
of an affine-input Irreversible Port-Hamiltonian control formulation on `Fin n → ℝ` with input
`u : Fin m → ℝ`. -/
noncomputable def affineIPHSDrift (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  iphsInternalDrift J γ S H x + W x (grad H x) + (g x (grad H x)).mulVec u

/-- Definitional expansion of `affineIPHSDrift`. -/
theorem affineIPHSDrift_def (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    affineIPHSDrift J γ S H W g x u =
      iphsInternalDrift J γ S H x + W x (grad H x) + (g x (grad H x)).mulVec u := by rfl

@[simp, grind =] theorem affineIPHSDrift_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    affineIPHSDrift J γ S H W g x u i =
      γ x (grad H x) * dotProduct (grad S x) (J.mulVec (grad H x)) *
          (J.mulVec (grad H x)) i +
        W x (grad H x) i + ((g x (grad H x)).mulVec u) i := by rfl

/-- Internal entropy production rate
$\sigma_{\mathrm{int}}(x) = \gamma(x, \nabla H(x))\,\{S, H\}_J(x)^2$ due to internal irreversible
phenomena at state `x : Fin n → ℝ`. -/
noncomputable def internalEntropyProduction (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  γ x (grad H x) * iphsPoissonBracket J S H x ^ 2

/-- Definitional expansion of `internalEntropyProduction`. -/
theorem internalEntropyProduction_def (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    internalEntropyProduction J γ S H x =
      γ x (grad H x) * iphsPoissonBracket J S H x ^ 2 := by rfl

@[simp, grind =] theorem internalEntropyProduction_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (S H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    internalEntropyProduction J γ S H x =
      γ x (grad H x) * dotProduct (grad S x) (J.mulVec (grad H x)) ^ 2 := by rfl

end AffineIPHS

/-- Bundled affine-input Irreversible Port-Hamiltonian structure on state space `Fin n → ℝ` with
control input dimension `m`, consisting of smooth Hamiltonian and entropy
functions `H` and `S`, a constant skew-symmetric structure matrix `J`, a strictly positive
constitutive multiplier `γ` whose evaluation along `(x, grad H x)` is smooth, and affine input
fields `W` and `g`. -/
@[ext]
structure AffineIrreversiblePortHamiltonian (n m : ℕ) where
  /-- Smooth Hamiltonian (total energy) function $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Smooth entropy function $S : \mathbb{R}^n \to \mathbb{R}$. -/
  S : (Fin n → ℝ) → ℝ
  /-- Constant skew-symmetric structure matrix $J \in \mathbb{R}^{n \times n}$. -/
  J : Matrix (Fin n) (Fin n) ℝ
  /-- State and co-state constitutive multiplier $\gamma(x, p) \in \mathbb{R}$. -/
  γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- Affine drift offset vector field $W(x, p) \in \mathbb{R}^n$ of the input map. -/
  W : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Affine control matrix field $g(x, p) \in \mathbb{R}^{n \times m}$ of the input map. -/
  g : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Smoothness ($C^\infty$) of the Hamiltonian function `H`. -/
  smooth_H : ContDiff ℝ (⊤ : ℕ∞) H
  /-- Smoothness ($C^\infty$) of the entropy function `S`. -/
  smooth_S : ContDiff ℝ (⊤ : ℕ∞) S
  /-- Skew-symmetry $J^\top = -J$ of the constant structure matrix `J`. -/
  skew_J : J.transpose = -J
  /-- Smoothness ($C^\infty$) of the composite constitutive factor
  $\hat{\gamma}(x) = \gamma(x, \nabla H(x))$. -/
  smooth_γ : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ γ x (grad H x))
  /-- Strict positivity $\gamma(x, \nabla H(x)) > 0$ at every state `x`. -/
  pos_γ : ∀ x, 0 < γ x (grad H x)

section AffineIPHSMethods

variable {n m : ℕ}

/-- Driving Poisson bracket $\{S, H\}_J(x)$ of an `AffineIrreversiblePortHamiltonian` structure `P`
at state `x`. -/
noncomputable def AffineIrreversiblePortHamiltonian.bracket
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) : ℝ :=
  iphsPoissonBracket P.J P.S P.H x

/-- Definitional expansion of `AffineIrreversiblePortHamiltonian.bracket`. -/
theorem AffineIrreversiblePortHamiltonian.bracket_def
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.bracket x = iphsPoissonBracket P.J P.S P.H x := by rfl

@[simp, grind =] theorem AffineIrreversiblePortHamiltonian.bracket_apply
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.bracket x = dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) := by rfl

/-- Internal irreversible drift vector field of an `AffineIrreversiblePortHamiltonian` structure
`P` at state `x`. -/
noncomputable def AffineIrreversiblePortHamiltonian.internalDrift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) : Fin n → ℝ :=
  iphsInternalDrift P.J P.γ P.S P.H x

/-- Definitional expansion of `AffineIrreversiblePortHamiltonian.internalDrift`. -/
theorem AffineIrreversiblePortHamiltonian.internalDrift_def
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.internalDrift x = iphsInternalDrift P.J P.γ P.S P.H x := by rfl

@[simp, grind =] theorem AffineIrreversiblePortHamiltonian.internalDrift_apply
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (i : Fin n) :
    P.internalDrift x i =
      P.γ x (grad P.H x) * dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) *
        (P.J.mulVec (grad P.H x)) i := by rfl

/-- Full affine-input drift vector field of an `AffineIrreversiblePortHamiltonian` structure `P` at
state `x` and control input `u`. -/
noncomputable def AffineIrreversiblePortHamiltonian.drift
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  affineIPHSDrift P.J P.γ P.S P.H P.W P.g x u

/-- Definitional expansion of `AffineIrreversiblePortHamiltonian.drift`. -/
theorem AffineIrreversiblePortHamiltonian.drift_def
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = affineIPHSDrift P.J P.γ P.S P.H P.W P.g x u := by rfl

@[simp, grind =] theorem AffineIrreversiblePortHamiltonian.drift_apply
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    P.drift x u i =
      P.γ x (grad P.H x) * dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) *
          (P.J.mulVec (grad P.H x)) i +
        P.W x (grad P.H x) i + ((P.g x (grad P.H x)).mulVec u) i := by rfl

/-- Internal entropy production rate $\sigma_{\mathrm{int}}(x)$ of an
`AffineIrreversiblePortHamiltonian` structure `P` at state `x`. -/
noncomputable def AffineIrreversiblePortHamiltonian.internalEntropyProd
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) : ℝ :=
  internalEntropyProduction P.J P.γ P.S P.H x

/-- Definitional expansion of `AffineIrreversiblePortHamiltonian.internalEntropyProd`. -/
theorem AffineIrreversiblePortHamiltonian.internalEntropyProd_def
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.internalEntropyProd x = internalEntropyProduction P.J P.γ P.S P.H x := by rfl

@[simp, grind =] theorem AffineIrreversiblePortHamiltonian.internalEntropyProd_apply
    (P : AffineIrreversiblePortHamiltonian n m) (x : Fin n → ℝ) :
    P.internalEntropyProd x =
      P.γ x (grad P.H x) * dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) ^ 2 := by rfl

end AffineIPHSMethods

/-! ### Sections 3.2 & 3.3: Linear environment potentials and irreversible interface port maps -/

section IrreversiblePortMaps

variable {n m : ℕ}

/-- Total state–environment Hamiltonian $H_{\mathrm{tot}}(x, \xi) = H(x) + u \cdot \xi$ on
`(Fin n → ℝ) × (Fin m → ℝ)` with linear environment potential parameterized by `u : Fin m → ℝ`. -/
noncomputable def totalPortHamiltonian (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  separableObservable H (linearPortPotential u) z

/-- Definitional expansion of `totalPortHamiltonian` via `Dynamics.separableObservable` and
`Dynamics.linearPortPotential`. -/
theorem totalPortHamiltonian_def (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    totalPortHamiltonian H u z = separableObservable H (linearPortPotential u) z := by rfl

@[simp, grind =] theorem totalPortHamiltonian_apply (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    totalPortHamiltonian H u z = H z.1 + dotProduct u z.2 := by rfl

/-- Total state–environment entropy $S_{\mathrm{tot}}(x, \xi) = S(x) + \tau \cdot \xi$ on
`(Fin n → ℝ) × (Fin m → ℝ)` with linear environment entropy potential parameterized by
`τ : Fin m → ℝ`. -/
noncomputable def totalPortEntropy (S : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  separableObservable S (linearPortPotential τ) z

/-- Definitional expansion of `totalPortEntropy` via `Dynamics.separableObservable` and
`Dynamics.linearPortPotential`. -/
theorem totalPortEntropy_def (S : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    totalPortEntropy S τ z = separableObservable S (linearPortPotential τ) z := by rfl

@[simp, grind =] theorem totalPortEntropy_apply (S : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    totalPortEntropy S τ z = S z.1 + dotProduct τ z.2 := by rfl

/-- Interface driving bracket
$\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}}} =
\begin{pmatrix} \nabla S(x) \\ \tau \end{pmatrix}^\top J_{\mathrm{port}}
\begin{pmatrix} \nabla H(x) \\ u \end{pmatrix}$ at state `x`, control input `u`, and environment
entropy parameter `τ`. -/
noncomputable def interfaceDrivingBracket (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ u : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (Sum.elim (grad S x) τ) ((interfacePortMatrix g).mulVec (Sum.elim (grad H x) u))

/-- Definitional block-matrix pairing of `interfaceDrivingBracket`. -/
theorem interfaceDrivingBracket_def (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ u : Fin m → ℝ) (x : Fin n → ℝ) :
    interfaceDrivingBracket g S H τ u x =
      dotProduct (Sum.elim (grad S x) τ)
        ((interfacePortMatrix g).mulVec (Sum.elim (grad H x) u)) := by rfl

/-- Irreversible interface port input vector field
$\gamma_{\mathrm{port}}(x, \nabla H(x), u)\,
\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}}}\,g\,u$ on `Fin n → ℝ`. -/
noncomputable def irreversiblePortInput (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) • g.mulVec u

/-- Definitional expansion of `irreversiblePortInput`. -/
theorem irreversiblePortInput_def (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    irreversiblePortInput g γPort S H τ x u =
      (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) • g.mulVec u := by rfl

@[simp, grind =] theorem irreversiblePortInput_apply (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    irreversiblePortInput g γPort S H τ x u i =
      γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x * (g.mulVec u) i := by rfl

/-- Conjugate irreversible port output vector
$y = \gamma_{\mathrm{port}}(x, \nabla H(x), u)\,
\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}}}\,g^\top \nabla H(x)$ on
`Fin m → ℝ`. -/
noncomputable def irreversiblePortOutput (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) • g.transpose.mulVec (grad H x)

/-- Definitional expansion of `irreversiblePortOutput`. -/
theorem irreversiblePortOutput_def (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    irreversiblePortOutput g γPort S H τ x u =
      (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) •
        g.transpose.mulVec (grad H x) := by rfl

@[simp, grind =] theorem irreversiblePortOutput_apply (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (k : Fin m) :
    irreversiblePortOutput g γPort S H τ x u k =
      γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x *
        (g.transpose.mulVec (grad H x)) k := by rfl

/-- Combined state-velocity drift vector field of an Irreversible Port-Hamiltonian formulation with
irreversible interface port map, adding internal drift and interface port input. -/
noncomputable def portIPHSDrift (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  iphsInternalDrift J γ S H x + irreversiblePortInput g γPort S H τ x u

/-- Definitional expansion of `portIPHSDrift`. -/
theorem portIPHSDrift_def (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portIPHSDrift J γ g γPort S H τ x u =
      iphsInternalDrift J γ S H x + irreversiblePortInput g γPort S H τ x u := by rfl

@[simp, grind =] theorem portIPHSDrift_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    portIPHSDrift J γ g γPort S H τ x u i =
      γ x (grad H x) * dotProduct (grad S x) (J.mulVec (grad H x)) *
          (J.mulVec (grad H x)) i +
        γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x * (g.mulVec u) i := by rfl

/-- Extended $(n + m) \times (n + m)$ skew-symmetric operator matrix on `Fin n ⊕ Fin m` generating
the state-velocity and negative-output pair $(\dot{x}, -y)$ from $(\nabla H(x), u)$. -/
noncomputable def portIPHSOperatorMatrix (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (γ x (grad H x) * iphsPoissonBracket J S H x) • Matrix.fromBlocks J 0 0 0 +
    (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) • interfacePortMatrix g

/-- Definitional expansion of `portIPHSOperatorMatrix`. -/
theorem portIPHSOperatorMatrix_def (J : Matrix (Fin n) (Fin n) ℝ)
    (γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portIPHSOperatorMatrix J γ g γPort S H τ x u =
      (γ x (grad H x) * iphsPoissonBracket J S H x) • Matrix.fromBlocks J 0 0 0 +
        (γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x) • interfacePortMatrix g := by
  rfl

/-- Irreversible interface entropy production rate
$\sigma_{\mathrm{port}}(x, u) = \gamma_{\mathrm{port}}(x, \nabla H(x), u)\,
\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}}}^2$. -/
noncomputable def portEntropyProduction (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x ^ 2

/-- Definitional expansion of `portEntropyProduction`. -/
theorem portEntropyProduction_def (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portEntropyProduction g γPort S H τ x u =
      γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x ^ 2 := by rfl

@[simp, grind =] theorem portEntropyProduction_apply (g : Matrix (Fin n) (Fin m) ℝ)
    (γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (S H : (Fin n → ℝ) → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portEntropyProduction g γPort S H τ x u =
      γPort x (grad H x) u * interfaceDrivingBracket g S H τ u x ^ 2 := by rfl

end IrreversiblePortMaps

/-- Bundled Irreversible Port-Hamiltonian structure on state space `Fin n → ℝ` with an irreversible
`m`-dimensional interface port map over an admissible control-input set `U : Set (Fin m → ℝ)`,
consisting of smooth Hamiltonian and entropy storage functions `H` and `S`, a constant
skew-symmetric internal structure matrix `J`, a strictly positive internal constitutive factor `γ`,
and an interface port specified by a constant matrix `g`, environment entropy vector `τ`, and
interface constitutive factor `γPort` strictly positive for inputs in `U`. Specializing
`U = Set.univ` yields `IrreversiblePortHamiltonian n m`. -/
@[ext]
structure IrreversiblePortHamiltonianOn (n m : ℕ) (U : Set (Fin m → ℝ)) where
  /-- Smooth Hamiltonian (total energy) storage function $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- Smooth entropy storage function $S : \mathbb{R}^n \to \mathbb{R}$. -/
  S : (Fin n → ℝ) → ℝ
  /-- Constant skew-symmetric internal structure matrix $J \in \mathbb{R}^{n \times n}$. -/
  J : Matrix (Fin n) (Fin n) ℝ
  /-- Internal constitutive multiplier $\gamma(x, p) \in \mathbb{R}$. -/
  γ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- Constant port coupling matrix $g \in \mathbb{R}^{n \times m}$. -/
  g : Matrix (Fin n) (Fin m) ℝ
  /-- Constant environment linear entropy vector $\tau \in \mathbb{R}^m$. -/
  τ : Fin m → ℝ
  /-- Interface constitutive multiplier $\gamma_{\mathrm{port}}(x, p, u) \in \mathbb{R}$. -/
  γPort : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- Smoothness ($C^\infty$) of the Hamiltonian storage function `H`. -/
  smooth_H : ContDiff ℝ (⊤ : ℕ∞) H
  /-- Smoothness ($C^\infty$) of the entropy storage function `S`. -/
  smooth_S : ContDiff ℝ (⊤ : ℕ∞) S
  /-- Skew-symmetry $J^\top = -J$ of the internal structure matrix `J`. -/
  skew_J : J.transpose = -J
  /-- Smoothness ($C^\infty$) of the composite internal factor
  $\hat{\gamma}(x) = \gamma(x, \nabla H(x))$. -/
  smooth_γ : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ γ x (grad H x))
  /-- Strict positivity $\gamma(x, \nabla H(x)) > 0$ at every state `x`. -/
  pos_γ : ∀ x, 0 < γ x (grad H x)
  /-- Strict positivity $\gamma_{\mathrm{port}}(x, \nabla H(x), u) > 0$ for all states `x` and
  admissible control inputs `u ∈ U`. -/
  pos_γPort : ∀ x, ∀ u ∈ U, 0 < γPort x (grad H x) u

/-- Bundled Irreversible Port-Hamiltonian structure with irreversible interface port map on
unrestricted control inputs `u : Fin m → ℝ` (`U = Set.univ`). -/
abbrev IrreversiblePortHamiltonian (n m : ℕ) : Type :=
  IrreversiblePortHamiltonianOn n m Set.univ

section PortIPHSMethods

variable {n m : ℕ} {U : Set (Fin m → ℝ)}

/-- Combined state-velocity drift vector field of an `IrreversiblePortHamiltonianOn` structure `P`
at state `x` and control input `u`. -/
noncomputable def IrreversiblePortHamiltonianOn.drift (P : IrreversiblePortHamiltonianOn n m U)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  portIPHSDrift P.J P.γ P.g P.γPort P.S P.H P.τ x u

/-- Definitional expansion of `IrreversiblePortHamiltonianOn.drift`. -/
theorem IrreversiblePortHamiltonianOn.drift_def (P : IrreversiblePortHamiltonianOn n m U)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = portIPHSDrift P.J P.γ P.g P.γPort P.S P.H P.τ x u := by rfl

@[simp, grind =] theorem IrreversiblePortHamiltonianOn.drift_apply
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    P.drift x u i =
      P.γ x (grad P.H x) * dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) *
          (P.J.mulVec (grad P.H x)) i +
        P.γPort x (grad P.H x) u * interfaceDrivingBracket P.g P.S P.H P.τ u x *
          (P.g.mulVec u) i := by rfl

/-- Conjugate port output vector $y$ of an `IrreversiblePortHamiltonianOn` structure `P` at state
`x` and control input `u`. -/
noncomputable def IrreversiblePortHamiltonianOn.output (P : IrreversiblePortHamiltonianOn n m U)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  irreversiblePortOutput P.g P.γPort P.S P.H P.τ x u

/-- Definitional expansion of `IrreversiblePortHamiltonianOn.output`. -/
theorem IrreversiblePortHamiltonianOn.output_def (P : IrreversiblePortHamiltonianOn n m U)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.output x u = irreversiblePortOutput P.g P.γPort P.S P.H P.τ x u := by rfl

@[simp, grind =] theorem IrreversiblePortHamiltonianOn.output_apply
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) (k : Fin m) :
    P.output x u k =
      P.γPort x (grad P.H x) u * interfaceDrivingBracket P.g P.S P.H P.τ u x *
        (P.g.transpose.mulVec (grad P.H x)) k := by rfl

/-- Extended $(n + m) \times (n + m)$ operator matrix of an `IrreversiblePortHamiltonianOn`
structure `P` at state `x` and control input `u`. -/
noncomputable def IrreversiblePortHamiltonianOn.operatorMatrix
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  portIPHSOperatorMatrix P.J P.γ P.g P.γPort P.S P.H P.τ x u

/-- Definitional expansion of `IrreversiblePortHamiltonianOn.operatorMatrix`. -/
theorem IrreversiblePortHamiltonianOn.operatorMatrix_def
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.operatorMatrix x u = portIPHSOperatorMatrix P.J P.γ P.g P.γPort P.S P.H P.τ x u := by rfl

/-- Internal entropy production rate $\sigma_{\mathrm{int}}(x)$ of an
`IrreversiblePortHamiltonianOn` structure `P` at state `x`. -/
noncomputable def IrreversiblePortHamiltonianOn.internalEntropyProd
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) : ℝ :=
  internalEntropyProduction P.J P.γ P.S P.H x

/-- Definitional expansion of `IrreversiblePortHamiltonianOn.internalEntropyProd`. -/
theorem IrreversiblePortHamiltonianOn.internalEntropyProd_def
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) :
    P.internalEntropyProd x = internalEntropyProduction P.J P.γ P.S P.H x := by rfl

@[simp, grind =] theorem IrreversiblePortHamiltonianOn.internalEntropyProd_apply
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) :
    P.internalEntropyProd x =
      P.γ x (grad P.H x) * dotProduct (grad P.S x) (P.J.mulVec (grad P.H x)) ^ 2 := by rfl

/-- Interface port entropy production rate $\sigma_{\mathrm{port}}(x, u)$ of an
`IrreversiblePortHamiltonianOn` structure `P` at state `x` and control input `u`. -/
noncomputable def IrreversiblePortHamiltonianOn.portEntropyProd
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  portEntropyProduction P.g P.γPort P.S P.H P.τ x u

/-- Definitional expansion of `IrreversiblePortHamiltonianOn.portEntropyProd`. -/
theorem IrreversiblePortHamiltonianOn.portEntropyProd_def
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.portEntropyProd x u = portEntropyProduction P.g P.γPort P.S P.H P.τ x u := by rfl

@[simp, grind =] theorem IrreversiblePortHamiltonianOn.portEntropyProd_apply
    (P : IrreversiblePortHamiltonianOn n m U) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.portEntropyProd x u =
      P.γPort x (grad P.H x) u * interfaceDrivingBracket P.g P.S P.H P.τ u x ^ 2 := by rfl

end PortIPHSMethods

end Papers.arxiv_2302_09026
