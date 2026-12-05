module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate Partial Derivatives, Gradients, and Noncanonical Poisson Brackets

Local module restoring the coordinate calculus and noncanonical Poisson bracket primitives on
`Fin n → ℝ` previously provided by `PaperLib.Dynamics.NoncanonicalPoisson.Basic`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Dynamics

/-! ### Coordinate partial derivatives and gradients -/

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := rfl

theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := rfl

/-- The coordinate gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ partialDeriv i f x

theorem grad_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    grad f x i = partialDeriv i f x := rfl

theorem fderiv_apply_eq_dotProduct_grad {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, grad_apply, partialDeriv_apply, mul_comm]

theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

theorem partialDeriv_coord_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y i) x = 1 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply i x).fderiv]
  simp

theorem partialDeriv_coord_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = 0 := by
  rw [partialDeriv_apply, (hasFDerivAt_apply j x).fderiv]
  simp [Pi.single_eq_of_ne hij.symm]

theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  by_cases hc : c = 0
  · subst hc; simp [partialDeriv_apply]
  · by_cases hf : DifferentiableAt ℝ f x
    · rw [partialDeriv_apply, partialDeriv_apply, fderiv_const_mul hf]
      simp
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro h
        have h' : DifferentiableAt ℝ (fun y ↦ c⁻¹ * (c * f y)) x := h.const_mul c⁻¹
        have heq : (fun y ↦ c⁻¹ * (c * f y)) = f := funext fun y ↦ inv_mul_cancel_left₀ hc (f y)
        exact hf (heq ▸ h')
      rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hcf,
        fderiv_zero_of_not_differentiableAt hf]
      simp

theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_add hf hg]
  rfl

theorem partialDeriv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_sub hf hg]
  rfl

theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ r ∈ s, DifferentiableAt ℝ (f r) x) :
    partialDeriv i (fun y ↦ ∑ r ∈ s, f r y) x = ∑ r ∈ s, partialDeriv i (f r) x := by
  rw [partialDeriv_apply, fderiv_fun_sum hf]
  simp [partialDeriv_apply]

theorem partialDeriv_congr_eventuallyEq {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by
  rw [partialDeriv_apply, partialDeriv_apply, h.fderiv_eq]

theorem partialDeriv_comp_vec {m n : ℕ} {g : (Fin m → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    partialDeriv i (g ∘ φ) x =
      ∑ j : Fin m, partialDeriv j g (φ x) * partialDeriv i (fun y ↦ φ y j) x := by
  rw [partialDeriv_apply, fderiv_comp x hg hφ, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_dotProduct_grad, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [grad_apply]
  congr 1
  have hproj := (hasFDerivAt_apply (𝕜 := ℝ) j (φ x)).comp x hφ.hasFDerivAt
  rw [partialDeriv_apply]
  change fderiv ℝ φ x (Pi.single i 1) j = fderiv ℝ ((fun v : Fin m → ℝ ↦ v j) ∘ φ) x (Pi.single i 1)
  rw [hproj.fderiv]
  rfl

theorem differentiableAt_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [partialDeriv_def] using hfd.clm_apply (differentiableAt_const (Pi.single i (1 : ℝ)))

theorem differentiable_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Differentiable ℝ (partialDeriv i f) :=
  fun _ ↦ differentiableAt_partialDeriv hf.contDiffAt i

theorem partialDeriv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin n,
      partialDeriv a (partialDeriv b f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hclm := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)
    rw [partialDeriv_apply, partialDeriv_def, hclm.fderiv]
    simp
  rw [hstep i j, hstep j i]
  exact hf.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

theorem grad_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    grad (fun _ ↦ c) x = 0 := by
  ext i; simp [grad_apply, partialDeriv_const]

theorem grad_coord {n : ℕ} (a : Fin n) (x : Fin n → ℝ) :
    grad (fun y ↦ y a) x = Pi.single a 1 := by
  ext i
  rw [grad_apply]
  by_cases h : i = a
  · subst h; simp [partialDeriv_coord_self]
  · simp [partialDeriv_coord_of_ne h, Pi.single_eq_of_ne h]

theorem grad_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y + g y) x = grad f x + grad g x := by
  ext i; simp [grad_apply, partialDeriv_add i hf hg]

theorem grad_const_smul {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    grad (fun y ↦ c * f y) x = c • grad f x := by
  ext i; simp [grad_apply, partialDeriv_const_mul]

/-! ### Noncanonical Poisson brackets and operator fields -/

/-- Noncanonical bracket `{F, H}_J(x) = ∇F(x) · (J(x) ∇H(x))`. -/
noncomputable def noncanonicalBracket {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (grad F x) ((J x).mulVec (grad H x))

theorem noncanonicalBracket_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F H x = dotProduct (grad F x) ((J x).mulVec (grad H x)) := rfl

theorem noncanonicalBracket_mul_left {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {F₁ F₂ H : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x) :
    noncanonicalBracket J (fun z ↦ F₁ z * F₂ z) H x =
      noncanonicalBracket J F₁ H x * F₂ x + F₁ x * noncanonicalBracket J F₂ H x := by
  have hgrad : grad (fun z ↦ F₁ z * F₂ z) x = F₂ x • grad F₁ x + F₁ x • grad F₂ x := by
    ext i
    simp [grad_apply, partialDeriv_mul i hF₁ hF₂, mul_comm]
  rw [noncanonicalBracket_apply, hgrad, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← noncanonicalBracket_apply, ← noncanonicalBracket_apply]
  ring

theorem noncanonicalBracket_mul_right {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {F H₁ H₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hH₁ : DifferentiableAt ℝ H₁ x) (hH₂ : DifferentiableAt ℝ H₂ x) :
    noncanonicalBracket J F (fun z ↦ H₁ z * H₂ z) x =
      noncanonicalBracket J F H₁ x * H₂ x + H₁ x * noncanonicalBracket J F H₂ x := by
  have hgrad : grad (fun z ↦ H₁ z * H₂ z) x = H₂ x • grad H₁ x + H₁ x • grad H₂ x := by
    ext i
    simp [grad_apply, partialDeriv_mul i hH₁ hH₂, mul_comm]
  rw [noncanonicalBracket_apply, hgrad, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← noncanonicalBracket_apply, ← noncanonicalBracket_apply]
  ring

/-- Noncanonical Hamiltonian vector field `X_H(x) = J(x) ∇H(x)`. -/
noncomputable def noncanonicalHamiltonianVec {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (J x).mulVec (grad H x)

theorem noncanonicalHamiltonianVec_def {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalHamiltonianVec J H x = (J x).mulVec (grad H x) := rfl

theorem noncanonicalHamiltonianVec_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    noncanonicalHamiltonianVec J H x i = (J x).mulVec (grad H x) i := rfl

/-- Skew-symmetry of a matrix operator field `J`. -/
def IsSkewSymmetricOperatorField {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, (J x)ᵀ = -J x

theorem isSkewSymmetricOperatorField_iff {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmetricOperatorField J ↔ ∀ x, (J x)ᵀ = -J x := Iff.rfl

theorem IsSkewSymmetricOperatorField.noncanonicalBracket_swap {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F H x = -noncanonicalBracket J H F x := by
  rw [noncanonicalBracket_apply, noncanonicalBracket_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ x,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem IsSkewSymmetricOperatorField.noncanonicalBracket_self {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F F x = 0 := by
  have h := hJ.noncanonicalBracket_swap F F x
  have h2 : (2 : ℝ) * noncanonicalBracket J F F x = 0 := by
    rw [two_mul]
    conv_rhs => rw [← add_neg_cancel (noncanonicalBracket J F F x)]
    congr 1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The Jacobiator `{F, {G, H}} + {G, {H, F}} + {H, {F, G}}`. -/
noncomputable def jacobiator {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  noncanonicalBracket J F (noncanonicalBracket J G H) x +
    noncanonicalBracket J G (noncanonicalBracket J H F) x +
    noncanonicalBracket J H (noncanonicalBracket J F G) x

theorem jacobiator_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jacobiator J F G H x =
      noncanonicalBracket J F (noncanonicalBracket J G H) x +
        noncanonicalBracket J G (noncanonicalBracket J H F) x +
        noncanonicalBracket J H (noncanonicalBracket J F G) x := rfl

/-- An operator field satisfies the Jacobi identity if its Jacobiator vanishes on `C²` functions. -/
def SatisfiesJacobiIdentity {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ F G H : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 F → ContDiff ℝ 2 G → ContDiff ℝ 2 H →
    ∀ x, jacobiator J F G H x = 0

/-- A Poisson operator field is skew-symmetric and satisfies the Jacobi identity. -/
def IsPoissonOperatorField {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSkewSymmetricOperatorField J ∧ SatisfiesJacobiIdentity J

end Dynamics
