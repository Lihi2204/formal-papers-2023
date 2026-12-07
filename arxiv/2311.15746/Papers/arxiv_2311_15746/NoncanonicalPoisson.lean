module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

/-!
# Coordinate Partial Derivatives, Gradients, and Noncanonical Poisson Brackets

Compatibility re-export inside `Papers.arxiv_2311_15746.Dynamics` preserving the local coordinate
calculus and noncanonical Poisson bracket API backed by
`PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic`.

## Main declarations

- **Coordinate calculus**: `partialDeriv`, `partialDeriv_def`, `partialDeriv_apply`, `grad`,
  `grad_apply`, `fderiv_apply_eq_dotProduct_grad`, `partialDeriv_const`, `partialDeriv_coord_self`,
  `partialDeriv_coord_of_ne`, `partialDeriv_const_mul`, `partialDeriv_add`, `partialDeriv_sub`,
  `partialDeriv_mul`, `partialDeriv_finset_sum`, `partialDeriv_congr_eventuallyEq`,
  `partialDeriv_comp_vec`, `differentiableAt_partialDeriv`, `differentiable_partialDeriv`,
  `partialDeriv_comm`, `grad_const`, `grad_coord`, `grad_add`, `grad_const_smul`.
- **Noncanonical brackets & operator fields**: `noncanonicalBracket`, `noncanonicalBracket_apply`,
  `noncanonicalBracket_mul_left`, `noncanonicalBracket_mul_right`, `noncanonicalHamiltonianVec`,
  `noncanonicalHamiltonianVec_def`, `noncanonicalHamiltonianVec_apply`,
  `IsSkewSymmetricOperatorField`, `isSkewSymmetricOperatorField_iff`,
  `IsSkewSymmetricOperatorField.noncanonicalBracket_swap`,
  `IsSkewSymmetricOperatorField.noncanonicalBracket_self`, `jacobiator`, `jacobiator_apply`,
  `SatisfiesJacobiIdentity`, `IsPoissonOperatorField`.
-/

public section

namespace Papers.arxiv_2311_15746

open scoped Matrix Topology

namespace Dynamics

/-! ### Coordinate partial derivatives and gradients -/

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable abbrev partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  PaperLib.Dynamics.partialDeriv i f x

theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) :=
  PaperLib.Dynamics.partialDeriv_def i f

theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) :=
  PaperLib.Dynamics.partialDeriv_apply i f x

/-- The coordinate gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable abbrev grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  PaperLib.Dynamics.grad f x

theorem grad_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    grad f x i = partialDeriv i f x :=
  PaperLib.Dynamics.grad_apply f x i

theorem fderiv_apply_eq_dotProduct_grad {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (grad f x) v :=
  PaperLib.Dynamics.fderiv_apply_eq_dotProduct_grad f x v

theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 :=
  PaperLib.Dynamics.partialDeriv_const i c x

theorem partialDeriv_coord_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y i) x = 1 :=
  PaperLib.Dynamics.partialDeriv_coord_self i x

theorem partialDeriv_coord_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ y j) x = 0 :=
  PaperLib.Dynamics.partialDeriv_coord_of_ne hij x

theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x :=
  PaperLib.Dynamics.partialDeriv_const_mul i c f x

theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x :=
  PaperLib.Dynamics.partialDeriv_add i hf hg

theorem partialDeriv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x :=
  PaperLib.Dynamics.partialDeriv_sub i hf hg

theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x :=
  PaperLib.Dynamics.partialDeriv_mul i hf hg

theorem partialDeriv_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ r ∈ s, DifferentiableAt ℝ (f r) x) :
    partialDeriv i (fun y ↦ ∑ r ∈ s, f r y) x = ∑ r ∈ s, partialDeriv i (f r) x :=
  PaperLib.Dynamics.partialDeriv_finset_sum s i hf

theorem partialDeriv_congr_eventuallyEq {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x :=
  PaperLib.Dynamics.partialDeriv_congr_eventuallyEq i h

theorem partialDeriv_comp_vec {m n : ℕ} {g : (Fin m → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    partialDeriv i (g ∘ φ) x =
      ∑ j : Fin m, partialDeriv j g (φ x) * partialDeriv i (fun y ↦ φ y j) x :=
  PaperLib.Dynamics.partialDeriv_comp_vec hg hφ i

theorem differentiableAt_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (partialDeriv i f) x :=
  PaperLib.Dynamics.differentiableAt_partialDeriv hf i

theorem differentiable_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Differentiable ℝ (partialDeriv i f) :=
  PaperLib.Dynamics.differentiable_partialDeriv hf i

theorem partialDeriv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x :=
  PaperLib.Dynamics.partialDeriv_comm hf i j

theorem grad_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    grad (fun _ ↦ c) x = 0 :=
  PaperLib.Dynamics.grad_const c x

theorem grad_coord {n : ℕ} (a : Fin n) (x : Fin n → ℝ) :
    grad (fun y ↦ y a) x = Pi.single a 1 :=
  PaperLib.Dynamics.grad_coord a x

theorem grad_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y ↦ f y + g y) x = grad f x + grad g x :=
  PaperLib.Dynamics.grad_add hf hg

theorem grad_const_smul {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    grad (fun y ↦ c * f y) x = c • grad f x :=
  PaperLib.Dynamics.grad_const_smul c f x

/-! ### Noncanonical Poisson brackets and operator fields -/

/-- Noncanonical bracket `{F, H}_J(x) = ∇F(x) · (J(x) ∇H(x))`. -/
noncomputable abbrev noncanonicalBracket {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  PaperLib.Dynamics.noncanonicalBracket J F H x

theorem noncanonicalBracket_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F H x = dotProduct (grad F x) ((J x).mulVec (grad H x)) :=
  PaperLib.Dynamics.noncanonicalBracket_apply J F H x

theorem noncanonicalBracket_mul_left {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {F₁ F₂ H : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x) :
    noncanonicalBracket J (fun z ↦ F₁ z * F₂ z) H x =
      noncanonicalBracket J F₁ H x * F₂ x + F₁ x * noncanonicalBracket J F₂ H x :=
  PaperLib.Dynamics.noncanonicalBracket_mul_left J hF₁ hF₂

theorem noncanonicalBracket_mul_right {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {F H₁ H₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hH₁ : DifferentiableAt ℝ H₁ x) (hH₂ : DifferentiableAt ℝ H₂ x) :
    noncanonicalBracket J F (fun z ↦ H₁ z * H₂ z) x =
      noncanonicalBracket J F H₁ x * H₂ x + H₁ x * noncanonicalBracket J F H₂ x :=
  PaperLib.Dynamics.noncanonicalBracket_mul_right J hH₁ hH₂

/-- Noncanonical Hamiltonian vector field `X_H(x) = J(x) ∇H(x)`. -/
noncomputable abbrev noncanonicalHamiltonianVec {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  PaperLib.Dynamics.noncanonicalHamiltonianVec J H x

theorem noncanonicalHamiltonianVec_def {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalHamiltonianVec J H x = (J x).mulVec (grad H x) :=
  PaperLib.Dynamics.noncanonicalHamiltonianVec_def J H x

theorem noncanonicalHamiltonianVec_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    noncanonicalHamiltonianVec J H x i = (J x).mulVec (grad H x) i :=
  PaperLib.Dynamics.noncanonicalHamiltonianVec_apply J H x i

/-- Skew-symmetry of a matrix operator field `J`. -/
abbrev IsSkewSymmetricOperatorField {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PaperLib.Dynamics.IsSkewSymmetricOperatorField J

theorem isSkewSymmetricOperatorField_iff {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmetricOperatorField J ↔ ∀ x, (J x)ᵀ = -J x :=
  PaperLib.Dynamics.isSkewSymmetricOperatorField_iff J

theorem IsSkewSymmetricOperatorField.noncanonicalBracket_swap {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (F H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F H x = -noncanonicalBracket J H F x :=
  PaperLib.Dynamics.IsSkewSymmetricOperatorField.noncanonicalBracket_swap hJ F H x

theorem IsSkewSymmetricOperatorField.noncanonicalBracket_self {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    noncanonicalBracket J F F x = 0 :=
  PaperLib.Dynamics.IsSkewSymmetricOperatorField.noncanonicalBracket_self hJ F x

/-- The Jacobiator `{F, {G, H}} + {G, {H, F}} + {H, {F, G}}`. -/
noncomputable abbrev jacobiator {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  PaperLib.Dynamics.jacobiator J F G H x

theorem jacobiator_apply {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jacobiator J F G H x =
      noncanonicalBracket J F (noncanonicalBracket J G H) x +
        noncanonicalBracket J G (noncanonicalBracket J H F) x +
        noncanonicalBracket J H (noncanonicalBracket J F G) x :=
  PaperLib.Dynamics.jacobiator_apply J F G H x

/-- An operator field satisfies the Jacobi identity if its Jacobiator vanishes on `C²` functions. -/
abbrev SatisfiesJacobiIdentity {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PaperLib.Dynamics.SatisfiesJacobiIdentity J

/-- A Poisson operator field is skew-symmetric and satisfies the Jacobi identity. -/
abbrev IsPoissonOperatorField {n : ℕ}
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PaperLib.Dynamics.IsPoissonOperatorField J

end Dynamics

end Papers.arxiv_2311_15746
