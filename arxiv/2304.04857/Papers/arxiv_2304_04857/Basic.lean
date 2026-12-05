module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# Lie-Poisson Structures, LKSK Bracket, and Adjoint Matrices

This module formalizes the Poisson-geometric foundations of Section 1 of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

We reuse `Dynamics.partialDeriv` and `Dynamics.noncanonicalBracket` from
`PaperLib.Dynamics.NoncanonicalPoisson.Basic` as canonical coordinate calculus and Poisson
bracket carriers on $\mathbb{R}^d$ (`Fin d → ℝ`), and define linear Lie-Poisson structures
$\Theta^{ab}(x) = f^{ab}_c x^c$, the Lie-Kirillov-Souriau-Kostant (LKSK) coordinate bracket,
the Jacobi identity showing `liePoissonBivector sc` is a `Dynamics.IsPoissonOperatorField`, and
the adjoint matrix $\hat{A}^s_l = -\mathrm{i} f^{is}_l A_i$.

## Main declarations

* `Papers.«arxiv-2304.04857».LieStructureConstants`: Structure constants $f^{ab}_c$ on
  $\mathbb{R}^d$ satisfying skew-symmetry and the Jacobi identity (Eq. (1.11)).
* `Papers.«arxiv-2304.04857».liePoissonBivector`: Linear Lie-Poisson bivector
  $\Theta^{ab}(x) = f^{ab}_c x^c$ (Eq. (1.10)).
* `Papers.«arxiv-2304.04857».liePoissonBracket`,
  `Papers.«arxiv-2304.04857».liePoissonBracket_jacobi`, and
  `Papers.«arxiv-2304.04857».isPoissonOperatorField_liePoissonBivector`: The Lie-Poisson
  bracket on $\mathbb{R}^d \simeq \mathfrak{g}^*$ via `Dynamics.noncanonicalBracket`, with
  proof of the Jacobi identity and `Dynamics.IsPoissonOperatorField`.
* `Papers.«arxiv-2304.04857».lksk_coordinate_pairing`: The LKSK pairing identity
  $\langle \{\ell^i, \ell^j\}, X_k \rangle = f^{ij}_k$.
* `Papers.«arxiv-2304.04857».hatAMatrix` and `Papers.«arxiv-2304.04857».adjMatrix`: The matrix
  $\hat{A}^s_l = -\mathrm{i} f^{is}_l A_i$ and its real counterpart
  $(\mathrm{i}\hat{A})^s_l = f^{is}_l A_i$ (Eq. (1.14)).

## Source correspondence

* Section 1, unlabelled LKSK equation (line 156): `lksk_coordinate_bracket`,
  `lksk_coordinate_pairing`
* Section 1, Eq. (1.7) (line 168): `Dynamics.noncanonicalBracket`,
  `noncanonicalBracket_eq_sum`
* Section 1, Eq. (1.10) (line 194): `liePoissonBivector`,
  `oneForm_bracket_eq_structureConstants`, `isPoissonOperatorField_liePoissonBivector`
* Section 1, Eq. (1.11) (line 198): `LieStructureConstants.jacobi`,
  `liePoissonBracket_jacobi`
* Section 1, Eq. (1.14) (line 237): `hatAMatrix`, `adjMatrix`
-/

public section

namespace Papers.arxiv_2304_04857

namespace Dynamics

open scoped BigOperators Matrix

section PartialDeriv

variable {d : ℕ}

/-- Coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ on `Fin d → ℝ`. -/
noncomputable def partialDeriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

lemma partialDeriv_apply (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
  rw [partialDeriv]

@[simp]
lemma partialDeriv_const (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv]

lemma partialDeriv_coord_self (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y : Fin d → ℝ ↦ y i) x = 1 := by
  have h : (fun y : Fin d → ℝ ↦ y i) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) := rfl
  rw [partialDeriv, h, ContinuousLinearMap.fderiv]
  simp

lemma partialDeriv_coord_of_ne {i j : Fin d} (h : i ≠ j) (x : Fin d → ℝ) :
    partialDeriv i (fun y : Fin d → ℝ ↦ y j) x = 0 := by
  have hproj : (fun y : Fin d → ℝ ↦ y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) := rfl
  rw [partialDeriv, hproj, ContinuousLinearMap.fderiv]
  simp [Pi.single_eq_of_ne h.symm]

lemma partialDeriv_const_mul (i : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  simp only [partialDeriv]
  have h : (fun y ↦ c * f y) = c • f := rfl
  rw [h, fderiv_const_smul_field]
  simp

lemma partialDeriv_neg (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv]
  rw [fderiv_fun_neg]
  simp

lemma partialDeriv_add (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv]
  rw [fderiv_fun_add hf hg]
  simp

lemma partialDeriv_sub (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv]
  rw [fderiv_fun_sub hf hg]
  simp

lemma partialDeriv_mul (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_div (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / (g x) ^ 2 := by
  have hfn : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  have hinv : partialDeriv i (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ * partialDeriv i g x := by
    have h := (HasFDerivAt.comp x (hasDerivAt_inv hg0).hasFDerivAt hg.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ (g y)⁻¹) x = _ at h
    simp only [partialDeriv, h, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [hfn, partialDeriv_mul i hf (hg.fun_inv hg0), hinv]
  field_simp [hg0]
  ring

lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι) (i : Fin d)
    {f : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv]
  rw [fderiv_fun_sum hf]
  simp

lemma partialDeriv_comp_real {g : ℝ → ℝ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (g ∘ f) x = deriv g (f x) * partialDeriv i f x := by
  simp only [partialDeriv]
  have h := (hg.hasDerivAt.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [h]
  simp [mul_comm]

lemma partialDeriv_comp_vec {d₁ d₂ : ℕ} {g : (Fin d₂ → ℝ) → ℝ}
    {φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} {x : Fin d₁ → ℝ}
    (hg : DifferentiableAt ℝ g (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin d₁) :
    partialDeriv i (g ∘ φ) x =
      ∑ s : Fin d₂, partialDeriv s g (φ x) * partialDeriv i (fun y ↦ φ y s) x := by
  simp only [partialDeriv]
  rw [fderiv_comp x hg hφ, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
      ∑ s : Fin d₂, (fderiv ℝ φ x (Pi.single i (1 : ℝ)) s) • Pi.single s (1 : ℝ) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hproj : (fun y ↦ φ y s) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₂ ↦ ℝ) s) ∘ φ := rfl
  rw [hproj, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hφ,
    ContinuousLinearMap.fderiv]
  rfl

lemma partialDeriv_congr_eventuallyEq (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (h : f =ᶠ[nhds x] g) : partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv]
  rw [h.fderiv_eq]

lemma differentiableAt_partialDeriv {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin d) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).differentiableAt.comp x hfd

lemma partialDeriv_comm {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  have hclm (k : Fin d) :
      fderiv ℝ (partialDeriv k f) x =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := by
    have hcomp : partialDeriv k f =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))) ∘ (fderiv ℝ f) := rfl
    rw [hcomp, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hfd,
      ContinuousLinearMap.fderiv]
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  simp only [partialDeriv, hclm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

end PartialDeriv

section NoncanonicalBracket

variable {d : ℕ}

/-- Coordinate gradient vector $\nabla f(x) = (\partial_i f(x))_i$ on `Fin d → ℝ`. -/
noncomputable def grad (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ partialDeriv i f x

lemma grad_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    grad f x i = partialDeriv i f x := by
  rw [grad]

/-- Noncanonical bracket $\{f, g\}_\Theta(x) = \nabla f(x)^T \Theta(x) \nabla g(x)$. -/
noncomputable def noncanonicalBracket (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  grad f x ⬝ᵥ (Θ x).mulVec (grad g x)

lemma noncanonicalBracket_apply (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    noncanonicalBracket Θ f g x = grad f x ⬝ᵥ (Θ x).mulVec (grad g x) := by
  rw [noncanonicalBracket]

lemma noncanonicalBracket_mul_left (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {f₁ f₂ g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    noncanonicalBracket Θ (fun y ↦ f₁ y * f₂ y) g x =
      noncanonicalBracket Θ f₁ g x * f₂ x + f₁ x * noncanonicalBracket Θ f₂ g x := by
  simp only [noncanonicalBracket, dotProduct, grad, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialDeriv_mul a hf₁ hf₂]
  simp only [add_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

lemma noncanonicalBracket_mul_right (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {f g₁ g₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    noncanonicalBracket Θ f (fun y ↦ g₁ y * g₂ y) x =
      noncanonicalBracket Θ f g₁ x * g₂ x + g₁ x * noncanonicalBracket Θ f g₂ x := by
  simp only [noncanonicalBracket, dotProduct, grad, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [partialDeriv_mul b hg₁ hg₂]
  ring

/-- A matrix field $\Theta$ is skew-symmetric if $\Theta(x)^T = -\Theta(x)$ for all $x$. -/
def IsSkewSymmetricOperatorField (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ x : Fin d → ℝ, (Θ x).transpose = -Θ x

lemma IsSkewSymmetricOperatorField.noncanonicalBracket_swap
    {Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hΘ : IsSkewSymmetricOperatorField Θ)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    noncanonicalBracket Θ f g x = -noncanonicalBracket Θ g f x := by
  simp only [noncanonicalBracket, dotProduct, Matrix.mulVec, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hskew : Θ x a b = -Θ x b a := by
    have h := congrFun (congrFun (hΘ x) b) a
    simpa [Matrix.transpose_apply] using h
  rw [hskew]
  ring

lemma IsSkewSymmetricOperatorField.noncanonicalBracket_self
    {Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hΘ : IsSkewSymmetricOperatorField Θ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    noncanonicalBracket Θ f f x = 0 := by
  have h := hΘ.noncanonicalBracket_swap f f x
  linarith

/-- Jacobiator of the noncanonical bracket associated with $\Theta$. -/
noncomputable def jacobiator (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  noncanonicalBracket Θ f (noncanonicalBracket Θ g h) x +
    noncanonicalBracket Θ g (noncanonicalBracket Θ h f) x +
    noncanonicalBracket Θ h (noncanonicalBracket Θ f g) x

lemma jacobiator_apply (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jacobiator Θ f g h x =
      noncanonicalBracket Θ f (noncanonicalBracket Θ g h) x +
        noncanonicalBracket Θ g (noncanonicalBracket Θ h f) x +
        noncanonicalBracket Θ h (noncanonicalBracket Θ f g) x := by
  rw [jacobiator]

/-- A matrix field $\Theta$ is a Poisson operator field if it is skew-symmetric and its
noncanonical bracket satisfies the Jacobi identity on $C^2$ observables. -/
def IsPoissonOperatorField (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsSkewSymmetricOperatorField Θ ∧
    ∀ f g h : (Fin d → ℝ) → ℝ,
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ x, jacobiator Θ f g h x = 0

end NoncanonicalBracket

end Dynamics

open Dynamics (partialDeriv noncanonicalBracket)
open scoped BigOperators Matrix

section CoordinateHelpers

variable {d : ℕ}

lemma partialDeriv_coord (a b : Fin d) (x : Fin d → ℝ) :
    partialDeriv a (fun y : Fin d → ℝ ↦ y b) x = if b = a then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Dynamics.partialDeriv_coord_self b x
  · exact Dynamics.partialDeriv_coord_of_ne (Ne.symm h) x

lemma partialDeriv_mul_const (a : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv a (fun y ↦ f y * c) x = partialDeriv a f x * c := by
  have h : (fun y ↦ f y * c) = fun y ↦ c * f y := by ext y; ring
  rw [h, Dynamics.partialDeriv_const_mul, mul_comm]

lemma differentiableAt_coord (c : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ y c) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).differentiableAt

lemma partialDeriv_linear_coord (c : Fin d) (m : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (fun y : Fin d → ℝ ↦ m * y c) x = if i = c then m else 0 := by
  rw [Dynamics.partialDeriv_const_mul, partialDeriv_coord]
  by_cases h : i = c
  · subst h; simp
  · have h' : c ≠ i := Ne.symm h
    simp [h, h']

lemma noncanonicalBracket_eq_sum (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    noncanonicalBracket Θ f g x =
      ∑ a : Fin d, ∑ b : Fin d, Θ x a b * partialDeriv a f x * partialDeriv b g x := by
  rw [Dynamics.noncanonicalBracket_apply, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Dynamics.grad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Dynamics.grad_apply]
  ring

lemma noncanonicalBracket_comp_right {d₁ d₂ : ℕ}
    (Θ : (Fin d₁ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ)
    (f : (Fin d₁ → ℝ) → ℝ) (Φ : (Fin d₂ → ℝ) → ℝ) (g : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (x : Fin d₁ → ℝ) (hΦ : DifferentiableAt ℝ Φ (g x))
    (hg : ∀ s : Fin d₂, DifferentiableAt ℝ (fun y ↦ g y s) x) :
    noncanonicalBracket Θ f (fun y ↦ Φ (g y)) x =
      ∑ s : Fin d₂, partialDeriv s Φ (g x) * noncanonicalBracket Θ f (fun y ↦ g y s) x := by
  simp_rw [noncanonicalBracket_eq_sum]
  have hcomp :
      ∀ b : Fin d₁,
        partialDeriv b (fun y ↦ Φ (g y)) x =
          ∑ s : Fin d₂, partialDeriv s Φ (g x) * partialDeriv b (fun y ↦ g y s) x := fun b ↦
    Dynamics.partialDeriv_comp_vec hΦ (differentiableAt_pi.mpr hg) b
  simp_rw [hcomp, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ by ring

end CoordinateHelpers

section LiePoissonStructure

variable {d : ℕ}

/-- Structure constants $f^{ab}_c$ of a $d$-dimensional real Lie algebra $\mathfrak{g}$, written
as `f a b c` for $f^{ab}_c$, satisfying skew-symmetry $f^{ab}_c = -f^{ba}_c$ and the Jacobi
identity $f^{kl}_i f^{ja}_l + f^{jl}_i f^{ak}_l + f^{al}_i f^{kj}_l = 0$ (Eq. (1.11)). -/
@[ext]
structure LieStructureConstants (d : ℕ) where
  /-- The structure constant tensor $f^{ab}_c$, indexed as `f a b c`. -/
  f : Fin d → Fin d → Fin d → ℝ
  /-- Skew-symmetry in the upper indices: $f^{ab}_c = -f^{ba}_c$. -/
  skew : ∀ a b c : Fin d, f a b c = -f b a c
  /-- The Jacobi identity (Eq. (1.11)):
  $\sum_l (f^{kl}_i f^{ja}_l + f^{jl}_i f^{ak}_l + f^{al}_i f^{kj}_l) = 0$. -/
  jacobi : ∀ j k a i : Fin d,
    ∑ l : Fin d, (f k l i * f j a l + f j l i * f a k l + f a l i * f k j l) = 0

namespace LieStructureConstants

@[simp]
lemma f_self (sc : LieStructureConstants d) (a c : Fin d) : sc.f a a c = 0 := by
  have h := sc.skew a a c
  linarith

/-- The trivial (abelian) Lie structure constants $f^{ab}_c = 0$, corresponding to the commutative
limit $\Theta \to 0$. -/
def zero (d : ℕ) : LieStructureConstants d where
  f _ _ _ := (0 : ℝ)
  skew _ _ _ := by ring
  jacobi _ _ _ _ := by simp

@[simp]
lemma zero_f (a b c : Fin d) : (zero d).f a b c = 0 := by
  rw [zero]

/-- Rescaling Lie structure constants by a real deformation parameter $\lambda$
($f^{ab}_c = \lambda \hat{f}^{ab}_c$, line 478). -/
def smul (lam : ℝ) (sc : LieStructureConstants d) : LieStructureConstants d where
  f a b c := lam * sc.f a b c
  skew a b c := by
    rw [sc.skew a b c]
    ring
  jacobi j k a i := by
    have h :
        ∑ l : Fin d,
          ((lam * sc.f k l i) * (lam * sc.f j a l) +
            (lam * sc.f j l i) * (lam * sc.f a k l) +
            (lam * sc.f a l i) * (lam * sc.f k j l)) =
        lam ^ 2 * ∑ l : Fin d,
          (sc.f k l i * sc.f j a l + sc.f j l i * sc.f a k l + sc.f a l i * sc.f k j l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h, sc.jacobi j k a i, mul_zero]

@[simp]
lemma smul_f (lam : ℝ) (sc : LieStructureConstants d) (a b c : Fin d) :
    (sc.smul lam).f a b c = lam * sc.f a b c := by
  rw [smul]

@[simp]
lemma zero_smul_eq (sc : LieStructureConstants d) : sc.smul 0 = zero d := by
  ext a b c
  simp

end LieStructureConstants

/-- The linear Poisson bivector of Lie-algebraic type $\Theta^{ab}(x) = f^{ab}_c x^c$
(Eq. (1.10)). -/
def liePoissonBivector (sc : LieStructureConstants d) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ∑ c : Fin d, sc.f a b c * x c

lemma liePoissonBivector_def (sc : LieStructureConstants d) (x : Fin d → ℝ) :
    liePoissonBivector sc x = Matrix.of fun a b ↦ ∑ c : Fin d, sc.f a b c * x c := by
  rw [liePoissonBivector]

@[simp]
lemma liePoissonBivector_apply (sc : LieStructureConstants d) (x : Fin d → ℝ) (a b : Fin d) :
    liePoissonBivector sc x a b = ∑ c : Fin d, sc.f a b c * x c := by
  rw [liePoissonBivector, Matrix.of_apply]

theorem liePoissonBivector_skew (sc : LieStructureConstants d) (x : Fin d → ℝ) (a b : Fin d) :
    liePoissonBivector sc x a b = -liePoissonBivector sc x b a := by
  simp only [liePoissonBivector_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sc.skew a b c]
  ring

theorem liePoissonBivector_transpose (sc : LieStructureConstants d) (x : Fin d → ℝ) :
    (liePoissonBivector sc x).transpose = -liePoissonBivector sc x := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, liePoissonBivector_skew sc x b a]

@[simp]
lemma liePoissonBivector_zero (x : Fin d → ℝ) :
    liePoissonBivector (LieStructureConstants.zero d) x = 0 := by
  ext a b
  simp

lemma differentiableAt_liePoissonBivector (sc : LieStructureConstants d)
    (a b : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y ↦ liePoissonBivector sc y a b) x := by
  simp only [liePoissonBivector_apply]
  refine DifferentiableAt.fun_sum fun c _ ↦ ?_
  exact (differentiableAt_const (sc.f a b c)).fun_mul (differentiableAt_coord c x)

/-- The partial derivative $\partial_k \Theta^{ij}(x) = f^{ij}_k$ of the Lie-Poisson bivector
$\Theta^{ij}(x) = f^{ij}_c x^c$ (Eq. (1.10), line 194). -/
theorem oneForm_bracket_eq_structureConstants (sc : LieStructureConstants d)
    (i j k : Fin d) (x : Fin d → ℝ) :
    partialDeriv k (fun y ↦ liePoissonBivector sc y i j) x = sc.f i j k := by
  simp only [liePoissonBivector_apply]
  rw [Dynamics.partialDeriv_finset_sum Finset.univ k]
  · simp_rw [Dynamics.partialDeriv_const_mul, partialDeriv_coord]
    simp
  · intro c _
    exact (differentiableAt_const (sc.f i j c)).fun_mul (differentiableAt_coord c x)

/-- The Lie-Poisson bracket $\{f, g\}(x) = f^{ab}_c x^c \partial_a f(x) \partial_b g(x)$ on
$\mathbb{R}^d \simeq \mathfrak{g}^*$ (Eqs. (1.7) and (1.10)). -/
noncomputable def liePoissonBracket (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  noncanonicalBracket (liePoissonBivector sc) f g x

lemma liePoissonBracket_def (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f g x = noncanonicalBracket (liePoissonBivector sc) f g x := by
  rw [liePoissonBracket]

lemma liePoissonBracket_apply (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f g x =
      ∑ a : Fin d, ∑ b : Fin d,
        (∑ c : Fin d, sc.f a b c * x c) * partialDeriv a f x * partialDeriv b g x := by
  rw [liePoissonBracket_def, noncanonicalBracket_eq_sum]
  simp only [liePoissonBivector_apply]

theorem liePoissonBracket_skew (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f g x = -liePoissonBracket sc g f x := by
  rw [liePoissonBracket_def, liePoissonBracket_def]
  exact Dynamics.IsSkewSymmetricOperatorField.noncanonicalBracket_swap
    (liePoissonBivector_transpose sc) f g x

@[simp]
theorem liePoissonBracket_self (sc : LieStructureConstants d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f f x = 0 := by
  rw [liePoissonBracket_def]
  exact Dynamics.IsSkewSymmetricOperatorField.noncanonicalBracket_self
    (liePoissonBivector_transpose sc) f x

@[simp]
lemma liePoissonBracket_const_left (sc : LieStructureConstants d)
    (c : ℝ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc (fun _ ↦ c) g x = 0 := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_const, mul_zero, zero_mul,
    Finset.sum_const_zero]

@[simp]
lemma liePoissonBracket_const_right (sc : LieStructureConstants d)
    (f : (Fin d → ℝ) → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f (fun _ ↦ c) x = 0 := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_const, mul_zero,
    Finset.sum_const_zero]

lemma liePoissonBracket_neg_left (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc (fun y ↦ -f y) g x = -liePoissonBracket sc f g x := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

lemma liePoissonBracket_neg_right (sc : LieStructureConstants d)
    (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket sc f (fun y ↦ -g y) x = -liePoissonBracket sc f g x := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

lemma liePoissonBracket_add_left (sc : LieStructureConstants d)
    {f₁ f₂ : (Fin d → ℝ) → ℝ} (g : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    liePoissonBracket sc (fun y ↦ f₁ y + f₂ y) g x =
      liePoissonBracket sc f₁ g x + liePoissonBracket sc f₂ g x := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_add _ hf₁ hf₂]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

lemma liePoissonBracket_add_right (sc : LieStructureConstants d)
    (f : (Fin d → ℝ) → ℝ) {g₁ g₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    liePoissonBracket sc f (fun y ↦ g₁ y + g₂ y) x =
      liePoissonBracket sc f g₁ x + liePoissonBracket sc f g₂ x := by
  simp_rw [liePoissonBracket_apply, Dynamics.partialDeriv_add _ hg₁ hg₂]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

lemma liePoissonBracket_mul_left (sc : LieStructureConstants d)
    {f₁ f₂ : (Fin d → ℝ) → ℝ} (g : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    liePoissonBracket sc (fun y ↦ f₁ y * f₂ y) g x =
      liePoissonBracket sc f₁ g x * f₂ x + f₁ x * liePoissonBracket sc f₂ g x := by
  simp_rw [liePoissonBracket_def]
  exact Dynamics.noncanonicalBracket_mul_left (liePoissonBivector sc) hf₁ hf₂

lemma liePoissonBracket_mul_right (sc : LieStructureConstants d)
    (f : (Fin d → ℝ) → ℝ) {g₁ g₂ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    liePoissonBracket sc f (fun y ↦ g₁ y * g₂ y) x =
      liePoissonBracket sc f g₁ x * g₂ x + g₁ x * liePoissonBracket sc f g₂ x := by
  simp_rw [liePoissonBracket_def]
  exact Dynamics.noncanonicalBracket_mul_right (liePoissonBivector sc) hg₁ hg₂

lemma liePoissonBracket_comp_right {d₁ d₂ : ℕ} (sc : LieStructureConstants d₁)
    (f : (Fin d₁ → ℝ) → ℝ) (Φ : (Fin d₂ → ℝ) → ℝ) (g : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (x : Fin d₁ → ℝ) (hΦ : DifferentiableAt ℝ Φ (g x))
    (hg : ∀ s : Fin d₂, DifferentiableAt ℝ (fun y ↦ g y s) x) :
    liePoissonBracket sc f (fun y ↦ Φ (g y)) x =
      ∑ s : Fin d₂, partialDeriv s Φ (g x) * liePoissonBracket sc f (fun y ↦ g y s) x := by
  simp_rw [liePoissonBracket_def]
  exact noncanonicalBracket_comp_right (liePoissonBivector sc) f Φ g x hΦ hg

@[simp]
lemma liePoissonBracket_zero (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    liePoissonBracket (LieStructureConstants.zero d) f g x = 0 := by
  simp [liePoissonBracket_apply]

/-- The Lie-Kirillov-Souriau-Kostant (LKSK) bracket on coordinate functions $\ell^i(x) = x^i$:
$\{\ell^i, \ell^j\}(x) = f^{ij}_k x^k$ (Section 1, line 156). -/
@[simp]
theorem lksk_coordinate_bracket (sc : LieStructureConstants d)
    (i j : Fin d) (x : Fin d → ℝ) :
    liePoissonBracket sc (fun y ↦ y i) (fun y ↦ y j) x = ∑ k : Fin d, sc.f i j k * x k := by
  simp_rw [liePoissonBracket_apply, partialDeriv_coord]
  simp

/-- The LKSK pairing identity $\langle \{\ell^i, \ell^j\}, X_k \rangle = f^{ij}_k$ (Section 1,
line 156), where the linear functional $\{\ell^i, \ell^j\}$ on $\mathfrak{g}^*$ is paired with the
basis vector $X_k$ of $\mathfrak{g}$ via directional differentiation along $e_k$. -/
theorem lksk_coordinate_pairing (sc : LieStructureConstants d)
    (i j k : Fin d) (x : Fin d → ℝ) :
    partialDeriv k (liePoissonBracket sc (fun y ↦ y i) (fun y ↦ y j)) x = sc.f i j k := by
  have hfun :
      liePoissonBracket sc (fun y ↦ y i) (fun y ↦ y j) =
        fun y ↦ liePoissonBivector sc y i j := by
    ext y
    exact lksk_coordinate_bracket sc i j y
  rw [hfun]
  exact oneForm_bracket_eq_structureConstants sc i j k x

lemma partialDeriv_liePoissonBracket (sc : LieStructureConstants d)
    {g h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (b : Fin d) :
    partialDeriv b (liePoissonBracket sc g h) x =
      (∑ i : Fin d, ∑ j : Fin d,
        sc.f i j b * partialDeriv i g x * partialDeriv j h x) +
      (∑ i : Fin d, ∑ j : Fin d,
        liePoissonBivector sc x i j *
          (partialDeriv b (partialDeriv i g) x * partialDeriv j h x +
            partialDeriv i g x * partialDeriv b (partialDeriv j h) x)) := by
  have hfn :
      liePoissonBracket sc g h =
        fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc y i j * (partialDeriv i g y * partialDeriv j h y) := by
    ext y
    rw [liePoissonBracket_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liePoissonBivector_apply]
    ring
  have hdg : ∀ i : Fin d, DifferentiableAt ℝ (partialDeriv i g) x :=
    fun i ↦ Dynamics.differentiableAt_partialDeriv hg i
  have hdh : ∀ j : Fin d, DifferentiableAt ℝ (partialDeriv j h) x :=
    fun j ↦ Dynamics.differentiableAt_partialDeriv hh j
  have hterm :
      ∀ i j : Fin d,
        DifferentiableAt ℝ
          (fun y ↦ liePoissonBivector sc y i j * (partialDeriv i g y * partialDeriv j h y)) x :=
    fun i j ↦
      (differentiableAt_liePoissonBivector sc i j x).fun_mul ((hdg i).fun_mul (hdh j))
  rw [hfn, Dynamics.partialDeriv_finset_sum Finset.univ b
    (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hterm i j)]
  have hrow :
      ∀ i : Fin d,
        partialDeriv b
          (fun y ↦ ∑ j : Fin d,
            liePoissonBivector sc y i j * (partialDeriv i g y * partialDeriv j h y)) x =
        (∑ j : Fin d, sc.f i j b * partialDeriv i g x * partialDeriv j h x) +
          (∑ j : Fin d, liePoissonBivector sc x i j *
            (partialDeriv b (partialDeriv i g) x * partialDeriv j h x +
              partialDeriv i g x * partialDeriv b (partialDeriv j h) x)) := by
    intro i
    rw [Dynamics.partialDeriv_finset_sum Finset.univ b (fun j _ ↦ hterm i j),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Dynamics.partialDeriv_mul b (differentiableAt_liePoissonBivector sc i j x)
        ((hdg i).fun_mul (hdh j)),
      oneForm_bracket_eq_structureConstants,
      Dynamics.partialDeriv_mul b (hdg i) (hdh j)]
    ring
  simp_rw [hrow, Finset.sum_add_distrib]

private lemma liePoisson_secondDeriv_pair_cancel (sc : LieStructureConstants d)
    {u v w : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hv : ContDiffAt ℝ 2 v x) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      liePoissonBivector sc x a b * liePoissonBivector sc x i j *
        partialDeriv a u x * partialDeriv b (partialDeriv i v) x * partialDeriv j w x) +
    (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      liePoissonBivector sc x a b * liePoissonBivector sc x i j *
        partialDeriv a w x * partialDeriv i u x * partialDeriv b (partialDeriv j v) x) = 0 := by
  have hrot :
      ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, F a b i j) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ b : Fin d, ∑ a : Fin d, F a b i j := by
    intro F
    calc
      (∑ a, ∑ b, ∑ i, ∑ j, F a b i j)
        = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ b, ∑ a, F a b i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hrot (fun a b i j ↦
    liePoissonBivector sc x a b * liePoissonBivector sc x i j *
      partialDeriv a w x * partialDeriv i u x * partialDeriv b (partialDeriv j v) x)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [liePoissonBivector_skew sc x j i, Dynamics.partialDeriv_comm hv b i]
  ring

private lemma liePoissonBracket_double_expand (sc : LieStructureConstants d)
    {u v w : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    liePoissonBracket sc u (liePoissonBracket sc v w) x =
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f a b c * sc.f i j b *
          partialDeriv a u x * partialDeriv i v x * partialDeriv j w x) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        liePoissonBivector sc x a b * liePoissonBivector sc x i j *
          partialDeriv a u x * partialDeriv b (partialDeriv i v) x * partialDeriv j w x) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        liePoissonBivector sc x a b * liePoissonBivector sc x i j *
          partialDeriv a u x * partialDeriv i v x * partialDeriv b (partialDeriv j w) x) := by
  rw [liePoissonBracket_def, noncanonicalBracket_eq_sum]
  simp_rw [partialDeriv_liePoissonBracket sc hv hw]
  have hrow :
      ∀ a b : Fin d,
        liePoissonBivector sc x a b * partialDeriv a u x *
          ((∑ i : Fin d, ∑ j : Fin d, sc.f i j b * partialDeriv i v x * partialDeriv j w x) +
            (∑ i : Fin d, ∑ j : Fin d,
              liePoissonBivector sc x i j *
                (partialDeriv b (partialDeriv i v) x * partialDeriv j w x +
                  partialDeriv i v x * partialDeriv b (partialDeriv j w) x))) =
        (∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
          x c * sc.f a b c * sc.f i j b *
            partialDeriv a u x * partialDeriv i v x * partialDeriv j w x) +
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc x a b * liePoissonBivector sc x i j *
            partialDeriv a u x * partialDeriv b (partialDeriv i v) x * partialDeriv j w x) +
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc x a b * liePoissonBivector sc x i j *
            partialDeriv a u x * partialDeriv i v x * partialDeriv b (partialDeriv j w) x) := by
    intro a b
    have hlin :
        liePoissonBivector sc x a b * partialDeriv a u x *
          (∑ i : Fin d, ∑ j : Fin d, sc.f i j b * partialDeriv i v x * partialDeriv j w x) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
          x c * sc.f a b c * sc.f i j b *
            partialDeriv a u x * partialDeriv i v x * partialDeriv j w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [liePoissonBivector_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hquad :
        liePoissonBivector sc x a b * partialDeriv a u x *
          (∑ i : Fin d, ∑ j : Fin d,
            liePoissonBivector sc x i j *
              (partialDeriv b (partialDeriv i v) x * partialDeriv j w x +
                partialDeriv i v x * partialDeriv b (partialDeriv j w) x)) =
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc x a b * liePoissonBivector sc x i j *
            partialDeriv a u x * partialDeriv b (partialDeriv i v) x * partialDeriv j w x) +
        (∑ i : Fin d, ∑ j : Fin d,
          liePoissonBivector sc x a b * liePoissonBivector sc x i j *
            partialDeriv a u x * partialDeriv i v x * partialDeriv b (partialDeriv j w) x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [mul_add, hlin, hquad, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Pointwise Jacobi identity at $x$ for the Lie-Poisson bracket $\{f, g\}$ assuming $C^2$
regularity of $f, g, h$ at $x$ (Eqs. (1.10) and (1.11)). -/
theorem liePoissonBracket_jacobiAt (sc : LieStructureConstants d)
    {f g h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    liePoissonBracket sc f (liePoissonBracket sc g h) x +
      liePoissonBracket sc g (liePoissonBracket sc h f) x +
      liePoissonBracket sc h (liePoissonBracket sc f g) x = 0 := by
  rw [liePoissonBracket_double_expand sc hg hh,
    liePoissonBracket_double_expand sc hh hf,
    liePoissonBracket_double_expand sc hf hg]
  have hc1 := liePoisson_secondDeriv_pair_cancel sc (u := f) (v := g) (w := h) hg
  have hc2 := liePoisson_secondDeriv_pair_cancel sc (u := g) (v := h) (w := f) hh
  have hc3 := liePoisson_secondDeriv_pair_cancel sc (u := h) (v := f) (w := g) hf
  have h_rot1 :
      ∀ F : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d, F a b i j c) =
          ∑ i : Fin d, ∑ b : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ c : Fin d, F a b i j c := by
    intro F
    calc
      (∑ a, ∑ b, ∑ i, ∑ j, ∑ c, F a b i j c)
        = ∑ a, ∑ i, ∑ b, ∑ j, ∑ c, F a b i j c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, ∑ c, F a b i j c := Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ a, ∑ j, ∑ c, F a b i j c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ j, ∑ a, ∑ c, F a b i j c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h_rot2 :
      ∀ F : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d, F a b i j c) =
          ∑ j : Fin d, ∑ b : Fin d, ∑ a : Fin d, ∑ i : Fin d, ∑ c : Fin d, F a b i j c := by
    intro F
    calc
      (∑ a, ∑ b, ∑ i, ∑ j, ∑ c, F a b i j c)
        = ∑ a, ∑ b, ∑ j, ∑ i, ∑ c, F a b i j c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ b, ∑ i, ∑ c, F a b i j c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ i, ∑ c, F a b i j c := Finset.sum_comm
      _ = ∑ j, ∑ b, ∑ a, ∑ i, ∑ c, F a b i j c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hlin1 :
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f a b c * sc.f i j b *
          partialDeriv a g x * partialDeriv i h x * partialDeriv j f x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f i b c * sc.f j a b *
          partialDeriv a f x * partialDeriv i g x * partialDeriv j h x := by
    rw [h_rot2 (fun a b i j c ↦ x c * sc.f a b c * sc.f i j b *
      partialDeriv a g x * partialDeriv i h x * partialDeriv j f x)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  have hlin2 :
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f a b c * sc.f i j b *
          partialDeriv a h x * partialDeriv i f x * partialDeriv j g x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f j b c * sc.f a i b *
          partialDeriv a f x * partialDeriv i g x * partialDeriv j h x := by
    rw [h_rot1 (fun a b i j c ↦ x c * sc.f a b c * sc.f i j b *
      partialDeriv a h x * partialDeriv i f x * partialDeriv j g x)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  have hjac_sum :
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f a b c * sc.f i j b *
          partialDeriv a f x * partialDeriv i g x * partialDeriv j h x) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f i b c * sc.f j a b *
          partialDeriv a f x * partialDeriv i g x * partialDeriv j h x) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
        x c * sc.f j b c * sc.f a i b *
          partialDeriv a f x * partialDeriv i g x * partialDeriv j h x) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    have hswap_b :
        (∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d,
          (x c * sc.f a b c * sc.f i j b *
              partialDeriv a f x * partialDeriv i g x * partialDeriv j h x +
            x c * sc.f i b c * sc.f j a b *
              partialDeriv a f x * partialDeriv i g x * partialDeriv j h x +
            x c * sc.f j b c * sc.f a i b *
              partialDeriv a f x * partialDeriv i g x * partialDeriv j h x)) =
        ∑ a : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ c : Fin d, ∑ b : Fin d,
          (x c * partialDeriv a f x * partialDeriv i g x * partialDeriv j h x) *
            (sc.f a b c * sc.f i j b + sc.f i b c * sc.f j a b + sc.f j b c * sc.f a i b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hswap_b]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← Finset.mul_sum, sc.jacobi i a j c, mul_zero]
  linarith

/-- Global Jacobi identity for the Lie-Poisson bracket on $C^2$ observables. -/
theorem liePoissonBracket_jacobi (sc : LieStructureConstants d)
    (f g h : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (x : Fin d → ℝ) :
    liePoissonBracket sc f (liePoissonBracket sc g h) x +
      liePoissonBracket sc g (liePoissonBracket sc h f) x +
      liePoissonBracket sc h (liePoissonBracket sc f g) x = 0 :=
  liePoissonBracket_jacobiAt sc hf.contDiffAt hg.contDiffAt hh.contDiffAt

/-- The linear Lie-Poisson bivector `liePoissonBivector sc` is a `Dynamics.IsPoissonOperatorField`
on $\mathbb{R}^d$ (Eqs. (1.10) and (1.11)). -/
theorem isPoissonOperatorField_liePoissonBivector (sc : LieStructureConstants d) :
    Dynamics.IsPoissonOperatorField (liePoissonBivector sc) := by
  refine ⟨liePoissonBivector_transpose sc, fun f g h hf hg hh x ↦ ?_⟩
  rw [Dynamics.jacobiator_apply]
  exact liePoissonBracket_jacobi sc f g h hf hg hh x

/-- The field-dependent adjoint matrix $\hat{A}^s_l = -\mathrm{i} f^{is}_l A_i$ over $\mathbb{C}$
(Eq. (1.14)). -/
def hatAMatrix (sc : LieStructureConstants d) (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun s l ↦ -Complex.I * ∑ i : Fin d, (sc.f i s l : ℂ) * (A i : ℂ)

lemma hatAMatrix_def (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    hatAMatrix sc A =
      Matrix.of fun s l ↦ -Complex.I * ∑ i : Fin d, (sc.f i s l : ℂ) * (A i : ℂ) := by
  rw [hatAMatrix]

@[simp]
lemma hatAMatrix_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) (s l : Fin d) :
    hatAMatrix sc A s l = -Complex.I * ∑ i : Fin d, (sc.f i s l : ℂ) * (A i : ℂ) := by
  rw [hatAMatrix, Matrix.of_apply]

/-- The real matrix $(\mathrm{i}\hat{A})^s_l = \sum_i f^{is}_l A_i$ corresponding to
$\mathrm{i}\hat{A}$ in Eq. (1.14) and Eq. (1.15). -/
def adjMatrix (sc : LieStructureConstants d) (A : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun s l ↦ ∑ i : Fin d, sc.f i s l * A i

lemma adjMatrix_def (sc : LieStructureConstants d) (A : Fin d → ℝ) :
    adjMatrix sc A = Matrix.of fun s l ↦ ∑ i : Fin d, sc.f i s l * A i := by
  rw [adjMatrix]

@[simp]
lemma adjMatrix_apply (sc : LieStructureConstants d) (A : Fin d → ℝ) (s l : Fin d) :
    adjMatrix sc A s l = ∑ i : Fin d, sc.f i s l * A i := by
  rw [adjMatrix, Matrix.of_apply]

/-- Compatibility between `hatAMatrix` and `adjMatrix`:
$(\mathrm{i} \hat{A})^s_l = f^{is}_l A_i$. -/
theorem I_smul_hatAMatrix_eq_adjMatrix (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (s l : Fin d) :
    Complex.I * hatAMatrix sc A s l = (adjMatrix sc A s l : ℂ) := by
  simp only [hatAMatrix_apply, adjMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← mul_assoc]
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul]

lemma differentiableAt_adjMatrix (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (s l : Fin d) :
    DifferentiableAt ℝ (fun A' ↦ adjMatrix sc A' s l) A := by
  simp only [adjMatrix_apply]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  exact (differentiableAt_const (sc.f i s l)).fun_mul (differentiableAt_coord i A)

theorem partialDeriv_adjMatrix (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (j s l : Fin d) :
    partialDeriv j (fun A' ↦ adjMatrix sc A' s l) A = sc.f j s l := by
  simp only [adjMatrix_apply]
  rw [Dynamics.partialDeriv_finset_sum Finset.univ j]
  · simp_rw [Dynamics.partialDeriv_const_mul, partialDeriv_coord]
    simp
  · intro i _
    exact (differentiableAt_const (sc.f i s l)).fun_mul (differentiableAt_coord i A)

end LiePoissonStructure

end Papers.arxiv_2304_04857
