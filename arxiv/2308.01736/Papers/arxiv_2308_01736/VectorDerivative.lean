module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2308_01736.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vector Derivative, Divergence, Exterior Derivative, and Wave Operator on `ℝ^{p,q}`

Reciprocal-frame Geometric Algebra calculus on `ℝ^{p,q} = Fin (p + q) → ℝ` with values in
`CliffordAlgebra (TauCeti.realCliffordForm p q)` for C. J. Robson, *Self-Dual Maxwell Fields from
Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras* (2025) 35:7):

1. **Vector derivative operators**: reciprocal-frame vector derivative `vecDeriv`
   (`∂z = ∑ᵢ eⁱ ∂ᵢ z`, Eq. (1.6)), divergence `vecDerivDot` (`∂ · z`), exterior
   derivative `vecDerivWedge` (`∂ ∧ z`), fundamental split
   `∂z = ∂ · z + ∂ ∧ z` (Eq. (1.7)), wave / d'Alembertian operator `vecDerivSq`
   (`∂² z`), and monogenicity predicate `IsMonogenic` (`∂z = 0`).
2. **Linearity, scalar-blade rules, and commutation with grade/duality projections**: Fréchet
   derivative transport along `ℝ`-linear maps `L : Cℓ(p, q) →ₗ[ℝ] Cℓ(p, q)`, commuting `gradeProj`
   and `realDual` with `vecDeriv`, `vecDerivDot`, and `vecDerivWedge`, and computing `∂(ϕ • B)` on
   scalar-multiplied constant blades.
3. **Second-order differential identities**: nilpotence `∂ ∧ (∂ ∧ z) = 0` and `∂ · (∂ · z) = 0`,
   scalar d'Alembertian / Laplacian expansion `∂² z = ∑ᵢ η^{ii} ∂ᵢ ∂ᵢ z`, and Hodge-type
   decomposition `∂² z = ∂ · (∂ ∧ z) + ∂ ∧ (∂ · z)` for `C²` multivector fields.

## Main declarations

- `vecDeriv`, `vecDerivDot`, `vecDerivWedge`,
  `vecDerivSq`, `IsMonogenic`
- `vecDeriv_eq_vecDerivDot_add_vecDerivWedge`
- `gradeProj_zero_vecDeriv`, `gradeProj_succ_vecDeriv`,
  `vecDeriv_realDual`, `vecDerivDot_realDual`,
  `vecDerivWedge_realDual`
- `vecDerivWedge_vecDerivWedge_eq_zero`,
  `vecDerivDot_vecDerivDot_eq_zero`,
  `vecDerivSq_eq_dalembertian`,
  `vecDerivSq_eq_dot_wedge_add_wedge_dot`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 1.1 (lines 223–229): `vecDeriv`, `vecDerivDot`, `vecDerivWedge`,
    `vecDerivSq`, `vecDeriv_eq_vecDerivDot_add_vecDerivWedge`, `vecDerivSq_eq_dalembertian`,
    `vecDerivWedge_vecDerivWedge_eq_zero`, `vecDerivDot_vecDerivDot_eq_zero`.
  - Section 1.2 (lines 234–244): `IsMonogenic`, `vecDerivSq_eq_dot_wedge_add_wedge_dot`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Reciprocal-Frame Vector Derivative Operators and Monogenicity -/

/-- The Geometric Algebra reciprocal-frame vector derivative
`∂z(x) = ∑ᵢ eⁱ ∂ᵢ z(x)` on `ℝ^{p,q} → Cℓ(p, q)`. -/
def vecDeriv (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  ∑ i : Fin (p + q), stdRecipVec p q i * fderiv ℝ z x (Pi.single i 1)

/-- Defining formula for `vecDeriv`. -/
theorem vecDeriv_def (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDeriv p q z x =
      ∑ i : Fin (p + q), stdRecipVec p q i * fderiv ℝ z x (Pi.single i 1) := by rfl

/-- Grade-lowering divergence part `∂ · z` of the vector derivative. -/
def vecDerivDot (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  ∑ i : Fin (p + q),
    vecDot (realCliffordForm p q) (recipVec p q i) (fderiv ℝ z x (Pi.single i 1))

/-- Defining formula for `vecDerivDot`. -/
theorem vecDerivDot_def (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDerivDot p q z x =
      ∑ i : Fin (p + q),
        vecDot (realCliffordForm p q) (recipVec p q i) (fderiv ℝ z x (Pi.single i 1)) := by rfl

/-- Grade-raising exterior-derivative part `∂ ∧ z` of the vector derivative. -/
def vecDerivWedge (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  ∑ i : Fin (p + q),
    vecWedge (realCliffordForm p q) (recipVec p q i) (fderiv ℝ z x (Pi.single i 1))

/-- Defining formula for `vecDerivWedge`. -/
theorem vecDerivWedge_def (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q z x =
      ∑ i : Fin (p + q),
        vecWedge (realCliffordForm p q) (recipVec p q i) (fderiv ℝ z x (Pi.single i 1)) := by rfl

/-- Wave / d'Alembertian / Laplacian operator `∂² z = ∂(∂ z)`. -/
def vecDerivSq (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  vecDeriv p q (vecDeriv p q z) x

/-- Defining formula for `vecDerivSq`. -/
theorem vecDerivSq_def (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDerivSq p q z x = vecDeriv p q (vecDeriv p q z) x := by rfl

/-- A multivector field `z : ℝ^{p,q} → Cℓ(p, q)` is **monogenic** if it is differentiable on
`ℝ^{p,q}` and satisfies the Clifford–Dirac equation `∂ z = 0` everywhere. -/
def IsMonogenic (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) : Prop :=
  Differentiable ℝ z ∧ ∀ x, vecDeriv p q z x = 0

/-- Defining equivalence for `IsMonogenic`. -/
@[simp]
theorem isMonogenic_iff (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsMonogenic p q z ↔ Differentiable ℝ z ∧ ∀ x, vecDeriv p q z x = 0 := Iff.rfl

/-- **Decomposition `∂ z = ∂ · z + ∂ ∧ z`** of the vector derivative into grade-lowering and
grade-raising parts. -/
theorem vecDeriv_eq_vecDerivDot_add_vecDerivWedge (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDeriv p q z x = vecDerivDot p q z x + vecDerivWedge p q z x := by
  rw [vecDeriv_def, vecDerivDot_def, vecDerivWedge_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [stdRecipVec_def, ι_mul_eq_vecDot_add_vecWedge]

/-! ### 2. Linearity, Scalar-Blade Rules, and Projection / Duality Commutation -/

section Linearity

variable {p q : ℕ}
  {f g z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
  {x : Fin (p + q) → ℝ}

@[simp]
theorem vecDeriv_const (c : CliffordAlgebra (realCliffordForm p q)) (x : Fin (p + q) → ℝ) :
    vecDeriv p q (fun _ ↦ c) x = 0 := by
  simp [vecDeriv_def]

@[simp]
theorem vecDerivDot_const (c : CliffordAlgebra (realCliffordForm p q)) (x : Fin (p + q) → ℝ) :
    vecDerivDot p q (fun _ ↦ c) x = 0 := by
  simp [vecDerivDot_def]

@[simp]
theorem vecDerivWedge_const (c : CliffordAlgebra (realCliffordForm p q)) (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun _ ↦ c) x = 0 := by
  simp [vecDerivWedge_def]

theorem vecDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDeriv p q (fun y ↦ f y + g y) x = vecDeriv p q f x + vecDeriv p q g x := by
  simp only [vecDeriv_def, fderiv_fun_add hf hg, add_apply, mul_add, Finset.sum_add_distrib]

theorem vecDerivDot_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDerivDot p q (fun y ↦ f y + g y) x = vecDerivDot p q f x + vecDerivDot p q g x := by
  simp only [vecDerivDot_def, fderiv_fun_add hf hg, add_apply, map_add, Finset.sum_add_distrib]

theorem vecDerivWedge_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDerivWedge p q (fun y ↦ f y + g y) x = vecDerivWedge p q f x + vecDerivWedge p q g x := by
  simp only [vecDerivWedge_def, fderiv_fun_add hf hg, add_apply, map_add, Finset.sum_add_distrib]

theorem vecDeriv_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDeriv p q (fun y ↦ f y - g y) x = vecDeriv p q f x - vecDeriv p q g x := by
  simp only [vecDeriv_def, fderiv_fun_sub hf hg, sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem vecDerivDot_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDerivDot p q (fun y ↦ f y - g y) x = vecDerivDot p q f x - vecDerivDot p q g x := by
  simp only [vecDerivDot_def, fderiv_fun_sub hf hg, sub_apply, map_sub, Finset.sum_sub_distrib]

theorem vecDerivWedge_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    vecDerivWedge p q (fun y ↦ f y - g y) x = vecDerivWedge p q f x - vecDerivWedge p q g x := by
  simp only [vecDerivWedge_def, fderiv_fun_sub hf hg, sub_apply, map_sub, Finset.sum_sub_distrib]

@[simp]
theorem vecDeriv_neg (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDeriv p q (fun y ↦ -z y) x = -vecDeriv p q z x := by
  simp only [vecDeriv_def, fderiv_fun_neg, neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp]
theorem vecDerivDot_neg (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDerivDot p q (fun y ↦ -z y) x = -vecDerivDot p q z x := by
  simp only [vecDerivDot_def, fderiv_fun_neg, neg_apply, map_neg, Finset.sum_neg_distrib]

@[simp]
theorem vecDerivWedge_neg (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun y ↦ -z y) x = -vecDerivWedge p q z x := by
  simp only [vecDerivWedge_def, fderiv_fun_neg, neg_apply, map_neg, Finset.sum_neg_distrib]

theorem vecDeriv_smul (c : ℝ) (hz : DifferentiableAt ℝ z x) :
    vecDeriv p q (fun y ↦ c • z y) x = c • vecDeriv p q z x := by
  simp only [vecDeriv_def, fderiv_fun_const_smul hz c, smul_apply, mul_smul_comm, Finset.smul_sum]

theorem vecDerivDot_smul (c : ℝ) (hz : DifferentiableAt ℝ z x) :
    vecDerivDot p q (fun y ↦ c • z y) x = c • vecDerivDot p q z x := by
  simp only [vecDerivDot_def, fderiv_fun_const_smul hz c, smul_apply, map_smul, Finset.smul_sum]

theorem vecDerivWedge_smul (c : ℝ) (hz : DifferentiableAt ℝ z x) :
    vecDerivWedge p q (fun y ↦ c • z y) x = c • vecDerivWedge p q z x := by
  simp only [vecDerivWedge_def, fderiv_fun_const_smul hz c, smul_apply, map_smul, Finset.smul_sum]

/-- Right multiplication by a constant multivector commutes with `vecDeriv`. -/
theorem vecDeriv_mul_const (c : CliffordAlgebra (realCliffordForm p q))
    (hz : DifferentiableAt ℝ z x) :
    vecDeriv p q (fun y ↦ z y * c) x = vecDeriv p q z x * c := by
  let Rmul := (ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))).flip c
  have hfd : fderiv ℝ (fun y ↦ Rmul (z y)) x = Rmul ∘L fderiv ℝ z x :=
    (Rmul.hasFDerivAt.comp x hz.hasFDerivAt).fderiv
  change vecDeriv p q (fun y ↦ Rmul (z y)) x = vecDeriv p q z x * c
  rw [vecDeriv_def, vecDeriv_def, hfd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Rmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', mul_assoc]

/-- Any `ℝ`-linear map on `CliffordAlgebra (realCliffordForm p q)` is continuous and commutes with
Fréchet differentiation. -/
theorem fderiv_linearMap_comp
    (L : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q))
    (hz : DifferentiableAt ℝ z x) (v : Fin (p + q) → ℝ) :
    fderiv ℝ (fun y ↦ L (z y)) x v = L (fderiv ℝ z x v) := by
  have hfd : fderiv ℝ (fun y ↦ L.toContinuousLinearMap (z y)) x =
      L.toContinuousLinearMap ∘L fderiv ℝ z x :=
    (L.toContinuousLinearMap.hasFDerivAt.comp x hz.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ L.toContinuousLinearMap (z y)) x v = L (fderiv ℝ z x v)
  rw [hfd]
  rfl

theorem differentiableAt_linearMap_comp
    (L : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q))
    (hz : DifferentiableAt ℝ z x) :
    DifferentiableAt ℝ (fun y ↦ L (z y)) x :=
  L.toContinuousLinearMap.differentiableAt.comp x hz

theorem differentiable_linearMap_comp
    (L : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q))
    (hz : Differentiable ℝ z) :
    Differentiable ℝ (fun y ↦ L (z y)) :=
  L.toContinuousLinearMap.differentiable.comp hz

theorem contDiffAt_linearMap_comp {n : WithTop ℕ∞}
    (L : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q))
    (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y ↦ L (z y)) x :=
  L.toContinuousLinearMap.contDiff.contDiffAt.comp x hz

theorem contDiff_linearMap_comp {n : WithTop ℕ∞}
    (L : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q))
    (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun y ↦ L (z y)) :=
  L.toContinuousLinearMap.contDiff.comp hz

/-- Fréchet derivative of a scalar-multiplied constant blade `y ↦ ϕ y • B`. -/
theorem fderiv_smul_const {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) (B : CliffordAlgebra (realCliffordForm p q))
    (v : Fin (p + q) → ℝ) :
    fderiv ℝ (fun y ↦ ϕ y • B) x v = fderiv ℝ ϕ x v • B := by
  have hfd := (hϕ.hasFDerivAt.smul_const B).fderiv
  rw [hfd]
  rfl

/-- Vector derivative of a scalar-multiplied constant blade `y ↦ ϕ y • B`. -/
theorem vecDeriv_smul_const {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) (B : CliffordAlgebra (realCliffordForm p q)) :
    vecDeriv p q (fun y ↦ ϕ y • B) x =
      (∑ i : Fin (p + q), fderiv ℝ ϕ x (Pi.single i 1) • stdRecipVec p q i) * B := by
  rw [vecDeriv_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_smul_const hϕ B, mul_smul_comm, smul_mul_assoc]

/-- Divergence `∂ · (ϕ • B)` of a scalar-multiplied constant blade. -/
theorem vecDerivDot_smul_const {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) (B : CliffordAlgebra (realCliffordForm p q)) :
    vecDerivDot p q (fun y ↦ ϕ y • B) x =
      ∑ i : Fin (p + q),
        fderiv ℝ ϕ x (Pi.single i 1) • vecDot (realCliffordForm p q) (recipVec p q i) B := by
  rw [vecDerivDot_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_smul_const hϕ B, map_smul]

/-- Exterior derivative `∂ ∧ (ϕ • B)` of a scalar-multiplied constant blade. -/
theorem vecDerivWedge_smul_const {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) (B : CliffordAlgebra (realCliffordForm p q)) :
    vecDerivWedge p q (fun y ↦ ϕ y • B) x =
      ∑ i : Fin (p + q),
        fderiv ℝ ϕ x (Pi.single i 1) • vecWedge (realCliffordForm p q) (recipVec p q i) B := by
  rw [vecDerivWedge_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_smul_const hϕ B, map_smul]

/-- For a scalar field `λ : ℝ^{p,q} → ℝ`, its divergence `∂ · λ` vanishes identically. -/
theorem vecDerivDot_algebraMap_eq_zero {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) :
    vecDerivDot p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) x =
      0 := by
  have hfun : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) =
      fun y ↦ ϕ y • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    ext y; rw [Algebra.smul_def, mul_one]
  rw [hfun, vecDerivDot_smul_const hϕ]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ ← map_one (algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))), vecDot_algebraMap,
    smul_zero]

/-- For a scalar field `λ : ℝ^{p,q} → ℝ`, `∂ λ = ∂ ∧ λ`. -/
theorem vecDeriv_algebraMap_eq_vecDerivWedge {ϕ : (Fin (p + q) → ℝ) → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ x) :
    vecDeriv p q (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) x =
      vecDerivWedge p q
        (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (ϕ y)) x := by
  rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, vecDerivDot_algebraMap_eq_zero hϕ, zero_add]

/-! #### Grade projections and duality of `vecDeriv`, `vecDerivDot`, and `vecDerivWedge` -/

theorem gradeProj_vecDerivDot (k : ℕ) (hz : DifferentiableAt ℝ z x) :
    gradeProj (realCliffordForm p q) k (vecDerivDot p q z x) =
      vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) (k + 1) (z y)) x := by
  rw [vecDerivDot_def, vecDerivDot_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [gradeProj_vecDot, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) (k + 1)) hz]

theorem gradeProj_zero_vecDerivWedge
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    gradeProj (realCliffordForm p q) 0 (vecDerivWedge p q z x) = 0 := by
  rw [vecDerivWedge_def, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ gradeProj_zero_vecWedge _ _

theorem gradeProj_succ_vecDerivWedge (k : ℕ) (hz : DifferentiableAt ℝ z x) :
    gradeProj (realCliffordForm p q) (k + 1) (vecDerivWedge p q z x) =
      vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) k (z y)) x := by
  rw [vecDerivWedge_def, vecDerivWedge_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [gradeProj_succ_vecWedge, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) k) hz]

/-- Scalar part of the vector derivative: `⟨∂ z⟩₀ = ∂ · ⟨z⟩₁`. -/
theorem gradeProj_zero_vecDeriv (hz : DifferentiableAt ℝ z x) :
    gradeProj (realCliffordForm p q) 0 (vecDeriv p q z x) =
      vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) 1 (z y)) x := by
  rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, map_add, gradeProj_vecDerivDot 0 hz,
    gradeProj_zero_vecDerivWedge, add_zero]

/-- Grade-`(k + 1)` part of the vector derivative:
`⟨∂ z⟩_{k + 1} = ∂ · ⟨z⟩_{k + 2} + ∂ ∧ ⟨z⟩ₖ`. -/
theorem gradeProj_succ_vecDeriv (k : ℕ) (hz : DifferentiableAt ℝ z x) :
    gradeProj (realCliffordForm p q) (k + 1) (vecDeriv p q z x) =
      vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) (k + 2) (z y)) x +
        vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) k (z y)) x := by
  rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, map_add, gradeProj_vecDerivDot (k + 1) hz,
    gradeProj_succ_vecDerivWedge k hz]

/-- Grade involution reverses the sign of `vecDeriv`: `involute (∂ z) = -∂(involute ∘ z)`. -/
theorem involute_vecDeriv (hz : DifferentiableAt ℝ z x) :
    involute (vecDeriv p q z x) = -vecDeriv p q (fun y ↦ involute (z y)) x := by
  rw [vecDeriv_def, vecDeriv_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf := fderiv_linearMap_comp involute.toLinearMap hz (Pi.single i 1)
  dsimp only [AlgHom.toLinearMap_apply] at hf
  rw [map_mul, stdRecipVec_def, involute_ι, neg_mul, hf]

/-- Even part of `∂ z` equals `∂` applied to the odd part of `z`. -/
theorem evenPart_vecDeriv (hz : DifferentiableAt ℝ z x) :
    evenPart (realCliffordForm p q) (vecDeriv p q z x) =
      vecDeriv p q (fun y ↦ oddPart (realCliffordForm p q) (z y)) x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ involute (z y)) x :=
    differentiableAt_linearMap_comp involute.toLinearMap hz
  have hsub : DifferentiableAt ℝ (fun y ↦ z y - involute (z y)) x :=
    DifferentiableAt.fun_sub hz hinv
  have hfun : (fun y ↦ oddPart (realCliffordForm p q) (z y)) =
      fun y ↦ (⅟(2 : ℝ)) • (z y - involute (z y)) := by
    ext y; rw [oddPart_def]; rfl
  rw [evenPart_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, involute_vecDeriv hz, hfun, vecDeriv_smul _ hsub,
    vecDeriv_sub hz hinv, sub_eq_add_neg]

/-- Odd part of `∂ z` equals `∂` applied to the even part of `z`. -/
theorem oddPart_vecDeriv (hz : DifferentiableAt ℝ z x) :
    oddPart (realCliffordForm p q) (vecDeriv p q z x) =
      vecDeriv p q (fun y ↦ evenPart (realCliffordForm p q) (z y)) x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ involute (z y)) x :=
    differentiableAt_linearMap_comp involute.toLinearMap hz
  have hadd : DifferentiableAt ℝ (fun y ↦ z y + involute (z y)) x :=
    DifferentiableAt.fun_add hz hinv
  have hfun : (fun y ↦ evenPart (realCliffordForm p q) (z y)) =
      fun y ↦ (⅟(2 : ℝ)) • (z y + involute (z y)) := by
    ext y; rw [evenPart_def]; rfl
  rw [oddPart_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, involute_vecDeriv hz, sub_neg_eq_add, hfun,
    vecDeriv_smul _ hadd, vecDeriv_add hz hinv]

/-- Right-inverse pseudoscalar duality commutes with `vecDeriv`:
`∂(z * I⁻¹) = (∂ z) * I⁻¹`. -/
theorem vecDeriv_realDual (hz : DifferentiableAt ℝ z x) :
    vecDeriv p q (fun y ↦ realDual p q (z y)) x = realDual p q (vecDeriv p q z x) := by
  simpa only [realDual_apply] using vecDeriv_mul_const (realPseudoscalarInv p q) hz

/-- Right-inverse pseudoscalar duality exchanges `vecDerivDot` and `vecDerivWedge`:
`∂ · (z * I⁻¹) = (∂ ∧ z) * I⁻¹`. -/
theorem vecDerivDot_realDual (hz : DifferentiableAt ℝ z x) :
    vecDerivDot p q (fun y ↦ realDual p q (z y)) x = realDual p q (vecDerivWedge p q z x) := by
  rw [vecDerivDot_def, vecDerivWedge_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf := fderiv_linearMap_comp (realDual p q).toLinearMap hz (Pi.single i 1)
  dsimp only [LinearEquiv.coe_coe] at hf
  rw [hf, vecDot_realDual]

/-- Right-inverse pseudoscalar duality exchanges `vecDerivWedge` and `vecDerivDot`:
`∂ ∧ (z * I⁻¹) = (∂ · z) * I⁻¹`. -/
theorem vecDerivWedge_realDual (hz : DifferentiableAt ℝ z x) :
    vecDerivWedge p q (fun y ↦ realDual p q (z y)) x = realDual p q (vecDerivDot p q z x) := by
  rw [vecDerivWedge_def, vecDerivDot_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf := fderiv_linearMap_comp (realDual p q).toLinearMap hz (Pi.single i 1)
  dsimp only [LinearEquiv.coe_coe] at hf
  rw [hf, vecWedge_realDual]

end Linearity

/-! ### 3. Second-Order Calculus: Nilpotence and the Signature Wave / Laplacian Operator -/

section SecondOrder

variable {p q : ℕ}
  {z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
  {x : Fin (p + q) → ℝ}

private lemma hasFDerivAt_coord_partial (hz : ContDiffAt ℝ 2 z x) (j : Fin (p + q)) :
    HasFDerivAt (fun y ↦ fderiv ℝ z y (Pi.single j 1))
      ((ContinuousLinearMap.apply ℝ (CliffordAlgebra (realCliffordForm p q))
          (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ z) x)) x := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ z) x :=
    (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1) x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

/-- Symmetry of second partial Fréchet derivatives for `C²` multivector fields. -/
theorem partial_comm_of_contDiffAt_two (hz : ContDiffAt ℝ 2 z x) (i j : Fin (p + q)) :
    fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single i 1)) x (Pi.single j 1) := by
  rw [(hasFDerivAt_coord_partial hz j).fderiv, (hasFDerivAt_coord_partial hz i).fderiv]
  have hsymm : IsSymmSndFDerivAt ℝ z x := hz.isSymmSndFDerivAt (by simp)
  simpa [ContinuousLinearMap.comp_apply] using hsymm (Pi.single i 1) (Pi.single j 1)

theorem differentiableAt_vecDeriv_of_contDiffAt_two (hz : ContDiffAt ℝ 2 z x) :
    DifferentiableAt ℝ (vecDeriv p q z) x := by
  rw [show vecDeriv p q z = fun y ↦ ∑ j : Fin (p + q),
    stdRecipVec p q j * fderiv ℝ z y (Pi.single j 1) from funext (vecDeriv_def p q z)]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))
    (stdRecipVec p q j)).differentiableAt.comp x
    (hasFDerivAt_coord_partial hz j).differentiableAt

theorem differentiableAt_vecDerivDot_of_contDiffAt_two (hz : ContDiffAt ℝ 2 z x) :
    DifferentiableAt ℝ (vecDerivDot p q z) x := by
  rw [show vecDerivDot p q z = fun y ↦ ∑ j : Fin (p + q),
    vecDot (realCliffordForm p q) (recipVec p q j) (fderiv ℝ z y (Pi.single j 1))
    from funext (vecDerivDot_def p q z)]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact differentiableAt_linearMap_comp
    (vecDot (realCliffordForm p q) (recipVec p q j))
    (hasFDerivAt_coord_partial hz j).differentiableAt

theorem differentiableAt_vecDerivWedge_of_contDiffAt_two (hz : ContDiffAt ℝ 2 z x) :
    DifferentiableAt ℝ (vecDerivWedge p q z) x := by
  rw [show vecDerivWedge p q z = fun y ↦ ∑ j : Fin (p + q),
    vecWedge (realCliffordForm p q) (recipVec p q j) (fderiv ℝ z y (Pi.single j 1))
    from funext (vecDerivWedge_def p q z)]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact differentiableAt_linearMap_comp
    (vecWedge (realCliffordForm p q) (recipVec p q j))
    (hasFDerivAt_coord_partial hz j).differentiableAt

private lemma sum_antisymm_eq_zero {n : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    (F : Fin n → Fin n → G)
    (hdiag : ∀ i, F i i = 0)
    (hanti : ∀ i j, F i j + F j i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, F i j) = 0 := by
  have h2 : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, F i j) = 0 := by
    rw [two_smul]
    calc (∑ i : Fin n, ∑ j : Fin n, F i j) + (∑ i : Fin n, ∑ j : Fin n, F i j)
        = (∑ i : Fin n, ∑ j : Fin n, F i j) + (∑ i : Fin n, ∑ j : Fin n, F j i) := by
          rw [Finset.sum_comm (f := fun i j ↦ F j i)]
      _ = ∑ i : Fin n, ∑ j : Fin n, (F i j + F j i) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; rw [hdiag i, add_zero]
          · exact hanti i j
  exact (isUnit_of_invertible (2 : ℝ)).smul_eq_zero.mp h2

/-- **Nilpotence of the exterior vector derivative**: `∂ ∧ (∂ ∧ z) = 0` for `C²` fields. -/
theorem vecDerivWedge_vecDerivWedge_eq_zero (hz : ContDiffAt ℝ 2 z x) :
    vecDerivWedge p q (vecDerivWedge p q z) x = 0 := by
  have hsum_fd : fderiv ℝ (vecDerivWedge p q z) x =
      ∑ j : Fin (p + q),
        (vecWedge (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap.comp
          (fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x) := by
    rw [show vecDerivWedge p q z = fun y ↦ ∑ j : Fin (p + q),
      (vecWedge (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap
        (fderiv ℝ z y (Pi.single j 1)) from funext (vecDerivWedge_def p q z)]
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).fderiv
    exact (vecWedge (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap.hasFDerivAt.comp
      x (hasFDerivAt_coord_partial hz j).differentiableAt.hasFDerivAt
  rw [vecDerivWedge_def, hsum_fd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', map_sum]
  refine sum_antisymm_eq_zero
    (fun i j ↦ vecWedge (realCliffordForm p q) (recipVec p q i)
      (vecWedge (realCliffordForm p q) (recipVec p q j)
        (fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x (Pi.single i 1))))
    (fun i ↦ vecWedge_vecWedge_self _ _)
    (fun i j ↦ ?_)
  rw [partial_comm_of_contDiffAt_two hz j i]
  exact vecWedge_vecWedge_add_swap _ _ _

/-- **Nilpotence of the vector divergence**: `∂ · (∂ · z) = 0` for `C²` fields. -/
theorem vecDerivDot_vecDerivDot_eq_zero (hz : ContDiffAt ℝ 2 z x) :
    vecDerivDot p q (vecDerivDot p q z) x = 0 := by
  have hsum_fd : fderiv ℝ (vecDerivDot p q z) x =
      ∑ j : Fin (p + q),
        (vecDot (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap.comp
          (fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x) := by
    rw [show vecDerivDot p q z = fun y ↦ ∑ j : Fin (p + q),
      (vecDot (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap
        (fderiv ℝ z y (Pi.single j 1)) from funext (vecDerivDot_def p q z)]
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).fderiv
    exact (vecDot (realCliffordForm p q) (recipVec p q j)).toContinuousLinearMap.hasFDerivAt.comp
      x (hasFDerivAt_coord_partial hz j).differentiableAt.hasFDerivAt
  rw [vecDerivDot_def, hsum_fd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', map_sum]
  refine sum_antisymm_eq_zero
    (fun i j ↦ vecDot (realCliffordForm p q) (recipVec p q i)
      (vecDot (realCliffordForm p q) (recipVec p q j)
        (fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x (Pi.single i 1))))
    (fun i ↦ vecDot_vecDot_self _ _)
    (fun i j ↦ ?_)
  rw [partial_comm_of_contDiffAt_two hz j i]
  exact vecDot_vecDot_add_swap _ _ _

/-- **Signature wave / Laplacian identity**: for any `C²` multivector field `z`,
`∂² z(x) = ∑ᵢ η^{ii} ∂ᵢ(∂ᵢ z)(x)`. -/
theorem vecDerivSq_eq_dalembertian (hz : ContDiffAt ℝ 2 z x) :
    vecDerivSq p q z x =
      ∑ i : Fin (p + q),
        realCliffordWeight p q i •
          fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single i 1)) x (Pi.single i 1) := by
  have hsum_fd : fderiv ℝ (vecDeriv p q z) x =
      ∑ j : Fin (p + q),
        (ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))
          (stdRecipVec p q j)).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x) := by
    rw [show vecDeriv p q z = fun y ↦ ∑ j : Fin (p + q),
      stdRecipVec p q j * fderiv ℝ z y (Pi.single j 1) from funext (vecDeriv_def p q z)]
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).fderiv
    exact (ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))
      (stdRecipVec p q j)).hasFDerivAt.comp x
      (hasFDerivAt_coord_partial hz j).differentiableAt.hasFDerivAt
  rw [vecDerivSq_def, vecDeriv_def, hsum_fd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Finset.mul_sum]
  set D : Fin (p + q) → Fin (p + q) → CliffordAlgebra (realCliffordForm p q) :=
    fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ z y (Pi.single j 1)) x (Pi.single i 1)
  have hsymm : ∀ i j, D i j = D j i := fun i j ↦ partial_comm_of_contDiffAt_two hz i j
  have hoff : (∑ i : Fin (p + q), ∑ j : Fin (p + q),
      if i = j then 0 else stdRecipVec p q i * (stdRecipVec p q j * D i j)) = 0 := by
    refine sum_antisymm_eq_zero
      (fun i j ↦ if i = j then 0 else stdRecipVec p q i * (stdRecipVec p q j * D i j))
      (fun i ↦ by simp)
      (fun i j ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), ← mul_assoc, ← mul_assoc,
        hsymm j i, ← add_mul, stdRecipVec_mul_swap hij, neg_add_cancel, zero_mul]
  have hsplit : (∑ i : Fin (p + q), ∑ j : Fin (p + q),
      stdRecipVec p q i * (stdRecipVec p q j * D i j)) =
      (∑ i : Fin (p + q), stdRecipVec p q i * (stdRecipVec p q i * D i i)) +
        (∑ i : Fin (p + q), ∑ j : Fin (p + q),
          if i = j then 0 else stdRecipVec p q i * (stdRecipVec p q j * D i j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm (∑ x ∈ _, _)]
    congr 1
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [hsplit, hoff, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, stdRecipVec_sq, ← Algebra.smul_def]

/-- **Hodge-type wave decomposition**: for any `C²` multivector field `z`,
`∂² z = ∂ · (∂ ∧ z) + ∂ ∧ (∂ · z)`. -/
theorem vecDerivSq_eq_dot_wedge_add_wedge_dot (hz : ContDiffAt ℝ 2 z x) :
    vecDerivSq p q z x =
      vecDerivDot p q (vecDerivWedge p q z) x + vecDerivWedge p q (vecDerivDot p q z) x := by
  have hdot := differentiableAt_vecDerivDot_of_contDiffAt_two hz
  have hwedge := differentiableAt_vecDerivWedge_of_contDiffAt_two hz
  have hdecomp : vecDeriv p q z = fun y ↦ vecDerivDot p q z y + vecDerivWedge p q z y :=
    funext (vecDeriv_eq_vecDerivDot_add_vecDerivWedge p q z)
  rw [vecDerivSq_def, vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hdecomp,
    vecDerivDot_add hdot hwedge, vecDerivWedge_add hdot hwedge,
    vecDerivDot_vecDerivDot_eq_zero hz, vecDerivWedge_vecDerivWedge_eq_zero hz,
    zero_add, add_zero]

/-- Any monogenic field `z` (`∂ z = 0`) satisfies the signature wave / Laplace equation
`∂² z = 0` everywhere. -/
theorem vecDerivSq_eq_zero_of_isMonogenic (hz : IsMonogenic p q z) (x : Fin (p + q) → ℝ) :
    vecDerivSq p q z x = 0 := by
  have hzero : vecDeriv p q z = fun _ ↦ 0 := funext hz.2
  rw [vecDerivSq_def, hzero, vecDeriv_const]

end SecondOrder

end Papers.arxiv_2308_01736

end
