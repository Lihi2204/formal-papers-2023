module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henan Wu, Wenting Zhang, "Transposed
   Poisson Structures on the planar Galilean conformal algebra", arXiv:2310.03282,
   https://arxiv.org/abs/2310.03282v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Galilean Conformal Algebra

This module defines the planar Galilean conformal algebra $\mathcal{W}$ over an arbitrary
commutative ring $R$, together with its $\mathbb{Z}$-indexed basis $\{L_m, H_m, I_m, J_m\}$,
its Lie algebra structure, its $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}$-grading,
non-abelianity over nontrivial rings, and finite Lie generation over fields of characteristic zero.

## Main declarations

* `Papers.arxiv_2310_03282.GeneratorKind`: the four generator families `L`, `H`, `I`, `J`.
* `Papers.arxiv_2310_03282.kindGradeEquiv`: equivalence identifying `GeneratorKind` with
  $\mathbb{Z}_2 \times \mathbb{Z}_2$.
* `Papers.arxiv_2310_03282.PlanarGalileanConformal`: carrier of $\mathcal{W}$ over a commutative
  ring $R$, equipped with `AddCommGroup`, `Module R`, `LieRing`, and `LieAlgebra R` instances.
* `Papers.arxiv_2310_03282.coeff`, `Papers.arxiv_2310_03282.basisGen`,
  `Papers.arxiv_2310_03282.basis`, `Papers.arxiv_2310_03282.genL`,
  `Papers.arxiv_2310_03282.genH`, `Papers.arxiv_2310_03282.genI`,
  `Papers.arxiv_2310_03282.genJ`: coordinates, canonical basis, and generator families.
* `Papers.arxiv_2310_03282.exists_lie_ne_zero`: non-abelianity of $\mathcal{W}$ whenever $R$ is
  nontrivial.
* `Papers.arxiv_2310_03282.gradeSubmodule`, `Papers.arxiv_2310_03282.instGradedLieAlgebra`:
  the $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}$-grading of $\mathcal{W}$.
* `Papers.arxiv_2310_03282.generatorFinset`,
  `Papers.arxiv_2310_03282.lieSpan_generatorFinset_eq_top`: finite Lie generation of
  $\mathcal{W}$ by $\{L_{-2}, L_{-1}, L_0, L_1, L_2, H_1, I_0\}$ over fields of characteristic
  zero.

## Source correspondence

* Definition 2.3 (`planar.tex`): `PlanarGalileanConformal`,
  `basisGen`, `basis`, `genL`, `genH`, `genI`, `genJ`, `instLieRing`, `instLieAlgebra`, and the
  bracket formulas `lie_genL_genL`, `lie_genL_genH`, `lie_genL_genI`, `lie_genL_genJ`,
  `lie_genH_genI`, `lie_genH_genJ`.
* Section 3 (`planar.tex`): `kindGradeEquiv`, `gradeSubmodule`,
  `mem_gradeSubmodule_iff`, `mem_gradeSubmodule_zero_zero_iff`,
  `mem_gradeSubmodule_zero_one_iff`, `mem_gradeSubmodule_one_zero_iff`,
  `mem_gradeSubmodule_one_one_iff`, and `instGradedLieAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_03282

open Module (Basis)
open scoped DirectSum

/-! ### Generator kinds and grading indices -/

/-- The four generator families $L, H, I, J$ of the planar Galilean conformal algebra. -/
inductive GeneratorKind : Type
  | L
  | H
  | I
  | J
  deriving DecidableEq, Repr

instance instFintypeGeneratorKind : Fintype GeneratorKind where
  elems := ⟨([GeneratorKind.L, GeneratorKind.H, GeneratorKind.I, GeneratorKind.J] :
    List GeneratorKind), by decide⟩
  complete x := by cases x <;> decide

/-- Equivalence identifying `GeneratorKind` with $\mathbb{Z}_2 \times \mathbb{Z}_2$:
`L ↦ (0, 0)`, `I ↦ (0, 1)`, `J ↦ (1, 0)`, `H ↦ (1, 1)`. -/
def kindGradeEquiv : GeneratorKind ≃ ZMod 2 × ZMod 2 where
  toFun
    | .L => (0, 0)
    | .I => (0, 1)
    | .J => (1, 0)
    | .H => (1, 1)
  invFun g :=
    if g.1 = 0 then (if g.2 = 0 then .L else .I)
    else (if g.2 = 0 then .J else .H)
  left_inv k := by cases k <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

@[simp]
theorem kindGradeEquiv_L : kindGradeEquiv .L = (0, 0) := rfl

@[simp]
theorem kindGradeEquiv_I : kindGradeEquiv .I = (0, 1) := rfl

@[simp]
theorem kindGradeEquiv_J : kindGradeEquiv .J = (1, 0) := rfl

@[simp]
theorem kindGradeEquiv_H : kindGradeEquiv .H = (1, 1) := rfl

@[simp]
theorem kindGradeEquiv_symm_zero_zero : kindGradeEquiv.symm (0, 0) = .L := by
  decide

@[simp]
theorem kindGradeEquiv_symm_zero_one : kindGradeEquiv.symm (0, 1) = .I := by
  decide

@[simp]
theorem kindGradeEquiv_symm_one_zero : kindGradeEquiv.symm (1, 0) = .J := by
  decide

@[simp]
theorem kindGradeEquiv_symm_one_one : kindGradeEquiv.symm (1, 1) = .H := by
  decide

/-! ### Carrier, module structure, and canonical basis -/

/-- The planar Galilean conformal algebra $\mathcal{W}$ over a commutative ring `R`,
represented via finitely supported coordinate functions on `GeneratorKind × ℤ`. -/
@[ext]
structure PlanarGalileanConformal (R : Type*) [CommRing R] where
  /-- Underlying finitely supported coordinate function on `GeneratorKind × ℤ`. -/
  toFinsupp : (GeneratorKind × ℤ) →₀ R

section ModuleStructure

noncomputable instance instZero (R : Type*) [CommRing R] :
    Zero (PlanarGalileanConformal R) :=
  ⟨⟨0⟩⟩

noncomputable instance instAdd (R : Type*) [CommRing R] :
    Add (PlanarGalileanConformal R) :=
  ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance instNeg (R : Type*) [CommRing R] :
    Neg (PlanarGalileanConformal R) :=
  ⟨fun x => ⟨-x.toFinsupp⟩⟩

noncomputable instance instSub (R : Type*) [CommRing R] :
    Sub (PlanarGalileanConformal R) :=
  ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance instSMul (R : Type*) [CommRing R] :
    SMul R (PlanarGalileanConformal R) :=
  ⟨fun r x => ⟨r • x.toFinsupp⟩⟩

@[simp]
private lemma toFinsupp_zero {R : Type*} [CommRing R] :
    (0 : PlanarGalileanConformal R).toFinsupp = 0 :=
  rfl

@[simp]
private lemma toFinsupp_add {R : Type*} [CommRing R]
    (x y : PlanarGalileanConformal R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  rfl

@[simp]
private lemma toFinsupp_neg {R : Type*} [CommRing R]
    (x : PlanarGalileanConformal R) :
    (-x).toFinsupp = -x.toFinsupp :=
  rfl

@[simp]
private lemma toFinsupp_sub {R : Type*} [CommRing R]
    (x y : PlanarGalileanConformal R) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  rfl

@[simp]
private lemma toFinsupp_smul {R : Type*} [CommRing R]
    (r : R) (x : PlanarGalileanConformal R) :
    (r • x).toFinsupp = r • x.toFinsupp :=
  rfl

noncomputable instance instAddCommGroup (R : Type*) [CommRing R] :
    AddCommGroup (PlanarGalileanConformal R) where
  add_assoc x y z := by ext km; simp [add_assoc]
  zero_add x := by ext km; simp
  add_zero x := by ext km; simp
  nsmul n x := ⟨n • x.toFinsupp⟩
  nsmul_zero x := PlanarGalileanConformal.ext (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := PlanarGalileanConformal.ext (succ_nsmul x.toFinsupp n)
  zsmul z x := ⟨z • x.toFinsupp⟩
  zsmul_zero' x := PlanarGalileanConformal.ext (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := PlanarGalileanConformal.ext (by
    change ((n.succ : ℤ) • x.toFinsupp) = (n : ℤ) • x.toFinsupp + x.toFinsupp
    rw [Int.natCast_succ, add_smul, one_smul])
  zsmul_neg' n x := PlanarGalileanConformal.ext (by
    change (Int.negSucc n • x.toFinsupp) = -((n.succ : ℤ) • x.toFinsupp)
    rw [Int.negSucc_eq, neg_smul, Int.natCast_succ])
  neg_add_cancel x := by ext km; simp
  add_comm x y := by ext km; simp [add_comm]
  sub_eq_add_neg x y := by ext km; simp [sub_eq_add_neg]

noncomputable instance instModule (R : Type*) [CommRing R] :
    Module R (PlanarGalileanConformal R) where
  one_smul x := by ext km; simp
  mul_smul r s x := by ext km; simp [mul_smul]
  smul_zero r := by ext km; simp
  smul_add r x y := by ext km; simp [smul_add]
  add_smul r s x := by ext km; simp [add_smul]
  zero_smul x := by ext km; simp

variable {R : Type*} [CommRing R]

/-- Coordinate of `x : PlanarGalileanConformal R` at basis index `km : GeneratorKind × ℤ`. -/
def coeff (x : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) : R :=
  x.toFinsupp km

theorem coeff_def (x : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    coeff x km = x.toFinsupp km :=
  rfl

theorem ext_coeff {x y : PlanarGalileanConformal R} (h : ∀ km, coeff x km = coeff y km) :
    x = y :=
  PlanarGalileanConformal.ext (Finsupp.ext h)

@[simp]
theorem coeff_zero (km : GeneratorKind × ℤ) :
    coeff (0 : PlanarGalileanConformal R) km = 0 :=
  rfl

@[simp]
theorem coeff_add (x y : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    coeff (x + y) km = coeff x km + coeff y km :=
  rfl

@[simp]
theorem coeff_neg (x : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    coeff (-x) km = -coeff x km :=
  rfl

@[simp]
theorem coeff_sub (x y : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    coeff (x - y) km = coeff x km - coeff y km :=
  rfl

@[simp]
theorem coeff_smul (r : R) (x : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    coeff (r • x) km = r * coeff x km :=
  rfl

variable (R) in
/-- Standard basis element of `PlanarGalileanConformal R` indexed by `km : GeneratorKind × ℤ`. -/
noncomputable def basisGen (km : GeneratorKind × ℤ) : PlanarGalileanConformal R :=
  ⟨Finsupp.single km 1⟩

@[simp]
theorem coeff_basisGen (km₁ km₂ : GeneratorKind × ℤ) :
    coeff (basisGen R km₁) km₂ = if km₁ = km₂ then 1 else 0 := by
  classical
  simp [coeff_def, basisGen, Finsupp.single_apply]

variable (R) in
/-- `R`-linear equivalence between `PlanarGalileanConformal R` and `(GeneratorKind × ℤ) →₀ R`. -/
noncomputable def toFinsuppEquiv : PlanarGalileanConformal R ≃ₗ[R] (GeneratorKind × ℤ) →₀ R where
  toFun x := x.toFinsupp
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R) in
/-- Canonical `R`-basis `{L_m, H_m, I_m, J_m | m ∈ ℤ}` of `PlanarGalileanConformal R`. -/
noncomputable def basis : Basis (GeneratorKind × ℤ) R (PlanarGalileanConformal R) :=
  Basis.ofRepr (toFinsuppEquiv R)

@[simp]
theorem basis_apply (km : GeneratorKind × ℤ) : basis R km = basisGen R km := by
  simp [basis, toFinsuppEquiv, basisGen]

@[simp]
theorem basis_repr_apply (x : PlanarGalileanConformal R) (km : GeneratorKind × ℤ) :
    (basis R).repr x km = coeff x km :=
  rfl

variable (R) in
/-- Basis generator $L_m$ of `PlanarGalileanConformal R`. -/
noncomputable def genL (m : ℤ) : PlanarGalileanConformal R :=
  basisGen R (.L, m)

variable (R) in
/-- Basis generator $H_m$ of `PlanarGalileanConformal R`. -/
noncomputable def genH (m : ℤ) : PlanarGalileanConformal R :=
  basisGen R (.H, m)

variable (R) in
/-- Basis generator $I_m$ of `PlanarGalileanConformal R`. -/
noncomputable def genI (m : ℤ) : PlanarGalileanConformal R :=
  basisGen R (.I, m)

variable (R) in
/-- Basis generator $J_m$ of `PlanarGalileanConformal R`. -/
noncomputable def genJ (m : ℤ) : PlanarGalileanConformal R :=
  basisGen R (.J, m)

@[simp]
theorem coeff_genL_self (m n : ℤ) :
    coeff (genL R m) (.L, n) = if m = n then 1 else 0 := by
  simp [genL]

@[simp]
theorem coeff_genL_H (m n : ℤ) : coeff (genL R m) (.H, n) = 0 := by
  simp [genL]

@[simp]
theorem coeff_genL_I (m n : ℤ) : coeff (genL R m) (.I, n) = 0 := by
  simp [genL]

@[simp]
theorem coeff_genL_J (m n : ℤ) : coeff (genL R m) (.J, n) = 0 := by
  simp [genL]

@[simp]
theorem coeff_genH_L (m n : ℤ) : coeff (genH R m) (.L, n) = 0 := by
  simp [genH]

@[simp]
theorem coeff_genH_self (m n : ℤ) :
    coeff (genH R m) (.H, n) = if m = n then 1 else 0 := by
  simp [genH]

@[simp]
theorem coeff_genH_I (m n : ℤ) : coeff (genH R m) (.I, n) = 0 := by
  simp [genH]

@[simp]
theorem coeff_genH_J (m n : ℤ) : coeff (genH R m) (.J, n) = 0 := by
  simp [genH]

@[simp]
theorem coeff_genI_L (m n : ℤ) : coeff (genI R m) (.L, n) = 0 := by
  simp [genI]

@[simp]
theorem coeff_genI_H (m n : ℤ) : coeff (genI R m) (.H, n) = 0 := by
  simp [genI]

@[simp]
theorem coeff_genI_self (m n : ℤ) :
    coeff (genI R m) (.I, n) = if m = n then 1 else 0 := by
  simp [genI]

@[simp]
theorem coeff_genI_J (m n : ℤ) : coeff (genI R m) (.J, n) = 0 := by
  simp [genI]

@[simp]
theorem coeff_genJ_L (m n : ℤ) : coeff (genJ R m) (.L, n) = 0 := by
  simp [genJ]

@[simp]
theorem coeff_genJ_H (m n : ℤ) : coeff (genJ R m) (.H, n) = 0 := by
  simp [genJ]

@[simp]
theorem coeff_genJ_I (m n : ℤ) : coeff (genJ R m) (.I, n) = 0 := by
  simp [genJ]

@[simp]
theorem coeff_genJ_self (m n : ℤ) :
    coeff (genJ R m) (.J, n) = if m = n then 1 else 0 := by
  simp [genJ]

variable (R) in
/-- The standard basis elements `basisGen R km` are `R`-linearly independent. -/
theorem linearIndependent_basisGen : LinearIndependent R (basisGen R) := by
  have h : (basisGen R : (GeneratorKind × ℤ) → PlanarGalileanConformal R) = ⇑(basis R) := by
    funext km
    exact (basis_apply km).symm
  rw [h]
  exact (basis R).linearIndependent

variable (R) in
/-- Every standard basis element `basisGen R km` is nonzero when `R` is nontrivial. -/
theorem basisGen_ne_zero [Nontrivial R] (km : GeneratorKind × ℤ) : basisGen R km ≠ 0 := by
  intro h
  have h1 : coeff (basisGen R km) km = coeff (0 : PlanarGalileanConformal R) km :=
    congrArg (fun x => coeff x km) h
  simp at h1

variable (R) in
theorem genL_ne_zero [Nontrivial R] (m : ℤ) : genL R m ≠ 0 :=
  basisGen_ne_zero R (.L, m)

variable (R) in
theorem genH_ne_zero [Nontrivial R] (m : ℤ) : genH R m ≠ 0 :=
  basisGen_ne_zero R (.H, m)

variable (R) in
theorem genI_ne_zero [Nontrivial R] (m : ℤ) : genI R m ≠ 0 :=
  basisGen_ne_zero R (.I, m)

variable (R) in
theorem genJ_ne_zero [Nontrivial R] (m : ℤ) : genJ R m ≠ 0 :=
  basisGen_ne_zero R (.J, m)

end ModuleStructure

noncomputable instance instNontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (PlanarGalileanConformal R) :=
  ⟨⟨genL R 0, 0, genL_ne_zero R 0⟩⟩

/-! ### Lie bracket and Lie algebra instances -/

/-- Output generator kind of the Lie bracket of two basis generator kinds. -/
def bracketKind : GeneratorKind → GeneratorKind → GeneratorKind
  | .L, k => k
  | k, .L => k
  | .H, .I => .J
  | .I, .H => .J
  | .H, .J => .I
  | .J, .H => .I
  | .I, .J => .H
  | .J, .I => .H
  | .H, .H => .L
  | .I, .I => .L
  | .J, .J => .L

private lemma bracketKind_comm (k₁ k₂ : GeneratorKind) :
    bracketKind k₁ k₂ = bracketKind k₂ k₁ := by
  cases k₁ <;> cases k₂ <;> rfl

private lemma bracketKind_assoc (k₁ k₂ k₃ : GeneratorKind) :
    bracketKind (bracketKind k₁ k₂) k₃ = bracketKind k₁ (bracketKind k₂ k₃) := by
  cases k₁ <;> cases k₂ <;> cases k₃ <;> rfl

private lemma kindGradeEquiv_bracketKind (k₁ k₂ : GeneratorKind) :
    kindGradeEquiv (bracketKind k₁ k₂) = kindGradeEquiv k₁ + kindGradeEquiv k₂ := by
  cases k₁ <;> cases k₂ <;> decide

/-- Integer structure constant of the Lie bracket of two basis generators. -/
def bracketCoeff : GeneratorKind → GeneratorKind → ℤ → ℤ → ℤ
  | .L, .L, m, n => m - n
  | .L, .H, _, n => -n
  | .H, .L, m, _ => m
  | .L, .I, m, n => m - n
  | .I, .L, m, n => m - n
  | .L, .J, m, n => m - n
  | .J, .L, m, n => m - n
  | .H, .I, _, _ => 1
  | .I, .H, _, _ => -1
  | .H, .J, _, _ => -1
  | .J, .H, _, _ => 1
  | _, _, _, _ => 0

private lemma bracketCoeff_self (k : GeneratorKind) (m : ℤ) :
    bracketCoeff k k m m = 0 := by
  cases k <;> simp [bracketCoeff]

private lemma bracketCoeff_skew (k₁ k₂ : GeneratorKind) (m₁ m₂ : ℤ) :
    bracketCoeff k₁ k₂ m₁ m₂ + bracketCoeff k₂ k₁ m₂ m₁ = 0 := by
  cases k₁ <;> cases k₂ <;> simp [bracketCoeff]

private lemma bracketCoeff_jacobi (k₁ k₂ k₃ : GeneratorKind) (m₁ m₂ m₃ : ℤ) :
    bracketCoeff k₂ k₃ m₂ m₃ * bracketCoeff k₁ (bracketKind k₂ k₃) m₁ (m₂ + m₃) =
      bracketCoeff k₁ k₂ m₁ m₂ * bracketCoeff (bracketKind k₁ k₂) k₃ (m₁ + m₂) m₃ +
        bracketCoeff k₁ k₃ m₁ m₃ * bracketCoeff k₂ (bracketKind k₁ k₃) m₂ (m₁ + m₃) := by
  cases k₁ <;> cases k₂ <;> cases k₃ <;> simp [bracketCoeff, bracketKind] <;> ring

section LieStructure

/-- Bilinear Lie bracket on `PlanarGalileanConformal R` induced by `basis R`. -/
noncomputable def bracketBilin (R : Type*) [CommRing R] :
    PlanarGalileanConformal R →ₗ[R] PlanarGalileanConformal R →ₗ[R]
      PlanarGalileanConformal R :=
  (basis R).constr R fun km₁ => (basis R).constr R fun km₂ =>
    (bracketCoeff km₁.1 km₂.1 km₁.2 km₂.2 : R) •
      basisGen R (bracketKind km₁.1 km₂.1, km₁.2 + km₂.2)

noncomputable instance instBracket (R : Type*) [CommRing R] :
    Bracket (PlanarGalileanConformal R) (PlanarGalileanConformal R) :=
  ⟨fun x y => bracketBilin R x y⟩

private lemma bracket_eq_bracketBilin {R : Type*} [CommRing R]
    (x y : PlanarGalileanConformal R) :
    ⁅x, y⁆ = bracketBilin R x y :=
  rfl

private lemma bracket_basisGen {R : Type*} [CommRing R] (km₁ km₂ : GeneratorKind × ℤ) :
    ⁅basisGen R km₁, basisGen R km₂⁆ =
      (bracketCoeff km₁.1 km₂.1 km₁.2 km₂.2 : R) •
        basisGen R (bracketKind km₁.1 km₂.1, km₁.2 + km₂.2) := by
  simp only [bracket_eq_bracketBilin, bracketBilin, ← basis_apply, Basis.constr_basis]

private lemma bracket_add_left {R : Type*} [CommRing R]
    (x y z : PlanarGalileanConformal R) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [bracket_eq_bracketBilin, map_add, LinearMap.add_apply]

private lemma bracket_add_right {R : Type*} [CommRing R]
    (x y z : PlanarGalileanConformal R) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [bracket_eq_bracketBilin, map_add]

private lemma bracket_smul_left {R : Type*} [CommRing R]
    (r : R) (x y : PlanarGalileanConformal R) :
    ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_eq_bracketBilin, map_smul, LinearMap.smul_apply]

private lemma bracket_smul_right {R : Type*} [CommRing R]
    (r : R) (x y : PlanarGalileanConformal R) :
    ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_eq_bracketBilin, map_smul]

private lemma bracket_skew_aux {R : Type*} [CommRing R]
    (x y : PlanarGalileanConformal R) :
    ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  let f : PlanarGalileanConformal R →ₗ[R] PlanarGalileanConformal R →ₗ[R]
      PlanarGalileanConformal R :=
    { toFun := fun a =>
        { toFun := fun b => ⁅a, b⁆ + ⁅b, a⁆
          map_add' := fun b₁ b₂ => by
            rw [bracket_add_right, bracket_add_left]
            abel_nf
          map_smul' := fun r b => by
            simp only [bracket_smul_right, bracket_smul_left, RingHom.id_apply, smul_add] }
      map_add' := fun a₁ a₂ => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [bracket_add_left, bracket_add_right]
        abel_nf
      map_smul' := fun r a => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bracket_smul_left,
          bracket_smul_right, RingHom.id_apply, smul_add] }
  change f x y = 0
  have hf : f = 0 := by
    refine (basis R).ext fun ⟨k₁, m₁⟩ => (basis R).ext fun ⟨k₂, m₂⟩ => ?_
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, basis_apply, bracket_basisGen,
      LinearMap.zero_apply, bracketKind_comm k₂ k₁, add_comm m₂ m₁, ← add_smul,
      ← Int.cast_add, bracketCoeff_skew, Int.cast_zero, zero_smul]
  rw [hf, LinearMap.zero_apply, LinearMap.zero_apply]

private lemma bracket_self_aux {R : Type*} [CommRing R] (x : PlanarGalileanConformal R) :
    ⁅x, x⁆ = 0 := by
  have hx : x ∈ Submodule.span R (Set.range (basis R)) := by
    rw [(basis R).span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k, m⟩, rfl⟩ := hy
    simp [bracket_basisGen, bracketCoeff_self]
  | zero =>
    simp [bracket_eq_bracketBilin]
  | add y z _ _ hy hz =>
    rw [bracket_add_left, bracket_add_right, bracket_add_right, hy, hz, zero_add, add_zero]
    exact bracket_skew_aux y z
  | smul r y _ hy =>
    rw [bracket_smul_left, bracket_smul_right, hy, smul_zero, smul_zero]

private lemma bracket_leibniz_aux {R : Type*} [CommRing R]
    (x y z : PlanarGalileanConformal R) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  let g : PlanarGalileanConformal R →ₗ[R] PlanarGalileanConformal R →ₗ[R]
      PlanarGalileanConformal R →ₗ[R] PlanarGalileanConformal R :=
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun c => ⁅a, ⁅b, c⁆⁆ - (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆)
              map_add' := fun c₁ c₂ => by
                simp only [bracket_add_right]
                abel_nf
              map_smul' := fun r c => by
                simp only [bracket_smul_right, RingHom.id_apply, smul_add, smul_sub] }
          map_add' := fun b₁ b₂ => by
            ext c
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bracket_add_left,
              bracket_add_right]
            abel_nf
          map_smul' := fun r b => by
            ext c
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bracket_smul_left,
              bracket_smul_right, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun a₁ a₂ => by
        ext b c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bracket_add_left,
          bracket_add_right]
        abel_nf
      map_smul' := fun r a => by
        ext b c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bracket_smul_left,
          bracket_smul_right, RingHom.id_apply, smul_add, smul_sub] }
  have hg : g = 0 := by
    refine (basis R).ext fun ⟨k₁, m₁⟩ =>
      (basis R).ext fun ⟨k₂, m₂⟩ => (basis R).ext fun ⟨k₃, m₃⟩ => ?_
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, basis_apply, bracket_basisGen,
      bracket_smul_right, bracket_smul_left, smul_smul, ← Int.cast_mul,
      bracketKind_assoc, add_assoc, LinearMap.zero_apply]
    have hcomm : bracketKind k₂ (bracketKind k₁ k₃) = bracketKind k₁ (bracketKind k₂ k₃) := by
      rw [← bracketKind_assoc, bracketKind_comm k₂ k₁, bracketKind_assoc]
    have hadd : m₂ + (m₁ + m₃) = m₁ + (m₂ + m₃) := by ring
    rw [hcomm, hadd, ← add_smul, ← Int.cast_add, ← bracketCoeff_jacobi, sub_self]
  have hxyz : g x y z = 0 := by
    rw [hg]
    simp
  exact sub_eq_zero.mp hxyz

noncomputable instance instLieRing (R : Type*) [CommRing R] :
    LieRing (PlanarGalileanConformal R) where
  add_lie x y z := by exact bracket_add_left x y z
  lie_add x y z := by exact bracket_add_right x y z
  lie_self x := by exact bracket_self_aux x
  leibniz_lie x y z := by exact bracket_leibniz_aux x y z

noncomputable instance instLieAlgebra (R : Type*) [CommRing R] :
    LieAlgebra R (PlanarGalileanConformal R) where
  lie_smul r x y := by exact bracket_smul_right r x y

variable {R : Type*} [CommRing R]

@[simp]
theorem lie_genL_genL (m n : ℤ) :
    ⁅genL R m, genL R n⁆ = ((m - n : ℤ) : R) • genL R (m + n) := by
  simp [genL, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genL_genH (m n : ℤ) :
    ⁅genL R m, genH R n⁆ = ((-n : ℤ) : R) • genH R (m + n) := by
  simp [genL, genH, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genH_genL (m n : ℤ) :
    ⁅genH R m, genL R n⁆ = ((m : ℤ) : R) • genH R (m + n) := by
  simp [genH, genL, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genL_genI (m n : ℤ) :
    ⁅genL R m, genI R n⁆ = ((m - n : ℤ) : R) • genI R (m + n) := by
  simp [genL, genI, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genI_genL (m n : ℤ) :
    ⁅genI R m, genL R n⁆ = ((m - n : ℤ) : R) • genI R (m + n) := by
  simp [genI, genL, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genL_genJ (m n : ℤ) :
    ⁅genL R m, genJ R n⁆ = ((m - n : ℤ) : R) • genJ R (m + n) := by
  simp [genL, genJ, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genJ_genL (m n : ℤ) :
    ⁅genJ R m, genL R n⁆ = ((m - n : ℤ) : R) • genJ R (m + n) := by
  simp [genJ, genL, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genH_genI (m n : ℤ) :
    ⁅genH R m, genI R n⁆ = genJ R (m + n) := by
  simp [genH, genI, genJ, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genI_genH (m n : ℤ) :
    ⁅genI R m, genH R n⁆ = -genJ R (m + n) := by
  simp [genI, genH, genJ, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genH_genJ (m n : ℤ) :
    ⁅genH R m, genJ R n⁆ = -genI R (m + n) := by
  simp [genH, genJ, genI, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genJ_genH (m n : ℤ) :
    ⁅genJ R m, genH R n⁆ = genI R (m + n) := by
  simp [genJ, genH, genI, bracket_basisGen, bracketCoeff, bracketKind]

@[simp]
theorem lie_genH_genH (m n : ℤ) :
    ⁅genH R m, genH R n⁆ = 0 := by
  simp [genH, bracket_basisGen, bracketCoeff]

@[simp]
theorem lie_genI_genI (m n : ℤ) :
    ⁅genI R m, genI R n⁆ = 0 := by
  simp [genI, bracket_basisGen, bracketCoeff]

@[simp]
theorem lie_genJ_genJ (m n : ℤ) :
    ⁅genJ R m, genJ R n⁆ = 0 := by
  simp [genJ, bracket_basisGen, bracketCoeff]

@[simp]
theorem lie_genI_genJ (m n : ℤ) :
    ⁅genI R m, genJ R n⁆ = 0 := by
  simp [genI, genJ, bracket_basisGen, bracketCoeff]

@[simp]
theorem lie_genJ_genI (m n : ℤ) :
    ⁅genJ R m, genI R n⁆ = 0 := by
  simp [genJ, genI, bracket_basisGen, bracketCoeff]

variable (R) in
/-- Over any nontrivial commutative ring `R`, `PlanarGalileanConformal R` is non-abelian. -/
theorem exists_lie_ne_zero [Nontrivial R] :
    ∃ x y : PlanarGalileanConformal R, ⁅x, y⁆ ≠ 0 := by
  refine ⟨genH R 0, genI R 0, ?_⟩
  rw [lie_genH_genI, zero_add]
  exact genJ_ne_zero R 0

end LieStructure

/-! ### $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}$-grading -/

section Grading

/-- The homogeneous component $\mathcal{W}_{(\bar{a}, \bar{b}, m)}$ of `PlanarGalileanConformal R`
for $(\bar{a}, \bar{b}, m) \in \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}$. -/
noncomputable def gradeSubmodule (R : Type*) [CommRing R] :
    (ZMod 2 × ZMod 2 × ℤ) → Submodule R (PlanarGalileanConformal R)
  | (a, b, m) => Submodule.span R {basisGen R (kindGradeEquiv.symm (a, b), m)}

theorem mem_gradeSubmodule_iff {R : Type*} [CommRing R]
    (g : ZMod 2 × ZMod 2 × ℤ) (x : PlanarGalileanConformal R) :
    x ∈ gradeSubmodule R g ↔
      ∃ c : R, c • basisGen R (kindGradeEquiv.symm (g.1, g.2.1), g.2.2) = x :=
  Submodule.mem_span_singleton

@[simp]
theorem mem_gradeSubmodule_zero_zero_iff {R : Type*} [CommRing R]
    (m : ℤ) (x : PlanarGalileanConformal R) :
    x ∈ gradeSubmodule R (0, 0, m) ↔ ∃ c : R, c • genL R m = x := by
  simp [gradeSubmodule, Submodule.mem_span_singleton, genL]

@[simp]
theorem mem_gradeSubmodule_zero_one_iff {R : Type*} [CommRing R]
    (m : ℤ) (x : PlanarGalileanConformal R) :
    x ∈ gradeSubmodule R (0, 1, m) ↔ ∃ c : R, c • genI R m = x := by
  simp [gradeSubmodule, Submodule.mem_span_singleton, genI]

@[simp]
theorem mem_gradeSubmodule_one_zero_iff {R : Type*} [CommRing R]
    (m : ℤ) (x : PlanarGalileanConformal R) :
    x ∈ gradeSubmodule R (1, 0, m) ↔ ∃ c : R, c • genJ R m = x := by
  simp [gradeSubmodule, Submodule.mem_span_singleton, genJ]

@[simp]
theorem mem_gradeSubmodule_one_one_iff {R : Type*} [CommRing R]
    (m : ℤ) (x : PlanarGalileanConformal R) :
    x ∈ gradeSubmodule R (1, 1, m) ↔ ∃ c : R, c • genH R m = x := by
  simp [gradeSubmodule, Submodule.mem_span_singleton, genH]

/-- Every standard basis element `basisGen R (k, m)` lies in the graded component
corresponding to `(kindGradeEquiv k, m)`. -/
theorem basisGen_mem_gradeSubmodule {R : Type*} [CommRing R]
    (k : GeneratorKind) (m : ℤ) :
    basisGen R (k, m) ∈ gradeSubmodule R ((kindGradeEquiv k).1, (kindGradeEquiv k).2, m) := by
  rw [mem_gradeSubmodule_iff]
  exact ⟨1, by simp⟩

/-- Canonical `R`-linear decomposition map sending each basis generator `(k, m)` to its
homogeneous component in $\bigoplus_g \mathcal{W}_g$. -/
noncomputable def decomposeGrade (R : Type*) [CommRing R] :
    PlanarGalileanConformal R →ₗ[R]
      ⨁ g : ZMod 2 × ZMod 2 × ℤ, gradeSubmodule R g :=
  (basis R).constr R fun ⟨k, m⟩ =>
    DirectSum.lof R (ZMod 2 × ZMod 2 × ℤ) (fun g => gradeSubmodule R g)
      ((kindGradeEquiv k).1, (kindGradeEquiv k).2, m)
      ⟨basisGen R (k, m), basisGen_mem_gradeSubmodule k m⟩

noncomputable instance instDecompositionGradeSubmodule (R : Type*) [CommRing R] :
    DirectSum.Decomposition (gradeSubmodule R) where
  decompose' := decomposeGrade R
  left_inv x := by
    have h : DirectSum.coeLinearMap (gradeSubmodule R) ∘ₗ decomposeGrade R = LinearMap.id := by
      refine (basis R).ext fun ⟨k, m⟩ => ?_
      simp [decomposeGrade, ← basis_apply, DirectSum.lof_eq_of]
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h : decomposeGrade R ∘ₗ DirectSum.coeLinearMap (gradeSubmodule R) = LinearMap.id := by
      refine DirectSum.linearMap_ext _ fun ⟨a, b, m⟩ => LinearMap.ext fun ⟨x, hx⟩ => ?_
      obtain ⟨k, hk⟩ := kindGradeEquiv.surjective (a, b)
      have ha : (kindGradeEquiv k).1 = a := congrArg Prod.fst hk
      have hb : (kindGradeEquiv k).2 = b := congrArg Prod.snd hk
      subst ha hb
      obtain ⟨c, rfl⟩ := (mem_gradeSubmodule_iff
        ((kindGradeEquiv k).1, (kindGradeEquiv k).2, m) x).mp hx
      have hsmul :
          (⟨c • basisGen R (kindGradeEquiv.symm
              ((kindGradeEquiv k).1, (kindGradeEquiv k).2), m), hx⟩ :
            gradeSubmodule R ((kindGradeEquiv k).1, (kindGradeEquiv k).2, m)) =
            c • ⟨basisGen R (k, m), basisGen_mem_gradeSubmodule k m⟩ := by
        ext
        simp
      rw [LinearMap.id_comp, hsmul, map_smul, map_smul]
      congr 1
      simp [decomposeGrade, ← basis_apply, DirectSum.lof_eq_of]
    exact DFunLike.congr_fun h y

noncomputable instance instGradedLieAlgebra (R : Type*) [CommRing R] :
    GradedLieAlgebra (gradeSubmodule R) where
  bracket_mem := by
    rintro ⟨a₁, b₁, m₁⟩ ⟨a₂, b₂, m₂⟩ x y hx hy
    obtain ⟨c₁, rfl⟩ := (mem_gradeSubmodule_iff (a₁, b₁, m₁) x).mp hx
    obtain ⟨c₂, rfl⟩ := (mem_gradeSubmodule_iff (a₂, b₂, m₂) y).mp hy
    rw [vadd_eq_add, mem_gradeSubmodule_iff]
    refine ⟨c₁ * c₂ *
      (bracketCoeff (kindGradeEquiv.symm (a₁, b₁)) (kindGradeEquiv.symm (a₂, b₂)) m₁ m₂ : R), ?_⟩
    simp only [smul_lie, lie_smul, bracket_basisGen, smul_smul]
    have hkind :
        bracketKind (kindGradeEquiv.symm (a₁, b₁)) (kindGradeEquiv.symm (a₂, b₂)) =
          kindGradeEquiv.symm (a₁ + a₂, b₁ + b₂) := by
      apply kindGradeEquiv.injective
      simp [kindGradeEquiv_bracketKind]
    rw [hkind]
    congr 1
    ring

end Grading

/-! ### Finite Lie generation over fields of characteristic zero -/

section Generation

/-- Finite generating set $\{L_{-2}, L_{-1}, L_0, L_1, L_2, H_1, I_0\}$ of
`PlanarGalileanConformal K`. -/
noncomputable def generatorFinset (K : Type*) [Field K] :
    Finset (PlanarGalileanConformal K) := by
  classical
  exact {genL K (-2), genL K (-1), genL K 0, genL K 1, genL K 2, genH K 1, genI K 0}

@[simp]
theorem coe_generatorFinset (K : Type*) [Field K] :
    (generatorFinset K : Set (PlanarGalileanConformal K)) =
      {genL K (-2), genL K (-1), genL K 0, genL K 1, genL K 2, genH K 1, genI K 0} := by
  classical
  simp [generatorFinset]

private lemma mem_of_intCast_smul_mem {K : Type*} [Field K] [CharZero K]
    (S : LieSubalgebra K (PlanarGalileanConformal K)) {n : ℤ} (hn : n ≠ 0)
    {x : PlanarGalileanConformal K} (hx : (n : K) • x ∈ S) : x ∈ S := by
  have hnK : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h : (n : K)⁻¹ • ((n : K) • x) ∈ S := S.smul_mem _ hx
  rwa [smul_smul, inv_mul_cancel₀ hnK, one_smul] at h

private lemma mem_generatorFinset_lieSpan {K : Type*} [Field K]
    {x : PlanarGalileanConformal K} (hx : x ∈ generatorFinset K) :
    x ∈ LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
      (generatorFinset K : Set (PlanarGalileanConformal K)) :=
  LieSubalgebra.subset_lieSpan hx

private lemma genL_nat_mem_lieSpan {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    genL K (n : ℤ) ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  set S := LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))
  have hL0 : genL K 0 ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  have hL1 : genL K 1 ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  have hL2 : genL K 2 ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simpa using hL0
    · simpa using hL1
    · simpa using hL2
    · have hm : genL K ((m + 2 : ℕ) : ℤ) ∈ S := ih (m + 2) (by omega)
      have hbr : ⁅genL K ((m + 2 : ℕ) : ℤ), genL K 1⁆ ∈ S := S.lie_mem hm hL1
      rw [lie_genL_genL] at hbr
      have hne : (((m + 2 : ℕ) : ℤ) - 1) ≠ 0 := by omega
      have hmem := mem_of_intCast_smul_mem S hne hbr
      have hid : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) := by omega
      rwa [hid] at hmem

private lemma genL_negSucc_mem_lieSpan {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    genL K (Int.negSucc n) ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  set S := LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))
  have hLm1 : genL K (-1) ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  have hLm2 : genL K (-2) ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simpa using hLm1
    · simpa using hLm2
    · have hm : genL K (Int.negSucc (m + 1)) ∈ S := ih (m + 1) (by omega)
      have hbr : ⁅genL K (-1), genL K (Int.negSucc (m + 1))⁆ ∈ S := S.lie_mem hLm1 hm
      rw [lie_genL_genL] at hbr
      have hne : (-1 - Int.negSucc (m + 1)) ≠ 0 := by omega
      have hmem := mem_of_intCast_smul_mem S hne hbr
      have hid : -1 + Int.negSucc (m + 1) = Int.negSucc (m + 2) := by omega
      rwa [hid] at hmem

private lemma genL_mem_lieSpan {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    genL K m ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  cases m with
  | ofNat n => exact genL_nat_mem_lieSpan n
  | negSucc n => exact genL_negSucc_mem_lieSpan n

private lemma genH_mem_lieSpan {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    genH K m ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  set S := LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))
  have hH1 : genH K 1 ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  have hbr : ⁅genL K (m - 1), genH K 1⁆ ∈ S := S.lie_mem (genL_mem_lieSpan (m - 1)) hH1
  rw [lie_genL_genH] at hbr
  have hmem := mem_of_intCast_smul_mem S (by norm_num : (-1 : ℤ) ≠ 0) hbr
  have hid : (m - 1 : ℤ) + 1 = m := by omega
  rwa [hid] at hmem

private lemma genI_mem_lieSpan {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    genI K m ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  set S := LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))
  have hI0 : genI K 0 ∈ S := mem_generatorFinset_lieSpan (by simp [generatorFinset])
  rcases eq_or_ne m 0 with rfl | hm
  · exact hI0
  · have hbr : ⁅genL K m, genI K 0⁆ ∈ S := S.lie_mem (genL_mem_lieSpan m) hI0
    rw [lie_genL_genI, sub_zero, add_zero] at hbr
    exact mem_of_intCast_smul_mem S hm hbr

private lemma genJ_mem_lieSpan {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    genJ K m ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  have hbr := (LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))).lie_mem
    (genH_mem_lieSpan 0) (genI_mem_lieSpan m)
  simpa using hbr

private lemma basisGen_mem_lieSpan {K : Type*} [Field K] [CharZero K] (km : GeneratorKind × ℤ) :
    basisGen K km ∈
      LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
        (generatorFinset K : Set (PlanarGalileanConformal K)) := by
  rcases km with ⟨k, m⟩
  cases k with
  | L => exact genL_mem_lieSpan m
  | H => exact genH_mem_lieSpan m
  | I => exact genI_mem_lieSpan m
  | J => exact genJ_mem_lieSpan m

/-- Over a field `K` of characteristic zero, the seven-element set `generatorFinset K`
generates `PlanarGalileanConformal K` as a Lie algebra. -/
theorem lieSpan_generatorFinset_eq_top (K : Type*) [Field K] [CharZero K] :
    LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
      (generatorFinset K : Set (PlanarGalileanConformal K)) = ⊤ := by
  set S := LieSubalgebra.lieSpan K (PlanarGalileanConformal K)
    (generatorFinset K : Set (PlanarGalileanConformal K))
  rw [eq_top_iff]
  rintro x -
  have hx : x ∈ Submodule.span K (Set.range (basis K)) := by
    rw [(basis K).span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨km, rfl⟩ := hy
    exact basisGen_mem_lieSpan km
  | zero => exact S.zero_mem
  | add y z _ _ hy hz => exact S.add_mem hy hz
  | smul c y _ hy => exact S.smul_mem c hy

end Generation

end Papers.arxiv_2310_03282
