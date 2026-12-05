module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.Associative
public import Papers.arxiv_2301_03735.MatrixEquation
public import Papers.arxiv_2301_03735.NihilDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Structure-Constant Algebras

This module provides canonical 3-dimensional algebra carriers (`ThreeDimTable`, `ThreeDimTable.Alg`)
determined by a $3 \times 3$ multiplication table over a commutative ring $K$, together with:

- The standard $K$-basis `stdBasis` (`e`, `f`, `g`) and dimension theorem `finrank_alg` ($= 3$);
- Basis-level associativity (`IsAssociative`) and unitality (`ringOfOne`, `algebraOfOne`)
  constructors;
- Transpose / opposite-table equivalence `transposeAlgEquiv : M.transpose.Alg ≃ₙₐ[K] (M.Alg)ᵐᵒᵖ`,
  transferring weak multipliers and multipliers between transposed multiplication tables;
- Matrix-representation bridges (`mat3`, `matOfLinear`, `linearOfMat`, `matOfLinear_eq_mat3_iff`,
  `isWeakMultiplier_linear_iff_basis_eq`, `isMultiplier_linear_iff_basis_eq`) and basis-level
  annihilator characterizations (`mem_leftAnnihilator_iff_basis`,
  `mem_rightAnnihilator_iff_basis`, `mem_biAnnihilator_iff_basis`) used across Sections 6 and 7 of
  `arXiv:2301.03735v1`.

## Main declarations

- `Papers.arxiv_2301_03735.mat3`, `Papers.arxiv_2301_03735.ThreeDimTable`,
  `Papers.arxiv_2301_03735.ThreeDimTable.Alg`
- `Papers.arxiv_2301_03735.ThreeDimTable.stdBasis`,
  `Papers.arxiv_2301_03735.ThreeDimTable.finrank_alg`
- `Papers.arxiv_2301_03735.ThreeDimTable.IsAssociative`,
  `Papers.arxiv_2301_03735.ThreeDimTable.nonUnitalRingOfIsAssociative`
- `Papers.arxiv_2301_03735.ThreeDimTable.transpose`,
  `Papers.arxiv_2301_03735.ThreeDimTable.transposeAlgEquiv`
- `Papers.arxiv_2301_03735.ThreeDimTable.matOfLinear`,
  `Papers.arxiv_2301_03735.ThreeDimTable.linearOfMat`
- `Papers.arxiv_2301_03735.ThreeDimTable.isWeakMultiplier_linear_iff_basis_eq`,
  `Papers.arxiv_2301_03735.ThreeDimTable.isMultiplier_linear_iff_basis_eq`,
  `Papers.arxiv_2301_03735.ThreeDimTable.mem_biAnnihilator_iff_basis`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  Supporting 3-dimensional multiplication-table infrastructure for Sections 4, 6, and 7.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03735

/-- Construct a $3 \times 3$ matrix over $K$ from nine explicit entries in row-major order. -/
def mat3 {K : Type*} (a b c p q r s t u : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c
    | 1, 0 => p | 1, 1 => q | 1, 2 => r
    | 2, 0 => s | 2, 1 => t | 2, 2 => u

section Mat3API

variable {K : Type*} (a b c p q r s t u : K)

@[simp, grind =] theorem mat3_0_0 : mat3 a b c p q r s t u 0 0 = a := rfl
@[simp, grind =] theorem mat3_0_1 : mat3 a b c p q r s t u 0 1 = b := rfl
@[simp, grind =] theorem mat3_0_2 : mat3 a b c p q r s t u 0 2 = c := rfl
@[simp, grind =] theorem mat3_1_0 : mat3 a b c p q r s t u 1 0 = p := rfl
@[simp, grind =] theorem mat3_1_1 : mat3 a b c p q r s t u 1 1 = q := rfl
@[simp, grind =] theorem mat3_1_2 : mat3 a b c p q r s t u 1 2 = r := rfl
@[simp, grind =] theorem mat3_2_0 : mat3 a b c p q r s t u 2 0 = s := rfl
@[simp, grind =] theorem mat3_2_1 : mat3 a b c p q r s t u 2 1 = t := rfl
@[simp, grind =] theorem mat3_2_2 : mat3 a b c p q r s t u 2 2 = u := rfl

/-- Equality of two `mat3` matrices reduces to entrywise equality. -/
theorem mat3_eq_mat3_iff {a' b' c' p' q' r' s' t' u' : K} :
    mat3 a b c p q r s t u = mat3 a' b' c' p' q' r' s' t' u' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t' ∧ u = u' := by
  constructor
  · intro h
    refine ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 1) 2,
      congrFun (congrFun h 2) 0, congrFun (congrFun h 2) 1, congrFun (congrFun h 2) 2⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

end Mat3API

/-- Structure constants of a 3-dimensional algebra on basis $(e, f, g)$, where
$e_i \cdot e_j = \sum_{k=0}^2 \mathrm{coeff}\ i\ j\ k \cdot e_k$. -/
@[ext]
structure ThreeDimTable (K : Type*) where
  /-- Structure constant $\mathrm{coeff}\ i\ j\ k$: $e_k$-coordinate of $e_i e_j$. -/
  coeff : Fin 3 → Fin 3 → Fin 3 → K

namespace ThreeDimTable

/-- Helper to construct a `ThreeDimTable` from the nine product coordinate triples
$(e_i e_j)$ in row-major order. -/
def ofEntries {K : Type*} (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin 3 → K) :
    ThreeDimTable K where
  coeff i j := match i, j with
    | 0, 0 => c00 | 0, 1 => c01 | 0, 2 => c02
    | 1, 0 => c10 | 1, 1 => c11 | 1, 2 => c12
    | 2, 0 => c20 | 2, 1 => c21 | 2, 2 => c22

section OfEntriesSimp

variable {K : Type*} (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin 3 → K) (k : Fin 3)

@[simp, grind =] theorem ofEntries_coeff_0_0 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 0 0 k = c00 k := rfl
@[simp, grind =] theorem ofEntries_coeff_0_1 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 0 1 k = c01 k := rfl
@[simp, grind =] theorem ofEntries_coeff_0_2 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 0 2 k = c02 k := rfl
@[simp, grind =] theorem ofEntries_coeff_1_0 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 1 0 k = c10 k := rfl
@[simp, grind =] theorem ofEntries_coeff_1_1 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 1 1 k = c11 k := rfl
@[simp, grind =] theorem ofEntries_coeff_1_2 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 1 2 k = c12 k := rfl
@[simp, grind =] theorem ofEntries_coeff_2_0 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 2 0 k = c20 k := rfl
@[simp, grind =] theorem ofEntries_coeff_2_1 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 2 1 k = c21 k := rfl
@[simp, grind =] theorem ofEntries_coeff_2_2 :
    (ofEntries c00 c01 c02 c10 c11 c12 c20 c21 c22).coeff 2 2 k = c22 k := rfl

end OfEntriesSimp

/-- Coordinate vector `(x, y, z) : Fin 3 → K`. -/
def vec3 {K : Type*} (x y z : K) : Fin 3 → K
  | 0 => x
  | 1 => y
  | 2 => z

@[simp, grind =] theorem vec3_0 {K : Type*} (x y z : K) : vec3 x y z 0 = x := rfl
@[simp, grind =] theorem vec3_1 {K : Type*} (x y z : K) : vec3 x y z 1 = y := rfl
@[simp, grind =] theorem vec3_2 {K : Type*} (x y z : K) : vec3 x y z 2 = z := rfl

/-- The 3-dimensional algebra carrier associated to a multiplication table `M`. -/
@[ext]
structure Alg {K : Type*} (M : ThreeDimTable K) where
  /-- First coordinate ($e$-component). -/
  fst : K
  /-- Second coordinate ($f$-component). -/
  snd : K
  /-- Third coordinate ($g$-component). -/
  thd : K

section Core

variable {K : Type*} (M : ThreeDimTable K)

/-- Construct an element of `M.Alg` from three coordinates. -/
def mkVec (x y z : K) : M.Alg := ⟨x, y, z⟩

/-- Coordinate tuple `Fin 3 → K` of an element `u : M.Alg`. -/
def coords (u : M.Alg) : Fin 3 → K
  | 0 => u.fst
  | 1 => u.snd
  | 2 => u.thd

/-- First basis vector $e = (1, 0, 0)$. -/
def e [Zero K] [One K] : M.Alg := ⟨1, 0, 0⟩
/-- Second basis vector $f = (0, 1, 0)$. -/
def f [Zero K] [One K] : M.Alg := ⟨0, 1, 0⟩
/-- Third basis vector $g = (0, 0, 1)$. -/
def g [Zero K] [One K] : M.Alg := ⟨0, 0, 1⟩

/-- Standard basis element indexed by `Fin 3`. -/
def basisVec [Zero K] [One K] : Fin 3 → M.Alg
  | 0 => M.e
  | 1 => M.f
  | 2 => M.g

section CoreSimp

variable {K : Type*} {M : ThreeDimTable K}

@[simp, grind =] theorem mkVec_fst (x y z : K) : (M.mkVec x y z).fst = x := rfl
@[simp, grind =] theorem mkVec_snd (x y z : K) : (M.mkVec x y z).snd = y := rfl
@[simp, grind =] theorem mkVec_thd (x y z : K) : (M.mkVec x y z).thd = z := rfl
@[simp, grind =] theorem coords_0 (u : M.Alg) : M.coords u 0 = u.fst := rfl
@[simp, grind =] theorem coords_1 (u : M.Alg) : M.coords u 1 = u.snd := rfl
@[simp, grind =] theorem coords_2 (u : M.Alg) : M.coords u 2 = u.thd := rfl
@[simp, grind =] theorem e_fst [Zero K] [One K] : M.e.fst = 1 := rfl
@[simp, grind =] theorem e_snd [Zero K] [One K] : M.e.snd = 0 := rfl
@[simp, grind =] theorem e_thd [Zero K] [One K] : M.e.thd = 0 := rfl
@[simp, grind =] theorem f_fst [Zero K] [One K] : M.f.fst = 0 := rfl
@[simp, grind =] theorem f_snd [Zero K] [One K] : M.f.snd = 1 := rfl
@[simp, grind =] theorem f_thd [Zero K] [One K] : M.f.thd = 0 := rfl
@[simp, grind =] theorem g_fst [Zero K] [One K] : M.g.fst = 0 := rfl
@[simp, grind =] theorem g_snd [Zero K] [One K] : M.g.snd = 0 := rfl
@[simp, grind =] theorem g_thd [Zero K] [One K] : M.g.thd = 1 := rfl
@[simp, grind =] theorem basisVec_0 [Zero K] [One K] : M.basisVec 0 = M.e := rfl
@[simp, grind =] theorem basisVec_1 [Zero K] [One K] : M.basisVec 1 = M.f := rfl
@[simp, grind =] theorem basisVec_2 [Zero K] [One K] : M.basisVec 2 = M.g := rfl

end CoreSimp

end Core

section CommRing

variable {K : Type*} [CommRing K] (M : ThreeDimTable K)

instance instZeroAlg : Zero M.Alg := ⟨⟨0, 0, 0⟩⟩
instance instAddAlg : Add M.Alg := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd, u.thd + v.thd⟩⟩
instance instNegAlg : Neg M.Alg := ⟨fun u ↦ ⟨-u.fst, -u.snd, -u.thd⟩⟩
instance instSubAlg : Sub M.Alg := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd, u.thd - v.thd⟩⟩
instance instSMulAlg : SMul K M.Alg := ⟨fun r u ↦ ⟨r * u.fst, r * u.snd, r * u.thd⟩⟩

instance instMulAlg : Mul M.Alg :=
  ⟨fun u v ↦
    ⟨u.fst * (v.fst * M.coeff 0 0 0 + v.snd * M.coeff 0 1 0 + v.thd * M.coeff 0 2 0) +
      u.snd * (v.fst * M.coeff 1 0 0 + v.snd * M.coeff 1 1 0 + v.thd * M.coeff 1 2 0) +
      u.thd * (v.fst * M.coeff 2 0 0 + v.snd * M.coeff 2 1 0 + v.thd * M.coeff 2 2 0),
     u.fst * (v.fst * M.coeff 0 0 1 + v.snd * M.coeff 0 1 1 + v.thd * M.coeff 0 2 1) +
      u.snd * (v.fst * M.coeff 1 0 1 + v.snd * M.coeff 1 1 1 + v.thd * M.coeff 1 2 1) +
      u.thd * (v.fst * M.coeff 2 0 1 + v.snd * M.coeff 2 1 1 + v.thd * M.coeff 2 2 1),
     u.fst * (v.fst * M.coeff 0 0 2 + v.snd * M.coeff 0 1 2 + v.thd * M.coeff 0 2 2) +
      u.snd * (v.fst * M.coeff 1 0 2 + v.snd * M.coeff 1 1 2 + v.thd * M.coeff 1 2 2) +
      u.thd * (v.fst * M.coeff 2 0 2 + v.snd * M.coeff 2 1 2 + v.thd * M.coeff 2 2 2)⟩⟩

section CommRingSimp

variable {K' : Type*} {M' : ThreeDimTable K'}

@[simp, grind =] theorem zero_fst [CommRing K'] : (0 : M'.Alg).fst = 0 := rfl
@[simp, grind =] theorem zero_snd [CommRing K'] : (0 : M'.Alg).snd = 0 := rfl
@[simp, grind =] theorem zero_thd [CommRing K'] : (0 : M'.Alg).thd = 0 := rfl
@[simp, grind =] theorem add_fst [CommRing K'] (u v : M'.Alg) :
    (u + v).fst = u.fst + v.fst := rfl
@[simp, grind =] theorem add_snd [CommRing K'] (u v : M'.Alg) :
    (u + v).snd = u.snd + v.snd := rfl
@[simp, grind =] theorem add_thd [CommRing K'] (u v : M'.Alg) :
    (u + v).thd = u.thd + v.thd := rfl
@[simp, grind =] theorem neg_fst [CommRing K'] (u : M'.Alg) : (-u).fst = -u.fst := rfl
@[simp, grind =] theorem neg_snd [CommRing K'] (u : M'.Alg) : (-u).snd = -u.snd := rfl
@[simp, grind =] theorem neg_thd [CommRing K'] (u : M'.Alg) : (-u).thd = -u.thd := rfl
@[simp, grind =] theorem sub_fst [CommRing K'] (u v : M'.Alg) :
    (u - v).fst = u.fst - v.fst := rfl
@[simp, grind =] theorem sub_snd [CommRing K'] (u v : M'.Alg) :
    (u - v).snd = u.snd - v.snd := rfl
@[simp, grind =] theorem sub_thd [CommRing K'] (u v : M'.Alg) :
    (u - v).thd = u.thd - v.thd := rfl
@[simp, grind =] theorem smul_fst [CommRing K'] (r : K') (u : M'.Alg) :
    (r • u).fst = r * u.fst := rfl
@[simp, grind =] theorem smul_snd [CommRing K'] (r : K') (u : M'.Alg) :
    (r • u).snd = r * u.snd := rfl
@[simp, grind =] theorem smul_thd [CommRing K'] (r : K') (u : M'.Alg) :
    (r • u).thd = r * u.thd := rfl

end CommRingSimp

private theorem mul_fst_raw (u v : M.Alg) :
    (u * v).fst =
      u.fst * (v.fst * M.coeff 0 0 0 + v.snd * M.coeff 0 1 0 + v.thd * M.coeff 0 2 0) +
      u.snd * (v.fst * M.coeff 1 0 0 + v.snd * M.coeff 1 1 0 + v.thd * M.coeff 1 2 0) +
      u.thd * (v.fst * M.coeff 2 0 0 + v.snd * M.coeff 2 1 0 + v.thd * M.coeff 2 2 0) := rfl

private theorem mul_snd_raw (u v : M.Alg) :
    (u * v).snd =
      u.fst * (v.fst * M.coeff 0 0 1 + v.snd * M.coeff 0 1 1 + v.thd * M.coeff 0 2 1) +
      u.snd * (v.fst * M.coeff 1 0 1 + v.snd * M.coeff 1 1 1 + v.thd * M.coeff 1 2 1) +
      u.thd * (v.fst * M.coeff 2 0 1 + v.snd * M.coeff 2 1 1 + v.thd * M.coeff 2 2 1) := rfl

private theorem mul_thd_raw (u v : M.Alg) :
    (u * v).thd =
      u.fst * (v.fst * M.coeff 0 0 2 + v.snd * M.coeff 0 1 2 + v.thd * M.coeff 0 2 2) +
      u.snd * (v.fst * M.coeff 1 0 2 + v.snd * M.coeff 1 1 2 + v.thd * M.coeff 1 2 2) +
      u.thd * (v.fst * M.coeff 2 0 2 + v.snd * M.coeff 2 1 2 + v.thd * M.coeff 2 2 2) := rfl

instance instNonUnitalNonAssocRingAlg : NonUnitalNonAssocRing M.Alg where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  left_distrib _ _ _ := by ext <;> simp [mul_fst_raw, mul_snd_raw, mul_thd_raw] <;> ring
  right_distrib _ _ _ := by ext <;> simp [mul_fst_raw, mul_snd_raw, mul_thd_raw] <;> ring
  zero_mul _ := by ext <;> simp [mul_fst_raw, mul_snd_raw, mul_thd_raw]
  mul_zero _ := by ext <;> simp [mul_fst_raw, mul_snd_raw, mul_thd_raw]

section CommRingMulSimp

variable {K : Type*} [CommRing K] {M : ThreeDimTable K}

@[simp, grind =] theorem mul_fst (u v : M.Alg) :
    (u * v).fst =
      u.fst * (v.fst * M.coeff 0 0 0 + v.snd * M.coeff 0 1 0 + v.thd * M.coeff 0 2 0) +
      u.snd * (v.fst * M.coeff 1 0 0 + v.snd * M.coeff 1 1 0 + v.thd * M.coeff 1 2 0) +
      u.thd * (v.fst * M.coeff 2 0 0 + v.snd * M.coeff 2 1 0 + v.thd * M.coeff 2 2 0) := rfl

@[simp, grind =] theorem mul_snd (u v : M.Alg) :
    (u * v).snd =
      u.fst * (v.fst * M.coeff 0 0 1 + v.snd * M.coeff 0 1 1 + v.thd * M.coeff 0 2 1) +
      u.snd * (v.fst * M.coeff 1 0 1 + v.snd * M.coeff 1 1 1 + v.thd * M.coeff 1 2 1) +
      u.thd * (v.fst * M.coeff 2 0 1 + v.snd * M.coeff 2 1 1 + v.thd * M.coeff 2 2 1) := rfl

@[simp, grind =] theorem mul_thd (u v : M.Alg) :
    (u * v).thd =
      u.fst * (v.fst * M.coeff 0 0 2 + v.snd * M.coeff 0 1 2 + v.thd * M.coeff 0 2 2) +
      u.snd * (v.fst * M.coeff 1 0 2 + v.snd * M.coeff 1 1 2 + v.thd * M.coeff 1 2 2) +
      u.thd * (v.fst * M.coeff 2 0 2 + v.snd * M.coeff 2 1 2 + v.thd * M.coeff 2 2 2) := rfl

@[simp, grind =]
theorem basisVec_mul_basisVec (i j : Fin 3) :
    M.basisVec i * M.basisVec j =
      M.mkVec (M.coeff i j 0) (M.coeff i j 1) (M.coeff i j 2) := by
  fin_cases i <;> fin_cases j <;> ext <;> simp

end CommRingMulSimp

instance instModuleAlg : Module K M.Alg where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance instIsScalarTowerAlg : IsScalarTower K M.Alg M.Alg where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

instance instSMulCommClassAlg : SMulCommClass K M.Alg M.Alg where
  smul_comm _ _ _ := by ext <;> simp <;> ring

instance instNontrivialAlg [Nontrivial K] : Nontrivial M.Alg :=
  ⟨⟨M.e, 0, by simp [Alg.ext_iff]⟩⟩

/-- Decompose any element `u : M.Alg` as `u.fst • e + u.snd • f + u.thd • g`. -/
theorem eq_smul_basis (u : M.Alg) :
    u = u.fst • M.e + u.snd • M.f + u.thd • M.g := by
  ext <;> simp

/-- The standard `K`-basis `(e, f, g)` of `M.Alg`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) K M.Alg :=
  Module.Basis.ofEquivFun
    { toFun := M.coords
      invFun := fun v ↦ M.mkVec (v 0) (v 1) (v 2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =] theorem stdBasis_zero : M.stdBasis 0 = M.e := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]
@[simp, grind =] theorem stdBasis_one : M.stdBasis 1 = M.f := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]
@[simp, grind =] theorem stdBasis_two : M.stdBasis 2 = M.g := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]
theorem stdBasis_apply (i : Fin 3) : M.stdBasis i = M.basisVec i := by
  fin_cases i <;> simp
@[simp, grind =] theorem stdBasis_repr_zero (u : M.Alg) : M.stdBasis.repr u 0 = u.fst := rfl
@[simp, grind =] theorem stdBasis_repr_one (u : M.Alg) : M.stdBasis.repr u 1 = u.snd := rfl
@[simp, grind =] theorem stdBasis_repr_two (u : M.Alg) : M.stdBasis.repr u 2 = u.thd := rfl

/-- Over a field $K$ (or nontrivial commutative ring with invariant basis number), `M.Alg` has
dimension $3$. -/
theorem finrank_alg [StrongRankCondition K] : Module.finrank K M.Alg = 3 := by
  rw [Module.finrank_eq_card_basis M.stdBasis, Fintype.card_fin]

/-! ### Associativity and unitality builders -/

/-- Basis-triple associativity condition on `M.Alg`. -/
def IsAssociative : Prop :=
  ∀ i j k : Fin 3,
    (M.basisVec i * M.basisVec j) * M.basisVec k =
      M.basisVec i * (M.basisVec j * M.basisVec k)

/-- Basis associativity in terms of structure constants. -/
theorem isAssociative_iff_coeff :
    M.IsAssociative ↔
      ∀ i j k m : Fin 3,
        M.coeff i j 0 * M.coeff 0 k m + M.coeff i j 1 * M.coeff 1 k m +
            M.coeff i j 2 * M.coeff 2 k m =
          M.coeff j k 0 * M.coeff i 0 m + M.coeff j k 1 * M.coeff i 1 m +
            M.coeff j k 2 * M.coeff i 2 m := by
  simp only [IsAssociative, basisVec_mul_basisVec, Alg.ext_iff]
  constructor
  · intro h i j k m
    have hijk := h i j k
    fin_cases i <;> fin_cases k <;> fin_cases m <;>
      simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, basisVec_0, basisVec_1,
        basisVec_2, e_fst, e_snd, e_thd, f_fst, f_snd, f_thd, g_fst, g_snd, g_thd, mul_fst,
        mul_snd, mul_thd, mkVec_fst, mkVec_snd, mkVec_thd, zero_mul, one_mul,
        zero_add, add_zero] at hijk ⊢ <;>
      first | exact hijk.1 | exact hijk.2.1 | exact hijk.2.2
  · intro h i j k
    have h0 := h i j k 0; have h1 := h i j k 1; have h2 := h i j k 2
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, basisVec_0, basisVec_1,
        basisVec_2, e_fst, e_snd, e_thd, f_fst, f_snd, f_thd, g_fst, g_snd, g_thd, mul_fst,
        mul_snd, mul_thd, mkVec_fst, mkVec_snd, mkVec_thd, zero_mul, one_mul,
        zero_add, add_zero] at h0 h1 h2 ⊢ <;>
      exact ⟨h0, h1, h2⟩

/-- If all $27$ basis triples associate, multiplication on `M.Alg` is associative. -/
theorem mul_assoc_of_isAssociative (h : M.IsAssociative) (u v w : M.Alg) :
    (u * v) * w = u * (v * w) := by
  rw [eq_smul_basis M u, eq_smul_basis M v, eq_smul_basis M w]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h000 := h 0 0 0; have h001 := h 0 0 1; have h002 := h 0 0 2
  have h010 := h 0 1 0; have h011 := h 0 1 1; have h012 := h 0 1 2
  have h020 := h 0 2 0; have h021 := h 0 2 1; have h022 := h 0 2 2
  have h100 := h 1 0 0; have h101 := h 1 0 1; have h102 := h 1 0 2
  have h110 := h 1 1 0; have h111 := h 1 1 1; have h112 := h 1 1 2
  have h120 := h 1 2 0; have h121 := h 1 2 1; have h122 := h 1 2 2
  have h200 := h 2 0 0; have h201 := h 2 0 1; have h202 := h 2 0 2
  have h210 := h 2 1 0; have h211 := h 2 1 1; have h212 := h 2 1 2
  have h220 := h 2 2 0; have h221 := h 2 2 1; have h222 := h 2 2 2
  simp only [basisVec_0, basisVec_1, basisVec_2] at *
  rw [h000, h001, h002, h010, h011, h012, h020, h021, h022,
    h100, h101, h102, h110, h111, h112, h120, h121, h122,
    h200, h201, h202, h210, h211, h212, h220, h221, h222]

/-- Construct a `NonUnitalRing M.Alg` instance from basis associativity. -/
@[instance_reducible]
def nonUnitalRingOfIsAssociative (h : M.IsAssociative) : NonUnitalRing M.Alg where
  __ := instNonUnitalNonAssocRingAlg M
  mul_assoc := mul_assoc_of_isAssociative M h

/-- Left identity on `M.Alg` verified on basis elements. -/
theorem one_mul_of_basis (one : M.Alg)
    (hl : ∀ i : Fin 3, one * M.basisVec i = M.basisVec i) (x : M.Alg) :
    one * x = x := by
  conv_lhs => rw [eq_smul_basis M x]
  rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
  simp only [basisVec_0, basisVec_1, basisVec_2] at h0 h1 h2
  rw [h0, h1, h2, ← eq_smul_basis M x]

/-- Right identity on `M.Alg` verified on basis elements. -/
theorem mul_one_of_basis (one : M.Alg)
    (hr : ∀ i : Fin 3, M.basisVec i * one = M.basisVec i) (x : M.Alg) :
    x * one = x := by
  conv_lhs => rw [eq_smul_basis M x]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
  simp only [basisVec_0, basisVec_1, basisVec_2] at h0 h1 h2
  rw [h0, h1, h2, ← eq_smul_basis M x]

/-- Construct a unital `Ring M.Alg` instance from basis associativity and a basis-verified
two-sided identity `one`. -/
@[instance_reducible]
def ringOfOne (h : M.IsAssociative) (one : M.Alg)
    (hl : ∀ i : Fin 3, one * M.basisVec i = M.basisVec i)
    (hr : ∀ i : Fin 3, M.basisVec i * one = M.basisVec i) : Ring M.Alg where
  __ := nonUnitalRingOfIsAssociative M h
  one := one
  one_mul := one_mul_of_basis M one hl
  mul_one := mul_one_of_basis M one hr

/-- Construct a unital `Algebra K M.Alg` instance when `M.Alg` has a unital `One` matching
`one` (built by `ringOfOne`), avoiding scalar-action diamonds with `instModuleAlg`. -/
@[instance_reducible]
def algebraOfOne (h : M.IsAssociative) (one : M.Alg)
    (hl : ∀ i : Fin 3, one * M.basisVec i = M.basisVec i)
    (hr : ∀ i : Fin 3, M.basisVec i * one = M.basisVec i) :
    let _ := ringOfOne M h one hl hr
    Algebra K M.Alg :=
  let _ := ringOfOne M h one hl hr
  { algebraMap :=
      { toFun := fun c ↦ c • one
        map_one' := one_smul K one
        map_mul' := fun a b ↦ by
          change (a * b) • one = (a • one) * (b • one)
          rw [smul_mul_assoc, mul_smul_comm, mul_one_of_basis M one hr one, mul_smul]
        map_zero' := zero_smul K one
        map_add' := fun a b ↦ add_smul a b one }
    commutes' := fun c x ↦ by
      change (c • one) * x = x * (c • one)
      rw [smul_mul_assoc, mul_smul_comm, one_mul_of_basis M one hl x, mul_one_of_basis M one hr x]
    smul_def' := fun c x ↦ by
      change c • x = (c • one) * x
      rw [smul_mul_assoc, one_mul_of_basis M one hl x] }

/-! ### Transpose table and opposite algebra equivalence -/

/-- The transposed multiplication table $M^t$ obtained by swapping left and right indices. -/
def transpose : ThreeDimTable K where
  coeff i j k := M.coeff j i k

omit [CommRing K] in
@[simp, grind =]
theorem transpose_coeff (i j k : Fin 3) : M.transpose.coeff i j k = M.coeff j i k := rfl

/-- The algebra of the transposed table $M^t$ is canonically isomorphic to
$(M.\mathrm{Alg})^{\mathrm{op}}$. -/
def transposeAlgEquiv : M.transpose.Alg ≃ₙₐ[K] (M.Alg)ᵐᵒᵖ where
  toFun u := MulOpposite.op ⟨u.fst, u.snd, u.thd⟩
  invFun v := ⟨v.unop.fst, v.unop.snd, v.unop.thd⟩
  left_inv u := by cases u; rfl
  right_inv v := by cases v; rfl
  map_mul' u v := by apply MulOpposite.unop_injective; ext <;> simp <;> ring
  map_add' u v := by apply MulOpposite.unop_injective; ext <;> simp
  map_smul' c u := by apply MulOpposite.unop_injective; ext <;> simp

@[simp, grind =]
theorem transposeAlgEquiv_apply (u : M.transpose.Alg) :
    M.transposeAlgEquiv u = MulOpposite.op ⟨u.fst, u.snd, u.thd⟩ := rfl

@[simp, grind =]
theorem transposeAlgEquiv_symm_apply (v : (M.Alg)ᵐᵒᵖ) :
    M.transposeAlgEquiv.symm v = ⟨v.unop.fst, v.unop.snd, v.unop.thd⟩ := rfl

/-- Transfer `IsWeakMultiplier` from `M.Alg` to `M.transpose.Alg` for arbitrary (possibly
nonlinear) maps. -/
theorem isWeakMultiplier_transpose_iff (T : M.transpose.Alg → M.transpose.Alg) :
    IsWeakMultiplier T ↔
      IsWeakMultiplier (fun u : M.Alg ↦
        let w := T ⟨u.fst, u.snd, u.thd⟩
        (⟨w.fst, w.snd, w.thd⟩ : M.Alg)) := by
  have h1 := isWeakMultiplier_conjMap_iff M.transposeAlgEquiv T
  have h2 := isWeakMultiplier_mulOpposite_iff
    (fun u : M.Alg ↦
      let w := T ⟨u.fst, u.snd, u.thd⟩
      (⟨w.fst, w.snd, w.thd⟩ : M.Alg))
  have hEq : conjMap M.transposeAlgEquiv T =
      toMulOpposite (fun u : M.Alg ↦
        let w := T ⟨u.fst, u.snd, u.thd⟩
        (⟨w.fst, w.snd, w.thd⟩ : M.Alg)) := by
    ext x; cases x; rfl
  rw [hEq] at h1
  exact h1.symm.trans h2

/-- Transfer `IsMultiplier` from `M.Alg` to `M.transpose.Alg` for arbitrary (possibly nonlinear)
maps. -/
theorem isMultiplier_transpose_iff (T : M.transpose.Alg → M.transpose.Alg) :
    IsMultiplier T ↔
      IsMultiplier (fun u : M.Alg ↦
        let w := T ⟨u.fst, u.snd, u.thd⟩
        (⟨w.fst, w.snd, w.thd⟩ : M.Alg)) := by
  have h1 := isMultiplier_conjMap_iff M.transposeAlgEquiv T
  have h2 := isMultiplier_mulOpposite_iff
    (fun u : M.Alg ↦
      let w := T ⟨u.fst, u.snd, u.thd⟩
      (⟨w.fst, w.snd, w.thd⟩ : M.Alg))
  have hEq : conjMap M.transposeAlgEquiv T =
      toMulOpposite (fun u : M.Alg ↦
        let w := T ⟨u.fst, u.snd, u.thd⟩
        (⟨w.fst, w.snd, w.thd⟩ : M.Alg)) := by
    ext x; cases x; rfl
  rw [hEq] at h1
  exact h1.symm.trans h2

/-! ### Matrix and basis helpers for multipliers and annihilators -/

/-- The representation matrix of $T \in \mathrm{End}_K(M.\mathrm{Alg})$ in `M.stdBasis`. -/
noncomputable def matOfLinear (T : Module.End K M.Alg) : Matrix (Fin 3) (Fin 3) K :=
  LinearMap.toMatrix M.stdBasis M.stdBasis T

/-- The linear endomorphism of `M.Alg` represented by a $3 \times 3$ matrix in `M.stdBasis`. -/
noncomputable def linearOfMat (A : Matrix (Fin 3) (Fin 3) K) : Module.End K M.Alg :=
  Matrix.toLin M.stdBasis M.stdBasis A

@[simp, grind =]
theorem matOfLinear_linearOfMat (A : Matrix (Fin 3) (Fin 3) K) :
    matOfLinear M (linearOfMat M A) = A := by
  simp [matOfLinear, linearOfMat]

@[simp, grind =]
theorem linearOfMat_matOfLinear (T : Module.End K M.Alg) :
    linearOfMat M (matOfLinear M T) = T := by
  simp [matOfLinear, linearOfMat]

/-- Column $j$ of `matOfLinear M T` gives the coordinates of $T(e_j)$. -/
theorem matOfLinear_apply_basis (T : Module.End K M.Alg) (j : Fin 3) :
    T (M.basisVec j) =
      M.mkVec (matOfLinear M T 0 j) (matOfLinear M T 1 j) (matOfLinear M T 2 j) := by
  have hsum : T (M.basisVec j) =
      ∑ i : Fin 3, (matOfLinear M T i j) • M.stdBasis i := by
    simpa [matOfLinear, LinearMap.toMatrix_apply, stdBasis_apply] using
      (M.stdBasis.sum_repr (T (M.basisVec j))).symm
  rw [hsum, Fin.sum_univ_three]
  ext <;> simp

@[simp, grind =]
theorem linearOfMat_e (A : Matrix (Fin 3) (Fin 3) K) :
    linearOfMat M A M.e = M.mkVec (A 0 0) (A 1 0) (A 2 0) := by
  simpa using matOfLinear_apply_basis M (linearOfMat M A) 0

@[simp, grind =]
theorem linearOfMat_f (A : Matrix (Fin 3) (Fin 3) K) :
    linearOfMat M A M.f = M.mkVec (A 0 1) (A 1 1) (A 2 1) := by
  simpa using matOfLinear_apply_basis M (linearOfMat M A) 1

@[simp, grind =]
theorem linearOfMat_g (A : Matrix (Fin 3) (Fin 3) K) :
    linearOfMat M A M.g = M.mkVec (A 0 2) (A 1 2) (A 2 2) := by
  simpa using matOfLinear_apply_basis M (linearOfMat M A) 2

/-- `matOfLinear M T = mat3 a b c p q r s t u` iff `T` sends `(e, f, g)` to the columns. -/
theorem matOfLinear_eq_mat3_iff (T : Module.End K M.Alg) (a b c p q r s t u : K) :
    matOfLinear M T = mat3 a b c p q r s t u ↔
      T M.e = M.mkVec a p s ∧ T M.f = M.mkVec b q t ∧ T M.g = M.mkVec c r u := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← linearOfMat_matOfLinear M T, h]; exact linearOfMat_e M _
    · rw [← linearOfMat_matOfLinear M T, h]; exact linearOfMat_f M _
    · rw [← linearOfMat_matOfLinear M T, h]; exact linearOfMat_g M _
  · rintro ⟨he, hf, hg⟩
    ext i j
    have h0 := matOfLinear_apply_basis M T 0
    have h1 := matOfLinear_apply_basis M T 1
    have h2 := matOfLinear_apply_basis M T 2
    rw [basisVec_0, he, Alg.ext_iff] at h0
    rw [basisVec_1, hf, Alg.ext_iff] at h1
    rw [basisVec_2, hg, Alg.ext_iff] at h2
    rcases h0 with ⟨h00, h10, h20⟩
    rcases h1 with ⟨h01, h11, h21⟩
    rcases h2 with ⟨h02, h12, h22⟩
    fin_cases i <;> fin_cases j <;> simp only [mkVec_fst, mkVec_snd, mkVec_thd] at *
    · exact h00.symm
    · exact h01.symm
    · exact h02.symm
    · exact h10.symm
    · exact h11.symm
    · exact h12.symm
    · exact h20.symm
    · exact h21.symm
    · exact h22.symm

/-- Scalar multiplication $S_c = c \cdot \mathrm{id}$ has matrix `mat3 c 0 0 0 c 0 0 0 c`. -/
theorem matOfLinear_smul_id (c : K) :
    matOfLinear M (c • (1 : Module.End K M.Alg)) = mat3 c 0 0 0 c 0 0 0 c := by
  rw [matOfLinear_eq_mat3_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp

/-- `IsWeakMultiplier` for linear endomorphisms of `M.Alg` reduces to the nine basis equations
$e_i T(e_j) = T(e_i) e_j$. -/
theorem isWeakMultiplier_linear_iff_basis_eq (T : Module.End K M.Alg) :
    IsWeakMultiplier T ↔
      ∀ i j : Fin 3, M.basisVec i * T (M.basisVec j) = T (M.basisVec i) * M.basisVec j := by
  simpa [stdBasis_apply] using isWeakMultiplier_iff_basis M.stdBasis T

/-- `IsMultiplier` for linear endomorphisms of `M.Alg` reduces to the nine basis equations
$e_i T(e_j) = T(e_i e_j) = T(e_i) e_j$. -/
theorem isMultiplier_linear_iff_basis_eq (T : Module.End K M.Alg) :
    IsMultiplier T ↔
      ∀ i j : Fin 3,
        M.basisVec i * T (M.basisVec j) = T (M.basisVec i * M.basisVec j) ∧
          T (M.basisVec i * M.basisVec j) = T (M.basisVec i) * M.basisVec j := by
  simpa [stdBasis_apply] using isMultiplier_iff_basis M.stdBasis T

/-- Left annihilator membership reduces to multiplication on the right by the three basis
vectors. -/
theorem mem_leftAnnihilator_iff_basis (x : M.Alg) :
    x ∈ leftAnnihilator K M.Alg ↔ ∀ i : Fin 3, x * M.basisVec i = 0 := by
  constructor
  · intro hx i; exact hx (M.basisVec i)
  · intro hx y
    rw [eq_smul_basis M y]
    simp only [mul_add, mul_smul_comm]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [basisVec_0, basisVec_1, basisVec_2] at h0 h1 h2
    rw [h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Right annihilator membership reduces to multiplication on the left by the three basis
vectors. -/
theorem mem_rightAnnihilator_iff_basis (x : M.Alg) :
    x ∈ rightAnnihilator K M.Alg ↔ ∀ i : Fin 3, M.basisVec i * x = 0 := by
  constructor
  · intro hx i; exact hx (M.basisVec i)
  · intro hx y
    rw [eq_smul_basis M y]
    simp only [add_mul, smul_mul_assoc]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [basisVec_0, basisVec_1, basisVec_2] at h0 h1 h2
    rw [h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Two-sided annihilator membership reduces to basis products on both sides. -/
theorem mem_biAnnihilator_iff_basis (x : M.Alg) :
    x ∈ biAnnihilator K M.Alg ↔
      (∀ i : Fin 3, x * M.basisVec i = 0) ∧ (∀ i : Fin 3, M.basisVec i * x = 0) := by
  rw [biAnnihilator_def, Submodule.mem_inf, mem_leftAnnihilator_iff_basis,
    mem_rightAnnihilator_iff_basis]

/-- Evaluation of a linear endomorphism `T` of `M.Alg` on any element in terms of its columns
`(T e, T f, T g)`. -/
theorem linear_apply_eq (T : Module.End K M.Alg) (u : M.Alg) :
    T u = u.fst • T M.e + u.snd • T M.f + u.thd • T M.g := by
  conv_lhs => rw [eq_smul_basis M u]
  simp only [map_add, map_smul]

end CommRing

end ThreeDimTable

end Papers.arxiv_2301_03735
