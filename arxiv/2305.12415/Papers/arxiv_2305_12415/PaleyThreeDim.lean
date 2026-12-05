module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedran Krčadinac, Mario Osvin Pavčević,
   Kristijan Tabak, "Three-dimensional Hadamard matrices of Paley type", arXiv:2305.12415,
   https://arxiv.org/abs/2305.12415v2, DOI: https://doi.org/10.1016/j.ffa.2023.102306. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.HigherDim
public import PaperLib.Combinatorics.HadamardMatrix.Paley
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Three-Dimensional Paley Hadamard Matrices and Projective Symmetries

This module formalizes the three-dimensional Paley-type Hadamard matrix construction and all
theorems and lemmas of Section 2 of V. Krčadinac, M. O. Pavčević, and K. Tabak,
*Three-dimensional Hadamard matrices of Paley type*, Finite Fields and Their Applications 92 (2023),
102306 (`arXiv:2305.12415v2`).

For a finite field `F` of cardinality $q$, the rows, columns, and depths of the three-dimensional
array `Papers.arxiv_2305_12415.paley3DMatrix F : (Fin 3 → OnePoint F) → ℤ` are indexed by the
projective line `OnePoint F` ($\mathrm{PG}(1, q) = \{\infty\} \cup F$):

1. **Three-dimensional Paley matrix**: `Papers.arxiv_2305_12415.paley3DFun` and
   `Papers.arxiv_2305_12415.paley3DMatrix`, evaluation lemmas for all eight piecewise branches,
   `{1, -1}` (`unitary ℤ`) entry membership, and slice reduction at $z = \infty$ to the classical
   Paley Type I matrix `FiniteField.paleyTypeIMatrix F`.
2. **Cyclic coordinate symmetry**: invariance of `paley3DFun` under cyclic shifts
   $(x, y, z) \mapsto (y, z, x) \mapsto (z, x, y)$ and of `paley3DMatrix` under `finRotate 3`.
3. **Projective special linear symmetry**: invariance of `paley3DFun` and `paley3DMatrix` under
   determinant-$1$ linear fractional transformations in `GL (Fin 2) F`, `SL(2, F)`, and `PSL(2, F)`
   acting on `OnePoint F`.
4. **Main Hadamard and propriety theorem**: for every finite field `F` of odd characteristic
   (equivalently odd cardinality $q$), `paley3DMatrix F` is a three-dimensional Hadamard matrix of
   order $q + 1$; every $2$-dimensional layer is Hadamard equivalent to `paleyTypeIMatrix F`; and
   `paley3DMatrix F` is proper if and only if $q \equiv 3 \pmod{4}$. Concrete witnesses are given
   for `ZMod 3` (proper of order $4$), `ZMod 5` (improper of order $6$), and `ZMod 13` (improper of
   order $14$).

## Main declarations

- `Papers.arxiv_2305_12415.paley3DFun`, `Papers.arxiv_2305_12415.paley3DMatrix`: the
  three-dimensional Paley function and array over `OnePoint F`, with piecewise evaluation lemmas,
  unitarity membership, and `Papers.arxiv_2305_12415.paley3DFun_apply_infty`.
- `Papers.arxiv_2305_12415.paley3DFun_cyclic_left`,
  `Papers.arxiv_2305_12415.paley3DFun_cyclic_right`,
  `Papers.arxiv_2305_12415.paley3DMatrix_comp_finRotate`: cyclic coordinate shift invariance.
- `Papers.arxiv_2305_12415.paley3DFun_gl_smul_of_det_eq_one`,
  `Papers.arxiv_2305_12415.paley3DFun_sl_smul`,
  `Papers.arxiv_2305_12415.paley3DFun_psl_smul`,
  `Papers.arxiv_2305_12415.paley3DMatrix_psl_smul`: invariance under determinant-$1$ Möbius
  transformations and `PSL(2, F)`.
- `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_of_odd_card`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_iff`,
  `Papers.arxiv_2305_12415.twoDimLayer_paley3DMatrix_isHadamardEquiv`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_of_card_mod_four_eq_one`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix_iff`: the main three-dimensional
  Hadamard and propriety theorems together with necessary and sufficient field conditions.
- `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix_zmod_three`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_zmod_five`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_zmod_five`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_zmod_13`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_zmod_13`: concrete proper and
  improper three-dimensional Hadamard matrices of orders $4$, $6$, and $14$.

## Source correspondence

`main.tex` (`arXiv:2305.12415v2`, Section 2 ):
- Equation : `Papers.arxiv_2305_12415.paley3DFun`,
  `Papers.arxiv_2305_12415.paley3DFun_def`, `Papers.arxiv_2305_12415.paley3DMatrix`,
  `Papers.arxiv_2305_12415.paley3DMatrix_def`, `Papers.arxiv_2305_12415.paley3DMatrix_apply`,
  `Papers.arxiv_2305_12415.paley3DFun_self`, `Papers.arxiv_2305_12415.paley3DFun_eq_left_mid`,
  `Papers.arxiv_2305_12415.paley3DFun_eq_left_right`,
  `Papers.arxiv_2305_12415.paley3DFun_eq_mid_right`,
  `Papers.arxiv_2305_12415.paley3DFun_infty_left`,
  `Papers.arxiv_2305_12415.paley3DFun_infty_mid`,
  `Papers.arxiv_2305_12415.paley3DFun_infty_right`, `Papers.arxiv_2305_12415.paley3DFun_coe`,
  `Papers.arxiv_2305_12415.paley3DFun_mem_unitary`,
  `Papers.arxiv_2305_12415.paley3DMatrix_mem_unitary`,
  `Papers.arxiv_2305_12415.paley3DFun_apply_infty`.
- Lemma : `Papers.arxiv_2305_12415.paley3DFun_cyclic_left`,
  `Papers.arxiv_2305_12415.paley3DFun_cyclic_right`,
  `Papers.arxiv_2305_12415.paley3DMatrix_comp_finRotate`.
- Lemma : `Papers.arxiv_2305_12415.paley3DFun_gl_smul_of_det_eq_one`,
  `Papers.arxiv_2305_12415.paley3DFun_sl_smul`,
  `Papers.arxiv_2305_12415.paley3DFun_psl_smul`,
  `Papers.arxiv_2305_12415.paley3DMatrix_psl_smul`.
- Theorem : `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_of_odd_card`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_iff`,
  `Papers.arxiv_2305_12415.twoDimLayer_paley3DMatrix_isHadamardEquiv`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_of_card_mod_four_eq_one`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix_iff`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paley3DMatrix_zmod_three`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_zmod_five`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_zmod_five`,
  `Papers.arxiv_2305_12415.isHadamardArray_paley3DMatrix_zmod_13`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_paley3DMatrix_zmod_13`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12415

open FiniteField Matrix
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups OnePoint

/-! ### 1. The Three-Dimensional Paley Matrix and Entrywise API -/

section Definition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- Three-argument Paley kernel on the projective line `OnePoint F` over a finite field `F`:
`-1` on the main diagonal `x = y = z`, `1` when exactly two coordinates coincide, and on pairwise
distinct triples `quadraticChar F (z - y)` if `x = ∞`, `quadraticChar F (x - z)` if `y = ∞`,
`quadraticChar F (y - x)` if `z = ∞`, and `quadraticChar F ((x - y) * (y - z) * (z - x))` on finite
points. -/
@[expose]
def paley3DFun (x y z : OnePoint F) : ℤ :=
  if x = y ∧ y = z then -1
  else if x = y ∨ x = z ∨ y = z then 1
  else match x, y, z with
    | ∞, (b : F), (c : F) => quadraticChar F (c - b)
    | (a : F), ∞, (c : F) => quadraticChar F (a - c)
    | (a : F), (b : F), ∞ => quadraticChar F (b - a)
    | (a : F), (b : F), (c : F) => quadraticChar F ((a - b) * (b - c) * (c - a))
    | _, _, _ => 1

/-- Definitional expansion of `Papers.arxiv_2305_12415.paley3DFun`. -/
theorem paley3DFun_def (x y z : OnePoint F) :
    paley3DFun F x y z =
      if x = y ∧ y = z then -1
      else if x = y ∨ x = z ∨ y = z then 1
      else match x, y, z with
        | ∞, (b : F), (c : F) => quadraticChar F (c - b)
        | (a : F), ∞, (c : F) => quadraticChar F (a - c)
        | (a : F), (b : F), ∞ => quadraticChar F (b - a)
        | (a : F), (b : F), (c : F) => quadraticChar F ((a - b) * (b - c) * (c - a))
        | _, _, _ => 1 :=
  rfl

variable (F) in
/-- The three-dimensional Paley array `(Fin 3 → OnePoint F) → ℤ` of order `Fintype.card F + 1` over
a finite field `F`. -/
@[expose]
def paley3DMatrix : (Fin 3 → OnePoint F) → ℤ :=
  fun u ↦ paley3DFun F (u 0) (u 1) (u 2)

/-- Definitional expansion of `Papers.arxiv_2305_12415.paley3DMatrix`. -/
theorem paley3DMatrix_def :
    paley3DMatrix F = fun u ↦ paley3DFun F (u 0) (u 1) (u 2) :=
  rfl

@[simp, grind =]
theorem paley3DMatrix_apply (u : Fin 3 → OnePoint F) :
    paley3DMatrix F u = paley3DFun F (u 0) (u 1) (u 2) :=
  rfl

@[simp, grind =]
theorem paley3DFun_self (x : OnePoint F) : paley3DFun F x x x = -1 := by
  simp [paley3DFun]

@[simp, grind =]
theorem paley3DFun_eq_left_mid {x z : OnePoint F} (h : x ≠ z) : paley3DFun F x x z = 1 := by
  simp [paley3DFun, h]

@[simp, grind =]
theorem paley3DFun_eq_left_right {x y : OnePoint F} (h : x ≠ y) : paley3DFun F x y x = 1 := by
  have hyx : y ≠ x := h.symm
  simp [paley3DFun, h, hyx]

@[simp, grind =]
theorem paley3DFun_eq_mid_right {x y : OnePoint F} (h : x ≠ y) : paley3DFun F x y y = 1 := by
  simp [paley3DFun, h]

@[simp, grind =]
theorem paley3DFun_infty_left {b c : F} (hbc : b ≠ c) :
    paley3DFun F ∞ b c = quadraticChar F (c - b) := by
  have hbc' : (b : OnePoint F) ≠ (c : OnePoint F) := fun h ↦ hbc (OnePoint.coe_eq_coe.mp h)
  simp [paley3DFun, hbc']

@[simp, grind =]
theorem paley3DFun_infty_mid {a c : F} (hac : a ≠ c) :
    paley3DFun F a ∞ c = quadraticChar F (a - c) := by
  have hac' : (a : OnePoint F) ≠ (c : OnePoint F) := fun h ↦ hac (OnePoint.coe_eq_coe.mp h)
  simp [paley3DFun, hac']

@[simp, grind =]
theorem paley3DFun_infty_right {a b : F} (hab : a ≠ b) :
    paley3DFun F a b ∞ = quadraticChar F (b - a) := by
  have hab' : (a : OnePoint F) ≠ (b : OnePoint F) := fun h ↦ hab (OnePoint.coe_eq_coe.mp h)
  simp [paley3DFun, hab']

@[simp, grind =]
theorem paley3DFun_coe {a b c : F} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    paley3DFun F a b c = quadraticChar F ((a - b) * (b - c) * (c - a)) := by
  have hab' : (a : OnePoint F) ≠ (b : OnePoint F) := fun h ↦ hab (OnePoint.coe_eq_coe.mp h)
  have hbc' : (b : OnePoint F) ≠ (c : OnePoint F) := fun h ↦ hbc (OnePoint.coe_eq_coe.mp h)
  have hac' : (a : OnePoint F) ≠ (c : OnePoint F) := fun h ↦ hca (OnePoint.coe_eq_coe.mp h).symm
  simp [paley3DFun, hab', hbc', hac']

/-- Every value of `Papers.arxiv_2305_12415.paley3DFun` lies in `unitary ℤ` (`{1, -1}`). -/
@[simp]
theorem paley3DFun_mem_unitary (x y z : OnePoint F) : paley3DFun F x y z ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  by_cases hxyz : x = y ∧ y = z
  · rcases hxyz with ⟨rfl, rfl⟩; simp
  · by_cases htwo : x = y ∨ x = z ∨ y = z
    · rcases htwo with rfl | rfl | rfl
      · have hxz : x ≠ z := fun h ↦ hxyz ⟨rfl, h⟩
        simp [hxz]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, h.symm⟩
        simp [hxy]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, rfl⟩
        simp [hxy]
    · push Not at htwo
      rcases htwo with ⟨hxy, hxz, hyz⟩
      cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> cases z using OnePoint.rec
      · exact (hxy rfl).elim
      · exact (hxy rfl).elim
      · exact (hxz rfl).elim
      · rename_i b c
        have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
        rw [paley3DFun_infty_left hbc]
        exact quadraticChar_dichotomy (sub_ne_zero.mpr hbc.symm)
      · exact (hyz rfl).elim
      · rename_i a c
        have hac : a ≠ c := fun h ↦ hxz (congrArg OnePoint.some h)
        rw [paley3DFun_infty_mid hac]
        exact quadraticChar_dichotomy (sub_ne_zero.mpr hac)
      · rename_i a b
        have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
        rw [paley3DFun_infty_right hab]
        exact quadraticChar_dichotomy (sub_ne_zero.mpr hab.symm)
      · rename_i a b c
        have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
        have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
        have hca : c ≠ a := fun h ↦ hxz (congrArg OnePoint.some h.symm)
        rw [paley3DFun_coe hab hbc hca]
        refine quadraticChar_dichotomy ?_
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc))
          (sub_ne_zero.mpr hca)

/-- Every entry of `Papers.arxiv_2305_12415.paley3DMatrix` lies in `unitary ℤ` (`{1, -1}`). -/
theorem paley3DMatrix_mem_unitary (u : Fin 3 → OnePoint F) :
    paley3DMatrix F u ∈ unitary ℤ :=
  paley3DFun_mem_unitary (u 0) (u 1) (u 2)

/-- Fixing the third coordinate at `∞` reduces `Papers.arxiv_2305_12415.paley3DFun` to the Paley
Type I matrix `FiniteField.paleyTypeIMatrix F`. -/
@[grind =]
theorem paley3DFun_apply_infty (x y : OnePoint F) :
    paley3DFun F x y ∞ = paleyTypeIMatrix F x y := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · simp
  · simp
  · simp
  · rename_i a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

end Definition

/-! ### 2. Cyclic Coordinate Shift Invariance -/

section CyclicSymmetry

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Left cyclic shift invariance of `Papers.arxiv_2305_12415.paley3DFun`:
`paley3DFun F x y z = paley3DFun F y z x`. -/
theorem paley3DFun_cyclic_left (x y z : OnePoint F) :
    paley3DFun F x y z = paley3DFun F y z x := by
  by_cases hxyz : x = y ∧ y = z
  · rcases hxyz with ⟨rfl, rfl⟩; rfl
  · by_cases htwo : x = y ∨ x = z ∨ y = z
    · rcases htwo with rfl | rfl | rfl
      · have hxz : x ≠ z := fun h ↦ hxyz ⟨rfl, h⟩
        rw [paley3DFun_eq_left_mid hxz, paley3DFun_eq_left_right hxz]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, h.symm⟩
        rw [paley3DFun_eq_left_right hxy, paley3DFun_eq_mid_right hxy.symm]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, rfl⟩
        rw [paley3DFun_eq_mid_right hxy, paley3DFun_eq_left_mid hxy.symm]
    · push Not at htwo
      rcases htwo with ⟨hxy, hxz, hyz⟩
      cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> cases z using OnePoint.rec
      · exact (hxy rfl).elim
      · exact (hxy rfl).elim
      · exact (hxz rfl).elim
      · rename_i b c
        have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
        rw [paley3DFun_infty_left hbc, paley3DFun_infty_right hbc]
      · exact (hyz rfl).elim
      · rename_i a c
        have hac : a ≠ c := fun h ↦ hxz (congrArg OnePoint.some h)
        rw [paley3DFun_infty_mid hac, paley3DFun_infty_left hac.symm]
      · rename_i a b
        have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
        rw [paley3DFun_infty_right hab, paley3DFun_infty_mid hab.symm]
      · rename_i a b c
        have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
        have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
        have hca : c ≠ a := fun h ↦ hxz (congrArg OnePoint.some h.symm)
        rw [paley3DFun_coe hab hbc hca, paley3DFun_coe hbc hca hab]
        congr 1
        ring

/-- Right cyclic shift invariance of `Papers.arxiv_2305_12415.paley3DFun`:
`paley3DFun F x y z = paley3DFun F z x y`. -/
theorem paley3DFun_cyclic_right (x y z : OnePoint F) :
    paley3DFun F x y z = paley3DFun F z x y := by
  rw [paley3DFun_cyclic_left, paley3DFun_cyclic_left]

/-- Invariance of `Papers.arxiv_2305_12415.paley3DMatrix` under cyclic coordinate rotation
`finRotate 3`. -/
theorem paley3DMatrix_comp_finRotate (u : Fin 3 → OnePoint F) :
    paley3DMatrix F (u ∘ finRotate 3) = paley3DMatrix F u := by
  simp only [paley3DMatrix_apply, Function.comp_apply]
  exact (paley3DFun_cyclic_left (u 0) (u 1) (u 2)).symm

end CyclicSymmetry

/-! ### 3. Projective Linear (`PSL(2, F)`) Symmetry -/

section PSLSymmetry

private def liftVec {K : Type*} [Zero K] [One K] (p : OnePoint K) : Fin 2 → K :=
  p.elim ![1, 0] fun a ↦ ![a, 1]

private lemma liftVec_ne_zero {K : Type*} [Zero K] [One K] [NeZero (1 : K)]
    (p : OnePoint K) : liftVec p ≠ 0 := by
  cases p using OnePoint.rec with
  | infty =>
    intro h
    exact one_ne_zero (congrFun h 0)
  | coe a =>
    intro h
    exact one_ne_zero (congrFun h 1)

private lemma equivProjectivization_eq_mk_liftVec {K : Type*} [DivisionRing K] [DecidableEq K]
    (p : OnePoint K) :
    OnePoint.equivProjectivization K p = Projectivization.mk K (liftVec p) (liftVec_ne_zero p) := by
  cases p using OnePoint.rec <;> rfl

private lemma exists_unit_smul_liftVec {K : Type*} [Field K] [DecidableEq K]
    (g : GL (Fin 2) K) (p : OnePoint K) :
    ∃ t : Kˣ, liftVec (g • p) = (t : K) • (g • liftVec p) := by
  have heq := OnePoint.equivProjectivization_smul (g := g) p
  rw [equivProjectivization_eq_mk_liftVec, equivProjectivization_eq_mk_liftVec,
    Projectivization.smul_mk] at heq
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq
  exact ⟨t, ht.symm⟩

private def det2 {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  u 0 * v 1 - u 1 * v 0

private lemma det2_smul_smul {R : Type*} [CommRing R] (s t : R) (u v : Fin 2 → R) :
    det2 (s • u) (t • v) = s * t * det2 u v := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det2_gl_smul {R : Type*} [CommRing R] (g : GL (Fin 2) R) (u v : Fin 2 → R) :
    det2 (g • u) (g • v) = (g : Matrix (Fin 2) (Fin 2) R).det * det2 u v := by
  simp only [det2, Matrix.GeneralLinearGroup.fin_two_smul, Matrix.det_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma paley3DFun_eq_quadraticChar_det2_of_ne {x y z : OnePoint F}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    paley3DFun F x y z =
      quadraticChar F
        (det2 (liftVec x) (liftVec y) * det2 (liftVec y) (liftVec z) *
          det2 (liftVec z) (liftVec x)) := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec <;> cases z using OnePoint.rec
  · exact (hxy rfl).elim
  · exact (hxy rfl).elim
  · exact (hzx.symm rfl).elim
  · rename_i b c
    have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
    rw [paley3DFun_infty_left hbc]
    congr 1
    simp only [liftVec, OnePoint.elim_infty, OnePoint.elim_some, det2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · exact (hyz rfl).elim
  · rename_i a c
    have hac : a ≠ c := fun h ↦ hzx (congrArg OnePoint.some h.symm)
    rw [paley3DFun_infty_mid hac]
    congr 1
    simp only [liftVec, OnePoint.elim_infty, OnePoint.elim_some, det2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rename_i a b
    have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
    rw [paley3DFun_infty_right hab]
    congr 1
    simp only [liftVec, OnePoint.elim_infty, OnePoint.elim_some, det2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rename_i a b c
    have hab : a ≠ b := fun h ↦ hxy (congrArg OnePoint.some h)
    have hbc : b ≠ c := fun h ↦ hyz (congrArg OnePoint.some h)
    have hca : c ≠ a := fun h ↦ hzx (congrArg OnePoint.some h)
    rw [paley3DFun_coe hab hbc hca]
    congr 1
    simp only [liftVec, OnePoint.elim_some, det2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-- Invariance of `Papers.arxiv_2305_12415.paley3DFun` under determinant-`1` linear fractional
transformations `g : GL (Fin 2) F` acting on `OnePoint F`. -/
theorem paley3DFun_gl_smul_of_det_eq_one {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F).det = 1) (x y z : OnePoint F) :
    paley3DFun F (g • x) (g • y) (g • z) = paley3DFun F x y z := by
  have hinj : Function.Injective (g • · : OnePoint F → OnePoint F) := MulAction.injective g
  by_cases hxyz : x = y ∧ y = z
  · rcases hxyz with ⟨rfl, rfl⟩; simp
  · by_cases htwo : x = y ∨ x = z ∨ y = z
    · rcases htwo with rfl | rfl | rfl
      · have hxz : x ≠ z := fun h ↦ hxyz ⟨rfl, h⟩
        rw [paley3DFun_eq_left_mid (hinj.ne hxz), paley3DFun_eq_left_mid hxz]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, h.symm⟩
        rw [paley3DFun_eq_left_right (hinj.ne hxy), paley3DFun_eq_left_right hxy]
      · have hxy : x ≠ y := fun h ↦ hxyz ⟨h, rfl⟩
        rw [paley3DFun_eq_mid_right (hinj.ne hxy), paley3DFun_eq_mid_right hxy]
    · push Not at htwo
      rcases htwo with ⟨hxy, hxz, hyz⟩
      rw [paley3DFun_eq_quadraticChar_det2_of_ne (hinj.ne hxy) (hinj.ne hyz) (hinj.ne hxz.symm),
        paley3DFun_eq_quadraticChar_det2_of_ne hxy hyz hxz.symm]
      obtain ⟨tx, htx⟩ := exists_unit_smul_liftVec g x
      obtain ⟨ty, hty⟩ := exists_unit_smul_liftVec g y
      obtain ⟨tz, htz⟩ := exists_unit_smul_liftVec g z
      rw [htx, hty, htz, det2_smul_smul, det2_smul_smul, det2_smul_smul, det2_gl_smul,
        det2_gl_smul, det2_gl_smul, hg, one_mul, one_mul, one_mul]
      have hscale :
          (tx : F) * ty * det2 (liftVec x) (liftVec y) *
              ((ty : F) * tz * det2 (liftVec y) (liftVec z)) *
              ((tz : F) * tx * det2 (liftVec z) (liftVec x)) =
            ((tx * ty * tz : Fˣ) : F) ^ 2 *
              (det2 (liftVec x) (liftVec y) * det2 (liftVec y) (liftVec z) *
                det2 (liftVec z) (liftVec x)) := by
        push_cast
        ring
      rw [hscale, map_mul, quadraticChar_sq_one' (Units.ne_zero _), one_mul]

/-- Invariance of `Papers.arxiv_2305_12415.paley3DFun` under the action of `SL(2, F)` on
`OnePoint F`. -/
@[simp]
theorem paley3DFun_sl_smul (g : SL(2, F)) (x y z : OnePoint F) :
    paley3DFun F ((g : GL (Fin 2) F) • x) ((g : GL (Fin 2) F) • y) ((g : GL (Fin 2) F) • z) =
      paley3DFun F x y z :=
  paley3DFun_gl_smul_of_det_eq_one (by simp) x y z

/-- Invariance of `Papers.arxiv_2305_12415.paley3DFun` under the action of `PSL(2, F)` on
`OnePoint F`. -/
@[simp]
theorem paley3DFun_psl_smul (g : PSL(2, F)) (x y z : OnePoint F) :
    paley3DFun F (g • x) (g • y) (g • z) = paley3DFun F x y z := by
  induction g using QuotientGroup.induction_on with
  | H γ => simpa only [OnePoint.pslMk_smul] using paley3DFun_sl_smul γ x y z

/-- Invariance of `Papers.arxiv_2305_12415.paley3DMatrix` under the diagonal action of
`PSL(2, F)` on `Fin 3 → OnePoint F`. -/
theorem paley3DMatrix_psl_smul (g : PSL(2, F)) (u : Fin 3 → OnePoint F) :
    paley3DMatrix F (fun i ↦ g • u i) = paley3DMatrix F u :=
  paley3DFun_psl_smul g (u 0) (u 1) (u 2)

end PSLSymmetry

/-! ### 4. Main Three-Dimensional Hadamard and Propriety Theorem -/

section MainTheorem

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_paley3DFun_zero_infty_finite (hF : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, paley3DFun F a b (0 : F) * paley3DFun F a b ∞ = -1 := by
  have hterm : ∀ (a b : F),
      paley3DFun F a b (0 : F) * paley3DFun F a b ∞ =
        quadraticChar F a * quadraticChar F b +
          (if a = 0 then quadraticChar F b else 0) +
          (if b = 0 then quadraticChar F (-a) else 0) -
          (if a = 0 ∧ b = 0 then 1 else 0) := by
    intro a b
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have h0b : ((0 : F) : OnePoint F) ≠ (b : OnePoint F) :=
          fun h ↦ hb0 (OnePoint.coe_eq_coe.mp h).symm
        rw [paley3DFun_eq_left_right h0b, paley3DFun_infty_right (Ne.symm hb0)]
        simp [hb0]
    · by_cases hb0 : b = 0
      · subst hb0
        have ha0' : (a : OnePoint F) ≠ ((0 : F) : OnePoint F) :=
          fun h ↦ ha0 (OnePoint.coe_eq_coe.mp h)
        rw [paley3DFun_eq_mid_right ha0', paley3DFun_infty_right ha0]
        simp [ha0]
      · by_cases hab : a = b
        · subst hab
          have ha0' : (a : OnePoint F) ≠ ((0 : F) : OnePoint F) :=
            fun h ↦ ha0 (OnePoint.coe_eq_coe.mp h)
          rw [paley3DFun_eq_left_mid ha0', paley3DFun_eq_left_mid (OnePoint.coe_ne_infty a)]
          simp only [ha0, and_self, ↓reduceIte, add_zero, sub_zero, mul_one]
          rw [← map_mul, ← sq, quadraticChar_sq_one' ha0]
        · rw [paley3DFun_coe hab hb0 (Ne.symm ha0), paley3DFun_infty_right hab]
          simp only [ha0, hb0, and_self, ↓reduceIte, add_zero, sub_zero]
          have hpoly : ((a - b) * b * (0 - a)) * (b - a) = (a - b) ^ 2 * (a * b) := by ring
          rw [← map_mul, hpoly, map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr hab), one_mul,
            map_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hprod : ∑ a : F, ∑ b : F, quadraticChar F a * quadraticChar F b = 0 := by
    simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hF, mul_zero, Finset.sum_const_zero]
  have ha_zero : ∑ a : F, ∑ b : F, (if a = 0 then quadraticChar F b else 0) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact quadraticChar_sum_zero hF
  have hb_zero : ∑ a : F, ∑ b : F, (if b = 0 then quadraticChar F (-a) else 0) = 0 := by
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hneg : ∑ a : F, quadraticChar F (-a) = ∑ u : F, quadraticChar F u :=
      Equiv.sum_comp (Equiv.neg F) (fun u : F ↦ quadraticChar F u)
    rw [hneg, quadraticChar_sum_zero hF]
  have hcorner : ∑ a : F, ∑ b : F, (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) = 1 := by
    simp [ite_and]
  rw [hprod, ha_zero, hb_zero, hcorner]
  ring

private lemma sum_paley3DFun_zero_infty (hF : ringChar F ≠ 2) :
    ∑ x : OnePoint F, ∑ y : OnePoint F, paley3DFun F x y (0 : F) * paley3DFun F x y ∞ = 0 := by
  simp_rw [OnePoint.sum_onePoint]
  rw [Finset.sum_add_distrib, sum_paley3DFun_zero_infty_finite hF]
  have h_inf_inf : paley3DFun F ∞ ∞ (0 : F) * paley3DFun F ∞ ∞ ∞ = -1 := by
    rw [paley3DFun_eq_left_mid (OnePoint.infty_ne_coe (0 : F)), paley3DFun_self]
    ring
  have h_inf_fin : ∑ b : F, paley3DFun F ∞ b (0 : F) * paley3DFun F ∞ b ∞ = 1 := by
    have hterm : ∀ b : F, paley3DFun F ∞ b (0 : F) * paley3DFun F ∞ b ∞ =
        quadraticChar F (-b) + if b = 0 then 1 else 0 := by
      intro b
      rw [paley3DFun_eq_left_right (OnePoint.infty_ne_coe b), mul_one]
      by_cases hb : b = 0
      · subst hb; simp
      · rw [paley3DFun_infty_left hb]; simp [hb]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hneg : ∑ b : F, quadraticChar F (-b) = ∑ u : F, quadraticChar F u :=
      Equiv.sum_comp (Equiv.neg F) (fun u : F ↦ quadraticChar F u)
    rw [hneg, quadraticChar_sum_zero hF]
    simp
  have h_fin_inf : ∑ a : F, paley3DFun F a ∞ (0 : F) * paley3DFun F a ∞ ∞ = 1 := by
    have hterm : ∀ a : F, paley3DFun F a ∞ (0 : F) * paley3DFun F a ∞ ∞ =
        quadraticChar F a + if a = 0 then 1 else 0 := by
      intro a
      rw [paley3DFun_eq_mid_right (OnePoint.coe_ne_infty a), mul_one]
      by_cases ha : a = 0
      · subst ha; simp
      · rw [paley3DFun_infty_mid ha]; simp [ha]
    simp_rw [hterm, Finset.sum_add_distrib, quadraticChar_sum_zero hF]
    simp
  rw [h_inf_inf, h_inf_fin, h_fin_inf]
  ring

/-- For every finite field `F` of odd characteristic, `Papers.arxiv_2305_12415.paley3DMatrix F`
is a three-dimensional Hadamard array of order `Fintype.card F + 1`. -/
theorem isHadamardArray_paley3DMatrix (hF : ringChar F ≠ 2) :
    Matrix.IsHadamardArray (paley3DMatrix F) := by
  refine Matrix.isHadamardArray_fin_three_of_cyclic
    (fun x y z ↦ paley3DFun_cyclic_left x y z)
    (fun x y z ↦ paley3DFun_mem_unitary x y z)
    (fun a b hab ↦ ?_)
  obtain ⟨g, hdet, rfl, rfl⟩ := OnePoint.exists_smul_zero_infty_eq hab
  let e : OnePoint F ≃ OnePoint F := MulAction.toPerm g
  have hreind :
      (∑ x : OnePoint F, ∑ y : OnePoint F,
        paley3DMatrix F ![x, y, g • ((0 : F) : OnePoint F)] *
          paley3DMatrix F ![x, y, g • (∞ : OnePoint F)]) =
        ∑ x : OnePoint F, ∑ y : OnePoint F,
          paley3DFun F x y (0 : F) * paley3DFun F x y ∞ := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change paley3DFun F (g • x) (g • y) (g • ((0 : F) : OnePoint F)) *
        paley3DFun F (g • x) (g • y) (g • (∞ : OnePoint F)) =
      paley3DFun F x y (0 : F) * paley3DFun F x y ∞
    rw [paley3DFun_gl_smul_of_det_eq_one hdet, paley3DFun_gl_smul_of_det_eq_one hdet]
  rw [hreind]
  exact sum_paley3DFun_zero_infty hF

/-- For every finite field `F` of odd cardinality, `Papers.arxiv_2305_12415.paley3DMatrix F` is
a three-dimensional Hadamard array of order `Fintype.card F + 1`. -/
theorem isHadamardArray_paley3DMatrix_of_odd_card (hF : Odd (Fintype.card F)) :
    Matrix.IsHadamardArray (paley3DMatrix F) := by
  refine isHadamardArray_paley3DMatrix fun hchar ↦ ?_
  have heven := FiniteField.even_card_of_char_two hchar
  rcases hF with ⟨k, hk⟩
  omega

/-- Exact characterization: `Papers.arxiv_2305_12415.paley3DMatrix F` is a three-dimensional
Hadamard array if and only if `ringChar F ≠ 2`. -/
@[simp]
theorem isHadamardArray_paley3DMatrix_iff :
    Matrix.IsHadamardArray (paley3DMatrix F) ↔ ringChar F ≠ 2 := by
  refine ⟨fun hHad hchar ↦ ?_, isHadamardArray_paley3DMatrix⟩
  have hgt : 1 < Fintype.card (OnePoint F) := by
    rw [OnePoint.card_onePoint]
    have := Fintype.one_lt_card (α := F)
    omega
  obtain ⟨k, hk⟩ := hHad.even_card (by decide) hgt
  rw [OnePoint.card_onePoint] at hk
  have heven := FiniteField.even_card_of_char_two hchar
  omega

private lemma slice01_isHadamardEquiv_paleyTypeIMatrix (p : OnePoint F) :
    (Matrix.of fun x y : OnePoint F ↦ paley3DFun F x y p).IsHadamardEquiv (paleyTypeIMatrix F) := by
  obtain ⟨g, hgp⟩ := MulAction.exists_smul_eq PSL(2, F) p (∞ : OnePoint F)
  let e : OnePoint F ≃ OnePoint F := MulAction.toPerm g
  have hsub : (Matrix.of fun x y : OnePoint F ↦ paley3DFun F x y p) =
      (paleyTypeIMatrix F).submatrix e e := by
    ext x y
    change paley3DFun F x y p = paleyTypeIMatrix F (g • x) (g • y)
    rw [← paley3DFun_psl_smul g x y p, hgp, paley3DFun_apply_infty]
  rw [hsub]
  exact Matrix.IsHadamardEquiv.of_submatrix_equiv e e (paleyTypeIMatrix F)

/-- Every `2`-dimensional layer of `Papers.arxiv_2305_12415.paley3DMatrix F` along distinct
coordinate axes `j₁ ≠ j₂` is Hadamard equivalent to the Paley Type I matrix
`FiniteField.paleyTypeIMatrix F`. -/
theorem twoDimLayer_paley3DMatrix_isHadamardEquiv {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂)
    (c : Fin 3 → OnePoint F) :
    (Matrix.twoDimLayer (paley3DMatrix F) j₁ j₂ c).IsHadamardEquiv (paleyTypeIMatrix F) := by
  have h01 : Matrix.twoDimLayer (paley3DMatrix F) 0 1 c =
      Matrix.of fun x y ↦ paley3DFun F x y (c 2) := by
    ext x y; exact Matrix.twoDimLayer_fin_three_01 (paley3DMatrix F) c x y
  have h12 : Matrix.twoDimLayer (paley3DMatrix F) 1 2 c =
      Matrix.of fun x y ↦ paley3DFun F x y (c 0) := by
    ext x y
    rw [Matrix.twoDimLayer_fin_three_12]
    exact paley3DFun_cyclic_left (c 0) x y
  have h20 : Matrix.twoDimLayer (paley3DMatrix F) 2 0 c =
      Matrix.of fun x y ↦ paley3DFun F x y (c 1) := by
    ext x y
    rw [Matrix.twoDimLayer_fin_three_20]
    exact (paley3DFun_cyclic_left x y (c 1)).symm
  match j₁, j₂ with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 =>
    rw [h01]
    exact slice01_isHadamardEquiv_paleyTypeIMatrix (c 2)
  | 0, 2 =>
    rw [← Matrix.twoDimLayer_swap (by decide : (0 : Fin 3) ≠ 2) c, h20]
    exact (slice01_isHadamardEquiv_paleyTypeIMatrix (c 1)).transpose.trans
      isHadamardEquiv_transpose_paleyTypeIMatrix
  | 1, 0 =>
    rw [← Matrix.twoDimLayer_swap (by decide : (1 : Fin 3) ≠ 0) c, h01]
    exact (slice01_isHadamardEquiv_paleyTypeIMatrix (c 2)).transpose.trans
      isHadamardEquiv_transpose_paleyTypeIMatrix
  | 1, 2 =>
    rw [h12]
    exact slice01_isHadamardEquiv_paleyTypeIMatrix (c 0)
  | 2, 0 =>
    rw [h20]
    exact slice01_isHadamardEquiv_paleyTypeIMatrix (c 1)
  | 2, 1 =>
    rw [← Matrix.twoDimLayer_swap (by decide : (2 : Fin 3) ≠ 1) c, h12]
    exact (slice01_isHadamardEquiv_paleyTypeIMatrix (c 0)).transpose.trans
      isHadamardEquiv_transpose_paleyTypeIMatrix

/-- When `Fintype.card F % 4 = 3`, `Papers.arxiv_2305_12415.paley3DMatrix F` is a proper
three-dimensional Hadamard array of order `Fintype.card F + 1`. -/
theorem isProperHadamardArray_paley3DMatrix (hF : Fintype.card F % 4 = 3) :
    Matrix.IsProperHadamardArray (paley3DMatrix F) :=
  Matrix.isProperHadamardArray_of_twoDimLayer (by decide) fun _ _ hlt c ↦
    (twoDimLayer_paley3DMatrix_isHadamardEquiv hlt.ne c).isHadamard
      (isHadamard_paleyTypeIMatrix hF)

/-- Exact characterization: `Papers.arxiv_2305_12415.paley3DMatrix F` is a proper
three-dimensional Hadamard array if and only if `Fintype.card F % 4 = 3`. -/
@[simp]
theorem isProperHadamardArray_paley3DMatrix_iff :
    Matrix.IsProperHadamardArray (paley3DMatrix F) ↔ Fintype.card F % 4 = 3 := by
  refine ⟨fun hProp ↦ ?_, isProperHadamardArray_paley3DMatrix⟩
  have hLayer : (Matrix.twoDimLayer (paley3DMatrix F) 0 1 (fun _ ↦ ∞)).IsHadamard :=
    hProp.twoDimLayer_isHadamard (by decide) (fun _ ↦ ∞)
  have hPaley : (paleyTypeIMatrix F).IsHadamard :=
    (twoDimLayer_paley3DMatrix_isHadamardEquiv (by decide) (fun _ ↦ ∞)).isHadamard_iff.mp hLayer
  exact isHadamard_paleyTypeIMatrix_iff.mp hPaley

/-- Sharpness of `Fintype.card F % 4 = 3` for propriety: when `Fintype.card F % 4 = 1`,
`Papers.arxiv_2305_12415.paley3DMatrix F` is an improper three-dimensional Hadamard array. -/
theorem not_isProperHadamardArray_paley3DMatrix_of_card_mod_four_eq_one
    (hF : Fintype.card F % 4 = 1) :
    ¬ Matrix.IsProperHadamardArray (paley3DMatrix F) := by
  rw [isProperHadamardArray_paley3DMatrix_iff]
  omega

end MainTheorem

/-! ### 5. Concrete Proper and Improper Witnesses (Orders 4, 6, and 14) -/

section ConcreteWitnesses

/-- Concrete order-`4` proper witness: `paley3DMatrix (ZMod 3)` is a proper three-dimensional
Hadamard array. -/
theorem isProperHadamardArray_paley3DMatrix_zmod_three :
    Matrix.IsProperHadamardArray (paley3DMatrix (ZMod 3)) :=
  isProperHadamardArray_paley3DMatrix (by simp)

/-- Concrete order-`6` witness: `paley3DMatrix (ZMod 5)` is a three-dimensional Hadamard array of
order `6`. -/
theorem isHadamardArray_paley3DMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Matrix.IsHadamardArray (paley3DMatrix (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact isHadamardArray_paley3DMatrix (by rw [ZMod.ringChar_zmod_n]; decide)

/-- Concrete order-`6` impropriety witness: `paley3DMatrix (ZMod 5)` is not proper. -/
theorem not_isProperHadamardArray_paley3DMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ Matrix.IsProperHadamardArray (paley3DMatrix (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact not_isProperHadamardArray_paley3DMatrix_of_card_mod_four_eq_one (by simp)

/-- Concrete order-`14` witness: `paley3DMatrix (ZMod 13)` is a three-dimensional Hadamard array of
order `14` (`14 ≡ 2 (mod 4)`). -/
theorem isHadamardArray_paley3DMatrix_zmod_13 :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    Matrix.IsHadamardArray (paley3DMatrix (ZMod 13)) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact isHadamardArray_paley3DMatrix (by rw [ZMod.ringChar_zmod_n]; decide)

/-- Concrete order-`14` impropriety witness: `paley3DMatrix (ZMod 13)` is not proper. -/
theorem not_isProperHadamardArray_paley3DMatrix_zmod_13 :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    ¬ Matrix.IsProperHadamardArray (paley3DMatrix (ZMod 13)) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact not_isProperHadamardArray_paley3DMatrix_of_card_mod_four_eq_one (by simp)

end ConcreteWitnesses

end Papers.arxiv_2305_12415
