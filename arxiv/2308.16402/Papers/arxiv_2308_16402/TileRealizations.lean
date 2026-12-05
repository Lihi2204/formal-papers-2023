module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "GDD type Spanning Bipartite Block Designs", arXiv:2308.16402,
   https://arxiv.org/abs/2308.16402. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrix
public import PaperLib.Combinatorics.BlockDesign.GeometricGDD
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Papers.arxiv_2308_16402.Basic
public import Papers.arxiv_2308_16402.TileConstruction

import PaperLib.Combinatorics.BlockDesign.DifferenceSet
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Tile-Pasting Realizations (`𝔽₂³` Example and Table 1 Prime-Power BIBDs)

Formalization of Sections 4.3–4.4 of Shoko Chisaki, Ryoh Fuji-Hara, and Nobuko Miyamoto,
*"GDD type Spanning Bipartite Block Designs"* (`arXiv:2308.16402`): the explicit $64 \times 56$
shifted $\mathbb{F}_2^3$ construction (`Example 4.3`), and the prime-power BIBD corollary with
concrete realizations from Table 1 (`PG(2, 3)`, `PG(2, 5)`, `PG(2, 8)`, Fano shifted spanning
design, Paley quadratic-residue designs, seven copies of the Fano plane, and parameter
verification for all 27 table entries).

## Main declarations

- `Papers.arxiv_2308_16402.ex4Incidence`, `Papers.arxiv_2308_16402.ex4DiffMatrix`,
  `Papers.arxiv_2308_16402.isRLambdaDesign_ex4Incidence`,
  `Papers.arxiv_2308_16402.isDifferenceMatrix_ex4DiffMatrix`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBD_ex4DesignMatrix`,
  `Papers.arxiv_2308_16402.ex4DesignMatrix_transpose_mul`: explicit $(4, 2)$-design and shifted
  $\mathbb{F}_8$ difference matrix yielding a $64 \times 56$ GDD-type $\mathrm{SBBD}$.
- `Papers.arxiv_2308_16402.exists_isGDDTypeSBBDStar_of_isBIBD_primePow`,
  `Papers.arxiv_2308_16402.isGDDTypeSBBD_fanoShifted`,
  `Papers.arxiv_2308_16402.exists_isGDDTypeSBBDStar_pgTwo`,
  `Papers.arxiv_2308_16402.exists_isGDDTypeSBBDStar_paley_of_primePow`,
  `Papers.arxiv_2308_16402.exists_isGDDTypeSBBDStar_fanoSevenCopies`,
  `Papers.arxiv_2308_16402.tablePrimeBIBDParams_valid`: prime-power BIBD corollary, concrete
  Table 1 realizations, and validation of all 27 parameter tuples.

## Source correspondence

- `GDD-SBBD.tex` (`arXiv:2308.16402`, Section 4):
  - Lines 493–613: `ex4Blocks`, `ex4Incidence`,
    `isRLambdaDesign_ex4Incidence`, `ex4DiffMatrix`, `ex4DiffMatrix_eq_literal`,
    `isDifferenceMatrix_ex4DiffMatrix`, `isGDDTypeSBBD_ex4DesignMatrix`,
    `ex4DesignMatrix_transpose_mul`.
  - Lines 615–664: `exists_isGDDTypeSBBDStar_of_isBIBD_primePow`,
    `fanoShiftedDM`, `isGDDTypeSBBD_fanoShifted`, `isSymmetricBIBD_pgTwo`,
    `exists_isGDDTypeSBBDStar_pgTwo`, `exists_isGDDTypeSBBDStar_pgTwo_three`,
    `exists_isGDDTypeSBBDStar_pgTwo_five`, `exists_isGDDTypeSBBDStar_pgTwo_eight`,
    `exists_isGDDTypeSBBDStar_paley_of_primePow`, `paley_tablePrimeBIBD_orders`,
    `exists_isGDDTypeSBBDStar_fanoSevenCopies`, `tablePrimeBIBDParams`,
    `tablePrimeBIBDParams_valid`.

## Formalization Notes

- **Section 4.4 prime-power BIBD remark (`GDD-SBBD.tex`, lines 615–616; see
  `README.md#formalization-notes` §1)**:
  Pasting a $(v, b, r, k, \lambda)$-BIBD of prime-power block count $b$ with an arbitrary
  $(b, b; 1)$-difference matrix yields a GDD-type $\mathrm{SBBD}^*(b, v, b^2;
  (br, b\lambda, r^2, r^2))$ in general (`exists_isGDDTypeSBBDStar_of_isBIBD_primePow`), because the
  unshifted multiplication table over $\mathbb{F}_b$ has an all-zero row
  (`erratum1_counterexample_row_repetition` in `TileConstruction.lean`). Full spanning
  (`IsGDDTypeSBBD`) holds once column shifts are chosen so every row of $D$ has strictly more than
  $b - r$ distinct entries (demonstrated explicitly for the $(7, 7, 3, 3, 1)$ Fano plane with
  shifts `[0, 3, 6, 3, 3, 5, 3]` in `isGDDTypeSBBD_fanoShifted`).
-/

@[expose] public section

open scoped Matrix Kronecker LinearAlgebra.Projectivization

namespace Papers.arxiv_2308_16402

/-! ### Section 4.3: Explicit `64 × 56` Realization over `𝔽₂³` -/

section ExampleFourThree

/-- Coordinate vector `(a, b, c)` in `Fin 3 → ZMod 2`. -/
def vec3 (a b c : ZMod 2) : Fin 3 → ZMod 2
  | 0 => a
  | 1 => b
  | _ => c

/-- Definitional unfolding of `vec3`. -/
lemma vec3_def (a b c : ZMod 2) :
    vec3 a b c = fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | _ => c := rfl

/-- Coordinate evaluation of `vec3` at `0, 1, 2`. -/
@[simp, grind =]
lemma vec3_zero (a b c : ZMod 2) : vec3 a b c 0 = a := rfl

/-- Coordinate evaluation of `vec3` at `1`. -/
@[simp, grind =]
lemma vec3_one (a b c : ZMod 2) : vec3 a b c 1 = b := rfl

/-- Coordinate evaluation of `vec3` at `2`. -/
@[simp, grind =]
lemma vec3_two (a b c : ZMod 2) : vec3 a b c 2 = c := rfl

private lemma vec3_eta (x : Fin 3 → ZMod 2) : x = vec3 (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> rfl

/-- Explicit `(4, 2)`-design on `7` points and `8` blocks indexed by `Fin 3 → ZMod 2`. -/
def ex4Blocks (x : Fin 3 → ZMod 2) : Finset (Fin 7) :=
  match x 0 == 1, x 1 == 1, x 2 == 1 with
  | false, false, false => {1, 3, 5}
  | false, false, true => {0, 3, 4}
  | false, true, false => {2, 3, 6}
  | false, true, true => {0, 1, 2}
  | true, false, false => {1, 4, 6}
  | true, false, true => {0, 5, 6}
  | true, true, false => {2, 4, 5}
  | true, true, true => Finset.univ

/-- Definitional unfolding of `ex4Blocks`. -/
lemma ex4Blocks_def (x : Fin 3 → ZMod 2) :
    ex4Blocks x =
      (match x 0 == 1, x 1 == 1, x 2 == 1 with
      | false, false, false => {1, 3, 5}
      | false, false, true => {0, 3, 4}
      | false, true, false => {2, 3, 6}
      | false, true, true => {0, 1, 2}
      | true, false, false => {1, 4, 6}
      | true, false, true => {0, 5, 6}
      | true, true, false => {2, 4, 5}
      | true, true, true => Finset.univ) := rfl

/-- Every block of `ex4Blocks` is nonempty. -/
lemma ex4Blocks_nonempty (x : Fin 3 → ZMod 2) : (ex4Blocks x).Nonempty := by
  have h : ∀ a b c : ZMod 2, (ex4Blocks (vec3 a b c)).Nonempty := by decide
  rw [vec3_eta x]
  exact h _ _ _

/-- Block-point incidence matrix of `ex4Blocks` over `Fin 3 → ZMod 2` and `Fin 7`. -/
noncomputable def ex4Incidence : Matrix (Fin 3 → ZMod 2) (Fin 7) ℝ :=
  BlockDesign.incidenceMatrix ex4Blocks

/-- Definitional unfolding of `ex4Incidence`. -/
lemma ex4Incidence_def : ex4Incidence = BlockDesign.incidenceMatrix ex4Blocks := rfl

/-- Entrywise evaluation of `ex4Incidence`. -/
@[simp, grind =]
lemma ex4Incidence_apply (x : Fin 3 → ZMod 2) (v : Fin 7) :
    ex4Incidence x v = if v ∈ ex4Blocks x then (1 : ℝ) else 0 :=
  BlockDesign.incidenceMatrix_apply ex4Blocks x v

private lemma card_pointPencil_eq_filter' {P B : Type*} [Fintype B] [DecidableEq P]
    (blocks : B → Finset P) (v : P) :
    (BlockIncidence.pointPencil blocks v).card =
      (Finset.univ.filter fun b : B ↦ v ∈ blocks b).card := by
  classical
  congr 1
  ext l
  simp [BlockIncidence.mem_pointPencil]

private lemma card_filter_vec_eq_prod {p : (Fin 3 → ZMod 2) → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun t : ZMod 2 × ZMod 2 × ZMod 2 ↦ p (vec3 t.1 t.2.1 t.2.2)).card := by
  refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hx2 := hx.2
    rwa [← vec3_eta x]
  · intro x₁ _ x₂ _ heq
    injection heq with h0 h12
    injection h12 with h1 h2
    ext i
    fin_cases i <;> assumption
  · rintro ⟨a, b, c⟩ ht
    rw [Finset.mem_filter] at ht
    exact ⟨vec3 a b c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩

/-- `ex4Incidence` is a `(4, 2)`-design on `7` points and `8` blocks. -/
theorem isRLambdaDesign_ex4Incidence : BlockDesign.IsRLambdaDesign ex4Incidence 4 2 := by
  refine BlockDesign.isRLambdaDesign_incidenceMatrix_of_blocks (fun v ↦ ?_) (fun u v huv ↦ ?_)
  · rw [card_pointPencil_eq_filter', card_filter_vec_eq_prod]
    have hdeg : ∀ v : Fin 7,
        (Finset.univ.filter fun t : ZMod 2 × ZMod 2 × ZMod 2 ↦
          v ∈ ex4Blocks (vec3 t.1 t.2.1 t.2.2)).card = 4 := by
      fin_cases v <;> decide
    exact hdeg v
  · rw [card_filter_vec_eq_prod]
    have hpair : ∀ u v : Fin 7, u ≠ v →
        (Finset.univ.filter fun t : ZMod 2 × ZMod 2 × ZMod 2 ↦
          u ∈ ex4Blocks (vec3 t.1 t.2.1 t.2.2) ∧
          v ∈ ex4Blocks (vec3 t.1 t.2.1 t.2.2)).card = 2 := by
      intro u v huv
      fin_cases u <;> revert v huv <;> decide
    exact hpair u v huv

/-- Multiplication on `Fin 3 → ZMod 2` representing $\mathbb{F}_2[X]/(X^3 + X + 1)$. -/
def gf8Mul (a b : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  vec3 (a 0 * b 0 + a 1 * b 2 + a 2 * b 1)
    (a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2)
    (a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2)

/-- Definitional unfolding of `gf8Mul`. -/
lemma gf8Mul_def (a b : Fin 3 → ZMod 2) :
    gf8Mul a b = vec3 (a 0 * b 0 + a 1 * b 2 + a 2 * b 1)
      (a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2)
      (a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2) := rfl

/-- Standard binary ordering `Fin 8 → (Fin 3 → ZMod 2)` from `(0, 0, 0)` to `(1, 1, 1)`. -/
def ex4Basis (i : Fin 8) : Fin 3 → ZMod 2 :=
  vec3 (i.val % 2 : ℕ) ((i.val / 2) % 2 : ℕ) (i.val / 4 : ℕ)

/-- Definitional unfolding of `ex4Basis`. -/
lemma ex4Basis_def (i : Fin 8) :
    ex4Basis i = vec3 (i.val % 2 : ℕ) ((i.val / 2) % 2 : ℕ) (i.val / 4 : ℕ) := rfl

/-- Column shifts `[0, 0, 0, 0, 0, (1, 0, 0), (1, 1, 0), (1, 0, 1)]` applied to the $\mathbb{F}_8$
multiplication table. -/
def ex4ColShift : Fin 8 → (Fin 3 → ZMod 2)
  | 5 => vec3 1 0 0
  | 6 => vec3 1 1 0
  | 7 => vec3 1 0 1
  | _ => 0

/-- Definitional unfolding of `ex4ColShift`. -/
lemma ex4ColShift_def :
    ex4ColShift = fun j : Fin 8 ↦ match j with
      | 5 => vec3 1 0 0
      | 6 => vec3 1 1 0
      | 7 => vec3 1 0 1
      | _ => 0 := rfl

/-- Evaluation of `ex4ColShift` at `j : Fin 8`. -/
@[simp, grind =]
lemma ex4ColShift_apply (j : Fin 8) :
    ex4ColShift j = match j with
      | 5 => vec3 1 0 0
      | 6 => vec3 1 1 0
      | 7 => vec3 1 0 1
      | _ => 0 := rfl

/-- Private finite field of order `8` modeled as `Fin 3 → ZMod 2` modulo $X^3 + X + 1$. -/
@[ext]
private structure F8 where
  toVec : Fin 3 → ZMod 2

private instance : DecidableEq F8 :=
  fun a b ↦ decidable_of_iff (a.toVec = b.toVec) F8.ext_iff.symm

private instance : Fintype F8 :=
  Fintype.ofEquiv (Fin 3 → ZMod 2)
    { toFun := F8.mk
      invFun := F8.toVec
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private def f8Zero : F8 := ⟨0⟩
private def f8One : F8 := ⟨vec3 1 0 0⟩
private def f8Add (a b : F8) : F8 := ⟨a.toVec + b.toVec⟩
private def f8Neg (a : F8) : F8 := ⟨-a.toVec⟩
private def f8Mul (a b : F8) : F8 := ⟨gf8Mul a.toVec b.toVec⟩
private def f8Inv (a : F8) : F8 :=
  match a.toVec 0 == 1, a.toVec 1 == 1, a.toVec 2 == 1 with
  | false, false, false => ⟨0⟩
  | true, false, false => ⟨vec3 1 0 0⟩
  | false, true, false => ⟨vec3 1 0 1⟩
  | true, true, false => ⟨vec3 0 1 1⟩
  | false, false, true => ⟨vec3 1 1 1⟩
  | true, false, true => ⟨vec3 0 1 0⟩
  | false, true, true => ⟨vec3 1 1 0⟩
  | true, true, true => ⟨vec3 0 0 1⟩

private instance : Zero F8 := ⟨f8Zero⟩
private instance : One F8 := ⟨f8One⟩
private instance : Add F8 := ⟨f8Add⟩
private instance : Neg F8 := ⟨f8Neg⟩
private instance : Mul F8 := ⟨f8Mul⟩
private instance : Inv F8 := ⟨f8Inv⟩

private lemma f8_left_distrib :
    ∀ a b c : F8, f8Mul a (f8Add b c) = f8Add (f8Mul a b) (f8Mul a c) := by
  decide

private lemma f8_right_distrib :
    ∀ a b c : F8, f8Mul (f8Add a b) c = f8Add (f8Mul a c) (f8Mul b c) := by
  decide

private lemma f8_zero_mul : ∀ a : F8, f8Mul f8Zero a = f8Zero := by decide
private lemma f8_mul_zero : ∀ a : F8, f8Mul a f8Zero = f8Zero := by decide
private lemma f8_mul_assoc : ∀ a b c : F8, f8Mul (f8Mul a b) c = f8Mul a (f8Mul b c) := by decide
private lemma f8_one_mul : ∀ a : F8, f8Mul f8One a = a := by decide
private lemma f8_mul_one : ∀ a : F8, f8Mul a f8One = a := by decide
private lemma f8_mul_comm : ∀ a b : F8, f8Mul a b = f8Mul b a := by decide
private lemma f8_mul_inv_cancel : ∀ a : F8, a ≠ f8Zero → f8Mul a (f8Inv a) = f8One := by decide

private instance : Field F8 where
  add_assoc a b c := by ext i; exact add_assoc (a.toVec i) (b.toVec i) (c.toVec i)
  zero_add a := by ext i; exact zero_add (a.toVec i)
  add_zero a := by ext i; exact add_zero (a.toVec i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.toVec i)
  add_comm a b := by ext i; exact add_comm (a.toVec i) (b.toVec i)
  left_distrib := f8_left_distrib
  right_distrib := f8_right_distrib
  zero_mul := f8_zero_mul
  mul_zero := f8_mul_zero
  mul_assoc := f8_mul_assoc
  one_mul := f8_one_mul
  mul_one := f8_mul_one
  mul_comm := f8_mul_comm
  exists_pair_ne := ⟨f8Zero, f8One, by decide⟩
  mul_inv_cancel := f8_mul_inv_cancel
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

private def f8AddEquiv : F8 ≃+ (Fin 3 → ZMod 2) where
  toFun := F8.toVec
  invFun := F8.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def fin8ToF8 : Fin 8 ≃ F8 where
  toFun i := ⟨ex4Basis i⟩
  invFun a := ⟨(a.toVec 0).val + 2 * (a.toVec 1).val + 4 * (a.toVec 2).val, by
    have h0 : (a.toVec 0).val < 2 := ZMod.val_lt _
    have h1 : (a.toVec 1).val < 2 := ZMod.val_lt _
    have h2 : (a.toVec 2).val < 2 := ZMod.val_lt _
    omega⟩
  left_inv := by decide
  right_inv := by decide

/-- The `(8, 8; 1)`-difference matrix over `Fin 3 → ZMod 2` obtained from the multiplication
table of $\mathbb{F}_{2^3} \cong \mathbb{F}_2[X]/(X^3 + X + 1)$ by adding `(1, 0, 0)`,
`(1, 1, 0)`, and `(1, 0, 1)` to columns `5`, `6`, and `7` (1-indexed columns `6`, `7`, and `8`). -/
def ex4DiffMatrix : Matrix (Fin 8) (Fin 8) (Fin 3 → ZMod 2) :=
  Matrix.of fun i j ↦ gf8Mul (ex4Basis i) (ex4Basis j) + ex4ColShift j

/-- Definitional unfolding of `ex4DiffMatrix`. -/
lemma ex4DiffMatrix_def :
    ex4DiffMatrix = Matrix.of fun i j ↦ gf8Mul (ex4Basis i) (ex4Basis j) + ex4ColShift j := rfl

/-- Entrywise evaluation of `ex4DiffMatrix`. -/
@[simp, grind =]
lemma ex4DiffMatrix_apply (i j : Fin 8) :
    ex4DiffMatrix i j = gf8Mul (ex4Basis i) (ex4Basis j) + ex4ColShift j := rfl

/-- Literal matrix entries of the shifted difference matrix. -/
def ex4DiffMatrixLiteral : Matrix (Fin 8) (Fin 8) (Fin 3 → ZMod 2) :=
  let r (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Fin 3 → ZMod 2) : Fin 8 → (Fin 3 → ZMod 2)
    | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | 6 => c₆ | 7 => c₇
  Matrix.of fun i j ↦ match i with
    | 0 => r (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
             (vec3 0 0 0) (vec3 1 0 0) (vec3 1 1 0) (vec3 1 0 1) j
    | 1 => r (vec3 0 0 0) (vec3 1 0 0) (vec3 0 1 0) (vec3 1 1 0)
             (vec3 0 0 1) (vec3 0 0 1) (vec3 1 0 1) (vec3 0 1 0) j
    | 2 => r (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1) (vec3 0 1 1)
             (vec3 1 1 0) (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0) j
    | 3 => r (vec3 0 0 0) (vec3 1 1 0) (vec3 0 1 1) (vec3 1 0 1)
             (vec3 1 1 1) (vec3 1 0 1) (vec3 0 1 0) (vec3 1 1 1) j
    | 4 => r (vec3 0 0 0) (vec3 0 0 1) (vec3 1 1 0) (vec3 1 1 1)
             (vec3 0 1 1) (vec3 1 1 0) (vec3 0 1 1) (vec3 0 0 1) j
    | 5 => r (vec3 0 0 0) (vec3 1 0 1) (vec3 1 0 0) (vec3 0 0 1)
             (vec3 0 1 0) (vec3 0 1 1) (vec3 0 0 0) (vec3 1 1 0) j
    | 6 => r (vec3 0 0 0) (vec3 0 1 1) (vec3 1 1 1) (vec3 1 0 0)
             (vec3 1 0 1) (vec3 0 1 0) (vec3 1 0 0) (vec3 1 0 0) j
    | 7 => r (vec3 0 0 0) (vec3 1 1 1) (vec3 1 0 1) (vec3 0 1 0)
             (vec3 1 0 0) (vec3 1 1 1) (vec3 1 1 1) (vec3 0 1 1) j

/-- Definitional unfolding of `ex4DiffMatrixLiteral`. -/
lemma ex4DiffMatrixLiteral_def :
    ex4DiffMatrixLiteral =
      let r (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Fin 3 → ZMod 2) : Fin 8 → (Fin 3 → ZMod 2)
        | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | 6 => c₆ | 7 => c₇
      Matrix.of fun i j ↦ match i with
        | 0 => r (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0) (vec3 0 0 0)
                 (vec3 0 0 0) (vec3 1 0 0) (vec3 1 1 0) (vec3 1 0 1) j
        | 1 => r (vec3 0 0 0) (vec3 1 0 0) (vec3 0 1 0) (vec3 1 1 0)
                 (vec3 0 0 1) (vec3 0 0 1) (vec3 1 0 1) (vec3 0 1 0) j
        | 2 => r (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1) (vec3 0 1 1)
                 (vec3 1 1 0) (vec3 0 0 0) (vec3 0 0 1) (vec3 0 0 0) j
        | 3 => r (vec3 0 0 0) (vec3 1 1 0) (vec3 0 1 1) (vec3 1 0 1)
                 (vec3 1 1 1) (vec3 1 0 1) (vec3 0 1 0) (vec3 1 1 1) j
        | 4 => r (vec3 0 0 0) (vec3 0 0 1) (vec3 1 1 0) (vec3 1 1 1)
                 (vec3 0 1 1) (vec3 1 1 0) (vec3 0 1 1) (vec3 0 0 1) j
        | 5 => r (vec3 0 0 0) (vec3 1 0 1) (vec3 1 0 0) (vec3 0 0 1)
                 (vec3 0 1 0) (vec3 0 1 1) (vec3 0 0 0) (vec3 1 1 0) j
        | 6 => r (vec3 0 0 0) (vec3 0 1 1) (vec3 1 1 1) (vec3 1 0 0)
                 (vec3 1 0 1) (vec3 0 1 0) (vec3 1 0 0) (vec3 1 0 0) j
        | 7 => r (vec3 0 0 0) (vec3 1 1 1) (vec3 1 0 1) (vec3 0 1 0)
                 (vec3 1 0 0) (vec3 1 1 1) (vec3 1 1 1) (vec3 0 1 1) j := rfl

/-- Equivalence between `ex4DiffMatrix` and the explicit entry table `ex4DiffMatrixLiteral`. -/
theorem ex4DiffMatrix_eq_literal : ex4DiffMatrix = ex4DiffMatrixLiteral := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- `ex4DiffMatrix` is an `(8, 8; 1)`-difference matrix over `Fin 3 → ZMod 2`. -/
theorem isDifferenceMatrix_ex4DiffMatrix : ex4DiffMatrix.IsDifferenceMatrix 1 := by
  have hmul : (Matrix.of ((· * ·) : F8 → F8 → F8)).IsDifferenceMatrix 1 :=
    Matrix.isDifferenceMatrix_mul_of_divisionRing F8
  have hsub : ((Matrix.of ((· * ·) : F8 → F8 → F8)).submatrix fin8ToF8 fin8ToF8).IsDifferenceMatrix
      1 :=
    hmul.submatrix fin8ToF8 fin8ToF8.injective
  have hmap : (((Matrix.of ((· * ·) : F8 → F8 → F8)).submatrix fin8ToF8 fin8ToF8).map
      f8AddEquiv).IsDifferenceMatrix 1 :=
    isDifferenceMatrix_map_addEquiv hsub f8AddEquiv
  exact hmap.add_colFun ex4ColShift

private lemma ex4ColShift_eq_zero_of_mem :
    ∀ j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), ex4ColShift j = 0 := by
  decide

/-- The `64 × 56` design matrix `Matrix.pasteTiles ex4Incidence ex4DiffMatrix` is a GDD-type
$\mathrm{SBBD}(8, 7, 64; (32, 16, 16, 16))$. -/
theorem isGDDTypeSBBD_ex4DesignMatrix :
    IsGDDTypeSBBD (Matrix.pasteTiles ex4Incidence ex4DiffMatrix) 32 16 16 16 := by
  have hcard : Fintype.card (Fin 3 → ZMod 2) = 8 := by decide
  have hsbbd : IsGDDTypeSBBDStar (Matrix.pasteTiles ex4Incidence ex4DiffMatrix) 32 16 16 16 := by
    simpa [hcard] using pasteTiles_isGDDTypeSBBDStar isRLambdaDesign_ex4Incidence
      isDifferenceMatrix_ex4DiffMatrix
  refine ⟨⟨hsbbd.1, ?_⟩, rfl⟩
  rw [isSpanningDesignMatrix_iff_of_isZeroOne
    (Matrix.isZeroOneMatrix_pasteTiles isRLambdaDesign_ex4Incidence.isZeroOne ex4DiffMatrix)]
  refine ⟨fun ⟨i, e⟩ j ↦ ?_, fun ⟨i, e⟩ v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := ex4Blocks_nonempty (e + ex4DiffMatrix i j)
    exact ⟨v, by simp only [Matrix.pasteTiles_apply, ex4Incidence_apply, hv, ↓reduceIte]⟩
  · by_cases hi : i = 0
    · subst hi
      have h0 : ∀ (a b c : ZMod 2) (v : Fin 7),
          v ∈ ex4Blocks (vec3 a b c + ex4DiffMatrix 0 0) ∨
          v ∈ ex4Blocks (vec3 a b c + ex4DiffMatrix 0 5) ∨
          v ∈ ex4Blocks (vec3 a b c + ex4DiffMatrix 0 6) ∨
          v ∈ ex4Blocks (vec3 a b c + ex4DiffMatrix 0 7) := by
        decide
      have h0e := h0 (e 0) (e 1) (e 2) v
      rw [← vec3_eta e] at h0e
      rcases h0e with h | h | h | h
      · exact ⟨0, by simp only [Matrix.pasteTiles_apply, ex4Incidence_apply, h, ↓reduceIte]⟩
      · exact ⟨5, by simp only [Matrix.pasteTiles_apply, ex4Incidence_apply, h, ↓reduceIte]⟩
      · exact ⟨6, by simp only [Matrix.pasteTiles_apply, ex4Incidence_apply, h, ↓reduceIte]⟩
      · exact ⟨7, by simp only [Matrix.pasteTiles_apply, ex4Incidence_apply, h, ↓reduceIte]⟩
    · have hi0 : fin8ToF8 i ≠ 0 := fun hz ↦ hi (fin8ToF8.injective (by
        have h0' : fin8ToF8 0 = 0 := by ext k; fin_cases k <;> decide
        exact hz.trans h0'.symm))
      let S : Finset (Fin 3 → ZMod 2) :=
        ({0, 1, 2, 3, 4} : Finset (Fin 8)).image (fun j ↦ e + ex4DiffMatrix i j)
      have hinj : ∀ j₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
          ∀ j₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
          e + ex4DiffMatrix i j₁ = e + ex4DiffMatrix i j₂ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hc₁ : ex4ColShift j₁ = 0 := ex4ColShift_eq_zero_of_mem j₁ hj₁
        have hc₂ : ex4ColShift j₂ = 0 := ex4ColShift_eq_zero_of_mem j₂ hj₂
        have hmul_eq : fin8ToF8 i * fin8ToF8 j₁ = fin8ToF8 i * fin8ToF8 j₂ := by
          have heq' := add_left_cancel heq
          simp only [ex4DiffMatrix_apply, hc₁, hc₂, add_zero] at heq'
          exact F8.ext heq'
        exact fin8ToF8.injective (mul_left_cancel₀ hi0 hmul_eq)
      have hS_card : 4 < S.card := by
        rw [Finset.card_image_of_injOn hinj]
        decide
      let Z : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun x ↦ ex4Incidence x v = 0
      let O : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun x ↦ ex4Incidence x v = 1
      have hO_card : O.card = 4 := by
        have hsum : ∑ x : Fin 3 → ZMod 2, ex4Incidence x v = (O.card : ℝ) := by
          have hterm : ∀ x, ex4Incidence x v = if x ∈ O then (1 : ℝ) else 0 := fun x ↦ by
            by_cases hx : v ∈ ex4Blocks x
            · have hmem : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩
              simp [hx, hmem]
            · have hnot : x ∉ O := fun hm ↦ by
                have hm1 := (Finset.mem_filter.mp hm).2
                simp [hx] at hm1
              simp [hx, hnot]
          simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hcol := isRLambdaDesign_ex4Incidence.col_sum v
        rw [hsum] at hcol
        exact Nat.cast_injective hcol
      have hZ_card : Z.card = 4 := by
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 3 → ZMod 2))) (p := fun x ↦ ex4Incidence x v = 1)
        have hZ_eq : Z = Finset.univ.filter (fun x ↦ ¬ ex4Incidence x v = 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
          rcases isRLambdaDesign_ex4Incidence.isZeroOne x v with hval | hval
          · rw [hval]; simp
          · rw [hval]; simp
        rw [← hZ_eq, Finset.card_univ, hcard] at hsplit
        change O.card + Z.card = 8 at hsplit
        omega
      have hnot : ¬ S ⊆ Z := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨x, hxS, hxZ⟩ := Finset.not_subset.mp hnot
      rw [Finset.mem_image] at hxS
      obtain ⟨j, _, rfl⟩ := hxS
      have hne0 : ex4Incidence (e + ex4DiffMatrix i j) v ≠ 0 := fun h0 ↦
        hxZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact ⟨j,
        (isRLambdaDesign_ex4Incidence.isZeroOne (e + ex4DiffMatrix i j) v).resolve_left hne0⟩

/-- Exact Kronecker formula for the $56 \times 56$ information matrix of
`Matrix.pasteTiles ex4Incidence ex4DiffMatrix`. -/
theorem ex4DesignMatrix_transpose_mul :
    (Matrix.pasteTiles ex4Incidence ex4DiffMatrix)ᵀ *
        Matrix.pasteTiles ex4Incidence ex4DiffMatrix =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ
          ((16 : ℝ) • 1 + (16 : ℝ) • AssociationScheme.allOnes (Fin 7) ℝ) +
        (AssociationScheme.allOnes (Fin 8) ℝ - 1) ⊗ₖ
          ((16 : ℝ) • AssociationScheme.allOnes (Fin 7) ℝ) := by
  have hk := isGDDTypeSBBD_ex4DesignMatrix.1.1.transpose_mul_eq_kronecker
  rw [hk]
  norm_num

end ExampleFourThree

/-! ### Section 4.4: Prime-Power BIBD Corollary and Table 1 Realizations -/

section PrimePowerBIBDs

/-- Any indexed `(v, k, lam)`-BIBD with `2 ≤ k`, `(k - 1) * r = (v - 1) * lam`, and prime-power
block count `b = Fintype.card B` can be pasted with a `(b, b; 1)`-difference matrix over an
abelian group `E` of order `b` to form a GDD-type `SBBD*(b, v, b^2; (b * r, b * lam, r^2, r^2))`.
-/
theorem exists_isGDDTypeSBBDStar_of_isBIBD_primePow {P B : Type*} [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k lam b r : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k lam) (hk : 2 ≤ k)
    (hb : Fintype.card B = b) (hb_pp : IsPrimePow b) (hr : (k - 1) * r = (v - 1) * lam) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (eB : E ≃ B) (D : Matrix (Fin b) (Fin b) E),
      Fintype.card E = b ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar (Matrix.pasteTiles (BlockDesign.incidenceMatrix (blocks ∘ eB)) D)
          (b * r) (b * lam) (r ^ 2) (r ^ 2) := by
  classical
  obtain ⟨E, _, _, D, hcardE, hDM⟩ := Matrix.exists_isDifferenceMatrix_of_isPrimePow hb_pp
  let eB : E ≃ B := Fintype.equivOfCardEq (hcardE.trans hb.symm)
  have hB' : BlockIncidence.IsBIBD (blocks ∘ eB) v k lam :=
    (BlockIncidence.equiv_isBIBD_comp_iff blocks eB).mpr hB
  have hRL : BlockDesign.IsRLambdaDesign (BlockDesign.incidenceMatrix (blocks ∘ eB)) r lam :=
    BlockDesign.isRLambdaDesign_of_isBIBD hB' hk hr
  have hsbbd := pasteTiles_isGDDTypeSBBDStar hRL hDM
  simp only [one_mul, hcardE] at hsbbd
  exact ⟨E, inferInstance, inferInstance, eB, D, hcardE, hDM, hsbbd⟩

/-- Symmetric `Finset.IsSymmetricBIBD` specialization of
`exists_isGDDTypeSBBDStar_of_isBIBD_primePow` (`b = v`, `r = k`). -/
theorem exists_isGDDTypeSBBDStar_of_isSymmetricBIBD_primePow {V : Type*} [Fintype V]
    {B : Finset (Finset V)} {v k lam : ℕ} (hB : B.IsSymmetricBIBD v k lam) (hk : 2 ≤ k)
    (hv_pp : IsPrimePow v) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (eB : E ≃ B) (D : Matrix (Fin v) (Fin v) E),
      Fintype.card E = v ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D)
          (v * k) (v * lam) (k ^ 2) (k ^ 2) := by
  classical
  obtain ⟨E, _, _, D, hcardE, hDM⟩ := Matrix.exists_isDifferenceMatrix_of_isPrimePow hv_pp
  have hcardB : Fintype.card B = v := by rw [Fintype.card_coe, hB.card_blocks]
  let eB : E ≃ B := Fintype.equivOfCardEq (hcardE.trans hcardB.symm)
  have hRL : BlockDesign.IsRLambdaDesign
      (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) k lam := by
    have hcard_eq : Fintype.card V = Fintype.card E := hB.isBIBD.card_ground.trans hcardE.symm
    have hB' : BlockIncidence.IsBIBD (fun x : E ↦ (eB x).1) v k lam :=
      (BlockIncidence.equiv_isBIBD_comp_iff (fun b : B ↦ b.1) eB).mpr
        (Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD)
    exact isRLambdaDesign_of_isBIBD_card_eq hB' hcard_eq hk
  have hsbbd := pasteTiles_isGDDTypeSBBDStar hRL hDM
  simp only [one_mul, hcardE] at hsbbd
  exact ⟨E, inferInstance, inferInstance, eB, D, hcardE, hDM, hsbbd⟩

/-- Column-shifted `(7, 7; 1)`-difference matrix over `ZMod 7` with shifts `[0, 3, 6, 3, 3, 5, 3]`,
chosen so that pasting with `BlockDesign.fanoLines` satisfies the spanning condition. -/
def fanoShiftedDM : Matrix (ZMod 7) (ZMod 7) (ZMod 7) :=
  Matrix.of fun i j ↦ i * j + (![(0 : ZMod 7), 3, 6, 3, 3, 5, 3] : Fin 7 → ZMod 7) j

/-- Definitional unfolding of `fanoShiftedDM`. -/
lemma fanoShiftedDM_def :
    fanoShiftedDM =
      Matrix.of fun i j : ZMod 7 ↦ i * j + (![(0 : ZMod 7), 3, 6, 3, 3, 5, 3] : Fin 7 → ZMod 7) j :=
  rfl

/-- Entrywise evaluation of `fanoShiftedDM`. -/
@[simp, grind =]
lemma fanoShiftedDM_apply (i j : ZMod 7) :
    fanoShiftedDM i j = i * j + (![(0 : ZMod 7), 3, 6, 3, 3, 5, 3] : Fin 7 → ZMod 7) j := rfl

/-- `fanoShiftedDM` is a `(7, 7; 1)`-difference matrix over `ZMod 7`. -/
theorem isDifferenceMatrix_fanoShiftedDM : fanoShiftedDM.IsDifferenceMatrix 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (Matrix.isDifferenceMatrix_mul_of_divisionRing (ZMod 7)).add_colFun
    (![(0 : ZMod 7), 3, 6, 3, 3, 5, 3] : Fin 7 → ZMod 7)

/-- Pasting the Fano `(7, 7, 3, 3, 1)`-BIBD `BlockDesign.fanoLines` with `fanoShiftedDM` produces
a full spanning GDD-type $\mathrm{SBBD}(7, 7, 49; (21, 7, 9, 9))$. -/
theorem isGDDTypeSBBD_fanoShifted :
    IsGDDTypeSBBD
      (Matrix.pasteTiles (BlockDesign.incidenceMatrix BlockDesign.fanoLines) fanoShiftedDM)
      21 7 9 9 := by
  have hRL := BlockDesign.isRLambdaDesign_fanoLines
  have hsbbd : IsGDDTypeSBBDStar
      (Matrix.pasteTiles (BlockDesign.incidenceMatrix BlockDesign.fanoLines) fanoShiftedDM)
      21 7 9 9 := by
    simpa [ZMod.card] using pasteTiles_isGDDTypeSBBDStar hRL isDifferenceMatrix_fanoShiftedDM
  refine ⟨⟨hsbbd.1, ?_⟩, rfl⟩
  rw [isSpanningDesignMatrix_iff_of_isZeroOne
    (Matrix.isZeroOneMatrix_pasteTiles hRL.isZeroOne fanoShiftedDM)]
  refine ⟨fun ⟨i, e⟩ j ↦ ⟨e + fanoShiftedDM i j, ?_⟩, fun ⟨i, e⟩ v ↦ ?_⟩
  · simp only [Matrix.pasteTiles_apply, BlockDesign.incidenceMatrix_apply,
      BlockDesign.mem_fanoLines_iff, true_or, ↓reduceIte]
  · have hcov : ∀ i u : ZMod 7, ∃ j : ZMod 7,
        fanoShiftedDM i j = u ∨ fanoShiftedDM i j = u - 1 ∨ fanoShiftedDM i j = u - 3 := by
      decide
    obtain ⟨j, hj⟩ := hcov i (v - e)
    refine ⟨j, ?_⟩
    have hmem : v ∈ BlockDesign.fanoLines (e + fanoShiftedDM i j) := by
      rw [BlockDesign.mem_fanoLines_iff]
      rcases hj with h | h | h
      · left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
    simp only [Matrix.pasteTiles_apply, BlockDesign.incidenceMatrix_apply, hmem, ↓reduceIte]

/-- The lines of `PG(2, F)` over any finite field `F` of order `q` form a symmetric
`(q ^ 2 + q + 1, q + 1, 1)`-BIBD. -/
theorem isSymmetricBIBD_pgTwo {F : Type*} [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 3 → F))] :
    (Projectivization.lines F (Fin 3 → F)).IsSymmetricBIBD
      (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1 := by
  classical
  let q := Fintype.card F
  have hdim : Module.finrank F (Fin 3 → F) = 3 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hcardP : Fintype.card (ℙ F (Fin 3 → F)) = q ^ 2 + q + 1 := by
    rw [Projectivization.card_eq_geomSum, hdim, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hbibd : (Projectivization.lines F (Fin 3 → F)).IsBIBD (q ^ 2 + q + 1) (q + 1) 1 := by
    rw [← hcardP]
    exact Projectivization.isBIBD_lines (F := F) (V := Fin 3 → F)
  refine ⟨hbibd, ?_⟩
  have hmul := hbibd.card_mul_choose_eq
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hch_k : (q + 1).choose 2 = q * (q + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have hch_v : (q ^ 2 + q + 1).choose 2 = (q ^ 2 + q + 1) * (q * (q + 1) / 2) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd2 : 2 ∣ q * (q + 1) := by
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' q
      · rw [hm]; exact ⟨m * (2 * m + 1), by ring⟩
      · rw [hm]; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hq2 : q ^ 2 + q = q * (q + 1) := by ring
    rw [hq2]
    exact Nat.mul_div_assoc (q * (q + 1) + 1) hdvd2
  have hpos : 0 < (q + 1).choose 2 := Nat.choose_pos (by omega)
  rw [one_mul, hch_v, ← hch_k] at hmul
  exact Nat.mul_right_cancel hpos hmul

private lemma exists_finiteField_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  exact ⟨F, inferInstance, inferInstance, inferInstance, hcardF⟩

/-- Whenever `q` and `q ^ 2 + q + 1` are both prime powers, pasting `PG(2, q)` with a difference
matrix of order `b = q ^ 2 + q + 1` produces a GDD-type
`SBBD*(b, b, b^2; (b * (q + 1), b, (q + 1)^2, (q + 1)^2))`. -/
theorem exists_isGDDTypeSBBDStar_pgTwo {q : ℕ} (hq : IsPrimePow q)
    (hb_pp : IsPrimePow (q ^ 2 + q + 1)) :
    let b := q ^ 2 + q + 1
    ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
        (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin b) (Fin b) E),
      B.IsSymmetricBIBD b (q + 1) 1 ∧
        Fintype.card E = b ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D)
          (b * (q + 1)) b ((q + 1) ^ 2) ((q + 1) ^ 2) := by
  classical
  obtain ⟨F, _, _, _, hcardF⟩ := exists_finiteField_of_isPrimePow hq
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite (ℙ F (Fin 3 → F))
  have hsym := isSymmetricBIBD_pgTwo (F := F)
  rw [hcardF] at hsym
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨E, _, _, eB, D, hcardE, hDM, hsbbd⟩ :=
    exists_isGDDTypeSBBDStar_of_isSymmetricBIBD_primePow hsym (by omega) hb_pp
  exact ⟨ℙ F (Fin 3 → F), E, inferInstance, inferInstance, inferInstance,
    Projectivization.lines F (Fin 3 → F), eB, D, hsym, hcardE, hDM, by simpa using hsbbd⟩

/-- Table 1 realization from `PG(2, 3)` (`(13, 13, 4, 4, 1)`):
`SBBD*(13, 13, 169; (52, 13, 16, 16))`. -/
theorem exists_isGDDTypeSBBDStar_pgTwo_three :
    ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
        (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin 13) (Fin 13) E),
      B.IsSymmetricBIBD 13 4 1 ∧ Fintype.card E = 13 ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D) 52 13 16 16 :=
  exists_isGDDTypeSBBDStar_pgTwo (by decide : Nat.Prime 3).isPrimePow
    (by decide : Nat.Prime 13).isPrimePow

/-- Table 1 realization from `PG(2, 5)` (`(31, 31, 6, 6, 1)`):
`SBBD*(31, 31, 961; (186, 31, 36, 36))`. -/
theorem exists_isGDDTypeSBBDStar_pgTwo_five :
    ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
        (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin 31) (Fin 31) E),
      B.IsSymmetricBIBD 31 6 1 ∧ Fintype.card E = 31 ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D) 186 31 36 36 :=
  exists_isGDDTypeSBBDStar_pgTwo (by decide : Nat.Prime 5).isPrimePow
    (by decide : Nat.Prime 31).isPrimePow

/-- Table 1 realization from `PG(2, 8)` (`(73, 73, 9, 9, 1)`):
`SBBD*(73, 73, 5329; (657, 73, 81, 81))`. -/
theorem exists_isGDDTypeSBBDStar_pgTwo_eight :
    ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
        (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin 73) (Fin 73) E),
      B.IsSymmetricBIBD 73 9 1 ∧ Fintype.card E = 73 ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D) 657 73 81 81 :=
  exists_isGDDTypeSBBDStar_pgTwo
    ((Nat.Prime.isPrimePow (by decide : Nat.Prime 2)).pow (by decide : 3 ≠ 0))
    (Nat.Prime.isPrimePow (by decide))

/-- Paley quadratic-residue symmetric BIBD construction: for any prime power `q ≥ 7` with
`q % 4 = 3`, pasting the Paley symmetric `(q, (q - 1) / 2, (q - 3) / 4)`-BIBD with a `(q, q; 1)`
difference matrix produces a GDD-type `SBBD*`. -/
theorem exists_isGDDTypeSBBDStar_paley_of_primePow {q : ℕ} (hq : IsPrimePow q) (hq3 : q % 4 = 3)
    (hq7 : 7 ≤ q) :
    let r := (q - 1) / 2
    let lam := (q - 3) / 4
    ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
        (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin q) (Fin q) E),
      B.IsSymmetricBIBD q r lam ∧ Fintype.card E = q ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D)
          (q * r) (q * lam) (r ^ 2) (r ^ 2) := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hsym := FiniteField.isSymmetricBIBD_differenceSetDevelopment_quadraticResidues
    (F := F) (by rw [hcardF]; exact hq3) (by rw [hcardF]; omega)
  rw [hcardF] at hsym
  obtain ⟨E, _, _, eB, D, hcardE, hDM, hsbbd⟩ :=
    exists_isGDDTypeSBBDStar_of_isSymmetricBIBD_primePow hsym (by omega) hq
  exact ⟨F, E, inferInstance, inferInstance, inferInstance,
    (FiniteField.quadraticResidues F).differenceSetDevelopment, eB, D, hsym, hcardE, hDM, hsbbd⟩

/-- Verification of the Paley GDD-type `SBBD*` realization across all 12 Paley orders in Table 1:
`7, 11, 19, 23, 27, 31, 43, 47, 59, 67, 71, 79`. -/
theorem paley_tablePrimeBIBD_orders :
    ∀ q ∈ ([7, 11, 19, 23, 27, 31, 43, 47, 59, 67, 71, 79] : List ℕ),
      let r := (q - 1) / 2
      let lam := (q - 3) / 4
      ∃ (P E : Type) (_ : Fintype P) (_ : AddCommGroup E) (_ : Fintype E)
          (B : Finset (Finset P)) (eB : E ≃ B) (D : Matrix (Fin q) (Fin q) E),
        B.IsSymmetricBIBD q r lam ∧ Fintype.card E = q ∧ D.IsDifferenceMatrix 1 ∧
          IsGDDTypeSBBDStar
            (Matrix.pasteTiles (BlockDesign.incidenceMatrix fun x : E ↦ (eB x).1) D)
            (q * r) (q * lam) (r ^ 2) (r ^ 2) := by
  intro q hq
  have hpp : IsPrimePow q ∧ q % 4 = 3 ∧ 7 ≤ q := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨(Nat.Prime.isPrimePow (by decide : Nat.Prime 3)).pow (by decide : 3 ≠ 0),
        rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨Nat.Prime.isPrimePow (by decide), rfl, by decide⟩
  exact exists_isGDDTypeSBBDStar_paley_of_primePow hpp.1 hpp.2.1 hpp.2.2

/-- Seven copies of `BlockDesign.fanoLines` indexed by `Fin 7 × ZMod 7`, yielding a `(7, 3, 7)`-BIBD
with `49 = 7^2` blocks. -/
def fanoSevenCopiesBlocks : Fin 7 × ZMod 7 → Finset (ZMod 7) := fun p ↦ BlockDesign.fanoLines p.2

/-- Definitional unfolding of `fanoSevenCopiesBlocks`. -/
lemma fanoSevenCopiesBlocks_def (p : Fin 7 × ZMod 7) :
    fanoSevenCopiesBlocks p = BlockDesign.fanoLines p.2 := rfl

/-- `fanoSevenCopiesBlocks` is an indexed `(7, 3, 7)`-BIBD with `49` blocks. -/
theorem isBIBD_fanoSevenCopiesBlocks :
    BlockIncidence.IsBIBD fanoSevenCopiesBlocks 7 3 7 := by
  let e : (Σ _ : Fin 7, ZMod 7) ≃ Fin 7 × ZMod 7 := Equiv.sigmaEquivProd _ _
  rw [← BlockIncidence.equiv_isBIBD_comp_iff fanoSevenCopiesBlocks e]
  refine BlockIncidence.isTDesign_sigma (B_i := fun _ : Fin 7 ↦ ZMod 7)
    (f := fun _ g ↦ BlockDesign.fanoLines g) (t := 2) (v := 7) (k := 3) (l := 7)
    (ZMod.card 7) (by decide) (fun _ g ↦ BlockDesign.isBIBD_fanoLines.card_blocks g)
    fun T hT ↦ ?_
  have h1 := BlockDesign.isBIBD_fanoLines.card_filter_subset_eq hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  convert congrArg (7 * ·) h1

/-- Table 1 realization from `7` copies of the Fano plane (`(7, 49, 21, 3, 7)`):
`SBBD*(49, 7, 2401; (1029, 343, 441, 441))`. -/
theorem exists_isGDDTypeSBBDStar_fanoSevenCopies :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E)
        (eB : E ≃ Fin 7 × ZMod 7) (D : Matrix (Fin 49) (Fin 49) E),
      Fintype.card E = 49 ∧ D.IsDifferenceMatrix 1 ∧
        IsGDDTypeSBBDStar
          (Matrix.pasteTiles
            (BlockDesign.incidenceMatrix (fanoSevenCopiesBlocks ∘ eB)) D)
          1029 343 441 441 := by
  have hb : Fintype.card (Fin 7 × ZMod 7) = 49 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hpp : IsPrimePow 49 :=
    (Nat.Prime.isPrimePow (by decide : Nat.Prime 7)).pow (by decide : 2 ≠ 0)
  simpa using exists_isGDDTypeSBBDStar_of_isBIBD_primePow (r := 21)
    isBIBD_fanoSevenCopiesBlocks (by decide) hb hpp (by decide)

/-- The 27 BIBD parameter tuples `(v, b, r, k, lam)` listed in Table 1 (`b` a prime power `< 100`).
-/
def tablePrimeBIBDParams : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (7, 7, 3, 3, 1),
    (11, 11, 5, 5, 2),
    (13, 13, 4, 4, 1),
    (19, 19, 9, 9, 4),
    (23, 23, 11, 11, 5),
    (25, 25, 9, 9, 3),
    (27, 27, 13, 13, 6),
    (31, 31, 6, 6, 1),
    (31, 31, 10, 10, 3),
    (31, 31, 15, 15, 7),
    (37, 37, 9, 9, 2),
    (41, 41, 16, 16, 6),
    (43, 43, 21, 21, 10),
    (47, 47, 23, 23, 11),
    (7, 49, 21, 3, 7),
    (49, 49, 16, 16, 5),
    (59, 59, 29, 29, 14),
    (61, 61, 16, 16, 4),
    (61, 61, 25, 25, 10),
    (67, 67, 33, 33, 16),
    (71, 71, 15, 15, 3),
    (71, 71, 21, 21, 6),
    (71, 71, 35, 35, 17),
    (73, 73, 9, 9, 1),
    (79, 79, 13, 13, 2),
    (79, 79, 27, 27, 9),
    (79, 79, 39, 39, 19) ]

/-- Definitional unfolding of `tablePrimeBIBDParams`. -/
lemma tablePrimeBIBDParams_def :
    tablePrimeBIBDParams =
      [ (7, 7, 3, 3, 1), (11, 11, 5, 5, 2), (13, 13, 4, 4, 1), (19, 19, 9, 9, 4),
        (23, 23, 11, 11, 5), (25, 25, 9, 9, 3), (27, 27, 13, 13, 6), (31, 31, 6, 6, 1),
        (31, 31, 10, 10, 3), (31, 31, 15, 15, 7), (37, 37, 9, 9, 2), (41, 41, 16, 16, 6),
        (43, 43, 21, 21, 10), (47, 47, 23, 23, 11), (7, 49, 21, 3, 7), (49, 49, 16, 16, 5),
        (59, 59, 29, 29, 14), (61, 61, 16, 16, 4), (61, 61, 25, 25, 10), (67, 67, 33, 33, 16),
        (71, 71, 15, 15, 3), (71, 71, 21, 21, 6), (71, 71, 35, 35, 17), (73, 73, 9, 9, 1),
        (79, 79, 13, 13, 2), (79, 79, 27, 27, 9), (79, 79, 39, 39, 19) ] := rfl

private lemma table_b_isPrimePow :
    ∀ b ∈ ([7, 11, 13, 19, 23, 25, 27, 31, 37, 41, 43, 47, 49, 59, 61, 67, 71, 73, 79] : List ℕ),
      IsPrimePow b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (Nat.Prime.isPrimePow (by decide : Nat.Prime 5)).pow (by decide : 2 ≠ 0)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (Nat.Prime.isPrimePow (by decide : Nat.Prime 3)).pow (by decide : 3 ≠ 0)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (Nat.Prime.isPrimePow (by decide : Nat.Prime 7)).pow (by decide : 2 ≠ 0)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.Prime.isPrimePow (by decide)
  rw [List.mem_singleton] at hb
  subst hb
  exact Nat.Prime.isPrimePow (by decide)

/-- Every parameter tuple `(v, b, r, k, lam)` in `tablePrimeBIBDParams` satisfies the BIBD
identities `b * k = v * r` and `(k - 1) * r = (v - 1) * lam`, with `b` a prime power `< 100`. -/
theorem tablePrimeBIBDParams_valid :
    ∀ p ∈ tablePrimeBIBDParams,
      let (v, b, r, k, lam) := p
      b * k = v * r ∧ (k - 1) * r = (v - 1) * lam ∧ IsPrimePow b ∧ b < 100 := by
  have harith : ∀ p ∈ tablePrimeBIBDParams,
      let (v, b, r, k, lam) := p
      b * k = v * r ∧ (k - 1) * r = (v - 1) * lam ∧
        b ∈ ([7, 11, 13, 19, 23, 25, 27, 31, 37, 41, 43, 47, 49, 59, 61, 67, 71, 73, 79] : List ℕ) ∧
        b < 100 := by
    decide
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := harith p hp
  exact ⟨h1, h2, table_b_isPrimePow p.2.1 h3, h4⟩

end PrimePowerBIBDs

end Papers.arxiv_2308_16402
