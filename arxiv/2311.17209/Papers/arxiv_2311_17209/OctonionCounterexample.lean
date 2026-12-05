module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szilasi, "A note on the converse
   Bricard property of projective planes", arXiv:2311.17209, https://arxiv.org/abs/2311.17209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Configuration
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Division
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import Papers.arxiv_2311_17209.IncidenceProperties
public import Papers.arxiv_2311_17209.AlternativePlane

/-!
# Octonion Plane Counterexample to the Converse Bricard Property

This module formalizes the octonion algebra from Section 2 and the main counterexample from
Section 4 of Zoltán Szilasi's *"A note on the converse Bricard property of projective planes"*
(`arXiv:2311.17209`), proved under standard Lean axioms.

## Main declarations

- `TableOctonion`: eight-dimensional real algebra defined directly from the paper's Cayley
  multiplication table, with `NonAssocRing`, `Module ℝ`, `IsAlternative`, and
  `NonAssocRing.IsDivisionRing` instances.
- `tableOctonionEquivDivisionOctonionReal`: explicit ring isomorphism
  `TableOctonion ≃+* TauCeti.DivisionOctonionReal`.
- `exists_mul_mul_ne_tableOctonion`: non-associativity of `TableOctonion`, witnessed by
  `(oi * oj) * oI ≠ oi * (oj * oI)`.
- `isMoufangPlane_octonionPlane`, `d9Property_octonionPlane`: the projective plane over
  `TableOctonion` satisfies `(D10)` and `(D9)`.
- `counterA`, `counterB`, `counterC`, `counterA'`, `counterB'`, `counterC'`: the two triangles in
  the octonion plane whose diagonal intersection points `D`, `E`, `F` lie on `x₁ + x₂ + x₃ = 0`
  while the lines `A'P`, `B'Q`, `C'R` fail to be concurrent.
- `not_converseBricardProperty_octonionPlane`, `exists_moufangPlane_not_converseBricardProperty`,
  `exists_d9Property_not_converseBricardProperty`: the converse Bricard property fails in the
  octonion plane, refuting the conjecture that `(D9)` implies the converse Bricard property.
- `section4_line215_inv_discrepancy`, `section4_line222_pointR_discrepancy`,
  `section4_line224_lines_discrepancy`, `section4_line227_inv_and_inter_discrepancy`: formal
  verification of the intermediate coordinate discrepancies in Section 4 of `bricard.tex` together
  with the repaired coordinates.

## Source correspondence

- Section 2 (`bricard.tex`, lines 131–160):
  `TableOctonion`, `o1`, `oi`, `oj`, `ok`, `ol`, `oI`, `oJ`, `oK`,
  `tableOctonion_mul_table_i` .. `tableOctonion_mul_table_K`,
  `tableOctonionEquivDivisionOctonionReal`, `exists_mul_mul_ne_tableOctonion`.
- Section 4 (`bricard.tex`, lines 185–236):
  `counterA` .. `counterC'`, `not_converseBricardProperty_octonionPlane`,
  `exists_moufangPlane_not_converseBricardProperty`,
  `exists_d9Property_not_converseBricardProperty`.

## Formalization Notes

See `README.md#formalization-notes` and the four discrepancy lemmas
`section4_line215_inv_discrepancy`, `section4_line222_pointR_discrepancy`,
`section4_line224_lines_discrepancy`, and `section4_line227_inv_and_inter_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2311_17209

open Configuration

/-! ### 1. The octonions from the paper's multiplication table -/

section TableOctonionDef

/-- An octonion `x₀ + x₁ i + x₂ j + x₃ k + x₄ l + x₅ I + x₆ J + x₇ K` over `ℝ` with
multiplication given by the paper's Cayley multiplication table. -/
@[ext]
structure TableOctonion : Type where
  /-- Real (scalar) part `x₀`. -/
  re : ℝ
  /-- Coefficient `x₁` of `i`. -/
  i : ℝ
  /-- Coefficient `x₂` of `j`. -/
  j : ℝ
  /-- Coefficient `x₃` of `k`. -/
  k : ℝ
  /-- Coefficient `x₄` of `l`. -/
  l : ℝ
  /-- Coefficient `x₅` of `I`. -/
  I : ℝ
  /-- Coefficient `x₆` of `J`. -/
  J : ℝ
  /-- Coefficient `x₇` of `K`. -/
  K : ℝ

/-- Zero octonion. -/
instance instZeroTableOctonion : Zero TableOctonion := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Default inhabitant of `TableOctonion`. -/
instance instInhabitedTableOctonion : Inhabited TableOctonion := ⟨0⟩

/-- Multiplicative identity octonion. -/
instance instOneTableOctonion : One TableOctonion := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Componentwise addition of octonions. -/
instance instAddTableOctonion : Add TableOctonion where
  add x y := ⟨x.re + y.re, x.i + y.i, x.j + y.j, x.k + y.k,
              x.l + y.l, x.I + y.I, x.J + y.J, x.K + y.K⟩

/-- Componentwise negation of octonions. -/
instance instNegTableOctonion : Neg TableOctonion where
  neg x := ⟨-x.re, -x.i, -x.j, -x.k, -x.l, -x.I, -x.J, -x.K⟩

/-- Componentwise subtraction of octonions. -/
instance instSubTableOctonion : Sub TableOctonion where
  sub x y := ⟨x.re - y.re, x.i - y.i, x.j - y.j, x.k - y.k,
              x.l - y.l, x.I - y.I, x.J - y.J, x.K - y.K⟩

/-- Componentwise real scalar multiplication on `TableOctonion`. -/
instance instSMulRealTableOctonion : SMul ℝ TableOctonion where
  smul r x := ⟨r * x.re, r * x.i, r * x.j, r * x.k, r * x.l, r * x.I, r * x.J, r * x.K⟩

/-- Octonion multiplication defined from the paper's basis multiplication table. -/
instance instMulTableOctonion : Mul TableOctonion where
  mul x y :=
    { re := x.re * y.re - x.i * y.i - x.j * y.j - x.k * y.k -
            x.l * y.l - x.I * y.I - x.J * y.J - x.K * y.K
      i  := x.re * y.i + x.i * y.re + x.j * y.l + x.k * y.K -
            x.l * y.j + x.I * y.J - x.J * y.I - x.K * y.k
      j  := x.re * y.j - x.i * y.l + x.j * y.re + x.k * y.I +
            x.l * y.i - x.I * y.k + x.J * y.K - x.K * y.J
      k  := x.re * y.k - x.i * y.K - x.j * y.I + x.k * y.re +
            x.l * y.J + x.I * y.j - x.J * y.l + x.K * y.i
      l  := x.re * y.l + x.i * y.j - x.j * y.i - x.k * y.J +
            x.l * y.re + x.I * y.K + x.J * y.k - x.K * y.I
      I  := x.re * y.I - x.i * y.J + x.j * y.k - x.k * y.j -
            x.l * y.K + x.I * y.re + x.J * y.i + x.K * y.l
      J  := x.re * y.J + x.i * y.I - x.j * y.K + x.k * y.l -
            x.l * y.k - x.I * y.i + x.J * y.re + x.K * y.j
      K  := x.re * y.K + x.i * y.k + x.j * y.J - x.k * y.i +
            x.l * y.I - x.I * y.l - x.J * y.j + x.K * y.re }

section FieldSimp

@[simp] lemma zero_re : (0 : TableOctonion).re = 0 := rfl
@[simp] lemma zero_i : (0 : TableOctonion).i = 0 := rfl
@[simp] lemma zero_j : (0 : TableOctonion).j = 0 := rfl
@[simp] lemma zero_k : (0 : TableOctonion).k = 0 := rfl
@[simp] lemma zero_l : (0 : TableOctonion).l = 0 := rfl
@[simp] lemma zero_I : (0 : TableOctonion).I = 0 := rfl
@[simp] lemma zero_J : (0 : TableOctonion).J = 0 := rfl
@[simp] lemma zero_K : (0 : TableOctonion).K = 0 := rfl

@[simp] lemma one_re : (1 : TableOctonion).re = 1 := rfl
@[simp] lemma one_i : (1 : TableOctonion).i = 0 := rfl
@[simp] lemma one_j : (1 : TableOctonion).j = 0 := rfl
@[simp] lemma one_k : (1 : TableOctonion).k = 0 := rfl
@[simp] lemma one_l : (1 : TableOctonion).l = 0 := rfl
@[simp] lemma one_I : (1 : TableOctonion).I = 0 := rfl
@[simp] lemma one_J : (1 : TableOctonion).J = 0 := rfl
@[simp] lemma one_K : (1 : TableOctonion).K = 0 := rfl

@[simp] lemma add_re (x y : TableOctonion) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_i (x y : TableOctonion) : (x + y).i = x.i + y.i := rfl
@[simp] lemma add_j (x y : TableOctonion) : (x + y).j = x.j + y.j := rfl
@[simp] lemma add_k (x y : TableOctonion) : (x + y).k = x.k + y.k := rfl
@[simp] lemma add_l (x y : TableOctonion) : (x + y).l = x.l + y.l := rfl
@[simp] lemma add_I (x y : TableOctonion) : (x + y).I = x.I + y.I := rfl
@[simp] lemma add_J (x y : TableOctonion) : (x + y).J = x.J + y.J := rfl
@[simp] lemma add_K (x y : TableOctonion) : (x + y).K = x.K + y.K := rfl

@[simp] lemma neg_re (x : TableOctonion) : (-x).re = -x.re := rfl
@[simp] lemma neg_i (x : TableOctonion) : (-x).i = -x.i := rfl
@[simp] lemma neg_j (x : TableOctonion) : (-x).j = -x.j := rfl
@[simp] lemma neg_k (x : TableOctonion) : (-x).k = -x.k := rfl
@[simp] lemma neg_l (x : TableOctonion) : (-x).l = -x.l := rfl
@[simp] lemma neg_I (x : TableOctonion) : (-x).I = -x.I := rfl
@[simp] lemma neg_J (x : TableOctonion) : (-x).J = -x.J := rfl
@[simp] lemma neg_K (x : TableOctonion) : (-x).K = -x.K := rfl

@[simp] lemma sub_re (x y : TableOctonion) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_i (x y : TableOctonion) : (x - y).i = x.i - y.i := rfl
@[simp] lemma sub_j (x y : TableOctonion) : (x - y).j = x.j - y.j := rfl
@[simp] lemma sub_k (x y : TableOctonion) : (x - y).k = x.k - y.k := rfl
@[simp] lemma sub_l (x y : TableOctonion) : (x - y).l = x.l - y.l := rfl
@[simp] lemma sub_I (x y : TableOctonion) : (x - y).I = x.I - y.I := rfl
@[simp] lemma sub_J (x y : TableOctonion) : (x - y).J = x.J - y.J := rfl
@[simp] lemma sub_K (x y : TableOctonion) : (x - y).K = x.K - y.K := rfl

@[simp] lemma smul_re (r : ℝ) (x : TableOctonion) : (r • x).re = r * x.re := rfl
@[simp] lemma smul_i (r : ℝ) (x : TableOctonion) : (r • x).i = r * x.i := rfl
@[simp] lemma smul_j (r : ℝ) (x : TableOctonion) : (r • x).j = r * x.j := rfl
@[simp] lemma smul_k (r : ℝ) (x : TableOctonion) : (r • x).k = r * x.k := rfl
@[simp] lemma smul_l (r : ℝ) (x : TableOctonion) : (r • x).l = r * x.l := rfl
@[simp] lemma smul_I (r : ℝ) (x : TableOctonion) : (r • x).I = r * x.I := rfl
@[simp] lemma smul_J (r : ℝ) (x : TableOctonion) : (r • x).J = r * x.J := rfl
@[simp] lemma smul_K (r : ℝ) (x : TableOctonion) : (r • x).K = r * x.K := rfl

@[simp] lemma mul_re (x y : TableOctonion) :
    (x * y).re = x.re * y.re - x.i * y.i - x.j * y.j - x.k * y.k -
      x.l * y.l - x.I * y.I - x.J * y.J - x.K * y.K := rfl
@[simp] lemma mul_i (x y : TableOctonion) :
    (x * y).i = x.re * y.i + x.i * y.re + x.j * y.l + x.k * y.K -
      x.l * y.j + x.I * y.J - x.J * y.I - x.K * y.k := rfl
@[simp] lemma mul_j (x y : TableOctonion) :
    (x * y).j = x.re * y.j - x.i * y.l + x.j * y.re + x.k * y.I +
      x.l * y.i - x.I * y.k + x.J * y.K - x.K * y.J := rfl
@[simp] lemma mul_k (x y : TableOctonion) :
    (x * y).k = x.re * y.k - x.i * y.K - x.j * y.I + x.k * y.re +
      x.l * y.J + x.I * y.j - x.J * y.l + x.K * y.i := rfl
@[simp] lemma mul_l (x y : TableOctonion) :
    (x * y).l = x.re * y.l + x.i * y.j - x.j * y.i - x.k * y.J +
      x.l * y.re + x.I * y.K + x.J * y.k - x.K * y.I := rfl
@[simp] lemma mul_I (x y : TableOctonion) :
    (x * y).I = x.re * y.I - x.i * y.J + x.j * y.k - x.k * y.j -
      x.l * y.K + x.I * y.re + x.J * y.i + x.K * y.l := rfl
@[simp] lemma mul_J (x y : TableOctonion) :
    (x * y).J = x.re * y.J + x.i * y.I - x.j * y.K + x.k * y.l -
      x.l * y.k - x.I * y.i + x.J * y.re + x.K * y.j := rfl
@[simp] lemma mul_K (x y : TableOctonion) :
    (x * y).K = x.re * y.K + x.i * y.k + x.j * y.J - x.k * y.i +
      x.l * y.I - x.I * y.l - x.J * y.j + x.K * y.re := rfl

end FieldSimp

/-- Additive commutative group structure on `TableOctonion`. -/
instance instAddCommGroupTableOctonion : AddCommGroup TableOctonion where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring

/-- Natural number cast into `TableOctonion`. -/
instance instNatCastTableOctonion : NatCast TableOctonion := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Integer cast into `TableOctonion`. -/
instance instIntCastTableOctonion : IntCast TableOctonion := ⟨fun z ↦ ⟨z, 0, 0, 0, 0, 0, 0, 0⟩⟩

@[simp] lemma natCast_re (n : ℕ) : (n : TableOctonion).re = n := rfl
@[simp] lemma natCast_i (n : ℕ) : (n : TableOctonion).i = 0 := rfl
@[simp] lemma natCast_j (n : ℕ) : (n : TableOctonion).j = 0 := rfl
@[simp] lemma natCast_k (n : ℕ) : (n : TableOctonion).k = 0 := rfl
@[simp] lemma natCast_l (n : ℕ) : (n : TableOctonion).l = 0 := rfl
@[simp] lemma natCast_I (n : ℕ) : (n : TableOctonion).I = 0 := rfl
@[simp] lemma natCast_J (n : ℕ) : (n : TableOctonion).J = 0 := rfl
@[simp] lemma natCast_K (n : ℕ) : (n : TableOctonion).K = 0 := rfl

@[simp] lemma intCast_re (z : ℤ) : (z : TableOctonion).re = z := rfl
@[simp] lemma intCast_i (z : ℤ) : (z : TableOctonion).i = 0 := rfl
@[simp] lemma intCast_j (z : ℤ) : (z : TableOctonion).j = 0 := rfl
@[simp] lemma intCast_k (z : ℤ) : (z : TableOctonion).k = 0 := rfl
@[simp] lemma intCast_l (z : ℤ) : (z : TableOctonion).l = 0 := rfl
@[simp] lemma intCast_I (z : ℤ) : (z : TableOctonion).I = 0 := rfl
@[simp] lemma intCast_J (z : ℤ) : (z : TableOctonion).J = 0 := rfl
@[simp] lemma intCast_K (z : ℤ) : (z : TableOctonion).K = 0 := rfl

/-- Additive commutative group with one and casts for `TableOctonion`. -/
instance instAddCommGroupWithOneTableOctonion : AddCommGroupWithOne TableOctonion where
  __ := instAddCommGroupTableOctonion
  one := 1
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).re = ofNat(n) := rfl
@[simp] lemma ofNat_i (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).i = 0 := rfl
@[simp] lemma ofNat_j (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).j = 0 := rfl
@[simp] lemma ofNat_k (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).k = 0 := rfl
@[simp] lemma ofNat_l (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).l = 0 := rfl
@[simp] lemma ofNat_I (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).I = 0 := rfl
@[simp] lemma ofNat_J (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).J = 0 := rfl
@[simp] lemma ofNat_K (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : TableOctonion).K = 0 := rfl

/-- Unital nonassociative ring structure on `TableOctonion`. -/
instance instNonAssocRingTableOctonion : NonAssocRing TableOctonion where
  __ := instAddCommGroupWithOneTableOctonion
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

/-- Real vector space structure on `TableOctonion`. -/
instance instModuleRealTableOctonion : Module ℝ TableOctonion where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Left scalar associativity for `ℝ` acting on `TableOctonion`. -/
instance instIsScalarTowerRealTableOctonion :
    IsScalarTower ℝ TableOctonion TableOctonion where
  smul_assoc r x y := by ext <;> simp <;> ring

/-- Right scalar commutativity for `ℝ` acting on `TableOctonion`. -/
instance instSMulCommClassRealTableOctonion :
    SMulCommClass ℝ TableOctonion TableOctonion where
  smul_comm r x y := by ext <;> simp <;> ring

/-- `TableOctonion` is nontrivial since `1 ≠ 0`. -/
instance instNontrivialTableOctonion : Nontrivial TableOctonion :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg TableOctonion.re h)⟩⟩

/-- Basis unit `1` of `TableOctonion`. -/
def o1 : TableOctonion := 1
/-- Basis unit `i` of `TableOctonion`. -/
def oi : TableOctonion := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
/-- Basis unit `j` of `TableOctonion`. -/
def oj : TableOctonion := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
/-- Basis unit `k` of `TableOctonion`. -/
def ok : TableOctonion := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
/-- Basis unit `l` of `TableOctonion`. -/
def ol : TableOctonion := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
/-- Basis unit `I` of `TableOctonion`. -/
def oI : TableOctonion := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
/-- Basis unit `J` of `TableOctonion`. -/
def oJ : TableOctonion := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
/-- Basis unit `K` of `TableOctonion`. -/
def oK : TableOctonion := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

/-- Left multiplication table for basis unit `i`. -/
theorem tableOctonion_mul_table_i :
    oi * oi = -o1 ∧ oi * oj = ol ∧ oi * ok = oK ∧ oi * ol = -oj ∧
    oi * oI = oJ ∧ oi * oJ = -oI ∧ oi * oK = -ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `j`. -/
theorem tableOctonion_mul_table_j :
    oj * oi = -ol ∧ oj * oj = -o1 ∧ oj * ok = oI ∧ oj * ol = oi ∧
    oj * oI = -ok ∧ oj * oJ = oK ∧ oj * oK = -oJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `k`. -/
theorem tableOctonion_mul_table_k :
    ok * oi = -oK ∧ ok * oj = -oI ∧ ok * ok = -o1 ∧ ok * ol = oJ ∧
    ok * oI = oj ∧ ok * oJ = -ol ∧ ok * oK = oi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `l`. -/
theorem tableOctonion_mul_table_l :
    ol * oi = oj ∧ ol * oj = -oi ∧ ol * ok = -oJ ∧ ol * ol = -o1 ∧
    ol * oI = oK ∧ ol * oJ = ok ∧ ol * oK = -oI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `I`. -/
theorem tableOctonion_mul_table_I :
    oI * oi = -oJ ∧ oI * oj = ok ∧ oI * ok = -oj ∧ oI * ol = -oK ∧
    oI * oI = -o1 ∧ oI * oJ = oi ∧ oI * oK = ol := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `J`. -/
theorem tableOctonion_mul_table_J :
    oJ * oi = oI ∧ oJ * oj = -oK ∧ oJ * ok = ol ∧ oJ * ol = -ok ∧
    oJ * oI = -oi ∧ oJ * oJ = -o1 ∧ oJ * oK = oj := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Left multiplication table for basis unit `K`. -/
theorem tableOctonion_mul_table_K :
    oK * oi = ok ∧ oK * oj = oJ ∧ oK * ok = -oi ∧ oK * ol = oI ∧
    oK * oI = -ol ∧ oK * oJ = -oj ∧ oK * oK = -o1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [o1, oi, oj, ok, ol, oI, oJ, oK]

/-- Explicit ring isomorphism between `TableOctonion` and `TauCeti.DivisionOctonionReal`, mapping
`1 ↦ ⟨1, 0⟩`, `i ↦ ⟨⟨0,1,0,0⟩, 0⟩`, `j ↦ ⟨⟨0,0,1,0⟩, 0⟩`, `l ↦ ⟨⟨0,0,0,1⟩, 0⟩`,
`I ↦ ⟨0, 1⟩`, `J ↦ ⟨0, ⟨0,1,0,0⟩⟩`, `k ↦ ⟨0, ⟨0,0,-1,0⟩⟩`, and `K ↦ ⟨0, ⟨0,0,0,1⟩⟩`. -/
def tableOctonionEquivDivisionOctonionReal :
    TableOctonion ≃+* TauCeti.DivisionOctonionReal where
  toFun x := ⟨⟨x.re, x.i, x.j, x.l⟩, ⟨x.I, x.J, -x.k, x.K⟩⟩
  invFun y :=
    ⟨y.fst.re, y.fst.imI, y.fst.imJ, -y.snd.imJ, y.fst.imK, y.snd.re, y.snd.imI, y.snd.imK⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by (ext <;> simp); all_goals ring
  map_add' x y := by (ext <;> simp); ring

/-- `TauCeti.DivisionOctonionReal` is a nonassociative division ring via Schafer's
finite-dimensional zero-divisor criterion over `ℝ`. -/
instance instIsDivisionRingDivisionOctonionReal :
    NonAssocRing.IsDivisionRing TauCeti.DivisionOctonionReal := by
  have hnt : Nontrivial TauCeti.DivisionOctonionReal :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun x : TauCeti.DivisionOctonionReal ↦ x.fst.re) h)⟩⟩
  exact (NonAssocRing.isDivisionRing_iff_noZeroDivisors (F := ℝ)
    (A := TauCeti.DivisionOctonionReal)).mpr inferInstance

/-- `TableOctonion` is alternative by transport across `tableOctonionEquivDivisionOctonionReal`. -/
instance instIsAlternativeTableOctonion : IsAlternative TableOctonion :=
  (MulEquiv.isAlternative_iff tableOctonionEquivDivisionOctonionReal.toMulEquiv).mpr inferInstance

/-- `TableOctonion` is a nonassociative division ring by transport across
`tableOctonionEquivDivisionOctonionReal`. -/
instance instIsDivisionRingTableOctonion : NonAssocRing.IsDivisionRing TableOctonion :=
  (NonAssocRing.isDivisionRing_iff_of_ringEquiv tableOctonionEquivDivisionOctonionReal).mpr
    inferInstance

/-- `TableOctonion` is not associative: `(oi * oj) * oI ≠ oi * (oj * oI)`. -/
theorem exists_mul_mul_ne_tableOctonion :
    ∃ x y z : TableOctonion, x * y * z ≠ x * (y * z) := by
  refine ⟨oi, oj, oI, fun h ↦ ?_⟩
  have hK := congrArg TableOctonion.K h
  simp [oi, oj, oI] at hK
  norm_num at hK

/-- The projective plane over `TableOctonion` is a Moufang plane. -/
theorem isMoufangPlane_octonionPlane :
    IsMoufangPlane (ProjPoint TableOctonion) (ProjLine TableOctonion) :=
  isMoufangPlane_projPlane TableOctonion

/-- The projective plane over `TableOctonion` satisfies property `(D9)`. -/
theorem d9Property_octonionPlane :
    D9Property (ProjPoint TableOctonion) (ProjLine TableOctonion) :=
  d9Property_projPlane TableOctonion

end TableOctonionDef

/-! ### 2. Counterexample to the converse Bricard property in the octonion plane -/

section Counterexample

/-- First vertex `A = [1, 0, 0]` of the first triangle. -/
def counterA : ProjPoint TableOctonion := ProjPoint.infSlope 0
/-- Second vertex `B = [0, 1, 0]` of the first triangle. -/
def counterB : ProjPoint TableOctonion := ProjPoint.infVert
/-- Third vertex `C = [0, 0, 1]` of the first triangle. -/
def counterC : ProjPoint TableOctonion := ProjPoint.affine 0 0

/-- First vertex `A' = [i, -1, 1]` of the second triangle. -/
def counterA' : ProjPoint TableOctonion := ProjPoint.affine oi (-1)
/-- Second vertex `B' = [-1, j, 1]` of the second triangle. -/
def counterB' : ProjPoint TableOctonion := ProjPoint.affine (-1) oj
/-- Third vertex `C' = [k, -k, 1]` of the second triangle. -/
def counterC' : ProjPoint TableOctonion := ProjPoint.affine ok (-ok)

/-- Repaired side line `B'C' = ⟨1/2 + 1/2 j + 1/2 k + 1/2 I, 1, 1/2 - 1/2 j + 1/2 k + 1/2 I⟩`.
-/
noncomputable def lineB'C' : ProjLine TableOctonion :=
  ProjLine.slope ⟨1 / 2, 0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 0⟩
    ⟨1 / 2, 0, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0⟩

/-- Repaired side line `A'C' = ⟨1/2 - 1/2 i + 1/2 k + 1/2 K, 1, 1/2 - 1/2 i + 1/2 k - 1/2 K⟩`. -/
noncomputable def lineA'C' : ProjLine TableOctonion :=
  ProjLine.slope ⟨1 / 2, -1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2⟩
    ⟨1 / 2, -1 / 2, 0, 1 / 2, 0, 0, 0, -1 / 2⟩

/-- Repaired side line `A'B' = ⟨1/2 - 1/2 i + 1/2 j - 1/2 l, 1, 1/2 - 1/2 i - 1/2 j - 1/2 l⟩`. -/
noncomputable def lineA'B' : ProjLine TableOctonion :=
  ProjLine.slope ⟨1 / 2, -1 / 2, 1 / 2, 0, -1 / 2, 0, 0, 0⟩
    ⟨1 / 2, -1 / 2, -1 / 2, 0, -1 / 2, 0, 0, 0⟩

/-- Intersection point `P = BC ∩ B'C' = [0, -1/2 + 1/2 j - 1/2 k - 1/2 I, 1]`. -/
noncomputable def counterP : ProjPoint TableOctonion :=
  ProjPoint.affine 0 ⟨-1 / 2, 0, 1 / 2, -1 / 2, 0, -1 / 2, 0, 0⟩

/-- Repaired intersection point `Q = AC ∩ A'C' = [-1/2 + 1/2 i + 1/2 k + 1/2 K, 0, 1]`. -/
noncomputable def counterQ : ProjPoint TableOctonion :=
  ProjPoint.affine ⟨-1 / 2, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2⟩ 0

/-- Repaired intersection point `R = AB ∩ A'B' = [1, -1/2 + 1/2 i - 1/2 j + 1/2 l, 0]`. -/
noncomputable def counterR : ProjPoint TableOctonion :=
  ProjPoint.infSlope ⟨-1 / 2, 1 / 2, -1 / 2, 0, 1 / 2, 0, 0, 0⟩

/-- Repaired line `A'P = ⟨-1/2 i - 1/2 l + 1/2 J + 1/2 K, 1, 1/2 - 1/2 j + 1/2 k + 1/2 I⟩`. -/
noncomputable def lineA'P : ProjLine TableOctonion :=
  ProjLine.slope ⟨0, -1 / 2, 0, 0, -1 / 2, 0, 1 / 2, 1 / 2⟩
    ⟨1 / 2, 0, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0⟩

/-- Repaired line `B'Q = ⟨1/2 j - 1/2 l + 1/2 I - 1/2 J, 1, -1/2 j - 1/2 l + 1/2 I - 1/2 J⟩`. -/
noncomputable def lineB'Q : ProjLine TableOctonion :=
  ProjLine.slope ⟨0, 0, 1 / 2, 0, -1 / 2, 1 / 2, -1 / 2, 0⟩
    ⟨0, 0, -1 / 2, 0, -1 / 2, 1 / 2, -1 / 2, 0⟩

/-- Repaired line `C'R = ⟨1/2 - 1/2 i + 1/2 j - 1/2 l, 1, 1/2 k + 1/2 I + 1/2 J - 1/2 K⟩`. -/
noncomputable def lineC'R : ProjLine TableOctonion :=
  ProjLine.slope ⟨1 / 2, -1 / 2, 1 / 2, 0, -1 / 2, 0, 0, 0⟩
    ⟨0, 0, 0, 1 / 2, 0, 1 / 2, 1 / 2, -1 / 2⟩

/-- Repaired intersection point `X = A'P ∩ C'R`. -/
noncomputable def counterX : ProjPoint TableOctonion :=
  ProjPoint.affine (-oj) ⟨-1 / 2, -1 / 2, 1 / 2, -1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2⟩

/-- The points `counterA`, `counterB`, `counterC` form a triangle in the octonion plane. -/
theorem isTriangle_counterABC :
    IsTriangle (ProjLine TableOctonion) counterA counterB counterC := by
  rw [isTriangle_iff, collinear_iff]
  rintro ⟨l, hA, hB, hC⟩
  cases l with
  | slope a b => simp [counterB] at hB
  | vert c => simp [counterA] at hA
  | lineInf => simp [counterC] at hC

private lemma mem_lineB'C' : counterB' ∈ lineB'C' ∧ counterC' ∈ lineB'C' := by
  refine ⟨?_, ?_⟩
  · simp only [counterB', lineB'C', affine_mem_slope]
    (ext <;> simp [oj]); norm_num
  · simp only [counterC', lineB'C', affine_mem_slope]
    (ext <;> simp [ok]); all_goals norm_num

private lemma mem_lineA'C' : counterA' ∈ lineA'C' ∧ counterC' ∈ lineA'C' := by
  refine ⟨?_, ?_⟩
  · simp only [counterA', lineA'C', affine_mem_slope]
    (ext <;> simp [oi]); all_goals norm_num
  · simp only [counterC', lineA'C', affine_mem_slope]
    (ext <;> simp [ok]); all_goals norm_num

private lemma mem_lineA'B' : counterA' ∈ lineA'B' ∧ counterB' ∈ lineA'B' := by
  refine ⟨?_, ?_⟩
  · simp only [counterA', lineA'B', affine_mem_slope]
    (ext <;> simp [oi]); all_goals norm_num
  · simp only [counterB', lineA'B', affine_mem_slope]
    (ext <;> simp [oj]); norm_num

private lemma counterB'_ne_counterC' : counterB' ≠ counterC' := by
  intro h
  change ProjPoint.affine (-1) oj = ProjPoint.affine ok (-ok) at h
  injection h with hx _
  have hr := congrArg TableOctonion.re hx
  simp [ok] at hr

private lemma counterA'_not_mem_lineB'C' : counterA' ∉ lineB'C' := by
  intro h
  simp only [counterA', lineB'C', affine_mem_slope] at h
  have hr := congrArg TableOctonion.re h
  simp [oi] at hr
  norm_num at hr

/-- The points `counterA'`, `counterB'`, `counterC'` form a triangle in the octonion plane. -/
theorem isTriangle_counterA'B'C' :
    IsTriangle (ProjLine TableOctonion) counterA' counterB' counterC' := by
  rw [isTriangle_iff, collinear_iff]
  rintro ⟨l, hA', hB', hC'⟩
  have hl : l = lineB'C' := PartialLinear.eq_of_ne_point counterB'_ne_counterC'
    hB' hC' mem_lineB'C'.1 mem_lineB'C'.2
  exact counterA'_not_mem_lineB'C' (hl ▸ hA')

/-- Distinctness of corresponding vertices `(counterA, counterA')`, `(counterB, counterB')`,
`(counterC, counterC')`. -/
theorem counter_vertices_ne :
    counterA ≠ counterA' ∧ counterB ≠ counterB' ∧ counterC ≠ counterC' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; change ProjPoint.infSlope 0 = ProjPoint.affine oi (-1) at h; cases h
  · intro h; change ProjPoint.infVert = ProjPoint.affine (-1) oj at h; cases h
  · intro h; change ProjPoint.affine 0 0 = ProjPoint.affine ok (-ok) at h
    injection h with hx _
    have hk := congrArg TableOctonion.k hx
    simp [ok] at hk

private lemma sideBC_ABC_eq :
    isTriangle_counterABC.sideBC = ProjLine.vert (0 : TableOctonion) :=
  isTriangle_counterABC.sideBC_eq_iff.mpr ⟨by simp [counterB], by simp [counterC]⟩

private lemma sideAC_ABC_eq :
    isTriangle_counterABC.sideAC = ProjLine.slope (0 : TableOctonion) 0 :=
  isTriangle_counterABC.sideAC_eq_iff.mpr ⟨by simp [counterA], by simp [counterC]⟩

private lemma sideAB_ABC_eq :
    isTriangle_counterABC.sideAB = (ProjLine.lineInf : ProjLine TableOctonion) :=
  isTriangle_counterABC.sideAB_eq_iff.mpr ⟨by simp [counterA], by simp [counterB]⟩

private lemma sideBC_A'B'C'_eq : isTriangle_counterA'B'C'.sideBC = lineB'C' :=
  isTriangle_counterA'B'C'.sideBC_eq_iff.mpr mem_lineB'C'

private lemma sideAC_A'B'C'_eq : isTriangle_counterA'B'C'.sideAC = lineA'C' :=
  isTriangle_counterA'B'C'.sideAC_eq_iff.mpr mem_lineA'C'

private lemma sideAB_A'B'C'_eq : isTriangle_counterA'B'C'.sideAB = lineA'B' :=
  isTriangle_counterA'B'C'.sideAB_eq_iff.mpr mem_lineA'B'

/-- Corresponding sides of `counterABC` and `counterA'B'C'` are distinct. -/
theorem counter_sides_ne :
    isTriangle_counterABC.sideBC ≠ isTriangle_counterA'B'C'.sideBC ∧
    isTriangle_counterABC.sideAC ≠ isTriangle_counterA'B'C'.sideAC ∧
    isTriangle_counterABC.sideAB ≠ isTriangle_counterA'B'C'.sideAB := by
  rw [sideBC_ABC_eq, sideAC_ABC_eq, sideAB_ABC_eq,
    sideBC_A'B'C'_eq, sideAC_A'B'C'_eq, sideAB_A'B'C'_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h; change ProjLine.vert 0 = ProjLine.slope _ _ at h; cases h
  · intro h; change ProjLine.slope 0 0 = ProjLine.slope _ _ at h
    injection h with ha _
    have hr := congrArg TableOctonion.re ha
    simp at hr
  · intro h; change ProjLine.lineInf = ProjLine.slope _ _ at h; cases h

/-- The diagonal intersection points `D = BC ∩ AA'`, `E = AC ∩ BB'`, `F = AB ∩ CC'` all lie on
the line `x₁ + x₂ + x₃ = 0` (`ProjLine.slope 1 1`) and hence are collinear. -/
theorem counter_DEF_collinear :
    Collinear (ProjLine TableOctonion)
      (HasPoints.mkPoint (P := ProjPoint TableOctonion)
        (sideBC_ne_mkLine isTriangle_counterABC counter_vertices_ne.1))
      (HasPoints.mkPoint (P := ProjPoint TableOctonion)
        (sideAC_ne_mkLine isTriangle_counterABC counter_vertices_ne.2.1))
      (HasPoints.mkPoint (P := ProjPoint TableOctonion)
        (sideAB_ne_mkLine isTriangle_counterABC counter_vertices_ne.2.2)) := by
  have hAA' : HasLines.mkLine (L := ProjLine TableOctonion) counter_vertices_ne.1 =
      ProjLine.slope 0 1 := by
    rw [mkLine_eq_iff]; exact ⟨by simp [counterA], by simp [counterA']⟩
  have hBB' : HasLines.mkLine (L := ProjLine TableOctonion) counter_vertices_ne.2.1 =
      ProjLine.vert 1 := by
    rw [mkLine_eq_iff]; exact ⟨by simp [counterB], by simp [counterB']⟩
  have hCC' : HasLines.mkLine (L := ProjLine TableOctonion) counter_vertices_ne.2.2 =
      ProjLine.slope 1 0 := by
    rw [mkLine_eq_iff]; exact ⟨by simp [counterC], by simp [counterC']⟩
  have hD : HasPoints.mkPoint (P := ProjPoint TableOctonion)
      (sideBC_ne_mkLine isTriangle_counterABC counter_vertices_ne.1) =
      ProjPoint.affine (0 : TableOctonion) (-1) := by
    rw [mkPoint_eq_iff, sideBC_ABC_eq, hAA']; exact ⟨by simp, by simp⟩
  have hE : HasPoints.mkPoint (P := ProjPoint TableOctonion)
      (sideAC_ne_mkLine isTriangle_counterABC counter_vertices_ne.2.1) =
      ProjPoint.affine (-1 : TableOctonion) 0 := by
    rw [mkPoint_eq_iff, sideAC_ABC_eq, hBB']; exact ⟨by simp, by simp⟩
  have hF : HasPoints.mkPoint (P := ProjPoint TableOctonion)
      (sideAB_ne_mkLine isTriangle_counterABC counter_vertices_ne.2.2) =
      ProjPoint.infSlope (-1 : TableOctonion) := by
    rw [mkPoint_eq_iff, sideAB_ABC_eq, hCC']; exact ⟨by simp, by simp⟩
  rw [hD, hE, hF]
  exact ⟨ProjLine.slope 1 1, by simp, by simp, by simp⟩

private lemma counterP_eq :
    HasPoints.mkPoint (P := ProjPoint TableOctonion) counter_sides_ne.1 = counterP := by
  rw [mkPoint_eq_iff, sideBC_ABC_eq, sideBC_A'B'C'_eq]
  refine ⟨by simp [counterP], ?_⟩
  simp only [counterP, lineB'C', affine_mem_slope]
  (ext <;> simp); all_goals norm_num

private lemma counterQ_eq :
    HasPoints.mkPoint (P := ProjPoint TableOctonion) counter_sides_ne.2.1 = counterQ := by
  rw [mkPoint_eq_iff, sideAC_ABC_eq, sideAC_A'B'C'_eq]
  refine ⟨by simp [counterQ], ?_⟩
  simp only [counterQ, lineA'C', affine_mem_slope]
  (ext <;> simp); all_goals norm_num

private lemma counterR_eq :
    HasPoints.mkPoint (P := ProjPoint TableOctonion) counter_sides_ne.2.2 = counterR := by
  rw [mkPoint_eq_iff, sideAB_ABC_eq, sideAB_A'B'C'_eq]
  refine ⟨by simp [counterR], ?_⟩
  simp only [counterR, lineA'B', infSlope_mem_slope]
  (ext <;> simp); all_goals norm_num

private lemma counter_lines_eq :
    HasLines.mkLine (L := ProjLine TableOctonion)
      (ne_mkPoint_sideBC isTriangle_counterA'B'C' counter_sides_ne.1) = lineA'P ∧
    HasLines.mkLine (L := ProjLine TableOctonion)
      (ne_mkPoint_sideAC isTriangle_counterA'B'C' counter_sides_ne.2.1) = lineB'Q ∧
    HasLines.mkLine (L := ProjLine TableOctonion)
      (ne_mkPoint_sideAB isTriangle_counterA'B'C' counter_sides_ne.2.2) = lineC'R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mkLine_eq_iff, counterP_eq]
    refine ⟨?_, ?_⟩
    · simp only [counterA', lineA'P, affine_mem_slope]
      (ext <;> simp [oi]); norm_num
    · simp only [counterP, lineA'P, affine_mem_slope]
      (ext <;> simp); all_goals norm_num
  · rw [mkLine_eq_iff, counterQ_eq]
    refine ⟨?_, ?_⟩
    · simp only [counterB', lineB'Q, affine_mem_slope]
      (ext <;> simp [oj]); norm_num
    · simp only [counterQ, lineB'Q, affine_mem_slope]
      (ext <;> simp); all_goals norm_num
  · rw [mkLine_eq_iff, counterR_eq]
    refine ⟨?_, ?_⟩
    · simp only [counterC', lineC'R, affine_mem_slope]
      (ext <;> simp [ok]); all_goals norm_num
    · simp only [counterR, lineC'R, infSlope_mem_slope]
      (ext <;> simp); all_goals norm_num

/-- The three lines `A'P`, `B'Q`, `C'R` are not concurrent: `A'P` and `C'R` meet at `counterX`,
which does not lie on `B'Q`. -/
theorem counter_lines_not_concurrent :
    ¬ Concurrent (ProjPoint TableOctonion)
      (HasLines.mkLine (L := ProjLine TableOctonion)
        (ne_mkPoint_sideBC isTriangle_counterA'B'C' counter_sides_ne.1))
      (HasLines.mkLine (L := ProjLine TableOctonion)
        (ne_mkPoint_sideAC isTriangle_counterA'B'C' counter_sides_ne.2.1))
      (HasLines.mkLine (L := ProjLine TableOctonion)
        (ne_mkPoint_sideAB isTriangle_counterA'B'C' counter_sides_ne.2.2)) := by
  rw [counter_lines_eq.1, counter_lines_eq.2.1, counter_lines_eq.2.2]
  have hne : lineA'P ≠ lineC'R := by
    intro h
    change ProjLine.slope _ _ = ProjLine.slope _ _ at h
    injection h with ha _
    have hr := congrArg TableOctonion.re ha
    simp at hr
  have hX_A'P : counterX ∈ lineA'P := by
    simp only [counterX, lineA'P, affine_mem_slope]
    (ext <;> simp [oj]); all_goals norm_num
  have hX_C'R : counterX ∈ lineC'R := by
    simp only [counterX, lineC'R, affine_mem_slope]
    ext <;> simp [oj] <;> norm_num
  have hX_not_B'Q : counterX ∉ lineB'Q := by
    intro h
    simp only [counterX, lineB'Q, affine_mem_slope] at h
    have hK := congrArg TableOctonion.K h
    simp [oj] at hK
    norm_num at hK
  rintro ⟨O, h1, h2, h3⟩
  have hOX : O = counterX :=
    PartialLinear.eq_of_ne_line hne h1 hX_A'P h3 hX_C'R
  exact hX_not_B'Q (hOX ▸ h2)

/-- The octonion plane fails the converse Bricard property. -/
theorem not_converseBricardProperty_octonionPlane :
    ¬ ConverseBricardProperty (ProjPoint TableOctonion) (ProjLine TableOctonion) := by
  intro hCB
  exact counter_lines_not_concurrent
    (hCB isTriangle_counterABC isTriangle_counterA'B'C'
      counter_vertices_ne.1 counter_vertices_ne.2.1 counter_vertices_ne.2.2
      counter_sides_ne.1 counter_sides_ne.2.1 counter_sides_ne.2.2 counter_DEF_collinear)

/-- There exists a Moufang plane (satisfying `(D10)`) in which the converse Bricard property fails.
-/
theorem exists_moufangPlane_not_converseBricardProperty :
    ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
      IsMoufangPlane P L ∧ ¬ ConverseBricardProperty P L :=
  ⟨ProjPoint TableOctonion, ProjLine TableOctonion, inferInstance, inferInstance,
    isMoufangPlane_octonionPlane, not_converseBricardProperty_octonionPlane⟩

/-- There exists a projective plane satisfying `(D9)` in which the converse Bricard property
fails. -/
theorem exists_d9Property_not_converseBricardProperty :
    ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
      D9Property P L ∧ ¬ ConverseBricardProperty P L :=
  ⟨ProjPoint TableOctonion, ProjLine TableOctonion, inferInstance, inferInstance,
    d9Property_octonionPlane, not_converseBricardProperty_octonionPlane⟩

end Counterexample

/-! ### 3. Compiled-source Section 4 arithmetic discrepancies and repairs -/

section Section4Discrepancies

/-- Arithmetic verification of the inverse and line-incidence discrepancies in the computation of
the side `A'C'` and its intersection `Q` with `AC`. -/
theorem section4_line215_inv_discrepancy :
    let zInvPaper : TableOctonion := (-1 / 2 : ℝ) • oi - (1 / 2 : ℝ) • ok
    let zInvTrue : TableOctonion := (-1 / 2 : ℝ) • oi + (1 / 2 : ℝ) • ok
    let lineA'C'Paper : ProjLine TableOctonion :=
      ProjLine.slope ⟨-1 / 2, -1 / 2, 0, -1 / 2, 0, 0, 0, 1 / 2⟩
        ⟨1 / 2, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2⟩
    let QPaper : ProjPoint TableOctonion :=
      ProjPoint.affine ⟨1 / 2, 1 / 2, 0, -1 / 2, 0, 0, 0, 1 / 2⟩ 0
    (oi - ok) * zInvPaper ≠ 1 ∧
    (oi - ok) * zInvTrue = 1 ∧
    counterC' ∉ lineA'C'Paper ∧
    QPaper ∉ lineA'C' ∧
    (counterQ ∈ isTriangle_counterABC.sideAC ∧ counterQ ∈ isTriangle_counterA'B'C'.sideAC) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg TableOctonion.re h
    simp [oi, ok] at hre
    norm_num at hre
  · (ext <;> simp [oi, ok]); all_goals norm_num
  · intro h
    simp only [counterC', affine_mem_slope] at h
    have hre := congrArg TableOctonion.re h
    simp [ok] at hre
    norm_num at hre
  · intro h
    simp only [lineA'C', affine_mem_slope] at h
    have hre := congrArg TableOctonion.re h
    simp at hre
    norm_num at hre
  · rw [sideAC_ABC_eq, sideAC_A'B'C'_eq]
    refine ⟨by simp [counterQ], ?_⟩
    simp only [counterQ, lineA'C', affine_mem_slope]
    (ext <;> simp); all_goals norm_num

/-- Arithmetic verification of the point `R` sign discrepancy on `l` and its repair on `AB ∩ A'B'`.
-/
theorem section4_line222_pointR_discrepancy :
    let RPaper : ProjPoint TableOctonion :=
      ProjPoint.infSlope ⟨-1 / 2, 1 / 2, -1 / 2, 0, -1 / 2, 0, 0, 0⟩
    RPaper ∉ lineA'B' ∧
    (counterR ∈ isTriangle_counterABC.sideAB ∧ counterR ∈ isTriangle_counterA'B'C'.sideAB) := by
  refine ⟨?_, ?_⟩
  · intro h
    simp only [lineA'B', infSlope_mem_slope] at h
    have hl := congrArg TableOctonion.l h
    simp at hl
  · rw [sideAB_ABC_eq, sideAB_A'B'C'_eq]
    refine ⟨by simp [counterR], ?_⟩
    simp only [counterR, lineA'B', infSlope_mem_slope]
    (ext <;> simp); all_goals norm_num

/-- Arithmetic verification of the coordinate discrepancies for the paper's lines `A'P`, `B'Q`,
`C'R` together with incidence of the repaired lines. -/
theorem section4_line224_lines_discrepancy :
    let A'PPaper : ProjLine TableOctonion :=
      ProjLine.slope ⟨0, 1 / 2, 0, 0, 1 / 2, 0, -1 / 2, -1 / 2⟩
        ⟨1 / 2, 0, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0⟩
    let B'QPaper : ProjLine TableOctonion :=
      ProjLine.slope ⟨0, 0, 1 / 2, 0, -1 / 6, -1 / 6, -1 / 6, 0⟩
        ⟨0, 0, -1 / 2, 0, -1 / 6, 1 / 6, -1 / 6, 0⟩
    let C'RPaper : ProjLine TableOctonion :=
      ProjLine.slope ⟨1 / 2, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0, 0⟩
        ⟨0, 0, 0, 1 / 2, 0, 1 / 2, -1 / 2, -1 / 2⟩
    counterA' ∉ A'PPaper ∧
    counterB' ∉ B'QPaper ∧
    counterR ∉ C'RPaper ∧
    (counterA' ∈ lineA'P ∧ counterP ∈ lineA'P) ∧
    (counterB' ∈ lineB'Q ∧ counterQ ∈ lineB'Q) ∧
    (counterC' ∈ lineC'R ∧ counterR ∈ lineC'R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [counterA', affine_mem_slope] at h
    have hre := congrArg TableOctonion.re h
    simp [oi] at hre
  · intro h
    simp only [counterB', affine_mem_slope] at h
    have hI := congrArg TableOctonion.I h
    simp [oj] at hI
    norm_num at hI
  · intro h
    simp only [counterR, infSlope_mem_slope] at h
    have hl := congrArg TableOctonion.l h
    simp at hl
  · have h := (mkLine_eq_iff
      (ne_mkPoint_sideBC isTriangle_counterA'B'C' counter_sides_ne.1)).mp counter_lines_eq.1
    rwa [counterP_eq] at h
  · have h := (mkLine_eq_iff
      (ne_mkPoint_sideAC isTriangle_counterA'B'C' counter_sides_ne.2.1)).mp counter_lines_eq.2.1
    rwa [counterQ_eq] at h
  · have h := (mkLine_eq_iff
      (ne_mkPoint_sideAB isTriangle_counterA'B'C' counter_sides_ne.2.2)).mp counter_lines_eq.2.2
    rwa [counterR_eq] at h

/-- Arithmetic verification of the inverse and intersection discrepancies for `A'P ∩ C'R` together
with the true intersection `counterX ∈ A'P ∩ C'R \ B'Q`. -/
theorem section4_line227_inv_and_inter_discrepancy :
    let z : TableOctonion := ⟨0, 1 / 2, 1 / 2, 0, 0, 0, 1 / 2, 1 / 2⟩
    let zInvPaper : TableOctonion := ⟨1 / 4, 1 / 2, -1 / 4, 0, 0, 0, -1 / 4, -1 / 4⟩
    let zInvTrue : TableOctonion := ⟨0, -1 / 2, -1 / 2, 0, 0, 0, -1 / 2, -1 / 2⟩
    let XPaper : ProjPoint TableOctonion :=
      ProjPoint.affine ⟨1 / 4, 1 / 4, -1 / 2, 1 / 4, 1 / 4, 1 / 4, 0, 1 / 4⟩
        ⟨-5 / 8, 1 / 4, 1 / 2, -5 / 8, -1 / 2, -3 / 4, 1 / 2, 1 / 8⟩
    let A'PPaper : ProjLine TableOctonion :=
      ProjLine.slope ⟨0, 1 / 2, 0, 0, 1 / 2, 0, -1 / 2, -1 / 2⟩
        ⟨1 / 2, 0, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0⟩
    let C'RPaper : ProjLine TableOctonion :=
      ProjLine.slope ⟨1 / 2, -1 / 2, 1 / 2, 0, 1 / 2, 0, 0, 0⟩
        ⟨0, 0, 0, 1 / 2, 0, 1 / 2, -1 / 2, -1 / 2⟩
    z * zInvPaper ≠ 1 ∧
    z * zInvTrue = 1 ∧
    XPaper ∉ lineA'P ∧
    XPaper ∉ lineC'R ∧
    XPaper ∉ A'PPaper ∧
    XPaper ∉ C'RPaper ∧
    (counterX ∈ lineA'P ∧ counterX ∈ lineC'R ∧ counterX ∉ lineB'Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg TableOctonion.re h
    simp at hre
    norm_num at hre
  · (ext <;> simp); norm_num
  · intro h
    simp only [lineA'P, affine_mem_slope] at h
    have hi := congrArg TableOctonion.i h
    simp at hi
    norm_num at hi
  · intro h
    simp only [lineC'R, affine_mem_slope] at h
    have hi := congrArg TableOctonion.i h
    simp at hi
    norm_num at hi
  · intro h
    simp only [affine_mem_slope] at h
    have hre := congrArg TableOctonion.re h
    simp at hre
    norm_num at hre
  · intro h
    simp only [affine_mem_slope] at h
    have hre := congrArg TableOctonion.re h
    simp at hre
    norm_num at hre
  · refine ⟨?_, ?_, ?_⟩
    · simp only [counterX, lineA'P, affine_mem_slope]; ext <;> simp [oj] <;> norm_num
    · simp only [counterX, lineC'R, affine_mem_slope]; ext <;> simp [oj] <;> norm_num
    · intro h
      simp only [counterX, lineB'Q, affine_mem_slope] at h
      have hK := congrArg TableOctonion.K h
      simp [oj] at hK
      norm_num at hK

end Section4Discrepancies

end Papers.arxiv_2311_17209

end
