module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Cover

import Mathlib.Algebra.Order.Group.Defs

/-!
# Preliminaries: $\mathrm{FL}_e$-Algebras, Discrete Orders, and Bunches of Layer Groups

This module formalizes Section 2 (`Preliminaries`, lines 424–565) of Sándor Jenei, *"Densification
in classes of involutive commutative residuated lattices"* (`arXiv:2312.05845`):
upper/lower neighbors and discretely ordered posets/groups, $\mathrm{FL}_e$-algebras extending
`CommResiduatedLattice`, residual complementation, involutive, odd, even, and idempotent-symmetric
$\mathrm{FL}_e$-algebras, dense orders and gaps, direct systems of algebras and direct system
homomorphisms, and bunches of layer groups (`DEFbunch`).

## Main declarations

- `upperNeighbor`, `lowerNeighbor`, `IsDiscretelyOrdered`: neighbor operations and discrete
  ordering with ordered-group translation calculus.
- `FLeAlgebra`, `BoundedFLeAlgebra`, `resCompl`, `IsInvolutiveFLe`, `IsOddFLe`, `IsEvenFLe`,
  `IsOddOrEvenFLe`, `IsIdempSymmetric`, `IsLinearFLe`: $\mathrm{FL}_e$-algebras and subclasses.
- `IsDenseOrder`, `IsGap`: order-theoretic density and gaps.
- `FLeHom`, `FLeEmbedding`, `FLeIso`, `BoundedFLeEmbedding`: morphisms.
- `DirectSystem`, `DirectSystemHom`, `BunchPart`, `BunchOfLayerGroups`, `BunchIso`,
  `BunchEmbedding`: direct systems and bunches of layer groups.

## Source correspondence

- `IULfp_SSC.tex` (Section 2, lines 424–565):
  - `upperNeighbor`, `lowerNeighbor`, `IsDiscretelyOrdered` (lines 426–430).
  - `FLeAlgebra`, `resCompl`, `IsInvolutiveFLe`, `IsOddFLe`, `IsEvenFLe`, `IsOddOrEvenFLe`
    (lines 431–458).
  - `DirectSystem`, `DirectSystemHom` (`homodirsyst`, Fig. `HomoM`, l.462–495).
  - `BunchPart`, `BunchOfLayerGroups` (`DEFbunch`, `(G1)`, `(G3)`, `(G2)`, l.514–549).
  - `IsDenseOrder`, `IsGap`, `IsIdempSymmetric` (lines 552–565).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

section NeighborsAndDiscrete

/-- The upper neighbor $x_\uparrow$ of $x$ in a poset: the unique cover of $x$ if a unique cover
exists, and $x$ otherwise. -/
noncomputable def upperNeighbor {X : Type*} [PartialOrder X] (x : X) : X :=
  by classical exact if h : ∃! y : X, x ⋖ y then Classical.choose h.exists else x

/-- The lower neighbor $x_\downarrow$ of $x$ in a poset: the unique cocover of $x$ if a unique
cocover exists, and $x$ otherwise. -/
noncomputable def lowerNeighbor {X : Type*} [PartialOrder X] (x : X) : X :=
  by classical exact if h : ∃! y : X, y ⋖ x then Classical.choose h.exists else x

/-- A poset is discretely ordered if $x_\downarrow < x < x_\uparrow$ for every element $x$. -/
def IsDiscretelyOrdered (X : Type*) [PartialOrder X] : Prop :=
  ∀ x : X, lowerNeighbor x < x ∧ x < upperNeighbor x

/-- Unfolding lemma for `IsDiscretelyOrdered`. -/
@[simp, grind =]
theorem isDiscretelyOrdered_iff {X : Type*} [PartialOrder X] :
    IsDiscretelyOrdered X ↔ ∀ x : X, lowerNeighbor x < x ∧ x < upperNeighbor x := Iff.rfl

section LinearOrderNeighbors
variable {X : Type*} [LinearOrder X]

private lemma covBy_unique_right {x y z : X} (hy : x ⋖ y) (hz : x ⋖ z) : y = z := by
  rcases lt_trichotomy y z with hyz | rfl | hzy
  · exact absurd hyz (fun h ↦ hz.2 hy.1 h)
  · rfl
  · exact absurd hzy (fun h ↦ hy.2 hz.1 h)

private lemma covBy_unique_left {x y z : X} (hy : y ⋖ x) (hz : z ⋖ x) : y = z := by
  rcases lt_trichotomy y z with h | rfl | h
  · exact absurd h (fun hlt ↦ hy.2 hlt hz.1)
  · rfl
  · exact absurd h (fun hlt ↦ hz.2 hlt hy.1)

/-- In a linear order, if $x \lessdot y$ then $x_\uparrow = y$. -/
theorem upperNeighbor_eq_of_covBy {x y : X} (h : x ⋖ y) : upperNeighbor x = y := by
  classical
  have hu : ∃! z : X, x ⋖ z := ⟨y, h, fun z hz ↦ covBy_unique_right hz h⟩
  simp only [upperNeighbor, hu, ↓reduceDIte]
  exact hu.unique (Classical.choose_spec hu.exists) h

/-- In a linear order, if $y \lessdot x$ then $x_\downarrow = y$. -/
theorem lowerNeighbor_eq_of_covBy {x y : X} (h : y ⋖ x) : lowerNeighbor x = y := by
  classical
  have hu : ∃! z : X, z ⋖ x := ⟨y, h, fun z hz ↦ covBy_unique_left hz h⟩
  simp only [lowerNeighbor, hu, ↓reduceDIte]
  exact hu.unique (Classical.choose_spec hu.exists) h

/-- In a linear order, $x \le x_\uparrow$. -/
theorem le_upperNeighbor (x : X) : x ≤ upperNeighbor x := by
  classical
  by_cases h : ∃! y : X, x ⋖ y
  · simp only [upperNeighbor, h, ↓reduceDIte]
    exact (Classical.choose_spec h.exists).1.le
  · simp only [upperNeighbor, h, ↓reduceDIte, le_rfl]

/-- In a linear order, $x_\downarrow \le x$. -/
theorem lowerNeighbor_le (x : X) : lowerNeighbor x ≤ x := by
  classical
  by_cases h : ∃! y : X, y ⋖ x
  · simp only [lowerNeighbor, h, ↓reduceDIte]
    exact (Classical.choose_spec h.exists).1.le
  · simp only [lowerNeighbor, h, ↓reduceDIte, le_rfl]

/-- In a linear order, if $x < x_\uparrow$ then $x \lessdot x_\uparrow$. -/
theorem covBy_upperNeighbor_of_lt {x : X} (hx : x < upperNeighbor x) :
    x ⋖ upperNeighbor x := by
  classical
  by_cases h : ∃! y : X, x ⋖ y
  · simp only [upperNeighbor, h, ↓reduceDIte]
    exact Classical.choose_spec h.exists
  · simp only [upperNeighbor, h, ↓reduceDIte, lt_self_iff_false] at hx

/-- In a linear order, if $x_\downarrow < x$ then $x_\downarrow \lessdot x$. -/
theorem lowerNeighbor_covBy_of_lt {x : X} (hx : lowerNeighbor x < x) :
    lowerNeighbor x ⋖ x := by
  classical
  by_cases h : ∃! y : X, y ⋖ x
  · simp only [lowerNeighbor, h, ↓reduceDIte]
    exact Classical.choose_spec h.exists
  · simp only [lowerNeighbor, h, ↓reduceDIte, lt_self_iff_false] at hx

/-- In a discretely ordered linear order, $(x_\downarrow)_\uparrow = x$. -/
@[simp] theorem upperNeighbor_lowerNeighbor [Fact (IsDiscretelyOrdered X)] (x : X) :
    upperNeighbor (lowerNeighbor x) = x :=
  upperNeighbor_eq_of_covBy
    (lowerNeighbor_covBy_of_lt (Fact.out (p := IsDiscretelyOrdered X) x).1)

/-- In a discretely ordered linear order, $(x_\uparrow)_\downarrow = x$. -/
@[simp] theorem lowerNeighbor_upperNeighbor [Fact (IsDiscretelyOrdered X)] (x : X) :
    lowerNeighbor (upperNeighbor x) = x :=
  lowerNeighbor_eq_of_covBy
    (covBy_upperNeighbor_of_lt (Fact.out (p := IsDiscretelyOrdered X) x).2)

/-- For a discretely ordered linear order, $x < y \iff x_\uparrow \le y$. -/
theorem lt_iff_upperNeighbor_le {x y : X} (hx : x < upperNeighbor x) :
    x < y ↔ upperNeighbor x ≤ y := by
  have hcov := covBy_upperNeighbor_of_lt hx
  refine ⟨fun hxy ↦ ?_, fun hle ↦ hx.trans_le hle⟩
  by_contra hnot
  exact hcov.2 hxy (lt_of_not_ge hnot)

/-- For a discretely ordered linear order, $x < y \iff x \le y_\downarrow$. -/
theorem lt_iff_le_lowerNeighbor {x y : X} (hy : lowerNeighbor y < y) :
    x < y ↔ x ≤ lowerNeighbor y := by
  have hcov := lowerNeighbor_covBy_of_lt hy
  refine ⟨fun hxy ↦ ?_, fun hle ↦ hle.trans_lt hy⟩
  by_contra hnot
  exact hcov.2 (lt_of_not_ge hnot) hxy

end LinearOrderNeighbors

section OrderedGroupNeighbors
variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

/-- Left multiplication by $c$ preserves covering relations in an ordered abelian group. -/
theorem mul_covBy_mul_left_iff {c x y : G} : c * x ⋖ c * y ↔ x ⋖ y := by
  constructor
  · intro h
    refine ⟨(mul_lt_mul_iff_left c).mp h.1, fun {z} hxz hzy ↦ ?_⟩
    exact h.2 ((mul_lt_mul_iff_left c).mpr hxz) ((mul_lt_mul_iff_left c).mpr hzy)
  · intro h
    refine ⟨(mul_lt_mul_iff_left c).mpr h.1, fun {z} hxz hzy ↦ ?_⟩
    have h1 : x < c⁻¹ * z := by
      simpa [inv_mul_cancel_left] using (mul_lt_mul_iff_left (c⁻¹)).mpr hxz
    have h2 : c⁻¹ * z < y := by
      simpa [inv_mul_cancel_left] using (mul_lt_mul_iff_left (c⁻¹)).mpr hzy
    exact h.2 h1 h2

/-- Taking inverses reverses covering relations in an ordered abelian group. -/
theorem inv_covBy_inv_iff {x y : G} : y⁻¹ ⋖ x⁻¹ ↔ x ⋖ y := by
  constructor
  · intro h
    refine ⟨inv_lt_inv_iff.mp h.1, fun {z} hxz hzy ↦ ?_⟩
    exact h.2 (inv_lt_inv_iff.mpr hzy) (inv_lt_inv_iff.mpr hxz)
  · intro h
    refine ⟨inv_lt_inv_iff.mpr h.1, fun {z} hxz hzy ↦ ?_⟩
    rw [← inv_inv z] at hxz hzy
    exact h.2 (inv_lt_inv_iff.mp hzy) (inv_lt_inv_iff.mp hxz)

/-- Left translation commutes with `upperNeighbor` in an ordered abelian group. -/
@[simp] theorem upperNeighbor_mul_left (c x : G) :
    upperNeighbor (c * x) = c * upperNeighbor x := by
  classical
  by_cases hx : ∃! y : G, x ⋖ y
  · obtain ⟨y, hy, _⟩ := hx
    have hcy : c * x ⋖ c * y := mul_covBy_mul_left_iff.mpr hy
    rw [upperNeighbor_eq_of_covBy hy, upperNeighbor_eq_of_covBy hcy]
  · have hcx : ¬ ∃! y : G, c * x ⋖ y := by
      rintro ⟨y, hy, _⟩
      have hy' : x ⋖ c⁻¹ * y := by
        simpa [inv_mul_cancel_left] using (mul_covBy_mul_left_iff (c := c⁻¹)).mpr hy
      exact hx ⟨c⁻¹ * y, hy', fun z hz ↦ covBy_unique_right hz hy'⟩
    simp only [upperNeighbor, hx, hcx, ↓reduceDIte]

/-- Left translation commutes with `lowerNeighbor` in an ordered abelian group. -/
@[simp] theorem lowerNeighbor_mul_left (c x : G) :
    lowerNeighbor (c * x) = c * lowerNeighbor x := by
  classical
  by_cases hx : ∃! y : G, y ⋖ x
  · obtain ⟨y, hy, _⟩ := hx
    have hcy : c * y ⋖ c * x := mul_covBy_mul_left_iff.mpr hy
    rw [lowerNeighbor_eq_of_covBy hy, lowerNeighbor_eq_of_covBy hcy]
  · have hcx : ¬ ∃! y : G, y ⋖ c * x := by
      rintro ⟨y, hy, _⟩
      have hy' : c⁻¹ * y ⋖ x := by
        simpa [inv_mul_cancel_left] using (mul_covBy_mul_left_iff (c := c⁻¹)).mpr hy
      exact hx ⟨c⁻¹ * y, hy', fun z hz ↦ covBy_unique_left hz hy'⟩
    simp only [lowerNeighbor, hx, hcx, ↓reduceDIte]

/-- In an ordered abelian group, `(upperNeighbor x)⁻¹ = lowerNeighbor (x⁻¹)`. -/
@[simp] theorem upperNeighbor_inv (x : G) :
    (upperNeighbor x)⁻¹ = lowerNeighbor (x⁻¹) := by
  classical
  by_cases hx : ∃! y : G, x ⋖ y
  · obtain ⟨y, hy, _⟩ := hx
    rw [upperNeighbor_eq_of_covBy hy, lowerNeighbor_eq_of_covBy (inv_covBy_inv_iff.mpr hy)]
  · have hix : ¬ ∃! y : G, y ⋖ x⁻¹ := by
      rintro ⟨y, hy, _⟩
      have hy' : x ⋖ y⁻¹ := inv_covBy_inv_iff.mp (by simpa using hy)
      exact hx ⟨y⁻¹, hy', fun z hz ↦ covBy_unique_right hz hy'⟩
    simp only [upperNeighbor, lowerNeighbor, hx, hix, ↓reduceDIte]

/-- In an ordered abelian group, `(lowerNeighbor x)⁻¹ = upperNeighbor (x⁻¹)`. -/
@[simp] theorem lowerNeighbor_inv (x : G) :
    (lowerNeighbor x)⁻¹ = upperNeighbor (x⁻¹) := by
  have h := congrArg Inv.inv (upperNeighbor_inv (x⁻¹))
  simpa only [inv_inv] using h.symm

/-- In an ordered abelian group, discreteness is equivalent to `1` having a lower neighbor below
`1` (equivalently an upper cover of `1`). -/
theorem isDiscretelyOrdered_iff_lowerNeighbor_one_lt :
    IsDiscretelyOrdered G ↔ lowerNeighbor (1 : G) < 1 := by
  refine ⟨fun h ↦ (h 1).1, fun h1 x ↦ ?_⟩
  have h1' : (1 : G) < (lowerNeighbor (1 : G))⁻¹ := one_lt_inv'.mpr h1
  have hup : (1 : G) < upperNeighbor (1 : G) := by
    simpa only [lowerNeighbor_inv, inv_one] using h1'
  constructor
  · calc lowerNeighbor x = lowerNeighbor (x * 1) := by rw [mul_one]
      _ = x * lowerNeighbor (1 : G) := lowerNeighbor_mul_left x 1
      _ < x * 1 := (mul_lt_mul_iff_left x).mpr h1
      _ = x := mul_one x
  · calc x = x * 1 := (mul_one x).symm
      _ < x * upperNeighbor (1 : G) := (mul_lt_mul_iff_left x).mpr hup
      _ = upperNeighbor (x * 1) := (upperNeighbor_mul_left x 1).symm
      _ = upperNeighbor x := by rw [mul_one]

/-- When an ordered abelian group `G` is discretely ordered,
`x < y ↔ x * (lowerNeighbor 1)⁻¹ ≤ y`. -/
theorem lt_iff_mul_inv_lowerNeighbor_le (hd : IsDiscretelyOrdered G) {x y : G} :
    x < y ↔ x * (lowerNeighbor (1 : G))⁻¹ ≤ y := by
  have hup : upperNeighbor x = x * (lowerNeighbor (1 : G))⁻¹ := by
    calc upperNeighbor x = upperNeighbor (x * 1) := by rw [mul_one]
      _ = x * upperNeighbor (1 : G) := upperNeighbor_mul_left x 1
      _ = x * (lowerNeighbor (1 : G))⁻¹ := by rw [lowerNeighbor_inv, inv_one]
  rw [lt_iff_upperNeighbor_le (hd x).2, hup]

/-- In a discretely ordered abelian group, `lowerNeighbor x = x * lowerNeighbor 1`. -/
theorem lowerNeighbor_eq_mul_lowerNeighbor_one (x : G) :
    lowerNeighbor x = x * lowerNeighbor (1 : G) := by
  simpa using lowerNeighbor_mul_left x 1

/-- In a discretely ordered abelian group, `upperNeighbor x = x * upperNeighbor 1`. -/
theorem upperNeighbor_eq_mul_upperNeighbor_one (x : G) :
    upperNeighbor x = x * upperNeighbor (1 : G) := by
  simpa using upperNeighbor_mul_left x 1

omit [IsOrderedMonoid G] in
/-- Every discretely ordered abelian group is nontrivial (`lowerNeighbor 1 ≠ 1`). -/
theorem nontrivial_of_isDiscretelyOrdered (hd : IsDiscretelyOrdered G) : Nontrivial G :=
  ⟨⟨lowerNeighbor (1 : G), 1, (hd 1).1.ne⟩⟩

end OrderedGroupNeighbors

end NeighborsAndDiscrete

section FLeAlgebras

/-- An $\mathrm{FL}_e$-algebra (pointed commutative residuated lattice) is a commutative residuated
lattice `CommResiduatedLattice L` equipped with a distinguished falsum constant `falsum : L`. -/
class FLeAlgebra (L : Type*) extends CommResiduatedLattice L where
  /-- The falsum constant $f$. -/
  falsum : L

/-- A bounded $\mathrm{FL}_e$-algebra is an $\mathrm{FL}_e$-algebra with bottom `⊥` and top `⊤`. -/
class BoundedFLeAlgebra (L : Type*) extends FLeAlgebra L, BoundedOrder L

/-- Residual complement operation $x' := x \to f$ in an $\mathrm{FL}_e$-algebra. -/
def resCompl {L : Type*} [FLeAlgebra L] (x : L) : L := x ⇨ FLeAlgebra.falsum

/-- Definitional unfolding of `resCompl`. -/
theorem resCompl_def {L : Type*} [FLeAlgebra L] (x : L) :
    resCompl x = x ⇨ FLeAlgebra.falsum := rfl

/-- An $\mathrm{FL}_e$-algebra is involutive if $(x')' = x$ for all $x$. -/
class IsInvolutiveFLe (L : Type*) [FLeAlgebra L] : Prop where
  /-- Double residual negation law $(x')' = x$. -/
  resCompl_resCompl : ∀ x : L, resCompl (resCompl x) = x

/-- An $\mathrm{FL}_e$-algebra is odd if $1' = 1$ (equivalently $f = 1$). -/
class IsOddFLe (L : Type*) [FLeAlgebra L] : Prop where
  /-- Fixed-point negation at the monoidal unit $t' = t$. -/
  resCompl_one : resCompl (1 : L) = 1

/-- An $\mathrm{FL}_e$-algebra is even if $x < 1 \iff x \le f$ for all $x$. -/
class IsEvenFLe (L : Type*) [FLeAlgebra L] : Prop where
  /-- Evenness quasi-identities: $x < 1 \iff x \le f$. -/
  lt_one_iff_le_falsum : ∀ x : L, x < 1 ↔ x ≤ FLeAlgebra.falsum

/-- An $\mathrm{FL}_e$-algebra is either odd or even. -/
def IsOddOrEvenFLe (L : Type*) [FLeAlgebra L] : Prop := IsOddFLe L ∨ IsEvenFLe L

/-- Idempotent symmetry: the residual complement of every idempotent is idempotent. -/
def IsIdempSymmetric (L : Type*) [FLeAlgebra L] : Prop :=
  ∀ x : L, x * x = x → resCompl x * resCompl x = resCompl x

/-- Typeclass asserting that an $\mathrm{FL}_e$-algebra (or commutative residuated lattice) is
linearly ordered with respect to its lattice order (avoiding `Lattice` diamonds). -/
class IsLinearFLe (X : Type*) [CommResiduatedLattice X] : Prop where
  /-- Totality of the lattice partial order. -/
  le_total : ∀ x y : X, x ≤ y ∨ y ≤ x

/-- A poset with at least two elements is dense if between any $a < b$ there exists $c$ with
$a < c < b$. -/
def IsDenseOrder (X : Type*) [PartialOrder X] : Prop :=
  Nontrivial X ∧ DenselyOrdered X

/-- A pair $(a, b)$ is a gap in a poset if $a < b$ and there is no element strictly between $a$ and
$b$. -/
def IsGap {X : Type*} [PartialOrder X] (a b : X) : Prop :=
  a < b ∧ ¬ ∃ c : X, a < c ∧ c < b

section FLeCalculus
variable {L : Type*} [FLeAlgebra L]

/-- Fundamental residual complement equivalence $x \cdot y \le f \iff y \le x'$. -/
theorem mul_le_falsum_iff {x y : L} : x * y ≤ FLeAlgebra.falsum ↔ y ≤ resCompl x :=
  CommResiduatedLattice.mul_le_iff_le_himp

/-- Self-cancellation $x \cdot x' \le f$. -/
theorem mul_resCompl_le_falsum (x : L) : x * resCompl x ≤ FLeAlgebra.falsum :=
  CommResiduatedLattice.mul_himp_le x FLeAlgebra.falsum

/-- Residual complement is antitone: $x \le y \implies y' \le x'$. -/
theorem resCompl_antitone : Antitone (resCompl : L → L) := by
  intro x y hxy
  rw [← mul_le_falsum_iff]
  exact (ResiduatedLattice.mul_mono hxy le_rfl).trans (mul_resCompl_le_falsum y)

/-- In any $\mathrm{FL}_e$-algebra, $x \le (x')'$. -/
theorem le_resCompl_resCompl (x : L) : x ≤ resCompl (resCompl x) :=
  mul_le_falsum_iff.mp (mul_comm (resCompl x) x ▸ mul_resCompl_le_falsum x)

/-- $1' = f$ in any $\mathrm{FL}_e$-algebra. -/
@[simp, grind =] theorem resCompl_one_eq_falsum : resCompl (1 : L) = FLeAlgebra.falsum :=
  CommResiduatedLattice.one_himp FLeAlgebra.falsum

/-- An $\mathrm{FL}_e$-algebra is odd if and only if $f = 1$. -/
theorem isOddFLe_iff_falsum_eq_one : IsOddFLe L ↔ (FLeAlgebra.falsum : L) = 1 :=
  ⟨fun h ↦ by simpa only [resCompl_one_eq_falsum] using h.resCompl_one,
   fun h ↦ ⟨by rw [resCompl_one_eq_falsum, h]⟩⟩

/-- In an odd $\mathrm{FL}_e$-algebra, $f = 1$. -/
@[simp] theorem falsum_eq_one [h : IsOddFLe L] : (FLeAlgebra.falsum : L) = 1 :=
  isOddFLe_iff_falsum_eq_one.mp h

/-- In an odd $\mathrm{FL}_e$-algebra, $1' = 1$. -/
theorem resCompl_one [h : IsOddFLe L] : resCompl (1 : L) = 1 := h.resCompl_one

/-- `resCompl` reverses joins to meets in any $\mathrm{FL}_e$-algebra: `(x ⊔ y)' = x' ⊓ y'`. -/
@[simp] theorem resCompl_sup (x y : L) : resCompl (x ⊔ y) = resCompl x ⊓ resCompl y := by
  apply le_antisymm
  · exact le_inf (resCompl_antitone le_sup_left) (resCompl_antitone le_sup_right)
  · rw [← mul_le_falsum_iff, ResiduatedLattice.sup_mul]
    exact sup_le ((ResiduatedLattice.mul_mono le_rfl inf_le_left).trans (mul_resCompl_le_falsum x))
      ((ResiduatedLattice.mul_mono le_rfl inf_le_right).trans (mul_resCompl_le_falsum y))

end FLeCalculus

section InvolutiveCalculus
variable {L : Type*} [FLeAlgebra L] [IsInvolutiveFLe L]

/-- Double negation cancellation $(x')' = x$. -/
@[simp, grind =] theorem resCompl_resCompl (x : L) : resCompl (resCompl x) = x :=
  IsInvolutiveFLe.resCompl_resCompl x

/-- Equivalence $x \le y' \iff y \le x'$ in an involutive $\mathrm{FL}_e$-algebra. -/
theorem le_resCompl_comm {x y : L} : x ≤ resCompl y ↔ y ≤ resCompl x :=
  ⟨fun h ↦ (le_resCompl_resCompl y).trans (by
    simpa only [resCompl_resCompl] using resCompl_antitone h),
   fun h ↦ (le_resCompl_resCompl x).trans (by
    simpa only [resCompl_resCompl] using resCompl_antitone h)⟩

/-- In an involutive $\mathrm{FL}_e$-algebra, $x' \le y' \iff y \le x$. -/
@[simp, grind =] theorem resCompl_le_resCompl_iff {x y : L} :
    resCompl x ≤ resCompl y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using resCompl_antitone h, fun h ↦ resCompl_antitone h⟩

/-- In an involutive $\mathrm{FL}_e$-algebra, $x' < y' \iff y < x$. -/
@[simp, grind =] theorem resCompl_lt_resCompl_iff {x y : L} :
    resCompl x < resCompl y ↔ y < x := by
  simp only [lt_iff_le_not_ge, resCompl_le_resCompl_iff]

/-- In an involutive $\mathrm{FL}_e$-algebra, $x' = y' \iff x = y$. -/
@[simp] theorem resCompl_eq_resCompl_iff {x y : L} :
    resCompl x = resCompl y ↔ x = y :=
  ⟨fun h ↦ by simpa using congrArg resCompl h, congrArg resCompl⟩

/-- `resCompl` is bijective on an involutive $\mathrm{FL}_e$-algebra. -/
theorem resCompl_injective : Function.Injective (resCompl : L → L) :=
  fun _ _ h ↦ resCompl_eq_resCompl_iff.mp h

/-- `resCompl` is surjective on an involutive $\mathrm{FL}_e$-algebra. -/
theorem resCompl_surjective : Function.Surjective (resCompl : L → L) :=
  fun x ↦ ⟨resCompl x, resCompl_resCompl x⟩

/-- In an involutive $\mathrm{FL}_e$-algebra, $x \cdot y \le z \iff x \cdot z' \le y'$. -/
theorem mul_le_iff_mul_resCompl_le {x y z : L} :
    x * y ≤ z ↔ x * resCompl z ≤ resCompl y := by
  have h0 : x * y ≤ z ↔ resCompl z * (x * y) ≤ FLeAlgebra.falsum := by
    simpa only [resCompl_resCompl] using (mul_le_falsum_iff (x := resCompl z) (y := x * y)).symm
  have heq : resCompl z * (x * y) = y * (x * resCompl z) := by
    rw [mul_comm, mul_assoc, mul_left_comm]
  rw [h0, heq, mul_le_falsum_iff]

/-- In an involutive $\mathrm{FL}_e$-algebra, $x \to y = (x \cdot y')'$. -/
theorem himp_eq_resCompl_mul_resCompl (x y : L) :
    x ⇨ y = resCompl (x * resCompl y) := by
  apply le_antisymm
  · rw [← resCompl_le_resCompl_iff, resCompl_resCompl]
    exact mul_le_iff_mul_resCompl_le.mp (CommResiduatedLattice.mul_himp_le x y)
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_le_iff_mul_resCompl_le]
    exact le_resCompl_resCompl (x * resCompl y)

/-- $(x \sqcap y)' = x' \sqcup y'$ in an involutive $\mathrm{FL}_e$-algebra. -/
@[simp] theorem resCompl_inf (x y : L) : resCompl (x ⊓ y) = resCompl x ⊔ resCompl y := by
  apply resCompl_injective
  rw [resCompl_resCompl, resCompl_sup, resCompl_resCompl, resCompl_resCompl]

/-- $f' = 1$ in an involutive $\mathrm{FL}_e$-algebra. -/
@[simp] theorem resCompl_falsum : resCompl (FLeAlgebra.falsum : L) = 1 := by
  simpa only [resCompl_one_eq_falsum] using resCompl_resCompl (1 : L)

omit [IsInvolutiveFLe L] in
/-- In an even involutive $\mathrm{FL}_e$-algebra, $f < 1$. -/
theorem falsum_lt_one [h : IsEvenFLe L] : (FLeAlgebra.falsum : L) < 1 :=
  (h.lt_one_iff_le_falsum FLeAlgebra.falsum).mpr le_rfl

omit [IsInvolutiveFLe L] in
/-- On a linearly ordered $\mathrm{FL}_e$-algebra, evenness is equivalent to $f \lessdot 1$. -/
theorem isEvenFLe_iff_covBy_of_linear [IsLinearFLe L] :
    IsEvenFLe L ↔ (FLeAlgebra.falsum : L) ⋖ (1 : L) where
  mp h := ⟨(h.lt_one_iff_le_falsum _).mpr le_rfl, fun {c} hfc hc1 ↦ by
    have hle := (h.lt_one_iff_le_falsum c).mp hc1
    exact not_lt_of_ge hle hfc⟩
  mpr h := ⟨fun x ↦ ⟨fun hx ↦ by
    rcases IsLinearFLe.le_total x FLeAlgebra.falsum with hxf | hfx
    · exact hxf
    · rcases eq_or_lt_of_le hfx with rfl | hlt
      · exact le_rfl
      · exact False.elim (h.2 hlt hx),
    fun hx ↦ hx.trans_lt h.1⟩⟩

/-- In a bounded involutive $\mathrm{FL}_e$-algebra, $\top' = \bot$. -/
@[simp] theorem resCompl_top {B : Type*} [BoundedFLeAlgebra B] [IsInvolutiveFLe B] :
    resCompl (⊤ : B) = ⊥ :=
  le_antisymm (resCompl_le_resCompl_iff.mp (by rw [resCompl_resCompl]; exact le_top)) bot_le

/-- In a bounded involutive $\mathrm{FL}_e$-algebra, $\bot' = \top$. -/
@[simp] theorem resCompl_bot {B : Type*} [BoundedFLeAlgebra B] [IsInvolutiveFLe B] :
    resCompl (⊥ : B) = ⊤ := by
  simpa only [resCompl_top] using resCompl_resCompl (⊤ : B)

end InvolutiveCalculus

section LinearFLeAPI
variable {X : Type*} [CommResiduatedLattice X] [IsLinearFLe X]

/-- Totality of `≤` on an `IsLinearFLe`. -/
theorem linearFLe_le_total (x y : X) : x ≤ y ∨ y ≤ x := IsLinearFLe.le_total x y

/-- Trichotomy on an `IsLinearFLe`. -/
theorem linearFLe_lt_trichotomy (x y : X) : x < y ∨ x = y ∨ y < x := by
  rcases linearFLe_le_total x y with hxy | hyx
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hlt
  · rcases eq_or_lt_of_le hyx with rfl | hlt
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hlt)

/-- Negation of `≤` yields `<` on an `IsLinearFLe`. -/
theorem linearFLe_lt_of_not_ge {x y : X} (h : ¬ y ≤ x) : x < y := by
  rcases linearFLe_le_total x y with hxy | hyx
  · exact lt_of_le_of_ne hxy (fun heq ↦ h (heq ▸ le_rfl))
  · exact False.elim (h hyx)

/-- Construct a `LinearOrder` on `X` from `[CommResiduatedLattice X] [IsLinearFLe X]`. Not a global
instance so it never creates a `Lattice` diamond. -/
@[instance_reducible]
noncomputable def IsLinearFLe.toLinearOrder : LinearOrder X := by
  classical
  exact @Lattice.toLinearOrder X _ (Classical.decEq X) (Classical.decRel _) (Classical.decRel _)
    ⟨IsLinearFLe.le_total⟩

end LinearFLeAPI

end FLeAlgebras

section Morphisms

/-- A homomorphism of $\mathrm{FL}_e$-algebras preserving `⊔`, `⊓`, `*`, `⇨`, `1`, and `falsum`. -/
structure FLeHom (L M : Type*) [FLeAlgebra L] [FLeAlgebra M] where
  /-- Underlying function of the $\mathrm{FL}_e$-homomorphism. -/
  toFun : L → M
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : L, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of binary meets `⊓`. -/
  map_inf' : ∀ x y : L, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of multiplication `*`. -/
  map_mul' : ∀ x y : L, toFun (x * y) = toFun x * toFun y
  /-- Preservation of residuation `⇨`. -/
  map_himp' : ∀ x y : L, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of the monoidal unit `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of the falsum constant `falsum`. -/
  map_falsum' : toFun FLeAlgebra.falsum = FLeAlgebra.falsum

namespace FLeHom
variable {L M N : Type*} [FLeAlgebra L] [FLeAlgebra M] [FLeAlgebra N]

instance instFunLike : FunLike (FLeHom L M) L M where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `FLeHom`. -/
@[ext] theorem ext {f g : FLeHom L M} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_sup (f : FLeHom L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp] theorem map_inf (f : FLeHom L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp] theorem map_mul (f : FLeHom L M) (x y : L) : f (x * y) = f x * f y := f.map_mul' x y
@[simp] theorem map_himp (f : FLeHom L M) (x y : L) : f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp] theorem map_one (f : FLeHom L M) : f 1 = 1 := f.map_one'
@[simp] theorem map_falsum (f : FLeHom L M) :
    f FLeAlgebra.falsum = FLeAlgebra.falsum := f.map_falsum'

/-- Every `FLeHom` preserves `resCompl`. -/
@[simp] theorem map_resCompl (f : FLeHom L M) (x : L) :
    f (resCompl x) = resCompl (f x) := by
  simp only [resCompl_def, map_himp, map_falsum]

/-- Every `FLeHom` is monotone. -/
theorem monotone (f : FLeHom L M) : Monotone f := by
  intro x y hxy
  rw [← inf_eq_left] at hxy ⊢
  rw [← f.map_inf, hxy]

omit [FLeAlgebra M] [FLeAlgebra N] in
/-- Identity `FLeHom`. -/
def id : FLeHom L L where
  toFun x := x
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := rfl
  map_himp' _ _ := rfl
  map_one' := rfl
  map_falsum' := rfl

/-- Composition of `FLeHom`s. -/
def comp (g : FLeHom M N) (f : FLeHom L M) : FLeHom L N where
  toFun x := g (f x)
  map_sup' x y := by simp
  map_inf' x y := by simp
  map_mul' x y := by simp
  map_himp' x y := by simp
  map_one' := by simp
  map_falsum' := by simp

omit [FLeAlgebra M] [FLeAlgebra N] in
@[simp] theorem id_apply (x : L) : (FLeHom.id (L := L)) x = x := rfl
@[simp] theorem comp_apply (g : FLeHom M N) (f : FLeHom L M) (x : L) :
    (g.comp f) x = g (f x) := rfl

end FLeHom

/-- An embedding of $\mathrm{FL}_e$-algebras: an injective `FLeHom`. -/
structure FLeEmbedding (L M : Type*) [FLeAlgebra L] [FLeAlgebra M] extends FLeHom L M where
  /-- Injectivity of the underlying map. -/
  inj' : Function.Injective toFun

namespace FLeEmbedding
variable {L M N : Type*} [FLeAlgebra L] [FLeAlgebra M] [FLeAlgebra N]

instance instFunLike : FunLike (FLeEmbedding L M) L M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Extensionality for `FLeEmbedding`. -/
@[ext] theorem ext {f g : FLeEmbedding L M} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

theorem injective (f : FLeEmbedding L M) : Function.Injective f := f.inj'

@[simp] theorem map_sup (f : FLeEmbedding L M) (x y : L) :
    f (x ⊔ y) = f x ⊔ f y := f.toFLeHom.map_sup x y
@[simp] theorem map_inf (f : FLeEmbedding L M) (x y : L) :
    f (x ⊓ y) = f x ⊓ f y := f.toFLeHom.map_inf x y
@[simp] theorem map_mul (f : FLeEmbedding L M) (x y : L) :
    f (x * y) = f x * f y := f.toFLeHom.map_mul x y
@[simp] theorem map_himp (f : FLeEmbedding L M) (x y : L) :
    f (x ⇨ y) = f x ⇨ f y := f.toFLeHom.map_himp x y
@[simp] theorem map_one (f : FLeEmbedding L M) : f 1 = 1 := f.toFLeHom.map_one
@[simp] theorem map_falsum (f : FLeEmbedding L M) :
    f FLeAlgebra.falsum = FLeAlgebra.falsum := f.toFLeHom.map_falsum
@[simp] theorem map_resCompl (f : FLeEmbedding L M) (x : L) :
    f (resCompl x) = resCompl (f x) := f.toFLeHom.map_resCompl x

/-- Order-embedding property $f(x) \le f(y) \iff x \le y$. -/
@[simp] theorem map_le_map_iff (f : FLeEmbedding L M) {x y : L} : f x ≤ f y ↔ x ≤ y :=
  ⟨fun h ↦ inf_eq_left.mp (f.injective (by rw [f.map_inf, inf_eq_left.mpr h])),
   fun h ↦ f.toFLeHom.monotone h⟩

/-- Strict order-embedding property $f(x) < f(y) \iff x < y$. -/
@[simp] theorem map_lt_map_iff (f : FLeEmbedding L M) {x y : L} : f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.map_le_map_iff]

omit [FLeAlgebra M] [FLeAlgebra N] in
/-- Identity `FLeEmbedding`. -/
def refl : FLeEmbedding L L :=
  ⟨FLeHom.id, Function.injective_id⟩

/-- Composition of `FLeEmbedding`s. -/
def comp (g : FLeEmbedding M N) (f : FLeEmbedding L M) : FLeEmbedding L N :=
  ⟨g.toFLeHom.comp f.toFLeHom, g.injective.comp f.injective⟩

omit [FLeAlgebra M] [FLeAlgebra N] in
@[simp] theorem refl_apply (x : L) : (FLeEmbedding.refl (L := L)) x = x := rfl
@[simp] theorem comp_apply (g : FLeEmbedding M N) (f : FLeEmbedding L M) (x : L) :
    (g.comp f) x = g (f x) := rfl

end FLeEmbedding

/-- A bounded $\mathrm{FL}_e$-embedding preserving `⊥` and `⊤` in addition to the $\mathrm{FL}_e$
signature. -/
structure BoundedFLeEmbedding (L M : Type*) [BoundedFLeAlgebra L] [BoundedFLeAlgebra M]
    extends FLeEmbedding L M where
  /-- Preservation of bottom `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of top `⊤`. -/
  map_top' : toFun ⊤ = ⊤

namespace BoundedFLeEmbedding
variable {L M N : Type*} [BoundedFLeAlgebra L] [BoundedFLeAlgebra M] [BoundedFLeAlgebra N]

instance instFunLike : FunLike (BoundedFLeEmbedding L M) L M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : BoundedFLeEmbedding L M} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_bot (f : BoundedFLeEmbedding L M) : f ⊥ = ⊥ := f.map_bot'
@[simp] theorem map_top (f : BoundedFLeEmbedding L M) : f ⊤ = ⊤ := f.map_top'

/-- Composition of bounded $\mathrm{FL}_e$-embeddings. -/
def comp (g : BoundedFLeEmbedding M N) (f : BoundedFLeEmbedding L M) :
    BoundedFLeEmbedding L N where
  toFLeEmbedding := g.toFLeEmbedding.comp f.toFLeEmbedding
  map_bot' := by change g (f ⊥) = ⊥; rw [f.map_bot, g.map_bot]
  map_top' := by change g (f ⊤) = ⊤; rw [f.map_top, g.map_top]

@[simp] theorem comp_apply (g : BoundedFLeEmbedding M N) (f : BoundedFLeEmbedding L M) (x : L) :
    (g.comp f) x = g (f x) := rfl

end BoundedFLeEmbedding

/-- An isomorphism of $\mathrm{FL}_e$-algebras: a bijective `FLeHom` bundled as an `Equiv`. -/
structure FLeIso (L M : Type*) [FLeAlgebra L] [FLeAlgebra M] extends L ≃ M where
  /-- Preservation of `⊔`. -/
  map_sup' : ∀ x y : L, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of `⊓`. -/
  map_inf' : ∀ x y : L, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : L, toFun (x * y) = toFun x * toFun y
  /-- Preservation of `⇨`. -/
  map_himp' : ∀ x y : L, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `falsum`. -/
  map_falsum' : toFun FLeAlgebra.falsum = FLeAlgebra.falsum

namespace FLeIso
variable {L M N : Type*} [FLeAlgebra L] [FLeAlgebra M] [FLeAlgebra N]

instance instFunLike : FunLike (FLeIso L M) L M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact Equiv.coe_fn_injective h

@[ext] theorem ext {f g : FLeIso L M} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_sup (f : FLeIso L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp] theorem map_inf (f : FLeIso L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp] theorem map_mul (f : FLeIso L M) (x y : L) : f (x * y) = f x * f y := f.map_mul' x y
@[simp] theorem map_himp (f : FLeIso L M) (x y : L) : f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp] theorem map_one (f : FLeIso L M) : f 1 = 1 := f.map_one'
@[simp] theorem map_falsum (f : FLeIso L M) :
    f FLeAlgebra.falsum = FLeAlgebra.falsum := f.map_falsum'

/-- Coerce an `FLeIso` to an `FLeEmbedding`. -/
def toFLeEmbedding (f : FLeIso L M) : FLeEmbedding L M where
  toFun := f
  map_sup' := f.map_sup'
  map_inf' := f.map_inf'
  map_mul' := f.map_mul'
  map_himp' := f.map_himp'
  map_one' := f.map_one'
  map_falsum' := f.map_falsum'
  inj' := f.toEquiv.injective

/-- Order equivalence induced by an `FLeIso`. -/
def toOrderIso (f : FLeIso L M) : L ≃o M where
  toEquiv := f.toEquiv
  map_rel_iff' := f.toFLeEmbedding.map_le_map_iff

/-- Inverse `FLeIso`. -/
def symm (f : FLeIso L M) : FLeIso M L where
  toEquiv := f.toEquiv.symm
  map_sup' x y := f.toEquiv.injective (by
    have h := f.map_sup (f.toEquiv.symm x) (f.toEquiv.symm y)
    have h1 : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have h2 : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have h3 : f (f.toEquiv.symm (x ⊔ y)) = x ⊔ y := f.toEquiv.apply_symm_apply (x ⊔ y)
    exact h3.trans (congrArg₂ (· ⊔ ·) h1.symm h2.symm |>.trans h.symm))
  map_inf' x y := f.toEquiv.injective (by
    have h := f.map_inf (f.toEquiv.symm x) (f.toEquiv.symm y)
    have h1 : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have h2 : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have h3 : f (f.toEquiv.symm (x ⊓ y)) = x ⊓ y := f.toEquiv.apply_symm_apply (x ⊓ y)
    exact h3.trans (congrArg₂ (· ⊓ ·) h1.symm h2.symm |>.trans h.symm))
  map_mul' x y := f.toEquiv.injective (by
    have h := f.map_mul (f.toEquiv.symm x) (f.toEquiv.symm y)
    have h1 : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have h2 : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have h3 : f (f.toEquiv.symm (x * y)) = x * y := f.toEquiv.apply_symm_apply (x * y)
    exact h3.trans (congrArg₂ (· * ·) h1.symm h2.symm |>.trans h.symm))
  map_himp' x y := f.toEquiv.injective (by
    have h := f.map_himp (f.toEquiv.symm x) (f.toEquiv.symm y)
    have h1 : f (f.toEquiv.symm x) = x := f.toEquiv.apply_symm_apply x
    have h2 : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    have h3 : f (f.toEquiv.symm (x ⇨ y)) = x ⇨ y := f.toEquiv.apply_symm_apply (x ⇨ y)
    exact h3.trans (congrArg₂ (· ⇨ ·) h1.symm h2.symm |>.trans h.symm))
  map_one' := f.toEquiv.injective (by
    exact (f.toEquiv.apply_symm_apply 1).trans f.map_one.symm)
  map_falsum' := f.toEquiv.injective (by
    exact (f.toEquiv.apply_symm_apply FLeAlgebra.falsum).trans f.map_falsum.symm)

@[simp] theorem symm_apply_apply (f : FLeIso L M) (x : L) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (f : FLeIso L M) (y : M) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

end FLeIso

end Morphisms

section DirectSystemsAndBunches

universe u v u' v'

/-- A direct system of abelian $o$-groups over a directed poset $\kappa$ (`(D1)`, `(D2)`). -/
structure DirectSystem (κ : Type u) [PartialOrder κ] [IsDirectedOrder κ] where
  /-- Fiber ordered abelian groups. -/
  G : κ → Type v
  [grp : ∀ u : κ, CommGroup (G u)]
  [ord : ∀ u : κ, LinearOrder (G u)]
  [mono : ∀ u : κ, IsOrderedMonoid (G u)]
  /-- Transition order-group homomorphisms. -/
  tr : ∀ {u v : κ}, u ≤ v → G u →*o G v
  /-- `(D1)` Identity transition $\varsigma_{i \to i} = \mathrm{id}$. -/
  tr_self : ∀ u : κ, tr (le_refl u) = OrderMonoidHom.id (G u)
  /-- `(D2)` Functorial composition
  $\varsigma_{i \to k} = \varsigma_{j \to k} \circ \varsigma_{i \to j}$. -/
  tr_comp : ∀ {u v w : κ} (huv : u ≤ v) (hvw : v ≤ w),
    tr (huv.trans hvw) = (tr hvw).comp (tr huv)

attribute [scoped instance] DirectSystem.grp DirectSystem.ord DirectSystem.mono

/-- A direct system homomorphism (`Definition 2.2`, `homodirsyst`) between two direct systems of
abelian $o$-groups: an order-embedding on skeletons together with commuting $o$-group
homomorphisms (Fig. `HomoM`). -/
structure DirectSystemHom {α : Type u} {β : Type u'} [PartialOrder α] [IsDirectedOrder α]
    [PartialOrder β] [IsDirectedOrder β]
    (𝒜 : DirectSystem.{u, v} α) (ℬ : DirectSystem.{u', v'} β) where
  /-- Order embedding on index posets. -/
  indexEmbed : α ↪o β
  /-- Component ordered-group homomorphisms. -/
  compHom : ∀ i : α, 𝒜.G i →*o ℬ.G (indexEmbed i)
  /-- Commutation of transition squares (Fig. `HomoM`). -/
  comm : ∀ {i j : α} (hij : i ≤ j) (x : 𝒜.G i),
    compHom j (𝒜.tr hij x) = ℬ.tr (indexEmbed.monotone hij) (compHom i x)

/-- Partition labels for the skeleton $\kappa = \kappa_o \sqcup \kappa_J \sqcup \kappa_I$ of a bunch
of layer groups. -/
inductive BunchPart : Type
  /-- The odd singleton layer partition $\kappa_o$. -/
  | o
  /-- The discrete non-idempotent-falsum partition $\kappa_J$. -/
  | J
  /-- The subgroup-carrying idempotent partition $\kappa_I$. -/
  | I
  deriving DecidableEq, Repr

/-- A bunch of layer groups (`Definition 2.3`, `DEFbunch`): a direct system of abelian $o$-groups
over a totally ordered skeleton $\kappa$ with least element $t = \bot$ partitioned into
$\kappa_o, \kappa_J, \kappa_I$ and satisfying `(G1)`, `(G3)`, and `(G2)`. -/
structure BunchOfLayerGroups : Type (max (u + 1) (v + 1)) where
  /-- Skeleton poset $\kappa$ (totally ordered with least element $t = \bot$). -/
  κ : Type u
  [skOrder : LinearOrder κ]
  [skBot : OrderBot κ]
  /-- Disjoint partition of $\kappa$ into $\kappa_o$, $\kappa_J$, and $\kappa_I$. -/
  part : κ → BunchPart
  /-- Layer abelian $o$-groups $\bm{G}_u$. -/
  G : κ → Type v
  [grp : ∀ u : κ, CommGroup (G u)]
  [ord : ∀ u : κ, LinearOrder (G u)]
  [mono : ∀ u : κ, IsOrderedMonoid (G u)]
  /-- Layer subgroups $\bm{H}_u \le \bm{G}_u$, indexed solely by $u \in \kappa_I$. -/
  H : ∀ u : κ, part u = .I → Subgroup (G u)
  /-- Transition $o$-group homomorphisms $\varsigma_{u \to v} : \bm{G}_u \to \bm{G}_v$. -/
  tr : ∀ {u v : κ}, u ≤ v → G u →*o G v
  /-- `(D1)` Identity transitions $\varsigma_{u \to u} = \mathrm{id}$. -/
  tr_self : ∀ u : κ, tr (le_refl u) = OrderMonoidHom.id (G u)
  /-- `(D2)` Transition composition
  $\varsigma_{u \to w} = \varsigma_{v \to w} \circ \varsigma_{u \to v}$. -/
  tr_comp : ∀ {u v w : κ} (huv : u ≤ v) (hvw : v ≤ w),
    tr (huv.trans hvw) = (tr hvw).comp (tr huv)
  /-- `(G1)` $\kappa_o \subseteq \{t\}$. -/
  kappaO_sub_bot : ∀ {u : κ}, part u = .o → u = ⊥
  /-- `(G3)` For $u < v \in \kappa_I$, $\varsigma_{u \to v}$ maps into $H_v$. -/
  tr_mem_H : ∀ {u v : κ} (huv : u < v) (hv : part v = .I) (x : G u),
    tr huv.le x ∈ H v hv
  /-- `(G2)(i)` For $u \in \kappa_J$, $\bm{G}_u$ is discretely ordered. -/
  discrete_of_kappaJ : ∀ {u : κ}, part u = .J → IsDiscretelyOrdered (G u)
  /-- `(G2)(ii)` For $u < v$ with $u \in \kappa_J$, $\varsigma_{u \to v}(1_{\downarrow_u}) = 1$. -/
  tr_lowerNeighbor_one : ∀ {u v : κ} (_ : part u = .J) (huv : u < v),
    tr huv.le (lowerNeighbor (1 : G u)) = 1

attribute [scoped instance] BunchOfLayerGroups.skOrder BunchOfLayerGroups.skBot
  BunchOfLayerGroups.grp BunchOfLayerGroups.ord BunchOfLayerGroups.mono

namespace BunchOfLayerGroups

/-- Underlying `DirectSystem` of a `BunchOfLayerGroups`. -/
def toDirectSystem (ℬ : BunchOfLayerGroups.{u, v}) : DirectSystem.{u, v} ℬ.κ where
  G := ℬ.G
  tr := ℬ.tr
  tr_self := ℬ.tr_self
  tr_comp := ℬ.tr_comp

/-- The $\kappa_o$ subset of a bunch's skeleton. -/
def kappaO (ℬ : BunchOfLayerGroups.{u, v}) : Set ℬ.κ := {u | ℬ.part u = .o}

/-- The $\kappa_J$ subset of a bunch's skeleton. -/
def kappaJ (ℬ : BunchOfLayerGroups.{u, v}) : Set ℬ.κ := {u | ℬ.part u = .J}

/-- The $\kappa_I$ subset of a bunch's skeleton. -/
def kappaI (ℬ : BunchOfLayerGroups.{u, v}) : Set ℬ.κ := {u | ℬ.part u = .I}

@[simp] theorem mem_kappaO {ℬ : BunchOfLayerGroups.{u, v}} {u : ℬ.κ} :
    u ∈ ℬ.kappaO ↔ ℬ.part u = .o := Iff.rfl
@[simp] theorem mem_kappaJ {ℬ : BunchOfLayerGroups.{u, v}} {u : ℬ.κ} :
    u ∈ ℬ.kappaJ ↔ ℬ.part u = .J := Iff.rfl
@[simp] theorem mem_kappaI {ℬ : BunchOfLayerGroups.{u, v}} {u : ℬ.κ} :
    u ∈ ℬ.kappaI ↔ ℬ.part u = .I := Iff.rfl

/-- Evaluation simplification for `(D1)` identity transition. -/
@[simp] theorem tr_self_apply (ℬ : BunchOfLayerGroups.{u, v}) {u : ℬ.κ} (x : ℬ.G u) :
    ℬ.tr (le_refl u) x = x := by
  rw [ℬ.tr_self u]; rfl

/-- Evaluation simplification for `(D2)` transition composition. -/
theorem tr_comp_apply (ℬ : BunchOfLayerGroups.{u, v}) {u v w : ℬ.κ} (huv : u ≤ v) (hvw : v ≤ w)
    (x : ℬ.G u) : ℬ.tr (huv.trans hvw) x = ℬ.tr hvw (ℬ.tr huv x) := by
  rw [ℬ.tr_comp huv hvw]; rfl

/-- Transition monotonicity over equal indices. -/
theorem tr_congr {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ v₁ v₂ : ℬ.κ}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h : u₁ ≤ v₁) (h' : u₂ ≤ v₂) (x : ℬ.G u₁) :
    (cast (by rw [hv]) (ℬ.tr h x) : ℬ.G v₂) = ℬ.tr h' (cast (by rw [hu]) x) := by
  subst hu; subst hv; rfl

end BunchOfLayerGroups

/-- An embedding of bunches of layer groups matching `(E1)` and `(E2)` of Corollary 3.2. -/
structure BunchEmbedding (ℬ₁ : BunchOfLayerGroups.{u, v}) (ℬ₂ : BunchOfLayerGroups.{u', v'}) where
  /-- Order-embedding of skeletons. -/
  skEmbed : ℬ₁.κ ↪o ℬ₂.κ
  /-- Preservation of the least element $t = \bot$. -/
  map_bot : skEmbed ⊥ = ⊥
  /-- Preservation of the skeleton partition $\kappa_o, \kappa_J, \kappa_I$. -/
  map_part : ∀ u : ℬ₁.κ, ℬ₂.part (skEmbed u) = ℬ₁.part u
  /-- Layer $o$-group homomorphisms. -/
  layerHom : ∀ u : ℬ₁.κ, ℬ₁.G u →*o ℬ₂.G (skEmbed u)
  /-- Injectivity of each layer homomorphism (`o`-group embedding). -/
  layerHom_inj : ∀ u : ℬ₁.κ, Function.Injective (layerHom u)
  /-- Commutation with transition maps (`(E2)(a)`). -/
  comm : ∀ {u v : ℬ₁.κ} (huv : u ≤ v) (x : ℬ₁.G u),
    layerHom v (ℬ₁.tr huv x) = ℬ₂.tr (skEmbed.monotone huv) (layerHom u x)
  /-- Subgroup preservation/reflection for $u \in \kappa_I$ (`(E2)(b)`). -/
  mem_H_iff : ∀ {u : ℬ₁.κ} (hu : ℬ₁.part u = .I) (x : ℬ₁.G u),
    layerHom u x ∈ ℬ₂.H (skEmbed u) (by rw [map_part u, hu]) ↔ x ∈ ℬ₁.H u hu
  /-- Cover-of-unit preservation for $u \in \kappa_J$ (`(E2)(c)`). -/
  map_upperNeighbor_one : ∀ {u : ℬ₁.κ} (_ : ℬ₁.part u = .J),
    layerHom u (upperNeighbor (1 : ℬ₁.G u)) = upperNeighbor (1 : ℬ₂.G (skEmbed u))

/-- An isomorphism of bunches of layer groups. -/
structure BunchIso (ℬ₁ : BunchOfLayerGroups.{u, v}) (ℬ₂ : BunchOfLayerGroups.{u', v'}) where
  /-- Order isomorphism of skeletons. -/
  skIso : ℬ₁.κ ≃o ℬ₂.κ
  /-- Partition preservation. -/
  map_part : ∀ u : ℬ₁.κ, ℬ₂.part (skIso u) = ℬ₁.part u
  /-- Layer $o$-group isomorphisms. -/
  layerIso : ∀ u : ℬ₁.κ, ℬ₁.G u ≃*o ℬ₂.G (skIso u)
  /-- Commutation with transitions. -/
  comm : ∀ {u v : ℬ₁.κ} (huv : u ≤ v) (x : ℬ₁.G u),
    layerIso v (ℬ₁.tr huv x) = ℬ₂.tr (skIso.monotone huv) (layerIso u x)
  /-- Layer subgroup correspondence for $u \in \kappa_I$. -/
  mem_H_iff : ∀ {u : ℬ₁.κ} (hu : ℬ₁.part u = .I) (x : ℬ₁.G u),
    layerIso u x ∈ ℬ₂.H (skIso u) (by rw [map_part u, hu]) ↔ x ∈ ℬ₁.H u hu

/-- Identity `BunchIso`. -/
def BunchIso.refl (ℬ : BunchOfLayerGroups.{u, v}) : BunchIso ℬ ℬ where
  skIso := OrderIso.refl ℬ.κ
  map_part _ := rfl
  layerIso u := OrderMonoidIso.refl (ℬ.G u)
  comm _ _ := rfl
  mem_H_iff _ _ := Iff.rfl

end DirectSystemsAndBunches

end Papers.arxiv_2312_05845
