module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import PaperLib.Algebra.TransposedPoisson.Basic
public import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Transposed Poisson Superalgebras and Even-Derivation Brackets

This module formalizes Section 2 of Viktor Abramov and Olga Liivapuu,
*Transposed Poisson superalgebra* (`arXiv:2311.02604v1`), under standard Lean axioms:

1. **Classical smooth-function transposed Poisson algebra**: the Wronskian bracket
   `[f, g]_X = f X(g) - g X(f)` on `C^∞⟮I, M; ℝ⟯` along a smooth vector field `X`.
2. **Associative commutative superalgebras and transposed Poisson superalgebras**:
   not-necessarily-unital Koszul supercommutativity `IsNonUnitalSuperCommutative` (with automatic
   inheritance from unital `Superalgebra.IsSuperCommutative`), `IsTransposedPoissonSuperalgebra`
   combining an associative supercommutative product with `LieSuperalgebra R 𝒜` via the graded
   compatibility law `2 z · [x, y] = [z · x, y] + (-1)^{|x||z|} [x, z · y]`, and the restriction
   to the even subalgebra `𝒜 0` as a classical transposed Poisson algebra.
3. **Even-derivation bracket construction**: given an even derivation `δ` of an associative
   commutative superalgebra, the bracket `[u, v]_δ = u · δ(v) - (-1)^{|u||v|} v · δ(u)` defines a
   `LieSuperalgebra` structure satisfying the transposed Poisson superalgebra compatibility law.
4. **Grading-preserving equivalences**: `LieSuperEquiv` and `TransposedPoissonSuperEquiv`.

## Main declarations

- `Papers.arxiv_2311_02604.smoothFunctionBracket`,
  `Papers.arxiv_2311_02604.isTransposedPoissonBracket_smoothFunctionBracket`
- `Papers.arxiv_2311_02604.IsNonUnitalSuperCommutative`,
  `Papers.arxiv_2311_02604.IsTransposedPoissonSuperalgebra`
- `Papers.arxiv_2311_02604.EvenPart`, `Papers.arxiv_2311_02604.evenPartBracket`,
  `Papers.arxiv_2311_02604.isTransposedPoissonBracket_evenPartBracket`,
  `Papers.arxiv_2311_02604.evenSubalgebraBracket`,
  `Papers.arxiv_2311_02604.isTransposedPoissonBracket_evenSubalgebraBracket`
- `Papers.arxiv_2311_02604.IsEvenSuperderivation`,
  `Papers.arxiv_2311_02604.derivationSuperbracket`,
  `Papers.arxiv_2311_02604.lieSuperalgebraOfEvenDerivation`,
  `Papers.arxiv_2311_02604.isTransposedPoissonSuperalgebra_of_evenDerivation`
- `Papers.arxiv_2311_02604.LieSuperEquiv`,
  `Papers.arxiv_2311_02604.TransposedPoissonSuperEquiv`

## Source correspondence

- `main.tex` (`arXiv:2311.02604v1`):
  - `\label{condition of compatibility classic}` and `\label{bracket of functions}` (lines 79–89):
    `smoothFunctionBracket`, `isTransposedPoissonBracket_smoothFunctionBracket`.
  - Definition 2.1 and `\label{condition of compatibility}` (lines 92–110):
    `IsNonUnitalSuperCommutative`, `IsTransposedPoissonSuperalgebra`, `EvenPart`,
    `isTransposedPoissonBracket_evenPartBracket`,
    `isTransposedPoissonBracket_evenSubalgebraBracket`.
  - `\label{theorem 1}` and `\label{graded commutator}` (lines 112–138):
    `IsEvenSuperderivation`, `derivationSuperbracket`, `derivationSuperbracket_apply_of_mem`,
    `lieSuperalgebraOfEvenDerivation`, `isTransposedPoissonSuperalgebra_of_evenDerivation`,
    `isTransposedPoissonSuperalgebra_of_isSuperderivation`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra TauCeti
open scoped ContDiff Manifold

/-! ### 1. Classical Transposed Poisson Algebra of Smooth Functions -/

section SmoothFunctions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Wronskian Lie bracket `[f, g]_X = f X(g) - g X(f)` on smooth real-valued functions
`C^∞⟮I, M; ℝ⟯` determined by a smooth vector field `X`. -/
noncomputable def smoothFunctionBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X).transposedBracket

/-- Definitional unfolding of `smoothFunctionBracket`. -/
theorem smoothFunctionBracket_def (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothFunctionBracket X =
      (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X).transposedBracket := by rfl

@[simp, grind =]
theorem smoothFunctionBracket_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    smoothFunctionBracket X f g =
      f * TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X g -
        g * TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X f := by rfl

/-- For every smooth vector field `X` on a smooth manifold `M`, `smoothFunctionBracket X` defines a
classical transposed Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isTransposedPoissonBracket_smoothFunctionBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (smoothFunctionBracket X).IsTransposedPoissonBracket :=
  Derivation.isTransposedPoissonBracket_transposedBracket _

end SmoothFunctions

/-! ### 2. Not-Necessarily-Unital Supercommutativity and Transposed Poisson Superalgebras -/

private lemma units_smul_mul_left {G : Type*} [NonUnitalNonAssocRing G] (u : ℤˣ) (x y : G) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Koszul supercommutativity for a `ZMod 2`-graded (not necessarily unital) associative ring `G`:
homogeneous elements `a ∈ 𝒜 i` and `b ∈ 𝒜 j` satisfy `a * b = (-1) ^ (i * j) • (b * a)`. -/
class IsNonUnitalSuperCommutative {G σ : Type*} [NonUnitalRing G] [SetLike σ G]
    (𝒜 : ZMod 2 → σ) : Prop where
  /-- Homogeneous elements commute up to the Koszul sign `koszulSign i j`. -/
  mul_comm_koszul :
    ∀ ⦃i j : ZMod 2⦄ ⦃a b : G⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = koszulSign i j • (b * a)

@[simp, grind =]
theorem isNonUnitalSuperCommutative_iff {G σ : Type*} [NonUnitalRing G] [SetLike σ G]
    {𝒜 : ZMod 2 → σ} :
    IsNonUnitalSuperCommutative 𝒜 ↔
      ∀ (i j : ZMod 2) (a b : G), a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = koszulSign i j • (b * a) :=
  ⟨fun h _ _ _ _ ha hb ↦ h.mul_comm_koszul ha hb, fun h ↦ ⟨fun _ _ _ _ ha hb ↦ h _ _ _ _ ha hb⟩⟩

/-- Every unital supercommutative algebra (`Superalgebra.IsSuperCommutative`) is automatically
`IsNonUnitalSuperCommutative`. -/
instance instIsNonUnitalSuperCommutativeOfUnital {A σ : Type*} [Ring A] [SetLike σ A]
    (𝒜 : ZMod 2 → σ) [IsSuperCommutative 𝒜] : IsNonUnitalSuperCommutative 𝒜 where
  mul_comm_koszul {_ _ _ _} ha hb := IsSuperCommutative.mul_comm_koszul ha hb

section NonUnitalSuperCommutativeAPI

variable {R G : Type*} [Semiring R] [NonUnitalRing G] [Module R G]
variable {𝒜 : ZMod 2 → Submodule R G}

/-- Even homogeneous elements commute with every element of an internally `ZMod 2`-graded
supercommutative ring. -/
theorem mul_comm_of_mem_zero_left [DirectSum.Decomposition 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    {a : G} (ha : a ∈ 𝒜 0) (b : G) : a * b = b * a := by
  have h0 : a * proj 𝒜 0 b = proj 𝒜 0 b * a := by
    simpa using IsNonUnitalSuperCommutative.mul_comm_koszul ha (proj_mem 𝒜 0 b)
  have h1 : a * proj 𝒜 1 b = proj 𝒜 1 b * a := by
    simpa using IsNonUnitalSuperCommutative.mul_comm_koszul ha (proj_mem 𝒜 1 b)
  calc
    a * b = a * (proj 𝒜 0 b + proj 𝒜 1 b) := by rw [proj_zero_add_proj_one 𝒜 b]
    _ = proj 𝒜 0 b * a + proj 𝒜 1 b * a := by rw [mul_add, h0, h1]
    _ = b * a := by rw [← add_mul, proj_zero_add_proj_one 𝒜 b]

/-- Odd homogeneous elements anticommute in a supercommutative ring. -/
theorem odd_mul_odd_eq_neg [IsNonUnitalSuperCommutative 𝒜] {x y : G}
    (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) : x * y = -(y * x) := by
  simpa using IsNonUnitalSuperCommutative.mul_comm_koszul hx hy

end NonUnitalSuperCommutativeAPI

/-- When `2` is invertible in `R`, every odd homogeneous element of a supercommutative `R`-algebra
squares to zero (`x * x = 0`). -/
theorem mul_self_eq_zero_of_odd {R G : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalRing G]
    [Module R G] {𝒜 : ZMod 2 → Submodule R G} [IsNonUnitalSuperCommutative 𝒜] {x : G}
    (hx : x ∈ 𝒜 1) : x * x = 0 := by
  have h2 : (2 : R) • (x * x) = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul, two_nsmul]
    conv_lhs => enter [1]; rw [odd_mul_odd_eq_neg hx hx]
    exact neg_add_cancel _
  calc
    x * x = ⅟(2 : R) • ((2 : R) • (x * x)) := (invOf_smul_smul (2 : R) (x * x)).symm
    _ = 0 := by rw [h2, smul_zero]

/-- A **transposed Poisson superalgebra** over a commutative ring `R` is an associative
supercommutative `ZMod 2`-graded `R`-algebra `(G, *, 𝒜)` equipped with a `LieSuperalgebra R 𝒜`
structure whose superbracket satisfies the graded compatibility condition
`2 z · [x, y] = [z · x, y] + (-1) ^ (|x| * |z|) • [x, z · y]` for homogeneous `x ∈ 𝒜 i`,
`z ∈ 𝒜 k` and all `y : G`. -/
class IsTransposedPoissonSuperalgebra (R : Type*) {G : Type*} [CommRing R] [NonUnitalRing G]
    [Module R G] [IsScalarTower R G G] [SMulCommClass R G G]
    (𝒜 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsNonUnitalSuperCommutative 𝒜] [LieSuperalgebra R 𝒜] : Prop where
  /-- Graded transposed Poisson compatibility identity. -/
  transposed_compat :
    ∀ ⦃i k : ZMod 2⦄ ⦃x z : G⦄ (y : G), x ∈ 𝒜 i → z ∈ 𝒜 k →
      (2 : ℕ) • (z * LieSuperalgebra.bracket 𝒜 x y) =
        LieSuperalgebra.bracket 𝒜 (z * x) y +
          koszulSign i k • LieSuperalgebra.bracket 𝒜 x (z * y)

section TransposedPoissonSuperalgebraAPI

variable {R G : Type*} [CommRing R] [NonUnitalRing G] [Module R G]
  [IsScalarTower R G G] [SMulCommClass R G G]
  (𝒜 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
  [IsNonUnitalSuperCommutative 𝒜] [LieSuperalgebra R 𝒜]

@[simp, grind =]
theorem isTransposedPoissonSuperalgebra_iff :
    IsTransposedPoissonSuperalgebra R 𝒜 ↔
      ∀ (i k : ZMod 2) (x y z : G), x ∈ 𝒜 i → z ∈ 𝒜 k →
        (2 : ℕ) • (z * LieSuperalgebra.bracket 𝒜 x y) =
          LieSuperalgebra.bracket 𝒜 (z * x) y +
            koszulSign i k • LieSuperalgebra.bracket 𝒜 x (z * y) :=
  ⟨fun h _ _ _ y _ hx hz ↦ h.transposed_compat y hx hz,
    fun h ↦ ⟨fun _ _ _ _ y hx hz ↦ h _ _ _ y _ hx hz⟩⟩

/-- Equivalence between `IsTransposedPoissonSuperalgebra R 𝒜` and checking compatibility solely on
homogeneous triples `(x, y, z) ∈ 𝒜 i × 𝒜 j × 𝒜 k`. -/
theorem isTransposedPoissonSuperalgebra_iff_homogeneous :
    IsTransposedPoissonSuperalgebra R 𝒜 ↔
      ∀ (i j k : ZMod 2) (x y z : G), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        (2 : ℕ) • (z * LieSuperalgebra.bracket 𝒜 x y) =
          LieSuperalgebra.bracket 𝒜 (z * x) y +
            koszulSign i k • LieSuperalgebra.bracket 𝒜 x (z * y) := by
  rw [isTransposedPoissonSuperalgebra_iff]
  refine ⟨fun h i _ k x y z hx _ hz ↦ h i k x y z hx hz, fun h i k x y z hx hz ↦ ?_⟩
  have h0 := h i 0 k x (proj 𝒜 0 y) z hx (proj_mem 𝒜 0 y) hz
  have h1 := h i 1 k x (proj 𝒜 1 y) z hx (proj_mem 𝒜 1 y) hz
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 y]
  conv_rhs => rw [← proj_zero_add_proj_one 𝒜 y]
  simp only [map_add, mul_add, smul_add]
  rw [h0, h1]
  abel

/-- `R`-scalar form `(2 : R) • (z * [x, y]) = [z * x, y] + (-1)^{|x||z|} [x, z * y]` of the
transposed Poisson superalgebra compatibility condition. -/
theorem IsTransposedPoissonSuperalgebra.transposed_compat_smul_two
    [hP : IsTransposedPoissonSuperalgebra R 𝒜] {i k : ZMod 2} {x z : G} (y : G)
    (hx : x ∈ 𝒜 i) (hz : z ∈ 𝒜 k) :
    (2 : R) • (z * LieSuperalgebra.bracket 𝒜 x y) =
      LieSuperalgebra.bracket 𝒜 (z * x) y +
        koszulSign i k • LieSuperalgebra.bracket 𝒜 x (z * y) := by
  rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
  exact hP.transposed_compat y hx hz

/-- Divided form of compatibility when `2` is invertible in `R`. -/
theorem IsTransposedPoissonSuperalgebra.mul_bracket_eq_invOf_two [Invertible (2 : R)]
    [hP : IsTransposedPoissonSuperalgebra R 𝒜] {i k : ZMod 2} {x z : G} (y : G)
    (hx : x ∈ 𝒜 i) (hz : z ∈ 𝒜 k) :
    z * LieSuperalgebra.bracket 𝒜 x y =
      ⅟(2 : R) • (LieSuperalgebra.bracket 𝒜 (z * x) y +
        koszulSign i k • LieSuperalgebra.bracket 𝒜 x (z * y)) := by
  rw [← hP.transposed_compat_smul_two (𝒜 := 𝒜) y hx hz, invOf_smul_smul]

end TransposedPoissonSuperalgebraAPI

/-- The abelian (identically zero) `LieSuperalgebra` structure on any internally `ZMod 2`-graded
`R`-module. -/
@[instance_reducible]
def abelianLieSuperalgebra (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] : LieSuperalgebra R ℒ where
  bracket := 0
  bracket_mem_grading _ _ _ _ _ _ := Submodule.zero_mem _
  bracket_skew _ _ _ _ _ _ := by simp
  bracket_jacobi _ _ _ _ _ _ _ := by simp

/-- Bracket characterization for `abelianLieSuperalgebra`. -/
theorem abelianLieSuperalgebra_bracket (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] :
    @LieSuperalgebra.bracket R L _ _ _ ℒ _ (abelianLieSuperalgebra R ℒ) = 0 := by rfl

/-- Any associative supercommutative algebra equipped with the abelian superbracket is a transposed
Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_abelian (R : Type*) {G : Type*} [CommRing R]
    [NonUnitalRing G] [Module R G] [IsScalarTower R G G] [SMulCommClass R G G]
    (𝒜 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [IsNonUnitalSuperCommutative 𝒜] :
    @IsTransposedPoissonSuperalgebra R G _ _ _ _ _ 𝒜 _ _ _ (abelianLieSuperalgebra R 𝒜) :=
  let _ : LieSuperalgebra R 𝒜 := abelianLieSuperalgebra R 𝒜
  { transposed_compat := fun _ _ _ _ _ _ _ ↦ by
      rw [abelianLieSuperalgebra_bracket]
      simp }

/-! ### 3. Restriction to the Even Subspace `𝒜 0` -/

/-- Type synonym for the even subspace `↥(𝒜 0)` carrying the induced `NonUnitalCommRing` structure
for any (not necessarily unital) supercommutative algebra `(G, 𝒜)`. -/
structure EvenPart {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    (𝒜 : ZMod 2 → Submodule R G) where
  /-- Underlying element of `G`. -/
  val : G
  /-- Proof of even parity `val ∈ 𝒜 0`. -/
  property : val ∈ 𝒜 0

attribute [ext] EvenPart

section EvenPartAlgebra

variable {R G : Type*} [CommRing R] [NonUnitalRing G] [Module R G]
  (𝒜 : ZMod 2 → Submodule R G) [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]

instance instNonUnitalCommRingEvenPart : NonUnitalCommRing (EvenPart 𝒜) where
  add a b := ⟨a.val + b.val, Submodule.add_mem _ a.property b.property⟩
  zero := ⟨0, Submodule.zero_mem _⟩
  neg a := ⟨-a.val, Submodule.neg_mem _ a.property⟩
  sub a b := ⟨a.val - b.val, Submodule.sub_mem _ a.property b.property⟩
  nsmul n a := ⟨n • a.val, AddSubmonoid.nsmul_mem (𝒜 0).toAddSubmonoid a.property n⟩
  zsmul n a := ⟨n • a.val, AddSubgroup.zsmul_mem (𝒜 0).toAddSubgroup a.property n⟩
  mul a b := ⟨a.val * b.val, by simpa using SetLike.mul_mem_graded a.property b.property⟩
  add_assoc _ _ _ := EvenPart.ext (add_assoc _ _ _)
  zero_add _ := EvenPart.ext (zero_add _)
  add_zero _ := EvenPart.ext (add_zero _)
  nsmul_zero _ := EvenPart.ext (zero_nsmul _)
  nsmul_succ n a := EvenPart.ext (succ_nsmul a.val n)
  zsmul_zero' _ := EvenPart.ext (zero_zsmul _)
  zsmul_succ' n a := EvenPart.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := EvenPart.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel _ := EvenPart.ext (neg_add_cancel _)
  add_comm _ _ := EvenPart.ext (add_comm _ _)
  sub_eq_add_neg _ _ := EvenPart.ext (sub_eq_add_neg _ _)
  left_distrib _ _ _ := EvenPart.ext (mul_add _ _ _)
  right_distrib _ _ _ := EvenPart.ext (add_mul _ _ _)
  zero_mul _ := EvenPart.ext (zero_mul _)
  mul_zero _ := EvenPart.ext (mul_zero _)
  mul_assoc _ _ _ := EvenPart.ext (mul_assoc _ _ _)
  mul_comm a b := EvenPart.ext (by
    change a.val * b.val = b.val * a.val
    simpa using IsNonUnitalSuperCommutative.mul_comm_koszul a.property b.property)

instance instModuleEvenPart : Module R (EvenPart 𝒜) where
  smul r a := ⟨r • a.val, Submodule.smul_mem _ r a.property⟩
  one_smul _ := EvenPart.ext (one_smul R _)
  mul_smul _ _ _ := EvenPart.ext (mul_smul _ _ _)
  smul_zero _ := EvenPart.ext (smul_zero _)
  smul_add _ _ _ := EvenPart.ext (smul_add _ _ _)
  add_smul _ _ _ := EvenPart.ext (add_smul _ _ _)
  zero_smul _ := EvenPart.ext (zero_smul R _)

@[simp, grind =] theorem EvenPart.val_zero : (0 : EvenPart 𝒜).val = 0 := by rfl
@[simp, grind =] theorem EvenPart.val_add (a b : EvenPart 𝒜) :
    (a + b).val = a.val + b.val := by rfl
@[simp, grind =] theorem EvenPart.val_neg (a : EvenPart 𝒜) : (-a).val = -a.val := by rfl
@[simp, grind =] theorem EvenPart.val_sub (a b : EvenPart 𝒜) :
    (a - b).val = a.val - b.val := by rfl
@[simp, grind =] theorem EvenPart.val_mul (a b : EvenPart 𝒜) :
    (a * b).val = a.val * b.val := by rfl
@[simp, grind =] theorem EvenPart.val_smul (r : R) (a : EvenPart 𝒜) :
    (r • a).val = r • a.val := by rfl
@[simp, grind =] theorem EvenPart.val_nsmul (n : ℕ) (a : EvenPart 𝒜) :
    (n • a).val = n • a.val := by rfl

/-- Restriction of the superbracket of a `LieSuperalgebra` to its even subspace `EvenPart 𝒜`. -/
def evenPartBracket [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜] :
    EvenPart 𝒜 →ₗ[R] EvenPart 𝒜 →ₗ[R] EvenPart 𝒜 :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨LieSuperalgebra.bracket 𝒜 a.val b.val,
      by simpa using LieSuperalgebra.bracket_mem_grading a.property b.property⟩)
    (fun _ _ _ ↦ EvenPart.ext (by simp))
    (fun _ _ _ ↦ EvenPart.ext (by simp))
    (fun _ _ _ ↦ EvenPart.ext (by simp))
    (fun _ _ _ ↦ EvenPart.ext (by simp))

/-- Definitional unfolding of `evenPartBracket`. -/
theorem evenPartBracket_def [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜]
    (a b : EvenPart 𝒜) :
    (evenPartBracket 𝒜 a b).val = LieSuperalgebra.bracket 𝒜 a.val b.val := by rfl

@[simp, grind =]
theorem val_evenPartBracket [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜]
    (a b : EvenPart 𝒜) :
    (evenPartBracket 𝒜 a b).val = LieSuperalgebra.bracket 𝒜 a.val b.val := by rfl

/-- Over a ring in which `2` is invertible, the even part `(𝒜 0, ·, [·, ·])` of any transposed
Poisson superalgebra is a classical transposed Poisson algebra (`IsTransposedPoissonBracket`). -/
theorem isTransposedPoissonBracket_evenPartBracket [IsScalarTower R G G] [SMulCommClass R G G]
    [DirectSum.Decomposition 𝒜] [Invertible (2 : R)] [LieSuperalgebra R 𝒜]
    [hP : IsTransposedPoissonSuperalgebra R 𝒜] :
    (evenPartBracket 𝒜).IsTransposedPoissonBracket := by
  refine ⟨⟨fun a ↦ EvenPart.ext ?_, fun a b c ↦ EvenPart.ext ?_⟩, fun a b c ↦ EvenPart.ext ?_⟩
  · simpa using LieSuperalgebra.bracket_self_eq_zero_of_mem_zero 𝒜 a.property
  · simpa using LieSuperalgebra.bracket_jacobi_cyclic 𝒜 a.property b.property c.property
  · simpa using hP.transposed_compat b.val a.property c.property

end EvenPartAlgebra

section UnitalEvenSubalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] [LieSuperalgebra R 𝒜]

/-- Restriction of the superbracket of a unital `LieSuperalgebra` to the subalgebra `↥(𝒜 0)`. -/
def evenSubalgebraBracket : ↥(𝒜 0) →ₗ[R] ↥(𝒜 0) →ₗ[R] ↥(𝒜 0) :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨LieSuperalgebra.bracket 𝒜 a.1 b.1,
      by simpa using LieSuperalgebra.bracket_mem_grading a.2 b.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Definitional unfolding of `evenSubalgebraBracket`. -/
theorem evenSubalgebraBracket_def (a b : ↥(𝒜 0)) :
    (evenSubalgebraBracket 𝒜 a b : A) = LieSuperalgebra.bracket 𝒜 a.1 b.1 := by rfl

@[simp, grind =]
theorem coe_evenSubalgebraBracket (a b : ↥(𝒜 0)) :
    (evenSubalgebraBracket 𝒜 a b : A) = LieSuperalgebra.bracket 𝒜 a.1 b.1 := by rfl

/-- Over a ring in which `2` is invertible, the even subalgebra `↥(𝒜 0)` of a unital transposed
Poisson superalgebra carries a classical transposed Poisson bracket. -/
theorem isTransposedPoissonBracket_evenSubalgebraBracket [IsSuperCommutative 𝒜]
    [Invertible (2 : R)] [hP : IsTransposedPoissonSuperalgebra R 𝒜] :
    (evenSubalgebraBracket 𝒜).IsTransposedPoissonBracket := by
  refine ⟨⟨fun a ↦ Subtype.ext ?_, fun a b c ↦ Subtype.ext ?_⟩, fun a b c ↦ Subtype.ext ?_⟩
  · simpa using LieSuperalgebra.bracket_self_eq_zero_of_mem_zero 𝒜 a.2
  · simpa using LieSuperalgebra.bracket_jacobi_cyclic 𝒜 a.2 b.2 c.2
  · simpa using hP.transposed_compat b.1 a.2 c.2

end UnitalEvenSubalgebra

/-! ### 4. Theorem 1: Transposed Poisson Superalgebra from an Even Derivation -/

section EvenDerivationPred

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- An `R`-linear endomorphism `δ : A →ₗ[R] A` is an **even superderivation** of `(A, 𝒜)` if `δ`
preserves `𝒜 0` and `𝒜 1` (`IsHomogeneous δ 𝒜 𝒜 0`) and satisfies `δ (u * v) = δ u * v + u * δ v`
for all `u, v : A`. -/
def IsEvenSuperderivation (𝒜 : ZMod 2 → Submodule R A) (δ : A →ₗ[R] A) : Prop :=
  TauCeti.LinearMap.IsHomogeneous δ 𝒜 𝒜 0 ∧ ∀ u v : A, δ (u * v) = δ u * v + u * δ v

/-- Definitional unfolding of `IsEvenSuperderivation`. -/
theorem isEvenSuperderivation_def (𝒜 : ZMod 2 → Submodule R A) (δ : A →ₗ[R] A) :
    IsEvenSuperderivation 𝒜 δ =
      (TauCeti.LinearMap.IsHomogeneous δ 𝒜 𝒜 0 ∧
        ∀ u v : A, δ (u * v) = δ u * v + u * δ v) := by rfl

@[simp, grind =]
theorem isEvenSuperderivation_iff {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A} :
    IsEvenSuperderivation 𝒜 δ ↔
      TauCeti.LinearMap.IsHomogeneous δ 𝒜 𝒜 0 ∧ ∀ u v : A, δ (u * v) = δ u * v + u * δ v :=
  Iff.rfl

theorem IsEvenSuperderivation.map_mem {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) {i : ZMod 2} {u : A} (hu : u ∈ 𝒜 i) : δ u ∈ 𝒜 i := by
  simpa using hδ.1.map_mem hu

theorem IsEvenSuperderivation.leibniz {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) (u v : A) : δ (u * v) = δ u * v + u * δ v :=
  hδ.2 u v

/-- On a unital internally `ZMod 2`-graded ring, `IsEvenSuperderivation ℬ δ` is equivalent to
`Superalgebra.IsSuperderivation ℬ 0 δ`. -/
theorem isEvenSuperderivation_iff_isSuperderivation_zero {B : Type*} [Ring B] [Module R B]
    {ℬ : ZMod 2 → Submodule R B} [DirectSum.Decomposition ℬ] {δ : B →ₗ[R] B} :
    IsEvenSuperderivation ℬ δ ↔ IsSuperderivation ℬ 0 δ := by
  rw [isEvenSuperderivation_iff, isSuperderivation_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i a _ b ↦ by simpa using h a b, fun h u v ↦ ?_⟩
  have h0 := h 0 (proj ℬ 0 u) (proj_mem ℬ 0 u) v
  have h1 := h 1 (proj ℬ 1 u) (proj_mem ℬ 1 u) v
  simp only [koszulSign_zero_left, one_smul] at h0 h1
  calc
    δ (u * v) = δ ((proj ℬ 0 u + proj ℬ 1 u) * v) := by rw [proj_zero_add_proj_one ℬ u]
    _ = δ (proj ℬ 0 u * v) + δ (proj ℬ 1 u * v) := by rw [add_mul, map_add]
    _ = (δ (proj ℬ 0 u) + δ (proj ℬ 1 u)) * v + (proj ℬ 0 u + proj ℬ 1 u) * δ v := by
      rw [h0, h1, add_mul, add_mul]
      abel
    _ = δ u * v + u * δ v := by rw [← map_add, proj_zero_add_proj_one ℬ u]

end EvenDerivationPred

section EvenDerivationConstruction

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The `R`-bilinear bracket `[u, v]_δ = u * δ v - δ u * v` associated to an endomorphism `δ`.
On homogeneous elements of a supercommutative algebra with even `δ`, this coincides with
`u * δ v - (-1) ^ (|u| * |v|) • (v * δ u)`. -/
def derivationSuperbracket (δ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun u v ↦ u * δ v - δ u * v)
    (fun _ _ _ ↦ by simp only [add_mul, map_add]; abel)
    (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [mul_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_sub])

/-- Definitional unfolding of `derivationSuperbracket`. -/
theorem derivationSuperbracket_def (δ : A →ₗ[R] A) :
    derivationSuperbracket δ =
      LinearMap.mk₂ R (fun u v ↦ u * δ v - δ u * v)
        (fun _ _ _ ↦ by simp only [add_mul, map_add]; abel)
        (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_sub])
        (fun _ _ _ ↦ by simp only [mul_add, map_add]; abel)
        (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_sub]) := by rfl

@[simp, grind =]
theorem derivationSuperbracket_apply (δ : A →ₗ[R] A) (u v : A) :
    derivationSuperbracket δ u v = u * δ v - δ u * v := by rfl

/-- On homogeneous elements `u ∈ 𝒜 i` and `v ∈ 𝒜 j` of a supercommutative algebra, an even
superderivation `δ` satisfies `[u, v]_δ = u * δ v - (-1) ^ (i * j) • (v * δ u)`. -/
theorem derivationSuperbracket_apply_of_mem {𝒜 : ZMod 2 → Submodule R A}
    [IsNonUnitalSuperCommutative 𝒜] {δ : A →ₗ[R] A} (hδ : IsEvenSuperderivation 𝒜 δ)
    {i j : ZMod 2} {u v : A} (hu : u ∈ 𝒜 i) (hv : v ∈ 𝒜 j) :
    derivationSuperbracket δ u v = u * δ v - koszulSign i j • (v * δ u) := by
  rw [derivationSuperbracket_apply,
    IsNonUnitalSuperCommutative.mul_comm_koszul (hδ.map_mem hu) hv]

private lemma map_derivationSuperbracket {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) (u v : A) :
    δ (derivationSuperbracket δ u v) = u * δ (δ v) - δ (δ u) * v := by
  rw [derivationSuperbracket_apply, map_sub, hδ.leibniz, hδ.leibniz]
  abel

/-- First double-bracket identity in the proof of Theorem 1:
`[w, [u, v]_δ]_δ = w * u * δ²(v) - δ(w) * u * δ(v) - w * δ²(u) * v + δ(w) * δ(u) * v`. -/
theorem derivationSuperbracket_right_double {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) (w u v : A) :
    derivationSuperbracket δ w (derivationSuperbracket δ u v) =
      w * u * δ (δ v) - δ w * u * δ v - w * δ (δ u) * v + δ w * δ u * v := by
  rw [derivationSuperbracket_apply δ w, map_derivationSuperbracket hδ u v,
    derivationSuperbracket_apply δ u v]
  simp only [mul_sub, mul_assoc]
  abel

/-- Second double-bracket identity in the proof of Theorem 1:
`[[w, u]_δ, v]_δ = - w * δ²(u) * v + w * δ(u) * δ(v) + δ²(w) * u * v - δ(w) * u * δ(v)`. -/
theorem derivationSuperbracket_left_double {𝒜 : ZMod 2 → Submodule R A} {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) (w u v : A) :
    derivationSuperbracket δ (derivationSuperbracket δ w u) v =
      -(w * δ (δ u) * v) + w * δ u * δ v + δ (δ w) * u * v - δ w * u * δ v := by
  rw [derivationSuperbracket_apply δ _ v, map_derivationSuperbracket hδ w u,
    derivationSuperbracket_apply δ w u]
  simp only [sub_mul, mul_assoc]
  abel

/-- Third double-bracket identity in the proof of Theorem 1:
`(-1)^{|u||w|} [u, [w, v]_δ]_δ = w * u * δ²(v) - w * δ(u) * δ(v) - δ²(w) * u * v + δ(w) * δ(u) * v`
for homogeneous `w ∈ 𝒜 k`, `u ∈ 𝒜 i`. -/
theorem derivationSuperbracket_swap_double {𝒜 : ZMod 2 → Submodule R A}
    [IsNonUnitalSuperCommutative 𝒜] {δ : A →ₗ[R] A} (hδ : IsEvenSuperderivation 𝒜 δ)
    {k i : ZMod 2} {w u : A} (v : A) (hw : w ∈ 𝒜 k) (hu : u ∈ 𝒜 i) :
    koszulSign i k • derivationSuperbracket δ u (derivationSuperbracket δ w v) =
      w * u * δ (δ v) - w * δ u * δ v - δ (δ w) * u * v + δ w * δ u * v := by
  rw [derivationSuperbracket_right_double hδ u w v]
  have huw : koszulSign i k • (u * w) = w * u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul hw hu).symm
  have hduw : koszulSign i k • (δ u * w) = w * δ u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul hw (hδ.map_mem hu)).symm
  have hud2w : koszulSign i k • (u * δ (δ w)) = δ (δ w) * u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul (hδ.map_mem (hδ.map_mem hw)) hu).symm
  have hdudw : koszulSign i k • (δ u * δ w) = δ w * δ u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul (hδ.map_mem hw) (hδ.map_mem hu)).symm
  simp only [smul_add, smul_sub, ← units_smul_mul_left, huw, hduw, hud2w, hdudw]

/-- The `LieSuperalgebra` structure on `(A, 𝒜)` induced by an even superderivation `δ` via
`[u, v]_δ = u * δ v - (-1)^{|u||v|} v * δ u`. -/
@[instance_reducible]
def lieSuperalgebraOfEvenDerivation {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜] {δ : A →ₗ[R] A}
    (hδ : IsEvenSuperderivation 𝒜 δ) : LieSuperalgebra R 𝒜 where
  bracket := derivationSuperbracket δ
  bracket_mem_grading {_ _ _ _} hu hv :=
    sub_mem (SetLike.mul_mem_graded hu (hδ.map_mem hv))
      (SetLike.mul_mem_graded (hδ.map_mem hu) hv)
  bracket_skew {i j u v} hu hv := by
    rw [derivationSuperbracket_apply, derivationSuperbracket_apply,
      IsNonUnitalSuperCommutative.mul_comm_koszul hu (hδ.map_mem hv),
      IsNonUnitalSuperCommutative.mul_comm_koszul (hδ.map_mem hu) hv,
      smul_sub, neg_sub]
  bracket_jacobi {k i w u} v hw hu := by
    rw [derivationSuperbracket_right_double hδ w u v,
      derivationSuperbracket_left_double hδ w u v,
      koszulSign_comm k i, derivationSuperbracket_swap_double hδ v hw hu]
    abel

/-- Underlying bilinear bracket of `lieSuperalgebraOfEvenDerivation`. -/
theorem lieSuperalgebraOfEvenDerivation_bracket {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    {δ : A →ₗ[R] A} (hδ : IsEvenSuperderivation 𝒜 δ) :
    @LieSuperalgebra.bracket R A _ _ _ 𝒜 _ (lieSuperalgebraOfEvenDerivation hδ) =
      derivationSuperbracket δ := by rfl

/-- **Theorem 1**: Any associative commutative superalgebra `(A, 𝒜)` equipped with the bracket
`[u, v]_δ = u * δ v - (-1)^{|u||v|} v * δ u` of an even superderivation `δ` is a transposed
Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_of_evenDerivation {𝒜 : ZMod 2 → Submodule R A}
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] [IsNonUnitalSuperCommutative 𝒜]
    {δ : A →ₗ[R] A} (hδ : IsEvenSuperderivation 𝒜 δ) :
    @IsTransposedPoissonSuperalgebra R A _ _ _ _ _ 𝒜 _ _ _
      (lieSuperalgebraOfEvenDerivation hδ) := by
  let _ : LieSuperalgebra R 𝒜 := lieSuperalgebraOfEvenDerivation hδ
  refine { transposed_compat := fun {i k u w} v hu hw ↦ ?_ }
  rw [lieSuperalgebraOfEvenDerivation_bracket]
  have huw : koszulSign i k • (u * w) = w * u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul hw hu).symm
  have hudw : koszulSign i k • (u * δ w) = δ w * u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul (hδ.map_mem hw) hu).symm
  have hduw : koszulSign i k • (δ u * w) = w * δ u := by
    rw [koszulSign_comm i k]
    exact (IsNonUnitalSuperCommutative.mul_comm_koszul hw (hδ.map_mem hu)).symm
  rw [derivationSuperbracket_apply, derivationSuperbracket_apply, derivationSuperbracket_apply,
    hδ.leibniz w u, hδ.leibniz w v]
  simp only [mul_sub, add_mul, mul_add, ← mul_assoc, smul_sub, smul_add,
    ← units_smul_mul_left, huw, hudw, hduw, two_nsmul]
  abel

/-- Unital specialization of Theorem 1 directly from `Superalgebra.IsSuperderivation ℬ 0 δ`. -/
@[instance_reducible]
def lieSuperalgebraOfSuperderivation {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] [IsSuperCommutative ℬ]
    {δ : B →ₗ[R] B} (hδ : IsSuperderivation ℬ 0 δ) : LieSuperalgebra R ℬ :=
  lieSuperalgebraOfEvenDerivation (isEvenSuperderivation_iff_isSuperderivation_zero.mpr hδ)

/-- Underlying bilinear bracket of `lieSuperalgebraOfSuperderivation`. -/
theorem lieSuperalgebraOfSuperderivation_bracket {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] [IsSuperCommutative ℬ]
    {δ : B →ₗ[R] B} (hδ : IsSuperderivation ℬ 0 δ) :
    @LieSuperalgebra.bracket R B _ _ _ ℬ _ (lieSuperalgebraOfSuperderivation hδ) =
      derivationSuperbracket δ := by rfl

/-- Unital specialization of Theorem 1: an even `Superalgebra.IsSuperderivation ℬ 0 δ` makes
`(B, ℬ)` a transposed Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_of_isSuperderivation {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] [IsSuperCommutative ℬ]
    {δ : B →ₗ[R] B} (hδ : IsSuperderivation ℬ 0 δ) :
    @IsTransposedPoissonSuperalgebra R B _ _ _ _ _ ℬ _ _ _
      (lieSuperalgebraOfSuperderivation hδ) :=
  isTransposedPoissonSuperalgebra_of_evenDerivation
    (isEvenSuperderivation_iff_isSuperderivation_zero.mpr hδ)

end EvenDerivationConstruction

/-! ### 5. Grading-Preserving Equivalences of Lie and Transposed Poisson Superalgebras -/

/-- A grading-preserving `R`-linear isomorphism of `LieSuperalgebra`s `(L₁, ℒ₁)` and `(L₂, ℒ₂)`. -/
structure LieSuperEquiv (R : Type*) {L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (ℒ₁ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ₁] [LieSuperalgebra R ℒ₁]
    (ℒ₂ : ZMod 2 → Submodule R L₂) [DirectSum.Decomposition ℒ₂] [LieSuperalgebra R ℒ₂]
    extends L₁ ≃ₗ[R] L₂ where
  /-- Forward map preserves parity submodules. -/
  map_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → toLinearEquiv x ∈ ℒ₂ i
  /-- Forward map intertwines the Lie superbrackets. -/
  map_bracket : ∀ x y : L₁,
    toLinearEquiv (LieSuperalgebra.bracket ℒ₁ x y) =
      LieSuperalgebra.bracket ℒ₂ (toLinearEquiv x) (toLinearEquiv y)

/-- A grading-preserving `R`-linear isomorphism of associative superalgebras equipped with
`LieSuperalgebra` brackets, preserving both the associative product and the Lie superbracket. -/
structure TransposedPoissonSuperEquiv (R : Type*) {G₁ G₂ : Type*} [CommRing R]
    [NonUnitalRing G₁] [Module R G₁] [NonUnitalRing G₂] [Module R G₂]
    (𝒜₁ : ZMod 2 → Submodule R G₁) [DirectSum.Decomposition 𝒜₁] [LieSuperalgebra R 𝒜₁]
    (𝒜₂ : ZMod 2 → Submodule R G₂) [DirectSum.Decomposition 𝒜₂] [LieSuperalgebra R 𝒜₂]
    extends LieSuperEquiv R 𝒜₁ 𝒜₂ where
  /-- Forward map preserves the associative superalgebra product. -/
  map_mul : ∀ x y : G₁, toLinearEquiv (x * y) = toLinearEquiv x * toLinearEquiv y

section EquivAPI

variable {R : Type*} [CommRing R]

namespace LieSuperEquiv

variable {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
  [AddCommGroup L₃] [Module R L₃]
  {ℒ₁ : ZMod 2 → Submodule R L₁} [DirectSum.Decomposition ℒ₁] [LieSuperalgebra R ℒ₁]
  {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₂] [LieSuperalgebra R ℒ₂]
  {ℒ₃ : ZMod 2 → Submodule R L₃} [DirectSum.Decomposition ℒ₃] [LieSuperalgebra R ℒ₃]

instance instEquivLike : EquivLike (LieSuperEquiv R ℒ₁ ℒ₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {e₁ e₂ : LieSuperEquiv R ℒ₁ ℒ₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem coe_toLinearEquiv (e : LieSuperEquiv R ℒ₁ ℒ₂) (x : L₁) :
    e.toLinearEquiv x = e x := by rfl

/-- Forward map preserves addition. -/
theorem map_add_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) (x y : L₁) :
    e (x + y) = e x + e y := e.toLinearEquiv.map_add x y

/-- Forward map preserves `R`-scalar multiplication. -/
theorem map_smul_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) (r : R) (x : L₁) :
    e (r • x) = r • e x := e.toLinearEquiv.map_smul r x

/-- Forward map intertwines brackets via `DFunLike` coercion. -/
theorem map_bracket_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) (x y : L₁) :
    e (LieSuperalgebra.bracket ℒ₁ x y) = LieSuperalgebra.bracket ℒ₂ (e x) (e y) :=
  e.map_bracket x y

/-- Forward map preserves parity submodules via `DFunLike` coercion. -/
theorem map_mem_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) :
    e x ∈ ℒ₂ i := e.map_mem hx

/-- Identity `LieSuperEquiv`. -/
def refl (ℒ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    LieSuperEquiv R ℒ ℒ where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_mem _ _ hx := hx
  map_bracket _ _ := by rfl

/-- Inverse of a `LieSuperEquiv` (the inverse automatically preserves `ZMod 2`-parity by
uniqueness of direct-sum decomposition). -/
def symm (e : LieSuperEquiv R ℒ₁ ℒ₂) : LieSuperEquiv R ℒ₂ ℒ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mem {i y} hy := by
    have hsplit : proj ℒ₁ i (e.toLinearEquiv.symm y) +
        proj ℒ₁ (i + 1) (e.toLinearEquiv.symm y) = e.toLinearEquiv.symm y := by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact proj_zero_add_proj_one ℒ₁ _
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
        exact proj_zero_add_proj_one ℒ₁ _
    have hsum : e.toLinearEquiv (proj ℒ₁ i (e.toLinearEquiv.symm y)) +
        e.toLinearEquiv (proj ℒ₁ (i + 1) (e.toLinearEquiv.symm y)) = y := by
      rw [← e.toLinearEquiv.map_add, hsplit, e.toLinearEquiv.apply_symm_apply]
    have hmem1 : e.toLinearEquiv (proj ℒ₁ (i + 1) (e.toLinearEquiv.symm y)) ∈ ℒ₂ (i + 1) :=
      e.map_mem (proj_mem ℒ₁ (i + 1) _)
    have hmem0 : e.toLinearEquiv (proj ℒ₁ (i + 1) (e.toLinearEquiv.symm y)) ∈ ℒ₂ i := by
      rw [eq_sub_of_add_eq' hsum]
      exact sub_mem hy (e.map_mem (proj_mem ℒ₁ i _))
    have hzero : e.toLinearEquiv (proj ℒ₁ (i + 1) (e.toLinearEquiv.symm y)) = 0 :=
      eq_zero_of_mem_of_mem_add_one ℒ₂ hmem0 hmem1
    have hx_eq : proj ℒ₁ i (e.toLinearEquiv.symm y) = e.toLinearEquiv.symm y := by
      apply e.toLinearEquiv.injective
      rw [← add_zero (e.toLinearEquiv (proj ℒ₁ i _)), ← hzero, hsum,
        e.toLinearEquiv.apply_symm_apply]
    rw [← hx_eq]
    exact proj_mem ℒ₁ i _
  map_bracket x y := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.map_bracket,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem symm_apply_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : LieSuperEquiv R ℒ₁ ℒ₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of `LieSuperEquiv`s. -/
def trans (e₁ : LieSuperEquiv R ℒ₁ ℒ₂) (e₂ : LieSuperEquiv R ℒ₂ ℒ₃) :
    LieSuperEquiv R ℒ₁ ℒ₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem _ _ hx := e₂.map_mem (e₁.map_mem hx)
  map_bracket x y := by
    simp only [LinearEquiv.trans_apply, e₁.map_bracket, e₂.map_bracket]

end LieSuperEquiv

namespace TransposedPoissonSuperEquiv

variable {G₁ G₂ G₃ : Type*} [NonUnitalRing G₁] [Module R G₁] [NonUnitalRing G₂] [Module R G₂]
  [NonUnitalRing G₃] [Module R G₃]
  {𝒜₁ : ZMod 2 → Submodule R G₁} [DirectSum.Decomposition 𝒜₁] [LieSuperalgebra R 𝒜₁]
  {𝒜₂ : ZMod 2 → Submodule R G₂} [DirectSum.Decomposition 𝒜₂] [LieSuperalgebra R 𝒜₂]
  {𝒜₃ : ZMod 2 → Submodule R G₃} [DirectSum.Decomposition 𝒜₃] [LieSuperalgebra R 𝒜₃]

instance instEquivLike : EquivLike (TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) G₁ G₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact LieSuperEquiv.ext (congrFun h)

@[ext]
theorem ext {e₁ e₂ : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[grind =]
theorem coe_toLinearEquiv (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x : G₁) :
    e.toLinearEquiv x = e x := by rfl

@[simp, grind =]
theorem coe_toLieSuperEquiv (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x : G₁) :
    e.toLieSuperEquiv x = e x := by rfl

theorem map_add_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x y : G₁) :
    e (x + y) = e x + e y := e.toLinearEquiv.map_add x y

theorem map_smul_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (r : R) (x : G₁) :
    e (r • x) = r • e x := e.toLinearEquiv.map_smul r x

theorem map_mul_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x y : G₁) :
    e (x * y) = e x * e y := e.map_mul x y

theorem map_bracket_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x y : G₁) :
    e (LieSuperalgebra.bracket 𝒜₁ x y) = LieSuperalgebra.bracket 𝒜₂ (e x) (e y) :=
  e.map_bracket x y

theorem map_mem_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) {i : ZMod 2} {x : G₁}
    (hx : x ∈ 𝒜₁ i) : e x ∈ 𝒜₂ i := e.map_mem hx

/-- Identity `TransposedPoissonSuperEquiv`. -/
def refl (𝒜 : ZMod 2 → Submodule R G₁) [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜] :
    TransposedPoissonSuperEquiv R 𝒜 𝒜 where
  toLieSuperEquiv := LieSuperEquiv.refl 𝒜
  map_mul _ _ := by rfl

/-- Inverse of a `TransposedPoissonSuperEquiv`. -/
def symm (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) :
    TransposedPoissonSuperEquiv R 𝒜₂ 𝒜₁ where
  toLieSuperEquiv := e.toLieSuperEquiv.symm
  map_mul x y := by
    apply e.toLinearEquiv.injective
    change e.toLinearEquiv (e.toLinearEquiv.symm (x * y)) =
      e.toLinearEquiv (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y)
    rw [e.toLinearEquiv.apply_symm_apply, e.map_mul,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem symm_apply_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (x : G₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂) (y : G₂) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Composition of `TransposedPoissonSuperEquiv`s. -/
def trans (e₁ : TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₂)
    (e₂ : TransposedPoissonSuperEquiv R 𝒜₂ 𝒜₃) :
    TransposedPoissonSuperEquiv R 𝒜₁ 𝒜₃ where
  toLieSuperEquiv := e₁.toLieSuperEquiv.trans e₂.toLieSuperEquiv
  map_mul x y := by
    simp only [LieSuperEquiv.trans, LinearEquiv.trans_apply, LieSuperEquiv.coe_toLinearEquiv,
      e₁.map_mul, e₂.map_mul]

end TransposedPoissonSuperEquiv

end EquivAPI

end Papers.arxiv_2311_02604
