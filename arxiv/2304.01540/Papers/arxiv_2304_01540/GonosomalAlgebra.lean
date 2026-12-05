module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

open scoped NonUnitalAlgEquiv

/-!
# Gonosomal Algebras: Bases, Linear Forms, and Canonical Coordinate Models

Formalization of the foundational definitions and coordinate models of Section 3 (lines 256–304) of
U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time
dynamical systems* (`arXiv:2304.01540v1`).

Over a field `K` of characteristic different from `2`, a `K`-algebra `A` is *gonosomal of type
`(n, ν)`* (`0 < n`, `0 < ν`) if it admits a basis `(e_i)_{1 ≤ i ≤ n} ∪ (ẽ_p)_{1 ≤ p ≤ ν}` such
that `e_i * e_j = 0`, `ẽ_p * ẽ_q = 0`, `e_i * ẽ_p = ẽ_p * e_i`, and the structure constants of
`e_i * ẽ_p` in `(e, ẽ)` sum to `1`. We construct the concrete coordinate carrier `GonosomalModel`,
establish commutativity and the sex-partitioned weight identity
`ϖ(u * v) = ϖ₁(u) ϖ₂(v) + ϖ₂(u) ϖ₁(v)`, and prove the canonical `K`-algebra isomorphism
`A ≃ₙₐ[K] GonosomalModel B.femaleConst B.maleConst`.

## Main declarations

- `Papers.arxiv_2304_01540.GonosomalBasis`: gonosomal basis of type `(n, ν)` on a `K`-algebra `A`,
  with sex-split basis accessors `female`, `male`, structure constants `femaleConst`, `maleConst`,
  and linear forms `femaleWeight`, `maleWeight`, and `weight`.
- `Papers.arxiv_2304_01540.IsGonosomalAlgebra`: existence of a gonosomal basis of type `(n, ν)`.
- `Papers.arxiv_2304_01540.GonosomalModel`: canonical coordinate `K`-algebra model on
  `Fin n ⊕ Fin ν → K` attached to structure-constant tensors `(γF, γM)` whose rows sum to `1`.
- `Papers.arxiv_2304_01540.GonosomalBasis.equivModel`: canonical `K`-algebra isomorphism between
  `(A, B)` and `GonosomalModel B.femaleConst B.maleConst`.
- `Papers.arxiv_2304_01540.GonosomalModel.norm_toPiLpOne`: explicit `PiLp 1` `ℓ¹`-norm bridge on
  real `GonosomalModel`.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Definition 1 (, lines 269–282): `GonosomalBasis`,
    `IsGonosomalAlgebra`, `GonosomalModel`, `GonosomalBasis.equivModel`
  - Equations (3.1)–(3.3) and (4.6) (lines 274–304, 627–634): `GonosomalBasis.femaleWeight`,
    `GonosomalBasis.maleWeight`, `GonosomalBasis.weight`, `GonosomalBasis.weight_mul`

## Formalization Notes

None in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Gonosomal bases, structure constants, and canonical linear forms -/

section GonosomalBasis

/-- A *gonosomal basis* of type `(n, ν)` (`0 < n`, `0 < ν`) on a non-associative `K`-algebra `A` is
a `K`-basis indexed by `Fin n ⊕ Fin ν` whose female vectors `e_i = basis (.inl i)` and male vectors
`ẽ_p = basis (.inr p)` satisfy `e_i * e_j = 0`, `ẽ_p * ẽ_q = 0`, `e_i * ẽ_p = ẽ_p * e_i`, and
have total coordinate sum `1` on every mixed product `e_i * ẽ_p`. -/
@[ext]
structure GonosomalBasis (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (n ν : ℕ) where
  /-- Positive number of female genetic types. -/
  hn : 0 < n
  /-- Positive number of male genetic types. -/
  hν : 0 < ν
  /-- Underlying `(Fin n ⊕ Fin ν)`-indexed module basis of `A` over `K`. -/
  basis : Module.Basis (Fin n ⊕ Fin ν) K A
  /-- Products of female basis elements vanish: `e_i * e_j = 0`. -/
  mul_inl_inl : ∀ i j : Fin n, basis (.inl i) * basis (.inl j) = 0
  /-- Products of male basis elements vanish: `ẽ_p * ẽ_q = 0`. -/
  mul_inr_inr : ∀ p q : Fin ν, basis (.inr p) * basis (.inr q) = 0
  /-- Female and male basis elements commute: `e_i * ẽ_p = ẽ_p * e_i`. -/
  mul_inl_inr_comm : ∀ (i : Fin n) (p : Fin ν),
    basis (.inl i) * basis (.inr p) = basis (.inr p) * basis (.inl i)
  /-- Structure constants of `e_i * ẽ_p` sum to `1`. -/
  sum_repr_mul_inl_inr : ∀ (i : Fin n) (p : Fin ν),
    (∑ k : Fin n, basis.repr (basis (.inl i) * basis (.inr p)) (.inl k)) +
      (∑ r : Fin ν, basis.repr (basis (.inl i) * basis (.inr p)) (.inr r)) = 1

/-- Given a field `K` (typically with `[NeZero (2 : K)]`), a `K`-algebra `A` is *gonosomal of type
`(n, ν)`* if it admits a gonosomal basis of type `(n, ν)`. -/
def IsGonosomalAlgebra (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (n ν : ℕ) : Prop :=
  Nonempty (GonosomalBasis K A n ν)

/-- Definitional unfolding of `IsGonosomalAlgebra`. -/
theorem isGonosomalAlgebra_def (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (n ν : ℕ) :
    IsGonosomalAlgebra K A n ν = Nonempty (GonosomalBasis K A n ν) := rfl

@[simp, grind =]
theorem isGonosomalAlgebra_iff (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (n ν : ℕ) :
    IsGonosomalAlgebra K A n ν ↔ Nonempty (GonosomalBasis K A n ν) := Iff.rfl

namespace GonosomalBasis

section Coordinates

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
  {n ν : ℕ} (B : GonosomalBasis K A n ν)

/-- The `i`-th female basis vector `e_i` of `B`. -/
noncomputable def female (i : Fin n) : A := B.basis (.inl i)

/-- The `p`-th male basis vector `ẽ_p` of `B`. -/
noncomputable def male (p : Fin ν) : A := B.basis (.inr p)

theorem female_def (i : Fin n) : B.female i = B.basis (.inl i) := rfl
theorem male_def (p : Fin ν) : B.male p = B.basis (.inr p) := rfl

/-- The `i`-th female coordinate `x_i` of an element `z : A` in the gonosomal basis `B`. -/
noncomputable def femaleCoord (z : A) (i : Fin n) : K := B.basis.repr z (.inl i)

/-- The `p`-th male coordinate `y_p` of an element `z : A` in the gonosomal basis `B`. -/
noncomputable def maleCoord (z : A) (p : Fin ν) : K := B.basis.repr z (.inr p)

theorem femaleCoord_def (z : A) (i : Fin n) : B.femaleCoord z i = B.basis.repr z (.inl i) := rfl
theorem maleCoord_def (z : A) (p : Fin ν) : B.maleCoord z p = B.basis.repr z (.inr p) := rfl

@[simp] theorem femaleCoord_zero (i : Fin n) : B.femaleCoord 0 i = 0 := by simp [femaleCoord_def]
@[simp] theorem maleCoord_zero (p : Fin ν) : B.maleCoord 0 p = 0 := by simp [maleCoord_def]

@[simp]
theorem femaleCoord_add (x y : A) (i : Fin n) :
    B.femaleCoord (x + y) i = B.femaleCoord x i + B.femaleCoord y i := by simp [femaleCoord_def]

@[simp]
theorem maleCoord_add (x y : A) (p : Fin ν) :
    B.maleCoord (x + y) p = B.maleCoord x p + B.maleCoord y p := by simp [maleCoord_def]

@[simp]
theorem femaleCoord_smul (c : K) (z : A) (i : Fin n) :
    B.femaleCoord (c • z) i = c * B.femaleCoord z i := by simp [femaleCoord_def]

@[simp]
theorem maleCoord_smul (c : K) (z : A) (p : Fin ν) :
    B.maleCoord (c • z) p = c * B.maleCoord z p := by simp [maleCoord_def]

@[simp]
theorem femaleCoord_female (i j : Fin n) :
    B.femaleCoord (B.female i) j = if i = j then 1 else 0 := by
  simp [femaleCoord_def, female_def, Module.Basis.repr_self, Finsupp.single_apply]

@[simp]
theorem maleCoord_female (i : Fin n) (p : Fin ν) : B.maleCoord (B.female i) p = 0 := by
  simp [maleCoord_def, female_def, Module.Basis.repr_self]

@[simp]
theorem femaleCoord_male (p : Fin ν) (i : Fin n) : B.femaleCoord (B.male p) i = 0 := by
  simp [femaleCoord_def, male_def, Module.Basis.repr_self]

@[simp]
theorem maleCoord_male (p q : Fin ν) :
    B.maleCoord (B.male p) q = if p = q then 1 else 0 := by
  simp [maleCoord_def, male_def, Module.Basis.repr_self, Finsupp.single_apply]

/-- Female structure constant `γ_{ipk}` of `e_i * ẽ_p` along `e_k`. -/
noncomputable def femaleConst (i : Fin n) (p : Fin ν) (k : Fin n) : K :=
  B.femaleCoord (B.female i * B.male p) k

/-- Male structure constant `γ̃_{ipr}` of `e_i * ẽ_p` along `ẽ_r`. -/
noncomputable def maleConst (i : Fin n) (p : Fin ν) (r : Fin ν) : K :=
  B.maleCoord (B.female i * B.male p) r

theorem femaleConst_def (i : Fin n) (p : Fin ν) (k : Fin n) :
    B.femaleConst i p k = B.femaleCoord (B.female i * B.male p) k := rfl

theorem maleConst_def (i : Fin n) (p : Fin ν) (r : Fin ν) :
    B.maleConst i p r = B.maleCoord (B.female i * B.male p) r := rfl

@[simp, grind =]
theorem mul_female_female (i j : Fin n) : B.female i * B.female j = 0 :=
  B.mul_inl_inl i j

@[simp, grind =]
theorem mul_male_male (p q : Fin ν) : B.male p * B.male q = 0 :=
  B.mul_inr_inr p q

theorem mul_female_male_comm (i : Fin n) (p : Fin ν) :
    B.female i * B.male p = B.male p * B.female i :=
  B.mul_inl_inr_comm i p

/-- Basis expansion of every element `z : A` into female and male components. -/
theorem eq_sum_female_add_sum_male (z : A) :
    z = (∑ i : Fin n, B.femaleCoord z i • B.female i) +
      (∑ p : Fin ν, B.maleCoord z p • B.male p) := by
  have h := (B.basis.sum_repr z).symm
  rwa [Fintype.sum_sum_type] at h

/-- Two elements of `A` are equal iff all their female and male coordinates in `B` agree. -/
theorem ext_coord {x y : A} (hf : ∀ i : Fin n, B.femaleCoord x i = B.femaleCoord y i)
    (hm : ∀ p : Fin ν, B.maleCoord x p = B.maleCoord y p) : x = y := by
  rw [B.eq_sum_female_add_sum_male x, B.eq_sum_female_add_sum_male y]
  simp [hf, hm]

/-- Defining expansion `e_i * ẽ_p = ∑ k, γ_{ipk} e_k + ∑ r, γ̃_{ipr} ẽ_r`. -/
theorem mul_female_male_eq_sum (i : Fin n) (p : Fin ν) :
    B.female i * B.male p =
      (∑ k : Fin n, B.femaleConst i p k • B.female k) +
        (∑ r : Fin ν, B.maleConst i p r • B.male r) :=
  B.eq_sum_female_add_sum_male (B.female i * B.male p)

/-- Normalizing identity `∑ k, γ_{ipk} + ∑ r, γ̃_{ipr} = 1` on structure constants. -/
@[simp]
theorem sum_femaleConst_add_sum_maleConst (i : Fin n) (p : Fin ν) :
    (∑ k : Fin n, B.femaleConst i p k) + (∑ r : Fin ν, B.maleConst i p r) = 1 :=
  B.sum_repr_mul_inl_inr i p

/-- The female-coordinate sum linear form `ϖ₁(z) = ∑ i, x_i`. -/
noncomputable def femaleWeight : A →ₗ[K] K where
  toFun z := ∑ i : Fin n, B.femaleCoord z i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum]

/-- The male-coordinate sum linear form `ϖ₂(z) = ∑ p, y_p`. -/
noncomputable def maleWeight : A →ₗ[K] K where
  toFun z := ∑ p : Fin ν, B.maleCoord z p
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum]

/-- The total weight linear form `ϖ(z) = ∑ i, x_i + ∑ p, y_p` satisfying `ϖ(e_i) = ϖ(ẽ_p) = 1`. -/
noncomputable def weight : A →ₗ[K] K := B.femaleWeight + B.maleWeight

theorem femaleWeight_apply (z : A) : B.femaleWeight z = ∑ i : Fin n, B.femaleCoord z i := rfl
theorem maleWeight_apply (z : A) : B.maleWeight z = ∑ p : Fin ν, B.maleCoord z p := rfl

theorem weight_apply (z : A) :
    B.weight z = (∑ i : Fin n, B.femaleCoord z i) + (∑ p : Fin ν, B.maleCoord z p) := rfl

theorem weight_eq_add (z : A) : B.weight z = B.femaleWeight z + B.maleWeight z := rfl

@[simp]
theorem femaleWeight_female (i : Fin n) : B.femaleWeight (B.female i) = 1 := by
  simp [femaleWeight_apply]

@[simp]
theorem maleWeight_female (i : Fin n) : B.maleWeight (B.female i) = 0 := by
  simp [maleWeight_apply]

@[simp]
theorem femaleWeight_male (p : Fin ν) : B.femaleWeight (B.male p) = 0 := by
  simp [femaleWeight_apply]

@[simp]
theorem maleWeight_male (p : Fin ν) : B.maleWeight (B.male p) = 1 := by
  simp [maleWeight_apply]

@[simp]
theorem weight_female (i : Fin n) : B.weight (B.female i) = 1 := by
  simp [weight_eq_add]

@[simp]
theorem weight_male (p : Fin ν) : B.weight (B.male p) = 1 := by
  simp [weight_eq_add]

@[simp]
theorem weight_mul_female_male (i : Fin n) (p : Fin ν) :
    B.weight (B.female i * B.male p) = 1 :=
  B.sum_femaleConst_add_sum_maleConst i p

end Coordinates

section BilinearExpansion

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {n ν : ℕ}

/-- Bilinear coordinate expansion of `x * y` in the gonosomal basis `B`. -/
theorem mul_eq_sum (B : GonosomalBasis K A n ν) (x y : A) :
    x * y = ∑ i : Fin n, ∑ p : Fin ν,
      (B.femaleCoord x i * B.maleCoord y p + B.maleCoord x p * B.femaleCoord y i) •
        (B.female i * B.male p) := by
  conv_lhs => rw [B.eq_sum_female_add_sum_male x, B.eq_sum_female_add_sum_male y]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    mul_female_female, mul_male_male, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
    ← B.mul_female_male_comm]
  have h1 :
      (∑ p : Fin ν, B.maleCoord y p • ∑ i : Fin n, B.femaleCoord x i • (B.female i * B.male p)) =
        ∑ i : Fin n, ∑ p : Fin ν,
          (B.femaleCoord x i * B.maleCoord y p) • (B.female i * B.male p) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [_root_.mul_comm (B.maleCoord y p) (B.femaleCoord x i)]
  have h2 :
      (∑ i : Fin n, B.femaleCoord y i • ∑ p : Fin ν, B.maleCoord x p • (B.female i * B.male p)) =
        ∑ i : Fin n, ∑ p : Fin ν,
          (B.maleCoord x p * B.femaleCoord y i) • (B.female i * B.male p) := by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [_root_.mul_comm (B.femaleCoord y i) (B.maleCoord x p)]
  rw [add_comm, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ (add_smul _ _ _).symm

/-- Female coordinate of a product `x * y` in `B`. -/
theorem femaleCoord_mul (B : GonosomalBasis K A n ν) (x y : A) (k : Fin n) :
    B.femaleCoord (x * y) k = ∑ i : Fin n, ∑ p : Fin ν,
      (B.femaleCoord x i * B.maleCoord y p + B.maleCoord x p * B.femaleCoord y i) *
        B.femaleConst i p k := by
  rw [B.mul_eq_sum x y]
  simp [femaleCoord_def, femaleConst_def, map_sum]

/-- Male coordinate of a product `x * y` in `B`. -/
theorem maleCoord_mul (B : GonosomalBasis K A n ν) (x y : A) (r : Fin ν) :
    B.maleCoord (x * y) r = ∑ i : Fin n, ∑ p : Fin ν,
      (B.femaleCoord x i * B.maleCoord y p + B.maleCoord x p * B.femaleCoord y i) *
        B.maleConst i p r := by
  rw [B.mul_eq_sum x y]
  simp [maleCoord_def, maleConst_def, map_sum]

/-- Every algebra admitting a gonosomal basis is commutative. -/
theorem comm (B : GonosomalBasis K A n ν) (x y : A) : x * y = y * x := by
  rw [B.mul_eq_sum x y, B.mul_eq_sum y x]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  ring

/-- Fundamental bilinear identity `ϖ(x * y) = ϖ₁(x) ϖ₂(y) + ϖ₂(x) ϖ₁(y)` for the canonical weight
linear form of any gonosomal basis. -/
theorem weight_mul (B : GonosomalBasis K A n ν) (x y : A) :
    B.weight (x * y) =
      B.femaleWeight x * B.maleWeight y + B.maleWeight x * B.femaleWeight y := by
  rw [B.mul_eq_sum x y, map_sum]
  simp only [map_sum, map_smul, weight_mul_female_male, smul_eq_mul, mul_one,
    Finset.sum_add_distrib]
  simp only [femaleWeight_apply, maleWeight_apply, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]

end BilinearExpansion

section Ring

variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  {n ν : ℕ} (B : GonosomalBasis K A n ν)

@[simp]
theorem femaleCoord_neg (x : A) (i : Fin n) : B.femaleCoord (-x) i = -B.femaleCoord x i := by
  simp [femaleCoord_def]

@[simp]
theorem maleCoord_neg (x : A) (p : Fin ν) : B.maleCoord (-x) p = -B.maleCoord x p := by
  simp [maleCoord_def]

@[simp]
theorem femaleCoord_sub (x y : A) (i : Fin n) :
    B.femaleCoord (x - y) i = B.femaleCoord x i - B.femaleCoord y i := by
  simp [femaleCoord_def]

@[simp]
theorem maleCoord_sub (x y : A) (p : Fin ν) :
    B.maleCoord (x - y) p = B.maleCoord x p - B.maleCoord y p := by
  simp [maleCoord_def]

end Ring

end GonosomalBasis

end GonosomalBasis

/-! ### 2. Canonical coordinate carrier `GonosomalModel` -/

section GonosomalModel

/-- Canonical coordinate carrier `Fin n ⊕ Fin ν → K` for a gonosomal `K`-algebra of type
`(n, ν)`. -/
def GonosomalModel {K : Type*} {n ν : ℕ}
    (_γF : Fin n → Fin ν → Fin n → K) (_γM : Fin n → Fin ν → Fin ν → K) : Type _ :=
  Fin n ⊕ Fin ν → K

namespace GonosomalModel

section RingInstances

variable {K : Type*} {n ν : ℕ}
  (γF : Fin n → Fin ν → Fin n → K) (γM : Fin n → Fin ν → Fin ν → K)

@[ext]
theorem ext {γF : Fin n → Fin ν → Fin n → K} {γM : Fin n → Fin ν → Fin ν → K}
    {u v : GonosomalModel γF γM} (h : ∀ idx, u idx = v idx) : u = v :=
  funext h

instance instAddCommMonoid [AddCommMonoid K] : AddCommMonoid (GonosomalModel γF γM) :=
  inferInstanceAs (AddCommMonoid (Fin n ⊕ Fin ν → K))

instance instAddCommGroup [AddCommGroup K] : AddCommGroup (GonosomalModel γF γM) :=
  inferInstanceAs (AddCommGroup (Fin n ⊕ Fin ν → K))

instance instModule [Semiring K] : Module K (GonosomalModel γF γM) :=
  inferInstanceAs (Module K (Fin n ⊕ Fin ν → K))

@[simp]
theorem zero_apply [AddCommMonoid K] (idx : Fin n ⊕ Fin ν) :
    (0 : GonosomalModel γF γM) idx = 0 := rfl

@[simp]
theorem add_apply [AddCommMonoid K] (u v : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    (u + v) idx = u idx + v idx := rfl

@[simp]
theorem neg_apply [AddCommGroup K] (u : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    (-u) idx = -u idx := rfl

@[simp]
theorem sub_apply [AddCommGroup K] (u v : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    (u - v) idx = u idx - v idx := rfl

@[simp]
theorem smul_apply [Semiring K] (c : K) (u : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    (c • u) idx = c * u idx := rfl

instance instTopologicalSpace [TopologicalSpace K] : TopologicalSpace (GonosomalModel γF γM) :=
  inferInstanceAs (TopologicalSpace (Fin n ⊕ Fin ν → K))

instance instIsTopologicalAddGroup [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] :
    IsTopologicalAddGroup (GonosomalModel γF γM) :=
  inferInstanceAs (IsTopologicalAddGroup (Fin n ⊕ Fin ν → K))

instance instContinuousSMul [Semiring K] [TopologicalSpace K] [ContinuousMul K] :
    ContinuousSMul K (GonosomalModel γF γM) :=
  inferInstanceAs (ContinuousSMul K (Fin n ⊕ Fin ν → K))

instance instT2Space [TopologicalSpace K] [T2Space K] : T2Space (GonosomalModel γF γM) :=
  inferInstanceAs (T2Space (Fin n ⊕ Fin ν → K))

/-- Coordinate `K`-linear equivalence identifying `GonosomalModel γF γM` with
`Fin n ⊕ Fin ν → K`. -/
def toFunEquiv [Semiring K] : GonosomalModel γF γM ≃ₗ[K] (Fin n ⊕ Fin ν → K) :=
  LinearEquiv.refl K (Fin n ⊕ Fin ν → K)

@[simp]
theorem toFunEquiv_apply [Semiring K] (u : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    toFunEquiv γF γM u idx = u idx := rfl

@[simp]
theorem toFunEquiv_symm_apply [Semiring K] (u : Fin n ⊕ Fin ν → K) (idx : Fin n ⊕ Fin ν) :
    (toFunEquiv γF γM).symm u idx = u idx := rfl

/-- Construct an element of `GonosomalModel γF γM` from female coordinates `x : Fin n → K` and male
coordinates `y : Fin ν → K`. -/
def ofPair (x : Fin n → K) (y : Fin ν → K) : GonosomalModel γF γM :=
  Sum.elim x y

@[simp]
theorem ofPair_inl (x : Fin n → K) (y : Fin ν → K) (i : Fin n) :
    ofPair γF γM x y (.inl i) = x i := rfl

@[simp]
theorem ofPair_inr (x : Fin n → K) (y : Fin ν → K) (p : Fin ν) :
    ofPair γF γM x y (.inr p) = y p := rfl

/-- Gonosomal bilinear multiplication on `GonosomalModel γF γM`. -/
instance instMul [CommSemiring K] : Mul (GonosomalModel γF γM) where
  mul u v :=
    ofPair γF γM
      (fun k ↦ ∑ i : Fin n, ∑ p : Fin ν,
        (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γF i p k)
      (fun r ↦ ∑ i : Fin n, ∑ p : Fin ν,
        (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γM i p r)

@[simp]
theorem mul_inl [CommSemiring K] (u v : GonosomalModel γF γM) (k : Fin n) :
    (u * v) (.inl k) =
      ∑ i : Fin n, ∑ p : Fin ν,
        (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γF i p k := rfl

@[simp]
theorem mul_inr [CommSemiring K] (u v : GonosomalModel γF γM) (r : Fin ν) :
    (u * v) (.inr r) =
      ∑ i : Fin n, ∑ p : Fin ν,
        (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γM i p r := rfl

instance instNonUnitalNonAssocCommRing [CommRing K] :
    NonUnitalNonAssocCommRing (GonosomalModel γF γM) where
  mul_comm u v := funext fun idx ↦ by
    cases idx <;> simp only [mul_inl, mul_inr] <;>
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_ <;> ring
  left_distrib u v w := funext fun idx ↦ by
    cases idx
    · change (∑ i, ∑ p, (u (.inl i) * (v (.inr p) + w (.inr p)) +
          u (.inr p) * (v (.inl i) + w (.inl i))) * γF i p _) =
        (∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γF i p _) +
          (∑ i, ∑ p, (u (.inl i) * w (.inr p) + u (.inr p) * w (.inl i)) * γF i p _)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · change (∑ i, ∑ p, (u (.inl i) * (v (.inr p) + w (.inr p)) +
          u (.inr p) * (v (.inl i) + w (.inl i))) * γM i p _) =
        (∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γM i p _) +
          (∑ i, ∑ p, (u (.inl i) * w (.inr p) + u (.inr p) * w (.inl i)) * γM i p _)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  right_distrib u v w := funext fun idx ↦ by
    cases idx
    · change (∑ i, ∑ p, ((u (.inl i) + v (.inl i)) * w (.inr p) +
          (u (.inr p) + v (.inr p)) * w (.inl i)) * γF i p _) =
        (∑ i, ∑ p, (u (.inl i) * w (.inr p) + u (.inr p) * w (.inl i)) * γF i p _) +
          (∑ i, ∑ p, (v (.inl i) * w (.inr p) + v (.inr p) * w (.inl i)) * γF i p _)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · change (∑ i, ∑ p, ((u (.inl i) + v (.inl i)) * w (.inr p) +
          (u (.inr p) + v (.inr p)) * w (.inl i)) * γM i p _) =
        (∑ i, ∑ p, (u (.inl i) * w (.inr p) + u (.inr p) * w (.inl i)) * γM i p _) +
          (∑ i, ∑ p, (v (.inl i) * w (.inr p) + v (.inr p) * w (.inl i)) * γM i p _)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  zero_mul u := funext fun idx ↦ by
    cases idx
    · change ∑ i, ∑ p, (0 * u (.inr p) + 0 * u (.inl i)) * γF i p _ = 0; simp
    · change ∑ i, ∑ p, (0 * u (.inr p) + 0 * u (.inl i)) * γM i p _ = 0; simp
  mul_zero u := funext fun idx ↦ by
    cases idx
    · change ∑ i, ∑ p, (u (.inl i) * 0 + u (.inr p) * 0) * γF i p _ = 0; simp
    · change ∑ i, ∑ p, (u (.inl i) * 0 + u (.inr p) * 0) * γM i p _ = 0; simp

instance instIsScalarTower [CommRing K] :
    IsScalarTower K (GonosomalModel γF γM) (GonosomalModel γF γM) where
  smul_assoc c u v := funext fun idx ↦ by
    cases idx
    · change (∑ i, ∑ p, ((c * u (.inl i)) * v (.inr p) + (c * u (.inr p)) * v (.inl i)) *
          γF i p _) =
        c * ∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γF i p _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · change (∑ i, ∑ p, ((c * u (.inl i)) * v (.inr p) + (c * u (.inr p)) * v (.inl i)) *
          γM i p _) =
        c * ∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γM i p _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

instance instSMulCommClass [CommRing K] :
    SMulCommClass K (GonosomalModel γF γM) (GonosomalModel γF γM) where
  smul_comm c u v := funext fun idx ↦ by
    cases idx
    · change c * (∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γF i p _) =
        ∑ i, ∑ p, (u (.inl i) * (c * v (.inr p)) + u (.inr p) * (c * v (.inl i))) * γF i p _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · change c * (∑ i, ∑ p, (u (.inl i) * v (.inr p) + u (.inr p) * v (.inl i)) * γM i p _) =
        ∑ i, ∑ p, (u (.inl i) * (c * v (.inr p)) + u (.inr p) * (c * v (.inl i))) * γM i p _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Standard `(Fin n ⊕ Fin ν)`-basis of `GonosomalModel γF γM`. -/
noncomputable def stdModuleBasis [CommRing K] :
    Module.Basis (Fin n ⊕ Fin ν) K (GonosomalModel γF γM) :=
  (Pi.basisFun K (Fin n ⊕ Fin ν)).map (toFunEquiv γF γM).symm

@[simp]
theorem stdModuleBasis_apply [CommRing K] (idx jdx : Fin n ⊕ Fin ν) :
    stdModuleBasis γF γM idx jdx = if jdx = idx then 1 else 0 := by
  simp [stdModuleBasis, Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem stdModuleBasis_repr [CommRing K] (u : GonosomalModel γF γM) (idx : Fin n ⊕ Fin ν) :
    (stdModuleBasis γF γM).repr u idx = u idx := by
  simp [stdModuleBasis]

/-- When `0 < n`, `0 < ν`, and `∑ k, γF_{ipk} + ∑ r, γM_{ipr} = 1` for all `i, p`, the standard
basis of `GonosomalModel γF γM` is a gonosomal basis of type `(n, ν)`. -/
noncomputable def gonosomalBasis [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1) :
    GonosomalBasis K (GonosomalModel γF γM) n ν where
  hn := hn
  hν := hν
  basis := stdModuleBasis γF γM
  mul_inl_inl i j := funext fun idx ↦ by
    cases idx
    · change ∑ i', ∑ p', _ * γF i' p' _ = 0; simp
    · change ∑ i', ∑ p', _ * γM i' p' _ = 0; simp
  mul_inr_inr p q := funext fun idx ↦ by
    cases idx
    · change ∑ i', ∑ p', _ * γF i' p' _ = 0; simp
    · change ∑ i', ∑ p', _ * γM i' p' _ = 0; simp
  mul_inl_inr_comm i p := mul_comm _ _
  sum_repr_mul_inl_inr i p := by
    have hinl : ∀ k : Fin n,
        (stdModuleBasis γF γM (.inl i) * stdModuleBasis γF γM (.inr p)) (.inl k) =
          γF i p k := fun k ↦ by
      rw [mul_inl]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hinr : ∀ r : Fin ν,
        (stdModuleBasis γF γM (.inl i) * stdModuleBasis γF γM (.inr p)) (.inr r) =
          γM i p r := fun r ↦ by
      rw [mul_inr]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp [hinl, hinr, hsum i p]

@[simp]
theorem femaleCoord_gonosomalBasis [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1)
    (u : GonosomalModel γF γM) (i : Fin n) :
    (gonosomalBasis γF γM hn hν hsum).femaleCoord u i = u (.inl i) := by
  simp [GonosomalBasis.femaleCoord_def, gonosomalBasis]

@[simp]
theorem maleCoord_gonosomalBasis [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1)
    (u : GonosomalModel γF γM) (p : Fin ν) :
    (gonosomalBasis γF γM hn hν hsum).maleCoord u p = u (.inr p) := by
  simp [GonosomalBasis.maleCoord_def, gonosomalBasis]

@[simp]
theorem femaleConst_gonosomalBasis [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1)
    (i : Fin n) (p : Fin ν) (k : Fin n) :
    (gonosomalBasis γF γM hn hν hsum).femaleConst i p k = γF i p k := by
  rw [GonosomalBasis.femaleConst_def, femaleCoord_gonosomalBasis,
    GonosomalBasis.female_def, GonosomalBasis.male_def]
  change (stdModuleBasis γF γM (.inl i) * stdModuleBasis γF γM (.inr p)) (.inl k) = γF i p k
  rw [mul_inl, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem maleConst_gonosomalBasis [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1)
    (i : Fin n) (p : Fin ν) (r : Fin ν) :
    (gonosomalBasis γF γM hn hν hsum).maleConst i p r = γM i p r := by
  rw [GonosomalBasis.maleConst_def, maleCoord_gonosomalBasis,
    GonosomalBasis.female_def, GonosomalBasis.male_def]
  change (stdModuleBasis γF γM (.inl i) * stdModuleBasis γF γM (.inr p)) (.inr r) = γM i p r
  rw [mul_inr, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every `GonosomalModel γF γM` with `0 < n`, `0 < ν`, and unit row sums is a gonosomal `K`-algebra
of type `(n, ν)`. -/
theorem isGonosomalAlgebra [CommRing K] (hn : 0 < n) (hν : 0 < ν)
    (hsum : ∀ (i : Fin n) (p : Fin ν), (∑ k : Fin n, γF i p k) + (∑ r : Fin ν, γM i p r) = 1) :
    IsGonosomalAlgebra K (GonosomalModel γF γM) n ν :=
  ⟨gonosomalBasis γF γM hn hν hsum⟩

/-- Explicit `PiLp 1` `ℓ¹`-norm bridge `‖toLp 1 u‖ = ∑ i, |u (.inl i)| + ∑ p, |u (.inr p)|` on a
real `GonosomalModel`. -/
theorem norm_toPiLpOne {n ν : ℕ}
    (γF : Fin n → Fin ν → Fin n → ℝ) (γM : Fin n → Fin ν → Fin ν → ℝ)
    (u : GonosomalModel γF γM) :
    ‖(WithLp.equiv 1 (Fin n ⊕ Fin ν → ℝ)).symm u‖ =
      (∑ i : Fin n, |u (.inl i)|) + (∑ p : Fin ν, |u (.inr p)|) := by
  have h1 := PiLp.norm_eq_of_nat (p := 1) 1 (by norm_num)
    ((WithLp.equiv 1 (Fin n ⊕ Fin ν → ℝ)).symm u)
  simpa [Fintype.sum_sum_type, Real.norm_eq_abs] using h1

end RingInstances

end GonosomalModel

/-- Any `K`-algebra `A` equipped with a gonosomal basis `B` is canonically `K`-algebra isomorphic
to `GonosomalModel B.femaleConst B.maleConst`. -/
noncomputable def GonosomalBasis.equivModel {K A : Type*} [CommRing K]
    [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n ν : ℕ} (B : GonosomalBasis K A n ν) :
    A ≃ₙₐ[K] GonosomalModel B.femaleConst B.maleConst where
  toFun z :=
    (GonosomalModel.toFunEquiv B.femaleConst B.maleConst).symm (fun idx ↦ B.basis.repr z idx)
  invFun u :=
    B.basis.repr.symm
      (Finsupp.equivFunOnFinite.symm (GonosomalModel.toFunEquiv B.femaleConst B.maleConst u))
  left_inv z := by
    have h : (Finsupp.equivFunOnFinite.symm fun idx ↦ B.basis.repr z idx) = B.basis.repr z := by
      ext idx; simp
    simp [h]
  right_inv u := by ext idx; simp
  map_add' x y := by ext idx; simp
  map_smul' c z := by ext idx; simp
  map_mul' x y := by
    ext idx
    cases idx with
    | inl k =>
      simpa [GonosomalBasis.femaleCoord_def, GonosomalBasis.maleCoord_def, GonosomalModel.mul_inl]
        using B.femaleCoord_mul x y k
    | inr r =>
      simpa [GonosomalBasis.femaleCoord_def, GonosomalBasis.maleCoord_def, GonosomalModel.mul_inr]
        using B.maleCoord_mul x y r

end GonosomalModel

/-- `K`-linear equivalence underlying a non-unital `K`-algebra equivalence `φ : A ≃ₙₐ[K] A'`. -/
def nonUnitalAlgEquivToLinearEquiv {K A A' : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [NonUnitalNonAssocSemiring A'] [Module K A']
    (φ : A ≃ₙₐ[K] A') : A ≃ₗ[K] A' :=
  { φ.toEquiv with
    map_add' := map_add φ
    map_smul' := map_smul φ }

@[simp]
theorem nonUnitalAlgEquivToLinearEquiv_apply {K A A' : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [NonUnitalNonAssocSemiring A'] [Module K A']
    (φ : A ≃ₙₐ[K] A') (x : A) :
    nonUnitalAlgEquivToLinearEquiv φ x = φ x := rfl

@[simp]
theorem nonUnitalAlgEquivToLinearEquiv_symm_apply {K A A' : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [NonUnitalNonAssocSemiring A'] [Module K A']
    (φ : A ≃ₙₐ[K] A') (y : A') :
    (nonUnitalAlgEquivToLinearEquiv φ).symm y = φ.symm y := rfl

/-- Nonemptiness of `Fin n × Fin ν` for any gonosomal basis `B`. -/
theorem GonosomalBasis.prodUnivNonempty {K A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] {n ν : ℕ} (B : GonosomalBasis K A n ν) :
    (Finset.univ : Finset (Fin n × Fin ν)).Nonempty :=
  ⟨(⟨0, B.hn⟩, ⟨0, B.hν⟩), Finset.mem_univ _⟩

/-- Nonemptiness of `(Fin n × Fin ν) × (Fin n × Fin ν)` for any gonosomal basis `B`. -/
theorem GonosomalBasis.prod4UnivNonempty {K A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] {n ν : ℕ} (B : GonosomalBasis K A n ν) :
    (Finset.univ : Finset ((Fin n × Fin ν) × (Fin n × Fin ν))).Nonempty :=
  ⟨((⟨0, B.hn⟩, ⟨0, B.hν⟩), (⟨0, B.hn⟩, ⟨0, B.hν⟩)), Finset.mem_univ _⟩

end Papers.arxiv_2304_01540

end
