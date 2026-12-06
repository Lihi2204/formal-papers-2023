module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v1,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.RingTheory.Semisimple.NilpotentIdeal

/-!
# Definitions and Core API for Almost Inner Rickart Algebras

Core algebraic definitions and basic API for `arXiv:2310.11519v1` ("On some counterparts of
Rickart $*$-algebras", by F. N. Arzikulov and U. I. Khakimov): inner quadratic annihilators,
square and cube sets, Peirce corners, nilpotent non-unital associative algebras and subalgebras,
semisimple and one-dimensional simple subalgebras, Condition (A) (almost inner Rickart algebras),
Condition (B) (both universal as stated and existential as used in proofs), and almost inner
RJ-algebras.

## Main declarations

- `Papers.arxiv_2310_11519.innerQuadAnn`: the inner quadratic annihilator
  `^{\perp_q}\mathcal{B} = \{a \in A \mid \forall s \in \mathcal{B},\, s a s = 0\}`.
- `Papers.arxiv_2310_11519.sqSet`, `Papers.arxiv_2310_11519.cubeSet`,
  `Papers.arxiv_2310_11519.peirceCorner`: square sets, cube sets, and Peirce corners `e A e`.
- `Papers.arxiv_2310_11519.IsTwoSided`, `Papers.arxiv_2310_11519.IsNilpotentAlg`,
  `Papers.arxiv_2310_11519.IsNilpotentSubalg`, `Papers.arxiv_2310_11519.IsElemNilpotent`,
  `Papers.arxiv_2310_11519.IsCommSubalg`: two-sided ideal, nilpotency, and commutativity
  predicates on non-unital associative algebras.
- `Papers.arxiv_2310_11519.IsSemisimpleNonUnitalRing`,
  `Papers.arxiv_2310_11519.IsSimpleOneDimAlg`: semisimple and one-dimensional simple
  non-unital subalgebras.
- `Papers.arxiv_2310_11519.IsAlmostInnerRickart`,
  `Papers.arxiv_2310_11519.SatisfiesConditionB`,
  `Papers.arxiv_2310_11519.SatisfiesExistentialConditionB`: Condition (A) and Condition (B).
- `Papers.arxiv_2310_11519.IsAlmostInnerRJJordan`: Jordan analog (almost inner RJ-algebra).

## Source correspondence

- `main.tex` (L75–110): `innerQuadAnn`, `sqSet`, `peirceCorner`,
  `IsAlmostInnerRickart` (Condition (A)).
- `main.tex` (L241): `cubeSet` (`\mathcal{N}^3 = \{a^3 : a \in N\}`).
- `main.tex` (L450–457): `IsAlmostInnerRJJordan`.
- `main.tex` (L493–500): `SatisfiesConditionB`.
-/

public section

namespace Papers.arxiv_2310_11519

/-! ### 1. Inner Quadratic Annihilators, Square/Cube Sets, and Peirce Corners -/

section BasicSets

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The inner quadratic annihilator `^{\perp_q}\mathcal{B}` of a subset `B` of an algebra `A`,
consisting of all `a : A` satisfying `s * a * s = 0` for all `s ∈ B`. -/
@[nolint defsWithUnderscore]
def innerQuadAnn (B : Set A) : Set A :=
  {a : A | ∀ s ∈ B, s * a * s = 0}

/-- Definitional unfolding of `innerQuadAnn`. -/
theorem innerQuadAnn_def (B : Set A) :
    innerQuadAnn B = {a : A | ∀ s ∈ B, s * a * s = 0} := by rfl

/-- Membership characterization for `innerQuadAnn`. -/
@[simp, grind =]
theorem mem_innerQuadAnn_iff {B : Set A} {a : A} :
    a ∈ innerQuadAnn B ↔ ∀ s ∈ B, s * a * s = 0 := by rfl

/-- Membership in `innerQuadAnn {x}` is `x * a * x = 0`. -/
theorem mem_innerQuadAnn_singleton_iff {x a : A} :
    a ∈ innerQuadAnn ({x} : Set A) ↔ x * a * x = 0 := by
  simp [innerQuadAnn]

/-- The inner quadratic annihilator of `{0}` is the entire algebra. -/
@[simp]
theorem innerQuadAnn_singleton_zero :
    innerQuadAnn ({(0 : A)} : Set A) = Set.univ := by
  ext a
  simp

/-- The set of squares `{a * a | a ∈ T}` of elements of `T`. -/
@[nolint defsWithUnderscore]
def sqSet (T : Set A) : Set A :=
  {x : A | ∃ a ∈ T, a * a = x}

/-- Definitional unfolding of `sqSet`. -/
theorem sqSet_def (T : Set A) :
    sqSet T = {x : A | ∃ a ∈ T, a * a = x} := by rfl

/-- Membership characterization for `sqSet`. -/
@[simp, grind =]
theorem mem_sqSet_iff {T : Set A} {x : A} :
    x ∈ sqSet T ↔ ∃ a ∈ T, a * a = x := by rfl

/-- If `a ∈ T`, then `a * a ∈ sqSet T`. -/
theorem mul_self_mem_sqSet {T : Set A} {a : A} (ha : a ∈ T) : a * a ∈ sqSet T :=
  ⟨a, ha, rfl⟩

/-- If `0 ∈ T`, then `0 ∈ sqSet T`. -/
theorem zero_mem_sqSet {T : Set A} (h0 : (0 : A) ∈ T) : (0 : A) ∈ sqSet T :=
  ⟨0, h0, zero_mul 0⟩

/-- The set of cubes `{a * a * a | a ∈ T}` of elements of `T`. -/
@[nolint defsWithUnderscore]
def cubeSet (T : Set A) : Set A :=
  {x : A | ∃ a ∈ T, a * a * a = x}

/-- Definitional unfolding of `cubeSet`. -/
theorem cubeSet_def (T : Set A) :
    cubeSet T = {x : A | ∃ a ∈ T, a * a * a = x} := by rfl

/-- Membership characterization for `cubeSet`. -/
@[simp, grind =]
theorem mem_cubeSet_iff {T : Set A} {x : A} :
    x ∈ cubeSet T ↔ ∃ a ∈ T, a * a * a = x := by rfl

/-- The Peirce corner `e * A * e = {e * a * e | a : A}` associated with `e : A`. -/
@[nolint defsWithUnderscore]
def peirceCorner (e : A) : Set A :=
  {x : A | ∃ a : A, e * a * e = x}

/-- Definitional unfolding of `peirceCorner`. -/
theorem peirceCorner_def (e : A) :
    peirceCorner e = {x : A | ∃ a : A, e * a * e = x} := by rfl

/-- Membership characterization for `peirceCorner`. -/
@[simp, grind =]
theorem mem_peirceCorner_iff {e x : A} :
    x ∈ peirceCorner e ↔ ∃ a : A, e * a * e = x := by rfl

/-- `0` belongs to `peirceCorner e`. -/
theorem zero_mem_peirceCorner (e : A) : (0 : A) ∈ peirceCorner e :=
  ⟨0, by simp⟩

end BasicSets

section PeirceAssoc

variable {A : Type*} [NonUnitalRing A]

/-- If `e` is idempotent in an associative ring, then `e ∈ peirceCorner e`. -/
theorem self_mem_peirceCorner {e : A} (he : IsIdempotentElem e) : e ∈ peirceCorner e :=
  ⟨e, by rw [he.eq, he.eq]⟩

/-- For an idempotent `e` in an associative ring, `x ∈ peirceCorner e ↔ e * x = x ∧ x * e = x`. -/
theorem mem_peirceCorner_iff_mul_eq {e x : A} (he : IsIdempotentElem e) :
    x ∈ peirceCorner e ↔ e * x = x ∧ x * e = x := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, he.eq]
    · rw [mul_assoc, he.eq]
  · rintro ⟨hl, hr⟩
    exact ⟨x, by rw [hl, hr]⟩

end PeirceAssoc

/-! ### 2. Two-Sided Subalgebras, Nilpotency, and Commutativity -/

section SubalgebraProps

variable {F A : Type*} [CommSemiring F] [NonUnitalNonAssocRing A] [Module F A]

/-- A non-unital subalgebra `N` is a two-sided ideal of `A` if it is closed under left and right
multiplication by arbitrary elements of `A`. -/
@[nolint defsWithUnderscore]
def IsTwoSided (N : NonUnitalSubalgebra F A) : Prop :=
  ∀ a : A, ∀ x ∈ N, a * x ∈ N ∧ x * a ∈ N

/-- Definitional unfolding of `IsTwoSided`. -/
theorem isTwoSided_def (N : NonUnitalSubalgebra F A) :
    IsTwoSided N = (∀ a : A, ∀ x ∈ N, a * x ∈ N ∧ x * a ∈ N) := by rfl

/-- Characterization of `IsTwoSided`. -/
theorem isTwoSided_iff {N : NonUnitalSubalgebra F A} :
    IsTwoSided N ↔ ∀ a : A, ∀ x ∈ N, a * x ∈ N ∧ x * a ∈ N := by rfl

/-- Left ideal closure from `IsTwoSided`. -/
theorem IsTwoSided.mul_mem_left {N : NonUnitalSubalgebra F A} (hN : IsTwoSided N)
    (a : A) {x : A} (hx : x ∈ N) : a * x ∈ N :=
  (hN a x hx).1

/-- Right ideal closure from `IsTwoSided`. -/
theorem IsTwoSided.mul_mem_right {N : NonUnitalSubalgebra F A} (hN : IsTwoSided N)
    {x : A} (hx : x ∈ N) (a : A) : x * a ∈ N :=
  (hN a x hx).2

/-- The whole subalgebra `⊤` is two-sided. -/
theorem isTwoSided_top [IsScalarTower F A A] [SMulCommClass F A A] :
    IsTwoSided (⊤ : NonUnitalSubalgebra F A) :=
  fun _ _ _ ↦ ⟨trivial, trivial⟩

/-- The zero subalgebra `⊥` is two-sided. -/
theorem isTwoSided_bot [IsScalarTower F A A] [SMulCommClass F A A] :
    IsTwoSided (⊥ : NonUnitalSubalgebra F A) := by
  intro a x hx
  rw [NonUnitalAlgebra.mem_bot] at hx
  subst hx
  simp

/-- A non-unital subalgebra `N` is commutative if `x * y = y * x` for all `x, y ∈ N`. -/
@[nolint defsWithUnderscore]
def IsCommSubalg (N : NonUnitalSubalgebra F A) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, x * y = y * x

/-- Definitional unfolding of `IsCommSubalg`. -/
theorem isCommSubalg_def (N : NonUnitalSubalgebra F A) :
    IsCommSubalg N = (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) := by rfl

/-- Characterization of `IsCommSubalg`. -/
theorem isCommSubalg_iff {N : NonUnitalSubalgebra F A} :
    IsCommSubalg N ↔ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by rfl

end SubalgebraProps

section Nilpotency

variable {A : Type*}

/-- Left-associated `(n + 1)`-fold product `f 0 * f 1 * ... * f n` in an algebra without unit. -/
@[nolint defsWithUnderscore]
def prodPow [Mul A] (f : ℕ → A) : ℕ → A
  | 0 => f 0
  | n + 1 => prodPow f n * f (n + 1)

/-- Base case for `prodPow`. -/
@[simp]
theorem prodPow_zero [Mul A] (f : ℕ → A) : prodPow f 0 = f 0 := by rfl

/-- Step equation for `prodPow`. -/
@[simp]
theorem prodPow_succ [Mul A] (f : ℕ → A) (n : ℕ) :
    prodPow f (n + 1) = prodPow f n * f (n + 1) := by rfl

/-- For a constant sequence `fun _ ↦ a`, `prodPow` equals `Semigroup.ppow a (Nat.succPNat n)`. -/
theorem prodPow_const [Semigroup A] (a : A) (n : ℕ) :
    prodPow (fun _ ↦ a) n = Semigroup.ppow a (Nat.succPNat n) := by
  induction n with
  | zero => exact (Semigroup.ppow_one a).symm
  | succ k ih =>
      have hsucc : Nat.succPNat (k + 1) = Nat.succPNat k + 1 := by
        apply Subtype.ext; rfl
      rw [prodPow_succ, ih, hsucc, Semigroup.ppow_succ]

/-- An associative non-unital algebra `A` is nilpotent if there exists `m` such that every
`(m + 1)`-fold product vanishes. -/
@[nolint defsWithUnderscore]
def IsNilpotentAlg (A : Type*) [NonUnitalRing A] : Prop :=
  ∃ m : ℕ, ∀ f : ℕ → A, prodPow f m = 0

/-- Definitional unfolding of `IsNilpotentAlg`. -/
theorem isNilpotentAlg_def (A : Type*) [NonUnitalRing A] :
    IsNilpotentAlg A = (∃ m : ℕ, ∀ f : ℕ → A, prodPow f m = 0) := by rfl

/-- Characterization of `IsNilpotentAlg`. -/
theorem isNilpotentAlg_iff {A : Type*} [NonUnitalRing A] :
    IsNilpotentAlg A ↔ ∃ m : ℕ, ∀ f : ℕ → A, prodPow f m = 0 := by rfl

/-- An element `a` of a semigroup with zero is nilpotent if some positive power `a^k` vanishes. -/
@[nolint defsWithUnderscore]
def IsElemNilpotent [Zero A] [Semigroup A] (a : A) : Prop :=
  ∃ k : ℕ+, Semigroup.ppow a k = 0

/-- Definitional unfolding of `IsElemNilpotent`. -/
theorem isElemNilpotent_def [Zero A] [Semigroup A] (a : A) :
    IsElemNilpotent a = (∃ k : ℕ+, Semigroup.ppow a k = 0) := by rfl

/-- Characterization of `IsElemNilpotent`. -/
theorem isElemNilpotent_iff [Zero A] [Semigroup A] {a : A} :
    IsElemNilpotent a ↔ ∃ k : ℕ+, Semigroup.ppow a k = 0 := by rfl

/-- Every idempotent satisfying `IsElemNilpotent e` is zero. -/
theorem IsElemNilpotent.eq_zero_of_isIdempotentElem [Zero A] [Semigroup A] {e : A}
    (hnil : IsElemNilpotent e) (hid : IsIdempotentElem e) : e = 0 := by
  obtain ⟨k, hk⟩ := hnil
  rwa [Semigroup.IsIdempotentElem.ppow_eq hid k] at hk

/-- In a unital ring, `IsElemNilpotent a` coincides with `IsNilpotent a`. -/
theorem isElemNilpotent_iff_isNilpotent [Ring A] [Nontrivial A] {a : A} :
    IsElemNilpotent a ↔ IsNilpotent a := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rwa [← Semigroup.ppow_eq_pow]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        rw [pow_zero] at hk
        exact False.elim (one_ne_zero hk)
    | succ m =>
        refine ⟨Nat.succPNat m, ?_⟩
        rw [Semigroup.ppow_eq_pow]
        exact hk

/-- In any ring (possibly subsingleton), `IsNilpotent a` implies `IsElemNilpotent a`. -/
theorem IsNilpotent.isElemNilpotent [Ring A] {a : A} (ha : IsNilpotent a) :
    IsElemNilpotent a := by
  obtain ⟨k, hk⟩ := ha
  cases k with
  | zero =>
      rw [pow_zero] at hk
      refine ⟨1, ?_⟩
      rw [Semigroup.ppow_one, ← one_mul a, hk, zero_mul]
  | succ m =>
      refine ⟨Nat.succPNat m, ?_⟩
      rw [Semigroup.ppow_eq_pow]
      exact hk

/-- Every element of a nilpotent associative algebra is nilpotent. -/
theorem IsNilpotentAlg.isElemNilpotent [NonUnitalRing A] (hA : IsNilpotentAlg A) (a : A) :
    IsElemNilpotent a := by
  obtain ⟨m, hm⟩ := hA
  refine ⟨Nat.succPNat m, ?_⟩
  rw [← prodPow_const a m]
  exact hm (fun _ ↦ a)

/-- A nilpotent associative algebra has no nonzero idempotents. -/
theorem IsNilpotentAlg.eq_zero_of_isIdempotentElem [NonUnitalRing A] (hA : IsNilpotentAlg A)
    {e : A} (he : IsIdempotentElem e) : e = 0 :=
  (hA.isElemNilpotent e).eq_zero_of_isIdempotentElem he

/-- A non-unital subalgebra `N` is nilpotent if `N` as a non-unital ring is nilpotent. -/
@[nolint defsWithUnderscore]
def IsNilpotentSubalg {F : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (N : NonUnitalSubalgebra F A) : Prop :=
  IsNilpotentAlg N

/-- Definitional unfolding of `IsNilpotentSubalg`. -/
theorem isNilpotentSubalg_def {F : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (N : NonUnitalSubalgebra F A) :
    IsNilpotentSubalg N = IsNilpotentAlg N := by rfl

/-- Characterization of `IsNilpotentSubalg` in terms of ambient sequences in `N`. -/
theorem isNilpotentSubalg_iff {F : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {N : NonUnitalSubalgebra F A} :
    IsNilpotentSubalg N ↔ ∃ m : ℕ, ∀ f : ℕ → A, (∀ i, f i ∈ N) → prodPow f m = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun f hf ↦ ?_⟩
    let g : ℕ → ↥N := fun i ↦ ⟨f i, hf i⟩
    have hsub : ∀ k, (prodPow (A := ↥N) g k : A) = prodPow f k := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
          change ((prodPow (A := ↥N) g j * g (j + 1) : ↥N) : A) = prodPow f j * f (j + 1)
          rw [NonUnitalSubsemiring.coe_mul, ih]
    have hg := congrArg Subtype.val (hm g)
    simpa [hsub m] using hg
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g ↦ ?_⟩
    apply Subtype.ext
    have hsub : ∀ k, prodPow (fun i ↦ (g i : A)) k = (prodPow (A := ↥N) g k : A) := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
          change prodPow (fun i ↦ (g i : A)) j * (g (j + 1) : A) =
            ((prodPow (A := ↥N) g j * g (j + 1) : ↥N) : A)
          rw [ih, NonUnitalSubsemiring.coe_mul]
    rw [← hsub m]
    exact hm (fun i ↦ (g i : A)) (fun i ↦ (g i).prop)

/-- The zero subalgebra `⊥` is nilpotent. -/
theorem isNilpotentSubalg_bot {F : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    IsNilpotentSubalg (⊥ : NonUnitalSubalgebra F A) := by
  rw [isNilpotentSubalg_iff]
  refine ⟨0, fun f hf ↦ ?_⟩
  rw [prodPow_zero]
  exact NonUnitalAlgebra.mem_bot.mp (hf 0)

/-- Every element in a nilpotent subalgebra `N` is nilpotent in `A`. -/
theorem IsNilpotentSubalg.isElemNilpotent {F : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {N : NonUnitalSubalgebra F A} (hN : IsNilpotentSubalg N) {a : A}
    (ha : a ∈ N) : IsElemNilpotent a := by
  obtain ⟨m, hm⟩ := isNilpotentSubalg_iff.mp hN
  refine ⟨Nat.succPNat m, ?_⟩
  rw [← prodPow_const a m]
  exact hm (fun _ ↦ a) (fun _ ↦ ha)

end Nilpotency

/-! ### 3. Semisimple and One-Dimensional Simple Subalgebras -/

section SemisimpleSubalg

/-- Endow a `NonUnitalRing S` with a `Ring` structure given a two-sided multiplicative identity
`u : S`. Kept as an explicit `def` rather than a global instance. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def nonUnitalRingToRing {S : Type*} [NonUnitalRing S] (u : S)
    (hul : ∀ x : S, u * x = x) (hur : ∀ x : S, x * u = x) : Ring S where
  one := u
  one_mul := hul
  mul_one := hur

/-- Endow a `NonUnitalRing S` over `F` with an `Algebra F S` structure given a two-sided unit `u`.
Kept as an explicit `def` rather than a global instance. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def nonUnitalAlgToAlgebra {F S : Type*} [CommSemiring F] [NonUnitalRing S] [Module F S]
    [SMulCommClass F S S] [IsScalarTower F S S] (u : S)
    (hul : ∀ x : S, u * x = x) (hur : ∀ x : S, x * u = x) :
    @Algebra F S _ (nonUnitalRingToRing u hul hur).toSemiring :=
  let _ : Ring S := nonUnitalRingToRing u hul hur
  { smul := (· • ·)
    algebraMap :=
      { toFun := fun r ↦ r • u
        map_one' := one_smul F u
        map_mul' := fun r s ↦ by
          change (r * s) • u = (r • u) * (s • u)
          rw [smul_mul_assoc, mul_smul_comm, hul u, smul_smul]
        map_zero' := zero_smul F u
        map_add' := fun r s ↦ add_smul r s u }
    commutes' := fun r x ↦ by
      change (r • u) * x = x * (r • u)
      rw [smul_mul_assoc, mul_smul_comm, hul x, hur x]
    smul_def' := fun r x ↦ by
      change r • x = (r • u) * x
      rw [smul_mul_assoc, hul x] }

/-- A non-unital ring `S` is semisimple in the finite-dimensional/Artinian sense if it admits a
two-sided multiplicative identity making it an `IsSemisimpleRing` (note that `Subsingleton S` is
automatically covered with `u = 0`). -/
@[nolint defsWithUnderscore]
def IsSemisimpleNonUnitalRing (S : Type*) [NonUnitalRing S] : Prop :=
  ∃ (u : S) (hul : ∀ x : S, u * x = x) (hur : ∀ x : S, x * u = x),
    @IsSemisimpleRing S (nonUnitalRingToRing u hul hur)

/-- Definitional unfolding of `IsSemisimpleNonUnitalRing`. -/
theorem isSemisimpleNonUnitalRing_def (S : Type*) [NonUnitalRing S] :
    IsSemisimpleNonUnitalRing S =
      (∃ (u : S) (hul : ∀ x : S, u * x = x) (hur : ∀ x : S, x * u = x),
        @IsSemisimpleRing S (nonUnitalRingToRing u hul hur)) := by rfl

/-- Characterization of `IsSemisimpleNonUnitalRing`. -/
theorem isSemisimpleNonUnitalRing_iff {S : Type*} [NonUnitalRing S] :
    IsSemisimpleNonUnitalRing S ↔
      ∃ (u : S) (hul : ∀ x : S, u * x = x) (hur : ∀ x : S, x * u = x),
        @IsSemisimpleRing S (nonUnitalRingToRing u hul hur) := by rfl

/-- Any unital `IsSemisimpleRing` satisfies `IsSemisimpleNonUnitalRing`. -/
theorem isSemisimpleNonUnitalRing_of_isSemisimpleRing {S : Type*} [instS : Ring S]
    [hss : IsSemisimpleRing S] : IsSemisimpleNonUnitalRing S := by
  refine ⟨1, one_mul, mul_one, ?_⟩
  let R1 : Ring S := nonUnitalRingToRing (1 : S) one_mul mul_one
  exact @RingEquiv.isSemisimpleRing S S instS R1
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl } hss

/-- The zero subalgebra `⊥` satisfies `IsSemisimpleNonUnitalRing`. -/
theorem isSemisimpleNonUnitalRing_bot {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    IsSemisimpleNonUnitalRing (⊥ : NonUnitalSubalgebra F A) := by
  have _ : Subsingleton (⊥ : NonUnitalSubalgebra F A) :=
    ⟨fun x y ↦ Subtype.ext (by
      rw [NonUnitalAlgebra.mem_bot.mp x.2, NonUnitalAlgebra.mem_bot.mp y.2])⟩
  refine ⟨0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _, ?_⟩
  let _ : Ring (⊥ : NonUnitalSubalgebra F A) := nonUnitalRingToRing 0
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
  infer_instance

/-- A non-unital `F`-algebra `S` is a one-dimensional simple algebra if `Module.finrank F S = 1`
and multiplication on `S` is not identically zero. -/
@[nolint defsWithUnderscore]
def IsSimpleOneDimAlg (F S : Type*) [Field F] [NonUnitalRing S] [Module F S] : Prop :=
  Module.finrank F S = 1 ∧ ∃ a b : S, a * b ≠ 0

/-- Definitional unfolding of `IsSimpleOneDimAlg`. -/
theorem isSimpleOneDimAlg_def (F S : Type*) [Field F] [NonUnitalRing S] [Module F S] :
    IsSimpleOneDimAlg F S = (Module.finrank F S = 1 ∧ ∃ a b : S, a * b ≠ 0) := by rfl

/-- Characterization of `IsSimpleOneDimAlg`. -/
theorem isSimpleOneDimAlg_iff {F S : Type*} [Field F] [NonUnitalRing S] [Module F S] :
    IsSimpleOneDimAlg F S ↔ Module.finrank F S = 1 ∧ ∃ a b : S, a * b ≠ 0 := by rfl

/-- A one-dimensional simple algebra `S` over a field `F` contains a nonzero idempotent `p`
spanning `S`. -/
theorem IsSimpleOneDimAlg.exists_idempotent_span {F S : Type*} [Field F] [NonUnitalRing S]
    [Module F S] [SMulCommClass F S S] [IsScalarTower F S S]
    (hS : IsSimpleOneDimAlg F S) :
    ∃ p : S, p ≠ 0 ∧ IsIdempotentElem p ∧ Submodule.span F ({p} : Set S) = ⊤ := by
  obtain ⟨hdim, a, b, hab⟩ := hS
  have ha0 : a ≠ 0 := fun h ↦ hab (by rw [h, zero_mul])
  have hfin : FiniteDimensional F S := Module.finite_of_finrank_eq_succ hdim
  have hspan_a : Submodule.span F ({a} : Set S) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton ha0, hdim]
  have hb_mem : b ∈ Submodule.span F ({a} : Set S) := hspan_a ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb_mem
  have haa : a * a ≠ 0 := by
    intro h
    apply hab
    rw [mul_smul_comm, h, smul_zero]
  have haa_mem : a * a ∈ Submodule.span F ({a} : Set S) := hspan_a ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp haa_mem
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply haa
    rw [← hc, zero_smul]
  refine ⟨c⁻¹ • a, smul_ne_zero (inv_ne_zero hc0) ha0, ?_, ?_⟩
  · rw [isIdempotentElem_iff, smul_mul_assoc, mul_smul_comm, ← hc, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  · apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (smul_ne_zero (inv_ne_zero hc0) ha0), hdim]

/-- A one-dimensional simple algebra `S` satisfies `IsSemisimpleNonUnitalRing S`. -/
theorem IsSimpleOneDimAlg.isSemisimpleNonUnitalRing {F S : Type*} [Field F] [NonUnitalRing S]
    [Module F S] [SMulCommClass F S S] [IsScalarTower F S S]
    (hS : IsSimpleOneDimAlg F S) : IsSemisimpleNonUnitalRing S := by
  obtain ⟨p, hp0, hpid, hspan⟩ := hS.exists_idempotent_span
  have hmul : ∀ x : S, p * x = x ∧ x * p = x := by
    intro x
    have hx : x ∈ Submodule.span F ({p} : Set S) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    constructor
    · rw [mul_smul_comm, hpid.eq]
    · rw [smul_mul_assoc, hpid.eq]
  refine ⟨p, fun x ↦ (hmul x).1, fun x ↦ (hmul x).2, ?_⟩
  let _ : Ring S := nonUnitalRingToRing p (fun x ↦ (hmul x).1) (fun x ↦ (hmul x).2)
  have _ : Nontrivial S := ⟨⟨p, 0, hp0⟩⟩
  have hsimp : IsSimpleModule S S := by
    rw [isSimpleModule_self_iff_isUnit]
    refine ⟨inferInstance, fun x hx0 ↦ ?_⟩
    have hx : x ∈ Submodule.span F ({p} : Set S) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc0 : c ≠ 0 := fun h ↦ hx0 (by rw [h, zero_smul])
    refine ⟨⟨c • p, c⁻¹ • p, ?_, ?_⟩, rfl⟩
    · change (c • p) * (c⁻¹ • p) = p
      rw [smul_mul_assoc, mul_smul_comm, hpid.eq, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    · change (c⁻¹ • p) * (c • p) = p
      rw [smul_mul_assoc, mul_smul_comm, hpid.eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  let _ := hsimp
  infer_instance

/-- If `A = S ⊕ N` with `S` semisimple and `N` a nilpotent two-sided ideal, then `N` contains
every nilpotent two-sided subalgebra `I` of `A` (so `N` is the unique nilpotent radical). -/
theorem le_of_isNilpotentSubalg_of_isCompl {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} (hS : IsSemisimpleNonUnitalRing S)
    (hN2 : IsTwoSided N) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    {I : NonUnitalSubalgebra F A} (hI2 : IsTwoSided I) (hInil : IsNilpotentSubalg I) :
    I ≤ N := by
  obtain ⟨u, hul, hur, hSss⟩ := hS
  let _ : Ring S := nonUnitalRingToRing u hul hur
  let _ := hSss
  let projS : A →ₗ[F] S.toSubmodule := S.toSubmodule.projectionOnto N.toSubmodule hSN
  have hsub_mem : ∀ z : A, z - (projS z : A) ∈ N := by
    intro z
    change z - (projS z : A) ∈ N.toSubmodule
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hSN]
    rw [map_sub, Submodule.projectionOnto_apply_left hSN ⟨(projS z : A), (projS z).prop⟩,
      sub_self]
  intro x hxI
  have hx_sub : x - (projS x : A) ∈ N := hsub_mem x
  set s : ↥S := projS x
  have hs_zero : s = 0 := by
    let J_set : Set S := {y : S | ∃ z ∈ I, projS z = y}
    let J : Submodule S S :=
      { carrier := J_set
        zero_mem' := ⟨0, zero_mem I, by simp⟩
        add_mem' := by
          rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ + z₂, add_mem hz₁ hz₂, by simp⟩
        smul_mem' := by
          rintro r _ ⟨z, hz, rfl⟩
          refine ⟨(r : A) * z, hI2.mul_mem_left (r : A) hz, ?_⟩
          set sz : ↥S := projS z
          have hzn : z - (sz : A) ∈ N := hsub_mem z
          have hrz_eq : (r : A) * z =
              ((r * sz : S) : A) + (r : A) * (z - (sz : A)) := by
            rw [mul_sub, NonUnitalSubsemiring.coe_mul]
            abel
          have hrn : (r : A) * (z - (sz : A)) ∈ N := hN2.mul_mem_left (r : A) hzn
          have hproj : projS ((r : A) * z) =
              projS (((r * sz : S) : A) + (r : A) * (z - (sz : A))) := by
            rw [hrz_eq]
          rw [map_add] at hproj
          have h1 : projS ((r * sz : S) : A) = r * sz :=
            Submodule.projectionOnto_apply_left hSN ⟨(r * sz : S), (r * sz).prop⟩
          have h2 : projS ((r : A) * (z - (sz : A))) = 0 :=
            (Submodule.projectionOnto_apply_eq_zero_iff hSN).mpr hrn
          rw [h1, h2, add_zero] at hproj
          exact hproj }
    have hJnil : ∀ y ∈ J, IsNilpotent y := by
      rintro y ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := hInil.isElemNilpotent hz
      have hpow : ∀ m : ℕ+, (projS z : A) - z ∈ N →
          ((Semigroup.ppow (projS z : ↥S) m : ↥S) : A) - Semigroup.ppow z m ∈ N := by
        intro m hmem
        induction m using PNat.recOn with
        | one => simpa [Semigroup.ppow_one] using hmem
        | succ m ih =>
            have hstep : ((Semigroup.ppow (projS z : ↥S) (m + 1) : ↥S) : A) -
                Semigroup.ppow z (m + 1) =
                ((Semigroup.ppow (projS z : ↥S) m : ↥S) : A) *
                  ((projS z : A) - z) +
                (((Semigroup.ppow (projS z : ↥S) m : ↥S) : A) -
                  Semigroup.ppow z m) * z := by
              rw [Semigroup.ppow_succ, Semigroup.ppow_succ]
              change ((((Semigroup.ppow (projS z : ↥S) m : ↥S) * (projS z : ↥S) : ↥S) : A)) -
                Semigroup.ppow z m * z = _
              rw [NonUnitalSubsemiring.coe_mul, mul_sub, sub_mul, sub_add_sub_cancel]
            rw [hstep]
            exact add_mem (hN2.mul_mem_left _ hmem) (hN2.mul_mem_right ih _)
      have hdiff0 : (projS z : A) - z ∈ N := by
        have hsub := hsub_mem z
        have hneg : (projS z : A) - z = -(z - (projS z : A)) := by abel
        rw [hneg]
        exact neg_mem hsub
      have hk' := hpow k hdiff0
      rw [hk, sub_zero] at hk'
      have hs_mem_S : ((Semigroup.ppow (projS z : ↥S) k : ↥S) : A) ∈ S :=
        (Semigroup.ppow (projS z : ↥S) k).prop
      have hdisj : S.toSubmodule ⊓ N.toSubmodule = ⊥ := hSN.disjoint.eq_bot
      have hbot : ((Semigroup.ppow (projS z : ↥S) k : ↥S) : A) = 0 := by
        have hmem : ((Semigroup.ppow (projS z : ↥S) k : ↥S) : A) ∈
            S.toSubmodule ⊓ N.toSubmodule := ⟨hs_mem_S, hk'⟩
        rw [hdisj, Submodule.mem_bot] at hmem
        exact hmem
      have hpp : Semigroup.ppow (projS z : ↥S) k = 0 := Subtype.ext hbot
      refine ⟨k, ?_⟩
      rwa [← Semigroup.ppow_eq_pow]
    have hJbot : J = ⊥ := Submodule.eq_bot_of_forall_isNilpotent hJnil
    have hsJ : s ∈ J := ⟨x, hxI, rfl⟩
    rw [hJbot, Submodule.mem_bot] at hsJ
    exact hsJ
  have hx_mem : x - (0 : A) ∈ N := by
    have h0 : (s : A) = 0 := by rw [hs_zero]; rfl
    rwa [← h0]
  simpa using hx_mem

end SemisimpleSubalg

/-! ### 4. Almost Inner Rickart Algebras, Condition (B), and Almost Inner RJ-Algebras -/

section AlmostInnerRickart

variable {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]

/-- Condition (A): An associative algebra `A` decomposed as `S ⊕ N` is an **almost inner Rickart
algebra** if for every `x : A`, there exists an idempotent `e : A` such that
`^{\perp_q}{x} ∩ (S^2 ∪ N^2) = e A e ∩ (S^2 ∪ N^2)`. -/
@[nolint defsWithUnderscore]
def IsAlmostInnerRickart (S N : NonUnitalSubalgebra F A) : Prop :=
  ∀ x : A, ∃ e : A, IsIdempotentElem e ∧
    innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))

/-- Definitional unfolding of `IsAlmostInnerRickart`. -/
theorem isAlmostInnerRickart_def (S N : NonUnitalSubalgebra F A) :
    IsAlmostInnerRickart S N =
      (∀ x : A, ∃ e : A, IsIdempotentElem e ∧
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) := by rfl

/-- Characterization of `IsAlmostInnerRickart`. -/
theorem isAlmostInnerRickart_iff {S N : NonUnitalSubalgebra F A} :
    IsAlmostInnerRickart S N ↔
      ∀ x : A, ∃ e : A, IsIdempotentElem e ∧
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by rfl

/-- Condition (B) as stated in the paper: every idempotent `e : A` witnessing Condition (A)
for some `x : A` lies in `S`. -/
@[nolint defsWithUnderscore]
def SatisfiesConditionB (S N : NonUnitalSubalgebra F A) : Prop :=
  ∀ x e : A, IsIdempotentElem e →
    innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) →
    e ∈ S

/-- Definitional unfolding of `SatisfiesConditionB`. -/
theorem satisfiesConditionB_def (S N : NonUnitalSubalgebra F A) :
    SatisfiesConditionB S N =
      (∀ x e : A, IsIdempotentElem e →
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) →
        e ∈ S) := by rfl

/-- Characterization of `SatisfiesConditionB`. -/
theorem satisfiesConditionB_iff {S N : NonUnitalSubalgebra F A} :
    SatisfiesConditionB S N ↔
      ∀ x e : A, IsIdempotentElem e →
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) →
        e ∈ S := by rfl

/-- Existential Condition (B): for every `x : A`, there exists an idempotent `e ∈ S` witnessing
Condition (A) at `x`. This is the exact consequence of Condition (A) + Condition (B) used in
the proofs of Lemma 2.71, Lemma 1.1, and Theorem 2.7. -/
@[nolint defsWithUnderscore]
def SatisfiesExistentialConditionB (S N : NonUnitalSubalgebra F A) : Prop :=
  ∀ x : A, ∃ e ∈ S, IsIdempotentElem e ∧
    innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))

/-- Definitional unfolding of `SatisfiesExistentialConditionB`. -/
theorem satisfiesExistentialConditionB_def (S N : NonUnitalSubalgebra F A) :
    SatisfiesExistentialConditionB S N =
      (∀ x : A, ∃ e ∈ S, IsIdempotentElem e ∧
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) := by rfl

/-- Characterization of `SatisfiesExistentialConditionB`. -/
theorem satisfiesExistentialConditionB_iff {S N : NonUnitalSubalgebra F A} :
    SatisfiesExistentialConditionB S N ↔
      ∀ x : A, ∃ e ∈ S, IsIdempotentElem e ∧
        innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by rfl

/-- Condition (A) together with Condition (B) implies `SatisfiesExistentialConditionB`. -/
theorem IsAlmostInnerRickart.satisfiesExistentialConditionB {S N : NonUnitalSubalgebra F A}
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    SatisfiesExistentialConditionB S N := by
  intro x
  obtain ⟨e, he, heq⟩ := hA x
  exact ⟨e, hB x e he heq, he, heq⟩

/-- Existential Condition (B) immediately implies Condition (A). -/
theorem SatisfiesExistentialConditionB.isAlmostInnerRickart {S N : NonUnitalSubalgebra F A}
    (hEB : SatisfiesExistentialConditionB S N) : IsAlmostInnerRickart S N := by
  intro x
  obtain ⟨e, _, he, heq⟩ := hEB x
  exact ⟨e, he, heq⟩

end AlmostInnerRickart

section AlmostInnerRJ

/-- Definition (`main.tex` L450–457): A commutative Jordan algebra `J` over `F` with a
decomposition `S ⊕ N` is an **almost inner RJ-algebra** if for every `a : J`, there exists an
idempotent `e ∈ S` such that
`{x : J | U_a(x) = 0} ∩ (S^2 ∪ N^2) = U_e(J) ∩ (S^2 ∪ N^2)`,
where `U_x = CommJordan.quadOp F x`. -/
@[nolint defsWithUnderscore]
def IsAlmostInnerRJJordan {F J : Type*} [CommRing F] [NonUnitalNonAssocCommRing J]
    [Module F J] [SMulCommClass F J J] (S N : Submodule F J) : Prop :=
  ∀ a : J, ∃ e ∈ S, IsIdempotentElem e ∧
    {x : J | CommJordan.quadOp F a x = 0} ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J)) =
      Set.range (CommJordan.quadOp F e) ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J))

/-- Definitional unfolding of `IsAlmostInnerRJJordan`. -/
theorem isAlmostInnerRJJordan_def {F J : Type*} [CommRing F] [NonUnitalNonAssocCommRing J]
    [Module F J] [SMulCommClass F J J] (S N : Submodule F J) :
    IsAlmostInnerRJJordan S N =
      (∀ a : J, ∃ e ∈ S, IsIdempotentElem e ∧
        {x : J | CommJordan.quadOp F a x = 0} ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J)) =
          Set.range (CommJordan.quadOp F e) ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J))) := by rfl

/-- Characterization of `IsAlmostInnerRJJordan`. -/
theorem isAlmostInnerRJJordan_iff {F J : Type*} [CommRing F] [NonUnitalNonAssocCommRing J]
    [Module F J] [SMulCommClass F J J] {S N : Submodule F J} :
    IsAlmostInnerRJJordan S N ↔
      ∀ a : J, ∃ e ∈ S, IsIdempotentElem e ∧
        {x : J | CommJordan.quadOp F a x = 0} ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J)) =
          Set.range (CommJordan.quadOp F e) ∩ (sqSet (S : Set J) ∪ sqSet (N : Set J)) := by
  rfl

end AlmostInnerRJ

end Papers.arxiv_2310_11519
