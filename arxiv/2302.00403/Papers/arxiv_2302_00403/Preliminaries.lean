module

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.TransposedPoisson.ExtensionMutation

/-!
# Preliminaries on Transposed Poisson Structures and Extensions by Zero

Section 1 of Kaygorodov and Khrypchenko, *Transposed Poisson structures on
generalized Witt algebras and Block Lie algebras* (`arXiv:2302.00403`), built directly on
`PaperLib.Algebra.Lie.DeltaDerivation.Basic`,
`PaperLib.Algebra.TransposedPoisson.LieStructure`, and
`PaperLib.Algebra.TransposedPoisson.ExtensionMutation`.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.Prelim`:

* `isTransposedPoissonMul_iff_two_smul`, `isTransposedPoissonAlgebra_iff_not_isLieAbelian`,
  `isPoissonMul_iff`, `isTransposedPoissonMul_iff_isTransposedPoissonBracket`:
  transposed Poisson algebra definitions and carrier bridge.
* `isDeltaDerivation_inv_two_iff_two_smul`, `isDeltaDerivation_inv_two_smul_id`,
  `deltaDerivationSubmodule_le_span_id_iff`, `deltaDerivationSubmodule_inv_two_eq_span_id_iff`,
  `isTransposedLeibnizMul_iff_forall_isDeltaDerivation`,
  `isTransposedPoissonMul_iff_forall_isDeltaDerivation`,
  `isTransposedPoissonAlgebra_iff_forall_isDeltaDerivation`:
  $\frac{1}{2}$-derivation space $\Delta(\mathfrak{L})$ and key characterization lemma.
* `linearIndependent_pair_of_lie_ne_zero`,
  `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank_of_le`,
  `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank`,
  `eq_zero_of_isTransposedPoissonMul_of_not_isLieAbelian`,
  `not_isTransposedPoissonAlgebra_of_deltaDerivationSubmodule_le_span_id`:
  triviality of transposed Poisson structures when $\Delta(\mathfrak{L})$ consists only of
  scalar multiples of the identity.
* `conjMul_apply`, `isTransposedPoissonMul_conjMul_iff`, `isPoissonMul_conjMul_iff`,
  `nonempty_transposedPoissonEquiv_iff_exists_conjMul`:
  isomorphism transport via conjugation.
* `extensionByZero_add_apply`, `isCommutative_extensionByZero_iff`,
  `isAssociative_extensionByZero_iff`,
  `isAssociative_extensionByZero_of_center_le_derived`,
  `isTransposedPoissonMul_extensionByZero`, `isPoissonMul_extensionByZero`,
  `eq_extensionByZero_of_mem_center_of_derived_zero`,
  `isTransposedPoissonAlgebra_heisenbergExtMul`, `isPoissonMul_heisenbergExtMul`:
  central extensions by zero from a complement of $[\mathfrak{L}, \mathfrak{L}]$ and Heisenberg
  non-vacuity checks.

## Source correspondence

From `main.tex`:
* , , :
  `isTransposedPoissonMul_iff_two_smul`, `isTransposedPoissonAlgebra_iff_not_isLieAbelian`,
  `isPoissonMul_iff`, `isTransposedPoissonMul_iff_isTransposedPoissonBracket`.
* , :
  `isDeltaDerivation_inv_two_iff_two_smul`, `isDeltaDerivation_inv_two_smul_id`,
  `deltaDerivationSubmodule_le_span_id_iff`, `deltaDerivationSubmodule_inv_two_eq_span_id_iff`.
* : `isTransposedLeibnizMul_iff_forall_isDeltaDerivation`,
  `isTransposedPoissonMul_iff_forall_isDeltaDerivation`,
  `isTransposedPoissonAlgebra_iff_forall_isDeltaDerivation`.
* : `linearIndependent_pair_of_lie_ne_zero`,
  `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank_of_le`,
  `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank`,
  `eq_zero_of_isTransposedPoissonMul_of_not_isLieAbelian`,
  `not_isTransposedPoissonAlgebra_of_deltaDerivationSubmodule_le_span_id`.
* : `extensionByZero_add_apply`,
  `isCommutative_extensionByZero_iff`, `isAssociative_extensionByZero_iff`,
  `isAssociative_extensionByZero_of_center_le_derived`,
  `isTransposedPoissonMul_extensionByZero`, `isPoissonMul_extensionByZero`,
  `eq_extensionByZero_of_mem_center_of_derived_zero`.
-/

public section

namespace Papers.arxiv_2302_00403

namespace Prelim

open LieAlgebra

/-! ### 1. Transposed Poisson and Poisson Predicates -/

section Predicates

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Characterization of `LieAlgebra.IsTransposedPoissonMul` using `R`-scalar multiplication
`(2 : R) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆`. -/
theorem isTransposedPoissonMul_iff_two_smul {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, (2 : R) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) := by
  rw [LieAlgebra.isTransposedPoissonMul_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun x y z ↦ ?_
  rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]

private lemma not_isLieAbelian_iff_exists_lie_ne_zero :
    ¬IsLieAbelian L ↔ ∃ x y : L, ⁅x, y⁆ ≠ 0 :=
  ⟨fun hab ↦ by by_contra! hzero; exact hab ⟨hzero⟩,
    fun ⟨_, _, hxy⟩ hab ↦ hxy (hab.trivial _ _)⟩

/-- Characterization of `LieAlgebra.IsTransposedPoissonAlgebra` in terms of `¬IsLieAbelian L`. -/
theorem isTransposedPoissonAlgebra_iff_not_isLieAbelian {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonAlgebra mul ↔
      mul ≠ 0 ∧ ¬IsLieAbelian L ∧ IsTransposedPoissonMul mul := by
  rw [LieAlgebra.isTransposedPoissonAlgebra_iff, not_isLieAbelian_iff_exists_lie_ne_zero]

/-- Characterization of `LieAlgebra.IsPoissonMul` (`1`-to-`1` recall of
`LieAlgebra.isPoissonMul_iff`). -/
theorem isPoissonMul_iff {mul : L →ₗ[R] L →ₗ[R] L} :
    IsPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, ⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆) :=
  LieAlgebra.isPoissonMul_iff

/-- Bridge between `LieAlgebra.IsTransposedPoissonMul` and
`LinearMap.IsTransposedPoissonBracket` (`1`-to-`1` recall of
`LieAlgebra.isTransposedPoissonMul_iff_isTransposedPoissonBracket`). -/
theorem isTransposedPoissonMul_iff_isTransposedPoissonBracket
    {mul : L →ₗ[R] L →ₗ[R] L}
    (hcomm : ∀ x y : L, mul x y = mul y x)
    (hassoc : ∀ x y z : L, mul (mul x y) z = mul x (mul y z)) :
    IsTransposedPoissonMul mul ↔
      let _ := nonUnitalCommRingOfMul mul hcomm hassoc
      LinearMap.IsTransposedPoissonBracket (lieBracketLinearMap R L) :=
  LieAlgebra.isTransposedPoissonMul_iff_isTransposedPoissonBracket hcomm hassoc

end Predicates

/-! ### 2. Half-Derivations and Key Characterization Lemma -/

section HalfDerivations

/-- Over any commutative ring `R`, `deltaDerivationSubmodule R L δ ≤ span {id}` iff every
`δ`-derivation of `L` is a scalar multiple of `LinearMap.id`. -/
theorem deltaDerivationSubmodule_le_span_id_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {δ : R} :
    deltaDerivationSubmodule R L δ ≤ Submodule.span R {(LinearMap.id : L →ₗ[R] L)} ↔
      ∀ φ : L →ₗ[R] L, IsDeltaDerivation δ φ →
        ∃ c : R, φ = c • (LinearMap.id : L →ₗ[R] L) := by
  rw [IsConcreteLE.le_iff]
  refine forall_congr' fun φ ↦ ?_
  rw [mem_deltaDerivationSubmodule_iff, Submodule.mem_span_singleton]
  exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ eq_comm

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- Over a field `F` with `(2 : F) ≠ 0`, `φ : L →ₗ[F] L` is a `2⁻¹`-derivation iff
`(2 : F) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆` for all `x, y : L`. -/
theorem isDeltaDerivation_inv_two_iff_two_smul (h2 : (2 : F) ≠ 0) {φ : L →ₗ[F] L} :
    IsDeltaDerivation ((2 : F)⁻¹) φ ↔
      ∀ x y : L, (2 : F) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, smul_smul, mul_inv_cancel₀ h2, one_smul]
  · rw [← h, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Over a field `F` with `(2 : F) ≠ 0`, every scalar multiple `c • LinearMap.id` is a
`2⁻¹`-derivation of `L`. -/
theorem isDeltaDerivation_inv_two_smul_id (h2 : (2 : F) ≠ 0) (c : F) :
    IsDeltaDerivation ((2 : F)⁻¹) (c • (LinearMap.id : L →ₗ[F] L)) :=
  IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ h2) c

/-- Over a field `F` with `(2 : F) ≠ 0`, `deltaDerivationSubmodule F L 2⁻¹ = span {id}` iff every
`2⁻¹`-derivation of `L` is a scalar multiple of `LinearMap.id`. -/
theorem deltaDerivationSubmodule_inv_two_eq_span_id_iff (h2 : (2 : F) ≠ 0) :
    deltaDerivationSubmodule F L ((2 : F)⁻¹) =
      Submodule.span F {(LinearMap.id : L →ₗ[F] L)} ↔
      ∀ φ : L →ₗ[F] L, IsDeltaDerivation ((2 : F)⁻¹) φ →
        ∃ c : F, φ = c • (LinearMap.id : L →ₗ[F] L) := by
  rw [← deltaDerivationSubmodule_le_span_id_iff]
  refine ⟨le_of_eq, fun hle ↦ le_antisymm hle ?_⟩
  rw [Submodule.span_singleton_le_iff_mem, mem_deltaDerivationSubmodule_iff]
  simpa using isDeltaDerivation_inv_two_smul_id (L := L) h2 1

/-- Over a field `F` with `(2 : F) ≠ 0`, the transposed Leibniz identity holds for `mul` iff
every left multiplication `mul z` (`z : L`) is a `2⁻¹`-derivation of `L`. -/
theorem isTransposedLeibnizMul_iff_forall_isDeltaDerivation (h2 : (2 : F) ≠ 0)
    {mul : L →ₗ[F] L →ₗ[F] L} :
    (∀ x y z : L, (2 : ℕ) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) ↔
      ∀ z : L, IsDeltaDerivation ((2 : F)⁻¹) (mul z) := by
  simp_rw [isDeltaDerivation_inv_two_iff_two_smul h2, two_smul]
  exact ⟨fun h z x y ↦ h x y z, fun h x y z ↦ h z x y⟩

/-- Key characterization lemma: over a field `F` with `(2 : F) ≠ 0`, `mul`
defines a transposed Poisson structure on `L` iff `mul` is commutative, associative, and each
`mul z` (`z : L`) is a `2⁻¹`-derivation of `L`. -/
theorem isTransposedPoissonMul_iff_forall_isDeltaDerivation (h2 : (2 : F) ≠ 0)
    {mul : L →ₗ[F] L →ₗ[F] L} :
    IsTransposedPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        ∀ z : L, IsDeltaDerivation ((2 : F)⁻¹) (mul z) := by
  rw [LieAlgebra.isTransposedPoissonMul_iff,
    isTransposedLeibnizMul_iff_forall_isDeltaDerivation h2]

/-- Key characterization lemma for transposed Poisson algebras: over a field
`F` with `(2 : F) ≠ 0`, `IsTransposedPoissonAlgebra mul` holds iff `mul ≠ 0`, `¬IsLieAbelian L`,
and `mul` is commutative, associative, with every `mul z` a `2⁻¹`-derivation of `L`. -/
theorem isTransposedPoissonAlgebra_iff_forall_isDeltaDerivation (h2 : (2 : F) ≠ 0)
    {mul : L →ₗ[F] L →ₗ[F] L} :
    IsTransposedPoissonAlgebra mul ↔
      mul ≠ 0 ∧ ¬IsLieAbelian L ∧
        (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        ∀ z : L, IsDeltaDerivation ((2 : F)⁻¹) (mul z) := by
  rw [isTransposedPoissonAlgebra_iff_not_isLieAbelian,
    isTransposedPoissonMul_iff_forall_isDeltaDerivation h2]

end HalfDerivations

/-! ### 3. Vanishing of Transposed Poisson Structures Under Trivial Half-Derivations -/

section VanishingTheorem

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- Any pair `x, y : L` with `⁅x, y⁆ ≠ 0` over a field `F` is linearly independent. -/
theorem linearIndependent_pair_of_lie_ne_zero {x y : L} (hxy : ⁅x, y⁆ ≠ 0) :
    LinearIndependent F ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have ha : a = 0 := by
    have h1 : ⁅a • x + b • y, y⁆ = 0 := by rw [hab, zero_lie]
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_eq_zero] at h1
    exact h1.resolve_right hxy
  have hb : b = 0 := by
    have h2 : ⁅x, a • x + b • y⁆ = 0 := by rw [hab, lie_zero]
    rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add, smul_eq_zero] at h2
    exact h2.resolve_right hxy
  exact ⟨ha, hb⟩

/-- When `1 < Module.rank F L`, `(2 : F) ≠ 0`, and `deltaDerivationSubmodule F L 2⁻¹ ≤ span {id}`,
every transposed Poisson multiplication on `L` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_one_lt_rank_of_le (h2 : (2 : F) ≠ 0)
    (hrank : 1 < Module.rank F L)
    (hΔ : deltaDerivationSubmodule F L ((2 : F)⁻¹) ≤
      Submodule.span F {(LinearMap.id : L →ₗ[F] L)})
    {mul : L →ₗ[F] L →ₗ[F] L} (hmul : IsTransposedPoissonMul mul) : mul = 0 :=
  hmul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id h2 (ne_of_gt hrank)
    (deltaDerivationSubmodule_le_span_id_iff.mp hΔ)

/-- When `1 < Module.rank F L`, `(2 : F) ≠ 0`, and `deltaDerivationSubmodule F L 2⁻¹ = span {id}`,
every transposed Poisson multiplication on `L` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_one_lt_rank (h2 : (2 : F) ≠ 0)
    (hrank : 1 < Module.rank F L)
    (hΔ : deltaDerivationSubmodule F L ((2 : F)⁻¹) =
      Submodule.span F {(LinearMap.id : L →ₗ[F] L)})
    {mul : L →ₗ[F] L →ₗ[F] L} (hmul : IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_one_lt_rank_of_le h2 hrank hΔ.le hmul

/-- On any non-abelian Lie algebra `L` over a field `F` with `(2 : F) ≠ 0` without non-trivial
`2⁻¹`-derivations, every transposed Poisson multiplication on `L` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_not_isLieAbelian (h2 : (2 : F) ≠ 0)
    (hab : ¬IsLieAbelian L)
    (hΔ : deltaDerivationSubmodule F L ((2 : F)⁻¹) ≤
      Submodule.span F {(LinearMap.id : L →ₗ[F] L)})
    {mul : L →ₗ[F] L →ₗ[F] L} (hmul : IsTransposedPoissonMul mul) : mul = 0 :=
  hmul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id h2
    (not_isLieAbelian_iff_exists_lie_ne_zero.mp hab)
    (deltaDerivationSubmodule_le_span_id_iff.mp hΔ)

/-- A Lie algebra `L` over a field `F` with `(2 : F) ≠ 0` whose `2⁻¹`-derivations all lie in
`span {id}` admits no `IsTransposedPoissonAlgebra` structure. -/
theorem not_isTransposedPoissonAlgebra_of_deltaDerivationSubmodule_le_span_id (h2 : (2 : F) ≠ 0)
    (hΔ : deltaDerivationSubmodule F L ((2 : F)⁻¹) ≤
      Submodule.span F {(LinearMap.id : L →ₗ[F] L)})
    (mul : L →ₗ[F] L →ₗ[F] L) : ¬IsTransposedPoissonAlgebra mul :=
  LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id h2
    (deltaDerivationSubmodule_le_span_id_iff.mp hΔ) mul

end VanishingTheorem

/-! ### 4. Transport Along Lie Algebra Equivalences -/

section Transport

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- Evaluation of `LieAlgebra.conjMul` (`1`-to-`1` recall of `LieAlgebra.conjMul_apply`). -/
theorem conjMul_apply (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (x y : L₂) :
    conjMul e mul x y = e (mul (e.symm x) (e.symm y)) :=
  LieAlgebra.conjMul_apply e mul x y

/-- Equivalence of `IsTransposedPoissonMul` under `conjMul` (`1`-to-`1` recall of
`LieAlgebra.isTransposedPoissonMul_conjMul_iff`). -/
theorem isTransposedPoissonMul_conjMul_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) :
    IsTransposedPoissonMul (conjMul e mul) ↔ IsTransposedPoissonMul mul :=
  LieAlgebra.isTransposedPoissonMul_conjMul_iff e mul

/-- Equivalence of `IsPoissonMul` under `conjMul` (`1`-to-`1` recall of
`LieAlgebra.isPoissonMul_conjMul_iff`). -/
theorem isPoissonMul_conjMul_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) :
    IsPoissonMul (conjMul e mul) ↔ IsPoissonMul mul :=
  LieAlgebra.isPoissonMul_conjMul_iff e mul

/-- Existence of a `TransposedPoissonEquiv` is equivalent to conjugacy via a Lie equivalence
(`1`-to-`1` recall of `LieAlgebra.nonempty_transposedPoissonEquiv_iff_exists_conjMul`). -/
theorem nonempty_transposedPoissonEquiv_iff_exists_conjMul
    (mul₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (mul₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂) :
    Nonempty (TransposedPoissonEquiv mul₁ mul₂) ↔ ∃ e : L₁ ≃ₗ⁅R⁆ L₂, conjMul e mul₁ = mul₂ :=
  LieAlgebra.nonempty_transposedPoissonEquiv_iff_exists_conjMul mul₁ mul₂

end Transport

/-! ### 5. Extension by Zero From a Complement of `[L, L]` and Heisenberg Witness -/

section ExtensionByZero

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {V : Submodule R L} (hV : IsCompl V (LieAlgebra.derivedSeries R L 1).toSubmodule)

/-- Decomposition formula `(v₁ + d₁) · (v₂ + d₂) = v₁ * v₂` for `v₁, v₂ ∈ V` and
`d₁, d₂ ∈ [L, L]` (, `1`-to-`1` recall of
`LieAlgebra.extensionByZero_add_apply`). -/
theorem extensionByZero_add_apply (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L)
    (v₁ v₂ : V) {d₁ d₂ : L}
    (hd₁ : d₁ ∈ LieAlgebra.derivedSeries R L 1)
    (hd₂ : d₂ ∈ LieAlgebra.derivedSeries R L 1) :
    extensionByZero hV star ((v₁ : L) + d₁) ((v₂ : L) + d₂) =
      ((star v₁ v₂ : LieAlgebra.center R L) : L) :=
  LieAlgebra.extensionByZero_add_apply hV star v₁ v₂ hd₁ hd₂

/-- `extensionByZero hV star` is commutative iff `star` is symmetric on `V` (`1`-to-`1` recall of
`LieAlgebra.isCommutative_extensionByZero_iff`). -/
theorem isCommutative_extensionByZero_iff (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    (∀ x y : L, extensionByZero hV star x y = extensionByZero hV star y x) ↔
      (∀ u v : V, star u v = star v u) :=
  LieAlgebra.isCommutative_extensionByZero_iff hV star

/-- General associativity criterion for `extensionByZero hV star` (`1`-to-`1` recall of
`LieAlgebra.isAssociative_extensionByZero_iff`). -/
theorem isAssociative_extensionByZero_iff (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    (∀ x y z : L, extensionByZero hV star (extensionByZero hV star x y) z =
      extensionByZero hV star x (extensionByZero hV star y z)) ↔
      (∀ u v w : V,
        extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
          extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) :=
  LieAlgebra.isAssociative_extensionByZero_iff hV star

/-- Whenever `Z(L) ≤ [L, L]`, `extensionByZero hV star` is automatically associative (`1`-to-`1`
recall of `LieAlgebra.isAssociative_extensionByZero_of_center_le_derived`). -/
theorem isAssociative_extensionByZero_of_center_le_derived
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L)
    (hcd : (LieAlgebra.center R L).toSubmodule ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule) :
    ∀ x y z : L, extensionByZero hV star (extensionByZero hV star x y) z =
      extensionByZero hV star x (extensionByZero hV star y z) :=
  LieAlgebra.isAssociative_extensionByZero_of_center_le_derived hV star hcd

/-- Symmetric `star` with associative `extensionByZero` yields a transposed Poisson product
(`1`-to-`1` recall of `LieAlgebra.isTransposedPoissonMul_extensionByZero`). -/
theorem isTransposedPoissonMul_extensionByZero
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L)
    (hcomm : ∀ u v : V, star u v = star v u)
    (hassoc : ∀ u v w : V,
      extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
        extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) :
    IsTransposedPoissonMul (extensionByZero hV star) :=
  LieAlgebra.isTransposedPoissonMul_extensionByZero hV star hcomm hassoc

/-- Symmetric `star` with associative `extensionByZero` yields a usual Poisson product
(`1`-to-`1` recall of `LieAlgebra.isPoissonMul_extensionByZero`). -/
theorem isPoissonMul_extensionByZero
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L)
    (hcomm : ∀ u v : V, star u v = star v u)
    (hassoc : ∀ u v w : V,
      extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
        extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) :
    IsPoissonMul (extensionByZero hV star) :=
  LieAlgebra.isPoissonMul_extensionByZero hV star hcomm hassoc

/-- Any central-valued bilinear map `mul` on `L` vanishing on `[L, L]` equals the extension by
zero of `restrictToCenter V mul hmul_center` (`1`-to-`1` recall of
`LieAlgebra.eq_extensionByZero_of_mem_center_of_derived_zero`). -/
theorem eq_extensionByZero_of_mem_center_of_derived_zero
    (mul : L →ₗ[R] L →ₗ[R] L)
    (hmul_center : ∀ x y : L, mul x y ∈ LieAlgebra.center R L)
    (hmul_derived : ∀ x d : L, d ∈ LieAlgebra.derivedSeries R L 1 →
      mul x d = 0 ∧ mul d x = 0) :
    mul = extensionByZero hV (restrictToCenter V mul hmul_center) :=
  LieAlgebra.eq_extensionByZero_of_mem_center_of_derived_zero hV mul hmul_center hmul_derived

/-- Concrete non-vacuity check: `LieAlgebra.heisenbergExtMul` defines a nontrivial transposed
Poisson algebra structure on `TauCeti.heisenberg ℚ` (`1`-to-`1` recall of
`LieAlgebra.isTransposedPoissonAlgebra_heisenbergExtMul`). -/
theorem isTransposedPoissonAlgebra_heisenbergExtMul :
    IsTransposedPoissonAlgebra heisenbergExtMul :=
  LieAlgebra.isTransposedPoissonAlgebra_heisenbergExtMul

/-- Concrete non-vacuity check: `LieAlgebra.heisenbergExtMul` also defines a usual Poisson
multiplication on `TauCeti.heisenberg ℚ` (`1`-to-`1` recall of
`LieAlgebra.isPoissonMul_heisenbergExtMul`). -/
theorem isPoissonMul_heisenbergExtMul :
    IsPoissonMul heisenbergExtMul :=
  LieAlgebra.isPoissonMul_heisenbergExtMul

end ExtensionByZero

end Prelim

end Papers.arxiv_2302_00403
