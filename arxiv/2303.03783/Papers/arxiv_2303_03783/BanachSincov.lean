module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Aleksandra Świątczak,
   "Delta-Sincov mappings in Banach algebras", arXiv:2303.03783 (v1),
   https://arxiv.org/abs/2303.03783v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2303_03783.ScalarSincov

import TauCeti.Analysis.Normed.Algebra.Character.Basic

/-!
# Delta-Sincov Operators in Commutative Banach Algebras

This module formalizes the Banach-algebraic theory of the multiplicative Sincov equation and the
delta-Sincov functional inequality under standard Lean axioms.

For a complex normed algebra `A`, every complex character `m : WeakDual.characterSpace ℂ A` is
automatically contractive (`‖m a‖ ≤ ‖a‖`). When `A` is a commutative complex Banach algebra, the
Jacobson radical `Ring.jacobson A` coincides with the kernel of the Gelfand transform
`WeakDual.gelfandTransform ℂ A` (`TauCeti.ker_gelfandTransform`); in particular, `A` is semisimple
(`Ring.jacobson A = ⊥`) if and only if its Gelfand transform is injective, which holds
automatically for every commutative unital `C*`-algebra by the Gelfand-Naimark isometry.

Using these bridges, solutions of the Sincov equation `T f h = T f g * T g h` in commutative rings
propagate zero divisors from a single pair `(f₀, g₀)` to all pairs `(f, g)`, and Gelfand transforms
of Sincov solutions in commutative complex Banach algebras decompose into ratios `φ m f / φ m g`
on a subset `M₁` of the character space and `0` outside `M₁`. Conversely, when `A` is semisimple,
this Gelfand ratio representation characterizes solutions of the Sincov equation, and every
delta-Sincov pair `(T, F)` satisfying characterwise unboundedness of `k ↦ m (T g k) / F f k` is
forced to solve the exact Sincov equation.

We also formalize the `2 × 2` upper-triangular matrix example showing that semisimplicity cannot be
omitted from the converse Gelfand characterization, together with both the non-commutativity witness
for the full upper-triangular subalgebra and the sharp commutative upper-triangular repair with
equal diagonal entries, as well as an infinite-dimensional non-constant witness on
`C(unitInterval, ℂ)`.

## Main declarations

* `Papers.arxiv_2303_03783.norm_character_apply_le`: contractivity `‖m a‖ ≤ ‖a‖` of every
  character `m : WeakDual.characterSpace ℂ A` on a normed `ℂ`-algebra `A`.
* `Papers.arxiv_2303_03783.mem_jacobson_iff_forall_character_eq_zero`,
  `Papers.arxiv_2303_03783.jacobson_eq_bot_iff_injective_gelfandTransform`, and
  `Papers.arxiv_2303_03783.jacobson_eq_bot_of_commCStarAlgebra`: character-vanishing and
  Gelfand-injectivity characterizations of `Ring.jacobson A` (reusing
  `TauCeti.ker_gelfandTransform`), and automatic semisimplicity of commutative unital
  `C*`-algebras.
* `Papers.arxiv_2303_03783.IsSincov.notMem_nonZeroDivisors_forall_of_exists` and
  `Papers.arxiv_2303_03783.IsSincov.isProperZeroDivisor_forall_of_exists`: propagation of
  zero-divisor values of a Sincov mapping from a single pair to all pairs in a commutative
  semiring (both for `∉ nonZeroDivisors A` and for nonzero proper zero divisors).
* `Papers.arxiv_2303_03783.IsSincov.exists_gelfand_ratio_repr` and
  `Papers.arxiv_2303_03783.isSincov_of_gelfand_ratio_repr`: Gelfand ratio representation of
  Banach-algebraic Sincov mappings and its semisimple converse.
* `Papers.arxiv_2303_03783.upperTriSubalgebra`, `Papers.arxiv_2303_03783.upperTriChar₁`,
  `Papers.arxiv_2303_03783.upperTriChar₂`, `Papers.arxiv_2303_03783.upperTriMap`,
  `Papers.arxiv_2303_03783.not_mul_comm_upperTriSubalgebra`,
  `Papers.arxiv_2303_03783.commUpperTriSubalgebra`, and
  `Papers.arxiv_2303_03783.commUpperTriMap`: the `2 × 2` upper-triangular matrix counterexample
  to dropping `Ring.jacobson A = ⊥` and its commutative repair.
* `Papers.arxiv_2303_03783.isSincov_of_isDeltaSincov_semisimple` and
  `Papers.arxiv_2303_03783.isSincov_of_isDeltaSincov_semisimple_unbounded`: hyperstability of
  delta-Sincov mappings in semisimple commutative complex Banach algebras under characterwise
  unbounded ratios, accompanied by the infinite-dimensional witness
  `Papers.arxiv_2303_03783.semisimple_banach_deltaSincov_witness` on `C(unitInterval, ℂ)`.

## Source correspondence

All declarations correspond to Section 3 (first half, lines 268–361) of Włodzimierz Fechner and
Aleksandra Świątczak, *Delta-Sincov mappings in Banach algebras*, `arXiv:2303.03783v1`:

* Section 3 introductory Gelfand/Jacobson preliminaries (lines 270–276) —
  `norm_character_apply_le`, `TauCeti.ker_gelfandTransform`,
  `mem_jacobson_iff_forall_character_eq_zero`, `jacobson_eq_bot_iff_injective_gelfandTransform`,
  `jacobson_eq_bot_of_commCStarAlgebra`.
* Equation `\eqref{T}` — `IsSincov` (imported from `ScalarSincov`).
* Section 3, Proposition  (a) — `IsSincov.eq_zero_of_exists_eq_zero`
  (in `ScalarSincov`).
* Section 3, Proposition  (b) — `IsSincov.notMem_nonZeroDivisors_forall_of_exists`,
  `IsSincov.isProperZeroDivisor_forall_of_exists`.
* Section 3, Proposition  and equation `\eqref{m}` —
  `IsSincov.exists_gelfand_ratio_repr`, `isSincov_of_gelfand_ratio_repr`.
* Section 3, Example 1 (lines 328–332) — `upperTriSubalgebra`,
  `characterSpace_upperTriSubalgebra_eq`, `mem_jacobson_upperTriSubalgebra_iff`, `upperTriMap`,
  `not_isSincov_upperTriMap`, and commutative repair `commUpperTriSubalgebra`, `commUpperTriMap`,
  `commUpperTriMap_gelfand_ratio_and_not_isSincov`.
* Equations `\eqref{main_T}` and `\eqref{sup}`, Section 3, Theorem  —
  `isSincov_of_isDeltaSincov_semisimple`, `isSincov_of_isDeltaSincov_semisimple_unbounded`,
  `semisimple_banach_deltaSincov_witness`.

## Formalization Notes

In Section 3 of `arXiv:2303.03783v1`, line 270 adopts the standing assumption that `𝒜` is a
complex commutative Banach algebra, and Example 1 (lines 328–332) illustrates that semisimplicity
cannot be omitted in the converse direction of Proposition  using the algebra `𝒜` of
all `2 × 2` complex upper-triangular matrices `[[x, y], [0, z]]` (`x, y, z ∈ ℂ`). That full
upper-triangular subalgebra is non-commutative (`not_mul_comm_upperTriSubalgebra`), whereas the
mapping `T(f, g) = [[1, f], [0, 1]]` takes values in the commutative closed subalgebra
`commUpperTriSubalgebra` of matrices `[[x, y], [0, x]]` (`x, y ∈ ℂ`) with equal diagonal entries.
Restricting to `commUpperTriSubalgebra` preserves non-semisimplicity
(`jacobson_commUpperTriSubalgebra_ne_bot`) and the Gelfand ratio representation with `φ = 1` while
satisfying all commutative Banach-algebra hypotheses of Proposition
(`commUpperTriMap_gelfand_ratio_and_not_isSincov`).
-/

public section

namespace Papers.arxiv_2303_03783

/-! ### Character contractivity and Jacobson-Gelfand radical bridge -/

/-- Every complex character on a normed `ℂ`-algebra is automatically contractive:
`‖m a‖ ≤ ‖a‖` for all `a : A` (without requiring completeness or `‖1‖ = 1`). -/
theorem norm_character_apply_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (m : WeakDual.characterSpace ℂ A) (a : A) :
    ‖m a‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hma_pos : 0 < ‖m a‖ := (norm_nonneg a).trans_lt hlt
  have hma_ne : m a ≠ 0 := norm_ne_zero_iff.mp hma_pos.ne'
  let b : A := (m a)⁻¹ • a
  have hmb : m b = 1 := by
    dsimp [b]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hma_ne]
  have hmb_pow : ∀ n : ℕ, m (b ^ (n + 1)) = 1 := by
    intro n
    induction n with
    | zero => simpa using hmb
    | succ n ih => rw [pow_succ, map_mul, ih, hmb, one_mul]
  have hb_lt_one : ‖b‖ < 1 := by
    calc
      ‖b‖ ≤ ‖(m a)⁻¹‖ * ‖a‖ := norm_smul_le (m a)⁻¹ a
      _ = ‖a‖ / ‖m a‖ := by rw [norm_inv, inv_mul_eq_div]
      _ < 1 := (div_lt_one hma_pos).mpr hlt
  have hbound : ∀ n : ℕ, (1 : ℝ) ≤ ‖WeakDual.CharacterSpace.toCLM m‖ * ‖b‖ ^ (n + 1) := by
    intro n
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖m (b ^ (n + 1))‖ := by rw [hmb_pow n]
      _ = ‖WeakDual.CharacterSpace.toCLM m (b ^ (n + 1))‖ := rfl
      _ ≤ ‖WeakDual.CharacterSpace.toCLM m‖ * ‖b ^ (n + 1)‖ :=
        (WeakDual.CharacterSpace.toCLM m).le_opNorm _
      _ ≤ ‖WeakDual.CharacterSpace.toCLM m‖ * ‖b‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' b (Nat.succ_pos n)) (norm_nonneg _)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖WeakDual.CharacterSpace.toCLM m‖ * ‖b‖ ^ (n + 1))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg b) hb_lt_one).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul ‖WeakDual.CharacterSpace.toCLM m‖
  have hle : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  linarith

/-- An element of a commutative complex Banach algebra belongs to the Jacobson radical if and only
if every complex character vanishes on it. -/
theorem mem_jacobson_iff_forall_character_eq_zero {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} :
    a ∈ Ring.jacobson A ↔ ∀ m : WeakDual.characterSpace ℂ A, m a = 0 := by
  rw [← TauCeti.ker_gelfandTransform, RingHom.mem_ker, DFunLike.ext_iff]
  rfl

/-- A commutative complex Banach algebra is semisimple (`Ring.jacobson A = ⊥`) if and only if its
Gelfand transform is injective. -/
theorem jacobson_eq_bot_iff_injective_gelfandTransform (A : Type*) [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] :
    Ring.jacobson A = ⊥ ↔ Function.Injective (WeakDual.gelfandTransform ℂ A) := by
  rw [← TauCeti.ker_gelfandTransform, ← RingHom.injective_iff_ker_eq_bot]

/-- Every commutative unital `C*`-algebra over `ℂ` is semisimple: `Ring.jacobson A = ⊥`. -/
theorem jacobson_eq_bot_of_commCStarAlgebra (A : Type*) [CommCStarAlgebra A] :
    Ring.jacobson A = ⊥ :=
  (jacobson_eq_bot_iff_injective_gelfandTransform A).mpr (gelfandTransform_isometry A).injective

/-! ### Solutions of the Sincov equation and zero divisors -/

/-- If a solution `T : X → X → A` of the multiplicative Sincov equation in a commutative semiring
takes a value outside `nonZeroDivisors A` at some pair `(f₀, g₀)`, then `T f g ∉ nonZeroDivisors A`
for all `f, g : X`. -/
theorem IsSincov.notMem_nonZeroDivisors_forall_of_exists {X A : Type*} [CommSemiring A]
    {T : X → X → A} (hT : IsSincov T)
    (hzd : ∃ f₀ g₀ : X, T f₀ g₀ ∉ nonZeroDivisors A) (f g : X) :
    T f g ∉ nonZeroDivisors A := by
  rcases hzd with ⟨f₀, g₀, hf₀g₀⟩
  rw [notMem_nonZeroDivisors_iff] at hf₀g₀ ⊢
  have hex : ∃ b : A, T f₀ g₀ * b = 0 ∧ b ≠ 0 := by
    rcases hf₀g₀ with ⟨b, hb, hbne⟩ | ⟨b, hb, hbne⟩
    · exact ⟨b, hb, hbne⟩
    · exact ⟨b, by rw [mul_comm, hb], hbne⟩
  rcases hex with ⟨b, hb, hbne⟩
  refine Or.inl ⟨b, ?_, hbne⟩
  calc
    T f g * b = T f f₀ * (T f₀ g₀ * T g₀ g) * b := by
      rw [hT.eq_mul f f₀ g, hT.eq_mul f₀ g₀ g]
    _ = T f₀ g₀ * b * (T f f₀ * T g₀ g) := by ring
    _ = 0 := by rw [hb, zero_mul]

/-- If a solution `T : X → X → A` of the multiplicative Sincov equation in a commutative semiring
takes a nonzero proper zero-divisor value at some pair `(f₀, g₀)`, then `T f g` is a nonzero proper
zero divisor for every `f, g : X`. -/
theorem IsSincov.isProperZeroDivisor_forall_of_exists {X A : Type*} [CommSemiring A]
    {T : X → X → A} (hT : IsSincov T)
    (hzd : ∃ f₀ g₀ : X, T f₀ g₀ ≠ 0 ∧ ∃ b : A, b ≠ 0 ∧ T f₀ g₀ * b = 0) (f g : X) :
    T f g ≠ 0 ∧ ∃ b : A, b ≠ 0 ∧ T f g * b = 0 := by
  rcases hzd with ⟨f₀, g₀, hne₀, b, hbne, hb⟩
  refine ⟨fun hfg ↦ hne₀ (hT.eq_zero_of_exists_eq_zero ⟨f, g, hfg⟩ f₀ g₀), b, hbne, ?_⟩
  calc
    T f g * b = T f f₀ * (T f₀ g₀ * T g₀ g) * b := by
      rw [hT.eq_mul f f₀ g, hT.eq_mul f₀ g₀ g]
    _ = T f₀ g₀ * b * (T f f₀ * T g₀ g) := by ring
    _ = 0 := by rw [hb, zero_mul]

/-! ### Gelfand ratio representation of Banach-algebraic Sincov mappings -/

/-- For any solution `T : X → X → A` of the multiplicative Sincov equation in a commutative normed
`ℂ`-algebra `A`, there exist a subset `M₁` of the character space and a nowhere-vanishing map
`φ : WeakDual.characterSpace ℂ A → X → ℂ` such that the Gelfand transform of `T f g` vanishes
outside `M₁` and equals `φ m f / φ m g` on `M₁`. -/
theorem IsSincov.exists_gelfand_ratio_repr {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {T : X → X → A} (hT : IsSincov T) :
    ∃ (M₁ : Set (WeakDual.characterSpace ℂ A)) (φ : WeakDual.characterSpace ℂ A → X → ℂ),
      (∀ m f, φ m f ≠ 0) ∧
      (∀ m ∉ M₁, ∀ f g, WeakDual.gelfandTransform ℂ A (T f g) m = 0) ∧
      (∀ m ∈ M₁, ∀ f g, WeakDual.gelfandTransform ℂ A (T f g) m = φ m f / φ m g) := by
  classical
  let M₁ : Set (WeakDual.characterSpace ℂ A) := {m | ∃ f₀ g₀ : X, m (T f₀ g₀) ≠ 0}
  have hex : ∀ m : M₁, ∃ ψ : X → ℂ, (∀ f : X, ψ f ≠ 0) ∧
      ∀ f g : X, m.1 (T f g) = ψ f / ψ g :=
    fun m ↦ (hT.comp_hom m.1).exists_ratio_repr m.2
  let φ : WeakDual.characterSpace ℂ A → X → ℂ := fun m ↦
    if hm : m ∈ M₁ then Classical.choose (hex ⟨m, hm⟩) else fun _ ↦ 1
  refine ⟨M₁, φ, ?_, ?_, ?_⟩
  · intro m f
    dsimp only [φ]
    split_ifs with hm
    · exact (Classical.choose_spec (hex ⟨m, hm⟩)).1 f
    · exact one_ne_zero
  · intro m hm f g
    change m (T f g) = 0
    by_contra hne
    exact hm ⟨f, g, hne⟩
  · intro m hm f g
    have hφm : φ m = Classical.choose (hex ⟨m, hm⟩) := dite_eq_left_of_eq_true (eq_true hm)
    change m (T f g) = φ m f / φ m g
    rw [hφm]
    exact (Classical.choose_spec (hex ⟨m, hm⟩)).2 f g

/-- Converse Gelfand ratio characterization: in a semisimple commutative complex Banach algebra `A`
(`Ring.jacobson A = ⊥`), if `T : X → X → A` has Gelfand transform equal to `0` outside `M₁` and to
`φ m f / φ m g` on `M₁` for some nowhere-vanishing `φ`, then `T` solves the multiplicative Sincov
equation. -/
theorem isSincov_of_gelfand_ratio_repr {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (hA : Ring.jacobson A = ⊥) {T : X → X → A}
    (M₁ : Set (WeakDual.characterSpace ℂ A)) (φ : WeakDual.characterSpace ℂ A → X → ℂ)
    (hφ : ∀ m f, φ m f ≠ 0)
    (hzero : ∀ m ∉ M₁, ∀ f g, WeakDual.gelfandTransform ℂ A (T f g) m = 0)
    (hratio : ∀ m ∈ M₁, ∀ f g, WeakDual.gelfandTransform ℂ A (T f g) m = φ m f / φ m g) :
    IsSincov T := by
  rw [isSincov_iff]
  intro f g h
  rw [← sub_eq_zero]
  have hmem : T f h - T f g * T g h ∈ Ring.jacobson A := by
    rw [mem_jacobson_iff_forall_character_eq_zero]
    intro m
    rw [map_sub, map_mul]
    by_cases hm : m ∈ M₁
    · have hfh : m (T f h) = φ m f / φ m h := hratio m hm f h
      have hfg : m (T f g) = φ m f / φ m g := hratio m hm f g
      have hgh : m (T g h) = φ m g / φ m h := hratio m hm g h
      rw [hfh, hfg, hgh, div_mul_div_cancel₀ (hφ m g), sub_self]
    · have hfh : m (T f h) = 0 := hzero m hm f h
      have hfg : m (T f g) = 0 := hzero m hm f g
      rw [hfh, hfg, zero_mul, sub_zero]
  rwa [hA, Ideal.mem_bot] at hmem

/-! ### Upper-triangular `2 × 2` matrix example and commutative repair -/

section UpperTriangularExample

open scoped Matrix.Norms.Operator

/-- The `ℂ`-subalgebra of `2 × 2` complex upper-triangular matrices `{M | M 1 0 = 0}`. -/
def upperTriSubalgebra : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, zero_mul, zero_add]
    have hB' : B 1 0 = 0 := hB
    rw [hB', mul_zero]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp
  add_mem' {A B} hA hB := by
    change (A + B) 1 0 = 0
    have hA' : A 1 0 = 0 := hA
    have hB' : B 1 0 = 0 := hB
    simp [hA', hB']
  zero_mem' := rfl
  algebraMap_mem' c := by
    change algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c 1 0 = 0
    simp [Algebra.algebraMap_eq_smul_one]

/-- Membership in `upperTriSubalgebra` means vanishing of the `(1, 0)` entry. -/
@[simp, grind =]
lemma mem_upperTriSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ upperTriSubalgebra ↔ M 1 0 = 0 := by
  rfl

private lemma continuous_matrix_entry (i j : Fin 2) :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) := by
  let proj : Matrix (Fin 2) (Fin 2) ℂ →+ ℂ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine AddMonoidHomClass.continuous_of_bound proj 1 (fun M ↦ ?_)
  change ‖M i j‖ ≤ 1 * ‖M‖
  rw [one_mul]
  exact Matrix.norm_apply_le_linfty_opNorm M i j

/-- The upper-triangular `2 × 2` matrix subalgebra is closed in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isClosed_upperTriSubalgebra :
    IsClosed (upperTriSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
  isClosed_eq (continuous_matrix_entry 1 0) continuous_const

/-- Completeness of `upperTriSubalgebra` as a closed subalgebra of `Matrix (Fin 2) (Fin 2) ℂ`. -/
instance instCompleteSpaceUpperTriSubalgebra : CompleteSpace upperTriSubalgebra :=
  isClosed_upperTriSubalgebra.completeSpace_coe

/-- The full `2 × 2` upper-triangular subalgebra is non-commutative: the elementary matrices
`E₀₀` and `E₀₁` satisfy `E₀₀ * E₀₁ ≠ E₀₁ * E₀₀`. -/
theorem not_mul_comm_upperTriSubalgebra :
    ∃ a b : upperTriSubalgebra, a * b ≠ b * a := by
  let e00 : upperTriSubalgebra := ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩
  let e01 : upperTriSubalgebra := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
  refine ⟨e00, e01, fun h ↦ ?_⟩
  have hentry : (e00 * e01).1 0 1 = (e01 * e00).1 0 1 := by rw [h]
  change (e00.1 * e01.1) 0 1 = (e01.1 * e00.1) 0 1 at hentry
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hentry
  norm_num [e00, e01] at hentry

private lemma continuous_upperTri_entry (i j : Fin 2) :
    Continuous (fun M : upperTriSubalgebra ↦ M.1 i j) :=
  (continuous_matrix_entry i j).comp continuous_subtype_val

/-- The first complex character on `upperTriSubalgebra`, reading the `(0, 0)` diagonal entry. -/
noncomputable def upperTriChar₁ : WeakDual.characterSpace ℂ upperTriSubalgebra :=
  ⟨WeakDual.toStrongDual.symm
    { toFun := fun M ↦ M.1 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_upperTri_entry 0 0 }, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, ?_⟩
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
      simp
    · intro A B
      change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, B.2, mul_zero, add_zero]⟩

/-- Evaluation rule for `upperTriChar₁`. -/
@[simp, grind =]
lemma upperTriChar₁_apply (M : upperTriSubalgebra) : upperTriChar₁ M = M.1 0 0 := by
  rfl

/-- The second complex character on `upperTriSubalgebra`, reading the `(1, 1)` diagonal entry. -/
noncomputable def upperTriChar₂ : WeakDual.characterSpace ℂ upperTriSubalgebra :=
  ⟨WeakDual.toStrongDual.symm
    { toFun := fun M ↦ M.1 1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_upperTri_entry 1 1 }, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, ?_⟩
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1
      simp
    · intro A B
      change (A.1 * B.1) 1 1 = A.1 1 1 * B.1 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, A.2, zero_mul, zero_add]⟩

/-- Evaluation rule for `upperTriChar₂`. -/
@[simp, grind =]
lemma upperTriChar₂_apply (M : upperTriSubalgebra) : upperTriChar₂ M = M.1 1 1 := by
  rfl

/-- The two diagonal characters on `upperTriSubalgebra` are distinct. -/
theorem upperTriChar₁_ne_upperTriChar₂ : upperTriChar₁ ≠ upperTriChar₂ := by
  intro h
  have hentry := DFunLike.congr_fun h ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩
  norm_num at hentry

private lemma upperTri_decomp (M : upperTriSubalgebra) :
    M = M.1 0 0 • ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩ +
        M.1 0 1 • ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩ +
        M.1 1 1 • ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · have h10 : M.1 1 0 = 0 := M.2
    simp [h10]
  · simp

/-- There are precisely two complex characters on `upperTriSubalgebra`: `upperTriChar₁` and
`upperTriChar₂`. -/
theorem characterSpace_upperTriSubalgebra_eq :
    (Set.univ : Set (WeakDual.characterSpace ℂ upperTriSubalgebra)) =
      {upperTriChar₁, upperTriChar₂} := by
  ext φ
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  let e00 : upperTriSubalgebra := ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩
  let e01 : upperTriSubalgebra := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
  let e11 : upperTriSubalgebra := ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩
  have he01_sq : e01 * e01 = 0 := by
    ext i j
    change (e01.1 * e01.1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e01]
  have hφ01 : φ e01 = 0 := by
    have hsq : φ e01 * φ e01 = 0 := by rw [← map_mul, he01_sq, map_zero]
    exact mul_self_eq_zero.mp hsq
  have he00_orth : e00 * e11 = 0 := by
    ext i j
    change (e00.1 * e11.1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e00, e11]
  have hsum : e00 + e11 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e11]
  have hprod : φ e00 * φ e11 = 0 := by rw [← map_mul, he00_orth, map_zero]
  have hadd : φ e00 + φ e11 = 1 := by rw [← map_add, hsum, map_one]
  rcases mul_eq_zero.mp hprod with h0 | h1
  · right
    ext M
    rw [upperTriChar₂_apply]
    conv_lhs => rw [upperTri_decomp M]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    have h11 : φ e11 = 1 := by linear_combination hadd - h0
    have h0' : φ ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩ = 0 := h0
    have h01' : φ ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩ = 0 := hφ01
    have h11' : φ ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩ = 1 := h11
    rw [h0', h01', h11']
    simp
  · left
    ext M
    rw [upperTriChar₁_apply]
    conv_lhs => rw [upperTri_decomp M]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    have h00 : φ e00 = 1 := by linear_combination hadd - h1
    have h00' : φ ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩ = 1 := h00
    have h01' : φ ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩ = 0 := hφ01
    have h11' : φ ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩ = 0 := h1
    rw [h00', h01', h11']
    simp

/-- The Jacobson radical of `upperTriSubalgebra` consists precisely of the strictly
upper-triangular matrices (those with vanishing diagonal entries). -/
theorem mem_jacobson_upperTriSubalgebra_iff (M : upperTriSubalgebra) :
    M ∈ Ring.jacobson upperTriSubalgebra ↔ M.1 0 0 = 0 ∧ M.1 1 1 = 0 := by
  constructor
  · intro hM
    have h1 : M ∈ RingHom.ker upperTriChar₁ := Ring.jacobson_le_of_isMaximal _ hM
    have h2 : M ∈ RingHom.ker upperTriChar₂ := Ring.jacobson_le_of_isMaximal _ hM
    exact ⟨h1, h2⟩
  · rintro ⟨h00, h11⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro Y
    have hsq : (Y * M) * (Y * M) = 0 := by
      have hYM00 : (Y * M).1 0 0 = 0 := by
        change (Y.1 * M.1) 0 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, h00, M.2, mul_zero, mul_zero, add_zero]
      have hYM10 : (Y * M).1 1 0 = 0 := (Y * M).2
      have hYM11 : (Y * M).1 1 1 = 0 := by
        change (Y.1 * M.1) 1 1 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, Y.2, h11, zero_mul, mul_zero, add_zero]
      ext i j
      change ((Y * M).1 * (Y * M).1) i j = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hYM00, hYM10, hYM11]
    refine ⟨1 - Y * M, ?_⟩
    rw [Ideal.mem_bot]
    calc
      (1 - Y * M) * Y * M + (1 - Y * M) - 1
          = ((1 - Y * M) * (Y * M) + (1 - Y * M)) - 1 := by rw [mul_assoc]
      _ = (Y * M - (Y * M) * (Y * M) + (1 - Y * M)) - 1 := by rw [sub_mul, one_mul]
      _ = (Y * M + (1 - Y * M)) - 1 := by rw [hsq, sub_zero]
      _ = 0 := by abel

/-- The two-variable upper-triangular matrix mapping `T(f, g) = [[1, f], [0, 1]]` on `(0, ∞)`
valued in `upperTriSubalgebra`. -/
def upperTriMap (f : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) → upperTriSubalgebra :=
  fun _ ↦ ⟨Matrix.of ![![1, (f.1 : ℂ)], ![0, 1]], rfl⟩

/-- Entrywise evaluation of `upperTriMap`. -/
@[simp, grind =]
lemma upperTriMap_val (f g : Set.Ioi (0 : ℝ)) :
    (upperTriMap f g).1 = Matrix.of ![![1, (f.1 : ℂ)], ![0, 1]] := by
  rfl

/-- Every character on `upperTriSubalgebra` evaluates `upperTriMap f g` to `1 = 1 / 1`. -/
theorem upperTriMap_character_apply (m : WeakDual.characterSpace ℂ upperTriSubalgebra)
    (f g : Set.Ioi (0 : ℝ)) :
    m (upperTriMap f g) = (1 : ℂ) / 1 := by
  have hm : m ∈ (Set.univ : Set (WeakDual.characterSpace ℂ upperTriSubalgebra)) := Set.mem_univ m
  rw [characterSpace_upperTriSubalgebra_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl <;> simp

/-- Despite satisfying the Gelfand ratio formula with `φ = 1` on all characters, `upperTriMap`
does not satisfy the multiplicative Sincov equation. -/
theorem not_isSincov_upperTriMap : ¬ IsSincov upperTriMap := by
  rw [isSincov_iff]
  push Not
  let x1 : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  refine ⟨x1, x1, x1, fun h ↦ ?_⟩
  have hentry : (upperTriMap x1 x1).1 0 1 = (upperTriMap x1 x1 * upperTriMap x1 x1).1 0 1 := by
    rw [← h]
  change (upperTriMap x1 x1).1 0 1 = ((upperTriMap x1 x1).1 * (upperTriMap x1 x1).1) 0 1 at hentry
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hentry
  norm_num [upperTriMap, x1] at hentry

/-- The commutative `ℂ`-subalgebra of `2 × 2` complex upper-triangular matrices with equal diagonal
entries: `{M | M 1 0 = 0 ∧ M 0 0 = M 1 1}`. -/
def commUpperTriSubalgebra : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0 ∧ M 0 0 = M 1 1}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA10, hAdiag⟩
    rcases hB with ⟨hB10, hBdiag⟩
    refine ⟨?_, ?_⟩
    · change (A * B) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, zero_mul, mul_zero, add_zero]
    · change (A * B) 0 0 = (A * B) 1 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hB10, hA10, hAdiag, hBdiag]
      ring
  one_mem' := by
    refine ⟨?_, ?_⟩
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
      simp
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      simp
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA10, hAdiag⟩
    rcases hB with ⟨hB10, hBdiag⟩
    refine ⟨?_, ?_⟩
    · change (A + B) 1 0 = 0
      simp [hA10, hB10]
    · change (A + B) 0 0 = (A + B) 1 1
      simp [hAdiag, hBdiag]
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' c := by
    refine ⟨?_, ?_⟩
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]

/-- Membership in `commUpperTriSubalgebra` means `M 1 0 = 0` and `M 0 0 = M 1 1`. -/
@[simp, grind =]
lemma mem_commUpperTriSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ commUpperTriSubalgebra ↔ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  rfl

/-- Normed commutative ring structure on `commUpperTriSubalgebra`, inherited from the `L∞` operator
norm on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable instance instNormedCommRingCommUpperTriSubalgebra :
    NormedCommRing commUpperTriSubalgebra :=
  { Subalgebra.normedRing commUpperTriSubalgebra with
    mul_comm := by
      rintro ⟨A, hA10, hAdiag⟩ ⟨B, hB10, hBdiag⟩
      ext i j
      change (A * B) i j = (B * A) i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hA10, hB10, hAdiag, hBdiag] <;> ring }

/-- `commUpperTriSubalgebra` is a closed subspace of `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isClosed_commUpperTriSubalgebra :
    IsClosed (commUpperTriSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
  (isClosed_eq (continuous_matrix_entry 1 0) continuous_const).inter
    (isClosed_eq (continuous_matrix_entry 0 0) (continuous_matrix_entry 1 1))

/-- Completeness of `commUpperTriSubalgebra` as a closed subalgebra of `Matrix (Fin 2) (Fin 2) ℂ`.
-/
instance instCompleteSpaceCommUpperTriSubalgebra : CompleteSpace commUpperTriSubalgebra :=
  isClosed_commUpperTriSubalgebra.completeSpace_coe

/-- The commutative Banach algebra `commUpperTriSubalgebra` is not semisimple: the nonzero nilpotent
matrix `[[0, 1], [0, 0]]` belongs to its Jacobson radical. -/
theorem jacobson_commUpperTriSubalgebra_ne_bot :
    Ring.jacobson commUpperTriSubalgebra ≠ ⊥ := by
  let nilp : commUpperTriSubalgebra := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl, rfl⟩
  have hnilp_ne : nilp ≠ 0 := by
    intro h
    have hentry : nilp.1 0 1 = (0 : commUpperTriSubalgebra).1 0 1 := by rw [h]
    norm_num [nilp] at hentry
  have hnilp_sq : nilp * nilp = 0 := by
    ext i j
    change (nilp.1 * nilp.1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [nilp]
  have hmem : nilp ∈ Ring.jacobson commUpperTriSubalgebra := by
    rw [mem_jacobson_iff_forall_character_eq_zero]
    intro m
    have hsq : m nilp * m nilp = 0 := by rw [← map_mul, hnilp_sq, map_zero]
    exact mul_self_eq_zero.mp hsq
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem
  exact hnilp_ne hmem

/-- Every character on `commUpperTriSubalgebra` evaluates a matrix to its common diagonal entry. -/
theorem commUpperTriSubalgebra_character_apply
    (m : WeakDual.characterSpace ℂ commUpperTriSubalgebra) (M : commUpperTriSubalgebra) :
    m M = M.1 0 0 := by
  let nilp : commUpperTriSubalgebra := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl, rfl⟩
  have hnilp_sq : nilp * nilp = 0 := by
    ext i j
    change (nilp.1 * nilp.1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [nilp]
  have hmnilp : m nilp = 0 := by
    have hsq : m nilp * m nilp = 0 := by rw [← map_mul, hnilp_sq, map_zero]
    exact mul_self_eq_zero.mp hsq
  have hdecomp : M = algebraMap ℂ commUpperTriSubalgebra (M.1 0 0) + M.1 0 1 • nilp := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Algebra.algebraMap_eq_smul_one, nilp]
    · simp [Algebra.algebraMap_eq_smul_one, nilp]
    · simpa [Algebra.algebraMap_eq_smul_one, nilp] using M.2.1
    · simpa [Algebra.algebraMap_eq_smul_one, nilp] using M.2.2.symm
  conv_lhs => rw [hdecomp]
  rw [map_add, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_smul, hmnilp,
    smul_zero, add_zero]

/-- The two-variable upper-triangular matrix mapping `T(f, g) = [[1, f], [0, 1]]` on `(0, ∞)`
valued in the commutative complex Banach algebra `commUpperTriSubalgebra`. -/
def commUpperTriMap (f : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) → commUpperTriSubalgebra :=
  fun _ ↦ ⟨Matrix.of ![![1, (f.1 : ℂ)], ![0, 1]], rfl, rfl⟩

/-- Entrywise evaluation of `commUpperTriMap`. -/
@[simp, grind =]
lemma commUpperTriMap_val (f g : Set.Ioi (0 : ℝ)) :
    (commUpperTriMap f g).1 = Matrix.of ![![1, (f.1 : ℂ)], ![0, 1]] := by
  rfl

/-- Sharpness of `Ring.jacobson A = ⊥` in `isSincov_of_gelfand_ratio_repr` for commutative complex
Banach algebras: `commUpperTriSubalgebra` is a commutative Banach algebra with
`Ring.jacobson commUpperTriSubalgebra ≠ ⊥`, and `commUpperTriMap` satisfies the Gelfand ratio
representation on `Set.univ` with `φ = fun _ _ ↦ 1` while failing to satisfy `IsSincov`. -/
theorem commUpperTriMap_gelfand_ratio_and_not_isSincov :
    let φ : WeakDual.characterSpace ℂ commUpperTriSubalgebra → Set.Ioi (0 : ℝ) → ℂ := fun _ _ ↦ 1
    Ring.jacobson commUpperTriSubalgebra ≠ ⊥ ∧
      (∀ m f, φ m f ≠ 0) ∧
      (∀ m ∉ (Set.univ : Set (WeakDual.characterSpace ℂ commUpperTriSubalgebra)),
        ∀ f g : Set.Ioi (0 : ℝ),
          WeakDual.gelfandTransform ℂ commUpperTriSubalgebra (commUpperTriMap f g) m = 0) ∧
      (∀ m ∈ (Set.univ : Set (WeakDual.characterSpace ℂ commUpperTriSubalgebra)),
        ∀ f g : Set.Ioi (0 : ℝ),
          WeakDual.gelfandTransform ℂ commUpperTriSubalgebra (commUpperTriMap f g) m =
            φ m f / φ m g) ∧
      ¬ IsSincov commUpperTriMap := by
  intro φ
  refine ⟨jacobson_commUpperTriSubalgebra_ne_bot, fun _ _ ↦ one_ne_zero,
    fun _ hm ↦ False.elim (hm (Set.mem_univ _)), ?_, ?_⟩
  · intro m _ f g
    change m (commUpperTriMap f g) = 1 / 1
    rw [commUpperTriSubalgebra_character_apply]
    simp
  · rw [isSincov_iff]
    push Not
    let x1 : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
    refine ⟨x1, x1, x1, fun h ↦ ?_⟩
    have hentry :
        (commUpperTriMap x1 x1).1 0 1 = (commUpperTriMap x1 x1 * commUpperTriMap x1 x1).1 0 1 := by
      rw [← h]
    change (commUpperTriMap x1 x1).1 0 1 =
        ((commUpperTriMap x1 x1).1 * (commUpperTriMap x1 x1).1) 0 1 at hentry
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hentry
    norm_num [commUpperTriMap, x1] at hentry

end UpperTriangularExample

/-! ### Hyperstability of delta-Sincov mappings in semisimple commutative Banach algebras -/

/-- In a semisimple commutative complex Banach algebra `A` (`Ring.jacobson A = ⊥`), if
`T : X → X → A` and `F : X → X → ℝ` with `F > 0` satisfy `IsDeltaSincov T F` and for every
character `m : WeakDual.characterSpace ℂ A` there exist `f, g : X` with
`⨆ k, (‖m (T g k) / F f k‖₊ : ENNReal) = ⊤`, then `T` solves the multiplicative Sincov equation. -/
theorem isSincov_of_isDeltaSincov_semisimple {X A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (hA : Ring.jacobson A = ⊥) {T : X → X → A} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hTF : IsDeltaSincov T F)
    (hsup : ∀ m : WeakDual.characterSpace ℂ A,
      ∃ f g : X, (⨆ k : X, (‖m (T g k) / (F f k : ℂ)‖₊ : ENNReal)) = ⊤) :
    IsSincov T := by
  have hmSincov : ∀ m : WeakDual.characterSpace ℂ A, IsSincov (fun f g ↦ m (T f g)) := by
    intro m
    exact isSincov_of_isDeltaSincov_of_iSup_eq_top hF
      (hTF.comp_nonUnitalRingHom m (norm_character_apply_le m)) (hsup m)
  rw [isSincov_iff]
  intro f g h
  rw [← sub_eq_zero]
  have hmem : T f h - T f g * T g h ∈ Ring.jacobson A := by
    rw [mem_jacobson_iff_forall_character_eq_zero]
    intro m
    rw [map_sub, map_mul, (hmSincov m).eq_mul f g h, sub_self]
  rwa [hA, Ideal.mem_bot] at hmem

/-- Bornological-unboundedness formulation of `isSincov_of_isDeltaSincov_semisimple`: if for every
character `m : WeakDual.characterSpace ℂ A` there exist `f, g : X` such that
`k ↦ m (T g k) / F f k` has unbounded range, then `T` solves the multiplicative Sincov equation. -/
theorem isSincov_of_isDeltaSincov_semisimple_unbounded {X A : Type*} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (hA : Ring.jacobson A = ⊥) {T : X → X → A}
    {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (hTF : IsDeltaSincov T F)
    (hunb : ∀ m : WeakDual.characterSpace ℂ A,
      ∃ f g : X, ¬ Bornology.IsBounded (Set.range fun k : X ↦ m (T g k) / (F f k : ℂ))) :
    IsSincov T := by
  refine isSincov_of_isDeltaSincov_semisimple hA hF hTF fun m ↦ ?_
  rcases hunb m with ⟨f, g, hfg⟩
  exact ⟨f, g, (iSup_nnnorm_eq_top_iff_not_isBounded_range _).mpr hfg⟩

/-! ### Infinite-dimensional non-degenerate witness on `C(unitInterval, ℂ)` -/

/-- Infinite-dimensional witness mapping `T : ℝ → ℝ → C(unitInterval, ℂ)` defined by
`T(r, s)(x) = exp((r - s) * (1 + x))`. -/
noncomputable def semisimpleWitnessT (r s : ℝ) : C(unitInterval, ℂ) where
  toFun x := Complex.exp (((r - s) * (1 + (x : ℝ)) : ℝ) : ℂ)
  continuous_toFun := by fun_prop

/-- Pointwise evaluation of `semisimpleWitnessT`. -/
@[simp, grind =]
lemma semisimpleWitnessT_apply (r s : ℝ) (x : unitInterval) :
    semisimpleWitnessT r s x = Complex.exp (((r - s) * (1 + (x : ℝ)) : ℝ) : ℂ) := by
  rfl

/-- Constant positive control function `F(r, s) = 2` for `semisimpleWitnessT`. -/
def semisimpleWitnessF : ℝ → ℝ → ℝ := fun _ _ ↦ 2

/-- Definitional unfolding of `semisimpleWitnessF`. -/
lemma semisimpleWitnessF_def : semisimpleWitnessF = fun _ _ ↦ 2 := by
  rfl

/-- Evaluation of `semisimpleWitnessF`. -/
@[simp, grind =]
lemma semisimpleWitnessF_apply (r s : ℝ) : semisimpleWitnessF r s = 2 := by
  rfl

/-- Infinite-dimensional non-degenerate witness on the commutative Banach algebra
`C(unitInterval, ℂ)` over `X = ℝ`: `semisimpleWitnessT` and `semisimpleWitnessF` jointly satisfy
all hypotheses of `isSincov_of_isDeltaSincov_semisimple`, `semisimpleWitnessT 1 0` is non-constant
on `unitInterval`, and `semisimpleWitnessT` solves the multiplicative Sincov equation. -/
theorem semisimple_banach_deltaSincov_witness :
    Ring.jacobson C(unitInterval, ℂ) = ⊥ ∧
      (∀ f g : ℝ, 0 < semisimpleWitnessF f g) ∧
      IsDeltaSincov semisimpleWitnessT semisimpleWitnessF ∧
      (∀ m : WeakDual.characterSpace ℂ C(unitInterval, ℂ),
        ∃ f g : ℝ,
          (⨆ k : ℝ,
            (‖m (semisimpleWitnessT g k) / (semisimpleWitnessF f k : ℂ)‖₊ : ENNReal)) = ⊤) ∧
      (∃ x y : unitInterval, semisimpleWitnessT 1 0 x ≠ semisimpleWitnessT 1 0 y) ∧
      IsSincov semisimpleWitnessT := by
  have hA : Ring.jacobson C(unitInterval, ℂ) = ⊥ :=
    jacobson_eq_bot_of_commCStarAlgebra C(unitInterval, ℂ)
  have hF : ∀ f g : ℝ, 0 < semisimpleWitnessF f g := fun _ _ ↦ by simp
  have hTF : IsDeltaSincov semisimpleWitnessT semisimpleWitnessF := by
    rw [isDeltaSincov_iff]
    intro f g h
    have hmul : semisimpleWitnessT f h = semisimpleWitnessT f g * semisimpleWitnessT g h := by
      ext x
      simp only [ContinuousMap.mul_apply, semisimpleWitnessT_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, sub_self, norm_zero]
    norm_num [semisimpleWitnessF_apply]
  have hsup : ∀ m : WeakDual.characterSpace ℂ C(unitInterval, ℂ),
      ∃ f g : ℝ,
        (⨆ k : ℝ,
          (‖m (semisimpleWitnessT g k) / (semisimpleWitnessF f k : ℂ)‖₊ : ENNReal)) = ⊤ := by
    intro m
    obtain ⟨x, rfl⟩ :=
      (WeakDual.CharacterSpace.continuousMapEval_bijective unitInterval ℂ).surjective m
    refine ⟨0, 0, ?_⟩
    rw [iSup_nnnorm_eq_top_iff_not_isBounded_range, isBounded_iff_forall_norm_le]
    rintro ⟨C, hC⟩
    let k : ℝ := -(2 * max C 0 + 2)
    have hk : ‖(WeakDual.CharacterSpace.continuousMapEval unitInterval ℂ x)
        (semisimpleWitnessT 0 k) / (semisimpleWitnessF 0 k : ℂ)‖ ≤ C :=
      hC _ ⟨k, rfl⟩
    have hnorm2 : ‖((2 : ℝ) : ℂ)‖ = 2 := by norm_num
    rw [WeakDual.CharacterSpace.continuousMapEval_apply_apply, semisimpleWitnessT_apply,
      semisimpleWitnessF_apply, norm_div, Complex.norm_exp_ofReal, hnorm2] at hk
    have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := x.2.1
    have hk_neg_nonneg : 0 ≤ -k := by
      dsimp [k]
      linarith [le_max_right C 0]
    have hexp_mono : Real.exp (-k) ≤ Real.exp ((0 - k) * (1 + (x : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_lb : -k + 1 ≤ Real.exp (-k) := Real.add_one_le_exp (-k)
    have hmax : C ≤ max C 0 := le_max_left C 0
    dsimp [k] at hexp_lb
    linarith
  have hnonconst : ∃ x y : unitInterval, semisimpleWitnessT 1 0 x ≠ semisimpleWitnessT 1 0 y := by
    let x0 : unitInterval := ⟨0, unitInterval.zero_mem⟩
    let x1 : unitInterval := ⟨1, unitInterval.one_mem⟩
    refine ⟨x0, x1, fun heq ↦ ?_⟩
    have hnorm := congrArg norm heq
    simp only [semisimpleWitnessT_apply, Complex.norm_exp_ofReal, sub_zero, one_mul, x0, x1,
      add_zero] at hnorm
    have hlt : Real.exp 1 < Real.exp (1 + 1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨hA, hF, hTF, hsup, hnonconst, isSincov_of_isDeltaSincov_semisimple hA hF hTF hsup⟩

end Papers.arxiv_2303_03783
