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

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2310_11519.Classification
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.NilpotentTheory

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Semisimple Levi Factors and Peirce Basis Characterizations

Structure and Peirce basis characterizations of almost inner Rickart associative algebras
`A = S ⊕ N` from `arXiv:2310.11519v1` whose semisimple Levi subalgebra `S` is one-dimensional or
two-dimensional and whose nilpotent radical `N` is commutative, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsPeirce14Basis`, `IsPeirce2Case1Basis`, `IsPeirce2Case2ConverseBasis`, `IsPeirce2Case2Basis`:
  Peirce basis relation bundles relative to one idempotent `e` or two orthogonal idempotents
  `p₁, p₂`.
- `lemma_1_41_triple_mul`, `lemma_1_41_idempotent_mem_of_ann_idempotent`,
  `not_exists_sq_ne_zero_of_dim_one_comm_nilradical`, `lemma_1_41`: vanishing triple products,
  witness-idempotent rigidity, and square-vanishing collapse for codimension-one Levi factors.
- `theorem_1_4_forward`, `theorem_1_4_forward_of_conditionB`, `theorem_1_4_converse`,
  `theorem_1_4_converse_basis`: forward and converse characterizations when `dim S = 1`.
- `remark_1007`: uniqueness of `p₂` as the idempotent in `S = F p₁ ⊕ F p₂` witnessing the inner
  quadratic annihilator of `p₁`.
- `theorem_2_not_sq_ne_zero`, `theorem_2_decomposable_of_conditionB`, `theorem_2_forward_split`,
  `theorem_2_forward_complex_of_existentialConditionB`, `theorem_2_forward_complex`,
  `theorem_2_forward_real`: forward characterizations when `dim S = 2` (see `LowDimConverse.lean`
  for the converse characterizations `theorem_2_converse*`).

## Source correspondence

- `main.tex` (`arXiv:2310.11519v1`): L238–317 (`lemma_1_41*`),
  L319–444 (`IsPeirce14Basis`, `theorem_1_4*`), L606–870 (`IsPeirce2*`, `theorem_2_forward*`),
  L1007–1016 (`remark_1007`).
- See `README.md#formalization-notes` for Condition (B) in codimension one, incompatibility of
  `N^2 ≠ {0}` with a commutative two-sided nilradical, decomposability forced by universal
  Condition (B) in the split 2D case (making `indecomposable` + universal Condition (B) vacuous
  over `ℂ`), and the `S ≃ₐ[ℝ] ℂ` branch over `ℝ`.
-/

public section

namespace Papers.arxiv_2310_11519

open scoped Quaternion

/-! ### 1. Peirce Basis Relation Predicates -/

section BasisRelations

variable {F A ι : Type*} [CommRing F] [NonUnitalRing A] [Module F A]

/-- Peirce basis relations for a family `b : ι → A` in a radical `N` relative to a single
idempotent `e : A`: vanishing triple products, two-sided identity action of `e` on pairwise
products, Jordan-type anticommutativity `b i * e * b j + b j * e * b i = 0`, and closure of `N`
under left and right multiplication by `e`. -/
@[nolint defsWithUnderscore]
def IsPeirce14Basis (N : NonUnitalSubalgebra F A) (e : A) (b : ι → A) : Prop :=
  (∀ i j k, b i * b j * b k = 0) ∧
    (∀ i j, e * (b i * b j) = b i * b j ∧ (b i * b j) * e = b i * b j) ∧
    (∀ i j, b i * e * b j + b j * e * b i = 0) ∧ (∀ i, e * b i ∈ N ∧ b i * e ∈ N)

/-- Definitional unfolding of `IsPeirce14Basis`. -/
theorem isPeirce14Basis_def (N : NonUnitalSubalgebra F A) (e : A) (b : ι → A) :
    IsPeirce14Basis N e b = ((∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, e * (b i * b j) = b i * b j ∧ (b i * b j) * e = b i * b j) ∧
      (∀ i j, b i * e * b j + b j * e * b i = 0) ∧ (∀ i, e * b i ∈ N ∧ b i * e ∈ N)) := by rfl

/-- Equivalence characterization of `IsPeirce14Basis`. -/
@[simp]
theorem isPeirce14Basis_iff {N : NonUnitalSubalgebra F A} {e : A} {b : ι → A} :
    IsPeirce14Basis N e b ↔ (∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, e * (b i * b j) = b i * b j ∧ (b i * b j) * e = b i * b j) ∧
      (∀ i j, b i * e * b j + b j * e * b i = 0) ∧ (∀ i, e * b i ∈ N ∧ b i * e ∈ N) := by rfl

/-- First-case Peirce basis relations for a family `b : ι → A` in a radical `N` relative to two
orthogonal idempotents `p₁, p₂ : A`: vanishing triple products, two-sided identity action of `p₁`
on pairwise products, `b i * p₁ * b j + b j * p₁ * b i = 0`, closure of `N` under multiplication
by `p₁` and `p₂`, and left annihilation `p₂ * (b i * b j + b j * b i) = 0`. -/
@[nolint defsWithUnderscore]
def IsPeirce2Case1Basis (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) : Prop :=
  (∀ i j k, b i * b j * b k = 0) ∧
    (∀ i j, p₁ * (b i * b j) = b i * b j ∧ (b i * b j) * p₁ = b i * b j) ∧
    (∀ i j, b i * p₁ * b j + b j * p₁ * b i = 0) ∧
    (∀ i, p₁ * b i ∈ N ∧ b i * p₁ ∈ N ∧ p₂ * b i ∈ N ∧ b i * p₂ ∈ N) ∧
    (∀ i j, p₂ * (b i * b j + b j * b i) = 0)

/-- Definitional unfolding of `IsPeirce2Case1Basis`. -/
theorem isPeirce2Case1Basis_def (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) :
    IsPeirce2Case1Basis N p₁ p₂ b = ((∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, p₁ * (b i * b j) = b i * b j ∧ (b i * b j) * p₁ = b i * b j) ∧
      (∀ i j, b i * p₁ * b j + b j * p₁ * b i = 0) ∧
      (∀ i, p₁ * b i ∈ N ∧ b i * p₁ ∈ N ∧ p₂ * b i ∈ N ∧ b i * p₂ ∈ N) ∧
      (∀ i j, p₂ * (b i * b j + b j * b i) = 0)) := by rfl

/-- Equivalence characterization of `IsPeirce2Case1Basis`. -/
@[simp]
theorem isPeirce2Case1Basis_iff {N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} :
    IsPeirce2Case1Basis N p₁ p₂ b ↔ (∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, p₁ * (b i * b j) = b i * b j ∧ (b i * b j) * p₁ = b i * b j) ∧
      (∀ i j, b i * p₁ * b j + b j * p₁ * b i = 0) ∧
      (∀ i, p₁ * b i ∈ N ∧ b i * p₁ ∈ N ∧ p₂ * b i ∈ N ∧ b i * p₂ ∈ N) ∧
      (∀ i j, p₂ * (b i * b j + b j * b i) = 0) := by rfl

/-- Second-case converse Peirce basis relations for a family `b : ι → A` in a radical `N` relative
to orthogonal idempotents `p₁, p₂ : A`: vanishing triple products, two-sided identity action of
`p₁ + p₂` on pairwise products, `b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0`, closure of
`N` under multiplication by `p₁ + p₂`, and vanishing off-diagonal Peirce sum of `x * x` whenever
either diagonal Peirce component vanishes. -/
@[nolint defsWithUnderscore]
def IsPeirce2Case2ConverseBasis (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) : Prop :=
  (∀ i j k, b i * b j * b k = 0) ∧
    (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
    (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
    (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
    (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
      p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0)

/-- Definitional unfolding of `IsPeirce2Case2ConverseBasis`. -/
theorem isPeirce2Case2ConverseBasis_def (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) :
    IsPeirce2Case2ConverseBasis N p₁ p₂ b = ((∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
      (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
      (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
      (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
        p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0)) := by rfl

/-- Equivalence characterization of `IsPeirce2Case2ConverseBasis`. -/
@[simp]
theorem isPeirce2Case2ConverseBasis_iff {N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} :
    IsPeirce2Case2ConverseBasis N p₁ p₂ b ↔ (∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
      (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
      (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
      (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
        p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0) := by rfl

/-- Full second-case Peirce basis relations for a family `b : ι → A` in a radical `N` relative to
orthogonal idempotents `p₁, p₂ : A`, adjoining individual Peirce anticommutativity
`b i * p₁ * b j + b j * p₁ * b i = 0` and `b i * p₂ * b j + b j * p₂ * b i = 0`. -/
@[nolint defsWithUnderscore]
def IsPeirce2Case2Basis (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) : Prop :=
  (∀ i j k, b i * b j * b k = 0) ∧
    (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
    (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
    (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
    (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
      p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0) ∧
    (∀ i j, (b i * p₁ * b j + b j * p₁ * b i = 0) ∧ (b i * p₂ * b j + b j * p₂ * b i = 0))

/-- Definitional unfolding of `IsPeirce2Case2Basis`. -/
theorem isPeirce2Case2Basis_def (N : NonUnitalSubalgebra F A) (p₁ p₂ : A) (b : ι → A) :
    IsPeirce2Case2Basis N p₁ p₂ b = ((∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
      (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
      (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
      (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
        p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0) ∧
      (∀ i j, (b i * p₁ * b j + b j * p₁ * b i = 0) ∧
        (b i * p₂ * b j + b j * p₂ * b i = 0))) := by rfl

/-- Equivalence characterization of `IsPeirce2Case2Basis`. -/
@[simp]
theorem isPeirce2Case2Basis_iff {N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A} :
    IsPeirce2Case2Basis N p₁ p₂ b ↔ (∀ i j k, b i * b j * b k = 0) ∧
      (∀ i j, (p₁ + p₂) * (b i * b j) = b i * b j ∧ (b i * b j) * (p₁ + p₂) = b i * b j) ∧
      (∀ i j, b i * (p₁ + p₂) * b j + b j * (p₁ + p₂) * b i = 0) ∧
      (∀ i, (p₁ + p₂) * b i ∈ N ∧ b i * (p₁ + p₂) ∈ N) ∧
      (∀ x ∈ N, (p₁ * (x * x) * p₁ = 0 ∨ p₂ * (x * x) * p₂ = 0) →
        p₁ * (x * x) * p₂ + p₂ * (x * x) * p₁ = 0) ∧
      (∀ i j, (b i * p₁ * b j + b j * p₁ * b i = 0) ∧
        (b i * p₂ * b j + b j * p₂ * b i = 0)) := by rfl

/-- Full second-case Peirce basis relations imply the converse relation bundle. -/
theorem IsPeirce2Case2Basis.isPeirce2Case2ConverseBasis {N : NonUnitalSubalgebra F A}
    {p₁ p₂ : A} {b : ι → A} (h : IsPeirce2Case2Basis N p₁ p₂ b) :
    IsPeirce2Case2ConverseBasis N p₁ p₂ b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- For any `F`-basis `B` of `↥N`, the ambient family `fun i ↦ (B i : A)` spans `N`. -/
theorem basis_coe_span_eq (N : NonUnitalSubalgebra F A) (B : Module.Basis ι F ↥N) :
    Submodule.span F (Set.range (fun i ↦ (B i : A))) = N.toSubmodule := by
  have h1 := congrArg (Submodule.map N.toSubmodule.subtype) B.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
  rwa [← Set.range_comp] at h1

end BasisRelations

/-! ### 2. Span-Induction Bilinear and Trilinear Extension Helpers -/

section SpanHelpers

private theorem mem_span_of_mem {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {N : NonUnitalSubalgebra F A} {s : Set A} (hspan : Submodule.span F s = N.toSubmodule)
    {x : A} (hx : x ∈ N) : x ∈ Submodule.span F s :=
  hspan.symm ▸ (show x ∈ N.toSubmodule from hx)

private theorem polarize_mul_eq_zero_of_sq_eq_zero {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] {N : NonUnitalSubalgebra F A} (h2 : (2 : F) ≠ 0) (hNcomm : IsCommSubalg N)
    (hsq : ∀ x ∈ N, x * x = 0) : ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := by
  intro x hx y hy
  have hcomm := isCommSubalg_iff.mp hNcomm x hx y hy
  have h2eq : (2 : F) = 1 + 1 := by ring
  have h2xy : (2 : F) • (x * y) = 0 := by
    calc
      (2 : F) • (x * y) = x * y + x * y := by rw [h2eq, add_smul, one_smul]
      _ = (x + y) * (x + y) - x * x - y * y := by
        rw [add_mul, mul_add, mul_add, ← hcomm]; abel
      _ = 0 := by rw [hsq (x + y) (add_mem hx hy), hsq x hx, hsq y hy, sub_zero, sub_zero]
  exact (smul_eq_zero.mp h2xy).resolve_left h2

/-- Triple products vanish on `N` when they vanish on a spanning family `b` of `N`. -/
theorem triple_mul_eq_zero_of_span {F A ι : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {N : NonUnitalSubalgebra F A} {b : ι → A}
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (htriple : ∀ i j k, b i * b j * b k = 0) :
    ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * y * z = 0 := by
  intro x hx y hy z hz
  replace hx := mem_span_of_mem hb_span hx
  replace hy := mem_span_of_mem hb_span hy
  replace hz := mem_span_of_mem hb_span hz
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨i, rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ hv =>
      rcases hv with ⟨j, rfl⟩
      induction hz using Submodule.span_induction with
      | mem _ hw => rcases hw with ⟨k, rfl⟩; exact htriple i j k
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [mul_smul_comm, ih, smul_zero]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [mul_smul_comm, smul_mul_assoc, ih, smul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul, add_mul, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [smul_mul_assoc, smul_mul_assoc, ih, smul_zero]

/-- If all triple products in `N` vanish, then `N` is nilpotent (`N³ = 0`). -/
theorem isNilpotentSubalg_of_triple_mul_eq_zero {F A : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] {N : NonUnitalSubalgebra F A}
    (htriple : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x * y * z = 0) : IsNilpotentSubalg N :=
  isNilpotentSubalg_iff.mpr ⟨2, fun f hf ↦ by
    simp [prodPow_succ, prodPow_zero, htriple _ (hf 0) _ (hf 1) _ (hf 2)]⟩

private theorem bilinear_eq_zero_of_span {F A ι : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {N : NonUnitalSubalgebra F A} {b : ι → A}
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (g : A → A → A) (hz1 : ∀ y, g 0 y = 0) (hz2 : ∀ x, g x 0 = 0)
    (ha1 : ∀ u₁ u₂ v, g (u₁ + u₂) v = g u₁ v + g u₂ v)
    (ha2 : ∀ u v₁ v₂, g u (v₁ + v₂) = g u v₁ + g u v₂)
    (hs1 : ∀ (c : F) u v, g (c • u) v = c • g u v)
    (hs2 : ∀ (c : F) u v, g u (c • v) = c • g u v)
    (hgen : ∀ i j, g (b i) (b j) = 0) : ∀ x ∈ N, ∀ y ∈ N, g x y = 0 := by
  intro x hx y hy
  replace hx := mem_span_of_mem hb_span hx
  replace hy := mem_span_of_mem hb_span hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ hu hv => rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩; exact hgen i j
  | zero_left y _ => exact hz1 y
  | zero_right x _ => exact hz2 x
  | add_left u₁ u₂ v _ _ _ ih₁ ih₂ => rw [ha1, ih₁, ih₂, add_zero]
  | add_right u v₁ v₂ _ _ _ ih₁ ih₂ => rw [ha2, ih₁, ih₂, add_zero]
  | smul_left c u v _ _ ih => rw [hs1, ih, smul_zero]
  | smul_right c u v _ _ ih => rw [hs2, ih, smul_zero]

/-- Two-sided Peirce identity on `N * N` follows by bilinearity from a spanning family `b` of `N`.
-/
theorem mul_peirce_eq_of_span {F A ι : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {N : NonUnitalSubalgebra F A} {e : A} {b : ι → A}
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hpeirce : ∀ i j, e * (b i * b j) = b i * b j ∧ (b i * b j) * e = b i * b j) :
    ∀ x ∈ N, ∀ y ∈ N, e * (x * y) = x * y ∧ (x * y) * e = x * y := by
  have hl := bilinear_eq_zero_of_span hb_span (fun x y ↦ e * (x * y) - x * y)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp only [add_mul, mul_add]; abel)
    (fun _ _ _ ↦ by simp only [mul_add]; abel)
    (fun _ _ _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun _ _ _ ↦ by rw [mul_smul_comm, mul_smul_comm, smul_sub])
    (fun i j ↦ sub_eq_zero.mpr (hpeirce i j).1)
  have hr := bilinear_eq_zero_of_span hb_span (fun x y ↦ (x * y) * e - x * y)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp only [add_mul]; abel)
    (fun _ _ _ ↦ by simp only [mul_add, add_mul]; abel)
    (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc, smul_sub])
    (fun i j ↦ sub_eq_zero.mpr (hpeirce i j).2)
  exact fun x hx y hy ↦ ⟨sub_eq_zero.mp (hl x hx y hy), sub_eq_zero.mp (hr x hx y hy)⟩

/-- Polarization of `b i * e * b j + b j * e * b i = 0` yields `x * e * x = 0` on `N` when `2 ≠ 0`.
-/
theorem sandwich_eq_zero_of_anticomm_span {F A ι : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {N : NonUnitalSubalgebra F A} {e : A} {b : ι → A} (h2 : (2 : F) ≠ 0)
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hanti : ∀ i j, b i * e * b j + b j * e * b i = 0) : ∀ x ∈ N, x * e * x = 0 := by
  have hsymm := bilinear_eq_zero_of_span hb_span (fun x y ↦ x * e * y + y * e * x)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp only [add_mul, mul_add]; abel)
    (fun _ _ _ ↦ by simp only [add_mul, mul_add]; abel)
    (fun _ _ _ ↦ by rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_add]) hanti
  intro x hx
  have h2eq : (2 : F) = 1 + 1 := by ring
  have h2x : (2 : F) • (x * e * x) = 0 := by rw [h2eq, add_smul, one_smul]; exact hsymm x hx x hx
  exact (smul_eq_zero.mp h2x).resolve_left h2

/-- Closure of `N` under left and right multiplication by `e` on a spanning family `b` extends to
all elements of `N`. -/
theorem mul_mem_of_span {F A ι : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {N : NonUnitalSubalgebra F A} {e : A} {b : ι → A}
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hmul : ∀ i, e * b i ∈ N ∧ b i * e ∈ N) : ∀ x ∈ N, e * x ∈ N ∧ x * e ∈ N := by
  intro x hx
  replace hx := mem_span_of_mem hb_span hx
  induction hx using Submodule.span_induction with
  | mem _ hu => rcases hu with ⟨i, rfl⟩; exact hmul i
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    exact ⟨by rw [mul_add]; exact add_mem ih₁.1 ih₂.1,
      by rw [add_mul]; exact add_mem ih₁.2 ih₂.2⟩
  | smul c _ _ ih =>
    exact ⟨by rw [mul_smul_comm]; exact N.toSubmodule.smul_mem c ih.1,
      by rw [smul_mul_assoc]; exact N.toSubmodule.smul_mem c ih.2⟩

/-- If `A = S ⊕ N` where `S = span F G` stabilizes `N` on both sides, then `N` is a two-sided ideal.
-/
theorem isTwoSided_of_span_sup {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {G : Set A}
    (hS_span : Submodule.span F G = S.toSubmodule) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hGN : ∀ g ∈ G, ∀ x ∈ N, g * x ∈ N ∧ x * g ∈ N) : IsTwoSided N := by
  rw [isTwoSided_iff]
  have hS_mul : ∀ s ∈ S, ∀ x ∈ N, s * x ∈ N ∧ x * s ∈ N := by
    intro s hs x hx
    replace hs := mem_span_of_mem hS_span hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact hGN g hg x hx
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      exact ⟨by rw [add_mul]; exact add_mem ih₁.1 ih₂.1,
        by rw [mul_add]; exact add_mem ih₁.2 ih₂.2⟩
    | smul c _ _ ih =>
      exact ⟨by rw [smul_mul_assoc]; exact N.toSubmodule.smul_mem c ih.1,
        by rw [mul_smul_comm]; exact N.toSubmodule.smul_mem c ih.2⟩
  intro a x hx
  obtain ⟨s, hs, n, hn, rfl⟩ :=
    Submodule.mem_sup.mp (hSN.sup_eq_top ▸ (Submodule.mem_top : a ∈ ⊤))
  exact ⟨by rw [add_mul]; exact add_mem (hS_mul s hs x hx).1 (mul_mem (show n ∈ N from hn) hx),
    by rw [mul_add]; exact add_mem (hS_mul s hs x hx).2 (mul_mem hx (show n ∈ N from hn))⟩

private theorem mem_peirceCorner_of_inter_eq {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} {a e y : A}
    (heq : innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)))
    (haya : a * y * a = 0) (hy_sq : y ∈ sqSet (S : Set A) ∪ sqSet (N : Set A)) :
    y ∈ peirceCorner e := by
  have hmem : y ∈ peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
    rw [← heq]; exact ⟨mem_innerQuadAnn_singleton_iff.mpr haya, hy_sq⟩
  exact hmem.1

private theorem quad_ann_of_inter_eq {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} {a e y : A}
    (heq : innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)))
    (hy_p : y ∈ peirceCorner e) (hy_sq : y ∈ sqSet (S : Set A) ∪ sqSet (N : Set A)) :
    a * y * a = 0 := by
  have hmem : y ∈ innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
    rw [heq]; exact ⟨hy_p, hy_sq⟩
  exact mem_innerQuadAnn_singleton_iff.mp hmem.1

end SpanHelpers

/-! ### 3. Codimension-One Semisimple Subalgebras (Lemma 1.41 and Theorem 1.4) -/

section CodimOne

/-- Over a field of characteristic not `2` and not `3`, any commutative non-unital subalgebra `N`
whose cube set equals `{0}` has identically vanishing triple products `a * b * c = 0`. -/
theorem lemma_1_41_triple_mul {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {N : NonUnitalSubalgebra F A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hNcomm : IsCommSubalg N)
    (hcube : cubeSet (N : Set A) = {(0 : A)}) :
    ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a * b * c = 0 := by
  refine triple_mul_eq_zero_of_cube_eq_zero h2 h3 hNcomm (fun a ha ↦ ?_)
  have hmem : a * a * a ∈ cubeSet (N : Set A) := mem_cubeSet_iff.mpr ⟨a, ha, rfl⟩
  rwa [hcube, Set.mem_singleton_iff] at hmem

/-- Suppose `A = S ⊕ N` with `S = F • p` spanned by a nonzero idempotent `p ∈ S` and `N` a
nilpotent two-sided ideal. If an idempotent `e : A` witnesses Condition (A) at an element `a : A`
satisfying `a * p * a = 0`, then `e = p` (and in particular `e ∈ S`). -/
theorem lemma_1_41_idempotent_mem_of_ann_idempotent {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {p : A}
    (hpS : p ∈ S) (hp0 : p ≠ 0) (hp_id : IsIdempotentElem p)
    (hS_span : Submodule.span F ({p} : Set A) = S.toSubmodule)
    (hN2 : IsTwoSided N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule) {a e : A} (he_id : IsIdempotentElem e)
    (heq : innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)))
    (hapa : a * p * a = 0) : e = p ∧ e ∈ S := by
  have hp_peirce : p ∈ peirceCorner e := mem_peirceCorner_of_inter_eq heq hapa
    (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨p, hpS, hp_id.eq⟩))
  obtain ⟨hep, hpe⟩ := (mem_peirceCorner_iff_mul_eq he_id).mp hp_peirce
  have he0 : e ≠ 0 := fun h ↦ hp0 (by rw [h, zero_mul] at hep; exact hep.symm)
  obtain ⟨s, hs, b, hbN, hsb⟩ :=
    Submodule.mem_sup.mp (hSN.sup_eq_top ▸ (Submodule.mem_top : e ∈ ⊤))
  have hb : b ∈ N := hbN
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (mem_span_of_mem hS_span hs)
  have he_sq : (c • p + b) * (c • p + b) = c • p + b := by rw [hsb]; exact he_id.eq
  have h_decomp : ((c * c - c) • p) + (c • (p * b) + c • (b * p) + b * b - b) = 0 := by
    have hcalc : (c • p + b) * (c • p + b) - (c • p + b) =
        ((c * c - c) • p) + (c • (p * b) + c • (b * p) + b * b - b) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp_id.eq, smul_add, smul_smul,
        sub_smul]
      abel
    rw [← hcalc, he_sq, sub_self]
  have hn_mem : c • (p * b) + c • (b * p) + b * b - b ∈ N :=
    sub_mem (add_mem (add_mem (N.toSubmodule.smul_mem c (hN2.mul_mem_left p hb))
      (N.toSubmodule.smul_mem c (hN2.mul_mem_right hb p))) (mul_mem hb hb)) hb
  have hc_zero_vec : (c * c - c) • p = 0 := by
    have hmem : (c * c - c) • p ∈ S.toSubmodule ⊓ N.toSubmodule :=
      ⟨S.toSubmodule.smul_mem _ hpS, by
        rw [eq_neg_of_add_eq_zero_left h_decomp]; exact neg_mem hn_mem⟩
    rwa [hSN.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have hc_eq : c * c - c = 0 := (smul_eq_zero.mp hc_zero_vec).resolve_right hp0
  have hb_rel : c • (p * b) + c • (b * p) + b * b - b = 0 := by
    rwa [hc_zero_vec, zero_add] at h_decomp
  have hc_one : c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hc_eq
    rcases mul_eq_zero.mp hfac with rfl | hc1
    · exfalso; rw [zero_smul, zero_add] at hsb
      have hb_id : IsIdempotentElem b := by rwa [← hsb] at he_id
      exact he0 (by rw [← hsb, (hNnil.isElemNilpotent hb).eq_zero_of_isIdempotentElem hb_id])
    · exact sub_eq_zero.mp hc1
  subst hc_one; simp only [one_smul] at hsb hb_rel
  have hbp : b * p = 0 := by
    rw [← hsb, add_mul, hp_id.eq] at hep; exact add_left_cancel (by rw [hep, add_zero])
  have hpb : p * b = 0 := by
    rw [← hsb, mul_add, hp_id.eq] at hpe; exact add_left_cancel (by rw [hpe, add_zero])
  rw [hpb, hbp, add_zero, zero_add] at hb_rel
  have hb0 : b = 0 := (hNnil.isElemNilpotent hb).eq_zero_of_isIdempotentElem
    (isIdempotentElem_iff.mpr (sub_eq_zero.mp hb_rel))
  have hep_eq : e = p := by rw [← hsb, hb0, add_zero]
  exact ⟨hep_eq, hep_eq ▸ hpS⟩

private theorem one_dim_span_coe {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S : NonUnitalSubalgebra F A}
    (hS : IsSimpleOneDimAlg F ↥S) :
    ∃ p ∈ S, p ≠ 0 ∧ IsIdempotentElem p ∧ Submodule.span F ({p} : Set A) = S.toSubmodule ∧
      ∀ e ∈ S, IsIdempotentElem e → e = 0 ∨ e = p := by
  obtain ⟨pS, hpS0, hpS_id, hpS_span⟩ := hS.exists_idempotent_span
  let p : A := (pS : A)
  have hp0 : p ≠ 0 := fun h ↦ hpS0 (Subtype.ext h)
  have hp_id : IsIdempotentElem p := congrArg Subtype.val hpS_id.eq
  have hspan : Submodule.span F ({p} : Set A) = S.toSubmodule := by
    have hmap := congrArg (Submodule.map S.toSubmodule.subtype) hpS_span
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_singleton]
      at hmap
  refine ⟨p, pS.prop, hp0, hp_id, hspan, fun e heS he_id ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (mem_span_of_mem hspan heS)
  have hcc : (c * c - c) • p = 0 := by
    calc (c * c - c) • p = (c • p) * (c • p) - c • p := by
          rw [smul_mul_assoc, mul_smul_comm, hp_id.eq, smul_smul, sub_smul]
      _ = 0 := sub_eq_zero.mpr he_id.eq
  have hfac : c * (c - 1) = 0 := by linear_combination (smul_eq_zero.mp hcc).resolve_right hp0
  rcases mul_eq_zero.mp hfac with rfl | hc1
  · exact Or.inl (zero_smul F p)
  · rw [sub_eq_zero.mp hc1, one_smul]; exact Or.inr rfl

/-- Over a field of characteristic not `2` and not `3`, if `A` has a one-dimensional simple
subalgebra `S` and a commutative nilpotent two-sided ideal `N` satisfying existential Condition
(B), then every product `x * y` of elements of `N` vanishes (so `N^2 ≠ {0}` cannot occur). -/
theorem not_exists_sq_ne_zero_of_dim_one_comm_nilradical {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hS : IsSimpleOneDimAlg F ↥S)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hEB : SatisfiesExistentialConditionB S N) : ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := by
  obtain ⟨p, hpS, hp0, hp_id, _, hp_cases⟩ := one_dim_span_coe hS
  have hcube : ∀ a ∈ N, a * a * a = 0 :=
    fun a ha ↦ lemma_1_1_of_existentialConditionB hEB (Or.inr ha) (hNnil.isElemNilpotent ha)
  have htriple := triple_mul_eq_zero_of_cube_eq_zero h2 h3 hNcomm hcube
  have hsq : ∀ x ∈ N, x * x = 0 := by
    intro x₀ hx₀; by_contra hx₀_ne
    have h_witness_eq_p : ∀ a ∈ N,
        innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner p ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
      intro a ha
      obtain ⟨e, heS, he_id, heq⟩ := satisfiesExistentialConditionB_iff.mp hEB a
      have hx₀_p := mem_peirceCorner_of_inter_eq heq
        (by rw [← mul_assoc a x₀ x₀, htriple a ha x₀ hx₀ x₀ hx₀, zero_mul])
        (Set.mem_union_right _ (mul_self_mem_sqSet hx₀))
      rcases hp_cases e heS he_id with he0 | hep
      · obtain ⟨hl, _⟩ := (mem_peirceCorner_iff_mul_eq he_id).mp hx₀_p
        rw [he0, zero_mul] at hl; exact False.elim (hx₀_ne hl.symm)
      · rwa [hep] at heq
    have hp_left : ∀ y ∈ N, p * (y * y) = y * y := fun y hy ↦
      ((mem_peirceCorner_iff_mul_eq hp_id).mp (mem_peirceCorner_of_inter_eq
        (h_witness_eq_p x₀ hx₀) (by rw [← mul_assoc x₀ y y, htriple x₀ hx₀ y hy y hy, zero_mul])
        (Set.mem_union_right _ (mul_self_mem_sqSet hy)))).1
    have hp_ann : ∀ a ∈ N, a * p * a = 0 := fun a ha ↦
      quad_ann_of_inter_eq (h_witness_eq_p a ha) (self_mem_peirceCorner hp_id)
        (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨p, hpS, hp_id.eq⟩))
    exact hx₀_ne (comm_nilradical_sq_eq_zero h2 hN2 hNcomm hp_left hp_ann x₀ hx₀ x₀ hx₀)
  exact polarize_mul_eq_zero_of_sq_eq_zero h2 hNcomm hsq

/-- Repaired form of the codimension-one nilradical lemma under existential Condition (B) and
without the incompatible hypothesis `N^2 ≠ {0}`: all pairwise and triple products in `N` vanish,
`sqSet (N : Set A) = {0}`, and every ambient idempotent `e : A` witnessing Condition (A) at any
element `a ∈ N` necessarily belongs to `S`. -/
theorem lemma_1_41 {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hS : IsSimpleOneDimAlg F ↥S)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule) (hEB : SatisfiesExistentialConditionB S N) :
    (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧ sqSet (N : Set A) = {(0 : A)} ∧
      (∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a * b * c = 0) ∧
      (∀ a ∈ N, ∀ e : A, IsIdempotentElem e →
        innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) → e ∈ S) := by
  have hmul0 := not_exists_sq_ne_zero_of_dim_one_comm_nilradical h2 h3 hS hN2 hNcomm hNnil hEB
  have hsq_set : sqSet (N : Set A) = {(0 : A)} := by
    ext y; simp only [mem_sqSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, hy⟩ ↦ hy ▸ hmul0 a ha a ha, fun hy ↦ hy ▸ ⟨0, zero_mem N, zero_mul 0⟩⟩
  have htriple : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a * b * c = 0 :=
    fun a ha b hb _ _ ↦ by rw [hmul0 a ha b hb, zero_mul]
  obtain ⟨p, hpS, hp0, hp_id, hS_span, _⟩ := one_dim_span_coe hS
  refine ⟨hmul0, hsq_set, htriple, fun a ha e he_id heq ↦ ?_⟩
  exact (lemma_1_41_idempotent_mem_of_ann_idempotent hpS hp0 hp_id hS_span hN2 hNnil hSN he_id
    heq (hmul0 (a * p) (hN2.mul_mem_right ha p) a ha)).2

/-- Repaired forward direction for a codimension-one simple Levi subalgebra `S` and a commutative
nilpotent two-sided ideal `N` under existential Condition (B) (dropping `N^2 ≠ {0}`): there exists
a nonzero idempotent `e ∈ S` spanning `S` with `A = (F • e) ⊕ N`, `N * N = 0`, and every basis of
`N` satisfies `IsPeirce14Basis N e`. -/
theorem theorem_1_4_forward {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hS : IsSimpleOneDimAlg F ↥S)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule) (hEB : SatisfiesExistentialConditionB S N) :
    ∃ e ∈ S, e ≠ 0 ∧ IsIdempotentElem e ∧ Submodule.span F ({e} : Set A) = S.toSubmodule ∧
      IsCompl (Submodule.span F ({e} : Set A)) N.toSubmodule ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      ∀ {ι : Type*} (B : Module.Basis ι F ↥N), IsPeirce14Basis N e (fun i ↦ (B i : A)) := by
  have hmul0 := not_exists_sq_ne_zero_of_dim_one_comm_nilradical h2 h3 hS hN2 hNcomm hNnil hEB
  obtain ⟨e, heS, he0, he_id, hS_span, _⟩ := one_dim_span_coe hS
  refine ⟨e, heS, he0, he_id, hS_span, hS_span.symm ▸ hSN, hmul0, fun B ↦ ?_⟩
  rw [isPeirce14Basis_iff]
  refine ⟨fun i j _ ↦ by rw [hmul0 (B i : A) (B i).prop (B j : A) (B j).prop, zero_mul],
    fun i j ↦ by
      rw [hmul0 (B i : A) (B i).prop (B j : A) (B j).prop, mul_zero, zero_mul]
      exact ⟨rfl, rfl⟩,
    fun i j ↦ by
      rw [hmul0 ((B i : A) * e) (hN2.mul_mem_right (B i).prop e) (B j : A) (B j).prop,
        hmul0 ((B j : A) * e) (hN2.mul_mem_right (B j).prop e) (B i : A) (B i).prop, add_zero],
    fun i ↦ ⟨hN2.mul_mem_left e (B i).prop, hN2.mul_mem_right (B i).prop e⟩⟩

/-- Specialization of `theorem_1_4_forward` to `IsAlmostInnerRickart S N` together with universal
`SatisfiesConditionB S N`. -/
theorem theorem_1_4_forward_of_conditionB {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hS : IsSimpleOneDimAlg F ↥S)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    ∃ e ∈ S, e ≠ 0 ∧ IsIdempotentElem e ∧ Submodule.span F ({e} : Set A) = S.toSubmodule ∧
      IsCompl (Submodule.span F ({e} : Set A)) N.toSubmodule ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      ∀ {ι : Type*} (B : Module.Basis ι F ↥N), IsPeirce14Basis N e (fun i ↦ (B i : A)) :=
  theorem_1_4_forward h2 h3 hS hN2 hNcomm hNnil hSN (hA.satisfiesExistentialConditionB hB)

/-- Converse for codimension-one Levi decompositions: over any field of characteristic not `2`, if
`S = F • e` for a nonzero idempotent `e ∈ S`, `A = S ⊕ N`, and a spanning family `b : ι → A` of
`N` satisfies `IsPeirce14Basis N e b` (not even requiring `N` to be commutative or `N^2` to
vanish), then `N` is a nilpotent two-sided ideal and `A` satisfies existential Condition (B) and
is an almost inner Rickart algebra. -/
theorem theorem_1_4_converse {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {e : A} {b : ι → A} (h2 : (2 : F) ≠ 0)
    (heS : e ∈ S) (he0 : e ≠ 0) (he_id : IsIdempotentElem e)
    (hS_span : Submodule.span F ({e} : Set A) = S.toSubmodule)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hb_span : Submodule.span F (Set.range b) = N.toSubmodule)
    (hRel : IsPeirce14Basis N e b) :
    IsTwoSided N ∧ IsNilpotentSubalg N ∧
      SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  obtain ⟨h11, h12, h13, h14⟩ := isPeirce14Basis_iff.mp hRel
  have htriple := triple_mul_eq_zero_of_span hb_span h11
  have hNnil := isNilpotentSubalg_of_triple_mul_eq_zero htriple
  have hpeirce_N := mul_peirce_eq_of_span hb_span h12
  have haea := sandwich_eq_zero_of_anticomm_span h2 hb_span h13
  have he_mul_N := mul_mem_of_span hb_span h14
  have hN2 : IsTwoSided N :=
    isTwoSided_of_span_sup hS_span hSN (fun g hg x hx ↦ by
      rw [Set.mem_singleton_iff.mp hg]; exact he_mul_N x hx)
  have hS_sq : ∀ y ∈ sqSet (S : Set A), ∃ μ : F, y = (μ * μ) • e := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_sqSet_iff.mp hy
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp (mem_span_of_mem hS_span hs)
    exact ⟨μ, by rw [smul_mul_assoc, mul_smul_comm, he_id.eq, smul_smul]⟩
  have hEB : SatisfiesExistentialConditionB S N := by
    rw [satisfiesExistentialConditionB_iff]
    intro x
    obtain ⟨s, hs, aN, haN, rfl⟩ :=
      Submodule.mem_sup.mp (hSN.sup_eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
    have ha : aN ∈ N := haN
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (mem_span_of_mem hS_span hs)
    by_cases hr : r = 0
    · subst hr; rw [zero_smul, zero_add]
      refine ⟨e, heS, he_id, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff,
        mem_peirceCorner_iff_mul_eq he_id]
      refine ⟨fun ⟨_, hsq⟩ ↦ ⟨?_, hsq⟩, fun ⟨_, hsq⟩ ↦ ⟨?_, hsq⟩⟩
      · rcases hsq with hyS | hyN
        · obtain ⟨μ, rfl⟩ := hS_sq y hyS
          rw [mul_smul_comm, smul_mul_assoc, he_id.eq]; exact ⟨rfl, rfl⟩
        · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN; exact hpeirce_N u hu u hu
      · rcases hsq with hyS | hyN
        · obtain ⟨μ, rfl⟩ := hS_sq y hyS
          rw [mul_smul_comm, smul_mul_assoc, haea aN ha, smul_zero]
        · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
          rw [← mul_assoc aN u u, htriple aN ha u hu u hu, zero_mul]
    · refine ⟨0, zero_mem S, isIdempotentElem_iff.mpr (zero_mul 0), ?_⟩
      ext y
      simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff,
        zero_mul]
      refine ⟨fun ⟨hann, hsq⟩ ↦ ⟨⟨0, ?_⟩, hsq⟩,
        fun ⟨⟨_, hy0⟩, hsq⟩ ↦ ⟨by rw [← hy0]; simp, hsq⟩⟩
      rcases hsq with hyS | hyN
      · obtain ⟨μ, rfl⟩ := hS_sq y hyS
        have hzez : (r • e + aN) * e * (r • e + aN) =
            (r * r) • e + r • (e * aN + aN * e) := by
          have hze : (r • e + aN) * e = r • e + aN * e := by
            rw [add_mul, smul_mul_assoc, he_id.eq]
          rw [hze, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, he_id.eq, smul_smul,
            smul_mul_assoc, mul_smul_comm, mul_assoc aN e e, he_id.eq, haea aN ha, add_zero,
            smul_add]
          abel
        rw [mul_smul_comm, smul_mul_assoc, hzez, smul_add, smul_smul, smul_smul] at hann
        have hn_mem : ((μ * μ) * r) • (e * aN + aN * e) ∈ N.toSubmodule :=
          N.toSubmodule.smul_mem _ (add_mem (he_mul_N aN ha).1 (he_mul_N aN ha).2)
        have hs_bot : ((μ * μ) * (r * r)) • e = 0 := by
          have hmem : ((μ * μ) * (r * r)) • e ∈ S.toSubmodule ⊓ N.toSubmodule :=
            ⟨S.toSubmodule.smul_mem _ heS, by
              rw [eq_neg_of_add_eq_zero_left hann]; exact neg_mem hn_mem⟩
          rwa [hSN.disjoint.eq_bot, Submodule.mem_bot] at hmem
        have hcoef : (μ * μ) * (r * r) = 0 := (smul_eq_zero.mp hs_bot).resolve_right he0
        have hμμ : μ * μ = 0 := (mul_eq_zero.mp hcoef).resolve_right (mul_ne_zero hr hr)
        rw [hμμ, zero_smul]
      · obtain ⟨u, hu, rfl⟩ := mem_sqSet_iff.mp hyN
        obtain ⟨heuu, huue⟩ := hpeirce_N u hu u hu
        have h_auu : aN * (u * u) = 0 := by rw [← mul_assoc aN u u]; exact htriple aN ha u hu u hu
        have h_uua : (u * u) * aN = 0 := htriple u hu u hu aN ha
        have hexpand : (r • e + aN) * (u * u) * (r • e + aN) = (r * r) • (u * u) := by
          rw [add_mul, smul_mul_assoc, heuu, h_auu, add_zero, mul_add, smul_mul_assoc,
            mul_smul_comm, huue, smul_smul, smul_mul_assoc, h_uua, smul_zero, add_zero]
        rw [hexpand] at hann
        exact ((smul_eq_zero.mp hann).resolve_left (mul_ne_zero hr hr)).symm
  exact ⟨hN2, hNnil, hEB, hEB.isAlmostInnerRickart⟩

/-- Basis-indexed specialization of `theorem_1_4_converse` for any `F`-basis `B` of `↥N`. -/
theorem theorem_1_4_converse_basis {F A ι : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {e : A}
    (h2 : (2 : F) ≠ 0) (heS : e ∈ S) (he0 : e ≠ 0) (he_id : IsIdempotentElem e)
    (hS_span : Submodule.span F ({e} : Set A) = S.toSubmodule)
    (hSN : IsCompl S.toSubmodule N.toSubmodule) (B : Module.Basis ι F ↥N)
    (hRel : IsPeirce14Basis N e (fun i ↦ (B i : A))) :
    IsTwoSided N ∧ IsNilpotentSubalg N ∧
      SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N :=
  theorem_1_4_converse h2 heS he0 he_id hS_span hSN (basis_coe_span_eq N B) hRel

end CodimOne

/-! ### 4. Two-Dimensional Split Semisimple Helpers and Peirce-Corner Remark -/

section CodimTwoHelpers

private theorem mem_pair_span_decomp {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]
    {p₁ p₂ s : A} (hs : s ∈ Submodule.span F ({p₁, p₂} : Set A)) :
    ∃ c₁ c₂ : F, s = c₁ • p₁ + c₂ • p₂ := by
  rw [Submodule.span_insert] at hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨c₁, c₂, rfl⟩

private theorem pair_coord_eq_zero {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] {p₁ p₂ : A} (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0) {c₁ c₂ : F} (h : c₁ • p₁ + c₂ • p₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ • p₁ = 0 := by
    simpa [mul_add, mul_smul_comm, hp₁_id.eq, hp₁₂] using congrArg (p₁ * ·) h
  have h2 : c₂ • p₂ = 0 := by
    simpa [mul_add, mul_smul_comm, hp₂_id.eq, hp₂₁] using congrArg (p₂ * ·) h
  exact ⟨(smul_eq_zero.mp h1).resolve_right hp₁0, (smul_eq_zero.mp h2).resolve_right hp₂0⟩

private theorem add_idempotent_of_orthog {A : Type*} [NonUnitalRing A] {p₁ p₂ : A}
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0) : IsIdempotentElem (p₁ + p₂) := by
  rw [isIdempotentElem_iff, add_mul, mul_add, mul_add, hp₁_id.eq, hp₁₂, hp₂₁, hp₂_id.eq,
    add_zero, zero_add]

private theorem idempotent_mem_pair_span_cases {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S : NonUnitalSubalgebra F A} {p₁ p₂ : A} (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    {e : A} (heS : e ∈ S) (he_id : IsIdempotentElem e) :
    e = 0 ∨ e = p₁ ∨ e = p₂ ∨ e = p₁ + p₂ := by
  obtain ⟨c₁, c₂, he_eq⟩ := mem_pair_span_decomp (mem_span_of_mem hS_span heS)
  rw [he_eq] at he_id ⊢
  have hdiff : (c₁ * c₁ - c₁) • p₁ + (c₂ * c₂ - c₂) • p₂ = 0 := by
    calc
      (c₁ * c₁ - c₁) • p₁ + (c₂ * c₂ - c₂) • p₂
          = (c₁ • p₁ + c₂ • p₂) * (c₁ • p₁ + c₂ • p₂) - (c₁ • p₁ + c₂ • p₂) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp₁_id.eq, hp₂_id.eq,
          hp₁₂, hp₂₁, smul_zero, add_zero, zero_add, smul_smul, sub_smul]
        abel
      _ = 0 := sub_eq_zero.mpr he_id.eq
  obtain ⟨hc₁, hc₂⟩ := pair_coord_eq_zero hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hdiff
  have hc₁_cases : c₁ = 0 ∨ c₁ = 1 :=
    (mul_eq_zero.mp (show c₁ * (c₁ - 1) = 0 by linear_combination hc₁)).imp id sub_eq_zero.mp
  have hc₂_cases : c₂ = 0 ∨ c₂ = 1 :=
    (mul_eq_zero.mp (show c₂ * (c₂ - 1) = 0 by linear_combination hc₂)).imp id sub_eq_zero.mp
  rcases hc₁_cases with rfl | rfl <;> rcases hc₂_cases with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (Or.inr (by simp)))

private theorem sqSet_pair_span_iff {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule) {y : A} :
    y ∈ sqSet (S : Set A) ↔ ∃ ν ρ : F, y = (ν * ν) • p₁ + (ρ * ρ) • p₂ := by
  rw [mem_sqSet_iff]
  refine ⟨fun ⟨s, hs, hy⟩ ↦ ?_, fun ⟨ν, ρ, hy⟩ ↦ ?_⟩
  · obtain ⟨ν, ρ, rfl⟩ := mem_pair_span_decomp (mem_span_of_mem hS_span hs)
    refine ⟨ν, ρ, hy ▸ ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp₁_id.eq, hp₂_id.eq,
      hp₁₂, hp₂₁, smul_zero, add_zero, zero_add, smul_smul]
  · refine ⟨ν • p₁ + ρ • p₂, add_mem (S.toSubmodule.smul_mem ν hp₁S)
      (S.toSubmodule.smul_mem ρ hp₂S), hy ▸ ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp₁_id.eq, hp₂_id.eq,
      hp₁₂, hp₂₁, smul_zero, add_zero, zero_add, smul_smul]

/-- In an algebra `A` whose semisimple subalgebra `S` is spanned by nonzero orthogonal idempotents
`p₁, p₂ ∈ S`, any idempotent `f ∈ S` witnessing Condition (A) at `p₁` satisfies `f ≠ 0`,
`f ∈ sqSet (S : Set A)`, `p₁ * f = 0`, `f = p₂`, and
`innerQuadAnn {p₁} ∩ (S^2 ∪ N^2) = peirceCorner p₂ ∩ (S^2 ∪ N^2)`. -/
theorem remark_1007 {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {p₁ p₂ f : A}
    (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hfS : f ∈ S) (hf_id : IsIdempotentElem f)
    (heq : innerQuadAnn ({p₁} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner f ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) :
    f ≠ 0 ∧ f ∈ sqSet (S : Set A) ∧ p₁ * f = 0 ∧ f = p₂ ∧
      innerQuadAnn ({p₁} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
        peirceCorner p₂ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
  have hp₂_peirce : p₂ ∈ peirceCorner f := mem_peirceCorner_of_inter_eq heq
    (by rw [hp₁₂, zero_mul]) (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨p₂, hp₂S, hp₂_id.eq⟩))
  have hfp₂ : f * p₂ = p₂ := ((mem_peirceCorner_iff_mul_eq hf_id).mp hp₂_peirce).1
  have hf_sq : f ∈ sqSet (S : Set A) := mem_sqSet_iff.mpr ⟨f, hfS, hf_id.eq⟩
  have hp₁fp₁ : p₁ * f * p₁ = 0 :=
    quad_ann_of_inter_eq heq (self_mem_peirceCorner hf_id) (Set.mem_union_left _ hf_sq)
  have hcases :=
    idempotent_mem_pair_span_cases hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span hfS hf_id
  have hfeq : f = p₂ := by
    rcases hcases with hf | hf | hf | hf
    · rw [hf, zero_mul] at hfp₂; exact False.elim (hp₂0 hfp₂.symm)
    · rw [hf, hp₁_id.eq, hp₁_id.eq] at hp₁fp₁; exact False.elim (hp₁0 hp₁fp₁)
    · exact hf
    · rw [hf, mul_add, hp₁_id.eq, hp₁₂, add_zero, hp₁_id.eq] at hp₁fp₁
      exact False.elim (hp₁0 hp₁fp₁)
  subst hfeq
  exact ⟨hp₂0, hf_sq, hp₁₂, rfl, heq⟩

end CodimTwoHelpers

/-! ### 5. Two-Dimensional Semisimple Subalgebras (Theorem 2 Forward) -/

section CodimTwoForward

private theorem sq_eq_zero_of_single_corner_witness {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {S N : NonUnitalSubalgebra F A} {q₁ q₂ x₀ : A} (h2 : (2 : F) ≠ 0)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hEB : SatisfiesExistentialConditionB S N)
    (hq₁S : q₁ ∈ S) (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hq₁_id : IsIdempotentElem q₁) (hq₂_id : IsIdempotentElem q₂)
    (hq₁₂ : q₁ * q₂ = 0) (hq₂₁ : q₂ * q₁ = 0)
    (hS_span : Submodule.span F ({q₁, q₂} : Set A) = S.toSubmodule)
    (htriple : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a * b * c = 0)
    (hx₀ : x₀ ∈ N) (hx₀_ne : x₀ * x₀ ≠ 0) {a₀ : A} (ha₀ : a₀ ∈ N)
    (ha₀_eq : innerQuadAnn ({a₀} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner q₁ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) : False := by
  have hq₁_left : ∀ y ∈ N, q₁ * (y * y) = y * y := fun y hy ↦
    ((mem_peirceCorner_iff_mul_eq hq₁_id).mp (mem_peirceCorner_of_inter_eq ha₀_eq
      (by rw [← mul_assoc a₀ y y, htriple a₀ ha₀ y hy y hy, zero_mul])
      (Set.mem_union_right _ (mul_self_mem_sqSet hy)))).1
  have hq₁_ann : ∀ b ∈ N, b * q₁ * b = 0 := by
    intro b hb
    obtain ⟨f, hfS, hf_id, hfb_eq⟩ := satisfiesExistentialConditionB_iff.mp hEB b
    have hx₀_p := mem_peirceCorner_of_inter_eq hfb_eq
      (by rw [← mul_assoc b x₀ x₀, htriple b hb x₀ hx₀ x₀ hx₀, zero_mul])
      (Set.mem_union_right _ (mul_self_mem_sqSet hx₀))
    have hfx₀ : f * (x₀ * x₀) = x₀ * x₀ := ((mem_peirceCorner_iff_mul_eq hf_id).mp hx₀_p).1
    have hcases :=
      idempotent_mem_pair_span_cases hq₁0 hq₂0 hq₁_id hq₂_id hq₁₂ hq₂₁ hS_span hfS hf_id
    have hq₁_in_f : q₁ ∈ peirceCorner f := by
      rcases hcases with hf | hf | hf | hf
      · rw [hf, zero_mul] at hfx₀; exact False.elim (hx₀_ne hfx₀.symm)
      · rw [hf]; exact self_mem_peirceCorner hq₁_id
      · have h0 : x₀ * x₀ = 0 := by
          rw [← hfx₀, hf, ← hq₁_left x₀ hx₀, ← mul_assoc q₂ q₁ _, hq₂₁, zero_mul]
        exact False.elim (hx₀_ne h0)
      · rw [hf, mem_peirceCorner_iff]
        exact ⟨q₁, by rw [add_mul, hq₁_id.eq, hq₂₁, add_zero, mul_add, hq₁_id.eq, hq₁₂, add_zero]⟩
    exact quad_ann_of_inter_eq hfb_eq hq₁_in_f
      (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨q₁, hq₁S, hq₁_id.eq⟩))
  exact hx₀_ne (comm_nilradical_sq_eq_zero h2 hN2 hNcomm hq₁_left hq₁_ann x₀ hx₀ x₀ hx₀)

/-- Over any field of characteristic not `2` and not `3`, if `S` is spanned by two nonzero
orthogonal idempotents `p₁, p₂ ∈ S` and `N` is a commutative nilpotent two-sided ideal satisfying
existential Condition (B), then every product `x * y` of elements of `N` vanishes. -/
theorem theorem_2_not_sq_ne_zero {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hEB : SatisfiesExistentialConditionB S N)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule) :
    ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := by
  have hcube : ∀ a ∈ N, a * a * a = 0 :=
    fun a ha ↦ lemma_1_1_of_existentialConditionB hEB (Or.inr ha) (hNnil.isElemNilpotent ha)
  have htriple := triple_mul_eq_zero_of_cube_eq_zero h2 h3 hNcomm hcube
  have hsq : ∀ x ∈ N, x * x = 0 := by
    intro x₀ hx₀; by_contra hx₀_ne
    by_cases hcase1 : ∃ a₀ ∈ N,
        innerQuadAnn ({a₀} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner p₁ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))
    · obtain ⟨a₀, ha₀, ha₀_eq⟩ := hcase1
      exact sq_eq_zero_of_single_corner_witness h2 hN2 hNcomm hEB hp₁S hp₁0 hp₂0 hp₁_id hp₂_id
        hp₁₂ hp₂₁ hS_span htriple hx₀ hx₀_ne ha₀ ha₀_eq
    · by_cases hcase2 : ∃ a₀ ∈ N,
          innerQuadAnn ({a₀} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
            peirceCorner p₂ ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))
      · obtain ⟨a₀, ha₀, ha₀_eq⟩ := hcase2
        have hS_span' : Submodule.span F ({p₂, p₁} : Set A) = S.toSubmodule := by
          rwa [Set.pair_comm]
        exact sq_eq_zero_of_single_corner_witness h2 hN2 hNcomm hEB hp₂S hp₂0 hp₁0 hp₂_id hp₁_id
          hp₂₁ hp₁₂ hS_span' htriple hx₀ hx₀_ne ha₀ ha₀_eq
      · have h_all_sum : ∀ b ∈ N,
            innerQuadAnn ({b} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
              peirceCorner (p₁ + p₂) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
          intro b hb
          obtain ⟨f, hfS, hf_id, hfb_eq⟩ := satisfiesExistentialConditionB_iff.mp hEB b
          have hx₀_p := mem_peirceCorner_of_inter_eq hfb_eq
            (by rw [← mul_assoc b x₀ x₀, htriple b hb x₀ hx₀ x₀ hx₀, zero_mul])
            (Set.mem_union_right _ (mul_self_mem_sqSet hx₀))
          have hcases :=
            idempotent_mem_pair_span_cases hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span hfS hf_id
          rcases hcases with hf | hf | hf | hf
          · obtain ⟨hl, _⟩ := (mem_peirceCorner_iff_mul_eq hf_id).mp hx₀_p
            rw [hf, zero_mul] at hl; exact False.elim (hx₀_ne hl.symm)
          · rw [hf] at hfb_eq; exact False.elim (hcase1 ⟨b, hb, hfb_eq⟩)
          · rw [hf] at hfb_eq; exact False.elim (hcase2 ⟨b, hb, hfb_eq⟩)
          · rwa [hf] at hfb_eq
        have hsum_id := add_idempotent_of_orthog hp₁_id hp₂_id hp₁₂ hp₂₁
        have hsum_left : ∀ y ∈ N, (p₁ + p₂) * (y * y) = y * y := fun y hy ↦
          ((mem_peirceCorner_iff_mul_eq hsum_id).mp (mem_peirceCorner_of_inter_eq
            (h_all_sum x₀ hx₀) (by rw [← mul_assoc x₀ y y, htriple x₀ hx₀ y hy y hy, zero_mul])
            (Set.mem_union_right _ (mul_self_mem_sqSet hy)))).1
        have hsum_ann : ∀ b ∈ N, b * (p₁ + p₂) * b = 0 := fun b hb ↦
          quad_ann_of_inter_eq (h_all_sum b hb) (self_mem_peirceCorner hsum_id)
            (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨p₁ + p₂, add_mem hp₁S hp₂S, hsum_id.eq⟩))
        exact hx₀_ne
          (comm_nilradical_sq_eq_zero h2 hN2 hNcomm hsum_left hsum_ann x₀ hx₀ x₀ hx₀)
  exact polarize_mul_eq_zero_of_sq_eq_zero h2 hNcomm hsq

/-- When `N * N = 0` and `N` is two-sided, any family `b` in `N` satisfies both
`IsPeirce2Case1Basis` and `IsPeirce2Case2Basis`. -/
theorem peirce2_both_cases_of_mul_eq_zero {F A ι : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {N : NonUnitalSubalgebra F A} {p₁ p₂ : A} {b : ι → A}
    (hN2 : IsTwoSided N) (hmul0 : ∀ x ∈ N, ∀ y ∈ N, x * y = 0) (hb : ∀ i, b i ∈ N) :
    IsPeirce2Case1Basis N p₁ p₂ b ∧ IsPeirce2Case2Basis N p₁ p₂ b := by
  have hbb : ∀ i j, b i * b j = 0 := fun i j ↦ hmul0 (b i) (hb i) (b j) (hb j)
  have hsand : ∀ (w : A) (i j : ι), b i * w * b j = 0 :=
    fun w i j ↦ hmul0 (b i * w) (hN2.mul_mem_right (hb i) w) (b j) (hb j)
  refine ⟨isPeirce2Case1Basis_iff.mpr
    ⟨fun i j _ ↦ by rw [hbb i j, zero_mul],
      fun i j ↦ by rw [hbb i j, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩,
      fun i j ↦ by rw [hsand p₁ i j, hsand p₁ j i, add_zero],
      fun i ↦ ⟨hN2.mul_mem_left p₁ (hb i), hN2.mul_mem_right (hb i) p₁,
        hN2.mul_mem_left p₂ (hb i), hN2.mul_mem_right (hb i) p₂⟩,
      fun i j ↦ by rw [hbb i j, hbb j i, add_zero, mul_zero]⟩,
    isPeirce2Case2Basis_iff.mpr
    ⟨fun i j _ ↦ by rw [hbb i j, zero_mul],
      fun i j ↦ by rw [hbb i j, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩,
      fun i j ↦ by rw [hsand (p₁ + p₂) i j, hsand (p₁ + p₂) j i, add_zero],
      fun i ↦ ⟨hN2.mul_mem_left (p₁ + p₂) (hb i), hN2.mul_mem_right (hb i) (p₁ + p₂)⟩,
      fun x hx _ ↦ by rw [hmul0 x hx x hx]; simp,
      fun i j ↦ ⟨by rw [hsand p₁ i j, hsand p₁ j i, add_zero],
        by rw [hsand p₂ i j, hsand p₂ j i, add_zero]⟩⟩⟩

private theorem split_mul_compl_eq_bot {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule)
    (hN2 : IsTwoSided N) (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hN_sq0 : ∀ x ∈ N, ∀ y ∈ N, x * y = 0) (hB : SatisfiesConditionB S N) :
    ∀ a ∈ N, p₁ * a = p₁ * a * p₁ ∧ a * p₁ = p₁ * a * p₁ := by
  have hkill : ∀ {d : A}, d ∈ N → p₁ * d + d * p₁ = d →
      (p₁ * d = d ∧ d * p₁ = 0 ∨ p₁ * d = 0 ∧ d * p₁ = d) → d = 0 := by
    intro d hdN hsum hside
    by_contra hd0
    have hd_sq : d * d = 0 := hN_sq0 d hdN d hdN
    have hf_id : IsIdempotentElem (p₁ + d) := by
      rw [isIdempotentElem_iff, add_mul, mul_add, mul_add, hp₁_id.eq, hd_sq, add_zero]
      rw [add_assoc, hsum]
    have hann_eq :
        innerQuadAnn ({p₁ + p₂} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
          peirceCorner (p₁ + d) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
      have hp₁₂_S : ∀ {ν ρ : F}, (p₁ + p₂) * ((ν * ν) • p₁ + (ρ * ρ) • p₂) * (p₁ + p₂) =
          (ν * ν) • p₁ + (ρ * ρ) • p₂ := fun {ν ρ} ↦ by
        simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hp₁_id.eq, hp₂_id.eq,
          hp₁₂, hp₂₁, smul_zero, add_zero, zero_add]
      have hf_S : ∀ {ν ρ : F}, ((ν * ν) • p₁ + (ρ * ρ) • p₂) ∈ peirceCorner (p₁ + d) →
          ν = 0 ∧ ρ = 0 := by
        intro ν ρ hmem
        obtain ⟨hl, hr⟩ := (mem_peirceCorner_iff_mul_eq hf_id).mp hmem
        have hcomp : ∀ (q : A) (hqN : q ∈ N),
            (ν * ν) • p₁ + (ρ * ρ) • p₂ = (ν * ν) • p₁ + (ρ * ρ) • q → ρ = 0 := by
          intro q hqN hq_eq
          have hs_part : (ρ * ρ) • p₂ ∈ S.toSubmodule ⊓ N.toSubmodule := by
            refine ⟨S.toSubmodule.smul_mem _ hp₂S, ?_⟩
            have hsub : (ρ * ρ) • p₂ = (ρ * ρ) • q := add_left_cancel hq_eq
            rw [hsub]; exact N.toSubmodule.smul_mem _ hqN
          rw [hSN.disjoint.eq_bot, Submodule.mem_bot] at hs_part
          exact mul_self_eq_zero.mp ((smul_eq_zero.mp hs_part).resolve_right hp₂0)
        rcases hside with ⟨hp₁d, hdp₁⟩ | ⟨hp₁d, hdp₁⟩
        · have hp₂d : p₂ * d = 0 := by
            rw [← hp₁d, ← mul_assoc, hp₂₁, zero_mul]
          have hρ0 : ρ = 0 := by
            refine hcomp (d * p₂) (hN2.mul_mem_right hdN p₂) ?_
            calc
              (ν * ν) • p₁ + (ρ * ρ) • p₂
                  = (p₁ + d) * ((ν * ν) • p₁ + (ρ * ρ) • p₂) := hl.symm
              _ = (ν * ν) • p₁ + (ρ * ρ) • (d * p₂) := by
                  simp only [add_mul, mul_add, mul_smul_comm, hp₁_id.eq, hp₁₂, hdp₁,
                    add_zero, zero_add]
          subst hρ0
          have hν0 : ν = 0 := by
            have hr_exp : (ν * ν) • p₁ + (ν * ν) • d = (ν * ν) • p₁ := by
              simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hp₁_id.eq, hp₂₁, hp₁d,
                hp₂d] using hr
            have hvd : (ν * ν) • d = 0 := add_left_cancel (by rw [hr_exp, add_zero])
            exact mul_self_eq_zero.mp ((smul_eq_zero.mp hvd).resolve_right hd0)
          exact ⟨hν0, rfl⟩
        · have hdp₂ : d * p₂ = 0 := by
            rw [← hdp₁, mul_assoc, hp₁₂, mul_zero]
          have hρ0 : ρ = 0 := by
            refine hcomp (p₂ * d) (hN2.mul_mem_left p₂ hdN) ?_
            calc
              (ν * ν) • p₁ + (ρ * ρ) • p₂
                  = ((ν * ν) • p₁ + (ρ * ρ) • p₂) * (p₁ + d) := hr.symm
              _ = (ν * ν) • p₁ + (ρ * ρ) • (p₂ * d) := by
                  simp only [mul_add, add_mul, smul_mul_assoc, hp₁_id.eq, hp₂₁, hp₁d,
                    smul_zero, add_zero, zero_add]
          subst hρ0
          have hν0 : ν = 0 := by
            have hl_exp : (ν * ν) • p₁ + (ν * ν) • d = (ν * ν) • p₁ := by
              simpa [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hp₁_id.eq, hp₁₂, hdp₁,
                hdp₂] using hl
            have hvd : (ν * ν) • d = 0 := add_left_cancel (by rw [hl_exp, add_zero])
            exact mul_self_eq_zero.mp ((smul_eq_zero.mp hvd).resolve_right hd0)
          exact ⟨hν0, rfl⟩
      ext y; simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
      refine ⟨fun ⟨hann, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨hp, hy⟩ ↦ ⟨?_, hy⟩⟩
      · rcases hy with hyS | hyN
        · obtain ⟨ν, ρ, rfl⟩ :=
            (sqSet_pair_span_iff hp₁S hp₂S hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span).mp hyS
          rw [hp₁₂_S] at hann
          obtain ⟨hc1, hc2⟩ := pair_coord_eq_zero hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hann
          rw [hc1, hc2, zero_smul, zero_smul, add_zero]; exact zero_mem_peirceCorner _
        · obtain ⟨b, hb, rfl⟩ := mem_sqSet_iff.mp hyN
          rw [hN_sq0 b hb b hb]; exact zero_mem_peirceCorner _
      · rcases hy with hyS | hyN
        · obtain ⟨ν, ρ, rfl⟩ :=
            (sqSet_pair_span_iff hp₁S hp₂S hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span).mp hyS
          obtain ⟨rfl, rfl⟩ := hf_S hp; simp
        · obtain ⟨b, hb, rfl⟩ := mem_sqSet_iff.mp hyN
          rw [hN_sq0 b hb b hb, mul_zero, zero_mul]
    have hmem : p₁ + d ∈ S := (satisfiesConditionB_iff.mp hB) (p₁ + p₂) (p₁ + d) hf_id hann_eq
    have hdS : d ∈ S := by simpa [add_sub_cancel_left] using sub_mem hmem hp₁S
    have hbot : d ∈ S.toSubmodule ⊓ N.toSubmodule := ⟨hdS, hdN⟩
    rw [hSN.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hd0 hbot
  intro a ha
  have hd₁ : p₁ * a - p₁ * a * p₁ = 0 :=
    hkill (sub_mem (hN2.mul_mem_left p₁ ha) (hN2.mul_mem_right (hN2.mul_mem_left p₁ ha) p₁))
      (by
        simp only [mul_sub, sub_mul, hp₁_id.eq, mul_assoc]
        simp only [← mul_assoc, hp₁_id.eq]; abel)
      (Or.inl ⟨by simp only [mul_sub, ← mul_assoc, hp₁_id.eq],
        by simp only [sub_mul, mul_assoc, hp₁_id.eq, sub_self]⟩)
  have hd₂ : a * p₁ - p₁ * a * p₁ = 0 :=
    hkill (sub_mem (hN2.mul_mem_right ha p₁) (hN2.mul_mem_right (hN2.mul_mem_left p₁ ha) p₁))
      (by
        simp only [mul_sub, sub_mul, hp₁_id.eq, mul_assoc]
        simp only [← mul_assoc, hp₁_id.eq]; abel)
      (Or.inr ⟨by simp only [mul_sub, ← mul_assoc, hp₁_id.eq, sub_self],
        by simp only [sub_mul, mul_assoc, hp₁_id.eq]⟩)
  exact ⟨sub_eq_zero.mp hd₁, sub_eq_zero.mp hd₂⟩

/-- Universal Condition (B) forces decomposability of split codimension-two almost inner Rickart
algebras: over a field of characteristic not `2` and not `3`, if `S = F p₁ ⊕ F p₂` and `N` is a
commutative nilpotent two-sided ideal satisfying `IsAlmostInnerRickart S N` and universal
`SatisfiesConditionB S N`, then `A` decomposes as a direct sum `I ⊕ J` of two nontrivial two-sided
ideals `I = {z | p₁ * z = z ∧ z * p₁ = z}` (`p₁ ∈ I`) and `J = {z | p₁ * z = 0 ∧ z * p₁ = 0}`
(`p₂ ∈ J`). In particular, over `ℂ`, literal `main.tex` Theorem 2's `indecomposable` hypothesis is
vacuously unsatisfiable under universal Condition (B) even after dropping `N² ≠ {0}`. -/
theorem theorem_2_decomposable_of_conditionB {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule) :
    ∃ I J : NonUnitalSubalgebra F A,
      I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I.toSubmodule J.toSubmodule ∧ IsTwoSided I ∧ IsTwoSided J ∧
      p₁ ∈ I ∧ p₂ ∈ J := by
  have hN_sq0 := theorem_2_not_sq_ne_zero h2 h3 hN2 hNcomm hNnil
    (hA.satisfiesExistentialConditionB hB) hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span
  have hcomm_p₁ := split_mul_compl_eq_bot hp₁S hp₂S hp₁0 hp₂0 hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span
    hN2 hSN hN_sq0 hB
  have hcomm_all : ∀ z : A, p₁ * z = p₁ * z * p₁ ∧ z * p₁ = p₁ * z * p₁ := fun z ↦ by
    obtain ⟨s, hs, n, hn, rfl⟩ :=
      Submodule.mem_sup.mp (hSN.sup_eq_top ▸ (Submodule.mem_top : z ∈ ⊤))
    obtain ⟨c₁, c₂, rfl⟩ := mem_pair_span_decomp (mem_span_of_mem hS_span hs)
    obtain ⟨hl, hr⟩ := hcomm_p₁ n hn
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hp₁_id.eq, hp₁₂, hp₂₁,
      smul_zero, add_zero]
    exact ⟨by rw [← hl], by rw [← hr]⟩
  have hcomm_eq : ∀ z : A, p₁ * z = z * p₁ := fun z ↦ (hcomm_all z).1.trans (hcomm_all z).2.symm
  let I : NonUnitalSubalgebra F A :=
    { carrier := {z | p₁ * z = z ∧ z * p₁ = z}
      zero_mem' := ⟨mul_zero _, zero_mul _⟩
      add_mem' := fun ha hb ↦ ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
      smul_mem' := fun c _ hx ↦ ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
      mul_mem' := fun ha hb ↦ ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩ }
  let J : NonUnitalSubalgebra F A :=
    { carrier := {z | p₁ * z = 0 ∧ z * p₁ = 0}
      zero_mem' := ⟨mul_zero _, zero_mul _⟩
      add_mem' := fun ha hb ↦
        ⟨by rw [mul_add, ha.1, hb.1, add_zero], by rw [add_mul, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c _ hx ↦
        ⟨by rw [mul_smul_comm, hx.1, smul_zero], by rw [smul_mul_assoc, hx.2, smul_zero]⟩
      mul_mem' := fun ha hb ↦
        ⟨by rw [← mul_assoc, ha.1, zero_mul], by rw [mul_assoc, hb.2, mul_zero]⟩ }
  have hI2 : IsTwoSided I := isTwoSided_iff.mpr fun a x hx ↦
    ⟨⟨by rw [← mul_assoc, hcomm_eq a, mul_assoc, hx.1], by rw [mul_assoc, hx.2]⟩,
     ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, ← hcomm_eq a, ← mul_assoc, hx.2]⟩⟩
  have hJ2 : IsTwoSided J := isTwoSided_iff.mpr fun a x hx ↦
    ⟨⟨by rw [← mul_assoc, hcomm_eq a, mul_assoc, hx.1, mul_zero],
      by rw [mul_assoc, hx.2, mul_zero]⟩,
     ⟨by rw [← mul_assoc, hx.1, zero_mul],
      by rw [mul_assoc, ← hcomm_eq a, ← mul_assoc, hx.2, zero_mul]⟩⟩
  have hIJ : IsCompl I.toSubmodule J.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff, Submodule.eq_top_iff']
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule,
        NonUnitalSubalgebra.mem_toSubmodule] at hx
      change (p₁ * x = x ∧ x * p₁ = x) ∧ (p₁ * x = 0 ∧ x * p₁ = 0) at hx
      rw [← hx.1.1, hx.2.1]
    · have hdecomp : x = p₁ * x + (x - p₁ * x) := by abel
      have h1 : p₁ * x ∈ I := ⟨by rw [← mul_assoc, hp₁_id.eq],
        by rw [← hcomm_eq (p₁ * x), ← mul_assoc, hp₁_id.eq]⟩
      have h2 : x - p₁ * x ∈ J :=
        ⟨by rw [mul_sub, ← mul_assoc, hp₁_id.eq, sub_self],
         by rw [sub_mul, ← hcomm_eq (p₁ * x), ← mul_assoc, hp₁_id.eq, ← hcomm_eq x, sub_self]⟩
      rw [hdecomp]; exact Submodule.add_mem_sup h1 h2
  have hp₁I : p₁ ∈ I := ⟨hp₁_id.eq, hp₁_id.eq⟩
  have hp₂J : p₂ ∈ J := ⟨hp₁₂, hp₂₁⟩
  exact ⟨I, J,
    fun h ↦ hp₁0 (by
      have hm : p₁ ∈ (⊥ : NonUnitalSubalgebra F A) := h ▸ hp₁I
      rwa [NonUnitalAlgebra.mem_bot] at hm),
    fun h ↦ hp₂0 (by
      have hm : p₂ ∈ (⊥ : NonUnitalSubalgebra F A) := h ▸ hp₂J
      rwa [NonUnitalAlgebra.mem_bot] at hm),
    hIJ, hI2, hJ2, hp₁I, hp₂J⟩

/-- Repaired forward direction for a split two-dimensional semisimple Levi subalgebra
`S = F p₁ ⊕ F p₂` over a field of characteristic not `2` and not `3` (dropping `N^2 ≠ {0}`):
`N * N = 0` and every `F`-basis of `N` satisfies both `IsPeirce2Case1Basis` and
`IsPeirce2Case2Basis`. -/
theorem theorem_2_forward_split {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {S N : NonUnitalSubalgebra F A} {p₁ p₂ : A}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule) (hEB : SatisfiesExistentialConditionB S N)
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₁0 : p₁ ≠ 0) (hp₂0 : p₂ ≠ 0)
    (hp₁_id : IsIdempotentElem p₁) (hp₂_id : IsIdempotentElem p₂)
    (hp₁₂ : p₁ * p₂ = 0) (hp₂₁ : p₂ * p₁ = 0)
    (hS_span : Submodule.span F ({p₁, p₂} : Set A) = S.toSubmodule) :
    IsCompl (Submodule.span F ({p₁, p₂} : Set A)) N.toSubmodule ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      ∀ {ι : Type*} (B : Module.Basis ι F ↥N),
        IsPeirce2Case1Basis N p₁ p₂ (fun i ↦ (B i : A)) ∧
          IsPeirce2Case2Basis N p₁ p₂ (fun i ↦ (B i : A)) := by
  have hmul0 := theorem_2_not_sq_ne_zero h2 h3 hN2 hNcomm hNnil hEB hp₁S hp₂S hp₁0 hp₂0
    hp₁_id hp₂_id hp₁₂ hp₂₁ hS_span
  exact ⟨hS_span.symm ▸ hSN, hmul0,
    fun B ↦ peirce2_both_cases_of_mul_eq_zero hN2 hmul0 (fun i ↦ (B i).prop)⟩

/-- Repaired forward direction over `ℂ` using existential Condition (B)
(`SatisfiesExistentialConditionB`), accommodating indecomposable split algebras such as `TableA37`
and `As₄¹⁹` (after dropping the vacuous `N² ≠ {0}` hypothesis). -/
theorem theorem_2_forward_complex_of_existentialConditionB {A : Type*} [NonUnitalRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {S N : NonUnitalSubalgebra ℂ A}
    (hS : IsSemisimpleNonUnitalRing S) (hdimS : Module.finrank ℂ ↥S = 2)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hEB : SatisfiesExistentialConditionB S N) :
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ IsIdempotentElem p₁ ∧ IsIdempotentElem p₂ ∧
      p₁ * p₂ = 0 ∧ p₂ * p₁ = 0 ∧ Submodule.span ℂ ({p₁, p₂} : Set A) = S.toSubmodule ∧
      IsCompl (Submodule.span ℂ ({p₁, p₂} : Set A)) N.toSubmodule ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      ∀ {ι : Type*} (B : Module.Basis ι ℂ ↥N),
        IsPeirce2Case1Basis N p₁ p₂ (fun i ↦ (B i : A)) ∧
          IsPeirce2Case2Basis N p₁ p₂ (fun i ↦ (B i : A)) := by
  have hSA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℂ ↥S) ⊥ :=
    (lemma_2_71_of_existentialConditionB hEB).1
  obtain ⟨u, hul, hur, hSss⟩ := isSemisimpleNonUnitalRing_iff.mp hS
  let instRingS : Ring ↥S := nonUnitalRingToRing u hul hur
  let instAlgS : Algebra ℂ ↥S := nonUnitalAlgToAlgebra u hul hur
  let fS : S.toSubmodule ≃ₗ[ℂ] ↥S :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have instFD : @FiniteDimensional ℂ ↥S _ instRingS.toAddCommGroup instAlgS.toModule :=
    fS.finiteDimensional
  obtain ⟨m, ⟨φ⟩⟩ :=
    @semisimple_almostInnerRickart_classification_complex ↥S instRingS instAlgS instFD hSss hSA
  have hm : m = 2 := by
    have hfr_pi := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin] at hfr_pi
    change Module.finrank ℂ ↥S = m at hfr_pi; omega
  subst hm
  let eS : Fin 2 → ↥S := fun i ↦ φ.symm (Pi.single i 1)
  let e : Fin 2 → A := fun i ↦ (eS i : A)
  have he_props : ∀ i : Fin 2, e i ∈ S ∧ e i ≠ 0 ∧ IsIdempotentElem (e i) := fun i ↦ by
    refine ⟨(eS i).prop, fun h0 ↦ ?_, ?_⟩
    · have h1 := congrFun (congrArg φ (Subtype.ext h0 : eS i = 0)) i
      rw [AlgEquiv.apply_symm_apply, map_zero, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · rw [isIdempotentElem_iff]
      have hmul : eS i * eS i = eS i := φ.injective (by
        rw [map_mul, AlgEquiv.apply_symm_apply, ← Pi.single_mul, one_mul])
      exact congrArg Subtype.val hmul
  have horth : ∀ {i j : Fin 2}, i ≠ j → e i * e j = 0 := fun {i j} hij ↦ by
    have hmul : eS i * eS j = 0 := φ.injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_zero]
      ext k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki])
    exact congrArg Subtype.val hmul
  have hspan_e : Submodule.span ℂ ({e 0, e 1} : Set A) = S.toSubmodule := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> exact (he_props _).1
    · intro s hs
      let sS : ↥S := ⟨s, hs⟩
      have hs_eq : sS = φ sS 0 • eS 0 + φ sS 1 • eS 1 := φ.injective (by
        rw [map_add, map_smul, map_smul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        ext j; fin_cases j <;> simp)
      rw [show s = φ sS 0 • e 0 + φ sS 1 • e 1 from congrArg Subtype.val hs_eq]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hcompl, hmul0, hbasis⟩ :=
    theorem_2_forward_split (two_ne_zero : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
      hN2 hNcomm hNnil hSN hEB
      (he_props 0).1 (he_props 1).1 (he_props 0).2.1 (he_props 1).2.1
      (he_props 0).2.2 (he_props 1).2.2 (horth h01) (horth h01.symm) hspan_e
  exact ⟨e 0, (he_props 0).1, e 1, (he_props 1).1, (he_props 0).2.1, (he_props 1).2.1,
    (he_props 0).2.2, (he_props 1).2.2, horth h01, horth h01.symm, hspan_e, hcompl, hmul0, hbasis⟩

/-- Repaired forward direction over `ℂ` under Condition (A) and universal Condition (B) (dropping
`N² ≠ {0}` and `indecomposable`, since universal Condition (B) forces decomposability by
`theorem_2_decomposable_of_conditionB`). -/
theorem theorem_2_forward_complex {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {S N : NonUnitalSubalgebra ℂ A}
    (hS : IsSemisimpleNonUnitalRing S) (hdimS : Module.finrank ℂ ↥S = 2)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ IsIdempotentElem p₁ ∧ IsIdempotentElem p₂ ∧
      p₁ * p₂ = 0 ∧ p₂ * p₁ = 0 ∧ Submodule.span ℂ ({p₁, p₂} : Set A) = S.toSubmodule ∧
      IsCompl (Submodule.span ℂ ({p₁, p₂} : Set A)) N.toSubmodule ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
      ∀ {ι : Type*} (B : Module.Basis ι ℂ ↥N),
        IsPeirce2Case1Basis N p₁ p₂ (fun i ↦ (B i : A)) ∧
          IsPeirce2Case2Basis N p₁ p₂ (fun i ↦ (B i : A)) :=
  theorem_2_forward_complex_of_existentialConditionB hS hdimS hN2 hNcomm hNnil hSN
    (hA.satisfiesExistentialConditionB hB)

private def quatLinearEquivFinFour : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Repaired forward direction over `ℝ`: for any finite-dimensional almost inner Rickart algebra
`A = S ⊕ N` over `ℝ` satisfying Condition (B) with `Module.finrank ℝ ↥S = 2` and a commutative
nilpotent radical `N`, `N * N = 0` holds unconditionally and either `S` is isomorphic as an
`ℝ`-algebra to `ℂ` (the non-split field case), or `S` splits via two nonzero orthogonal idempotents
`p₁, p₂ ∈ S` with every `ℝ`-basis of `N` satisfying both `IsPeirce2Case1Basis` and
`IsPeirce2Case2Basis`. -/
theorem theorem_2_forward_real {A : Type*} [NonUnitalRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [FiniteDimensional ℝ A]
    {S N : NonUnitalSubalgebra ℝ A}
    (hS : IsSemisimpleNonUnitalRing S) (hdimS : Module.finrank ℝ ↥S = 2)
    (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    (∀ x ∈ N, ∀ y ∈ N, x * y = 0) ∧
    ((∃ (u : ↥S) (hul : ∀ x : ↥S, u * x = x) (hur : ∀ x : ↥S, x * u = x),
      let _ : Ring ↥S := nonUnitalRingToRing u hul hur
      let _ : Algebra ℝ ↥S := nonUnitalAlgToAlgebra u hul hur
      Nonempty (↥S ≃ₐ[ℝ] ℂ)) ∨
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ IsIdempotentElem p₁ ∧ IsIdempotentElem p₂ ∧
      p₁ * p₂ = 0 ∧ p₂ * p₁ = 0 ∧ Submodule.span ℝ ({p₁, p₂} : Set A) = S.toSubmodule ∧
      IsCompl (Submodule.span ℝ ({p₁, p₂} : Set A)) N.toSubmodule ∧
      ∀ {ι : Type*} (B : Module.Basis ι ℝ ↥N),
        IsPeirce2Case1Basis N p₁ p₂ (fun i ↦ (B i : A)) ∧
          IsPeirce2Case2Basis N p₁ p₂ (fun i ↦ (B i : A)))) := by
  obtain ⟨_, _, m, D, hDiv, hAlgD, e, he_props, horth, _, _, ⟨u, hul, hur, φ, he_single⟩,
    hFrob⟩ := theorem_2_7_real hS hN2 hNnil hSN hA hB
  let _ := hDiv; let _ := hAlgD
  let _ : Ring ↥S := nonUnitalRingToRing u hul hur
  let _ : Algebra ℝ ↥S := nonUnitalAlgToAlgebra u hul hur
  have hFD_D : ∀ i : Fin m, FiniteDimensional ℝ (D i) := fun i ↦ by
    rcases hFrob i with hR | hC | hH
    · obtain ⟨ψ⟩ := hR; exact ψ.symm.toLinearEquiv.finiteDimensional
    · obtain ⟨ψ⟩ := hC; exact ψ.symm.toLinearEquiv.finiteDimensional
    · obtain ⟨ψ⟩ := hH
      exact (quatLinearEquivFinFour.symm.trans ψ.symm.toLinearEquiv).finiteDimensional
  let _ := hFD_D
  have hfr_D_cases : ∀ i : Fin m,
      (Nonempty (D i ≃ₐ[ℝ] ℝ) ∧ Module.finrank ℝ (D i) = 1) ∨
      (Nonempty (D i ≃ₐ[ℝ] ℂ) ∧ Module.finrank ℝ (D i) = 2) ∨
      (Nonempty (D i ≃ₐ[ℝ] ℍ[ℝ]) ∧ Module.finrank ℝ (D i) = 4) := fun i ↦ by
    rcases hFrob i with hR | hC | hH
    · obtain ⟨ψ⟩ := hR
      exact Or.inl ⟨⟨ψ⟩, by rw [ψ.toLinearEquiv.finrank_eq, Module.finrank_self]⟩
    · obtain ⟨ψ⟩ := hC
      exact Or.inr (Or.inl ⟨⟨ψ⟩,
        by rw [ψ.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]⟩)
    · obtain ⟨ψ⟩ := hH
      refine Or.inr (Or.inr ⟨⟨ψ⟩, ?_⟩)
      rw [ψ.toLinearEquiv.finrank_eq, quatLinearEquivFinFour.finrank_eq, Module.finrank_pi,
        Fintype.card_fin]
  have hfr_pos : ∀ i : Fin m, 1 ≤ Module.finrank ℝ (D i) := fun i ↦ by
    rcases hfr_D_cases i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hsum_fr : ∑ i : Fin m, Module.finrank ℝ (D i) = 2 := by
    have hfr_pi := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_pi_fintype ℝ] at hfr_pi
    change Module.finrank ℝ ↥S = ∑ i : Fin m, Module.finrank ℝ (D i) at hfr_pi; omega
  by_cases hC : ∃ i₀ : Fin m, Nonempty (D i₀ ≃ₐ[ℝ] ℂ)
  · obtain ⟨i₀, ⟨ψC⟩⟩ := hC
    have hi₀_fr : Module.finrank ℝ (D i₀) = 2 := by
      rw [ψC.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
    have hm1 : m = 1 := by
      rw [← Fintype.card_fin m, Fintype.card_eq_one_iff]
      refine ⟨i₀, fun j ↦ ?_⟩
      by_contra hj
      have hle := Finset.add_le_sum (f := fun k : Fin m ↦ Module.finrank ℝ (D k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) (Finset.mem_univ j) (Ne.symm hj)
      have hjp := hfr_pos j; omega
    subst hm1
    have hi₀0 : i₀ = 0 := Subsingleton.elim i₀ 0
    subst hi₀0
    let piOneEquiv : (∀ i : Fin 1, D i) ≃ₐ[ℝ] D 0 :=
      { toFun := fun f ↦ f 0, invFun := fun d ↦ Fin.cases d (fun i ↦ Fin.elim0 i),
        left_inv := fun f ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    let ψS : ↥S ≃ₐ[ℝ] ℂ := (φ.trans piOneEquiv).trans ψC
    have hEB := hA.satisfiesExistentialConditionB hB
    have hmul0 : ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := by
      have hu_id : IsIdempotentElem (u : A) := congrArg Subtype.val (mul_one u)
      have hcube : ∀ a ∈ N, a * a * a = 0 :=
        fun a ha ↦ lemma_1_1_of_existentialConditionB hEB (Or.inr ha) (hNnil.isElemNilpotent ha)
      have htriple := triple_mul_eq_zero_of_cube_eq_zero (two_ne_zero : (2 : ℝ) ≠ 0)
        (by norm_num : (3 : ℝ) ≠ 0) hNcomm hcube
      have hsq : ∀ x ∈ N, x * x = 0 := by
        intro x₀ hx₀; by_contra hx₀_ne
        have hid_cases : ∀ f ∈ S, IsIdempotentElem f → f = 0 ∨ f = (u : A) := by
          intro f hfS hf_id
          have hf_sq : ψS ⟨f, hfS⟩ * ψS ⟨f, hfS⟩ = ψS ⟨f, hfS⟩ := by
            rw [← map_mul]; exact congrArg ψS (Subtype.ext hf_id.eq)
          rcases mul_eq_zero.mp (show ψS ⟨f, hfS⟩ * (ψS ⟨f, hfS⟩ - 1) = 0 by
            linear_combination hf_sq) with h0 | h1
          · exact Or.inl (congrArg Subtype.val (ψS.injective (by simpa using h0)))
          · have h1' : ψS ⟨f, hfS⟩ = 1 := sub_eq_zero.mp h1
            exact Or.inr (congrArg Subtype.val (ψS.injective (h1'.trans (map_one ψS).symm)))
        have hwit : ∀ a ∈ N,
            innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
              peirceCorner (u : A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
          intro a ha
          obtain ⟨f, hfS, hf_id, heq⟩ := satisfiesExistentialConditionB_iff.mp hEB a
          have hx₀_p := mem_peirceCorner_of_inter_eq heq
            (by rw [← mul_assoc a x₀ x₀, htriple a ha x₀ hx₀ x₀ hx₀, zero_mul])
            (Set.mem_union_right _ (mul_self_mem_sqSet hx₀))
          rcases hid_cases f hfS hf_id with hf0 | hfu
          · obtain ⟨hl, _⟩ := (mem_peirceCorner_iff_mul_eq hf_id).mp hx₀_p
            rw [hf0, zero_mul] at hl; exact False.elim (hx₀_ne hl.symm)
          · rwa [hfu] at heq
        have hu_left : ∀ y ∈ N, (u : A) * (y * y) = y * y := fun y hy ↦
          ((mem_peirceCorner_iff_mul_eq hu_id).mp (mem_peirceCorner_of_inter_eq
            (hwit x₀ hx₀) (by rw [← mul_assoc x₀ y y, htriple x₀ hx₀ y hy y hy, zero_mul])
            (Set.mem_union_right _ (mul_self_mem_sqSet hy)))).1
        have hu_ann : ∀ a ∈ N, a * (u : A) * a = 0 := fun a ha ↦
          quad_ann_of_inter_eq (hwit a ha) (self_mem_peirceCorner hu_id)
            (Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨(u : A), u.prop, hu_id.eq⟩))
        exact hx₀_ne (comm_nilradical_sq_eq_zero (two_ne_zero : (2 : ℝ) ≠ 0) hN2 hNcomm
          hu_left hu_ann x₀ hx₀ x₀ hx₀)
      exact polarize_mul_eq_zero_of_sq_eq_zero (two_ne_zero : (2 : ℝ) ≠ 0) hNcomm hsq
    exact ⟨hmul0, Or.inl ⟨u, hul, hur, ⟨ψS⟩⟩⟩
  · have hall1 : ∀ i : Fin m, Nonempty (D i ≃ₐ[ℝ] ℝ) ∧ Module.finrank ℝ (D i) = 1 := fun i ↦ by
      rcases hfr_D_cases i with hR | ⟨hCi, _⟩ | ⟨_, hHi⟩
      · exact hR
      · exact False.elim (hC ⟨i, hCi⟩)
      · have hle := Finset.single_le_sum (f := fun j : Fin m ↦ Module.finrank ℝ (D j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    have hm2 : m = 2 := by
      have h1 : (∑ i : Fin m, Module.finrank ℝ (D i)) = m := by simp_rw [(hall1 _).2]; simp
      omega
    subst hm2
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hspan_S : Submodule.span ℝ ({e 0, e 1} : Set A) = S.toSubmodule := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | rfl) <;> [exact (he_props 0).1; exact (he_props 1).1]
      · intro s hs
        let sS : ↥S := ⟨s, hs⟩
        obtain ⟨ψ₀⟩ := (hall1 0).1; obtain ⟨ψ₁⟩ := (hall1 1).1
        obtain ⟨hi₀S, hφ₀⟩ := he_single 0; obtain ⟨hi₁S, hφ₁⟩ := he_single 1
        let c₀ : ℝ := ψ₀ (φ sS 0); let c₁ : ℝ := ψ₁ (φ sS 1)
        have hd₀ : φ sS 0 = c₀ • (1 : D 0) :=
          ψ₀.injective (by rw [map_smul, map_one, smul_eq_mul, mul_one])
        have hd₁ : φ sS 1 = c₁ • (1 : D 1) :=
          ψ₁.injective (by rw [map_smul, map_one, smul_eq_mul, mul_one])
        have hs_eq : sS = c₀ • ⟨e 0, hi₀S⟩ + c₁ • ⟨e 1, hi₁S⟩ := by
          apply φ.injective; rw [map_add, map_smul, map_smul, hφ₀, hφ₁]
          ext j; fin_cases j <;> simp [hd₀, hd₁]
        rw [show s = c₀ • e 0 + c₁ • e 1 from congrArg Subtype.val hs_eq]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    obtain ⟨hcompl, hmul0, hbasis⟩ :=
      theorem_2_forward_split (two_ne_zero : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)
        hN2 hNcomm hNnil hSN (hA.satisfiesExistentialConditionB hB)
        (he_props 0).1 (he_props 1).1 (he_props 0).2.1 (he_props 1).2.1
        (he_props 0).2.2 (he_props 1).2.2 (horth h01) (horth h01.symm) hspan_S
    exact ⟨hmul0, Or.inr ⟨e 0, (he_props 0).1, e 1, (he_props 1).1, (he_props 0).2.1,
      (he_props 1).2.1, (he_props 0).2.2, (he_props 1).2.2, horth h01, horth h01.symm, hspan_S,
      hcompl, hbasis⟩⟩

end CodimTwoForward

end Papers.arxiv_2310_11519
