module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Anti-Latin Squares, Unique Decodability, Adaptive-Active Secrecy, and Extremal Bounds

This module formalizes the theory of anti-Latin squares and non-linear anti-Latin network codes
over $\mathbb{Z}_d$ from Masahito Hayashi, *"Secure network coding with adaptive and active
attack"* (`arXiv:2311.10297v1`):

1. **Anti-Latin squares and concrete $3 \times 3$ and $4 \times 4$ constructions**:
   - `IsAntiLatinSquare`: duplicate elements in every row and every column, characterization by
     row/column non-injectivity (`isAntiLatinSquare_iff_not_injective`), and incompatibility with
     `IsLatinRectangle` and `IsLatinSquare`.
   - `antiLatinExample3A`, `antiLatinExample3B` on `ZMod 3` and `antiLatinExample4A`,
     `antiLatinExample4B` on `ZMod 4`, with proofs that all four are anti-Latin squares and that
     each pair defines a bijective joint superposition map `antiLatinJointMap`.
2. **Anti-Latin codes and the unique decodability criterion**:
   - First-layer encoder `antiLatinY1`, `antiLatinY2` and intermediate-node outputs `antiLatinY3`,
     `antiLatinY4`, `antiLatinCodeOutput`.
   - `IsAntiLatinDecodable`, fiber-image sets `antiLatinXi`, and the exact disjointness criterion
     `isAntiLatinDecodable_iff_disjoint_antiLatinXi` and
     `isAntiLatinDecodable_iff_inter_antiLatinXi_eq_empty`.
   - Sufficient condition `isAntiLatinDecodable_of_injective_antiLatinJointMap` and impossibility
     for $d = 2$ (`antiLatinSquare_zmod_two_eq_const`,
     `not_exists_isAntiLatinDecodable_zmod_two`).
3. **Existence of decodable anti-Latin codes for all $d > 2$**:
   - Explicit involutive adjacent-swap construction `antiLatinGeneralA`, `antiLatinGeneralB` for
     all $d \ge 4$, combined with the $d = 3$ example to prove
     `exists_isAntiLatinSquare_and_injective_of_two_lt` and
     `exists_isAntiLatinSquare_and_isAntiLatinDecodable_of_two_lt`.
4. **Imperfect secrecy under adaptive and active attacks**:
   - `AntiLatinAdaptiveActiveAttack`, `antiLatinFirstObs`, `antiLatinModifiedInputs`,
     `antiLatinSecondObs`, and `antiLatinAdaptiveActiveObs`.
   - Collision on every first-layer observation (`exists_ne_message_eq_antiLatinAdaptiveActiveObs`),
     non-existence of a deterministic message recovery map
     (`not_exists_recovery_antiLatinAdaptiveActiveObs`), strict base-$2$ mutual-information bound
     `antiLatinAdaptiveActiveObs_mutualInfo_div_log_two_lt`, and the existence of a decodable and
     adaptive-active imperfectly secret anti-Latin code for every $d > 2$.
5. **Mutually decodable and mutually one-to-one families and multi-channel relay networks**:
   - `antiLatinFinset`, `IsMutuallyDecodable`, `IsMutuallyOneToOne`, `maxMutuallyDecodableCard`
     ($A(d)$), and `maxMutuallyOneToOneCard` ($B(d)$).
   - `IsMutuallyOneToOne.isMutuallyDecodable`,
     `maxMutuallyOneToOneCard_le_maxMutuallyDecodableCard`,
     `maxMutuallyDecodableCard_two`, `maxMutuallyOneToOneCard_two`,
     `two_le_maxMutuallyOneToOneCard_of_two_lt`, `two_le_maxMutuallyDecodableCard_of_two_lt`, and
     multi-channel decodability and adaptive-active imperfect secrecy
     (`AntiLatinMultiChannelAttack`, `antiLatinMultiChannelObs`).

## Main declarations

- `Papers.arxiv_2311_10297.IsAntiLatinSquare`
- `Papers.arxiv_2311_10297.antiLatinExample3A`, `Papers.arxiv_2311_10297.antiLatinExample3B`
- `Papers.arxiv_2311_10297.antiLatinExample4A`, `Papers.arxiv_2311_10297.antiLatinExample4B`
- `Papers.arxiv_2311_10297.antiLatinJointMap`,
  `Papers.arxiv_2311_10297.injective_antiLatinJointMap_iff_areOrthogonalArrays`,
  `Papers.arxiv_2311_10297.IsAntiLatinDecodable`
- `Papers.arxiv_2311_10297.antiLatinXi`,
  `Papers.arxiv_2311_10297.isAntiLatinDecodable_iff_disjoint_antiLatinXi`
- `Papers.arxiv_2311_10297.not_exists_isAntiLatinDecodable_zmod_two`
- `Papers.arxiv_2311_10297.exists_isAntiLatinSquare_and_isAntiLatinDecodable_of_two_lt`
- `Papers.arxiv_2311_10297.AntiLatinAdaptiveActiveAttack`,
  `Papers.arxiv_2311_10297.antiLatinAdaptiveActiveObs`
- `Papers.arxiv_2311_10297.exists_ne_message_eq_antiLatinAdaptiveActiveObs`,
  `Papers.arxiv_2311_10297.not_exists_recovery_antiLatinAdaptiveActiveObs`,
  `Papers.arxiv_2311_10297.antiLatinAdaptiveActiveObs_mutualInfo_div_log_two_lt`
- `Papers.arxiv_2311_10297.antiLatinFinset`,
  `Papers.arxiv_2311_10297.IsMutuallyDecodable`,
  `Papers.arxiv_2311_10297.IsMutuallyOneToOne`,
  `Papers.arxiv_2311_10297.maxMutuallyDecodableCard`,
  `Papers.arxiv_2311_10297.maxMutuallyOneToOneCard`,
  `Papers.arxiv_2311_10297.mols_prime_pow_max_size`
- `Papers.arxiv_2311_10297.AntiLatinMultiChannelAttack`,
  `Papers.arxiv_2311_10297.antiLatinMultiChannelObs`,
  `Papers.arxiv_2311_10297.exists_nonvacuous_mutuallyDecodable_multiChannel`

## Source correspondence

- `\Label{S4}`, `\Label{e21}` (lines 511–551): `IsAntiLatinSquare`,
  `isAntiLatinSquare_iff_not_injective`, `IsAntiLatinSquare.not_isLatinSquare`,
  `injective_antiLatinJointMap_iff_areOrthogonalArrays`,
  `antiLatinExample3A`, `antiLatinExample3B`, `antiLatinExample4A`, `antiLatinExample4B`,
  `isAntiLatinSquare_antiLatinExample3A`, `isAntiLatinSquare_antiLatinExample3B`,
  `isAntiLatinSquare_antiLatinExample4A`, `isAntiLatinSquare_antiLatinExample4B`,
  `bijective_antiLatinJointMap_example3`, `bijective_antiLatinJointMap_example4`.
- `\Label{Eq2T}`, `\Label{BNU}` (lines 553–593): `antiLatinY1`, `antiLatinY2`, `antiLatinY3`,
  `antiLatinY4`, `antiLatinCodeOutput`, `IsAntiLatinDecodable`, `antiLatinXi`,
  `isAntiLatinDecodable_iff_disjoint_antiLatinXi`,
  `isAntiLatinDecodable_iff_inter_antiLatinXi_eq_empty`,
  `isAntiLatinDecodable_of_injective_antiLatinJointMap`,
  `antiLatinSquare_zmod_two_eq_const`, `not_exists_isAntiLatinDecodable_zmod_two`.
- `\Label{TT}` (lines 595–599): `antiLatinGeneralA`, `antiLatinGeneralB`,
  `isAntiLatinSquare_antiLatinGeneralA`, `isAntiLatinSquare_antiLatinGeneralB`,
  `bijective_antiLatinJointMap_general`,
  `exists_isAntiLatinSquare_and_injective_of_two_lt`,
  `exists_isAntiLatinSquare_and_isAntiLatinDecodable_of_two_lt`.
- `\Label{S6}`, `\Label{S5}` (lines 627–637, 672–693): `AntiLatinAdaptiveActiveAttack`,
  `antiLatinFirstObs`, `antiLatinModifiedInputs`, `antiLatinSecondObs`,
  `antiLatinAdaptiveActiveObs`, `exists_ne_message_eq_antiLatinAdaptiveActiveObs`,
  `not_exists_recovery_antiLatinAdaptiveActiveObs`,
  `antiLatinAdaptiveActiveObs_mutualInfo_div_log_two_lt`,
  `exists_decodable_and_adaptiveActive_secure_antiLatin_of_two_lt`.
- `\Label{S11}` (lines 1021–1071): `antiLatinFinset`, `IsMutuallyDecodable`,
  `IsMutuallyOneToOne`, `maxMutuallyDecodableCard`, `maxMutuallyOneToOneCard`,
  `IsMutuallyOneToOne.isMutuallyDecodable`,
  `maxMutuallyOneToOneCard_le_maxMutuallyDecodableCard`,
  `maxMutuallyDecodableCard_two`, `maxMutuallyOneToOneCard_two`,
  `two_le_maxMutuallyOneToOneCard_of_two_lt`, `two_le_maxMutuallyDecodableCard_of_two_lt`,
  `mols_prime_pow_max_size`,
  `AntiLatinMultiChannelAttack`, `antiLatinMultiChannelObs`,
  `not_exists_recovery_antiLatinMultiChannelObs`,
  `antiLatinMultiChannelObs_mutualInfo_div_log_two_lt`,
  `exists_nonvacuous_mutuallyDecodable_multiChannel`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2311_10297

/-! ### 1. Anti-Latin Squares and Concrete $3 \times 3$ and $4 \times 4$ Examples -/

/-- A square array `a : α → α → α` is an anti-Latin square when every row `a i` contains at least
two distinct column indices with identical entries and every column `fun i ↦ a i j` contains at
least two distinct row indices with identical entries. -/
def IsAntiLatinSquare {α : Type*} (a : α → α → α) : Prop :=
  (∀ i : α, ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ a i j₁ = a i j₂) ∧
    (∀ j : α, ∃ i₁ i₂ : α, i₁ ≠ i₂ ∧ a i₁ j = a i₂ j)

/-- Definitional unfolding of `IsAntiLatinSquare`. -/
lemma isAntiLatinSquare_def {α : Type*} (a : α → α → α) :
    IsAntiLatinSquare a =
      ((∀ i : α, ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ a i j₁ = a i j₂) ∧
        (∀ j : α, ∃ i₁ i₂ : α, i₁ ≠ i₂ ∧ a i₁ j = a i₂ j)) := rfl

/-- Characterization of `IsAntiLatinSquare` by duplicate entries in every row and every column. -/
@[simp, grind =]
lemma isAntiLatinSquare_iff {α : Type*} {a : α → α → α} :
    IsAntiLatinSquare a ↔
      (∀ i : α, ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ a i j₁ = a i j₂) ∧
        (∀ j : α, ∃ i₁ i₂ : α, i₁ ≠ i₂ ∧ a i₁ j = a i₂ j) :=
  Iff.rfl

/-- Decidability of `IsAntiLatinSquare` on a finite type with decidable equality. -/
instance instDecidableIsAntiLatinSquare {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → α → α) : Decidable (IsAntiLatinSquare a) :=
  inferInstanceAs <| Decidable
    ((∀ i : α, ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ a i j₁ = a i j₂) ∧
      (∀ j : α, ∃ i₁ i₂ : α, i₁ ≠ i₂ ∧ a i₁ j = a i₂ j))

/-- Every row of an anti-Latin square has duplicate entries. -/
theorem IsAntiLatinSquare.row_duplicate {α : Type*} {a : α → α → α}
    (ha : IsAntiLatinSquare a) (i : α) :
    ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ a i j₁ = a i j₂ :=
  ha.1 i

/-- Every column of an anti-Latin square has duplicate entries. -/
theorem IsAntiLatinSquare.col_duplicate {α : Type*} {a : α → α → α}
    (ha : IsAntiLatinSquare a) (j : α) :
    ∃ i₁ i₂ : α, i₁ ≠ i₂ ∧ a i₁ j = a i₂ j :=
  ha.2 j

/-- An array `a : α → α → α` is an anti-Latin square if and only if no row of `a` is injective and
no column of `a` is injective. -/
theorem isAntiLatinSquare_iff_not_injective {α : Type*} {a : α → α → α} :
    IsAntiLatinSquare a ↔
      (∀ i : α, ¬ Function.Injective (a i)) ∧
        (∀ j : α, ¬ Function.Injective (fun i ↦ a i j)) := by
  have hnot_inj : ∀ f : α → α, (∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ f x₁ = f x₂) ↔ ¬ Function.Injective f := by
    intro f
    unfold Function.Injective
    push Not
    exact ⟨fun ⟨x₁, x₂, hne, heq⟩ ↦ ⟨x₁, x₂, heq, hne⟩,
      fun ⟨x₁, x₂, heq, hne⟩ ↦ ⟨x₁, x₂, hne, heq⟩⟩
  simp_rw [isAntiLatinSquare_iff, hnot_inj]

/-- No row of an anti-Latin square is injective. -/
theorem IsAntiLatinSquare.row_not_injective {α : Type*} {a : α → α → α}
    (ha : IsAntiLatinSquare a) (i : α) : ¬ Function.Injective (a i) :=
  (isAntiLatinSquare_iff_not_injective.mp ha).1 i

/-- No column of an anti-Latin square is injective. -/
theorem IsAntiLatinSquare.col_not_injective {α : Type*} {a : α → α → α}
    (ha : IsAntiLatinSquare a) (j : α) : ¬ Function.Injective (fun i ↦ a i j) :=
  (isAntiLatinSquare_iff_not_injective.mp ha).2 j

/-- The transpose of an anti-Latin square is an anti-Latin square. -/
theorem IsAntiLatinSquare.transpose {α : Type*} {a : α → α → α}
    (ha : IsAntiLatinSquare a) : IsAntiLatinSquare (fun i j ↦ a j i) :=
  ⟨ha.2, ha.1⟩

/-- On a nonempty carrier `α`, the existence of an anti-Latin square implies that `α` is
nontrivial. -/
theorem IsAntiLatinSquare.nontrivial {α : Type*} [Nonempty α] {a : α → α → α}
    (ha : IsAntiLatinSquare a) : Nontrivial α := by
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨j₁, j₂, hne, _⟩ := ha.1 i
  exact ⟨⟨j₁, j₂, hne⟩⟩

/-- On a nonempty carrier `α`, an anti-Latin square is never a Latin rectangle. -/
theorem IsAntiLatinSquare.not_isLatinRectangle {α : Type*} [Nonempty α] {a : α → α → α}
    (ha : IsAntiLatinSquare a) : ¬ IsLatinRectangle a := by
  obtain ⟨i⟩ := ‹Nonempty α›
  intro hL
  exact ha.row_not_injective i (hL.row_injective i)

/-- On a nonempty carrier `α`, an anti-Latin square is never a Latin square. -/
theorem IsAntiLatinSquare.not_isLatinSquare {α : Type*} [Nonempty α] {a : α → α → α}
    (ha : IsAntiLatinSquare a) : ¬ IsLatinSquare a :=
  fun hL ↦ ha.not_isLatinRectangle hL.isLatinRectangle

/-- Joint superposition map `(i, j) ↦ (a i j, b i j)` of a pair of square arrays `a, b`. -/
def antiLatinJointMap {α : Type*} (a b : α → α → α) (p : α × α) : α × α :=
  (a p.1 p.2, b p.1 p.2)

/-- Definitional unfolding of `antiLatinJointMap`. -/
lemma antiLatinJointMap_def {α : Type*} (a b : α → α → α) (p : α × α) :
    antiLatinJointMap a b p = (a p.1 p.2, b p.1 p.2) := rfl

/-- Evaluating `antiLatinJointMap a b` at `(i, j)` returns `(a i j, b i j)`. -/
@[simp, grind =]
lemma antiLatinJointMap_apply {α : Type*} (a b : α → α → α) (i j : α) :
    antiLatinJointMap a b (i, j) = (a i j, b i j) := rfl

/-- Injectivity of `antiLatinJointMap a b` is symmetric in `a` and `b`. -/
theorem injective_antiLatinJointMap_comm {α : Type*} {a b : α → α → α} :
    Function.Injective (antiLatinJointMap a b) ↔ Function.Injective (antiLatinJointMap b a) := by
  refine ⟨fun h p q hpq ↦ h ?_, fun h p q hpq ↦ h ?_⟩ <;>
    exact Prod.ext (Prod.ext_iff.mp hpq).2 (Prod.ext_iff.mp hpq).1

/-- On a finite carrier `α`, injectivity of `antiLatinJointMap a b` is equivalent to
`AreOrthogonalArrays a b`. -/
theorem injective_antiLatinJointMap_iff_areOrthogonalArrays {α : Type*} [Finite α]
    {a b : α → α → α} :
    Function.Injective (antiLatinJointMap a b) ↔ AreOrthogonalArrays a b :=
  areOrthogonalArrays_iff_injective.symm

/-- On a nonempty carrier, no anti-Latin square has an injective joint superposition map with
itself. -/
theorem IsAntiLatinSquare.not_injective_antiLatinJointMap_self {α : Type*} [Nonempty α]
    {a : α → α → α} (ha : IsAntiLatinSquare a) :
    ¬ Function.Injective (antiLatinJointMap a a) := by
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨j₁, j₂, hne, heq⟩ := ha.1 i
  intro hinj
  have hpair : antiLatinJointMap a a (i, j₁) = antiLatinJointMap a a (i, j₂) :=
    Prod.ext heq heq
  exact hne (Prod.ext_iff.mp (hinj hpair)).2

/-- First $3 \times 3$ anti-Latin square over `ZMod 3`:
$\begin{pmatrix} 0 & 1 & 0 \\ 1 & 1 & 2 \\ 0 & 2 & 2 \end{pmatrix}$. -/
def antiLatinExample3A : ZMod 3 → ZMod 3 → ZMod 3 :=
  ![![0, 1, 0], ![1, 1, 2], ![0, 2, 2]]

/-- Second $3 \times 3$ anti-Latin square over `ZMod 3`:
$\begin{pmatrix} 0 & 2 & 2 \\ 0 & 1 & 0 \\ 1 & 1 & 2 \end{pmatrix}$. -/
def antiLatinExample3B : ZMod 3 → ZMod 3 → ZMod 3 :=
  ![![0, 2, 2], ![0, 1, 0], ![1, 1, 2]]

/-- First $4 \times 4$ anti-Latin square over `ZMod 4`:
$\begin{pmatrix} 0 & 1 & 3 & 3 \\ 0 & 1 & 2 & 0 \\ 1 & 1 & 2 & 3 \\ 0 & 2 & 2 & 3 \end{pmatrix}$. -/
def antiLatinExample4A : ZMod 4 → ZMod 4 → ZMod 4 :=
  ![![0, 1, 3, 3], ![0, 1, 2, 0], ![1, 1, 2, 3], ![0, 2, 2, 3]]

/-- Second $4 \times 4$ anti-Latin square over `ZMod 4`:
$\begin{pmatrix} 0 & 0 & 1 & 0 \\ 1 & 1 & 1 & 2 \\ 3 & 2 & 2 & 2 \\ 3 & 0 & 3 & 3 \end{pmatrix}$. -/
def antiLatinExample4B : ZMod 4 → ZMod 4 → ZMod 4 :=
  ![![0, 0, 1, 0], ![1, 1, 1, 2], ![3, 2, 2, 2], ![3, 0, 3, 3]]

/-- The $3 \times 3$ matrix `antiLatinExample3A` is an anti-Latin square. -/
theorem isAntiLatinSquare_antiLatinExample3A : IsAntiLatinSquare antiLatinExample3A := by
  decide

/-- The $3 \times 3$ matrix `antiLatinExample3B` is an anti-Latin square. -/
theorem isAntiLatinSquare_antiLatinExample3B : IsAntiLatinSquare antiLatinExample3B := by
  decide

/-- The $4 \times 4$ matrix `antiLatinExample4A` is an anti-Latin square. -/
theorem isAntiLatinSquare_antiLatinExample4A : IsAntiLatinSquare antiLatinExample4A := by
  decide

/-- The $4 \times 4$ matrix `antiLatinExample4B` is an anti-Latin square. -/
theorem isAntiLatinSquare_antiLatinExample4B : IsAntiLatinSquare antiLatinExample4B := by
  decide

/-- The joint superposition map `(y₁, y₂) ↦ (antiLatinExample3A y₁ y₂, antiLatinExample3B y₁ y₂)`
is injective on `ZMod 3 × ZMod 3`. -/
theorem injective_antiLatinJointMap_example3 :
    Function.Injective (antiLatinJointMap antiLatinExample3A antiLatinExample3B) := by
  decide

/-- The joint superposition map `(y₁, y₂) ↦ (antiLatinExample3A y₁ y₂, antiLatinExample3B y₁ y₂)`
is bijective on `ZMod 3 × ZMod 3`. -/
theorem bijective_antiLatinJointMap_example3 :
    Function.Bijective (antiLatinJointMap antiLatinExample3A antiLatinExample3B) :=
  Finite.injective_iff_bijective.mp injective_antiLatinJointMap_example3

/-- The joint superposition map `(y₁, y₂) ↦ (antiLatinExample4A y₁ y₂, antiLatinExample4B y₁ y₂)`
is injective on `ZMod 4 × ZMod 4`. -/
theorem injective_antiLatinJointMap_example4 :
    Function.Injective (antiLatinJointMap antiLatinExample4A antiLatinExample4B) := by
  decide

/-- The joint superposition map `(y₁, y₂) ↦ (antiLatinExample4A y₁ y₂, antiLatinExample4B y₁ y₂)`
is bijective on `ZMod 4 × ZMod 4`. -/
theorem bijective_antiLatinJointMap_example4 :
    Function.Bijective (antiLatinJointMap antiLatinExample4A antiLatinExample4B) :=
  Finite.injective_iff_bijective.mp injective_antiLatinJointMap_example4

/-! ### 2. Anti-Latin Codes and the Unique Decodability Criterion -/

/-- First-layer edge `e(1)` encoding `Y₁(m, l) = l` in the one-hop relay network over `ZMod d`. -/
def antiLatinY1 {d : ℕ} (_m l : ZMod d) : ZMod d := l

/-- Definitional unfolding of `antiLatinY1`. -/
@[simp, grind =]
lemma antiLatinY1_apply {d : ℕ} (m l : ZMod d) : antiLatinY1 m l = l := rfl

/-- First-layer edge `e(2)` encoding `Y₂(m, l) = m + l` in the one-hop relay network over
`ZMod d`. -/
def antiLatinY2 {d : ℕ} (m l : ZMod d) : ZMod d := m + l

/-- Definitional unfolding of `antiLatinY2`. -/
@[simp, grind =]
lemma antiLatinY2_apply {d : ℕ} (m l : ZMod d) : antiLatinY2 m l = m + l := rfl

/-- Second-layer edge `e(3)` output `Y₃(m, l) = a l (m + l)` of the anti-Latin code at the
intermediate node. -/
def antiLatinY3 {d : ℕ} (a : ZMod d → ZMod d → ZMod d) (m l : ZMod d) : ZMod d :=
  a l (m + l)

/-- Definitional unfolding of `antiLatinY3`. -/
@[simp, grind =]
lemma antiLatinY3_apply {d : ℕ} (a : ZMod d → ZMod d → ZMod d) (m l : ZMod d) :
    antiLatinY3 a m l = a l (m + l) := rfl

/-- Second-layer edge `e(4)` output `Y₄(m, l) = b l (m + l)` of the anti-Latin code at the
intermediate node. -/
def antiLatinY4 {d : ℕ} (b : ZMod d → ZMod d → ZMod d) (m l : ZMod d) : ZMod d :=
  b l (m + l)

/-- Definitional unfolding of `antiLatinY4`. -/
@[simp, grind =]
lemma antiLatinY4_apply {d : ℕ} (b : ZMod d → ZMod d → ZMod d) (m l : ZMod d) :
    antiLatinY4 b m l = b l (m + l) := rfl

/-- Joint second-layer output `(Y₃, Y₄) = (a l (m + l), b l (m + l))` received at the destination
node of the one-hop relay network. -/
def antiLatinCodeOutput {d : ℕ} (a b : ZMod d → ZMod d → ZMod d) (m l : ZMod d) :
    ZMod d × ZMod d :=
  (a l (m + l), b l (m + l))

/-- Definitional unfolding of `antiLatinCodeOutput`. -/
@[simp, grind =]
lemma antiLatinCodeOutput_apply {d : ℕ} (a b : ZMod d → ZMod d → ZMod d) (m l : ZMod d) :
    antiLatinCodeOutput a b m l = (a l (m + l), b l (m + l)) := rfl

/-- The anti-Latin code defined by a pair of matrices `a, b : ZMod d → ZMod d → ZMod d` is uniquely
decodable when there exists a decoder `ψ : ZMod d × ZMod d → ZMod d` recovering the message `m`
from `(a l (m + l), b l (m + l))` for every message `m` and scramble value `l`. -/
def IsAntiLatinDecodable {d : ℕ} (a b : ZMod d → ZMod d → ZMod d) : Prop :=
  ∃ ψ : ZMod d × ZMod d → ZMod d, ∀ m l : ZMod d, ψ (a l (m + l), b l (m + l)) = m

/-- Definitional unfolding of `IsAntiLatinDecodable`. -/
lemma isAntiLatinDecodable_def {d : ℕ} (a b : ZMod d → ZMod d → ZMod d) :
    IsAntiLatinDecodable a b =
      (∃ ψ : ZMod d × ZMod d → ZMod d, ∀ m l : ZMod d, ψ (a l (m + l), b l (m + l)) = m) := rfl

/-- Characterization of `IsAntiLatinDecodable` by existence of a zero-error decoder `ψ`. -/
@[simp, grind =]
lemma isAntiLatinDecodable_iff {d : ℕ} {a b : ZMod d → ZMod d → ZMod d} :
    IsAntiLatinDecodable a b ↔
      ∃ ψ : ZMod d × ZMod d → ZMod d, ∀ m l : ZMod d, ψ (a l (m + l), b l (m + l)) = m :=
  Iff.rfl

/-- Unique decodability of the anti-Latin code `(a, b)` is equivalent to injectivity of the
second-layer output `(a l (m + l), b l (m + l))` in the message `m`. -/
theorem isAntiLatinDecodable_iff_injective {d : ℕ} {a b : ZMod d → ZMod d → ZMod d} :
    IsAntiLatinDecodable a b ↔
      ∀ m m' l l' : ZMod d,
        a l (m + l) = a l' (m' + l') → b l (m + l) = b l' (m' + l') → m = m' := by
  refine ⟨fun ⟨ψ, hψ⟩ m m' l l' ha hb ↦ ?_, fun hinj ↦ ?_⟩
  · rw [← hψ m l, ← hψ m' l', ha, hb]
  · classical
    refine ⟨fun z ↦ if h : ∃ m l : ZMod d, a l (m + l) = z.1 ∧ b l (m + l) = z.2 then
        h.choose else 0, fun m l ↦ ?_⟩
    dsimp only
    have hex : ∃ m' l' : ZMod d, a l' (m' + l') = a l (m + l) ∧ b l' (m' + l') = b l (m + l) :=
      ⟨m, l, rfl, rfl⟩
    rw [dite_eq_left hex]
    obtain ⟨l', ha', hb'⟩ := hex.choose_spec
    exact hinj hex.choose m l' l ha' hb'

/-- Decidability of `IsAntiLatinDecodable` for positive `d`. -/
instance instDecidableIsAntiLatinDecodable {d : ℕ} [NeZero d]
    (a b : ZMod d → ZMod d → ZMod d) : Decidable (IsAntiLatinDecodable a b) :=
  decidable_of_iff
    (∀ m m' l l' : ZMod d,
      a l (m + l) = a l' (m' + l') → b l (m + l) = b l' (m' + l') → m = m')
    isAntiLatinDecodable_iff_injective.symm

/-- Unique decodability of `(a, b)` is symmetric in the two second-layer matrices `a` and `b`. -/
theorem IsAntiLatinDecodable.symm {d : ℕ} {a b : ZMod d → ZMod d → ZMod d}
    (h : IsAntiLatinDecodable a b) : IsAntiLatinDecodable b a := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨fun p ↦ ψ (p.2, p.1), fun m l ↦ hψ m l⟩

/-- Symmetry equivalence for `IsAntiLatinDecodable`. -/
theorem isAntiLatinDecodable_comm {d : ℕ} {a b : ZMod d → ZMod d → ZMod d} :
    IsAntiLatinDecodable a b ↔ IsAntiLatinDecodable b a :=
  ⟨IsAntiLatinDecodable.symm, IsAntiLatinDecodable.symm⟩

/-- The set $\Xi_{z, m}(\varphi^{(3)}, \varphi^{(4)}) =
\varphi^{(4)}(\{(l, l + m) \mid \varphi^{(3)}(l, l + m) = z\})$ of possible values on the second
output edge given message $m$ and first output value $z$. -/
def antiLatinXi {d : ℕ} (φ3 φ4 : ZMod d → ZMod d → ZMod d) (z m : ZMod d) : Set (ZMod d) :=
  (fun p : ZMod d × ZMod d ↦ φ4 p.1 p.2) ''
    {p : ZMod d × ZMod d | ∃ l : ZMod d, p = (l, l + m) ∧ φ3 l (l + m) = z}

/-- Definitional unfolding of `antiLatinXi`. -/
lemma antiLatinXi_def {d : ℕ} (φ3 φ4 : ZMod d → ZMod d → ZMod d) (z m : ZMod d) :
    antiLatinXi φ3 φ4 z m =
      (fun p : ZMod d × ZMod d ↦ φ4 p.1 p.2) ''
        {p : ZMod d × ZMod d | ∃ l : ZMod d, p = (l, l + m) ∧ φ3 l (l + m) = z} := rfl

/-- Membership characterization for `antiLatinXi φ3 φ4 z m`. -/
@[simp, grind =]
lemma mem_antiLatinXi_iff {d : ℕ} {φ3 φ4 : ZMod d → ZMod d → ZMod d} {z m y : ZMod d} :
    y ∈ antiLatinXi φ3 φ4 z m ↔ ∃ l : ZMod d, φ3 l (l + m) = z ∧ φ4 l (l + m) = y := by
  rw [antiLatinXi_def, Set.mem_image]
  refine ⟨?_, fun ⟨l, h3, h4⟩ ↦ ⟨(l, l + m), ⟨l, rfl, h3⟩, h4⟩⟩
  rintro ⟨_, ⟨l, rfl, h3⟩, h4⟩
  exact ⟨l, h3, h4⟩

/-- Fiber-disjointness criterion for unique decodability of an anti-Latin code:
`IsAntiLatinDecodable φ3 φ4` holds if and only if `antiLatinXi φ3 φ4 z m` and
`antiLatinXi φ3 φ4 z m'` are disjoint for all distinct messages `m ≠ m'` and every `z : ZMod d`. -/
theorem isAntiLatinDecodable_iff_disjoint_antiLatinXi {d : ℕ}
    {φ3 φ4 : ZMod d → ZMod d → ZMod d} :
    IsAntiLatinDecodable φ3 φ4 ↔
      ∀ m m' z : ZMod d, m ≠ m' → Disjoint (antiLatinXi φ3 φ4 z m) (antiLatinXi φ3 φ4 z m') := by
  rw [isAntiLatinDecodable_iff_injective]
  refine ⟨fun hinj m m' z hne ↦ Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_,
    fun hdisj m m' l l' h3 h4 ↦ ?_⟩
  · obtain ⟨l, hl3, hl4⟩ := mem_antiLatinXi_iff.mp hy1
    obtain ⟨l', hl3', hl4'⟩ := mem_antiLatinXi_iff.mp hy2
    rw [add_comm l m] at hl3 hl4
    rw [add_comm l' m'] at hl3' hl4'
    exact hne (hinj m m' l l' (hl3.trans hl3'.symm) (hl4.trans hl4'.symm))
  · by_contra hne
    have hd := hdisj m m' (φ3 l (m + l)) hne
    have hy1 : φ4 l (m + l) ∈ antiLatinXi φ3 φ4 (φ3 l (m + l)) m :=
      mem_antiLatinXi_iff.mpr ⟨l, by rw [add_comm], by rw [add_comm]⟩
    have hy2 : φ4 l (m + l) ∈ antiLatinXi φ3 φ4 (φ3 l (m + l)) m' :=
      mem_antiLatinXi_iff.mpr ⟨l', by rw [add_comm, h3], by rw [add_comm, h4]⟩
    exact Set.disjoint_left.mp hd hy1 hy2

/-- Empty-intersection formulation of the fiber-disjointness criterion for unique decodability:
$\Xi_{z, m}(\varphi^{(3)}, \varphi^{(4)}) \cap \Xi_{z, m'}(\varphi^{(3)}, \varphi^{(4)}) =
\emptyset$ for all $m \ne m'$ and $z \in \mathbb{Z}_d$. -/
theorem isAntiLatinDecodable_iff_inter_antiLatinXi_eq_empty {d : ℕ}
    {φ3 φ4 : ZMod d → ZMod d → ZMod d} :
    IsAntiLatinDecodable φ3 φ4 ↔
      ∀ m m' z : ZMod d, m ≠ m' →
        antiLatinXi φ3 φ4 z m ∩ antiLatinXi φ3 φ4 z m' = ∅ := by
  simp_rw [← Set.disjoint_iff_inter_eq_empty]
  exact isAntiLatinDecodable_iff_disjoint_antiLatinXi

/-- If the joint superposition map `(y₁, y₂) ↦ (a y₁ y₂, b y₁ y₂)` is injective, then the
anti-Latin code `(a, b)` is uniquely decodable. -/
theorem isAntiLatinDecodable_of_injective_antiLatinJointMap {d : ℕ}
    {a b : ZMod d → ZMod d → ZMod d} (hinj : Function.Injective (antiLatinJointMap a b)) :
    IsAntiLatinDecodable a b := by
  rw [isAntiLatinDecodable_iff_injective]
  intro m m' l l' ha hb
  have hpair : antiLatinJointMap a b (l, m + l) = antiLatinJointMap a b (l', m' + l') :=
    Prod.ext ha hb
  obtain ⟨hl, hml⟩ := Prod.ext_iff.mp (hinj hpair)
  subst hl
  exact add_right_cancel hml

/-- The concrete $3 \times 3$ pair `(antiLatinExample3A, antiLatinExample3B)` forms a uniquely
decodable anti-Latin code over `ZMod 3`. -/
theorem isAntiLatinDecodable_example3 :
    IsAntiLatinDecodable antiLatinExample3A antiLatinExample3B :=
  isAntiLatinDecodable_of_injective_antiLatinJointMap injective_antiLatinJointMap_example3

/-- The concrete $4 \times 4$ pair `(antiLatinExample4A, antiLatinExample4B)` forms a uniquely
decodable anti-Latin code over `ZMod 4`. -/
theorem isAntiLatinDecodable_example4 :
    IsAntiLatinDecodable antiLatinExample4A antiLatinExample4B :=
  isAntiLatinDecodable_of_injective_antiLatinJointMap injective_antiLatinJointMap_example4

/-- Over `ZMod 2`, every anti-Latin square is a constant matrix. -/
theorem antiLatinSquare_zmod_two_eq_const {a : ZMod 2 → ZMod 2 → ZMod 2}
    (ha : IsAntiLatinSquare a) (i j : ZMod 2) : a i j = a 0 0 := by
  have hrow : ∀ r : ZMod 2, a r 1 = a r 0 := by
    intro r
    obtain ⟨j₁, j₂, hne, heq⟩ := ha.1 r
    fin_cases j₁ <;> fin_cases j₂
    · exact (hne rfl).elim
    · exact heq.symm
    · exact heq
    · exact (hne rfl).elim
  have hcol0 : a 1 0 = a 0 0 := by
    obtain ⟨i₁, i₂, hne, heq⟩ := ha.2 0
    fin_cases i₁ <;> fin_cases i₂
    · exact (hne rfl).elim
    · exact heq.symm
    · exact heq
    · exact (hne rfl).elim
  fin_cases i <;> fin_cases j
  · rfl
  · exact hrow 0
  · exact hcol0
  · exact (hrow 1).trans hcol0

/-- For $d = 2$, no pair of anti-Latin squares forms a uniquely decodable anti-Latin code. -/
theorem not_isAntiLatinDecodable_of_isAntiLatinSquare_zmod_two {a b : ZMod 2 → ZMod 2 → ZMod 2}
    (ha : IsAntiLatinSquare a) (hb : IsAntiLatinSquare b) :
    ¬ IsAntiLatinDecodable a b := by
  intro hdec
  have hinj := isAntiLatinDecodable_iff_injective.mp hdec
  have h01 : (0 : ZMod 2) = 1 :=
    hinj 0 1 0 0
      ((antiLatinSquare_zmod_two_eq_const ha 0 _).trans
        (antiLatinSquare_zmod_two_eq_const ha 0 _).symm)
      ((antiLatinSquare_zmod_two_eq_const hb 0 _).trans
        (antiLatinSquare_zmod_two_eq_const hb 0 _).symm)
  exact zero_ne_one h01

/-- There does not exist a uniquely decodable anti-Latin code for $d = 2$. -/
theorem not_exists_isAntiLatinDecodable_zmod_two :
    ¬ ∃ a b : ZMod 2 → ZMod 2 → ZMod 2,
        IsAntiLatinSquare a ∧ IsAntiLatinSquare b ∧ IsAntiLatinDecodable a b := by
  rintro ⟨a, b, ha, hb, hdec⟩
  exact not_isAntiLatinDecodable_of_isAntiLatinSquare_zmod_two ha hb hdec

/-! ### 3. Existence of Decodable Anti-Latin Square Pairs for All $d > 2$ -/

/-- Involutive permutation of `ZMod d × ZMod d` swapping `(i, j)` with `(j, i)` whenever `i` and
`j` differ by `1` in `ZMod d`. -/
def antiLatinSwapAdj (d : ℕ) (p : ZMod d × ZMod d) : ZMod d × ZMod d :=
  if p.2 = p.1 + 1 ∨ p.1 = p.2 + 1 then (p.2, p.1) else p

/-- Definitional unfolding of `antiLatinSwapAdj`. -/
lemma antiLatinSwapAdj_def (d : ℕ) (p : ZMod d × ZMod d) :
    antiLatinSwapAdj d p = if p.2 = p.1 + 1 ∨ p.1 = p.2 + 1 then (p.2, p.1) else p := rfl

/-- First coordinate matrix of `antiLatinSwapAdj d`, used to construct decodable anti-Latin
square pairs for all $d \ge 4$. -/
def antiLatinGeneralA (d : ℕ) (i j : ZMod d) : ZMod d :=
  if j = i + 1 ∨ i = j + 1 then j else i

/-- Definitional unfolding of `antiLatinGeneralA`. -/
lemma antiLatinGeneralA_def (d : ℕ) (i j : ZMod d) :
    antiLatinGeneralA d i j = if j = i + 1 ∨ i = j + 1 then j else i := rfl

/-- Second coordinate matrix of `antiLatinSwapAdj d`, used to construct decodable anti-Latin
square pairs for all $d \ge 4$. -/
def antiLatinGeneralB (d : ℕ) (i j : ZMod d) : ZMod d :=
  if j = i + 1 ∨ i = j + 1 then i else j

/-- Definitional unfolding of `antiLatinGeneralB`. -/
lemma antiLatinGeneralB_def (d : ℕ) (i j : ZMod d) :
    antiLatinGeneralB d i j = if j = i + 1 ∨ i = j + 1 then i else j := rfl

/-- The joint superposition map of `antiLatinGeneralA d` and `antiLatinGeneralB d` equals
`antiLatinSwapAdj d`. -/
@[simp, grind =]
lemma antiLatinJointMap_general_eq (d : ℕ) :
    antiLatinJointMap (antiLatinGeneralA d) (antiLatinGeneralB d) = antiLatinSwapAdj d := by
  ext ⟨i, j⟩ <;> dsimp [antiLatinJointMap, antiLatinGeneralA, antiLatinGeneralB, antiLatinSwapAdj]
    <;> split_ifs <;> rfl

/-- The adjacent-swap map `antiLatinSwapAdj d` is an involution on `ZMod d × ZMod d`. -/
theorem involutive_antiLatinSwapAdj (d : ℕ) : Function.Involutive (antiLatinSwapAdj d) := by
  rintro ⟨i, j⟩
  dsimp [antiLatinSwapAdj]
  by_cases h : j = i + 1 ∨ i = j + 1
  · have hsymm : i = j + 1 ∨ j = i + 1 := h.symm
    rw [ite_eq_left h]
    dsimp only
    rw [ite_eq_left hsymm]
  · rw [ite_eq_right h]
    dsimp only
    rw [ite_eq_right h]

/-- For every `d : ℕ`, the joint superposition map of `antiLatinGeneralA d` and
`antiLatinGeneralB d` is bijective on `ZMod d × ZMod d`. -/
theorem bijective_antiLatinJointMap_general (d : ℕ) :
    Function.Bijective (antiLatinJointMap (antiLatinGeneralA d) (antiLatinGeneralB d)) := by
  rw [antiLatinJointMap_general_eq]
  exact (involutive_antiLatinSwapAdj d).bijective

/-- For every `d : ℕ`, the joint superposition map of `antiLatinGeneralA d` and
`antiLatinGeneralB d` is injective on `ZMod d × ZMod d`. -/
theorem injective_antiLatinJointMap_general (d : ℕ) :
    Function.Injective (antiLatinJointMap (antiLatinGeneralA d) (antiLatinGeneralB d)) :=
  (bijective_antiLatinJointMap_general d).injective

private lemma zmod_one_ne_zero_of_four_le {d : ℕ} (hd : 4 ≤ d) : (1 : ZMod d) ≠ 0 := by
  have _ : NeZero d := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
  omega

private lemma zmod_two_ne_zero_of_four_le {d : ℕ} (hd : 4 ≤ d) : (2 : ZMod d) ≠ 0 := by
  have _ : NeZero d := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod d) = 0 from h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

private lemma zmod_two_ne_one_of_four_le {d : ℕ} (hd : 4 ≤ d) : (2 : ZMod d) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod d) = 0 := by
    have h2 : (1 : ZMod d) + 1 = 0 + 1 := by simpa [one_add_one_eq_two] using h
    exact add_right_cancel h2
  exact zmod_one_ne_zero_of_four_le hd h1

private lemma zmod_two_add_one_ne_zero_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    (2 : ZMod d) + 1 ≠ 0 := by
  have _ : NeZero d := ⟨by omega⟩
  intro h
  have hcast : ((3 : ℕ) : ZMod d) = (2 : ZMod d) + 1 := by norm_num
  have hv := congrArg ZMod.val (hcast.trans h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

/-- For every `d ≥ 4`, `antiLatinGeneralA d` is a `d × d` anti-Latin square over `ZMod d`. -/
theorem isAntiLatinSquare_antiLatinGeneralA {d : ℕ} (hd : 4 ≤ d) :
    IsAntiLatinSquare (antiLatinGeneralA d) := by
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero_of_four_le hd
  have h20 : (2 : ZMod d) ≠ 0 := zmod_two_ne_zero_of_four_le hd
  have h21 : (2 : ZMod d) ≠ 1 := zmod_two_ne_one_of_four_le hd
  have h30 : (2 : ZMod d) + 1 ≠ 0 := zmod_two_add_one_ne_zero_of_four_le hd
  refine ⟨fun i ↦ ⟨i, i + 2, ?_, ?_⟩, fun j ↦ ⟨j, j - 1, ?_, ?_⟩⟩
  · intro h
    have h2 : (2 : ZMod d) = 0 := by
      calc (2 : ZMod d) = (i + 2) - i := by ring
        _ = i - i := by rw [← h]
        _ = 0 := sub_self i
    exact h20 h2
  · have hdiag : ¬ (i = i + 1 ∨ i = i + 1) := by
      rintro (h | h) <;> {
        have h1 : (1 : ZMod d) = 0 := by
          calc (1 : ZMod d) = (i + 1) - i := by ring
            _ = i - i := by rw [← h]
            _ = 0 := sub_self i
        exact h10 h1
      }
    have hstep : ¬ (i + 2 = i + 1 ∨ i = i + 2 + 1) := by
      rintro (h | h)
      · have h2 : (2 : ZMod d) = 1 := by
          calc (2 : ZMod d) = (i + 2) - i := by ring
            _ = (i + 1) - i := by rw [h]
            _ = 1 := by ring
        exact h21 h2
      · have h3 : (2 : ZMod d) + 1 = 0 := by
          calc (2 : ZMod d) + 1 = (i + 2 + 1) - i := by ring
            _ = i - i := by rw [← h]
            _ = 0 := sub_self i
        exact h30 h3
    rw [antiLatinGeneralA_def, antiLatinGeneralA_def, ite_eq_right hdiag, ite_eq_right hstep]
  · intro h
    have h1 : (1 : ZMod d) = 0 := by
      calc (1 : ZMod d) = j - (j - 1) := by ring
        _ = j - j := by rw [← h]
        _ = 0 := sub_self j
    exact h10 h1
  · have hdiag : ¬ (j = j + 1 ∨ j = j + 1) := by
      rintro (h | h) <;> {
        have h1 : (1 : ZMod d) = 0 := by
          calc (1 : ZMod d) = (j + 1) - j := by ring
            _ = j - j := by rw [← h]
            _ = 0 := sub_self j
        exact h10 h1
      }
    have hprev : j = j - 1 + 1 ∨ j - 1 = j + 1 := Or.inl (sub_add_cancel j 1).symm
    rw [antiLatinGeneralA_def, antiLatinGeneralA_def, ite_eq_right hdiag, ite_eq_left hprev]

/-- For every `d ≥ 4`, `antiLatinGeneralB d` is a `d × d` anti-Latin square over `ZMod d`. -/
theorem isAntiLatinSquare_antiLatinGeneralB {d : ℕ} (hd : 4 ≤ d) :
    IsAntiLatinSquare (antiLatinGeneralB d) := by
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero_of_four_le hd
  have h20 : (2 : ZMod d) ≠ 0 := zmod_two_ne_zero_of_four_le hd
  have h21 : (2 : ZMod d) ≠ 1 := zmod_two_ne_one_of_four_le hd
  have h30 : (2 : ZMod d) + 1 ≠ 0 := zmod_two_add_one_ne_zero_of_four_le hd
  refine ⟨fun i ↦ ⟨i, i + 1, ?_, ?_⟩, fun j ↦ ⟨j, j + 2, ?_, ?_⟩⟩
  · intro h
    have h1 : (1 : ZMod d) = 0 := by
      calc (1 : ZMod d) = (i + 1) - i := by ring
        _ = i - i := by rw [← h]
        _ = 0 := sub_self i
    exact h10 h1
  · have hdiag : ¬ (i = i + 1 ∨ i = i + 1) := by
      rintro (h | h) <;> {
        have h1 : (1 : ZMod d) = 0 := by
          calc (1 : ZMod d) = (i + 1) - i := by ring
            _ = i - i := by rw [← h]
            _ = 0 := sub_self i
        exact h10 h1
      }
    have hnext : i + 1 = i + 1 ∨ i = i + 1 + 1 := Or.inl rfl
    rw [antiLatinGeneralB_def, antiLatinGeneralB_def, ite_eq_right hdiag, ite_eq_left hnext]
  · intro h
    have h2 : (2 : ZMod d) = 0 := by
      calc (2 : ZMod d) = (j + 2) - j := by ring
        _ = j - j := by rw [← h]
        _ = 0 := sub_self j
    exact h20 h2
  · have hdiag : ¬ (j = j + 1 ∨ j = j + 1) := by
      rintro (h | h) <;> {
        have h1 : (1 : ZMod d) = 0 := by
          calc (1 : ZMod d) = (j + 1) - j := by ring
            _ = j - j := by rw [← h]
            _ = 0 := sub_self j
        exact h10 h1
      }
    have hstep : ¬ (j = j + 2 + 1 ∨ j + 2 = j + 1) := by
      rintro (h | h)
      · have h3 : (2 : ZMod d) + 1 = 0 := by
          calc (2 : ZMod d) + 1 = (j + 2 + 1) - j := by ring
            _ = j - j := by rw [← h]
            _ = 0 := sub_self j
        exact h30 h3
      · have h2 : (2 : ZMod d) = 1 := by
          calc (2 : ZMod d) = (j + 2) - j := by ring
            _ = (j + 1) - j := by rw [h]
            _ = 1 := by ring
        exact h21 h2
    rw [antiLatinGeneralB_def, antiLatinGeneralB_def, ite_eq_right hdiag, ite_eq_right hstep]

/-- For every `d > 2`, there exists a pair of `d × d` anti-Latin square matrices `a, b` over
`ZMod d` whose joint superposition map `(y₁, y₂) ↦ (a y₁ y₂, b y₁ y₂)` is injective (and
bijective). -/
theorem exists_isAntiLatinSquare_and_injective_of_two_lt {d : ℕ} (hd : 2 < d) :
    ∃ a b : ZMod d → ZMod d → ZMod d,
      IsAntiLatinSquare a ∧ IsAntiLatinSquare b ∧
        Function.Injective (antiLatinJointMap a b) := by
  rcases eq_or_lt_of_le (show 3 ≤ d by omega) with rfl | hd4
  · exact ⟨antiLatinExample3A, antiLatinExample3B,
      isAntiLatinSquare_antiLatinExample3A, isAntiLatinSquare_antiLatinExample3B,
      injective_antiLatinJointMap_example3⟩
  · exact ⟨antiLatinGeneralA d, antiLatinGeneralB d,
      isAntiLatinSquare_antiLatinGeneralA hd4, isAntiLatinSquare_antiLatinGeneralB hd4,
      injective_antiLatinJointMap_general d⟩

/-- For every `d > 2`, there exists a pair of `d × d` anti-Latin square matrices `a, b` over
`ZMod d` whose anti-Latin code is uniquely decodable. -/
theorem exists_isAntiLatinSquare_and_isAntiLatinDecodable_of_two_lt {d : ℕ} (hd : 2 < d) :
    ∃ a b : ZMod d → ZMod d → ZMod d,
      IsAntiLatinSquare a ∧ IsAntiLatinSquare b ∧ IsAntiLatinDecodable a b := by
  obtain ⟨a, b, ha, hb, hinj⟩ := exists_isAntiLatinSquare_and_injective_of_two_lt hd
  exact ⟨a, b, ha, hb, isAntiLatinDecodable_of_injective_antiLatinJointMap hinj⟩

/-! ### 4. Imperfect Secrecy of Anti-Latin Codes Under Adaptive and Active Attacks -/

/-- An adaptive and active eavesdropping strategy on the two-layer one-hop relay network over
`ZMod d`:
- `firstEdge = false` attacks edge `e(1)` (`Y₁ = L`), while `firstEdge = true` attacks edge
  `e(2)` (`Y₂ = M + L`).
- `replace z₁` actively replaces the symbol on the wiretapped first-layer edge with `replace z₁`
  upon observing `z₁`.
- `secondEdge z₁` adaptively selects the second-layer wiretapped edge based on `z₁`: `false`
  selects `e(3)` (`Y₃'`) and `true` selects `e(4)` (`Y₄'`). -/
structure AntiLatinAdaptiveActiveAttack (d : ℕ) where
  /-- First-layer wiretapped edge selector (`false` for `e(1)`, `true` for `e(2)`). -/
  firstEdge : Bool
  /-- Active replacement function applied to the wiretapped first-layer symbol. -/
  replace : ZMod d → ZMod d
  /-- Adaptive second-layer edge selector (`false` for `e(3)`, `true` for `e(4)`) as a function
  of the first-layer observation. -/
  secondEdge : ZMod d → Bool

/-- First-layer symbol observed by the eavesdropper under `atk` for message `m` and scramble `l`.
-/
def antiLatinFirstObs {d : ℕ} (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) : ZMod d :=
  if atk.firstEdge then m + l else l

/-- Definitional unfolding of `antiLatinFirstObs`. -/
@[simp, grind =]
lemma antiLatinFirstObs_apply {d : ℕ} (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) :
    antiLatinFirstObs atk m l = if atk.firstEdge then m + l else l := rfl

/-- Modified pair `(Y₁', Y₂')` arriving at the intermediate relay node after the eavesdropper's
active replacement on the wiretapped first-layer edge. -/
def antiLatinModifiedInputs {d : ℕ} (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) :
    ZMod d × ZMod d :=
  if atk.firstEdge then (l, atk.replace (m + l)) else (atk.replace l, m + l)

/-- Definitional unfolding of `antiLatinModifiedInputs`. -/
@[simp, grind =]
lemma antiLatinModifiedInputs_apply {d : ℕ} (atk : AntiLatinAdaptiveActiveAttack d)
    (m l : ZMod d) :
    antiLatinModifiedInputs atk m l =
      if atk.firstEdge then (l, atk.replace (m + l)) else (atk.replace l, m + l) := rfl

/-- Second-layer symbol observed by the eavesdropper under `atk` for intermediate-node matrices
`a, b`, message `m`, and scramble `l`. -/
def antiLatinSecondObs {d : ℕ} (a b : ZMod d → ZMod d → ZMod d)
    (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) : ZMod d :=
  let z₁ := antiLatinFirstObs atk m l
  let p := antiLatinModifiedInputs atk m l
  if atk.secondEdge z₁ then b p.1 p.2 else a p.1 p.2

/-- Definitional unfolding of `antiLatinSecondObs`. -/
@[simp, grind =]
lemma antiLatinSecondObs_apply {d : ℕ} (a b : ZMod d → ZMod d → ZMod d)
    (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) :
    antiLatinSecondObs a b atk m l =
      if atk.secondEdge (antiLatinFirstObs atk m l) then
        b (antiLatinModifiedInputs atk m l).1 (antiLatinModifiedInputs atk m l).2
      else
        a (antiLatinModifiedInputs atk m l).1 (antiLatinModifiedInputs atk m l).2 := rfl

/-- Full pair of observations `(Z₁, Z₂')` obtained by an adaptive and active eavesdropper `atk`
against the anti-Latin code `(a, b)` for message `m` and scramble `l`. -/
def antiLatinAdaptiveActiveObs {d : ℕ} (a b : ZMod d → ZMod d → ZMod d)
    (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) : ZMod d × ZMod d :=
  (antiLatinFirstObs atk m l, antiLatinSecondObs a b atk m l)

/-- Definitional unfolding of `antiLatinAdaptiveActiveObs`. -/
@[simp, grind =]
lemma antiLatinAdaptiveActiveObs_apply {d : ℕ} (a b : ZMod d → ZMod d → ZMod d)
    (atk : AntiLatinAdaptiveActiveAttack d) (m l : ZMod d) :
    antiLatinAdaptiveActiveObs a b atk m l =
      (antiLatinFirstObs atk m l, antiLatinSecondObs a b atk m l) := rfl

/-- Single-channel observation lemma: if the eavesdropper observes `z₁` in the first layer,
replaces the wiretapped symbol via `atk.replace`, and wiretaps any single anti-Latin square matrix
`mat` in the second layer, there exist two distinct messages `m₁ ≠ m₂` and scramble values
`l₁, l₂` producing the first-layer observation `z₁` and identical outputs on `mat`. -/
theorem exists_ne_message_eq_single_channel_obs {d : ℕ}
    {mat : ZMod d → ZMod d → ZMod d} (hmat : IsAntiLatinSquare mat)
    (atk : AntiLatinAdaptiveActiveAttack d) (z₁ : ZMod d) :
    ∃ m₁ m₂ l₁ l₂ : ZMod d,
      m₁ ≠ m₂ ∧
        antiLatinFirstObs atk m₁ l₁ = z₁ ∧
        antiLatinFirstObs atk m₂ l₂ = z₁ ∧
        mat (antiLatinModifiedInputs atk m₁ l₁).1 (antiLatinModifiedInputs atk m₁ l₁).2 =
          mat (antiLatinModifiedInputs atk m₂ l₂).1 (antiLatinModifiedInputs atk m₂ l₂).2 := by
  cases hfirst : atk.firstEdge
  · obtain ⟨j₁, j₂, hne, heq⟩ := hmat.1 (atk.replace z₁)
    refine ⟨j₁ - z₁, j₂ - z₁, z₁, z₁, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hne (sub_left_inj.mp h)
    · simp [antiLatinFirstObs, hfirst]
    · simp [antiLatinFirstObs, hfirst]
    · simpa [antiLatinModifiedInputs, hfirst, sub_add_cancel] using heq
  · obtain ⟨i₁, i₂, hne, heq⟩ := hmat.2 (atk.replace z₁)
    refine ⟨z₁ - i₁, z₁ - i₂, i₁, i₂, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hne (sub_right_inj.mp h)
    · simp [antiLatinFirstObs, hfirst, sub_add_cancel]
    · simp [antiLatinFirstObs, hfirst, sub_add_cancel]
    · simpa [antiLatinModifiedInputs, hfirst, sub_add_cancel] using heq

/-- **Indistinguishability on every first-layer observation under adaptive and active attacks**:
for any pair of anti-Latin squares `a, b` over `ZMod d`, any adaptive and active attack `atk`, and
every first-layer observation `z₁ : ZMod d`, there exist two distinct messages `m₁ ≠ m₂` and
scramble values `l₁, l₂` that yield the first-layer observation `z₁` and identical full
eavesdropper observations `antiLatinAdaptiveActiveObs a b atk m₁ l₁ =
antiLatinAdaptiveActiveObs a b atk m₂ l₂`. -/
theorem exists_ne_message_eq_antiLatinAdaptiveActiveObs {d : ℕ}
    {a b : ZMod d → ZMod d → ZMod d} (ha : IsAntiLatinSquare a) (hb : IsAntiLatinSquare b)
    (atk : AntiLatinAdaptiveActiveAttack d) (z₁ : ZMod d) :
    ∃ m₁ m₂ l₁ l₂ : ZMod d,
      m₁ ≠ m₂ ∧
        antiLatinFirstObs atk m₁ l₁ = z₁ ∧
        antiLatinAdaptiveActiveObs a b atk m₁ l₁ =
          antiLatinAdaptiveActiveObs a b atk m₂ l₂ := by
  let mat : ZMod d → ZMod d → ZMod d := if atk.secondEdge z₁ then b else a
  have hmat : IsAntiLatinSquare mat := by
    dsimp [mat]
    split_ifs <;> assumption
  obtain ⟨m₁, m₂, l₁, l₂, hne, hz1, hz2, hsec⟩ :=
    exists_ne_message_eq_single_channel_obs hmat atk z₁
  refine ⟨m₁, m₂, l₁, l₂, hne, hz1, ?_⟩
  rw [antiLatinAdaptiveActiveObs_apply, antiLatinAdaptiveActiveObs_apply,
    antiLatinSecondObs_apply, antiLatinSecondObs_apply, hz1, hz2]
  dsimp only [mat] at hsec
  revert hsec
  cases atk.secondEdge z₁ <;> intro hsec <;> exact Prod.ext rfl hsec

/-- **Impossibility of deterministic message recovery under adaptive and active attacks**:
for any pair of anti-Latin squares `a, b` over `ZMod d` and any adaptive and active attack `atk`,
no deterministic function `ψ : ZMod d × ZMod d → ZMod d` can recover the message `m` from
`antiLatinAdaptiveActiveObs a b atk m l` for all `m, l : ZMod d`. -/
theorem not_exists_recovery_antiLatinAdaptiveActiveObs {d : ℕ}
    {a b : ZMod d → ZMod d → ZMod d} (ha : IsAntiLatinSquare a) (hb : IsAntiLatinSquare b)
    (atk : AntiLatinAdaptiveActiveAttack d) :
    ¬ ∃ ψ : ZMod d × ZMod d → ZMod d,
        ∀ m l : ZMod d, ψ (antiLatinAdaptiveActiveObs a b atk m l) = m := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨m₁, m₂, l₁, l₂, hne, _, hobs⟩ :=
    exists_ne_message_eq_antiLatinAdaptiveActiveObs ha hb atk 0
  have heq : m₁ = m₂ := by
    rw [← hψ m₁ l₁, ← hψ m₂ l₂, hobs]
  exact hne heq

private lemma condEntropyRVReal_pos_of_collision {Ω X Y : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {ω₁ ω₂ : Ω} (hne : U ω₁ ≠ U ω₂) (hV : V ω₁ = V ω₂) :
    0 < InformationTheory.condEntropyRVReal U V (PMF.uniformFintype Ω).toMeasure := by
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hU_meas : Measurable U := Measurable.of_discrete
  have hV_meas : Measurable V := Measurable.of_discrete
  have hP_pos : ∀ ω : Ω, P {ω} ≠ 0 := by
    intro ω
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine lt_of_le_of_ne (InformationTheory.condEntropyRVReal_nonneg U V P) (Ne.symm fun hzero ↦ ?_)
  have hdet :=
    (InformationTheory.condEntropyRVReal_eq_zero_iff hU_meas.aemeasurable hV_meas.aemeasurable).mp
      hzero
  let y : Y := V ω₁
  have hy_ne : (P.map V) {y} ≠ 0 := by
    rw [Measure.map_apply hV_meas (measurableSet_singleton y)]
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hP_pos ω₁)) (measure_mono ?_))
    rw [Set.singleton_subset_iff]
    rfl
  obtain ⟨x, hx⟩ := hdet y hy_ne
  rw [Measure.map_apply (hU_meas.prodMk hV_meas) (measurableSet_singleton (x, y)),
    Measure.map_apply hV_meas (measurableSet_singleton y)] at hx
  classical
  let ω' : Ω := if x = U ω₁ then ω₂ else ω₁
  have hUω' : U ω' ≠ x := by
    dsimp [ω']
    split_ifs with h
    · exact fun h2 ↦ hne (h.symm.trans h2.symm)
    · exact Ne.symm h
  have hVω' : V ω' = y := by
    dsimp [ω', y]
    split_ifs <;> [exact hV.symm; rfl]
  let A : Set Ω := (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, y)}
  have hdisj : Disjoint A {ω'} := by
    rw [Set.disjoint_singleton_right]
    intro hmem
    exact hUω' (Prod.ext_iff.mp hmem).1
  have hsub : A ∪ {ω'} ⊆ V ⁻¹' {y} := by
    rintro ω (hA | rfl)
    · exact (Prod.ext_iff.mp hA).2
    · exact hVω'
  have hle : P A + P {ω'} ≤ P A + 0 := by
    calc
      P A + P {ω'} = P (A ∪ {ω'}) :=
        (measure_union hdisj (measurableSet_singleton ω')).symm
      _ ≤ P (V ⁻¹' {y}) := measure_mono hsub
      _ = P A := hx.symm
      _ = P A + 0 := (add_zero _).symm
  have hle_zero : P {ω'} ≤ 0 :=
    (ENNReal.add_le_add_iff_left (measure_ne_top P A)).mp hle
  exact hP_pos ω' (nonpos_iff_eq_zero.mp hle_zero)

/-- **Positive conditional Shannon entropy under adaptive and active attacks**:
under the uniform distribution on `(M, L) : ZMod d × ZMod d`, the conditional Shannon entropy of
the message `M` given the eavesdropper's adaptive-active observation is strictly positive. -/
theorem condEntropyRVReal_antiLatinAdaptiveActiveObs_pos {d : ℕ} [NeZero d]
    [MeasurableSpace (ZMod d)] [MeasurableSingletonClass (ZMod d)]
    {a b : ZMod d → ZMod d → ZMod d} (ha : IsAntiLatinSquare a) (hb : IsAntiLatinSquare b)
    (atk : AntiLatinAdaptiveActiveAttack d) :
    0 < InformationTheory.condEntropyRVReal Prod.fst
      (fun ω : ZMod d × ZMod d ↦ antiLatinAdaptiveActiveObs a b atk ω.1 ω.2)
      (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure := by
  obtain ⟨m₁, m₂, l₁, l₂, hne, _, hobs⟩ :=
    exists_ne_message_eq_antiLatinAdaptiveActiveObs ha hb atk 0
  exact condEntropyRVReal_pos_of_collision (ω₁ := (m₁, l₁)) (ω₂ := (m₂, l₂)) hne hobs

/-- **Imperfect secrecy mutual-information bound under adaptive and active attacks**:
under the uniform distribution on `(M, L) : ZMod d × ZMod d`, the base-$2$ mutual information
between the message `M` and the eavesdropper's adaptive-active observation is strictly less than
$\log_2 d$. -/
theorem antiLatinAdaptiveActiveObs_mutualInfo_div_log_two_lt {d : ℕ} [NeZero d]
    [MeasurableSpace (ZMod d)] [MeasurableSingletonClass (ZMod d)]
    {a b : ZMod d → ZMod d → ZMod d} (ha : IsAntiLatinSquare a) (hb : IsAntiLatinSquare b)
    (atk : AntiLatinAdaptiveActiveAttack d) :
    let P := (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure
    (InformationTheory.shannonEntropyRVReal Prod.fst P -
      InformationTheory.condEntropyRVReal Prod.fst
        (fun ω : ZMod d × ZMod d ↦ antiLatinAdaptiveActiveObs a b atk ω.1 ω.2) P) /
        Real.log 2 <
      Real.log (d : ℝ) / Real.log 2 := by
  intro P
  have hle : InformationTheory.shannonEntropyRVReal Prod.fst P ≤ Real.log (d : ℝ) := by
    dsimp only [P]
    rw [InformationTheory.shannonEntropyRVReal_def,
      PMF.toMeasure_map _ _ measurable_fst,
      InformationTheory.shannonEntropyReal_toMeasure]
    simpa [ZMod.card d] using
      InformationTheory.pmfShannonEntropyReal_le_log_card
        ((PMF.uniformFintype (ZMod d × ZMod d)).map Prod.fst)
  have hpos :
      0 < InformationTheory.condEntropyRVReal Prod.fst
        (fun ω : ZMod d × ZMod d ↦ antiLatinAdaptiveActiveObs a b atk ω.1 ω.2) P :=
    condEntropyRVReal_antiLatinAdaptiveActiveObs_pos ha hb atk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right (by linarith) hlog2

/-- **Existence of a uniquely decodable and adaptive-active imperfectly secret anti-Latin code for
every $d > 2$**: for every $d > 2$, there exists a pair of $d \times d$ anti-Latin squares
`(a, b)` over `ZMod d` such that `(a, b)` is uniquely decodable at the destination node and no
adaptive and active attack allows deterministic recovery of the message. -/
theorem exists_decodable_and_adaptiveActive_secure_antiLatin_of_two_lt {d : ℕ} (hd : 2 < d) :
    ∃ a b : ZMod d → ZMod d → ZMod d,
      IsAntiLatinSquare a ∧ IsAntiLatinSquare b ∧ IsAntiLatinDecodable a b ∧
        ∀ atk : AntiLatinAdaptiveActiveAttack d,
          ¬ ∃ ψ : ZMod d × ZMod d → ZMod d,
              ∀ m l : ZMod d, ψ (antiLatinAdaptiveActiveObs a b atk m l) = m := by
  obtain ⟨a, b, ha, hb, hdec⟩ := exists_isAntiLatinSquare_and_isAntiLatinDecodable_of_two_lt hd
  exact ⟨a, b, ha, hb, hdec, fun atk ↦ not_exists_recovery_antiLatinAdaptiveActiveObs ha hb atk⟩

/-! ### 5. Mutually Decodable & Mutually One-to-One Subsets, $A(d)$, $B(d)$, and Multi-Channel
Networks -/

/-- The finite set $\mathcal{A}(d)$ of all $d \times d$ anti-Latin square matrices over `ZMod d`. -/
def antiLatinFinset (d : ℕ) [NeZero d] : Finset (ZMod d → ZMod d → ZMod d) :=
  Finset.univ.filter IsAntiLatinSquare

/-- Definitional unfolding of `antiLatinFinset`. -/
lemma antiLatinFinset_def (d : ℕ) [NeZero d] :
    antiLatinFinset d = Finset.univ.filter IsAntiLatinSquare := rfl

/-- Membership in `antiLatinFinset d` is equivalent to `IsAntiLatinSquare`. -/
@[simp, grind =]
lemma mem_antiLatinFinset_iff {d : ℕ} [NeZero d] {a : ZMod d → ZMod d → ZMod d} :
    a ∈ antiLatinFinset d ↔ IsAntiLatinSquare a := by
  simp [antiLatinFinset]

/-- A finite set `S` of `d × d` matrices over `ZMod d` is mutually decodable when `S ⊆ A(d)` (every
element of `S` is an anti-Latin square) and every pair of distinct matrices `a ≠ b` in `S` forms a
uniquely decodable anti-Latin code. -/
def IsMutuallyDecodable {d : ℕ} (S : Finset (ZMod d → ZMod d → ZMod d)) : Prop :=
  (∀ a ∈ S, IsAntiLatinSquare a) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsAntiLatinDecodable a b

/-- Definitional unfolding of `IsMutuallyDecodable`. -/
lemma isMutuallyDecodable_def {d : ℕ} (S : Finset (ZMod d → ZMod d → ZMod d)) :
    IsMutuallyDecodable S =
      ((∀ a ∈ S, IsAntiLatinSquare a) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsAntiLatinDecodable a b) := rfl

/-- Characterization of `IsMutuallyDecodable S`. -/
@[simp, grind =]
lemma isMutuallyDecodable_iff {d : ℕ} {S : Finset (ZMod d → ZMod d → ZMod d)} :
    IsMutuallyDecodable S ↔
      (∀ a ∈ S, IsAntiLatinSquare a) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsAntiLatinDecodable a b :=
  Iff.rfl

/-- Classical decidability of `IsMutuallyDecodable`. -/
noncomputable instance instDecidablePredIsMutuallyDecodable {d : ℕ} :
    DecidablePred (IsMutuallyDecodable (d := d)) :=
  Classical.decPred _

/-- A finite set `S` of `d × d` matrices over `ZMod d` is mutually one-to-one when `S ⊆ A(d)`
(every element of `S` is an anti-Latin square) and for every pair of distinct matrices `a ≠ b` in
`S`, the joint superposition map `(y₁, y₂) ↦ (a y₁ y₂, b y₁ y₂)` is injective. -/
def IsMutuallyOneToOne {d : ℕ} (S : Finset (ZMod d → ZMod d → ZMod d)) : Prop :=
  (∀ a ∈ S, IsAntiLatinSquare a) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Function.Injective (antiLatinJointMap a b)

/-- Definitional unfolding of `IsMutuallyOneToOne`. -/
lemma isMutuallyOneToOne_def {d : ℕ} (S : Finset (ZMod d → ZMod d → ZMod d)) :
    IsMutuallyOneToOne S =
      ((∀ a ∈ S, IsAntiLatinSquare a) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Function.Injective (antiLatinJointMap a b)) := rfl

/-- Characterization of `IsMutuallyOneToOne S`. -/
@[simp, grind =]
lemma isMutuallyOneToOne_iff {d : ℕ} {S : Finset (ZMod d → ZMod d → ZMod d)} :
    IsMutuallyOneToOne S ↔
      (∀ a ∈ S, IsAntiLatinSquare a) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Function.Injective (antiLatinJointMap a b) :=
  Iff.rfl

/-- Classical decidability of `IsMutuallyOneToOne`. -/
noncomputable instance instDecidablePredIsMutuallyOneToOne {d : ℕ} :
    DecidablePred (IsMutuallyOneToOne (d := d)) :=
  Classical.decPred _

/-- Every mutually one-to-one subset of anti-Latin squares is mutually decodable. -/
theorem IsMutuallyOneToOne.isMutuallyDecodable {d : ℕ}
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyOneToOne S) :
    IsMutuallyDecodable S :=
  ⟨hS.1, fun a ha b hb hab ↦
    isAntiLatinDecodable_of_injective_antiLatinJointMap (hS.2 a ha b hb hab)⟩

/-- Any singleton `{a}` of an anti-Latin square `a` is mutually one-to-one. -/
theorem isMutuallyOneToOne_singleton {d : ℕ} {a : ZMod d → ZMod d → ZMod d}
    (ha : IsAntiLatinSquare a) : IsMutuallyOneToOne {a} := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · rw [Finset.mem_singleton] at hx
    exact hx ▸ ha
  · rw [Finset.mem_singleton] at hx hy
    exact (hne (hx.trans hy.symm)).elim

/-- Any singleton `{a}` of an anti-Latin square `a` is mutually decodable. -/
theorem isMutuallyDecodable_singleton {d : ℕ} {a : ZMod d → ZMod d → ZMod d}
    (ha : IsAntiLatinSquare a) : IsMutuallyDecodable {a} :=
  (isMutuallyOneToOne_singleton ha).isMutuallyDecodable

/-- Maximum cardinality $A(d) = \max_{S \subseteq \mathcal{A}(d)} \{|S| : S \text{ is mutually
decodable}\}$ of a mutually decodable subset of $d \times d$ anti-Latin squares over `ZMod d`. -/
noncomputable def maxMutuallyDecodableCard (d : ℕ) : ℕ :=
  if h : d ≠ 0 then
    ((@antiLatinFinset d ⟨h⟩).powerset.filter IsMutuallyDecodable).sup Finset.card
  else 0

/-- Definitional unfolding of `maxMutuallyDecodableCard` for positive `d`. -/
@[simp, grind =]
lemma maxMutuallyDecodableCard_eq_sup (d : ℕ) [NeZero d] :
    maxMutuallyDecodableCard d =
      ((antiLatinFinset d).powerset.filter IsMutuallyDecodable).sup Finset.card := by
  unfold maxMutuallyDecodableCard
  exact dite_eq_left (NeZero.ne d)

/-- Maximum cardinality $B(d) = \max_{S \subseteq \mathcal{A}(d)} \{|S| : S \text{ is mutually
one-to-one}\}$ of a mutually one-to-one subset of $d \times d$ anti-Latin squares over `ZMod d`. -/
noncomputable def maxMutuallyOneToOneCard (d : ℕ) : ℕ :=
  if h : d ≠ 0 then
    ((@antiLatinFinset d ⟨h⟩).powerset.filter IsMutuallyOneToOne).sup Finset.card
  else 0

/-- Definitional unfolding of `maxMutuallyOneToOneCard` for positive `d`. -/
@[simp, grind =]
lemma maxMutuallyOneToOneCard_eq_sup (d : ℕ) [NeZero d] :
    maxMutuallyOneToOneCard d =
      ((antiLatinFinset d).powerset.filter IsMutuallyOneToOne).sup Finset.card := by
  unfold maxMutuallyOneToOneCard
  exact dite_eq_left (NeZero.ne d)

/-- Any mutually decodable subset `S` of anti-Latin squares over `ZMod d` (`[NeZero d]`) has
cardinality at most `maxMutuallyDecodableCard d`. -/
theorem card_le_maxMutuallyDecodableCard {d : ℕ} [NeZero d]
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyDecodable S) :
    S.card ≤ maxMutuallyDecodableCard d := by
  rw [maxMutuallyDecodableCard_eq_sup]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun a ha ↦ (mem_antiLatinFinset_iff).mpr (hS.1 a ha), hS⟩

/-- Any mutually one-to-one subset `S` of anti-Latin squares over `ZMod d` (`[NeZero d]`) has
cardinality at most `maxMutuallyOneToOneCard d`. -/
theorem card_le_maxMutuallyOneToOneCard {d : ℕ} [NeZero d]
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyOneToOne S) :
    S.card ≤ maxMutuallyOneToOneCard d := by
  rw [maxMutuallyOneToOneCard_eq_sup]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun a ha ↦ (mem_antiLatinFinset_iff).mpr (hS.1 a ha), hS⟩

/-- The maximum mutually one-to-one size $B(d)$ is at most the maximum mutually decodable size
$A(d)$ for every $d$. -/
theorem maxMutuallyOneToOneCard_le_maxMutuallyDecodableCard (d : ℕ) :
    maxMutuallyOneToOneCard d ≤ maxMutuallyDecodableCard d := by
  by_cases h : d ≠ 0
  · have _ : NeZero d := ⟨h⟩
    rw [maxMutuallyOneToOneCard_eq_sup, maxMutuallyDecodableCard_eq_sup]
    refine Finset.sup_mono fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.isMutuallyDecodable⟩
  · unfold maxMutuallyOneToOneCard maxMutuallyDecodableCard
    rw [dite_eq_right h, dite_eq_right h]

private lemma isAntiLatinSquare_const_zero_zmod_two :
    IsAntiLatinSquare (fun _ _ : ZMod 2 ↦ (0 : ZMod 2)) :=
  ⟨fun _ ↦ ⟨0, 1, by decide, rfl⟩, fun _ ↦ ⟨0, 1, by decide, rfl⟩⟩

/-- For $d = 2$, the maximum cardinality $A(2)$ of a mutually decodable subset of anti-Latin
squares equals $1$. -/
theorem maxMutuallyDecodableCard_two : maxMutuallyDecodableCard 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxMutuallyDecodableCard_eq_sup]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS
    by_contra hgt
    have h1 : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    exact not_isAntiLatinDecodable_of_isAntiLatinSquare_zmod_two
      (hS.2.1 a ha) (hS.2.1 b hb) (hS.2.2 a ha b hb hab)
  · have hsing := isMutuallyDecodable_singleton isAntiLatinSquare_const_zero_zmod_two
    simpa using card_le_maxMutuallyDecodableCard hsing

/-- For $d = 2$, the maximum cardinality $B(2)$ of a mutually one-to-one subset of anti-Latin
squares equals $1$. -/
theorem maxMutuallyOneToOneCard_two : maxMutuallyOneToOneCard 2 = 1 := by
  refine le_antisymm ?_ ?_
  · exact (maxMutuallyOneToOneCard_le_maxMutuallyDecodableCard 2).trans
      maxMutuallyDecodableCard_two.le
  · have hsing := isMutuallyOneToOne_singleton isAntiLatinSquare_const_zero_zmod_two
    simpa using card_le_maxMutuallyOneToOneCard hsing

/-- For every $d > 2$, the maximum cardinality $B(d)$ of a mutually one-to-one subset of
$d \times d$ anti-Latin squares satisfies $2 \le B(d)$. -/
theorem two_le_maxMutuallyOneToOneCard_of_two_lt {d : ℕ} (hd : 2 < d) :
    2 ≤ maxMutuallyOneToOneCard d := by
  have _ : NeZero d := ⟨by omega⟩
  obtain ⟨a, b, ha, hb, hinj⟩ := exists_isAntiLatinSquare_and_injective_of_two_lt hd
  have hab : a ≠ b := by
    intro h
    subst h
    exact ha.not_injective_antiLatinJointMap_self hinj
  classical
  let S : Finset (ZMod d → ZMod d → ZMod d) := {a, b}
  have hS : IsMutuallyOneToOne S := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hinj
      · exact injective_antiLatinJointMap_comm.mp hinj
      · exact (hxy rfl).elim
  have hcard : S.card = 2 := Finset.card_pair hab
  rw [← hcard]
  exact card_le_maxMutuallyOneToOneCard hS

/-- For every $d > 2$, the maximum cardinality $A(d)$ of a mutually decodable subset of
$d \times d$ anti-Latin squares satisfies $2 \le A(d)$. -/
theorem two_le_maxMutuallyDecodableCard_of_two_lt {d : ℕ} (hd : 2 < d) :
    2 ≤ maxMutuallyDecodableCard d :=
  (two_le_maxMutuallyOneToOneCard_of_two_lt hd).trans
    (maxMutuallyOneToOneCard_le_maxMutuallyDecodableCard d)

/-- An adaptive and active eavesdropping strategy on the modified multi-channel one-hop relay
network over `ZMod d` with second-layer channels indexed by anti-Latin matrices in `S`:
- `firstEdge` selects edge `e(1)` (`false`) or edge `e(2)` (`true`) in the first layer.
- `replace` actively modifies the wiretapped first-layer symbol.
- `secondChannel z₁` adaptively selects which second-layer channel matrix to eavesdrop based on the
  first-layer observation `z₁`. -/
structure AntiLatinMultiChannelAttack (d : ℕ) where
  /-- First-layer wiretapped edge selector (`false` for `e(1)`, `true` for `e(2)`). -/
  firstEdge : Bool
  /-- Active replacement function applied to the wiretapped first-layer symbol. -/
  replace : ZMod d → ZMod d
  /-- Adaptive second-layer channel matrix selector as a function of the first-layer observation.
  -/
  secondChannel : ZMod d → (ZMod d → ZMod d → ZMod d)

/-- Coercion of a multi-channel attack `atk` to the corresponding `AntiLatinAdaptiveActiveAttack`
for first-layer calculations. -/
def AntiLatinMultiChannelAttack.toFirstLayerAttack {d : ℕ}
    (atk : AntiLatinMultiChannelAttack d) : AntiLatinAdaptiveActiveAttack d :=
  ⟨atk.firstEdge, atk.replace, fun _ ↦ false⟩

/-- Full pair of observations `(Z₁, Z₂')` obtained by a multi-channel adaptive and active
eavesdropper `atk` for message `m` and scramble `l`. -/
def antiLatinMultiChannelObs {d : ℕ} (atk : AntiLatinMultiChannelAttack d) (m l : ZMod d) :
    ZMod d × ZMod d :=
  let z₁ := antiLatinFirstObs atk.toFirstLayerAttack m l
  let p := antiLatinModifiedInputs atk.toFirstLayerAttack m l
  (z₁, atk.secondChannel z₁ p.1 p.2)

/-- Definitional unfolding of `antiLatinMultiChannelObs`. -/
@[simp, grind =]
lemma antiLatinMultiChannelObs_apply {d : ℕ} (atk : AntiLatinMultiChannelAttack d)
    (m l : ZMod d) :
    antiLatinMultiChannelObs atk m l =
      (antiLatinFirstObs atk.toFirstLayerAttack m l,
        atk.secondChannel (antiLatinFirstObs atk.toFirstLayerAttack m l)
          (antiLatinModifiedInputs atk.toFirstLayerAttack m l).1
          (antiLatinModifiedInputs atk.toFirstLayerAttack m l).2) := rfl

/-- **Receiver decodability on the modified multi-channel one-hop relay network**:
given a mutually decodable family `S` of anti-Latin squares over `ZMod d`, any receiver accessing
two distinct second-layer channels `a ∈ S` and `b ∈ S` (`a ≠ b`) can uniquely decode the message
`m` from `(a l (m + l), b l (m + l))`. -/
theorem IsMutuallyDecodable.decodable_of_mem_ne {d : ℕ}
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyDecodable S)
    {a b : ZMod d → ZMod d → ZMod d} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    IsAntiLatinDecodable a b :=
  hS.2 a ha b hb hab

/-- **Collision on every first-layer observation in the multi-channel modified one-hop network**:
if `S` is a mutually decodable family of anti-Latin squares and `atk` adaptively selects its
second-layer channel from `S` (`∀ z₁, atk.secondChannel z₁ ∈ S`), then for every first-layer
observation `z₁ : ZMod d` there exist two distinct messages `m₁ ≠ m₂` and scramble values
`l₁, l₂` producing identical multi-channel eavesdropper observations. -/
theorem exists_ne_message_eq_antiLatinMultiChannelObs {d : ℕ}
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyDecodable S)
    (atk : AntiLatinMultiChannelAttack d) (hatk : ∀ z₁ : ZMod d, atk.secondChannel z₁ ∈ S)
    (z₁ : ZMod d) :
    ∃ m₁ m₂ l₁ l₂ : ZMod d,
      m₁ ≠ m₂ ∧
        antiLatinFirstObs atk.toFirstLayerAttack m₁ l₁ = z₁ ∧
        antiLatinMultiChannelObs atk m₁ l₁ = antiLatinMultiChannelObs atk m₂ l₂ := by
  have hmat : IsAntiLatinSquare (atk.secondChannel z₁) := hS.1 _ (hatk z₁)
  obtain ⟨m₁, m₂, l₁, l₂, hne, hz1, hz2, hsec⟩ :=
    exists_ne_message_eq_single_channel_obs hmat atk.toFirstLayerAttack z₁
  refine ⟨m₁, m₂, l₁, l₂, hne, hz1, ?_⟩
  rw [antiLatinMultiChannelObs_apply, antiLatinMultiChannelObs_apply, hz1, hz2]
  exact Prod.ext rfl hsec

/-- **Impossibility of deterministic message recovery in the multi-channel modified one-hop
network**: for any mutually decodable subset `S` and any adaptive-active attack `atk` choosing its
second-layer channel from `S`, no deterministic map `ψ` recovers `m` from
`antiLatinMultiChannelObs atk m l` for all `m, l : ZMod d`. -/
theorem not_exists_recovery_antiLatinMultiChannelObs {d : ℕ}
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyDecodable S)
    (atk : AntiLatinMultiChannelAttack d) (hatk : ∀ z₁ : ZMod d, atk.secondChannel z₁ ∈ S) :
    ¬ ∃ ψ : ZMod d × ZMod d → ZMod d,
        ∀ m l : ZMod d, ψ (antiLatinMultiChannelObs atk m l) = m := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨m₁, m₂, l₁, l₂, hne, _, hobs⟩ :=
    exists_ne_message_eq_antiLatinMultiChannelObs hS atk hatk 0
  have heq : m₁ = m₂ := by
    rw [← hψ m₁ l₁, ← hψ m₂ l₂, hobs]
  exact hne heq

/-- **Imperfect secrecy mutual-information bound in the multi-channel modified one-hop network**:
under the uniform distribution on `(M, L) : ZMod d × ZMod d`, for any mutually decodable subset
`S` and any adaptive-active attack `atk` choosing its second-layer channel from `S`, the base-$2$
mutual information between `M` and `antiLatinMultiChannelObs atk` is strictly less than
$\log_2 d$. -/
theorem antiLatinMultiChannelObs_mutualInfo_div_log_two_lt {d : ℕ} [NeZero d]
    [MeasurableSpace (ZMod d)] [MeasurableSingletonClass (ZMod d)]
    {S : Finset (ZMod d → ZMod d → ZMod d)} (hS : IsMutuallyDecodable S)
    (atk : AntiLatinMultiChannelAttack d) (hatk : ∀ z₁ : ZMod d, atk.secondChannel z₁ ∈ S) :
    let P := (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure
    (InformationTheory.shannonEntropyRVReal Prod.fst P -
      InformationTheory.condEntropyRVReal Prod.fst
        (fun ω : ZMod d × ZMod d ↦ antiLatinMultiChannelObs atk ω.1 ω.2) P) /
        Real.log 2 <
      Real.log (d : ℝ) / Real.log 2 := by
  intro P
  have hle : InformationTheory.shannonEntropyRVReal Prod.fst P ≤ Real.log (d : ℝ) := by
    dsimp only [P]
    rw [InformationTheory.shannonEntropyRVReal_def,
      PMF.toMeasure_map _ _ measurable_fst,
      InformationTheory.shannonEntropyReal_toMeasure]
    simpa [ZMod.card d] using
      InformationTheory.pmfShannonEntropyReal_le_log_card
        ((PMF.uniformFintype (ZMod d × ZMod d)).map Prod.fst)
  obtain ⟨m₁, m₂, l₁, l₂, hne, _, hobs⟩ :=
    exists_ne_message_eq_antiLatinMultiChannelObs hS atk hatk 0
  have hpos :
      0 < InformationTheory.condEntropyRVReal Prod.fst
        (fun ω : ZMod d × ZMod d ↦ antiLatinMultiChannelObs atk ω.1 ω.2) P :=
    condEntropyRVReal_pos_of_collision (ω₁ := (m₁, l₁)) (ω₂ := (m₂, l₂)) hne hobs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right (by linarith) hlog2

/-- **Maximum size of mutually orthogonal Latin squares over a prime-power order** (Section 11,
`\Label{S11}`, lines 1050–1052, citing MacNeish and Mann): over any finite field `K` (of prime-power
cardinality `q = Fintype.card K`), every family of mutually orthogonal Latin squares on `K` has size
at most `q - 1`, and this upper bound is attained. Recalled from
`PaperLib.Combinatorics.LatinSquare.Orthogonality`. -/
theorem mols_prime_pow_max_size.{u} (K : Type u) [Field K] [Fintype K] :
    (∀ {ι : Type u} [Fintype ι] (L : ι → LatinSquare K),
      LatinSquare.AreMutuallyOrthogonal L → Fintype.card ι ≤ Fintype.card K - 1) ∧
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → LatinSquare K),
      LatinSquare.AreMutuallyOrthogonal L ∧ Fintype.card ι = Fintype.card K - 1 := by
  refine ⟨fun {_} _ L hL ↦ ?_, ?_⟩
  · have hle := LatinSquare.card_add_one_le_of_areMutuallyOrthogonal hL
    omega
  · obtain ⟨ι, hι, L, hL, hcard⟩ := LatinSquare.exists_areMutuallyOrthogonal_card_add_one_eq K
    exact ⟨ι, hι, L, hL, by omega⟩

/-- Concrete non-vacuity witness for the multi-channel modified one-hop relay network
(`\Label{S11}`): `{antiLatinExample3A, antiLatinExample3B}` is a mutually decodable subset of size
`2` over `ZMod 3` that is imperfectly secret against every adaptive-active multi-channel attack. -/
theorem exists_nonvacuous_mutuallyDecodable_multiChannel :
    ∃ S : Finset (ZMod 3 → ZMod 3 → ZMod 3),
      IsMutuallyDecodable S ∧ S.card = 2 ∧
      (∀ atk : AntiLatinMultiChannelAttack 3, (∀ z₁ : ZMod 3, atk.secondChannel z₁ ∈ S) →
        ¬ ∃ ψ : ZMod 3 × ZMod 3 → ZMod 3,
          ∀ m l : ZMod 3, ψ (antiLatinMultiChannelObs atk m l) = m) := by
  classical
  let S : Finset (ZMod 3 → ZMod 3 → ZMod 3) := {antiLatinExample3A, antiLatinExample3B}
  have hab : antiLatinExample3A ≠ antiLatinExample3B := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    exact absurd h01 (by decide)
  have hS : IsMutuallyDecodable S := by
    refine ⟨fun a ha ↦ ?_, fun a ha b hb hne ↦ ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact isAntiLatinSquare_antiLatinExample3A
      · exact isAntiLatinSquare_antiLatinExample3B
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact isAntiLatinDecodable_example3
      · exact isAntiLatinDecodable_example3.symm
      · exact (hne rfl).elim
  exact ⟨S, hS, Finset.card_pair hab,
    fun atk hatk ↦ not_exists_recovery_antiLatinMultiChannelObs hS atk hatk⟩

end Papers.arxiv_2311_10297

end
