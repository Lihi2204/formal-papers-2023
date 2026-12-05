module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shahram Mohsenipour, "An Infinitary Generalization of the Brauer-Schur Theorem",
arXiv:2305.08403, https://arxiv.org/abs/2305.08403. Original paper copyright (c) 2023
Shahram Mohsenipour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2305_08403.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counterexamples and Non-Vacuity Checks for the Unmodified Inductive Step

This module formalizes the literal statement of the inductive step (`\label{inductive}`, lines
243--283 of `Infinitary_Brauer-Schur.tex`, `arXiv:2305.08403`)
together with compiling counterexamples on genuine combinatorial cube-union carriers (`cubeUnion`,
`vdwTower`, `IsSparseStepSeq`) and intended-domain non-vacuity checks.

Two literal discrepancies arise in the unmodified wording of `\label{inductive}`:

1. **Color mismatch (`TheoremInductiveFixedColor`)**: Option 1 finds a monochromatic configuration
   `C ∪ {d_i | 1 ≤ i}` in some color `γ : Fin c`, whereas Option 2 requires the restriction of `χ`
   to `D ∪ E` to take values in `[c - 1]` (i.e., `val < c - 1`). Even when Option 1 allows an
   existentially quantified color `γ`, taking `c = 2`, `a = 1`, `k i = i + 1`, an even sparse step
   sequence `l`, and coloring `A` with `0 : Fin 2` and `B` with `1 : Fin 2` refutes both options
   (`not_theoremInductiveFixedColor`).
2. **Inclusion of `0` in `B` and `E` (`TheoremInductiveWithZero`)**: Even when Option 2 is relaxed
   to allow avoiding an existentially quantified color `γ : Fin c`, the zero-base cubes
   `B = cubeUnion (fun _ ↦ 0) l W` and `E = cubeUnion (fun _ ↦ 0) l' W` still contain `0`. Under
   the same `c = 2`, `a = 1`, `k i = i + 1`, and even `l`, coloring `A ∪ {0}` with `1 : Fin 2` and
   `B \ {0}` with `0 : Fin 2` refutes both options (`not_theoremInductiveWithZero`).

We also include intended-domain non-vacuity checks showing that the parameter hypotheses are
jointly inhabited with disjoint nonempty sets `A` and `B`, that Option 1 holds unconditionally for
`c = 1` as well as for a surjective `2`-coloring, and that Option 2 holds for the swapped
surjective `2`-coloring (`A ↦ 1`, `B ↦ 0`).

## Main declarations

- `Papers.arxiv_2305_08403.TheoremInductiveFixedColor`,
  `Papers.arxiv_2305_08403.theoremInductiveFixedColor_def`,
  `Papers.arxiv_2305_08403.theoremInductiveFixedColor_iff`: unmodified literal statement of
  `\label{inductive}` with fixed `[c - 1]` range restriction in Option 2.
- `Papers.arxiv_2305_08403.TheoremInductiveWithZero`,
  `Papers.arxiv_2305_08403.theoremInductiveWithZero_def`,
  `Papers.arxiv_2305_08403.theoremInductiveWithZero_iff`: relaxed color-quantified variant
  still retaining zero-base cube unions `B` and `E`.
- `Papers.arxiv_2305_08403.odd_mod_of_mem_cubeUnion_one_even`,
  `Papers.arxiv_2305_08403.even_of_mem_cubeUnion_even`,
  `Papers.arxiv_2305_08403.disjoint_cubeUnion_one_even`,
  `Papers.arxiv_2305_08403.vdwTower_le_succ`: parity, disjointness, and van der Waerden tower
  monotonicity lemmas for genuine cube unions.
- `Papers.arxiv_2305_08403.theoremInductive_one_color`,
  `Papers.arxiv_2305_08403.exists_surjective_option1_witness`,
  `Papers.arxiv_2305_08403.exists_surjective_option2_witness`: intended-domain non-vacuity
  checks for the `c = 1` base case and surjective `2`-colorings realizing Option 1 and Option 2
  individually.
- `Papers.arxiv_2305_08403.exists_surjective_counterexample_coloring_fixedColor`,
  `Papers.arxiv_2305_08403.not_theoremInductiveFixedColor`,
  `Papers.arxiv_2305_08403.exists_surjective_counterexample_coloring_withZero`,
  `Papers.arxiv_2305_08403.not_theoremInductiveWithZero`: surjective `2`-coloring
  counterexamples and full refutations of both unmodified statement variants.

## Source correspondence

Corresponds to Section 3, Theorem 3.1 (`\label{inductive}`, lines 243--283) of
`Infinitary_Brauer-Schur.tex` (`arXiv:2305.08403`).

## Formalization Notes

See `TheoremInductiveFixedColor`, `TheoremInductiveWithZero`, `not_theoremInductiveFixedColor`,
and `not_theoremInductiveWithZero` above for the two literal statement discrepancies in
`\label{inductive}` (lines 243--283).
-/

public section

namespace Papers.arxiv_2305_08403

/-! ### 1. Unmodified statement predicates for Theorem 3.1 -/

section Statements

/-- Literal formalization of the unmodified inductive step (`\label{inductive}`, lines 243--283):
Option 1 allows a monochromatic configuration `C ∪ {d_i | 1 ≤ i}` in an arbitrary color `γ : Fin c`
(strictly weaker than fixing `γ = c`), while Option 2 requires the restriction of `χ` to `D ∪ E`
to take values in `[c - 1]` (i.e., `val < c - 1`), with `B` and `E` having constant base `0`. -/
def TheoremInductiveFixedColor : Prop :=
  ∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
    ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
    ∀ (l : ℕ → ℕ), 0 < l 1 →
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
    ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
        cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
      (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆
            cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
          (γ : Fin c),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
      (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
        ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)),
          ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
            (χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩).1 < c - 1)

/-- Definitional equality for `TheoremInductiveFixedColor`. -/
theorem theoremInductiveFixedColor_def :
    TheoremInductiveFixedColor =
      (∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
        ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
          (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
        ∀ (l : ℕ → ℕ), 0 < l 1 →
          (∀ i, 2 ≤ i →
            ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
        ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
          (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
            ∃ (hC : cubeUnion a' d k ⊆
                cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hd : ∀ i, 1 ≤ i →
                d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
              (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
          (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
            (∀ i, 2 ≤ i →
              ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
            ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)),
              ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
                  cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
                (χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩).1 < c - 1)) := by
  rfl

/-- Unfolding equivalence for `TheoremInductiveFixedColor`. -/
theorem theoremInductiveFixedColor_iff :
    TheoremInductiveFixedColor ↔
      (∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
        ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
          (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
        ∀ (l : ℕ → ℕ), 0 < l 1 →
          (∀ i, 2 ≤ i →
            ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
        ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
          (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
            ∃ (hC : cubeUnion a' d k ⊆
                cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hd : ∀ i, 1 ≤ i →
                d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
              (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
          (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
            (∀ i, 2 ≤ i →
              ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
            ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)),
              ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
                  cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
                (χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩).1 < c - 1)) := by
  rfl

/-- Color-relaxed variant of the inductive step: Option 1 gives a
monochromatic configuration `C ∪ {d_i | 1 ≤ i}` in some color `γ : Fin c`, and Option 2 requires
`D ∪ E` to avoid some color `γ : Fin c`, while still keeping zero-base cube unions `B` and `E`
(which include `0`). -/
def TheoremInductiveWithZero : Prop :=
  ∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
    ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
    ∀ (l : ℕ → ℕ), 0 < l 1 →
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
    ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
        cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
      (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆
            cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
          (γ : Fin c),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
      (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
        ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
          (γ : Fin c),
          ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
            χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ)

/-- Definitional equality for `TheoremInductiveWithZero`. -/
theorem theoremInductiveWithZero_def :
    TheoremInductiveWithZero =
      (∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
        ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
          (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
        ∀ (l : ℕ → ℕ), 0 < l 1 →
          (∀ i, 2 ≤ i →
            ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
        ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
          (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
            ∃ (hC : cubeUnion a' d k ⊆
                cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hd : ∀ i, 1 ≤ i →
                d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
              (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
          (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
            (∀ i, 2 ≤ i →
              ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
            ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
                  cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
                χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ)) := by
  rfl

/-- Unfolding equivalence for `TheoremInductiveWithZero`. -/
theorem theoremInductiveWithZero_iff :
    TheoremInductiveWithZero ↔
      (∀ (c a : ℕ), 1 ≤ c → 1 ≤ a →
        ∀ (k : ℕ → ℕ), 2 ≤ k 1 → (∀ i, 1 ≤ i → k i ≤ k (i + 1)) →
          (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) →
        ∀ (l : ℕ → ℕ), 0 < l 1 →
          (∀ i, 2 ≤ i →
            ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) →
        ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c),
          (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
            ∃ (hC : cubeUnion a' d k ⊆
                cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hd : ∀ i, 1 ≤ i →
                d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
              (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
          (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
            (∀ i, 2 ≤ i →
              ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
            ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
                cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
              (γ : Fin c),
              ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
                  cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c)),
                χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ)) := by
  rfl

end Statements

/-! ### 2. Parity, disjointness, and van der Waerden tower monotonicity -/

section ParityAndTower

private lemma even_sum_steps {d x : ℕ → ℕ} {i : ℕ} (hd : ∀ j, 1 ≤ j → Even (d j)) :
    Even (∑ j ∈ Finset.Icc 1 i, x j * d j) := by
  classical
  refine Finset.sum_induction (fun j ↦ x j * d j) Even (fun _ _ ha hb ↦ ha.add hb)
    Even.zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨r, hr⟩ := hd j hj1
  exact ⟨x j * r, by rw [hr, Nat.mul_add]⟩

/-- Every element of `cubeUnion (fun _ ↦ 1) d k` is odd modulo `2` when `d i` is even for all
`1 ≤ i`. -/
theorem odd_mod_of_mem_cubeUnion_one_even {d k : ℕ → ℕ} (hd : ∀ i, 1 ≤ i → Even (d i))
    {m : ℕ} (hm : m ∈ cubeUnion (fun _ ↦ 1) d k) : m % 2 = 1 := by
  obtain ⟨i, _, hmi⟩ := mem_cubeUnion_iff.mp hm
  obtain ⟨x, _, rfl⟩ := mem_cubeLevel_iff.mp hmi
  rcases even_sum_steps (x := x) (i := i) hd with ⟨r, hr⟩
  omega

/-- Every element of `cubeUnion a d k` is even when `a i` and `d i` are even for all `1 ≤ i`. -/
theorem even_of_mem_cubeUnion_even {a d k : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → Even (a i)) (hd : ∀ i, 1 ≤ i → Even (d i))
    {m : ℕ} (hm : m ∈ cubeUnion a d k) : Even m := by
  obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
  obtain ⟨x, _, rfl⟩ := mem_cubeLevel_iff.mp hmi
  exact (ha i hi).add (even_sum_steps hd)

/-- The unit-base cube union `cubeUnion (fun _ ↦ 1) d₁ k₁` is disjoint from any even-base cube
union `cubeUnion a₂ d₂ k₂` when both step sequences `d₁` and `d₂` are even on `1 ≤ i`. -/
theorem disjoint_cubeUnion_one_even {a₂ d₁ d₂ k₁ k₂ : ℕ → ℕ}
    (hd₁ : ∀ i, 1 ≤ i → Even (d₁ i))
    (ha₂ : ∀ i, 1 ≤ i → Even (a₂ i)) (hd₂ : ∀ i, 1 ≤ i → Even (d₂ i)) :
    Disjoint (cubeUnion (fun _ ↦ 1) d₁ k₁) (cubeUnion a₂ d₂ k₂) := by
  rw [Set.disjoint_left]
  intro m hm₁ hm₂
  have hmod : m % 2 = 1 := odd_mod_of_mem_cubeUnion_one_even hd₁ hm₁
  rcases even_of_mem_cubeUnion_even ha₂ hd₂ hm₂ with ⟨s, rfl⟩
  omega

/-- Monotonicity of `vdwTower k c` along `1 ≤ i ≤ i + 1` when `1 ≤ c` and `k` is positive and
monotone on `1 ≤ i`. -/
theorem vdwTower_le_succ {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hk : ∀ i, 1 ≤ i → 1 ≤ k i) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    {i : ℕ} (hi : 1 ≤ i) :
    vdwTower k c i ≤ vdwTower k c (i + 1) := by
  rw [vdwTower_eq k c hi, vdwTower_succ]
  have hprod_le :
      ∏ j ∈ Finset.Ico 1 i, vdwTower k c j ≤
        ∏ j ∈ Finset.Ico 1 (i + 1), vdwTower k c j := by
    rw [Finset.prod_Ico_succ_top hi]
    exact Nat.le_mul_of_pos_right _ (vdwTower_pos hc hk i)
  have hpow_pos : 1 ≤ c ^ (∏ j ∈ Finset.Ico 1 i, vdwTower k c j) :=
    Nat.one_le_pow _ _ hc
  have hpow_le :
      c ^ (∏ j ∈ Finset.Ico 1 i, vdwTower k c j) ≤
        c ^ (∏ j ∈ Finset.Ico 1 (i + 1), vdwTower k c j) :=
    Nat.pow_le_pow_right hc hprod_le
  exact le_trans (Nat.vanDerWaerden_mono_left hpow_pos hpow_le (k i))
    (Nat.vanDerWaerden_mono_right _ (hk_mono i hi))

private lemma le_vdwTower_sq {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) :
    ∀ i, 1 ≤ i → k i ≤ vdwTower (fun t ↦ k t ^ 2) c i := by
  intro i hi
  have hk_pos : ∀ j, 1 ≤ j → 1 ≤ k j := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact le_trans (by omega) hk₁
      · exact le_trans (ih hm) (hk_mono m hm)
  have hsq_pos : ∀ j, 1 ≤ j → j < i → 1 ≤ k j ^ 2 := fun j hj _ ↦
    Nat.one_le_pow 2 _ (hk_pos j hj)
  have hle_sq : k i ≤ k i ^ 2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right (k i) (hk_pos i hi)
  exact le_trans hle_sq (le_vdwTower hc hi hsq_pos)

private lemma two_le_vdwTower_sq {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) {i : ℕ} (hi : 1 ≤ i) :
    2 ≤ vdwTower (fun t ↦ k t ^ 2) c i := by
  refine two_le_vdwTower hc ?_ ?_ hi
  · have h4 : 4 ≤ k 1 ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hk₁ hk₁
    omega
  · intro j hj
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul (hk_mono j hj) (hk_mono j hj)

private lemma singleton_step_mem_cubeUnion_zero {d w : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hw : ∀ j, 1 ≤ j → 2 ≤ w j) :
    d i ∈ cubeUnion (fun _ ↦ 0) d w := by
  refine cubeLevel_subset_cubeUnion hi ?_
  refine mem_cubeLevel_iff.mpr ⟨fun j ↦ if j = i then 1 else 0, fun j hj ↦ ?_, ?_⟩
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hji : j = i
    · simp only [hji, ite_true]
      exact lt_of_lt_of_le (by omega) (hw i hi)
    · simp only [hji, ite_false]
      exact lt_of_lt_of_le (by omega) (hw j hj1)
  · have hi_mem : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hi, le_rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hnot
      exact False.elim (hnot hi_mem)

private lemma mem_cubeUnion_base_at_one {a : ℕ} {d w : ℕ → ℕ} (hw : 1 ≤ w 1) :
    a ∈ cubeUnion (fun _ ↦ a) d w := by
  refine cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel fun j hj ↦ ?_)
  have hj' := Finset.mem_Icc.mp hj
  obtain rfl : j = 1 := by omega
  exact hw

private lemma mem_cubeUnion_var_base_at_one {a d k : ℕ → ℕ} (hk : 1 ≤ k 1) :
    a 1 ∈ cubeUnion a d k := by
  refine cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel fun j hj ↦ ?_)
  have hj' := Finset.mem_Icc.mp hj
  obtain rfl : j = 1 := by omega
  exact hk

private lemma sum_Icc_shift_head (c₀ : ℕ) (x l : ℕ → ℕ) (i : ℕ) :
    c₀ * l 1 + ∑ j ∈ Finset.Icc 1 i, x j * l (j + 1) =
      ∑ r ∈ Finset.Icc 1 (i + 1), (if r = 1 then c₀ else x (r - 1)) * l r := by
  induction i with
  | zero => simp
  | succ i ih =>
    conv_lhs =>
      rw [Finset.sum_Icc_succ_top (by omega), ← Nat.add_assoc, ih]
    conv_rhs =>
      rw [Finset.sum_Icc_succ_top (by omega)]
    simp

private lemma sum_Ico_shift_le {W l : ℕ → ℕ} (hW : ∀ j, 1 ≤ j → W j ≤ W (j + 1)) (i : ℕ) :
    ∑ j ∈ Finset.Ico 1 i, (W j - 1) * l (j + 1) ≤
      ∑ r ∈ Finset.Ico 1 (i + 1), (W r - 1) * l r := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [Finset.sum_Ico_succ_top hi, Finset.sum_Ico_succ_top (by omega)]
      refine Nat.add_le_add ih ?_
      exact Nat.mul_le_mul_right (l (i + 1)) (Nat.sub_le_sub_right (hW i hi) 1)

private lemma sparse_le_of_le {w l : ℕ → ℕ} (hw : ∀ j, 1 ≤ j → 2 ≤ w j)
    (hl : IsSparseStepSeq w l) : ∀ i j, 1 ≤ i → i ≤ j → l i ≤ l j := by
  intro i j hi hij
  induction j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      have hm1 : 1 ≤ m := le_trans hi him
      have hprev : l i ≤ l m := ih him
      have hsp := isSparseStepSeq_iff.mp hl (m + 1) (by omega)
      have hm_mem : m ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨hm1, by omega⟩
      have hterm : l m ≤ (w m - 1) * l m := by
        have hw_m : 1 ≤ w m - 1 := by have := hw m hm1; omega
        simpa using Nat.mul_le_mul_right (l m) hw_m
      have hsum_ge :
          (w m - 1) * l m ≤ ∑ r ∈ Finset.Ico 1 (m + 1), (w r - 1) * l r :=
        Finset.single_le_sum (f := fun r ↦ (w r - 1) * l r)
          (fun _ _ ↦ Nat.zero_le _) hm_mem
      exact le_trans hprev (le_of_lt (lt_of_le_of_lt (le_trans hterm hsum_ge) hsp))

private lemma two_le_succ_sq_mono (i : ℕ) :
    (i + 1) ^ 2 ≤ ((i + 1) + 1) ^ 2 := by
  rw [pow_two, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma sparse_cond_of_isSparseStepSeq {w l : ℕ → ℕ} (hl : IsSparseStepSeq w l) :
    0 < l 1 ∧ ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i :=
  ⟨hl.pos le_rfl, fun i hi ↦ isSparseStepSeq_iff.mp hl i (by omega)⟩

private lemma succ_seq_two_le_one : 2 ≤ (fun i : ℕ ↦ i + 1) 1 := by dsimp only; omega

private lemma succ_seq_mono : ∀ i : ℕ, 1 ≤ i → (fun t ↦ t + 1) i ≤ (fun t ↦ t + 1) (i + 1) :=
  fun _ _ ↦ by dsimp only; omega

private lemma succ_seq_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ (fun t ↦ t + 1) i :=
  fun M ↦ ⟨M + 1, by omega, by dsimp only; omega⟩

private lemma two_le_vdwTower_succ_sq :
    ∀ j, 1 ≤ j → 2 ≤ vdwTower (fun t ↦ (t + 1) ^ 2) 2 j :=
  fun _ hj ↦ two_le_vdwTower_sq (k := fun t ↦ t + 1) (by omega)
    succ_seq_two_le_one succ_seq_mono hj

private lemma not_option1_of_disjoint_colors {a : ℕ} {k l W : ℕ → ℕ} (hk₁ : 1 ≤ k 1)
    {χ : ↥(cubeUnion (fun _ ↦ a) l W ∪ cubeUnion (fun _ ↦ 0) l W) → Fin 2}
    {cA cB : Fin 2} (hne : cA ≠ cB)
    (hχA : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ a) l W), χ ⟨m, Or.inl hm⟩ = cA)
    (hχB : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 0) l W), 1 ≤ m → χ ⟨m, Or.inr hm⟩ = cB) :
    ¬ (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l W)
          (hd : ∀ i, 1 ≤ i → d i ∈ cubeUnion (fun _ ↦ 0) l W) (γ : Fin 2),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) := by
  rintro ⟨a', d, had, hC, hd, γ, hγC, hγd⟩
  have ha1 : a' 1 ∈ cubeUnion a' d k := mem_cubeUnion_var_base_at_one hk₁
  have h1 := hγC (a' 1) ha1
  have h2 := hγd 1 le_rfl
  rw [hχA (a' 1) (hC ha1)] at h1
  rw [hχB (d 1) (hd 1 le_rfl) (had 1 le_rfl).2] at h2
  exact hne (h1.trans h2.symm)

end ParityAndTower

/-! ### 3. Intended-domain non-vacuity checks -/

section NonVacuity

/-- Base-case non-vacuity (`c = 1`): Option 1 of the inductive step holds unconditionally for
every `1 ≤ a`, every monotone positive `k` with `2 ≤ k 1`, every sparse step sequence `l`, and
every coloring `χ` into `Fin 1`, with `a' i = a` and `d i = l i`. -/
theorem theoremInductive_one_color {a : ℕ} (ha : 1 ≤ a)
    {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    {l : ℕ → ℕ} (hl : IsSparseStepSeq (vdwTower (fun t ↦ k t ^ 2) 1) l)
    (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) 1) ∪
      cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 1)) → Fin 1) :
    ∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
      ∃ (hC : cubeUnion a' d k ⊆
          cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) 1))
        (hd : ∀ i, 1 ≤ i →
          d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 1))
        (γ : Fin 1),
        (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
        (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ) := by
  have hk_le_W : ∀ j, 1 ≤ j → k j ≤ vdwTower (fun t ↦ k t ^ 2) 1 j :=
    le_vdwTower_sq le_rfl hk₁ hk_mono
  have htwo_W : ∀ j, 1 ≤ j → 2 ≤ vdwTower (fun t ↦ k t ^ 2) 1 j :=
    fun j hj ↦ two_le_vdwTower_sq le_rfl hk₁ hk_mono hj
  refine ⟨fun _ ↦ a, l, fun i hi ↦ ⟨ha, hl.pos hi⟩,
    cubeUnion_mono_length hk_le_W,
    fun i hi ↦ singleton_step_mem_cubeUnion_zero hi htwo_W, 0,
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Positive Option 1 witness on `Fin 2`: for `c = 2`, `a = 1`, `k i = i + 1`, and a sparse step
sequence `l`, there exists a surjective `2`-coloring of `A ∪ B` realizing Option 1 with `γ = 0`,
`a' i = 1`, and `d i = l (i + 1)`. -/
theorem exists_surjective_option1_witness :
    ∃ (k l : ℕ → ℕ),
      2 ≤ k 1 ∧ (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l j < l i) ∧
      ∃ χ : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2) ∪
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)) → Fin 2,
        Function.Surjective χ ∧
        ∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
          ∃ (hC : cubeUnion a' d k ⊆
              cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2))
            (hd : ∀ i, 1 ≤ i →
              d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
            (γ : Fin 2),
            (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
            (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let W : ℕ → ℕ := vdwTower (fun t ↦ k t ^ 2) 2
  obtain ⟨l, hl⟩ := exists_isSparseStepSeq W
  have hW₁ : 4 ≤ W 1 := by
    have hle := le_vdwTower (k := fun t ↦ k t ^ 2) (c := 2) (by omega) le_rfl
      (fun j _ _ ↦ Nat.one_le_pow 2 (k j) (by dsimp [k]; omega))
    simpa [W, k] using hle
  have hl1_pos : 0 < l 1 := hl.pos le_rfl
  have h2l1_lt_l2 : 2 * l 1 < l 2 := by
    have hsp := isSparseStepSeq_iff.mp hl 2 (by omega)
    have h2 : 2 * l 1 ≤ (W 1 - 1) * l 1 := by
      have hW1_sub : 2 ≤ W 1 - 1 := by omega
      exact Nat.mul_le_mul_right (l 1) hW1_sub
    simp only [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton] at hsp
    exact lt_of_le_of_lt h2 hsp
  have h1_mem_A : 1 ∈ cubeUnion (fun _ ↦ 1) l W :=
    mem_cubeUnion_base_at_one (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  have h2l1_mem_B : 2 * l 1 ∈ cubeUnion (fun _ ↦ 0) l W := by
    refine cubeLevel_subset_cubeUnion le_rfl ?_
    refine mem_cubeLevel_iff.mpr ⟨fun j ↦ if j = 1 then 2 else 0, fun j hj ↦ ?_, ?_⟩
    · have hj' := Finset.mem_Icc.mp hj
      obtain rfl : j = 1 := by omega
      simpa using lt_of_lt_of_le (by omega) hW₁
    · simp
  let χ : ↥(cubeUnion (fun _ ↦ 1) l W ∪ cubeUnion (fun _ ↦ 0) l W) → Fin 2 :=
    fun m ↦ if m.1 = 2 * l 1 then 1 else 0
  have hC_sub : cubeUnion (fun _ ↦ 1) (fun i ↦ l (i + 1)) k ⊆ cubeUnion (fun _ ↦ 1) l W := by
    intro m hm
    obtain ⟨i, _, hmi⟩ := mem_cubeUnion_iff.mp hm
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hmi
    refine cubeLevel_subset_cubeUnion (i := i + 1) (by omega) ?_
    refine mem_cubeLevel_iff.mpr ⟨fun r ↦ if r = 1 then 0 else x (r - 1), fun r hr ↦ ?_, ?_⟩
    · have hr' := Finset.mem_Icc.mp hr
      by_cases hr1 : r = 1
      · subst hr1
        simp only [ite_true]
        exact lt_of_lt_of_le (by omega) (two_le_vdwTower_succ_sq 1 le_rfl)
      · have hr2 : 2 ≤ r := by omega
        have hrm : r - 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_lt : x (r - 1) < k (r - 1) := hx (r - 1) hrm
        have hk_le : k (r - 1) ≤ W r :=
          le_trans (by dsimp [k]; omega)
            (le_vdwTower_sq (k := fun t ↦ t + 1) (by omega)
              succ_seq_two_le_one succ_seq_mono r (by omega))
        simpa [hr1] using lt_of_lt_of_le hx_lt hk_le
    · have hshift := sum_Icc_shift_head 0 x l i
      simp only [Nat.zero_mul, Nat.zero_add] at hshift
      rw [hshift]
  have hd_mem : ∀ i, 1 ≤ i → l (i + 1) ∈ cubeUnion (fun _ ↦ 0) l W :=
    fun i _ ↦ singleton_step_mem_cubeUnion_zero (by omega) two_le_vdwTower_succ_sq
  have hl_mono : ∀ i j, 1 ≤ i → i ≤ j → l i ≤ l j :=
    sparse_le_of_le two_le_vdwTower_succ_sq hl
  have hC_ne : ∀ m ∈ cubeUnion (fun _ ↦ 1) (fun i ↦ l (i + 1)) k, m ≠ 2 * l 1 := by
    intro m hm
    obtain ⟨i, _, hmi⟩ := mem_cubeUnion_iff.mp hm
    obtain ⟨x, _, rfl⟩ := mem_cubeLevel_iff.mp hmi
    by_cases hall : ∀ j ∈ Finset.Icc 1 i, x j = 0
    · have hsum0 : ∑ j ∈ Finset.Icc 1 i, x j * l (j + 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hall j hj]
      rw [hsum0]
      omega
    · push Not at hall
      obtain ⟨j, hj, hxj⟩ := hall
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hterm : l 2 ≤ x j * l (j + 1) := by
        have hl2_le : l 2 ≤ l (j + 1) := hl_mono 2 (j + 1) (by omega) (by omega)
        exact le_trans hl2_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hxj))
      have hsum_ge :
          l 2 ≤ ∑ r ∈ Finset.Icc 1 i, x r * l (r + 1) :=
        le_trans hterm
          (Finset.single_le_sum (f := fun r ↦ x r * l (r + 1)) (fun _ _ ↦ Nat.zero_le _) hj)
      omega
  refine ⟨k, l, succ_seq_two_le_one, succ_seq_mono, succ_seq_unbdd,
    (sparse_cond_of_isSparseStepSeq hl).1, (sparse_cond_of_isSparseStepSeq hl).2, χ, ?_,
    fun _ ↦ 1, fun i ↦ l (i + 1), fun i _ ↦ ⟨le_rfl, hl.pos (by omega)⟩, hC_sub, hd_mem, 0,
    fun m hm ↦ ?_, fun i hi ↦ ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨⟨1, Or.inl h1_mem_A⟩, by simp [χ, show (1 : ℕ) ≠ 2 * l 1 by omega]⟩
    · exact ⟨⟨2 * l 1, Or.inr h2l1_mem_B⟩, by simp [χ]⟩
    · omega
  · simp [χ, hC_ne m hm]
  · have hne : l (i + 1) ≠ 2 * l 1 := by
      have hge := hl_mono 2 (i + 1) (by omega) (by omega)
      omega
    simp [χ, hne]

/-- Positive Option 2 witness on `Fin 2`: for `c = 2`, `a = 1`, `k i = i + 1`, and an even sparse
step sequence `l`, coloring `A` by `1 : Fin 2` and `B` by `0 : Fin 2` gives a surjective
`2`-coloring where Option 1 fails while Option 2 holds (with `b = l 1` and `l' i = l (i + 1)`). -/
theorem exists_surjective_option2_witness :
    ∃ (k l : ℕ → ℕ),
      2 ≤ k 1 ∧ (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l j < l i) ∧
      ∃ χ : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2) ∪
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)) → Fin 2,
        Function.Surjective χ ∧
        ¬ (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
          ∃ (hC : cubeUnion a' d k ⊆
              cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2))
            (hd : ∀ i, 1 ≤ i →
              d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
            (γ : Fin 2),
            (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
            (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∧
        (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
          (∀ i, 2 ≤ i →
            ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l' j < l' i) ∧
          ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
              cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
            (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
              cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)),
            ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ∪
                cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2)),
              (χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩).1 < 2 - 1) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let W : ℕ → ℕ := vdwTower (fun t ↦ k t ^ 2) 2
  obtain ⟨l, hl, hl_even⟩ := exists_even_isSparseStepSeq W
  have hsq_pos : ∀ j, 1 ≤ j → 1 ≤ k j ^ 2 :=
    fun j _ ↦ Nat.one_le_pow 2 (k j) (by dsimp [k]; omega)
  have hW_step : ∀ j, 1 ≤ j → W j ≤ W (j + 1) := fun j hj ↦
    vdwTower_le_succ (by omega) hsq_pos (fun t _ ↦ two_le_succ_sq_mono t) hj
  have h1_mem_A : 1 ∈ cubeUnion (fun _ ↦ 1) l W :=
    mem_cubeUnion_base_at_one (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  have h0_mem_B : 0 ∈ cubeUnion (fun _ ↦ 0) l W :=
    zero_mem_cubeUnion (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  let χ : ↥(cubeUnion (fun _ ↦ 1) l W ∪ cubeUnion (fun _ ↦ 0) l W) → Fin 2 :=
    fun m ↦ if m.1 % 2 = 1 then 1 else 0
  have hχ_A : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 1) l W), χ ⟨m, Or.inl hm⟩ = 1 := by
    intro m hm
    have hmod := odd_mod_of_mem_cubeUnion_one_even hl_even hm
    simp [χ, hmod]
  have hχ_B : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 0) l W), χ ⟨m, Or.inr hm⟩ = 0 := by
    intro m hm
    rcases even_of_mem_cubeUnion_even (fun _ _ ↦ Even.zero) hl_even hm with ⟨s, hs⟩
    have hmod : m % 2 = 0 := by omega
    simp [χ, hmod]
  have hshift_sub : ∀ (c₀ : ℕ), c₀ < 2 →
      cubeUnion (fun _ ↦ c₀ * l 1) (fun i ↦ l (i + 1)) W ⊆ cubeUnion (fun _ ↦ 0) l W := by
    intro c₀ hc₀ m hm
    obtain ⟨i, _, hmi⟩ := mem_cubeUnion_iff.mp hm
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hmi
    refine cubeLevel_subset_cubeUnion (i := i + 1) (by omega) ?_
    refine mem_cubeLevel_iff.mpr ⟨fun r ↦ if r = 1 then c₀ else x (r - 1), fun r hr ↦ ?_, ?_⟩
    · have hr' := Finset.mem_Icc.mp hr
      by_cases hr1 : r = 1
      · subst hr1
        simpa using lt_of_lt_of_le hc₀ (two_le_vdwTower_succ_sq 1 le_rfl)
      · have hr2 : 2 ≤ r := by omega
        have hrm : r - 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_lt : x (r - 1) < W (r - 1) := hx (r - 1) hrm
        have hW_r : W (r - 1) ≤ W r := by
          have := hW_step (r - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        simpa [hr1] using lt_of_lt_of_le hx_lt hW_r
    · rw [Nat.zero_add, sum_Icc_shift_head]
  refine ⟨k, l, succ_seq_two_le_one, succ_seq_mono, succ_seq_unbdd,
    (sparse_cond_of_isSparseStepSeq hl).1, (sparse_cond_of_isSparseStepSeq hl).2, χ, ?_,
    not_option1_of_disjoint_colors (by dsimp [k]; omega) (by decide) hχ_A
      (fun m hm _ ↦ hχ_B m hm),
    l 1, fun i ↦ l (i + 1), hl.pos le_rfl, hl.pos (by omega), ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨⟨0, Or.inr h0_mem_B⟩, hχ_B 0 h0_mem_B⟩
    · exact ⟨⟨1, Or.inl h1_mem_A⟩, hχ_A 1 h1_mem_A⟩
    · omega
  · intro i hi
    exact lt_of_le_of_lt (sum_Ico_shift_le hW_step i)
      (isSparseStepSeq_iff.mp hl (i + 1) (by omega))
  · simpa using hshift_sub 1 (by omega)
  · simpa using hshift_sub 0 (by omega)
  · intro m hm
    have hmB : m ∈ cubeUnion (fun _ ↦ 0) l W :=
      Set.union_subset (by simpa using hshift_sub 1 (by omega))
        (by simpa using hshift_sub 0 (by omega)) hm
    have hval : χ ⟨m, Or.inr hmB⟩ = 0 := hχ_B m hmB
    simp [hval]

end NonVacuity

/-! ### 4. Counterexamples to the unmodified Theorem 3.1 variants -/

section Counterexamples

/-- Explicit surjective `2`-coloring counterexample to `TheoremInductiveFixedColor` (`c = 2`,
`a = 1`, `k i = i + 1`, even sparse `l`), coloring odd elements (containing `A`) with `0 : Fin 2`
and even elements (containing `B`) with `1 : Fin 2`. -/
theorem exists_surjective_counterexample_coloring_fixedColor :
    ∃ (k l : ℕ → ℕ),
      2 ≤ k 1 ∧ (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l j < l i) ∧
      ∃ χ : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2) ∪
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)) → Fin 2,
        Function.Surjective χ ∧
        ¬ ((∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
              ∃ (hC : cubeUnion a' d k ⊆
                  cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (hd : ∀ i, 1 ≤ i →
                  d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (γ : Fin 2),
                (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
                (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
           (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
              (∀ i, 2 ≤ i →
                ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l' j < l' i) ∧
              ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
                  cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
                  cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)),
                ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ∪
                    cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2)),
                  (χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩).1 < 2 - 1)) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let W : ℕ → ℕ := vdwTower (fun t ↦ k t ^ 2) 2
  obtain ⟨l, hl, hl_even⟩ := exists_even_isSparseStepSeq W
  have h1_mem_A : 1 ∈ cubeUnion (fun _ ↦ 1) l W :=
    mem_cubeUnion_base_at_one (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  have h0_mem_B : 0 ∈ cubeUnion (fun _ ↦ 0) l W :=
    zero_mem_cubeUnion (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  let χ : ↥(cubeUnion (fun _ ↦ 1) l W ∪ cubeUnion (fun _ ↦ 0) l W) → Fin 2 :=
    fun m ↦ if m.1 % 2 = 1 then 0 else 1
  have hχ_A : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 1) l W), χ ⟨m, Or.inl hm⟩ = 0 := by
    intro m hm
    have hmod := odd_mod_of_mem_cubeUnion_one_even hl_even hm
    simp [χ, hmod]
  have hχ_B : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 0) l W), χ ⟨m, Or.inr hm⟩ = 1 := by
    intro m hm
    rcases even_of_mem_cubeUnion_even (fun _ _ ↦ Even.zero) hl_even hm with ⟨s, hs⟩
    have hmod : m % 2 = 0 := by omega
    simp [χ, hmod]
  refine ⟨k, l, succ_seq_two_le_one, succ_seq_mono, succ_seq_unbdd,
    (sparse_cond_of_isSparseStepSeq hl).1, (sparse_cond_of_isSparseStepSeq hl).2, χ, ?_, ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨⟨1, Or.inl h1_mem_A⟩, hχ_A 1 h1_mem_A⟩
    · exact ⟨⟨0, Or.inr h0_mem_B⟩, hχ_B 0 h0_mem_B⟩
    · omega
  · rintro (hopt1 | ⟨b, l', _, _, _, hD, hE, hχDE⟩)
    · exact not_option1_of_disjoint_colors (by dsimp [k]; omega) (by decide) hχ_A
        (fun m hm _ ↦ hχ_B m hm) hopt1
    · have h0_mem_E : 0 ∈ cubeUnion (fun _ ↦ 0) l' W :=
        zero_mem_cubeUnion (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
      have h0_lt := hχDE 0 (Or.inr h0_mem_E)
      have h0_val : χ ⟨0, Or.inr (Set.union_subset hD hE (Or.inr h0_mem_E))⟩ = 1 :=
        hχ_B 0 (hE h0_mem_E)
      rw [h0_val] at h0_lt
      omega

/-- Refutation of `TheoremInductiveFixedColor`: the unmodified literal statement of
`\label{inductive}` with `[c - 1]` range restriction in Option 2 fails on genuine cube unions. -/
theorem not_theoremInductiveFixedColor : ¬ TheoremInductiveFixedColor := by
  intro h
  obtain ⟨k, l, hk₁, hk_mono, hk_unbdd, hl₁, hl_step, χ, _, hfail⟩ :=
    exists_surjective_counterexample_coloring_fixedColor
  exact hfail (theoremInductiveFixedColor_iff.mp h 2 1 (by omega) le_rfl
    k hk₁ hk_mono hk_unbdd l hl₁ hl_step χ)

/-- Explicit surjective `2`-coloring counterexample to `TheoremInductiveWithZero` (`c = 2`,
`a = 1`, `k i = i + 1`, even sparse `l`), coloring `A ∪ {0}` with `1 : Fin 2` and `B \ {0}` with
`0 : Fin 2`. -/
theorem exists_surjective_counterexample_coloring_withZero :
    ∃ (k l : ℕ → ℕ),
      2 ≤ k 1 ∧ (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l j < l i) ∧
      ∃ χ : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2) ∪
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2)) → Fin 2,
        Function.Surjective χ ∧
        ¬ ((∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
              ∃ (hC : cubeUnion a' d k ⊆
                  cubeUnion (fun _ ↦ 1) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (hd : ∀ i, 1 ≤ i →
                  d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (γ : Fin 2),
                (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
                (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ)) ∨
           (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
              (∀ i, 2 ≤ i →
                ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) 2 j - 1) * l' j < l' i) ∧
              ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
                  cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2) ⊆
                  cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) 2))
                (γ : Fin 2),
                ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) 2) ∪
                    cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) 2)),
                  χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ)) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let W : ℕ → ℕ := vdwTower (fun t ↦ k t ^ 2) 2
  obtain ⟨l, hl, hl_even⟩ := exists_even_isSparseStepSeq W
  have h0_mem_B : 0 ∈ cubeUnion (fun _ ↦ 0) l W :=
    zero_mem_cubeUnion (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
  have hl1_mem_B : l 1 ∈ cubeUnion (fun _ ↦ 0) l W :=
    singleton_step_mem_cubeUnion_zero le_rfl two_le_vdwTower_succ_sq
  let χ : ↥(cubeUnion (fun _ ↦ 1) l W ∪ cubeUnion (fun _ ↦ 0) l W) → Fin 2 :=
    fun m ↦ if m.1 = 0 ∨ m.1 % 2 = 1 then 1 else 0
  have hχ_A : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 1) l W), χ ⟨m, Or.inl hm⟩ = 1 := by
    intro m hm
    have hmod := odd_mod_of_mem_cubeUnion_one_even hl_even hm
    simp [χ, hmod]
  have hχ_B_pos : ∀ m (hm : m ∈ cubeUnion (fun _ ↦ 0) l W), 1 ≤ m →
      χ ⟨m, Or.inr hm⟩ = 0 := by
    intro m hm hm_pos
    rcases even_of_mem_cubeUnion_even (fun _ _ ↦ Even.zero) hl_even hm with ⟨s, hs⟩
    have hne0 : m ≠ 0 := by omega
    have hmod : m % 2 ≠ 1 := by omega
    simp [χ, hne0, hmod]
  refine ⟨k, l, succ_seq_two_le_one, succ_seq_mono, succ_seq_unbdd,
    (sparse_cond_of_isSparseStepSeq hl).1, (sparse_cond_of_isSparseStepSeq hl).2, χ, ?_, ?_⟩
  · rintro ⟨_ | _ | n, hn⟩
    · exact ⟨⟨l 1, Or.inr hl1_mem_B⟩, hχ_B_pos (l 1) hl1_mem_B (hl.pos le_rfl)⟩
    · exact ⟨⟨0, Or.inr h0_mem_B⟩, by simp [χ]⟩
    · omega
  · rintro (hopt1 | ⟨b, l', hb, _, _, hD, hE, γ, hχDE⟩)
    · exact not_option1_of_disjoint_colors (by dsimp [k]; omega) (by decide)
        hχ_A hχ_B_pos hopt1
    · have h0_mem_E : 0 ∈ cubeUnion (fun _ ↦ 0) l' W :=
        zero_mem_cubeUnion (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
      have hb_mem_D : b ∈ cubeUnion (fun _ ↦ b) l' W :=
        mem_cubeUnion_base_at_one (le_trans (by omega) (two_le_vdwTower_succ_sq 1 le_rfl))
      have h0_ne := hχDE 0 (Or.inr h0_mem_E)
      have hb_ne := hχDE b (Or.inl hb_mem_D)
      have h0_val : χ ⟨0, Or.inr (Set.union_subset hD hE (Or.inr h0_mem_E))⟩ = 1 := by
        simp [χ]
      have hb_val : χ ⟨b, Or.inr (Set.union_subset hD hE (Or.inl hb_mem_D))⟩ = 0 :=
        hχ_B_pos b (hD hb_mem_D) hb
      rw [h0_val] at h0_ne
      rw [hb_val] at hb_ne
      rcases γ with ⟨_ | _ | n, hn⟩
      · exact hb_ne rfl
      · exact h0_ne rfl
      · omega

/-- Refutation of `TheoremInductiveWithZero`: even when Option 2 allows avoiding an existentially
quantified color `γ : Fin c`, keeping zero-base cube unions `B` and `E` renders the statement
false on genuine cube unions. -/
theorem not_theoremInductiveWithZero : ¬ TheoremInductiveWithZero := by
  intro h
  obtain ⟨k, l, hk₁, hk_mono, hk_unbdd, hl₁, hl_step, χ, _, hfail⟩ :=
    exists_surjective_counterexample_coloring_withZero
  exact hfail (theoremInductiveWithZero_iff.mp h 2 1 (by omega) le_rfl
    k hk₁ hk_mono hk_unbdd l hl₁ hl_step χ)

end Counterexamples

end Papers.arxiv_2305_08403
