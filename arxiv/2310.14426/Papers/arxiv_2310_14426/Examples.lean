module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The third positive
   element in the greedy $B_h$-set", arXiv:2310.14426v3 (submitted 2023-11-18; manuscript dated
   November 19, 2023), https://arxiv.org/abs/2310.14426v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2310_14426.BhSets

/-!
# Worked Examples of Sidon Sets and Non-$B_3$-Sets

This module formalizes the finite and infinite worked examples from Section 1 of Melvyn B.
Nathanson, *The third positive element in the greedy $B_h$-set* (`arXiv:2310.14426v3`). All
declarations are scoped inside `namespace Papers.arxiv_2310_14426`:

1. The four-element nonnegative integer set $A = \{0, 1, 3, 7\}$, its $2$-fold sumset
   $2A = \{0, 1, 2, 3, 4, 6, 7, 8, 10, 14\}$ and $3$-fold sumset
   $3A = \{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 21\}$, the representation count
   $r_{2, A}(n) = 1$ for all $n \in 2A$ establishing that $A$ is a Sidon ($B_2$) set, and the
   collision $3 + 3 + 3 = 1 + 1 + 7$ giving $r_{3, A}(9) = 2$ so that $A$ is not a $B_3$-set.
2. The infinite set $\{0, 1, 3, 3^2, 3^3, \ldots\} = \{0\} \cup \{3^i : i \in \mathbb{N}\}$, which
   is an infinite Sidon ($B_2$) set, together with the identity
   $3^i + 3^i + 3^i = 3^{i + 1} + 0 + 0$ for all $i \in \mathbb{N}$ showing that it is not a
   $B_3$-set.

## Main declarations

* `Finset.example0137`, `Finset.example0137_def`, `Finset.mem_example0137_iff`,
  `Finset.card_example0137`: the finite set `{0, 1, 3, 7} : Finset ℕ` and its basic API.
* `Finset.two_nsmul_example0137`, `Finset.three_nsmul_example0137`: explicit $2$-fold and $3$-fold
  sumsets of `Finset.example0137`.
* `Finset.unorderedAddRepCount_two_example0137`, `Finset.isAddSidonOfOrder_two_example0137`,
  `Finset.isAddSidon_example0137`: unit $2$-fold representation counts on `2 • example0137` and the
  $B_2$ / Sidon property of `Finset.example0137`.
* `Finset.example0137_three_add_three_add_three_eq`,
  `Finset.unorderedAddRepCount_three_nine_example0137`,
  `Finset.not_isAddSidonOfOrder_three_example0137`: the $3$-fold sum collision
  `3 + 3 + 3 = 1 + 1 + 7`, $r_{3, A}(9) = 2$, and failure of the $B_3$ property for
  `Finset.example0137`.
* `Set.powThreeZero`, `Set.powThreeZero_def`, `Set.mem_powThreeZero_iff`,
  `Set.zero_mem_powThreeZero`, `Set.pow_three_mem_powThreeZero`, `Set.powThreeZero_infinite`:
  the infinite set `{0} ∪ {3 ^ i | i : ℕ}` and its membership and infinitude lemmas.
* `Set.isAddSidon_powThreeZero`, `Set.isAddSidonOfOrder_two_powThreeZero`: the Sidon and $B_2$
  properties of `Set.powThreeZero`.
* `Set.powThreeZero_three_mul_pow_eq`, `Set.not_isAddSidonOfOrder_three_powThreeZero`: the identity
  `3 ^ i + 3 ^ i + 3 ^ i = 3 ^ (i + 1) + 0 + 0` and failure of the $B_3$ property for
  `Set.powThreeZero`.

## Source correspondence

Section 1 (`lines 180–191` and `228–232`) of `main.tex`:
* Lines `180–191`: `Finset.example0137`, `Finset.two_nsmul_example0137`,
  `Finset.three_nsmul_example0137`.
* Lines `228–229`: `Finset.unorderedAddRepCount_two_example0137`,
  `Finset.isAddSidonOfOrder_two_example0137`, `Finset.isAddSidon_example0137`,
  `Finset.example0137_three_add_three_add_three_eq`,
  `Finset.unorderedAddRepCount_three_nine_example0137`,
  `Finset.not_isAddSidonOfOrder_three_example0137`.
* Lines `230–232`: `Set.powThreeZero`, `Set.powThreeZero_infinite`, `Set.isAddSidon_powThreeZero`,
  `Set.isAddSidonOfOrder_two_powThreeZero`, `Set.powThreeZero_three_mul_pow_eq`,
  `Set.not_isAddSidonOfOrder_three_powThreeZero`.
-/

@[expose] public section

open scoped Pointwise

section
open Finset
namespace Papers.arxiv_2310_14426.Finset

/-! ### The Finite Set `{0, 1, 3, 7}` -/

/-- The four-element nonnegative integer set `{0, 1, 3, 7}`. -/
def example0137 : Finset ℕ := {0, 1, 3, 7}

/-- Definitional equality unfolding `Finset.example0137`. -/
theorem example0137_def : example0137 = ({0, 1, 3, 7} : Finset ℕ) := rfl

/-- Membership characterization for `Finset.example0137`. -/
@[simp, grind =]
theorem mem_example0137_iff {n : ℕ} :
    n ∈ example0137 ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  simp [example0137_def]

/-- The finite set `Finset.example0137` has cardinality `4`. -/
@[simp]
theorem card_example0137 : #example0137 = 4 := by
  rw [example0137_def]
  decide

/-- The $2$-fold sumset of `Finset.example0137` is `{0, 1, 2, 3, 4, 6, 7, 8, 10, 14}`. -/
theorem two_nsmul_example0137 :
    (2 : ℕ) • example0137 = {0, 1, 2, 3, 4, 6, 7, 8, 10, 14} := by
  rw [example0137_def]
  decide

/-- The $3$-fold sumset of `Finset.example0137` is
`{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 21}`. -/
theorem three_nsmul_example0137 :
    (3 : ℕ) • example0137 =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 21} := by
  rw [example0137_def]
  decide

/-- Every element of `(2 : ℕ) • Finset.example0137` has unordered $2$-fold representation count
equal to `1`. -/
theorem unorderedAddRepCount_two_example0137 :
    ∀ n ∈ (2 : ℕ) • example0137, unorderedAddRepCount example0137 2 n = 1 := by
  rw [two_nsmul_example0137, example0137_def]
  simp only [unorderedAddRepCount_def]
  decide

/-- The finite set `Finset.example0137` is an additive $B_2$-set (`Set.IsAddSidonOfOrder` of order
`2` and multiplicity bound `1`). -/
theorem isAddSidonOfOrder_two_example0137 :
    Set.IsAddSidonOfOrder (example0137 : Set ℕ) 2 1 :=
  isAddSidonOfOrder_coe_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one.mpr
    unorderedAddRepCount_two_example0137

/-- The finite set `Finset.example0137` is an additive Sidon set. -/
theorem isAddSidon_example0137 : Set.IsAddSidon (example0137 : Set ℕ) :=
  Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp isAddSidonOfOrder_two_example0137

/-- Explicit $3$-fold sum collision in `Finset.example0137`: `3`, `1`, and `7` belong to
`Finset.example0137` and satisfy `3 + 3 + 3 = 1 + 1 + 7`. -/
theorem example0137_three_add_three_add_three_eq :
    (3 : ℕ) ∈ example0137 ∧ (1 : ℕ) ∈ example0137 ∧ (7 : ℕ) ∈ example0137 ∧
      3 + 3 + 3 = 1 + 1 + 7 := by
  simp

/-- The integer `9` has exactly `2` unordered $3$-fold representations in `Finset.example0137`. -/
theorem unorderedAddRepCount_three_nine_example0137 :
    unorderedAddRepCount example0137 3 9 = 2 := by
  rw [example0137_def, unorderedAddRepCount_def]
  decide

/-- The finite set `Finset.example0137` is not an additive $B_3$-set. -/
theorem not_isAddSidonOfOrder_three_example0137 :
    ¬ Set.IsAddSidonOfOrder (example0137 : Set ℕ) 3 1 := by
  rw [isAddSidonOfOrder_coe_one_iff_unorderedAddRepCount_le_one]
  intro h
  have h9 := h 9
  rw [unorderedAddRepCount_three_nine_example0137] at h9
  omega

end Papers.arxiv_2310_14426.Finset
end

section
open Set
namespace Papers.arxiv_2310_14426.Set

/-! ### The Infinite Set `{0} ∪ {3 ^ i | i : ℕ}` -/

/-- The infinite nonnegative integer set `{0, 1, 3, 3^2, 3^3, ...}`, defined as
`insert 0 (Set.range (3 ^ ·))`. -/
def powThreeZero : Set ℕ := insert 0 (Set.range (3 ^ ·))

/-- Definitional equality unfolding `Set.powThreeZero`. -/
theorem powThreeZero_def : powThreeZero = insert 0 (Set.range (3 ^ ·)) := rfl

/-- Membership characterization for `Set.powThreeZero`: `n ∈ powThreeZero` if and only if `n = 0`
or `n = 3 ^ i` for some `i : ℕ`. -/
@[simp, grind =]
theorem mem_powThreeZero_iff {n : ℕ} :
    n ∈ powThreeZero ↔ n = 0 ∨ ∃ i : ℕ, 3 ^ i = n := by
  simp [powThreeZero_def]

/-- Zero belongs to `Set.powThreeZero`. -/
theorem zero_mem_powThreeZero : (0 : ℕ) ∈ powThreeZero := by
  simp

/-- Every power `3 ^ i` belongs to `Set.powThreeZero`. -/
theorem pow_three_mem_powThreeZero (i : ℕ) : 3 ^ i ∈ powThreeZero :=
  mem_powThreeZero_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- The set `Set.powThreeZero` is infinite. -/
theorem powThreeZero_infinite : powThreeZero.Infinite := by
  rw [powThreeZero_def]
  exact (infinite_range_of_injective (Nat.pow_right_injective (by decide))).mono
    (subset_insert 0 _)

private lemma add_lt_of_le_of_lt_powThreeZero {a b d : ℕ}
    (hb : b ∈ powThreeZero) (hd : d ∈ powThreeZero) (hab : a ≤ b) (hbd : b < d) :
    a + b < d := by
  have hd_pos : 0 < d := Nat.zero_le b |>.trans_lt hbd
  rcases mem_powThreeZero_iff.mp hd with rfl | ⟨k, rfl⟩
  · omega
  · rcases mem_powThreeZero_iff.mp hb with rfl | ⟨j, rfl⟩
    · omega
    · have hjk : j < k := by
        by_contra hle
        exact hbd.not_ge (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hle))
      have hpow : 3 ^ (j + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hjk
      rw [pow_succ] at hpow
      omega

private lemma eq_and_eq_of_le_powThreeZero {a b c d : ℕ}
    (hb : b ∈ powThreeZero) (hd : d ∈ powThreeZero)
    (hab : a ≤ b) (hcd : c ≤ d) (hsum : a + b = c + d) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    rcases lt_trichotomy b d with hlt | rfl | hgt
    · have hlt_sum := add_lt_of_le_of_lt_powThreeZero hb hd hab hlt
      omega
    · rfl
    · have hgt_sum := add_lt_of_le_of_lt_powThreeZero hd hb hcd hgt
      omega
  subst hbd
  exact ⟨by omega, rfl⟩

/-- The infinite set `Set.powThreeZero` is an additive Sidon set. -/
theorem isAddSidon_powThreeZero : IsAddSidon powThreeZero := by
  rw [isAddSidon_iff]
  intro a ha b hb c hc d hd hsum
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (eq_and_eq_of_le_powThreeZero hb hd hab hcd hsum)
  · exact Or.inr (eq_and_eq_of_le_powThreeZero hb hc hab hdc (by omega))
  · obtain ⟨hbc, had⟩ := eq_and_eq_of_le_powThreeZero ha hd hba hcd (by omega)
    exact Or.inr ⟨had, hbc⟩
  · obtain ⟨hbd, hac⟩ := eq_and_eq_of_le_powThreeZero ha hc hba hdc (by omega)
    exact Or.inl ⟨hac, hbd⟩

/-- The infinite set `Set.powThreeZero` is an additive $B_2$-set (`Set.IsAddSidonOfOrder` of order
`2` and multiplicity bound `1`). -/
theorem isAddSidonOfOrder_two_powThreeZero : IsAddSidonOfOrder powThreeZero 2 1 :=
  isAddSidonOfOrder_two_one_iff_isAddSidon.mpr isAddSidon_powThreeZero

/-- For every `i : ℕ`, `3 ^ i + 3 ^ i + 3 ^ i = 3 ^ (i + 1) + 0 + 0`, exhibiting two distinct
unordered $3$-fold representations of `3 ^ (i + 1)` in `Set.powThreeZero`. -/
theorem powThreeZero_three_mul_pow_eq :
    ∀ i : ℕ, 3 ^ i + 3 ^ i + 3 ^ i = 3 ^ (i + 1) + 0 + 0 := by
  intro i
  rw [pow_succ]
  ring

/-- The infinite set `Set.powThreeZero` is not an additive $B_3$-set. -/
theorem not_isAddSidonOfOrder_three_powThreeZero :
    ¬ IsAddSidonOfOrder powThreeZero 3 1 := by
  rw [isAddSidonOfOrder_one_iff_monotone]
  intro hmon
  let f : Fin 3 → ℕ := fun _ ↦ 3 ^ 0
  let g : Fin 3 → ℕ := fun j ↦ if j.val < 2 then 0 else 3 ^ 1
  have hf_mono : Monotone f := monotone_const
  have hg_mono : Monotone g := fun a b hab ↦ by
    dsimp only [g]
    split_ifs <;> omega
  have hf_mem : ∀ j, f j ∈ powThreeZero := fun _ ↦ pow_three_mem_powThreeZero 0
  have hg_mem : ∀ j, g j ∈ powThreeZero := fun j ↦ by
    dsimp only [g]
    split_ifs
    · exact zero_mem_powThreeZero
    · exact pow_three_mem_powThreeZero 1
  have hsum : ∑ j, f j = ∑ j, g j := by
    have hf_sum : ∑ j, f j = 3 ^ 0 + 3 ^ 0 + 3 ^ 0 := by decide
    have hg_sum : ∑ j, g j = 3 ^ 1 + 0 + 0 := by decide
    rw [hf_sum, hg_sum, powThreeZero_three_mul_pow_eq 0]
  have hfg := hmon f g hf_mono hg_mono hf_mem hg_mem hsum
  have h0 : f 0 = g 0 := congrFun hfg 0
  simp [f, g] at h0

end Papers.arxiv_2310_14426.Set
end
