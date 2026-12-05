module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_06297.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Papers.arxiv_2308_06297.Preliminaries

/-!
# The 28-Block Partition of $F(\mathbb{R}, \mathbb{R})$

This module formalizes Section 3.1 (Theorem 3.1, Corollary 3.2, and Remark 3.4) of
`arXiv:2308.06297v1` under standard Lean axioms:

1. **Valid cardinality pairs and Table 2 exhaustion**: For every $A \subseteq \mathbb{R}$, at
   least one of $A$ or $A^c$ is uncountable, yielding $7$ valid cardinality pairs for
   $(C_f, C_f^c)$ and $7$ valid pairs for $(D_f, D_f^c)$. Together with the monotonicity
   constraints $\mathrm{cardClass}(D_f) \le \mathrm{cardClass}(C_f)$ and
   $\mathrm{cardClass}(C_f^c) \le \mathrm{cardClass}(D_f^c)$ induced by $D_f \subseteq C_f$,
   exactly $1 + 2 + \cdots + 7 = 28$ admissible quadruples arise, in bijection with the $28$
   specifications `(blockContSpec i, blockDiffSpec i)` (`i : Fin 28`) of Table 2.
2. **Theorem 3.1**: The $28$ blocks `funcBlock i` (`i : Fin 28`)
   form a pairwise disjoint cover of $F(\mathbb{R}, \mathbb{R}) = \mathbb{R} \to \mathbb{R}$.
3. **Corollary 3.2**: The least chaotic block $[f_{28}]$ (`i = 27`) equals $D(\mathbb{R},
   \mathbb{R})$, the union of the seven continuous blocks $[f_{22}] \cup \dots \cup [f_{28}]$
   (`21 ≤ i.val`) equals $C(\mathbb{R}, \mathbb{R})$, and the block proportions are $1/28$ for
   $[f_1]$, $1/28$ for $[f_{28}]$, $26/28$ for intermediate blocks, and $7/28$ for continuous
   blocks.
4. **Remark 3.4**: All polynomials, $\sin$, $\cos$, and $\exp$ belong to $[f_{28}]$.

## Main declarations

* `Papers.arxiv_2308_06297.validCardPairs`, `Papers.arxiv_2308_06297.IsValidBlockProfile`,
  `Papers.arxiv_2308_06297.existsUnique_blockSpec_of_isValidBlockProfile`: characterization and
  28-element enumeration of admissible continuity/differentiability cardinality profiles.
* `Papers.arxiv_2308_06297.funcBlock_pairwise_disjoint`,
  `Papers.arxiv_2308_06297.iUnion_funcBlock_eq_univ`,
  `Papers.arxiv_2308_06297.existsUnique_funcBlock`: Theorem 3.1.
* `Papers.arxiv_2308_06297.funcBlock_27_eq_diffFuncSpace`,
  `Papers.arxiv_2308_06297.iUnion_contBlocks_eq_contFuncSpace`,
  `Papers.arxiv_2308_06297.proportion_mostChaotic_blocks`,
  `Papers.arxiv_2308_06297.proportion_leastChaotic_blocks`,
  `Papers.arxiv_2308_06297.proportion_intermediate_blocks`,
  `Papers.arxiv_2308_06297.proportion_continuous_blocks`: Corollary 3.2.
* `Papers.arxiv_2308_06297.polynomial_mem_funcBlock_27`,
  `Papers.arxiv_2308_06297.sin_mem_funcBlock_27`,
  `Papers.arxiv_2308_06297.cos_mem_funcBlock_27`,
  `Papers.arxiv_2308_06297.exp_mem_funcBlock_27`: Remark 3.4.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{theorem.partition}` (lines 165–181), `\label{Table2}` (lines 195–238):
    `validCardPairs`, `IsValidBlockProfile`, `existsUnique_blockSpec_of_isValidBlockProfile`,
    `funcBlock_pairwise_disjoint`, `iUnion_funcBlock_eq_univ`, `existsUnique_funcBlock`.
  - Corollary at lines 183–185: `funcBlock_27_eq_diffFuncSpace`,
    `iUnion_contBlocks_eq_contFuncSpace`, `proportion_mostChaotic_blocks`,
    `proportion_leastChaotic_blocks`, `proportion_intermediate_blocks`,
    `proportion_continuous_blocks`.
  - Remark at lines 286–288: `polynomial_mem_funcBlock_27`, `sin_mem_funcBlock_27`,
    `cos_mem_funcBlock_27`, `exp_mem_funcBlock_27`.

## Formalization Notes

None in this section; Corollary 3.2 notes approximate percentages $3.5\%$ ($1/28$), $93\%$
($26/28$), and $25\%$ ($7/28$), formalized here via exact rational ratios.
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2308_06297

/-! ### Valid cardinality pairs and exhaustion of the 28 Table 2 profiles -/

/-- The seven admissible pairs `(cardClass A, cardClass Aᶜ)` for a subset `A : Set ℝ`,
corresponding to the seven scenarios in the proof of Theorem 3.1. -/
def validCardPairs : Set (SetCardClass × SetCardClass) :=
  {(.empty, .uncountable),
   (.nonemptyFinite, .uncountable),
   (.denumerable, .uncountable),
   (.uncountable, .uncountable),
   (.uncountable, .denumerable),
   (.uncountable, .nonemptyFinite),
   (.uncountable, .empty)}

/-- A pair `(a, b) : SetCardClass × SetCardClass` belongs to `validCardPairs` if and only if at
least one coordinate is `.uncountable`. -/
@[simp]
theorem mem_validCardPairs_iff (p : SetCardClass × SetCardClass) :
    p ∈ validCardPairs ↔ p.1 = .uncountable ∨ p.2 = .uncountable := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [validCardPairs]

/-- For every subset `A : Set ℝ`, `(cardClass A, cardClass Aᶜ)` is one of the seven valid pairs
in `validCardPairs`. -/
theorem cardClass_pair_mem_validCardPairs (A : Set ℝ) :
    (cardClass A, cardClass Aᶜ) ∈ validCardPairs := by
  rw [mem_validCardPairs_iff]
  rcases prop_propcard_one Set.not_countable_univ disjoint_compl_right
    (Set.union_compl_self A).symm with hA | hAc
  · exact Or.inl ((cardClass_eq_uncountable_iff A).mpr hA)
  · exact Or.inr ((cardClass_eq_uncountable_iff Aᶜ).mpr hAc)

/-- For every `f : ℝ → ℝ`, `(cardClass (continuitySet f), cardClass (continuitySet f)ᶜ)` is
one of the seven valid continuity pairs. -/
theorem continuity_pair_mem_validCardPairs (f : ℝ → ℝ) :
    (cardClass (continuitySet f), cardClass (continuitySet f)ᶜ) ∈ validCardPairs :=
  cardClass_pair_mem_validCardPairs (continuitySet f)

/-- For every `f : ℝ → ℝ`,
`(cardClass (differentiabilitySet f), cardClass (differentiabilitySet f)ᶜ)` is one of the seven
valid differentiability pairs. -/
theorem differentiability_pair_mem_validCardPairs (f : ℝ → ℝ) :
    (cardClass (differentiabilitySet f), cardClass (differentiabilitySet f)ᶜ) ∈ validCardPairs :=
  cardClass_pair_mem_validCardPairs (differentiabilitySet f)

/-- Monotonicity constraint on continuity and differentiability loci:
`cardClass (differentiabilitySet f) ≤ cardClass (continuitySet f)`. -/
theorem cardClass_differentiabilitySet_le_continuitySet (f : ℝ → ℝ) :
    cardClass (differentiabilitySet f) ≤ cardClass (continuitySet f) :=
  cardClass_mono (differentiabilitySet_subset_continuitySet f)

/-- Complementary monotonicity constraint:
`cardClass (continuitySet f)ᶜ ≤ cardClass (differentiabilitySet f)ᶜ`. -/
theorem cardClass_continuitySet_compl_le_differentiabilitySet_compl (f : ℝ → ℝ) :
    cardClass (continuitySet f)ᶜ ≤ cardClass (differentiabilitySet f)ᶜ :=
  cardClass_mono (Set.compl_subset_compl.mpr (differentiabilitySet_subset_continuitySet f))

/-- Predicate characterizing admissible quadruples `(c₁, c₂, d₁, d₂)` of continuity and
differentiability cardinality classes in Theorem 3.1. -/
def IsValidBlockProfile (c₁ c₂ d₁ d₂ : SetCardClass) : Prop :=
  (c₁ = .uncountable ∨ c₂ = .uncountable) ∧
  (d₁ = .uncountable ∨ d₂ = .uncountable) ∧
  d₁ ≤ c₁ ∧
  c₂ ≤ d₂

@[simp]
theorem isValidBlockProfile_iff (c₁ c₂ d₁ d₂ : SetCardClass) :
    IsValidBlockProfile c₁ c₂ d₁ d₂ ↔
      (c₁ = .uncountable ∨ c₂ = .uncountable) ∧
      (d₁ = .uncountable ∨ d₂ = .uncountable) ∧
      d₁ ≤ c₁ ∧
      c₂ ≤ d₂ :=
  Iff.rfl

/-- Every function `f : ℝ → ℝ` has an admissible continuity/differentiability cardinality
profile. -/
theorem func_profile_isValidBlockProfile (f : ℝ → ℝ) :
    IsValidBlockProfile
      (cardClass (continuitySet f)) (cardClass (continuitySet f)ᶜ)
      (cardClass (differentiabilitySet f)) (cardClass (differentiabilitySet f)ᶜ) :=
  ⟨cardClass_or_compl_uncountable (continuitySet f),
   cardClass_or_compl_uncountable (differentiabilitySet f),
   cardClass_differentiabilitySet_le_continuitySet f,
   cardClass_continuitySet_compl_le_differentiabilitySet_compl f⟩

private def setCardClassLeBool : SetCardClass → SetCardClass → Bool
  | .empty, _ => true
  | .nonemptyFinite, .empty => false
  | .nonemptyFinite, _ => true
  | .denumerable, .empty => false
  | .denumerable, .nonemptyFinite => false
  | .denumerable, _ => true
  | .uncountable, .uncountable => true
  | .uncountable, _ => false

private lemma empty_le_nonemptyFinite : (.empty : SetCardClass) ≤ .nonemptyFinite := by
  have h := cardClass_mono (Set.empty_subset ({0} : Set ℝ))
  have h0 : cardClass (∅ : Set ℝ) = .empty := (cardClass_eq_empty_iff _).mpr rfl
  have h1 : cardClass ({0} : Set ℝ) = .nonemptyFinite :=
    (cardClass_eq_nonemptyFinite_iff _).mpr ⟨Set.singleton_nonempty 0, Set.finite_singleton 0⟩
  rwa [h0, h1] at h

private lemma nonemptyFinite_le_denumerable : (.nonemptyFinite : SetCardClass) ≤ .denumerable := by
  have h := cardClass_mono
    (Set.singleton_subset_iff.mpr (Set.mem_range_self (0 : ℕ)) :
      ({((0 : ℕ) : ℝ)} : Set ℝ) ⊆ Set.range (Nat.cast : ℕ → ℝ))
  have h1 : cardClass ({((0 : ℕ) : ℝ)} : Set ℝ) = .nonemptyFinite :=
    (cardClass_eq_nonemptyFinite_iff _).mpr ⟨Set.singleton_nonempty _, Set.finite_singleton _⟩
  have h2 : cardClass (Set.range (Nat.cast : ℕ → ℝ)) = .denumerable :=
    (cardClass_eq_denumerable_iff _).mpr
      ⟨Set.countable_range _, Set.infinite_range_of_injective Nat.cast_injective⟩
  rwa [h1, h2] at h

private lemma denumerable_le_uncountable : (.denumerable : SetCardClass) ≤ .uncountable := by
  have h := cardClass_mono (Set.subset_univ (Set.range (Nat.cast : ℕ → ℝ)))
  have h2 : cardClass (Set.range (Nat.cast : ℕ → ℝ)) = .denumerable :=
    (cardClass_eq_denumerable_iff _).mpr
      ⟨Set.countable_range _, Set.infinite_range_of_injective Nat.cast_injective⟩
  have h3 : cardClass (Set.univ : Set ℝ) = .uncountable :=
    (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ
  rwa [h2, h3] at h

private lemma setCardClass_le_iff_bool (a b : SetCardClass) :
    a ≤ b ↔ setCardClassLeBool a b = true := by
  have h01 := empty_le_nonemptyFinite
  have h12 := nonemptyFinite_le_denumerable
  have h23 := denumerable_le_uncountable
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h13 := h12.trans h23
  cases a <;> cases b <;>
    simp only [setCardClassLeBool, Bool.false_eq_true, iff_false, le_refl,
      h01, h12, h23, h02, h03, h13, not_le] <;>
    first
    | exact lt_of_le_of_ne h01 (by decide)
    | exact lt_of_le_of_ne h12 (by decide)
    | exact lt_of_le_of_ne h23 (by decide)
    | exact lt_of_le_of_ne h02 (by decide)
    | exact lt_of_le_of_ne h03 (by decide)
    | exact lt_of_le_of_ne h13 (by decide)

/-- Every Table 2 specification `(blockContSpec i, blockDiffSpec i)` satisfies
`IsValidBlockProfile`. -/
theorem blockSpec_isValidBlockProfile (i : Fin 28) :
    IsValidBlockProfile
      (blockContSpec i).1 (blockContSpec i).2
      (blockDiffSpec i).1 (blockDiffSpec i).2 := by
  rw [isValidBlockProfile_iff, setCardClass_le_iff_bool, setCardClass_le_iff_bool]
  fin_cases i <;> decide

/-- Explicit inverse lookup mapping each of the 28 valid Table 2 quadruples `(c₁, c₂, d₁, d₂)`
to its unique index in `Fin 28`. -/
private def blockIndexOfProfile :
    SetCardClass → SetCardClass → SetCardClass → SetCardClass → Fin 28
  | .empty, .uncountable, .empty, .uncountable => ⟨0, by omega⟩
  | .nonemptyFinite, .uncountable, .empty, .uncountable => ⟨1, by omega⟩
  | .nonemptyFinite, .uncountable, .nonemptyFinite, .uncountable => ⟨2, by omega⟩
  | .denumerable, .uncountable, .empty, .uncountable => ⟨3, by omega⟩
  | .denumerable, .uncountable, .nonemptyFinite, .uncountable => ⟨4, by omega⟩
  | .denumerable, .uncountable, .denumerable, .uncountable => ⟨5, by omega⟩
  | .uncountable, .uncountable, .empty, .uncountable => ⟨6, by omega⟩
  | .uncountable, .uncountable, .nonemptyFinite, .uncountable => ⟨7, by omega⟩
  | .uncountable, .uncountable, .denumerable, .uncountable => ⟨8, by omega⟩
  | .uncountable, .uncountable, .uncountable, .uncountable => ⟨9, by omega⟩
  | .uncountable, .denumerable, .empty, .uncountable => ⟨10, by omega⟩
  | .uncountable, .denumerable, .nonemptyFinite, .uncountable => ⟨11, by omega⟩
  | .uncountable, .denumerable, .denumerable, .uncountable => ⟨12, by omega⟩
  | .uncountable, .denumerable, .uncountable, .uncountable => ⟨13, by omega⟩
  | .uncountable, .denumerable, .uncountable, .denumerable => ⟨14, by omega⟩
  | .uncountable, .nonemptyFinite, .empty, .uncountable => ⟨15, by omega⟩
  | .uncountable, .nonemptyFinite, .nonemptyFinite, .uncountable => ⟨16, by omega⟩
  | .uncountable, .nonemptyFinite, .denumerable, .uncountable => ⟨17, by omega⟩
  | .uncountable, .nonemptyFinite, .uncountable, .uncountable => ⟨18, by omega⟩
  | .uncountable, .nonemptyFinite, .uncountable, .denumerable => ⟨19, by omega⟩
  | .uncountable, .nonemptyFinite, .uncountable, .nonemptyFinite => ⟨20, by omega⟩
  | .uncountable, .empty, .empty, .uncountable => ⟨21, by omega⟩
  | .uncountable, .empty, .nonemptyFinite, .uncountable => ⟨22, by omega⟩
  | .uncountable, .empty, .denumerable, .uncountable => ⟨23, by omega⟩
  | .uncountable, .empty, .uncountable, .uncountable => ⟨24, by omega⟩
  | .uncountable, .empty, .uncountable, .denumerable => ⟨25, by omega⟩
  | .uncountable, .empty, .uncountable, .nonemptyFinite => ⟨26, by omega⟩
  | .uncountable, .empty, .uncountable, .empty => ⟨27, by omega⟩
  | _, _, _, _ => ⟨0, by omega⟩

private lemma blockIndexOfProfile_spec (i : Fin 28) :
    blockIndexOfProfile
      (blockContSpec i).1 (blockContSpec i).2
      (blockDiffSpec i).1 (blockDiffSpec i).2 = i := by
  fin_cases i <;> rfl

/-- The 28 Table 2 pairs `(blockContSpec i, blockDiffSpec i)` are pairwise distinct. -/
theorem blockSpec_injective :
    Function.Injective (fun i : Fin 28 ↦ (blockContSpec i, blockDiffSpec i)) := by
  intro i j h
  have hc : blockContSpec i = blockContSpec j := congrArg Prod.fst h
  have hd : blockDiffSpec i = blockDiffSpec j := congrArg Prod.snd h
  rw [← blockIndexOfProfile_spec i, ← blockIndexOfProfile_spec j, hc, hd]

private lemma blockSpec_blockIndexOfProfile {c₁ c₂ d₁ d₂ : SetCardClass}
    (h : IsValidBlockProfile c₁ c₂ d₁ d₂) :
    blockContSpec (blockIndexOfProfile c₁ c₂ d₁ d₂) = (c₁, c₂) ∧
    blockDiffSpec (blockIndexOfProfile c₁ c₂ d₁ d₂) = (d₁, d₂) := by
  rw [isValidBlockProfile_iff, setCardClass_le_iff_bool, setCardClass_le_iff_bool] at h
  cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;>
    first | exact absurd h (by decide) | exact ⟨rfl, rfl⟩

/-- Every admissible quadruple `(c₁, c₂, d₁, d₂)` satisfying `IsValidBlockProfile` is realized
by a unique Table 2 block index `i : Fin 28`. -/
theorem existsUnique_blockSpec_of_isValidBlockProfile {c₁ c₂ d₁ d₂ : SetCardClass}
    (h : IsValidBlockProfile c₁ c₂ d₁ d₂) :
    ∃! i : Fin 28, blockContSpec i = (c₁, c₂) ∧ blockDiffSpec i = (d₁, d₂) := by
  refine ⟨blockIndexOfProfile c₁ c₂ d₁ d₂, blockSpec_blockIndexOfProfile h, ?_⟩
  intro j ⟨hj1, hj2⟩
  have h1 := blockSpec_blockIndexOfProfile h
  apply blockSpec_injective
  ext <;> simp [hj1, hj2, h1.1, h1.2]

/-! ### Theorem 3.1: The 28-block partition of $F(\mathbb{R}, \mathbb{R})$ -/

/-- Theorem 3.1 (`\label{theorem.partition}`, disjointness): the 28 partition blocks
`funcBlock i` (`i : Fin 28`) are pairwise disjoint. -/
theorem funcBlock_pairwise_disjoint : Pairwise (Disjoint on funcBlock) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro f hfi hfj
  rw [mem_funcBlock_iff] at hfi hfj
  have hspec : (blockContSpec i, blockDiffSpec i) = (blockContSpec j, blockDiffSpec j) := by
    ext
    · exact hfi.1.symm.trans hfj.1
    · exact hfi.2.1.symm.trans hfj.2.1
    · exact hfi.2.2.1.symm.trans hfj.2.2.1
    · exact hfi.2.2.2.symm.trans hfj.2.2.2
  exact hij (blockSpec_injective hspec)

/-- Theorem 3.1 (`\label{theorem.partition}`, unique membership): every function `f : ℝ → ℝ`
belongs to a unique block `funcBlock i` (`i : Fin 28`). -/
theorem existsUnique_funcBlock (f : ℝ → ℝ) : ∃! i : Fin 28, f ∈ funcBlock i := by
  obtain ⟨i, ⟨hc, hd⟩, huniq⟩ :=
    existsUnique_blockSpec_of_isValidBlockProfile (func_profile_isValidBlockProfile f)
  refine ⟨i, ?_, ?_⟩
  · change f ∈ funcBlock i
    rw [mem_funcBlock_iff]
    exact ⟨(congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm,
      (congrArg Prod.fst hd).symm, (congrArg Prod.snd hd).symm⟩
  · intro j hfj
    change f ∈ funcBlock j at hfj
    rw [mem_funcBlock_iff] at hfj
    refine huniq j ⟨?_, ?_⟩
    · ext <;> simp [hfj.1, hfj.2.1]
    · ext <;> simp [hfj.2.2.1, hfj.2.2.2]

/-- Theorem 3.1 (`\label{theorem.partition}`, covering): the union of the 28 blocks
`funcBlock i` (`i : Fin 28`) equals `Set.univ`. -/
theorem iUnion_funcBlock_eq_univ : (⋃ i : Fin 28, funcBlock i) = Set.univ := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (existsUnique_funcBlock f).exists

/-- Theorem 3.1: the union of the 28 blocks `funcBlock i` equals
`realFuncSpace` ($F(\mathbb{R}, \mathbb{R})$). -/
theorem iUnion_funcBlock_eq_realFuncSpace : (⋃ i : Fin 28, funcBlock i) = realFuncSpace := by
  ext f
  simp [iUnion_funcBlock_eq_univ]

/-! ### Corollary 3.2: Extremal blocks, $C(\mathbb{R}, \mathbb{R})$, and proportions -/

/-- A function `f : ℝ → ℝ` has `continuitySet f = Set.univ` if and only if `Continuous f`. -/
theorem continuitySet_eq_univ_iff (f : ℝ → ℝ) : continuitySet f = Set.univ ↔ Continuous f := by
  rw [Set.eq_univ_iff_forall, continuous_iff_continuousAt]
  simp only [mem_continuitySet_iff]

/-- A function `f : ℝ → ℝ` has `differentiabilitySet f = Set.univ` if and only if
`Differentiable ℝ f`. -/
theorem differentiabilitySet_eq_univ_iff (f : ℝ → ℝ) :
    differentiabilitySet f = Set.univ ↔ Differentiable ℝ f := by
  rw [Set.eq_univ_iff_forall]
  simp only [mem_differentiabilitySet_iff, Differentiable]

private lemma blockDiffSpec_snd_eq_empty_iff (i : Fin 28) :
    (blockDiffSpec i).2 = .empty ↔ i = ⟨27, by omega⟩ := by
  fin_cases i <;> decide

private lemma blockContSpec_snd_eq_empty_iff (i : Fin 28) :
    (blockContSpec i).2 = .empty ↔ 21 ≤ i.val := by
  fin_cases i <;> decide

/-- Corollary 3.2: the least chaotic block $[f_{28}]$ (`funcBlock ⟨27, _⟩`) equals
$D(\mathbb{R}, \mathbb{R})$ (`diffFuncSpace`). -/
theorem funcBlock_27_eq_diffFuncSpace : funcBlock ⟨27, by omega⟩ = diffFuncSpace := by
  ext f
  rw [mem_funcBlock_iff, mem_diffFuncSpace_iff, ← differentiabilitySet_eq_univ_iff]
  constructor
  · intro h
    have hcomp : (differentiabilitySet f)ᶜ = ∅ :=
      (cardClass_eq_empty_iff _).mp (h.2.2.2.trans rfl)
    exact Set.compl_empty_iff.mp hcomp
  · intro hd
    have hc : continuitySet f = Set.univ :=
      Set.univ_subset_iff.mp (hd ▸ differentiabilitySet_subset_continuitySet f)
    have hcc : (continuitySet f)ᶜ = ∅ := Set.compl_empty_iff.mpr hc
    have hdc : (differentiabilitySet f)ᶜ = ∅ := Set.compl_empty_iff.mpr hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc]
      exact (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ
    · rw [hcc]
      exact (cardClass_eq_empty_iff _).mpr rfl
    · rw [hd]
      exact (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ
    · rw [hdc]
      exact (cardClass_eq_empty_iff _).mpr rfl

/-- Corollary 3.2: the union of the seven continuous blocks $[f_{22}] \cup \dots \cup [f_{28}]$
(`21 ≤ i.val`) equals $C(\mathbb{R}, \mathbb{R})$ (`contFuncSpace`). -/
theorem iUnion_contBlocks_eq_contFuncSpace :
    (⋃ i ∈ {i : Fin 28 | 21 ≤ i.val}, funcBlock i) = contFuncSpace := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mem_contFuncSpace_iff,
    ← continuitySet_eq_univ_iff]
  constructor
  · rintro ⟨i, hi, hfi⟩
    rw [mem_funcBlock_iff] at hfi
    have hspec : (blockContSpec i).2 = .empty := (blockContSpec_snd_eq_empty_iff i).mpr hi
    have hcc : (continuitySet f)ᶜ = ∅ :=
      (cardClass_eq_empty_iff _).mp (hfi.2.1.trans hspec)
    exact Set.compl_empty_iff.mp hcc
  · intro hc
    obtain ⟨i, hfi, _⟩ := existsUnique_funcBlock f
    refine ⟨i, ?_, hfi⟩
    rw [mem_funcBlock_iff] at hfi
    have hcc : (continuitySet f)ᶜ = ∅ := Set.compl_empty_iff.mpr hc
    have hspec : (blockContSpec i).2 = .empty :=
      hfi.2.1.symm.trans ((cardClass_eq_empty_iff _).mpr hcc)
    exact (blockContSpec_snd_eq_empty_iff i).mp hspec

private lemma card_mostChaotic_blocks :
    (Finset.univ.filter (fun i : Fin 28 ↦ i.val = 0)).card = 1 := by
  decide

/-- Corollary 3.2: the most chaotic block $[f_1]$ constitutes $1/28$ of all blocks. -/
theorem proportion_mostChaotic_blocks :
    ((Finset.univ.filter (fun i : Fin 28 ↦ i.val = 0)).card : ℚ) /
      (Fintype.card (Fin 28) : ℚ) = 1 / 28 := by
  rw [card_mostChaotic_blocks]
  norm_num

private lemma card_leastChaotic_blocks :
    (Finset.univ.filter (fun i : Fin 28 ↦ i.val = 27)).card = 1 := by
  decide

/-- Corollary 3.2: the least chaotic block $[f_{28}]$ constitutes $1/28$ of all blocks. -/
theorem proportion_leastChaotic_blocks :
    ((Finset.univ.filter (fun i : Fin 28 ↦ i.val = 27)).card : ℚ) /
      (Fintype.card (Fin 28) : ℚ) = 1 / 28 := by
  rw [card_leastChaotic_blocks]
  norm_num

private lemma card_intermediate_blocks :
    (Finset.univ.filter (fun i : Fin 28 ↦ 1 ≤ i.val ∧ i.val ≤ 26)).card = 26 := by
  decide

/-- Corollary 3.2: the intermediate blocks constitute $26/28$ of all blocks. -/
theorem proportion_intermediate_blocks :
    ((Finset.univ.filter (fun i : Fin 28 ↦ 1 ≤ i.val ∧ i.val ≤ 26)).card : ℚ) /
      (Fintype.card (Fin 28) : ℚ) = 26 / 28 := by
  rw [card_intermediate_blocks]
  norm_num

private lemma card_continuous_blocks :
    (Finset.univ.filter (fun i : Fin 28 ↦ 21 ≤ i.val)).card = 7 := by
  decide

/-- Corollary 3.2: the everywhere continuous blocks constitute $7/28$ ($= 1/4$) of all blocks. -/
theorem proportion_continuous_blocks :
    ((Finset.univ.filter (fun i : Fin 28 ↦ 21 ≤ i.val)).card : ℚ) /
      (Fintype.card (Fin 28) : ℚ) = 7 / 28 := by
  rw [card_continuous_blocks]
  norm_num

/-! ### Remark 3.4: Classical smooth functions in $[f_{28}]$ -/

/-- Every everywhere differentiable function belongs to $[f_{28}]$ (`funcBlock ⟨27, _⟩`). -/
theorem differentiable_mem_funcBlock_27 {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    f ∈ funcBlock ⟨27, by omega⟩ := by
  rw [funcBlock_27_eq_diffFuncSpace, mem_diffFuncSpace_iff]
  exact hf

/-- Remark 3.4: every real polynomial `p : Polynomial ℝ` belongs to $[f_{28}]$. -/
theorem polynomial_mem_funcBlock_27 (p : Polynomial ℝ) :
    (fun x ↦ p.eval x) ∈ funcBlock ⟨27, by omega⟩ :=
  differentiable_mem_funcBlock_27 p.differentiable

/-- Remark 3.4: the sine function `Real.sin` belongs to $[f_{28}]$. -/
theorem sin_mem_funcBlock_27 : Real.sin ∈ funcBlock ⟨27, by omega⟩ :=
  differentiable_mem_funcBlock_27 Real.differentiable_sin

/-- Remark 3.4: the cosine function `Real.cos` belongs to $[f_{28}]$. -/
theorem cos_mem_funcBlock_27 : Real.cos ∈ funcBlock ⟨27, by omega⟩ :=
  differentiable_mem_funcBlock_27 Real.differentiable_cos

/-- Remark 3.4: the exponential function `Real.exp` belongs to $[f_{28}]$. -/
theorem exp_mem_funcBlock_27 : Real.exp ∈ funcBlock ⟨27, by omega⟩ :=
  differentiable_mem_funcBlock_27 Real.differentiable_exp

end Papers.arxiv_2308_06297
