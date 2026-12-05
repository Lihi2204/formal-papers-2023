module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "An extension of Birkhoff's
   representation theorem to infinite distributive lattices", arXiv:2303.04267 (v2),
   https://arxiv.org/abs/2303.04267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04267.ChainConditions
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval

/-!
# Source Discrepancy and Hypothesis-Sharpness Witnesses

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
concrete counterexamples, forward implications, and hypothesis-sharpness witnesses for the two
terminological and typographical discrepancies in Section 3 (`main.tex` lines 144–212) of Dale R.
Worley, *An extension of Birkhoff's representation theorem to infinite distributive lattices*
(`arXiv:2303.04267v2`).

## Main declarations

- **Well-partial-order (`WellQuasiOrderedLE`) vs. descending chain condition (`WellFoundedLT`)**:
  `Papers.arxiv_2303_04267.locallyFinite_and_hasBot_of_wellQuasiOrderedLE`,
  `Papers.arxiv_2303_04267.isAntichain_range_singleton_finset_nat`,
  `Papers.arxiv_2303_04267.not_wellQuasiOrderedLE_finset_nat`,
  `Papers.arxiv_2303_04267.finset_nat_locallyFinite_not_wellQuasiOrderedLE`,
  `Papers.arxiv_2303_04267.not_wellQuasiOrderedLE_iff_locallyFinite_and_hasBot_finset_nat`.
- **Lower-endpoint inequality for prefix joins of relative join-irreducibles**:
  `Papers.arxiv_2303_04267.lt_prefixSup_of_supIrred_Icc`,
  `Papers.arxiv_2303_04267.not_prefixSup_lt_left_of_supIrred_Icc`,
  `Papers.arxiv_2303_04267.lt_finset_sup_of_supIrred_Icc`,
  `Papers.arxiv_2303_04267.finset_nat_prefixSup_not_lt_left`,
  `Papers.arxiv_2303_04267.set_nat_antichain_prefixSup_witness`.
- **Independence of the two chain conditions**:
  `Papers.arxiv_2303_04267.int_hasNoBddInfiniteAscChain_not_hasBot`,
  `Papers.arxiv_2303_04267.withTop_nat_wellFoundedLT_not_locallyFinite`.

## Source correspondence

- `arXiv:2303.04267v2`, Theorem 3, condition (1) (`main.tex` line 152): equates
  `"$L$ is well-partially-ordered"` with `"$L$ contains no infinite descending chains"`. Under
  `WellQuasiOrderedLE`, `Finset ℕ` is an infinite locally finite distributive lattice with least
  element `∅` that fails `WellQuasiOrderedLE` via the singleton antichain `n ↦ ({n} : Finset ℕ)`.
- `arXiv:2303.04267v2`, Proof of Theorem 3 (`main.tex` line 201): writes `"all of which are $< x$"`
  instead of `"$< y$"` for the prefix joins $\bigvee_{j=1}^n i_j$ in $S = [x, y]$; in any
  join-semilattice, every nonempty prefix join satisfies $x < \bigvee_{j=0}^n i_j$ and hence
  $\neg (\bigvee_{j=0}^n i_j < x)$. See also `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_04267

/-! ### Source Discrepancies, Counterexamples, and Hypothesis-Sharpness Witnesses -/

section DiscrepanciesAndSharpness

/-- Forward implication under standard well-partial-ordering (`WellQuasiOrderedLE L`): any
nonempty well-partially-ordered distributive lattice satisfying `HasNoBddInfiniteAscChain L` is
locally finite and has a least element. -/
theorem locallyFinite_and_hasBot_of_wellQuasiOrderedLE
    (L : Type*) [DistribLattice L] [Nonempty L] [WellQuasiOrderedLE L]
    (hAsc : HasNoBddInfiniteAscChain L) :
    (∀ x y : L, (Set.Icc x y).Finite) ∧ ∃ bot : L, ∀ x : L, bot ≤ x :=
  ⟨finite_Icc_of_chain_conditions L hAsc, exists_bot_of_wellFoundedLT L⟩

/-- The family of singleton finite sets `n ↦ ({n} : Finset ℕ)` forms an antichain under `⊆`. -/
theorem isAntichain_range_singleton_finset_nat :
    IsAntichain (· ≤ ·) (Set.range (fun n : ℕ ↦ ({n} : Finset ℕ))) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
  have hmn : m = n := Finset.mem_singleton.mp (hle (Finset.mem_singleton_self m))
  exact hne (congrArg _ hmn)

/-- Counterexample on `Finset ℕ`: the distributive lattice `Finset ℕ` of finite subsets of `ℕ` is
not well-partially-ordered (`¬ WellQuasiOrderedLE (Finset ℕ)`), witnessed by the infinite
antichain of singletons `n ↦ ({n} : Finset ℕ)`. -/
theorem not_wellQuasiOrderedLE_finset_nat : ¬ WellQuasiOrderedLE (Finset ℕ) := by
  intro hWQO
  exact (Set.infinite_range_of_injective Finset.singleton_injective)
    (hWQO.finite_of_isAntichain isAntichain_range_singleton_finset_nat)

/-- Joint counterexample on `Finset ℕ`: `Finset ℕ` is an infinite, locally finite distributive
lattice with least element `∅` (and hence satisfies both `WellFoundedLT (Finset ℕ)` and
`HasNoBddInfiniteAscChain (Finset ℕ)`), yet fails `WellQuasiOrderedLE (Finset ℕ)`. -/
theorem finset_nat_locallyFinite_not_wellQuasiOrderedLE :
    Infinite (Finset ℕ) ∧
      (∀ A B : Finset ℕ, (Set.Icc A B).Finite) ∧
      (∃ bot : Finset ℕ, ∀ A : Finset ℕ, bot ≤ A) ∧
      WellFoundedLT (Finset ℕ) ∧
      HasNoBddInfiniteAscChain (Finset ℕ) ∧
      ¬ WellQuasiOrderedLE (Finset ℕ) :=
  ⟨inferInstance,
   Set.finite_Icc,
   ⟨∅, Finset.empty_subset⟩,
   wellFoundedLT_of_locallyFiniteOrder_of_orderBot (Finset ℕ),
   hasNoBddInfiniteAscChain_of_locallyFiniteOrder (Finset ℕ),
   not_wellQuasiOrderedLE_finset_nat⟩

/-- Explicit refutation on `Finset ℕ` of the equivalence obtained when replacing `WellFoundedLT`
by `WellQuasiOrderedLE`. -/
theorem not_wellQuasiOrderedLE_iff_locallyFinite_and_hasBot_finset_nat :
    ¬ ((WellQuasiOrderedLE (Finset ℕ) ∧ HasNoBddInfiniteAscChain (Finset ℕ)) ↔
        (∀ A B : Finset ℕ, (Set.Icc A B).Finite) ∧
          ∃ bot : Finset ℕ, ∀ A : Finset ℕ, bot ≤ A) := by
  intro hiff
  have hrhs : (∀ A B : Finset ℕ, (Set.Icc A B).Finite) ∧
      ∃ bot : Finset ℕ, ∀ A : Finset ℕ, bot ≤ A :=
    ⟨Set.finite_Icc, ⟨∅, Finset.empty_subset⟩⟩
  exact not_wellQuasiOrderedLE_finset_nat (hiff.mpr hrhs).1

/-- Every nonempty prefix join `prefixSupIcc i n` of relative join-irreducibles in `Set.Icc x y`
is strictly greater than the lower endpoint `x`. -/
theorem lt_prefixSup_of_supIrred_Icc {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    x < (prefixSupIcc i n).1 := by
  have hx0 : x < ((i 0).1 : L) := by
    refine lt_of_le_of_ne (i 0).1.2.1 fun heq ↦ (i 0).2.not_isMin ?_
    intro z _
    change ((i 0).1 : L) ≤ z.1
    rw [← heq]
    exact z.2.1
  have h0le : ((i 0).1 : L) ≤ (prefixSupIcc i n).1 := by
    have hle_sub : (i 0).1 ≤ prefixSupIcc i n :=
      Finset.le_sup' (fun k ↦ (i k).1) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    exact hle_sub
  exact lt_of_lt_of_le hx0 h0le

/-- Consequently, no nonempty prefix join `prefixSupIcc i n` of relative join-irreducibles in
`Set.Icc x y` can be strictly less than the lower endpoint `x`. -/
theorem not_prefixSup_lt_left_of_supIrred_Icc {L : Type*} [SemilatticeSup L] {x y : L}
    (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    ¬ ((prefixSupIcc i n).1 < x) :=
  (lt_prefixSup_of_supIrred_Icc i n).not_gt

/-- `Finset.sup` formulation of `lt_prefixSup_of_supIrred_Icc` on `Set.Icc x y` equipped with
`[Fact (x ≤ y)]`, showing `x < ((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1` and hence
`¬ (((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1 < x)`. -/
theorem lt_finset_sup_of_supIrred_Icc {L : Type*} [SemilatticeSup L] {x y : L}
    [Fact (x ≤ y)] (i : ℕ → {z : Set.Icc x y // SupIrred z}) (n : ℕ) :
    x < ((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1 ∧
      ¬ (((Finset.range (n + 1)).sup (fun k ↦ (i k).1)).1 < x) := by
  have hlt := lt_prefixSup_of_supIrred_Icc i n
  rw [prefixSupIcc_eq_finset_sup] at hlt
  exact ⟨hlt, hlt.not_gt⟩

/-- Concrete witness on `Finset ℕ` (`x = ∅`, `y = {0, 1}`, `i₀ = {0}`): `{0}` is join-irreducible
within `Set.Icc (∅ : Finset ℕ) {0, 1}` and satisfies `∅ < {0}`, `{0} < {0, 1}`, and
`¬ ({0} < (∅ : Finset ℕ))`. -/
theorem finset_nat_prefixSup_not_lt_left :
    let x : Finset ℕ := ∅
    let y : Finset ℕ := {0, 1}
    let i₀ : Set.Icc x y :=
      ⟨{0}, Finset.empty_subset _,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 {1})⟩
    SupIrred i₀ ∧ x < i₀.1 ∧ i₀.1 < y ∧ ¬ (i₀.1 < x) := by
  intro x y i₀
  have hirred : SupIrred i₀ := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have hle : ({0} : Finset ℕ) ⊆ ∅ :=
        @hmin ⟨x, le_rfl, Finset.empty_subset y⟩ (Finset.empty_subset _)
      exact Finset.notMem_empty 0 (hle (Finset.mem_singleton_self 0))
    · intro b c hbc
      have hval : (b : Finset ℕ) ∪ (c : Finset ℕ) = {0} := congrArg Subtype.val hbc
      have h0 : (0 : ℕ) ∈ (b : Finset ℕ) ∪ (c : Finset ℕ) := by
        rw [hval]
        exact Finset.mem_singleton_self 0
      rcases Finset.mem_union.mp h0 with h0b | h0c
      · left
        apply Subtype.ext
        apply le_antisymm
        · calc (b : Finset ℕ) ⊆ (b : Finset ℕ) ∪ (c : Finset ℕ) := Finset.subset_union_left
            _ = {0} := hval
        · exact Finset.singleton_subset_iff.mpr h0b
      · right
        apply Subtype.ext
        apply le_antisymm
        · calc (c : Finset ℕ) ⊆ (b : Finset ℕ) ∪ (c : Finset ℕ) := Finset.subset_union_right
            _ = {0} := hval
        · exact Finset.singleton_subset_iff.mpr h0c
  have hxlt : x < i₀.1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.empty_subset _, fun h ↦ ?_⟩
    have h0 : (0 : ℕ) ∈ x := by
      rw [h]
      exact Finset.mem_singleton_self 0
    exact Finset.notMem_empty 0 h0
  have hlty : i₀.1 < y := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 {1}), fun h ↦ ?_⟩
    have h1 : (1 : ℕ) ∈ i₀.1 := by
      rw [h]
      simp [y]
    have h1' : (1 : ℕ) ∈ ({0} : Finset ℕ) := h1
    simp at h1'
  exact ⟨hirred, hxlt, hlty, hxlt.not_gt⟩

/-- Infinite-antichain non-vacuity witness on `Set ℕ` (`x = ∅`, `y = Set.univ`, `i n = {n}`),
simultaneously inhabiting all hypotheses of `strictMono_prefixSup_of_antichain_supIrred` and
`lt_prefixSup_of_supIrred_Icc` and exhibiting `∅ < s_n < s_{n+1} < Set.univ` and `¬ (s_n < ∅)` for
every `n : ℕ`. -/
theorem set_nat_antichain_prefixSup_witness :
    ∃ (i : ℕ → {z : Set.Icc (∅ : Set ℕ) Set.univ // SupIrred z}),
      Function.Injective i ∧
      IsAntichain (· ≤ ·) (Set.range i) ∧
      (∀ n : ℕ, (∅ : Set ℕ) < (prefixSupIcc i n).1) ∧
      (∀ n : ℕ, (prefixSupIcc i n).1 < (prefixSupIcc i (n + 1)).1) ∧
      (∀ n : ℕ, (prefixSupIcc i n).1 < Set.univ) ∧
      ∀ n : ℕ, ¬ ((prefixSupIcc i n).1 < (∅ : Set ℕ)) := by
  have hirred : ∀ n : ℕ,
      SupIrred (⟨({n} : Set ℕ), Set.empty_subset _, Set.subset_univ _⟩ :
        Set.Icc (∅ : Set ℕ) Set.univ) := by
    intro n
    refine ⟨?_, ?_⟩
    · intro hmin
      have hle : ({n} : Set ℕ) ⊆ ∅ :=
        @hmin ⟨∅, le_rfl, Set.empty_subset _⟩ (Set.empty_subset _)
      exact Set.notMem_empty n (hle (Set.mem_singleton n))
    · intro b c hbc
      have hval : (b : Set ℕ) ∪ (c : Set ℕ) = {n} := congrArg Subtype.val hbc
      have hn : n ∈ (b : Set ℕ) ∪ (c : Set ℕ) := by
        rw [hval]
        exact Set.mem_singleton n
      rcases hn with hnb | hnc
      · left
        apply Subtype.ext
        refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hnb)
        calc (b : Set ℕ) ⊆ (b : Set ℕ) ∪ (c : Set ℕ) := Set.subset_union_left
          _ = {n} := hval
      · right
        apply Subtype.ext
        refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hnc)
        calc (c : Set ℕ) ⊆ (b : Set ℕ) ∪ (c : Set ℕ) := Set.subset_union_right
          _ = {n} := hval
  let i : ℕ → {z : Set.Icc (∅ : Set ℕ) Set.univ // SupIrred z} :=
    fun n ↦ ⟨⟨{n}, Set.empty_subset _, Set.subset_univ _⟩, hirred n⟩
  have hi_inj : Function.Injective i := by
    intro m n hmn
    have hset : ({m} : Set ℕ) = {n} := congrArg (fun z ↦ z.1.1) hmn
    exact Set.singleton_eq_singleton_iff.mp hset
  have hi_anti : IsAntichain (· ≤ ·) (Set.range i) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
    have hsub : ({m} : Set ℕ) ⊆ {n} := hle
    have hmn : m = n := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton m))
    exact hne (congrArg i hmn)
  obtain ⟨hstep, hlty⟩ := strictMono_prefixSup_of_antichain_supIrred hi_inj hi_anti
  exact ⟨i, hi_inj, hi_anti, lt_prefixSup_of_supIrred_Icc i, hstep, hlty,
    not_prefixSup_lt_left_of_supIrred_Icc i⟩

/-- Hypothesis-sharpness witness on `ℤ`: the integers form a nonempty locally finite distributive
lattice satisfying `HasNoBddInfiniteAscChain ℤ`, yet fail `WellFoundedLT ℤ` and have no least
element. -/
theorem int_hasNoBddInfiniteAscChain_not_hasBot :
    HasNoBddInfiniteAscChain ℤ ∧
      (∀ x y : ℤ, (Set.Icc x y).Finite) ∧
      ¬ WellFoundedLT ℤ ∧
      ¬ ∃ bot : ℤ, ∀ x : ℤ, bot ≤ x := by
  refine ⟨hasNoBddInfiniteAscChain_of_locallyFiniteOrder ℤ, Set.finite_Icc, ?_, ?_⟩
  · rw [wellFoundedLT_iff_not_exists_descending_chain]
    push Not
    refine ⟨fun n : ℕ ↦ -(n : ℤ), fun n ↦ ?_⟩
    dsimp only
    omega
  · rintro ⟨bot, hbot⟩
    have h := hbot (bot - 1)
    omega

/-- Hypothesis-sharpness witness on `WithTop ℕ`: `WithTop ℕ` is a nonempty distributive lattice
with least element `⊥` satisfying `WellFoundedLT (WithTop ℕ)`, yet fails
`HasNoBddInfiniteAscChain (WithTop ℕ)` and has an infinite interval `Set.Icc ⊥ ⊤`. -/
theorem withTop_nat_wellFoundedLT_not_locallyFinite :
    WellFoundedLT (WithTop ℕ) ∧
      (∃ bot : WithTop ℕ, ∀ x : WithTop ℕ, bot ≤ x) ∧
      ¬ HasNoBddInfiniteAscChain (WithTop ℕ) ∧
      (Set.Icc (⊥ : WithTop ℕ) ⊤).Infinite := by
  refine ⟨inferInstance, ⟨⊥, fun _ ↦ bot_le⟩, ?_, ?_⟩
  · rw [hasNoBddInfiniteAscChain_iff]
    push Not
    refine ⟨fun n : ℕ ↦ (n : WithTop ℕ), ⊤, ?_, fun n ↦ WithTop.coe_lt_top n⟩
    intro n
    exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
  · rw [Set.Icc_bot_top]
    exact Set.infinite_univ_iff.mpr
      (Infinite.of_injective (fun n : ℕ ↦ (n : WithTop ℕ)) WithTop.coe_injective)

end DiscrepanciesAndSharpness

end Papers.arxiv_2303_04267
