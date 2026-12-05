module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2305_17541.MaximalChains

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# The Lower Bound for Minimal Posets with Prescribed Maximal Chain Cardinalities

This module formalizes Section 5 (The Lower Bound, including Theorem 1, Theorem 2, and Figure 2)
of Todd Bichoupan, *"Minimal Posets with Prescribed Maximal Chain Cardinalities"*
(`arXiv:2305.17541v1`):

1. **Lower bound (`\label{LB}`, Theorem 1)**:
   fixing a maximum-cardinality chain `M` of cardinality `S.sup`, every maximal chain `C` is
   uniquely determined by `C \ M`, yielding `S.card ≤ 2 ^ (Fintype.card P - S.sup)`,
   `Nat.clog 2 S.card ≤ Fintype.card P - S.sup`, and
   `(S.sup : ℝ) + Real.logb 2 S.card ≤ Fintype.card P`
   (`card_maxChainCardMultiset_le_two_pow`, `clog_card_maxChainCardMultiset_le`,
   `sup_add_logb_card_maxChainCardMultiset_le`).
2. **Sharpness via ordinal sums (`\label{Sums}`, Theorem 2)**:
   for `k : ℕ` and `a : Fin k → ℕ`, the Grätzer ordinal sum `LowerBoundSharpPoset k a` of
   summands `Fin (a i + 1) ⊕ Unit` has cardinality `2 * k + ∑ i, a i`, realizes
   `prescribedSumsMultiset k a` of cardinality `2 ^ k` and supremum `k + ∑ i, a i`, is minimal
   (`isMinCardPosetFor_lowerBoundSharpPoset`), attains the lower bound with equality
   (`card_lowerBoundSharpPoset_eq_sup_add_clog`, `card_lowerBoundSharpPoset_eq_sup_add_logb`),
   and witnesses Theorem 2 for `1 ≤ k` (`exists_poset_lowerBound_sharp`).
3. **Figure 2 concrete instantiation** (`figLBWeights`, `figLBMultiset`):
   verification on `k = 3`, `a = ![1, 2, 4]` that `LowerBoundSharpPoset 3 a` has cardinality `13`
   and realizes `{3, 4, 5, 6, 7, 8, 9, 10}`.

## Main declarations

- `Papers.«arxiv-2305.17541».card_maxChainCardMultiset_le_two_pow`,
  `Papers.«arxiv-2305.17541».clog_card_maxChainCardMultiset_le`,
  `Papers.«arxiv-2305.17541».sup_add_logb_card_maxChainCardMultiset_le`
- `Papers.«arxiv-2305.17541».subsetSumsMultiset`,
  `Papers.«arxiv-2305.17541».prescribedSumsMultiset`,
  `Papers.«arxiv-2305.17541».OrdinalSumSummand`,
  `Papers.«arxiv-2305.17541».LowerBoundSharpPoset`,
  `Papers.«arxiv-2305.17541».card_ordinalSumSummand`,
  `Papers.«arxiv-2305.17541».card_lowerBoundSharpPoset`,
  `Papers.«arxiv-2305.17541».maxChainCardMultiset_lowerBoundSharpPoset`,
  `Papers.«arxiv-2305.17541».isMinCardPosetFor_lowerBoundSharpPoset`,
  `Papers.«arxiv-2305.17541».card_lowerBoundSharpPoset_eq_sup_add_clog`,
  `Papers.«arxiv-2305.17541».card_lowerBoundSharpPoset_eq_sup_add_logb`,
  `Papers.«arxiv-2305.17541».exists_poset_lowerBound_sharp`
- `Papers.«arxiv-2305.17541».figLBWeights`,
  `Papers.«arxiv-2305.17541».figLBMultiset`,
  `Papers.«arxiv-2305.17541».card_lowerBoundSharpPoset_figLB`,
  `Papers.«arxiv-2305.17541».maxChainCardMultiset_lowerBoundSharpPoset_figLB`,
  `Papers.«arxiv-2305.17541».isMinCardPosetFor_lowerBoundSharpPoset_figLB`

## Source correspondence

- `arXiv:2305.17541v1`, Section 5 (The Lower Bound):
  - Theorem 1 (`\label{LB}`): `card_maxChainCardMultiset_le_two_pow`,
    `clog_card_maxChainCardMultiset_le`, `sup_add_logb_card_maxChainCardMultiset_le`.
  - Theorem 2 (`\label{Sums}`): `subsetSumsMultiset`, `prescribedSumsMultiset`,
    `LowerBoundSharpPoset`, `card_lowerBoundSharpPoset`,
    `maxChainCardMultiset_lowerBoundSharpPoset`, `isMinCardPosetFor_lowerBoundSharpPoset`,
    `card_lowerBoundSharpPoset_eq_sup_add_clog`, `card_lowerBoundSharpPoset_eq_sup_add_logb`,
    `exists_poset_lowerBound_sharp`.
  - Figure 2 (`\label{FigLB}`): `figLBWeights`, `figLBMultiset`,
    `card_lowerBoundSharpPoset_figLB`, `maxChainCardMultiset_lowerBoundSharpPoset_figLB`,
    `isMinCardPosetFor_lowerBoundSharpPoset_figLB`.
-/

public section

open Finset Function

namespace Papers.arxiv_2305_17541

/-! ### Section 5: The Lower Bound -/

section LowerBound

/-- **Theorem 1 (`\label{LB}`, exponential form)**: for any finite partial order `P`,
`(maxChainCardMultiset P).card ≤ 2 ^ (Fintype.card P - (maxChainCardMultiset P).sup)`. -/
theorem card_maxChainCardMultiset_le_two_pow (P : Type*) [PartialOrder P] [Fintype P] :
    (maxChainCardMultiset P).card ≤
      2 ^ (Fintype.card P - (maxChainCardMultiset P).sup) := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_mem_maximalChains_card_eq_sup (P := P)
  have hMchain : IsChain (· ≤ ·) (M : Set P) := isChain_of_mem_maximalChains hM
  let offM : maximalChains P → (Finset.univ \ M).powerset := fun C ↦
    ⟨C.1 \ M, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)⟩
  have hoffM_inj : Function.Injective offM := by
    intro C₁ C₂ h
    have hdiff : C₁.1 \ M = C₂.1 \ M := congrArg Subtype.val h
    have hrec : ∀ C ∈ maximalChains P,
        C = (C \ M) ∪ M.filter (fun y ↦ ∀ a ∈ C \ M, y ≤ a ∨ a ≤ y) := by
      intro C hC
      let A := C \ M
      let B := M.filter (fun y ↦ ∀ a ∈ A, y ≤ a ∨ a ≤ y)
      have hCchain : IsChain (· ≤ ·) (C : Set P) := isChain_of_mem_maximalChains hC
      have hsub : (C : Set P) ⊆ ((A ∪ B : Finset P) : Set P) := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_union]
        by_cases hzM : z ∈ M
        · right
          refine Finset.mem_filter.mpr ⟨hzM, fun a ha ↦ ?_⟩
          have haC : a ∈ C := (Finset.mem_sdiff.mp ha).1
          by_cases hza : z = a
          · exact Or.inl (hza ▸ le_rfl)
          · exact hCchain hz haC hza
        · left
          exact Finset.mem_sdiff.mpr ⟨hz, hzM⟩
      have hABchain : IsChain (· ≤ ·) ((A ∪ B : Finset P) : Set P) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_union] at hu hv
        rcases hu with huA | huB <;> rcases hv with hvA | hvB
        · exact hCchain (Finset.mem_sdiff.mp huA).1 (Finset.mem_sdiff.mp hvA).1 huv
        · exact ((Finset.mem_filter.mp hvB).2 u huA).symm
        · exact (Finset.mem_filter.mp huB).2 v hvA
        · exact hMchain (Finset.mem_filter.mp huB).1 (Finset.mem_filter.mp hvB).1 huv
      exact Finset.coe_injective ((isMaxChain_of_mem_maximalChains hC).2 hABchain hsub)
    apply Subtype.ext
    rw [hrec C₁.1 C₁.2, hrec C₂.1 C₂.2, hdiff]
  have hcard_le :
      (maximalChains P).card ≤ ((Finset.univ \ M).powerset).card := by
    simpa using Finset.card_le_card_of_injOn
      (f := fun C : Finset P ↦ C \ M)
      (fun _ _ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl))
      (fun C₁ hC₁ C₂ hC₂ h ↦
        congrArg Subtype.val (hoffM_inj (Subtype.ext h : offM ⟨C₁, hC₁⟩ = offM ⟨C₂, hC₂⟩)))
  rw [card_maxChainCardMultiset]
  refine hcard_le.trans ?_
  rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ,
    hMcard]

/-- **Theorem 1 (`\label{LB}`, ceiling logarithm form)**: for any finite partial order `P`,
`Nat.clog 2 (maxChainCardMultiset P).card ≤ Fintype.card P - (maxChainCardMultiset P).sup`. -/
theorem clog_card_maxChainCardMultiset_le (P : Type*) [PartialOrder P] [Fintype P] :
    Nat.clog 2 (maxChainCardMultiset P).card ≤
      Fintype.card P - (maxChainCardMultiset P).sup :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (card_maxChainCardMultiset_le_two_pow P)

/-- **Theorem 1 (`\label{LB}`, real logarithm form)**: for any finite partial order `P`,
`((maxChainCardMultiset P).sup : ℝ) + Real.logb 2 (maxChainCardMultiset P).card ≤
Fintype.card P`. -/
theorem sup_add_logb_card_maxChainCardMultiset_le (P : Type*) [PartialOrder P] [Fintype P] :
    ((maxChainCardMultiset P).sup : ℝ) + Real.logb 2 (maxChainCardMultiset P).card ≤
      Fintype.card P := by
  have hne : maxChainCardMultiset P ≠ 0 := maxChainCardMultiset_ne_zero
  have hn_pos : 0 < (maxChainCardMultiset P).card :=
    Multiset.card_pos_iff_exists_mem.mpr (Multiset.ne_zero_iff_exists_mem.mp hne)
  have hpow :
      (((maxChainCardMultiset P).card : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (Fintype.card P - (maxChainCardMultiset P).sup) := by
    exact_mod_cast card_maxChainCardMultiset_le_two_pow P
  have hlog :
      Real.logb 2 (maxChainCardMultiset P).card ≤
        ((Fintype.card P - (maxChainCardMultiset P).sup : ℕ) : ℝ) := by
    have hlog_mono :
        Real.logb 2 (maxChainCardMultiset P).card ≤
          Real.logb 2 ((2 : ℝ) ^ (Fintype.card P - (maxChainCardMultiset P).sup)) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr hn_pos) hpow)
        (Real.log_nonneg (by norm_num))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_mono
    exact hlog_mono
  have hsup_le : (maxChainCardMultiset P).sup ≤ Fintype.card P := by
    obtain ⟨M, -, hM⟩ := exists_mem_maximalChains_card_eq_sup (P := P)
    exact hM ▸ M.card_le_univ
  have hcast_sub :
      ((Fintype.card P - (maxChainCardMultiset P).sup : ℕ) : ℝ) =
        (Fintype.card P : ℝ) - ((maxChainCardMultiset P).sup : ℝ) :=
    Nat.cast_sub hsup_le
  linarith

/-- Multiset `sums(a)` of all `2 ^ k` subset sums `∑ i ∈ J, a i` (`J ⊆ Fin k`). -/
def subsetSumsMultiset (k : ℕ) (a : Fin k → ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Finset (Fin k))).val.map fun J ↦ ∑ i ∈ J, a i

/-- Definitional unfolding of `subsetSumsMultiset`. -/
lemma subsetSumsMultiset_def (k : ℕ) (a : Fin k → ℕ) :
    subsetSumsMultiset k a =
      (Finset.univ : Finset (Finset (Fin k))).val.map fun J ↦ ∑ i ∈ J, a i := by
  rfl

@[simp, grind =]
theorem mem_subsetSumsMultiset_iff {k : ℕ} {a : Fin k → ℕ} {x : ℕ} :
    x ∈ subsetSumsMultiset k a ↔ ∃ J : Finset (Fin k), ∑ i ∈ J, a i = x := by
  rw [subsetSumsMultiset_def, Multiset.mem_map]
  simp

/-- Prescribed multiset `S = {k + x : x ∈ sums(a)}` of Theorem 2 (`\label{Sums}`). -/
def prescribedSumsMultiset (k : ℕ) (a : Fin k → ℕ) : Multiset ℕ :=
  (subsetSumsMultiset k a).map (k + ·)

/-- Definitional unfolding of `prescribedSumsMultiset`. -/
lemma prescribedSumsMultiset_def (k : ℕ) (a : Fin k → ℕ) :
    prescribedSumsMultiset k a = (subsetSumsMultiset k a).map (k + ·) := by rfl

@[simp, grind =]
theorem mem_prescribedSumsMultiset_iff {k : ℕ} {a : Fin k → ℕ} {x : ℕ} :
    x ∈ prescribedSumsMultiset k a ↔ ∃ J : Finset (Fin k), k + ∑ i ∈ J, a i = x := by
  rw [prescribedSumsMultiset_def, Multiset.mem_map]
  simp [mem_subsetSumsMultiset_iff]

@[simp]
theorem card_subsetSumsMultiset (k : ℕ) (a : Fin k → ℕ) :
    (subsetSumsMultiset k a).card = 2 ^ k := by
  rw [subsetSumsMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

@[simp]
theorem card_prescribedSumsMultiset (k : ℕ) (a : Fin k → ℕ) :
    (prescribedSumsMultiset k a).card = 2 ^ k := by
  rw [prescribedSumsMultiset_def, Multiset.card_map, card_subsetSumsMultiset]

theorem prescribedSumsMultiset_ne_zero (k : ℕ) (a : Fin k → ℕ) :
    prescribedSumsMultiset k a ≠ 0 := by
  rw [← Multiset.card_pos, card_prescribedSumsMultiset]
  exact Nat.two_pow_pos k

theorem pos_of_mem_prescribedSumsMultiset {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℕ) {x : ℕ}
    (hx : x ∈ prescribedSumsMultiset k a) : 0 < x := by
  obtain ⟨J, rfl⟩ := mem_prescribedSumsMultiset_iff.mp hx
  omega

@[simp]
theorem sup_prescribedSumsMultiset (k : ℕ) (a : Fin k → ℕ) :
    (prescribedSumsMultiset k a).sup = k + ∑ i, a i := by
  refine le_antisymm ?_ ?_
  · rw [Multiset.sup_le]
    intro x hx
    obtain ⟨J, rfl⟩ := mem_prescribedSumsMultiset_iff.mp hx
    exact Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) k
  · exact Multiset.le_sup (mem_prescribedSumsMultiset_iff.mpr ⟨Finset.univ, rfl⟩)

/-- Elementary summand `P_i = Fin (m + 1) ⊕ Unit` in Theorem 2: a chain of `m + 1` elements
together with one isolated incomparable element. -/
abbrev OrdinalSumSummand (m : ℕ) : Type :=
  Fin (m + 1) ⊕ Unit

/-- Grätzer ordinal sum `∑_{i=0}^{k-1} (Fin (a i + 1) ⊕ Unit)` realizing
`prescribedSumsMultiset k a` with minimal cardinality `2 * k + ∑ i, a i`. -/
abbrev LowerBoundSharpPoset (k : ℕ) (a : Fin k → ℕ) : Type :=
  _root_.Lex (Σ i : Fin k, OrdinalSumSummand (a i))

/-- Cardinality of each ordinal-sum summand `OrdinalSumSummand m`:
`Fintype.card (OrdinalSumSummand m) = m + 2`. -/
theorem card_ordinalSumSummand (m : ℕ) :
    Fintype.card (OrdinalSumSummand m) = m + 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

/-- Cardinality of `LowerBoundSharpPoset k a`: `|LowerBoundSharpPoset k a| = 2 * k + ∑ i, a i`.
-/
theorem card_lowerBoundSharpPoset (k : ℕ) (a : Fin k → ℕ) :
    Fintype.card (LowerBoundSharpPoset k a) = 2 * k + ∑ i, a i := by
  rw [Fintype.card_congr ⟨ofLex, toLex, fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_sigma]
  simp only [card_ordinalSumSummand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

private def summandLeftChain (m : ℕ) : Finset (OrdinalSumSummand m) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

private def summandRightChain (m : ℕ) : Finset (OrdinalSumSummand m) :=
  {Sum.inr ()}

private theorem summandLeftChain_mem_maximalChains (m : ℕ) :
    summandLeftChain m ∈ maximalChains (OrdinalSumSummand m) := by
  rw [mem_maximalChains_iff]
  have hchain : IsChain (· ≤ ·) (summandLeftChain m : Set (OrdinalSumSummand m)) := by
    intro x hx y hy _
    rw [Finset.mem_coe, summandLeftChain, Finset.mem_map] at hx hy
    rcases hx with ⟨i₁, -, rfl⟩
    rcases hy with ⟨i₂, -, rfl⟩
    exact (le_total i₁ i₂).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
  refine ⟨hchain, fun s hs hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
  rcases x with i | ⟨⟩
  · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · exfalso
    have h0 : (Sum.inl 0 : OrdinalSumSummand m) ∈ s :=
      hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩))
    have hne : (Sum.inl 0 : OrdinalSumSummand m) ≠ Sum.inr () := by simp
    rcases hs h0 hx hne with hle | hge
    · exact Sum.not_inl_le_inr hle
    · exact Sum.not_inr_le_inl hge

private theorem summandRightChain_mem_maximalChains (m : ℕ) :
    summandRightChain m ∈ maximalChains (OrdinalSumSummand m) := by
  rw [mem_maximalChains_iff]
  refine ⟨by simp [summandRightChain], fun s hs hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
  have hr : (Sum.inr () : OrdinalSumSummand m) ∈ s :=
    hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  rcases x with i | ⟨⟩
  · exfalso
    have hne : (Sum.inl i : OrdinalSumSummand m) ≠ Sum.inr () := by simp
    rcases hs hx hr hne with hle | hge
    · exact Sum.not_inl_le_inr hle
    · exact Sum.not_inr_le_inl hge
  · exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)

private def summandMaxChainEquiv (m : ℕ) : Bool ≃ maximalChains (OrdinalSumSummand m) where
  toFun
    | true => ⟨summandLeftChain m, summandLeftChain_mem_maximalChains m⟩
    | false => ⟨summandRightChain m, summandRightChain_mem_maximalChains m⟩
  invFun C := decide (Sum.inr () ∉ C.1)
  left_inv
    | true => by simp [summandLeftChain]
    | false => by simp [summandRightChain]
  right_inv C := by
    apply Subtype.ext
    have hmax := isMaxChain_of_mem_maximalChains C.2
    by_cases hr : Sum.inr () ∈ C.1
    · simp only [hr, not_true_eq_false, decide_false]
      refine Finset.coe_injective (hmax.2
        (isMaxChain_of_mem_maximalChains (summandRightChain_mem_maximalChains m)).1
        fun x hx ↦ ?_).symm
      rcases x with i | ⟨⟩
      · exfalso
        have hne : (Sum.inl i : OrdinalSumSummand m) ≠ Sum.inr () := by simp
        rcases hmax.1 hx hr hne with hle | hge
        · exact Sum.not_inl_le_inr hle
        · exact Sum.not_inr_le_inl hge
      · exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
    · simp only [hr, not_false_eq_true, decide_true]
      refine Finset.coe_injective (hmax.2
        (isMaxChain_of_mem_maximalChains (summandLeftChain_mem_maximalChains m)).1
        fun x hx ↦ ?_).symm
      rcases x with i | ⟨⟩
      · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · exact (hr hx).elim

private def lexSigmaEmb {ι : Type*} {α : ι → Type*} (i : ι) :
    α i ↪ _root_.Lex (Σ j : ι, α j) where
  toFun x := toLex ⟨i, x⟩
  inj' x y h := by
    have h' : (⟨i, x⟩ : Σ j : ι, α j) = ⟨i, y⟩ := ofLex_inj.mpr h
    cases h'
    rfl

private noncomputable def lexSigmaChain {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, LE (α i)]
    [∀ i, Fintype (α i)] (f : ∀ i : ι, maximalChains (α i)) :
    Finset (_root_.Lex (Σ i : ι, α i)) := by
  classical
  exact Finset.univ.biUnion fun i ↦ (f i).1.map (lexSigmaEmb i)

private theorem mem_lexSigmaChain_iff {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, LE (α i)]
    [∀ i, Fintype (α i)] (f : ∀ i : ι, maximalChains (α i)) (u : _root_.Lex (Σ i : ι, α i)) :
    u ∈ lexSigmaChain f ↔ (ofLex u).2 ∈ (f (ofLex u).1).1 := by
  classical
  change u ∈ Finset.univ.biUnion (fun i ↦ (f i).1.map (lexSigmaEmb i)) ↔
    (ofLex u).2 ∈ (f (ofLex u).1).1
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
  refine ⟨?_, fun hx ↦ ⟨(ofLex u).1, (ofLex u).2, hx, toLex_ofLex u⟩⟩
  rintro ⟨j, y, hy, rfl⟩
  exact hy

private theorem lexSigmaChain_mem_maximalChains {ι : Type*} [LinearOrder ι] [Fintype ι]
    {α : ι → Type*} [∀ i, PartialOrder (α i)] [∀ i, Fintype (α i)]
    (f : ∀ i : ι, maximalChains (α i)) :
    lexSigmaChain f ∈ maximalChains (_root_.Lex (Σ i : ι, α i)) := by
  rw [mem_maximalChains_iff]
  have hchain : IsChain (· ≤ ·) (lexSigmaChain f : Set (_root_.Lex (Σ i : ι, α i))) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_lexSigmaChain_iff] at hu hv
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Sigma.Lex.left _ _ hij)
    · have hxy : x ≠ y := fun h ↦ huv (congrArg (lexSigmaEmb i) h)
      exact ((isChain_of_mem_maximalChains (f i).2) hu hv hxy).imp
        (Sigma.Lex.right _ _) (Sigma.Lex.right _ _)
    · exact Or.inr (Sigma.Lex.left _ _ hji)
  refine ⟨hchain, fun s hs hsub ↦ Set.Subset.antisymm hsub fun u hu ↦ ?_⟩
  rcases u with ⟨i, z⟩
  let si : Set (α i) := {x : α i | toLex ⟨i, x⟩ ∈ s}
  have hsub_i : ((f i).1 : Set (α i)) ⊆ si := fun x hx ↦
    hsub (Finset.mem_coe.mpr ((mem_lexSigmaChain_iff f (toLex ⟨i, x⟩)).mpr hx))
  have hchain_i : IsChain (· ≤ ·) si := by
    intro x hx y hy hxy
    have hne : (toLex ⟨i, x⟩ : _root_.Lex (Σ j : ι, α j)) ≠ toLex ⟨i, y⟩ :=
      (lexSigmaEmb i).injective.ne hxy
    rcases hs hx hy hne with hle | hge
    · rw [Sigma.Lex.le_def] at hle
      rcases hle with hlt | ⟨_, hle'⟩
      · exact (lt_irrefl i hlt).elim
      · exact Or.inl hle'
    · rw [Sigma.Lex.le_def] at hge
      rcases hge with hlt | ⟨_, hge'⟩
      · exact (lt_irrefl i hlt).elim
      · exact Or.inr hge'
  have heq_i : ((f i).1 : Set (α i)) = si :=
    (isMaxChain_of_mem_maximalChains (f i).2).2 hchain_i hsub_i
  have hz_mem : z ∈ ((f i).1 : Set (α i)) := heq_i ▸ hu
  exact Finset.mem_coe.mpr ((mem_lexSigmaChain_iff f (toLex ⟨i, z⟩)).mpr hz_mem)

private noncomputable def maximalChainsLexSigmaEquiv {ι : Type*} [LinearOrder ι] [Fintype ι]
    {α : ι → Type*} [∀ i, PartialOrder (α i)] [∀ i, Fintype (α i)] :
    (∀ i : ι, maximalChains (α i)) ≃ maximalChains (_root_.Lex (Σ i : ι, α i)) where
  toFun f := ⟨lexSigmaChain f, lexSigmaChain_mem_maximalChains f⟩
  invFun C i := by
    classical
    refine ⟨Finset.univ.filter fun x : α i ↦ toLex ⟨i, x⟩ ∈ C.1, ?_⟩
    rw [mem_maximalChains_iff]
    have hchain_i :
        IsChain (· ≤ ·)
          ((Finset.univ.filter fun x : α i ↦ toLex ⟨i, x⟩ ∈ C.1 : Finset (α i)) : Set (α i)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hne : (toLex ⟨i, x⟩ : _root_.Lex (Σ j : ι, α j)) ≠ toLex ⟨i, y⟩ :=
        (lexSigmaEmb i).injective.ne hxy
      rcases (isChain_of_mem_maximalChains C.2) hx hy hne with hle | hge
      · rw [Sigma.Lex.le_def] at hle
        rcases hle with hlt | ⟨_, hle'⟩
        · exact (lt_irrefl i hlt).elim
        · exact Or.inl hle'
      · rw [Sigma.Lex.le_def] at hge
        rcases hge with hlt | ⟨_, hge'⟩
        · exact (lt_irrefl i hlt).elim
        · exact Or.inr hge'
    refine ⟨hchain_i, fun t ht hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
    let C' : Set (_root_.Lex (Σ j : ι, α j)) :=
      (C.1 : Set _) ∪ {toLex ⟨i, x⟩ | x ∈ t}
    have hC_sub : (C.1 : Set _) ⊆ C' := Set.subset_union_left
    have hC'_chain : IsChain (· ≤ ·) C' := by
      intro u hu v hv huv
      rcases hu with huC | ⟨x, hxt, rfl⟩ <;> rcases hv with hvC | ⟨y, hyt, rfl⟩
      · exact (isChain_of_mem_maximalChains C.2) huC hvC huv
      · rcases u with ⟨j, w⟩
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact Or.inl (Sigma.Lex.left _ _ hji)
        · have hw : w ∈ t :=
            hsub (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huC⟩))
          have hwy : w ≠ y := fun h ↦ huv (congrArg (lexSigmaEmb j) h)
          exact (ht hw hyt hwy).imp (Sigma.Lex.right _ _) (Sigma.Lex.right _ _)
        · exact Or.inr (Sigma.Lex.left _ _ hij)
      · rcases v with ⟨j, w⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Or.inl (Sigma.Lex.left _ _ hij)
        · have hw : w ∈ t :=
            hsub (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvC⟩))
          have hxw : x ≠ w := fun h ↦ huv (congrArg (lexSigmaEmb i) h)
          exact (ht hxt hw hxw).imp (Sigma.Lex.right _ _) (Sigma.Lex.right _ _)
        · exact Or.inr (Sigma.Lex.left _ _ hji)
      · have hxy : x ≠ y := fun h ↦ huv (congrArg (lexSigmaEmb i) h)
        exact (ht hxt hyt hxy).imp (Sigma.Lex.right _ _) (Sigma.Lex.right _ _)
    have hCC' : (C.1 : Set _) = C' :=
      (isMaxChain_of_mem_maximalChains C.2).2 hC'_chain hC_sub
    have hzC : toLex ⟨i, z⟩ ∈ C.1 := by
      rw [← Finset.mem_coe, hCC']
      exact Or.inr ⟨z, hz, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC⟩)
  left_inv f := by
    classical
    ext i x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lexSigmaChain_iff]
    rfl
  right_inv C := by
    classical
    ext u
    rcases u with ⟨i, x⟩
    change (toLex ⟨i, x⟩ ∈ lexSigmaChain _) ↔ toLex ⟨i, x⟩ ∈ C.1
    simp only [mem_lexSigmaChain_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

private theorem card_lexSigmaChain {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, LE (α i)] [∀ i, Fintype (α i)]
    (f : ∀ i : ι, maximalChains (α i)) :
    (lexSigmaChain f).card = ∑ i : ι, (f i).1.card := by
  classical
  rw [lexSigmaChain, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hv
    rw [Finset.mem_map] at hu hv
    obtain ⟨x, -, rfl⟩ := hu
    obtain ⟨y, -, h⟩ := hv
    exact hij (congrArg Sigma.fst (ofLex_inj.mpr h)).symm

private def finsetEquivBoolFun (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun J i := decide (i ∈ J)
  invFun f := Finset.univ.filter fun i ↦ f i = true
  left_inv J := by ext i; simp
  right_inv f := by ext i; simp

/-- **Theorem 2 (`\label{Sums}`, maximal-chain multiset)**: the maximal chain cardinalities of
`LowerBoundSharpPoset k a` form the multiset `prescribedSumsMultiset k a`. -/
theorem maxChainCardMultiset_lowerBoundSharpPoset (k : ℕ) (a : Fin k → ℕ) :
    maxChainCardMultiset (LowerBoundSharpPoset k a) = prescribedSumsMultiset k a := by
  classical
  let eJ : Finset (Fin k) ≃ maximalChains (LowerBoundSharpPoset k a) :=
    ((finsetEquivBoolFun k).trans
      (Equiv.piCongrRight fun i ↦ summandMaxChainEquiv (a i))).trans
      maximalChainsLexSigmaEquiv
  let emb : Finset (Fin k) ↪ Finset (LowerBoundSharpPoset k a) :=
    ⟨fun J ↦ (eJ J).1, fun J₁ J₂ h ↦ eJ.injective (Subtype.ext h)⟩
  have hmc_eq :
      maximalChains (LowerBoundSharpPoset k a) =
        (Finset.univ : Finset (Finset (Fin k))).map emb := by
    ext C
    simp only [Finset.mem_map, Finset.mem_univ, emb, true_and]
    exact ⟨fun hC ↦ ⟨eJ.symm ⟨C, hC⟩, congrArg Subtype.val (eJ.apply_symm_apply ⟨C, hC⟩)⟩,
      by rintro ⟨J, rfl⟩; exact (eJ J).2⟩
  rw [maxChainCardMultiset_def, hmc_eq, Finset.map_val, Multiset.map_map,
    prescribedSumsMultiset_def, subsetSumsMultiset_def, Multiset.map_map]
  congr 1
  ext J
  change (lexSigmaChain fun i ↦ summandMaxChainEquiv (a i) (decide (i ∈ J))).card =
    k + ∑ i ∈ J, a i
  rw [card_lexSigmaChain]
  have hterm :
      ∀ i : Fin k,
        ((summandMaxChainEquiv (a i)) (decide (i ∈ J))).1.card =
          1 + if i ∈ J then a i else 0 := by
    intro i
    by_cases hi : i ∈ J
    · simp [hi, summandMaxChainEquiv, summandLeftChain, Nat.add_comm]
    · simp [hi, summandMaxChainEquiv, summandRightChain]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.sum_filter]
  rw [show (Finset.univ.filter fun i : Fin k ↦ i ∈ J) = J by ext i; simp]

/-- **Theorem 2 (`\label{Sums}`, minimality)**: for every `k : ℕ` and `a : Fin k → ℕ`,
`LowerBoundSharpPoset k a` is a minimal-cardinality poset realizing
`prescribedSumsMultiset k a`. -/
theorem isMinCardPosetFor_lowerBoundSharpPoset (k : ℕ) (a : Fin k → ℕ) :
    IsMinCardPosetFor (LowerBoundSharpPoset k a) (prescribedSumsMultiset k a) := by
  refine ⟨maxChainCardMultiset_lowerBoundSharpPoset k a, fun Q _ _ hQ ↦ ?_⟩
  have hsup_le : k + ∑ i, a i ≤ Fintype.card Q := by
    obtain ⟨M, -, hM⟩ := exists_mem_maximalChains_card_eq_sup (P := Q)
    have hMle : M.card ≤ Fintype.card Q := M.card_le_univ
    rw [hM, hQ, sup_prescribedSumsMultiset] at hMle
    exact hMle
  have hpow : 2 ^ k ≤ 2 ^ (Fintype.card Q - (k + ∑ i, a i)) := by
    have h1 := card_maxChainCardMultiset_le_two_pow Q
    rw [hQ, card_prescribedSumsMultiset, sup_prescribedSumsMultiset] at h1
    exact h1
  have hk_le : k ≤ Fintype.card Q - (k + ∑ i, a i) :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow
  have hk_add : k + (k + ∑ i, a i) ≤ Fintype.card Q :=
    (Nat.le_sub_iff_add_le hsup_le).mp hk_le
  rw [card_lowerBoundSharpPoset, two_mul, Nat.add_assoc]
  exact hk_add

/-- **Theorem 2 (`\label{Sums}`, ceiling-log equality)**: for every `k : ℕ`,
`LowerBoundSharpPoset k a` attains `S.sup + Nat.clog 2 S.card` with equality. -/
theorem card_lowerBoundSharpPoset_eq_sup_add_clog (k : ℕ) (a : Fin k → ℕ) :
    Fintype.card (LowerBoundSharpPoset k a) =
      (prescribedSumsMultiset k a).sup + Nat.clog 2 (prescribedSumsMultiset k a).card := by
  rw [card_lowerBoundSharpPoset, sup_prescribedSumsMultiset, card_prescribedSumsMultiset,
    Nat.clog_pow 2 k Nat.one_lt_two]
  omega

/-- **Theorem 2 (`\label{Sums}`, real-log equality)**: for every `k : ℕ`,
`LowerBoundSharpPoset k a` attains `(S.sup : ℝ) + Real.logb 2 S.card` with equality. -/
theorem card_lowerBoundSharpPoset_eq_sup_add_logb (k : ℕ) (a : Fin k → ℕ) :
    (Fintype.card (LowerBoundSharpPoset k a) : ℝ) =
      ((prescribedSumsMultiset k a).sup : ℝ) +
        Real.logb 2 (prescribedSumsMultiset k a).card := by
  rw [card_lowerBoundSharpPoset, sup_prescribedSumsMultiset, card_prescribedSumsMultiset]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  ring

/-- **Theorem 2 (`\label{Sums}`, existential form)**: for every positive integer `k` and
weights `a : Fin k → ℕ`, there exists a nonempty finite partial order `P` realizing
`S = prescribedSumsMultiset k a` whose cardinality attains
`2 * k + ∑ i, a i = (S.sup : ℝ) + Real.logb 2 S.card` and minimizes poset cardinality for `S`. -/
theorem exists_poset_lowerBound_sharp (k : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      Nonempty P ∧
      maxChainCardMultiset P = prescribedSumsMultiset k a ∧
      Fintype.card P = 2 * k + ∑ i, a i ∧
      (Fintype.card P : ℝ) =
        ((prescribedSumsMultiset k a).sup : ℝ) +
          Real.logb 2 (prescribedSumsMultiset k a).card ∧
      IsMinCardPosetFor P (prescribedSumsMultiset k a) :=
  ⟨LowerBoundSharpPoset k a, inferInstance, inferInstance,
    ⟨toLex ⟨⟨0, hk⟩, Sum.inr ()⟩⟩,
    maxChainCardMultiset_lowerBoundSharpPoset k a,
    card_lowerBoundSharpPoset k a,
    card_lowerBoundSharpPoset_eq_sup_add_logb k a,
    isMinCardPosetFor_lowerBoundSharpPoset k a⟩

/-- Weights `a = (1, 2, 4)` from Figure 2 (`\label{FigLB}`). -/
def figLBWeights : Fin 3 → ℕ := ![1, 2, 4]

/-- Definitional unfolding of `figLBWeights`. -/
lemma figLBWeights_def : figLBWeights = ![1, 2, 4] := by rfl

/-- Prescribed multiset `{3, 4, 5, 6, 7, 8, 9, 10}` from Figure 2 (`\label{FigLB}`). -/
def figLBMultiset : Multiset ℕ := {3, 4, 5, 6, 7, 8, 9, 10}

/-- Definitional unfolding of `figLBMultiset`. -/
lemma figLBMultiset_def : figLBMultiset = {3, 4, 5, 6, 7, 8, 9, 10} := by rfl

theorem prescribedSumsMultiset_figLB :
    prescribedSumsMultiset 3 figLBWeights = figLBMultiset := by
  decide

/-- Figure 2 (`\label{FigLB}`): `LowerBoundSharpPoset 3 ![1, 2, 4]` has cardinality `13`. -/
theorem card_lowerBoundSharpPoset_figLB :
    Fintype.card (LowerBoundSharpPoset 3 figLBWeights) = 13 := by
  rw [card_lowerBoundSharpPoset]
  decide

/-- Figure 2 (`\label{FigLB}`): `LowerBoundSharpPoset 3 ![1, 2, 4]` has maximal chain
cardinalities `{3, 4, 5, 6, 7, 8, 9, 10}`. -/
theorem maxChainCardMultiset_lowerBoundSharpPoset_figLB :
    maxChainCardMultiset (LowerBoundSharpPoset 3 figLBWeights) = figLBMultiset := by
  rw [maxChainCardMultiset_lowerBoundSharpPoset, prescribedSumsMultiset_figLB]

/-- Figure 2 (`\label{FigLB}`): `LowerBoundSharpPoset 3 ![1, 2, 4]` is a minimal-cardinality
poset for `{3, 4, 5, 6, 7, 8, 9, 10}`. -/
theorem isMinCardPosetFor_lowerBoundSharpPoset_figLB :
    IsMinCardPosetFor (LowerBoundSharpPoset 3 figLBWeights) figLBMultiset := by
  rw [← prescribedSumsMultiset_figLB]
  exact isMinCardPosetFor_lowerBoundSharpPoset 3 figLBWeights

end LowerBound

end Papers.arxiv_2305_17541
