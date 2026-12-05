module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Gawas, Antoine Legrain,
   Louis-Martin Rousseau, "Notification Timing for On-Demand Personnel Scheduling",
   arXiv:2312.06139, https://arxiv.org/abs/2312.06139. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06139.CompactNTP
public import PaperLib.Computability.Complexity.SubsetSum

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Unconditional $\mathrm{NP}$-Completeness of Compact Block-Encoded Notification Timing

This module completes the binary complexity classification of the offline Notification Timing
Problem (`NTP`) over `Computability.encodeBinaryNatList`: flat list serialization of compact
`(count, delay)` instances (`CompactNTPInstance.toNatList`), the compact block-encoded decision
language (`compactNTPDecisionLanguage`), polynomial-time many-one reduction from explicit `NTP`
(`explicitToCompactNTPList`), unconditional `InNP` membership via block-uniform schedule witnesses
(`compactNTPDecisionLanguage_inNP`), polynomial-time Karp reduction from positive binary Subset-Sum
(`subsetSumToCompactNTPList`), unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness
(`compactNTPDecisionLanguage_isNPComplete`), the Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse
criterion (`compactNTPDecisionLanguage_inP_iff_inP_eq_inNP`), and concrete positive and negative
benchmark witnesses, from Gawas, Legrain, and Rousseau, *Notification Timing for On-Demand
Personnel Scheduling* (arXiv:2312.06139), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.CompactNTPInstance.toNatList`,
  `CompactNTPInstance.toNatList_injective`, `CompactNTPInstance.blocks_of_toNatList`,
  `exists_compactNTPInstance_toNatList_iff`: flat `List ℕ` encoding
  `H :: Bstar :: blocks.flatMap (fun blk ↦ [blk.1, blk.2])` and exact syntactic characterization.
* `Papers.arxiv_2312_06139.compactNTPDecisionLanguage`,
  `mem_compactNTPDecisionLanguage_iff`, `toNatList_mem_compactNTPDecisionLanguage_iff`: compact
  binary-encoded `NTP` decision language.
* `Papers.arxiv_2312_06139.explicitToCompactNTPList`,
  `computableInPolyTime_explicitToCompactNTPList`,
  `polyTimeManyOneReducible_ntpDecision_compactNTP`: polynomial-time Karp embedding from
  `ntpDecisionLanguage` into `compactNTPDecisionLanguage`.
* `Papers.arxiv_2312_06139.compactNTPDecisionLanguage_inNP`: unconditional `InNP` membership
  using block-uniform notification schedule witnesses.
* `Papers.arxiv_2312_06139.subsetSumToCompactNTPList`,
  `computableInPolyTime_subsetSumToCompactNTPList`,
  `polyTimeManyOneReducible_posSubsetSum_compactNTP`: polynomial-time Karp reduction from
  `Computability.posSubsetSumLanguage` to `compactNTPDecisionLanguage`.
* `Papers.arxiv_2312_06139.compactNTPDecisionLanguage_isNPHard`,
  `compactNTPDecisionLanguage_isNPComplete`, `compactNTPDecisionLanguage_inP_iff_inP_eq_inNP`:
  unconditional $\mathrm{NP}$-completeness and Cook–Karp collapse equivalence.
* `Papers.arxiv_2312_06139.example1_mem_ntpDecisionLanguage`,
  `example1_zero_notMem_ntpDecisionLanguage`, `example2_mem_compactNTPDecisionLanguage`,
  `infeasible_notMem_compactNTPDecisionLanguage`: concrete positive and negative benchmark
  witnesses in both decision languages.

## Source correspondence

* Decision versions of `NTP` and `Subset-Sum`: `pdes.tex`, Section 2.6.
* $\mathrm{NP}$-completeness of `NTP(I)`: `pdes.tex`, Section 2.8 and
  `appendix.tex`, Proof of Theorem 3.

## Formalization Notes

* In `pdes.tex` Section 2.6 and Section 2.8, representing the
  reduced instance as an explicit per-employee delay list `[r_1, ..., r_M]` incurs exponential
  blowup in binary Subset-Sum input size (`explicit_reduction_blowup_superpolynomial` in
  `CompactNTP.lean`). Encoding identical consecutive delays as `(count, delay)` blocks in
  `compactNTPDecisionLanguage` makes the Subset-Sum reduction genuinely polynomial-time
  (`polyTimeManyOneReducible_posSubsetSum_compactNTP`) while preserving `InNP` membership
  (`compactNTPDecisionLanguage_inNP`), establishing unconditional $\mathrm{NP}$-completeness
  (`compactNTPDecisionLanguage_isNPComplete`).
-/

public section

namespace Papers.arxiv_2312_06139

open Computability

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pconsBin {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_cons_binNatList

end PolyTimeHelpers

/-! ### 1. Flat List Serialization of `CompactNTPInstance` and Compact Decision Language -/

/-- Serialize a `CompactNTPInstance` as `H :: Bstar :: [c_0, d_0, c_1, d_1, ...]`. -/
def CompactNTPInstance.toNatList (C : CompactNTPInstance) : List ℕ :=
  C.H :: C.Bstar :: C.blocks.flatMap (fun blk ↦ [blk.1, blk.2])

/-- Definitional expansion of `CompactNTPInstance.toNatList`. -/
theorem CompactNTPInstance.toNatList_def (C : CompactNTPInstance) :
    C.toNatList = C.H :: C.Bstar :: C.blocks.flatMap (fun blk ↦ [blk.1, blk.2]) := by rfl

private lemma length_flatMap_pair (bs : List (ℕ × ℕ)) :
    (bs.flatMap fun blk ↦ [blk.1, blk.2]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

private lemma getD_flatMap_pair_even (bs : List (ℕ × ℕ)) :
    ∀ {k : ℕ} (hk : k < bs.length),
      (bs.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k) 0 = bs[k].1 := by
  induction bs with
  | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < bs.length := by simpa using hk
      rw [show 2 * (k + 1) = (2 * k) + 2 by omega]
      simpa using ih hk'

private lemma getD_flatMap_pair_odd (bs : List (ℕ × ℕ)) :
    ∀ {k : ℕ} (hk : k < bs.length),
      (bs.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k + 1) 0 = bs[k].2 := by
  induction bs with
  | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < bs.length := by simpa using hk
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      simpa using ih hk'

private lemma reconstruct_blocks_flatMap_pair (bs : List (ℕ × ℕ)) :
    (List.range bs.length).map
      (fun k ↦
        ((bs.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k) 0,
          (bs.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k + 1) 0)) = bs := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_flatMap_pair_even bs h2, getD_flatMap_pair_odd bs h2, Prod.mk.eta]

private lemma flatMap_pair_reconstruct :
    ∀ (rest : List ℕ), rest.length % 2 = 0 →
      ((List.range (rest.length / 2)).map
        fun k ↦ (rest.getD (2 * k) 0, rest.getD (2 * k + 1) 0)).flatMap
          (fun blk ↦ [blk.1, blk.2]) = rest
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest : rest.length % 2 = 0 := by
      simp only [List.length_cons] at h; omega
    have hdiv : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [hdiv, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
    have hd0 : (a :: b :: rest).getD (2 * 0) 0 = a := rfl
    have hd1 : (a :: b :: rest).getD (2 * 0 + 1) 0 = b := rfl
    rw [hd0, hd1, List.cons_append, List.cons_append, List.nil_append, List.map_map]
    congr 2
    have hshift :
        (List.map
          ((fun k ↦ ((a :: b :: rest).getD (2 * k) 0, (a :: b :: rest).getD (2 * k + 1) 0)) ∘
            Nat.succ)
          (List.range (rest.length / 2))) =
        (List.range (rest.length / 2)).map
          fun k ↦ (rest.getD (2 * k) 0, rest.getD (2 * k + 1) 0) := by
      refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
      rw [show 2 * (k + 1) = (2 * k) + 2 by omega,
        show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega]
      simp
    rw [hshift]
    exact flatMap_pair_reconstruct rest hrest

/-- Explicit block-list recovery from `C.toNatList`. -/
theorem CompactNTPInstance.blocks_of_toNatList (C : CompactNTPInstance) :
    (List.range ((C.toNatList.length - 2) / 2)).map
      (fun k ↦ (C.toNatList.getD (2 + 2 * k) 0, C.toNatList.getD (3 + 2 * k) 0)) = C.blocks := by
  have hlen : (C.toNatList.length - 2) / 2 = C.blocks.length := by
    rw [C.toNatList_def]
    simp only [List.length_cons, length_flatMap_pair]
    omega
  rw [hlen]
  conv_rhs => rw [← reconstruct_blocks_flatMap_pair C.blocks]
  refine List.map_congr_left fun k _ ↦ ?_
  rw [C.toNatList_def]
  rw [show 2 + 2 * k = (2 * k) + 2 by omega, show 3 + 2 * k = (2 * k + 1) + 2 by omega]
  simp

/-- `CompactNTPInstance.toNatList` is injective. -/
theorem CompactNTPInstance.toNatList_injective :
    Function.Injective CompactNTPInstance.toNatList := by
  intro C₁ C₂ heq
  have hH : C₁.H = C₂.H := by
    have := congrArg (fun xs ↦ xs.headD 0) heq
    simpa [CompactNTPInstance.toNatList_def] using this
  have hB : C₁.Bstar = C₂.Bstar := by
    have := congrArg (fun xs ↦ xs.tail.headD 0) heq
    simpa [CompactNTPInstance.toNatList_def] using this
  have hblks : C₁.blocks = C₂.blocks := by
    rw [← C₁.blocks_of_toNatList, ← C₂.blocks_of_toNatList, heq]
  exact CompactNTPInstance.ext hH hB hblks

/-- Syntactic list characterization of valid serialized `CompactNTPInstance` encodings: `xs` is of
the form `C.toNatList` if and only if `4 ≤ xs.length`, `(xs.length - 2) % 2 = 0`, and every block
parameter in `xs.drop 2` is at least `1`. -/
theorem exists_compactNTPInstance_toNatList_iff (xs : List ℕ) :
    (∃ C : CompactNTPInstance, xs = C.toNatList) ↔
      4 ≤ xs.length ∧ (xs.length - 2) % 2 = 0 ∧ ∀ m ∈ xs.drop 2, 1 ≤ m := by
  constructor
  · rintro ⟨C, rfl⟩
    rw [C.toNatList_def]
    have hlen := length_flatMap_pair C.blocks
    have hne := C.blocks_nonempty
    refine ⟨by simp only [List.length_cons, hlen]; omega, by simp [hlen], ?_⟩
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_flatMap]
    rintro m ⟨blk, hblk, hm⟩
    have hpos := C.blocks_pos blk hblk
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact hpos.1
    · exact hpos.2
    · cases hm
  · rintro ⟨hlen4, heven, hpos⟩
    rcases xs with _ | ⟨H, _ | ⟨Bstar, rest⟩⟩
    · simp at hlen4
    · simp at hlen4
    · simp only [List.length_cons, List.drop_succ_cons, List.drop_zero] at hlen4 heven hpos
      let blks : List (ℕ × ℕ) :=
        (List.range (rest.length / 2)).map fun k ↦ (rest.getD (2 * k) 0, rest.getD (2 * k + 1) 0)
      have hblks_ne : 1 ≤ blks.length := by
        simp only [blks, List.length_map, List.length_range]; omega
      have hblks_pos : ∀ blk ∈ blks, 1 ≤ blk.1 ∧ 1 ≤ blk.2 := by
        intro blk hblk
        simp only [blks, List.mem_map, List.mem_range] at hblk
        rcases hblk with ⟨k, hk, rfl⟩
        have h1 : 2 * k < rest.length := by omega
        have h2 : 2 * k + 1 < rest.length := by omega
        have hm1 : rest.getD (2 * k) 0 ∈ rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
          exact List.getElem_mem h1
        have hm2 : rest.getD (2 * k + 1) 0 ∈ rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
          exact List.getElem_mem h2
        exact ⟨hpos _ hm1, hpos _ hm2⟩
      refine ⟨⟨H, Bstar, blks, hblks_ne, hblks_pos⟩, ?_⟩
      rw [CompactNTPInstance.toNatList_def]
      simp only [List.cons.injEq, true_and]
      exact (flatMap_pair_reconstruct rest heven).symm

/-- Binary-encoded decision language of compact block-encoded `NTP` instances: `xs = C.toNatList`
for a `CompactNTPInstance` `C` whose underlying `NTPInstance` admits a feasible schedule with at
most `C.Bstar` potential bumps. -/
def compactNTPDecisionLanguage : Set (List ℕ) :=
  {xs : List ℕ | ∃ C : CompactNTPInstance, xs = C.toNatList ∧
    ∃ s : Fin C.toNTPInstance.M → ℕ,
      IsFeasibleSchedule C.toNTPInstance s ∧
      totalPotentialBumps C.toNTPInstance s ≤ C.Bstar}

/-- Definitional expansion of `compactNTPDecisionLanguage`. -/
theorem compactNTPDecisionLanguage_def :
    compactNTPDecisionLanguage =
      {xs : List ℕ | ∃ C : CompactNTPInstance, xs = C.toNatList ∧
        ∃ s : Fin C.toNTPInstance.M → ℕ,
          IsFeasibleSchedule C.toNTPInstance s ∧
          totalPotentialBumps C.toNTPInstance s ≤ C.Bstar} := by rfl

/-- Membership characterization for `compactNTPDecisionLanguage`. -/
@[simp, grind =]
theorem mem_compactNTPDecisionLanguage_iff (xs : List ℕ) :
    xs ∈ compactNTPDecisionLanguage ↔
      ∃ C : CompactNTPInstance, xs = C.toNatList ∧
        ∃ s : Fin C.toNTPInstance.M → ℕ,
          IsFeasibleSchedule C.toNTPInstance s ∧
          totalPotentialBumps C.toNTPInstance s ≤ C.Bstar := by rfl

/-- Membership of `C.toNatList` in `compactNTPDecisionLanguage` via injectivity of `toNatList`. -/
theorem toNatList_mem_compactNTPDecisionLanguage_iff (C : CompactNTPInstance) :
    C.toNatList ∈ compactNTPDecisionLanguage ↔
      ∃ s : Fin C.toNTPInstance.M → ℕ,
        IsFeasibleSchedule C.toNTPInstance s ∧
        totalPotentialBumps C.toNTPInstance s ≤ C.Bstar := by
  rw [mem_compactNTPDecisionLanguage_iff]
  exact ⟨fun ⟨C', hEq, hs⟩ ↦ CompactNTPInstance.toNatList_injective hEq ▸ hs,
    fun hs ↦ ⟨C, rfl, hs⟩⟩

/-- Concrete infeasible instance `[1, 0, 1, 2]` (`H = 1`, `Bstar = 0`, `blocks = [(1, 2)]`) lies
outside `compactNTPDecisionLanguage`. -/
theorem infeasible_notMem_compactNTPDecisionLanguage :
    ([1, 0, 1, 2] : List ℕ) ∉ compactNTPDecisionLanguage := by
  let C₀ : CompactNTPInstance := ⟨1, 0, [(1, 2)], by decide, by decide⟩
  have hlist : ([1, 0, 1, 2] : List ℕ) = C₀.toNatList := by rw [C₀.toNatList_def]; rfl
  rw [hlist, toNatList_mem_compactNTPDecisionLanguage_iff,
    exists_isFeasibleSchedule_compactNTP_bumps_le_iff]
  rintro ⟨σ, hbf, -⟩
  obtain ⟨-, hhor⟩ := (C₀.blockFeasible_iff σ).mp hbf
  have h0 := (C₀.blockWithinHorizon_iff σ).mp hhor ⟨0, by decide⟩
  have hd0 : C₀.blocks[0].2 = 2 := rfl
  change σ ⟨0, _⟩ + C₀.blocks[0].2 ≤ 1 at h0
  omega

/-! ### 2. Polynomial-Time Reduction from Explicit `NTP` to Compact `NTP` -/

/-- Map an explicit `NTP` list `H :: Bstar :: rs` to its multiplicity-`1` compact encoding
`(CompactNTPInstance.ofExplicitNTP H Bstar rs _ _).toNatList` when well-formed, and to the fixed
no-instance `[1, 0, 1, 2]` otherwise. -/
def explicitToCompactNTPList (xs : List ℕ) : List ℕ :=
  if decide (3 ≤ xs.length) &&
      ((List.range xs.tail.tail.length).all fun j ↦ decide (1 ≤ xs.tail.tail.getD j 0)) then
    xs.headD 0 :: xs.tail.headD 0 ::
      (List.range xs.tail.tail.length).flatMap (fun j ↦ [1, xs.tail.tail.getD j 0])
  else [1, 0, 1, 2]

/-- Definitional expansion of `explicitToCompactNTPList`. -/
theorem explicitToCompactNTPList_def (xs : List ℕ) :
    explicitToCompactNTPList xs =
      if decide (3 ≤ xs.length) &&
          ((List.range xs.tail.tail.length).all fun j ↦ decide (1 ≤ xs.tail.tail.getD j 0)) then
        xs.headD 0 :: xs.tail.headD 0 ::
          (List.range xs.tail.tail.length).flatMap (fun j ↦ [1, xs.tail.tail.getD j 0])
      else [1, 0, 1, 2] := by rfl

/-- `explicitToCompactNTPList` is computable in polynomial time on `encodeBinaryNatList`. -/
theorem computableInPolyTime_explicitToCompactNTPList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList explicitToCompactNTPList := by
  have hH : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have ht1 : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hB : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.tail.headD 0) :=
    ht1.comp computableInPolyTime_headD_binNatList
  have hrs : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun xs ↦ xs.tail.tail) :=
    ht1.comp computableInPolyTime_tail_binNatList
  have hM : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.tail.length) :=
    hrs.comp computableInPolyTime_length_binNatList
  have hlen3 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (3 ≤ xs.length)) :=
    ((pconst 3).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ (List.range xs.tail.tail.length).all fun j ↦
        decide (1 ≤ xs.tail.tail.getD j 0)) :=
    hM.forall_lt (((pconst 1).prodMk
      (((pfst.comp hrs).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  let enc1 := encodeProdList encodeBinaryNatList unaryUnit
  have hrAt : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ q.1.tail.tail.getD q.2 0) :=
    ((pfst.comp hrs).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hpair : ComputableInPolyTime enc1 encodeBinaryNatList
      (fun q : List ℕ × ℕ ↦ [1, q.1.tail.tail.getD q.2 0]) :=
    pconsBin (pconst 1) (pconsBin hrAt (pconst []))
  have hblks : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun xs ↦ (List.range xs.tail.tail.length).flatMap fun j ↦ [1, xs.tail.tail.getD j 0]) :=
    computableInPolyTime_build_flatMap_binNatList hM hpair
  exact ComputableInPolyTime.ite (hlen3.and hallPos) (pconsBin hH (pconsBin hB hblks))
    (pconst [1, 0, 1, 2])

/-- Polynomial-time many-one reduction from `ntpDecisionLanguage` to
`compactNTPDecisionLanguage`. -/
theorem polyTimeManyOneReducible_ntpDecision_compactNTP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      ntpDecisionLanguage compactNTPDecisionLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨explicitToCompactNTPList, computableInPolyTime_explicitToCompactNTPList, fun xs ↦ ?_⟩
  rw [explicitToCompactNTPList_def]
  by_cases hcond : 3 ≤ xs.length ∧ ∀ r ∈ xs.tail.tail, 1 ≤ r
  · obtain ⟨hlen3, hpos⟩ := hcond
    rcases xs with _ | ⟨H, _ | ⟨Bstar, rs⟩⟩
    · simp at hlen3
    · simp at hlen3
    · simp only [List.length_cons, List.tail_cons] at hlen3 hpos
      have hlen1 : 1 ≤ rs.length := by omega
      have hcondT : (decide (3 ≤ (H :: Bstar :: rs).length) &&
          ((List.range (H :: Bstar :: rs).tail.tail.length).all fun j ↦
            decide (1 ≤ (H :: Bstar :: rs).tail.tail.getD j 0))) = true := by
        dsimp only [List.length_cons, List.tail_cons]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlen3, (forall_mem_one_le_iff_all_range rs).mp hpos⟩
      rw [hcondT]
      simp only [↓reduceIte, List.headD_cons, List.tail_cons]
      have hflat : (List.range rs.length).flatMap (fun j ↦ [1, rs.getD j 0]) =
          ((CompactNTPInstance.ofExplicitNTP H Bstar rs hlen1 hpos).blocks).flatMap
            (fun blk ↦ [blk.1, blk.2]) := by
        rw [CompactNTPInstance.ofExplicitNTP_blocks, List.flatMap_map]
        have hrs_eq : rs = (List.range rs.length).map (fun j ↦ rs.getD j 0) :=
          List.ext_getElem (by simp) fun j hj _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        conv_rhs => rw [hrs_eq]
        rw [List.flatMap_map]
      have htoList : H :: Bstar :: (List.range rs.length).flatMap (fun j ↦ [1, rs.getD j 0]) =
          (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen1 hpos).toNatList := by
        rw [CompactNTPInstance.toNatList_def, CompactNTPInstance.ofExplicitNTP_H,
          CompactNTPInstance.ofExplicitNTP_Bstar, hflat]
      rw [htoList, toNatList_mem_compactNTPDecisionLanguage_iff,
        CompactNTPInstance.ofExplicitNTP_Bstar, mem_ntpDecisionLanguage_iff]
      let C₀ := CompactNTPInstance.ofExplicitNTP H Bstar rs hlen1 hpos
      have hI : C₀.toNTPInstance = listToNTPInstance H rs :=
        CompactNTPInstance.toNTPInstance_ofExplicitNTP H Bstar rs hlen1 hpos
      have heqv : (∃ s : Fin C₀.toNTPInstance.M → ℕ,
            IsFeasibleSchedule C₀.toNTPInstance s ∧
            totalPotentialBumps C₀.toNTPInstance s ≤ Bstar) ↔
          (∃ s : Fin rs.length → ℕ,
            IsFeasibleSchedule (listToNTPInstance H rs) s ∧
            totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar) :=
        Eq.to_iff (congrArg
          (fun I : NTPInstance ↦ ∃ s : Fin I.M → ℕ,
            IsFeasibleSchedule I s ∧ totalPotentialBumps I s ≤ Bstar) hI)
      rw [heqv]
      refine ⟨fun ⟨H', B', rs', heq, _, _, hs⟩ ↦ ?_, fun hs ↦ ⟨H, Bstar, rs, rfl, hlen1, hpos, hs⟩⟩
      injection heq with h1 heq2
      injection heq2 with h2 h3
      subst h1 h2 h3
      exact hs
  · have hcondF : (decide (3 ≤ xs.length) &&
        ((List.range xs.tail.tail.length).all fun j ↦
          decide (1 ≤ xs.tail.tail.getD j 0))) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← forall_mem_one_le_iff_all_range] at ht
      exact hcond ht
    rw [hcondF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ (infeasible_notMem_compactNTPDecisionLanguage hmem).elim⟩
    rw [mem_ntpDecisionLanguage_iff] at hmem
    rcases hmem with ⟨H, Bstar, rs, rfl, hlen1, hpos, -⟩
    exact (hcond ⟨by simp; omega, by simpa using hpos⟩).elim

/-! ### 3. Unconditional `InNP` Membership of `compactNTPDecisionLanguage` -/

private lemma blockPotentialBumps_eq_sum_range (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    C.blockPotentialBumps σ =
      ∑ k₁ ∈ Finset.range C.blocks.length, ∑ k₂ ∈ Finset.range C.blocks.length,
        if k₁ < k₂ ∧
            (List.ofFn σ).getD k₂ 0 +
                (C.blocks.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k₂ + 1) 0 <
              (List.ofFn σ).getD k₁ 0 +
                (C.blocks.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k₁ + 1) 0 then
          (C.blocks.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k₁) 0 *
            (C.blocks.flatMap fun blk ↦ [blk.1, blk.2]).getD (2 * k₂) 0
        else 0 := by
  rw [C.blockPotentialBumps_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [getD_flatMap_pair_even C.blocks k₁.isLt, getD_flatMap_pair_even C.blocks k₂.isLt,
    getD_flatMap_pair_odd C.blocks k₁.isLt, getD_flatMap_pair_odd C.blocks k₂.isLt]
  simp [List.getD_eq_getElem?_getD]

/-- Unconditional `InNP encodeBinaryNatList` membership of `compactNTPDecisionLanguage`, verifying
block-uniform schedules `σ : Fin C.blocks.length → ℕ` in polynomial time via
`exists_isFeasibleSchedule_compactNTP_bumps_le_iff`. -/
theorem compactNTPDecisionLanguage_inNP :
    InNP encodeBinaryNatList compactNTPDecisionLanguage := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  have hxs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hH : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ p.1.headD 0) :=
    hxs.comp computableInPolyTime_headD_binNatList
  have ht1 : ComputableInPolyTime enc encodeBinaryNatList (fun p ↦ p.1.tail) :=
    hxs.comp computableInPolyTime_tail_binNatList
  have hB : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ p.1.tail.headD 0) :=
    ht1.comp computableInPolyTime_headD_binNatList
  have hrest : ComputableInPolyTime enc encodeBinaryNatList (fun p ↦ p.1.tail.tail) :=
    ht1.comp computableInPolyTime_tail_binNatList
  have hL : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.tail.tail.length) :=
    hrest.comp computableInPolyTime_length_binNatList
  have hK : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.tail.tail.length / 2) :=
    (hL.prodMk (pconst 2)).comp computableInPolyTime_div_unary
  have hs : ComputableInPolyTime enc encodeBinaryNatList (fun p ↦ decodeBinaryNatList p.2) :=
    hw.comp computableInPolyTime_decodeBinaryNatList
  have hlen2 : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (2 ≤ p.1.tail.tail.length)) :=
    ((pconst 2).prodMk hL).comp computableInPolyTime_le_unary
  have heven : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (p.1.tail.tail.length % 2 = 0)) :=
    (((hL.prodMk (pconst 2)).comp computableInPolyTime_mod_unary).prodMk (pconst 0)).comp
      computableInPolyTime_eq_unary
  have hallPos : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.tail.tail.length).all fun j ↦
        decide (1 ≤ p.1.tail.tail.getD j 0)) :=
    hL.forall_lt (((pconst 1).prodMk
      (((pfst.comp hrest).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hsLen : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide ((decodeBinaryNatList p.2).length = p.1.tail.tail.length / 2)) :=
    ((hs.comp computableInPolyTime_length_binNatList).prodMk hK).comp computableInPolyTime_eq_unary
  let enc1 := encodeProdList enc unaryUnit
  have hsAt1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ (decodeBinaryNatList q.1.2).getD q.2 0) :=
    ((pfst.comp hs).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hsNext1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ (decodeBinaryNatList q.1.2).getD (q.2 + 1) 0) :=
    ((pfst.comp hs).prodMk (psnd.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_getD_binNatList
  have h2k : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List ℕ × List Bool) × ℕ ↦ 2 * q.2) :=
    ((pconst 2).prodMk psnd).comp computableInPolyTime_mul_unary
  have hcAt1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.tail.tail.getD (2 * q.2) 0) :=
    ((pfst.comp hrest).prodMk h2k).comp computableInPolyTime_getD_binNatList
  have hdAt1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.tail.tail.getD (2 * q.2 + 1) 0) :=
    ((pfst.comp hrest).prodMk (h2k.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_getD_binNatList
  have hKsub1 : ComputableInPolyTime enc unaryUnit
      (fun p ↦ p.1.tail.tail.length / 2 - 1) :=
    (hK.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
  have hsen : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (p.1.tail.tail.length / 2 - 1)).all fun k ↦
        decide ((decodeBinaryNatList p.2).getD k 0 ≤
          (decodeBinaryNatList p.2).getD (k + 1) 0)) :=
    hKsub1.forall_lt ((hsAt1.prodMk hsNext1).comp computableInPolyTime_le_binNat)
  have hhor : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (p.1.tail.tail.length / 2)).all fun k ↦
        decide ((decodeBinaryNatList p.2).getD k 0 +
          p.1.tail.tail.getD (2 * k + 1) 0 ≤ p.1.headD 0)) :=
    hK.forall_lt ((((hsAt1.prodMk hdAt1).comp computableInPolyTime_add_binNat).prodMk
      (pfst.comp hH)).comp computableInPolyTime_le_binNat)
  let enc2 := encodeProdList enc1 unaryUnit
  have hk1_2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hk2_2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.2) := psnd
  have h2k2 : ComputableInPolyTime enc2 unaryUnit
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ 2 * r.2) :=
    ((pconst 2).prodMk hk2_2).comp computableInPolyTime_mul_unary
  have hs1_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ (decodeBinaryNatList r.1.1.2).getD r.1.2 0) :=
    pfst.comp hsAt1
  have hc1_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD (2 * r.1.2) 0) :=
    pfst.comp hcAt1
  have hd1_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD (2 * r.1.2 + 1) 0) :=
    pfst.comp hdAt1
  have hs2_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ (decodeBinaryNatList r.1.1.2).getD r.2 0) :=
    (((pfst.comp pfst).comp hs).prodMk hk2_2).comp computableInPolyTime_getD_binNatList
  have hc2_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD (2 * r.2) 0) :=
    (((pfst.comp pfst).comp hrest).prodMk h2k2).comp computableInPolyTime_getD_binNatList
  have hd2_2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD (2 * r.2 + 1) 0) :=
    (((pfst.comp pfst).comp hrest).prodMk (h2k2.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_getD_binNatList
  have hltk : ComputableInPolyTime enc2 encodeBool
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ decide (r.1.2 < r.2)) :=
    (hk1_2.prodMk hk2_2).comp computableInPolyTime_lt_unary
  have hrespLt : ComputableInPolyTime enc2 encodeBool
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦
        decide ((decodeBinaryNatList r.1.1.2).getD r.2 0 +
            r.1.1.1.tail.tail.getD (2 * r.2 + 1) 0 <
          (decodeBinaryNatList r.1.1.2).getD r.1.2 0 +
            r.1.1.1.tail.tail.getD (2 * r.1.2 + 1) 0)) :=
    (((hs2_2.prodMk hd2_2).comp computableInPolyTime_add_binNat).prodMk
      ((hs1_2.prodMk hd1_2).comp computableInPolyTime_add_binNat)).comp
      computableInPolyTime_lt_binNat
  have hterm2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦
        if decide (r.1.2 < r.2) &&
            decide ((decodeBinaryNatList r.1.1.2).getD r.2 0 +
                r.1.1.1.tail.tail.getD (2 * r.2 + 1) 0 <
              (decodeBinaryNatList r.1.1.2).getD r.1.2 0 +
                r.1.1.1.tail.tail.getD (2 * r.1.2 + 1) 0) then
          r.1.1.1.tail.tail.getD (2 * r.1.2) 0 * r.1.1.1.tail.tail.getD (2 * r.2) 0
        else 0) :=
    ComputableInPolyTime.ite (hltk.and hrespLt)
      ((hc1_2.prodMk hc2_2).comp computableInPolyTime_mul_binNat) (pconst 0)
  have hinnerSum : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦
        ∑ k₂ ∈ Finset.range (q.1.1.tail.tail.length / 2),
          if decide (q.2 < k₂) &&
              decide ((decodeBinaryNatList q.1.2).getD k₂ 0 +
                  q.1.1.tail.tail.getD (2 * k₂ + 1) 0 <
                (decodeBinaryNatList q.1.2).getD q.2 0 +
                  q.1.1.tail.tail.getD (2 * q.2 + 1) 0) then
            q.1.1.tail.tail.getD (2 * q.2) 0 * q.1.1.tail.tail.getD (2 * k₂) 0
          else 0) :=
    computableInPolyTime_sum_range_binNat (pfst.comp hK) hterm2
  have htotSum : ComputableInPolyTime enc encodeBinaryNat
      (fun p : List ℕ × List Bool ↦
        ∑ k₁ ∈ Finset.range (p.1.tail.tail.length / 2),
          ∑ k₂ ∈ Finset.range (p.1.tail.tail.length / 2),
            if decide (k₁ < k₂) &&
                decide ((decodeBinaryNatList p.2).getD k₂ 0 +
                    p.1.tail.tail.getD (2 * k₂ + 1) 0 <
                  (decodeBinaryNatList p.2).getD k₁ 0 +
                    p.1.tail.tail.getD (2 * k₁ + 1) 0) then
              p.1.tail.tail.getD (2 * k₁) 0 * p.1.tail.tail.getD (2 * k₂) 0
            else 0) :=
    computableInPolyTime_sum_range_binNat hK hinnerSum
  have hbumpsLe : ComputableInPolyTime enc encodeBool
      (fun p : List ℕ × List Bool ↦
        decide ((∑ k₁ ∈ Finset.range (p.1.tail.tail.length / 2),
          ∑ k₂ ∈ Finset.range (p.1.tail.tail.length / 2),
            if decide (k₁ < k₂) &&
                decide ((decodeBinaryNatList p.2).getD k₂ 0 +
                    p.1.tail.tail.getD (2 * k₂ + 1) 0 <
                  (decodeBinaryNatList p.2).getD k₁ 0 +
                    p.1.tail.tail.getD (2 * k₁ + 1) 0) then
              p.1.tail.tail.getD (2 * k₁) 0 * p.1.tail.tail.getD (2 * k₂) 0
            else 0) ≤ p.1.tail.headD 0)) :=
    (htotSum.prodMk hB).comp computableInPolyTime_le_binNat
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X, _,
    (((((hlen2.and heven).and hallPos).and hsLen).and hsen).and hhor).and hbumpsLe, fun xs ↦ ?_⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hV⟩ ↦ ?_⟩
  · rcases hmem with ⟨C, rfl, hex⟩
    obtain ⟨σ, hbf, hbumps⟩ :=
      (exists_isFeasibleSchedule_compactNTP_bumps_le_iff C C.Bstar).mp hex
    obtain ⟨hsen_σ, hhor_σ⟩ := (C.blockFeasible_iff σ).mp hbf
    let ss : List ℕ := List.ofFn σ
    let w : List Bool := encodeBinaryNatList ss
    have hss_le : ∀ x ∈ ss, x ≤ C.H := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      have hk := (C.blockWithinHorizon_iff σ).mp hhor_σ k
      omega
    let rest := C.blocks.flatMap fun blk ↦ [blk.1, blk.2]
    have hrest_len : rest.length = 2 * C.blocks.length := length_flatMap_pair C.blocks
    have hw_len : w.length ≤
        (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval
          (encodeBinaryNatList C.toNatList).length := by
      let n := (encodeBinaryNatList C.toNatList).length
      have hH_le_n : (encodeBinaryNat C.H).length ≤ n := by
        have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
          intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
        change (encodeBinaryNat C.H).length ≤ (encodeBinaryNatList C.toNatList).length
        rw [C.toNatList_def, encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
        simp; omega
      have hK_le_n : ss.length ≤ n := by
        have hlow := length_le_length_encodeBinaryNatList C.toNatList
        have hlen_c : C.toNatList.length = 2 * C.blocks.length + 2 := by
          rw [C.toNatList_def, List.length_cons, List.length_cons, length_flatMap_pair]
        change (List.ofFn σ).length ≤ n
        simp only [List.length_ofFn]
        omega
      have h1 := (length_encodeBinaryNatList_le_of_forall_le ss C.H hss_le).trans
        (Nat.mul_le_mul_right _ hK_le_n)
      change w.length ≤ (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      nlinarith
    have hs_dec : decodeBinaryNatList w = ss := decodeBinaryNatList_encodeBinaryNatList ss
    have hpos_rest : ∀ m ∈ rest, 1 ≤ m :=
      ((exists_compactNTPInstance_toNatList_iff C.toNatList).mp ⟨C, rfl⟩).2.2
    have hsen_check : ((List.range (C.blocks.length - 1)).all fun k ↦
        decide (ss.getD k 0 ≤ ss.getD (k + 1) 0)) = true := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro k hk
      simp only [ss, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show k < C.blocks.length by omega, show k + 1 < C.blocks.length by omega,
        ↓reduceDIte, Option.getD_some]
      exact (C.blockRespectsSeniority_iff σ).mp hsen_σ (Fin.le_def.mpr (Nat.le_succ k))
    have hhor_check : ((List.range C.blocks.length).all fun k ↦
        decide (ss.getD k 0 + rest.getD (2 * k + 1) 0 ≤ C.H)) = true := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro k hk
      have hhk := (C.blockWithinHorizon_iff σ).mp hhor_σ ⟨k, hk⟩
      have hd := getD_flatMap_pair_odd C.blocks hk
      have hsk : ss.getD k 0 = σ ⟨k, hk⟩ := by
        simp [ss, List.getD_eq_getElem?_getD, hk]
      dsimp only [rest]
      rwa [hsk, hd]
    have hsum_eq : (∑ k₁ ∈ Finset.range C.blocks.length, ∑ k₂ ∈ Finset.range C.blocks.length,
        if k₁ < k₂ ∧
            ss.getD k₂ 0 + rest.getD (2 * k₂ + 1) 0 <
              ss.getD k₁ 0 + rest.getD (2 * k₁ + 1) 0 then
          rest.getD (2 * k₁) 0 * rest.getD (2 * k₂) 0
        else 0) = C.blockPotentialBumps σ :=
      (blockPotentialBumps_eq_sum_range C σ).symm
    refine ⟨w, hw_len, ?_⟩
    rw [C.toNatList_def]
    dsimp only [List.headD_cons, List.tail_cons]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hs_dec]
    have hdiv : rest.length / 2 = C.blocks.length := by rw [hrest_len]; omega
    have hne := C.blocks_nonempty
    refine ⟨⟨⟨⟨⟨⟨decide_eq_true (by rw [length_flatMap_pair]; omega),
      decide_eq_true (by rw [length_flatMap_pair]; omega)⟩,
      (forall_mem_one_le_iff_all_range rest).mp hpos_rest⟩,
      by rw [hdiv]; simp [ss]⟩, ?_⟩, ?_⟩, ?_⟩
    · rwa [hdiv]
    · rwa [hdiv]
    · rw [hdiv, hsum_eq]; exact hbumps
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨⟨⟨hlen2', heven'⟩, hallPos'⟩, hsLen'⟩, hsen'⟩, hhor'⟩, hbumps'⟩ := hV
    rcases xs with _ | ⟨H, _ | ⟨Bstar, rest⟩⟩
    · simp at hlen2'
    · simp at hlen2'
    · simp only [List.headD_cons, List.tail_cons]
        at hlen2' heven' hallPos' hsLen' hsen' hhor' hbumps'
      have hexC : ∃ C : CompactNTPInstance, H :: Bstar :: rest = C.toNatList := by
        rw [exists_compactNTPInstance_toNatList_iff]
        exact ⟨by simp; omega, by simpa using heven',
          (forall_mem_one_le_iff_all_range rest).mpr hallPos'⟩
      rcases hexC with ⟨C, hC⟩
      have hH_eq : C.H = H := by
        have := congrArg (fun xs ↦ xs.headD 0) hC
        simpa [CompactNTPInstance.toNatList_def] using this.symm
      have hB_eq : C.Bstar = Bstar := by
        have := congrArg (fun xs ↦ xs.tail.headD 0) hC
        simpa [CompactNTPInstance.toNatList_def] using this.symm
      have hrest_eq : C.blocks.flatMap (fun blk ↦ [blk.1, blk.2]) = rest := by
        have := congrArg (fun xs ↦ xs.tail.tail) hC
        simpa [CompactNTPInstance.toNatList_def] using this.symm
      have hK_eq : rest.length / 2 = C.blocks.length := by
        rw [← hrest_eq, length_flatMap_pair]; omega
      let ss := decodeBinaryNatList w
      have hss_len : ss.length = C.blocks.length := hsLen'.trans hK_eq
      let σ : Fin C.blocks.length → ℕ := fun k ↦ ss[k.1]'(by omega)
      have hσ_get : ∀ k : Fin C.blocks.length, ss.getD k.1 0 = σ k := fun k ↦ by
        simp [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k.1 < ss.length)]
      have hsen_σ : C.BlockRespectsSeniority σ := by
        rw [C.blockRespectsSeniority_iff]
        have hstep : ∀ k (hk : k + 1 < C.blocks.length),
            σ ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ σ ⟨k + 1, hk⟩ := fun k hk ↦ by
          have hall :=
            decide_eq_true_eq.mp (List.all_eq_true.mp hsen' k (List.mem_range.mpr (by omega)))
          rwa [hσ_get ⟨k, Nat.lt_of_succ_lt hk⟩, hσ_get ⟨k + 1, hk⟩] at hall
        intro k₁ k₂ hk
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hk)
        have haux : ∀ m (hm : k₁.1 + m < C.blocks.length), σ k₁ ≤ σ ⟨k₁.1 + m, hm⟩ := fun m ↦ by
          induction m with
          | zero => intro _; exact le_of_eq (congrArg σ (Fin.ext (Nat.add_zero k₁.1).symm))
          | succ m ihm => intro hm; exact (ihm (by omega)).trans (hstep (k₁.1 + m) hm)
        have hk₂_eq : k₂ = ⟨k₁.1 + d, hd ▸ k₂.isLt⟩ := Fin.ext hd
        exact hk₂_eq ▸ haux d (hd ▸ k₂.isLt)
      have hhor_σ : C.BlockWithinHorizon σ := by
        rw [C.blockWithinHorizon_iff]
        intro k
        have hall := List.all_eq_true.mp hhor' k.1 (List.mem_range.mpr (by omega))
        have hk := decide_eq_true_eq.mp hall
        rw [← hrest_eq, getD_flatMap_pair_odd C.blocks k.isLt, hσ_get k, ← hH_eq] at hk
        exact hk
      have hbumps_σ : C.blockPotentialBumps σ ≤ C.Bstar := by
        rw [blockPotentialBumps_eq_sum_range, hB_eq]
        rw [hK_eq] at hbumps'
        refine le_trans (Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦ ?_) hbumps'
        have hk₁' := Finset.mem_range.mp hk₁
        have hk₂' := Finset.mem_range.mp hk₂
        have hs1 : (List.ofFn σ).getD k₁ 0 = ss.getD k₁ 0 := by
          rw [hσ_get ⟨k₁, hk₁'⟩]
          simp [List.getD_eq_getElem?_getD, hk₁']
        have hs2 : (List.ofFn σ).getD k₂ 0 = ss.getD k₂ 0 := by
          rw [hσ_get ⟨k₂, hk₂'⟩]
          simp [List.getD_eq_getElem?_getD, hk₂']
        rw [hrest_eq, hs1, hs2]; exact le_rfl
      exact ⟨C, hC, (exists_isFeasibleSchedule_compactNTP_bumps_le_iff C C.Bstar).mpr
        ⟨σ, (C.blockFeasible_iff σ).mpr ⟨hsen_σ, hhor_σ⟩, hbumps_σ⟩⟩

/-! ### 4. Polynomial-Time Reduction from Positive Subset-Sum and $\mathrm{NP}$-Completeness -/

/-- Polynomial-time Karp reduction from `Computability.posSubsetSumLanguage` to
`compactNTPDecisionLanguage`, mapping valid positive instances `W :: as` (`1 ≤ as.length`,
`∀ a ∈ as, 1 ≤ a`, `1 ≤ W ≤ as.sum`) to `(CompactNTPInstance.ofSubsetSum S).toNatList` and all
other inputs to `[1, 0, 1, 2]`. -/
def subsetSumToCompactNTPList (xs : List ℕ) : List ℕ :=
  if decide (2 ≤ xs.length) &&
      ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
      decide (1 ≤ xs.headD 0) &&
      decide (xs.headD 0 ≤ xs.tail.sum) then
    (2 * xs.tail.sum - xs.headD 0 + 1) :: xs.headD 0 ::
      (((List.range xs.tail.length).flatMap fun k ↦
        [1, (∑ j ∈ Finset.range (k + 1), xs.tail.getD j 0) + 1,
          xs.tail.getD k 0, (∑ j ∈ Finset.range k, xs.tail.getD j 0) + 1]) ++
        [1, xs.tail.sum + 1])
  else [1, 0, 1, 2]

/-- Definitional expansion of `subsetSumToCompactNTPList`. -/
theorem subsetSumToCompactNTPList_def (xs : List ℕ) :
    subsetSumToCompactNTPList xs =
      if decide (2 ≤ xs.length) &&
          ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
          decide (1 ≤ xs.headD 0) &&
          decide (xs.headD 0 ≤ xs.tail.sum) then
        (2 * xs.tail.sum - xs.headD 0 + 1) :: xs.headD 0 ::
          (((List.range xs.tail.length).flatMap fun k ↦
            [1, (∑ j ∈ Finset.range (k + 1), xs.tail.getD j 0) + 1,
              xs.tail.getD k 0, (∑ j ∈ Finset.range k, xs.tail.getD j 0) + 1]) ++
            [1, xs.tail.sum + 1])
      else [1, 0, 1, 2] := by rfl

/-- `subsetSumToCompactNTPList` is computable in polynomial time under `encodeBinaryNatList`. -/
theorem computableInPolyTime_subsetSumToCompactNTPList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList subsetSumToCompactNTPList := by
  have hW : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have has : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hN : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  have htot : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.tail.sum) :=
    has.comp computableInPolyTime_sum_binNatList
  have hlen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (2 ≤ xs.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ (List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) :=
    hN.forall_lt (((pconst 1).prodMk
      (((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hW1 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (1 ≤ xs.headD 0)) :=
    ((pconst 1).prodMk hW).comp computableInPolyTime_le_binNat
  have hWle : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (xs.headD 0 ≤ xs.tail.sum)) :=
    (hW.prodMk htot).comp computableInPolyTime_le_binNat
  have hH : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun xs ↦ 2 * xs.tail.sum - xs.headD 0 + 1) :=
    (((((pconst 2).prodMk htot).comp computableInPolyTime_mul_binNat).prodMk hW).comp
      computableInPolyTime_sub_binNat).prodMk (pconst 1) |>.comp computableInPolyTime_add_binNat
  let enc1 := encodeProdList encodeBinaryNatList unaryUnit
  have haAt : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ q.1.tail.getD q.2 0) :=
    ((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList
  let enc2 := encodeProdList enc1 unaryUnit
  have haAt2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : (List ℕ × ℕ) × ℕ ↦ r.1.1.tail.getD r.2 0) :=
    (((pfst.comp pfst).comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hpref : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ ∑ j ∈ Finset.range q.2, q.1.tail.getD j 0) :=
    computableInPolyTime_sum_range_binNat psnd haAt2
  have hprefSucc : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ ∑ j ∈ Finset.range (q.2 + 1), q.1.tail.getD j 0) :=
    (pfst.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp hpref
  have hpref1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ (∑ j ∈ Finset.range q.2, q.1.tail.getD j 0) + 1) :=
    (hpref.prodMk (pconst 1)).comp computableInPolyTime_add_binNat
  have hprefSucc1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ (∑ j ∈ Finset.range (q.2 + 1), q.1.tail.getD j 0) + 1) :=
    (hprefSucc.prodMk (pconst 1)).comp computableInPolyTime_add_binNat
  have hquad : ComputableInPolyTime enc1 encodeBinaryNatList
      (fun q : List ℕ × ℕ ↦
        [1, (∑ j ∈ Finset.range (q.2 + 1), q.1.tail.getD j 0) + 1,
          q.1.tail.getD q.2 0, (∑ j ∈ Finset.range q.2, q.1.tail.getD j 0) + 1]) :=
    pconsBin (pconst 1) (pconsBin hprefSucc1 (pconsBin haAt (pconsBin hpref1 (pconst []))))
  have hbody : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun xs ↦ (List.range xs.tail.length).flatMap fun k ↦
        [1, (∑ j ∈ Finset.range (k + 1), xs.tail.getD j 0) + 1,
          xs.tail.getD k 0, (∑ j ∈ Finset.range k, xs.tail.getD j 0) + 1]) :=
    computableInPolyTime_build_flatMap_binNatList hN hquad
  have hlast : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun xs ↦ [1, xs.tail.sum + 1]) :=
    pconsBin (pconst 1)
      (pconsBin ((htot.prodMk (pconst 1)).comp computableInPolyTime_add_binNat) (pconst []))
  have hfull : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun xs ↦ (2 * xs.tail.sum - xs.headD 0 + 1) :: xs.headD 0 ::
        (((List.range xs.tail.length).flatMap fun k ↦
          [1, (∑ j ∈ Finset.range (k + 1), xs.tail.getD j 0) + 1,
            xs.tail.getD k 0, (∑ j ∈ Finset.range k, xs.tail.getD j 0) + 1]) ++
          [1, xs.tail.sum + 1])) :=
    pconsBin hH (pconsBin hW ((hbody.prodMk hlast).comp computableInPolyTime_append_binNatList))
  exact ComputableInPolyTime.ite (((hlen2.and hallPos).and hW1).and hWle) hfull
    (pconst [1, 0, 1, 2])

private lemma list_sum_eq_fin_sum (as : List ℕ) :
    (∑ j : Fin as.length, as[j]) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    change (∑ j : Fin (as.length + 1), (a :: as)[j.1]) = (a :: as).sum
    rw [Fin.sum_univ_succ, List.sum_cons, ← ih]
    rfl

private lemma prefixSum_ofList_eq_sum_range (S : SubsetSumInstance) (as : List ℕ)
    (hN : S.N = as.length) (ha : ∀ j : Fin S.N, S.a j = as[j.1]'(hN ▸ j.isLt))
    {k : ℕ} (hk : k ≤ as.length) :
    S.prefixSum k = ∑ j ∈ Finset.range k, as.getD j 0 := by
  rw [S.prefixSum_def]
  refine Finset.sum_bij (fun (j : Fin S.N) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, hN ▸ lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    fun j _ ↦ ?_
  rw [ha j]
  have hj_lt : j.1 < as.length := hN ▸ j.isLt
  simp [List.getD_eq_getElem?_getD, hj_lt]

/-- Polynomial-time many-one reduction from `Computability.posSubsetSumLanguage` to
`compactNTPDecisionLanguage`. -/
theorem polyTimeManyOneReducible_posSubsetSum_compactNTP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinaryNatList
      posSubsetSumLanguage compactNTPDecisionLanguage := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨subsetSumToCompactNTPList, computableInPolyTime_subsetSumToCompactNTPList, fun xs ↦ ?_⟩
  rw [subsetSumToCompactNTPList_def]
  cases xs with
  | nil =>
    change [] ∈ posSubsetSumLanguage ↔ [1, 0, 1, 2] ∈ compactNTPDecisionLanguage
    exact ⟨fun ⟨_, _, h, _⟩ ↦ by simp at h,
      fun h ↦ (infeasible_notMem_compactNTPDecisionLanguage h).elim⟩
  | cons W as =>
    by_cases hhdr : 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ W ∧ W ≤ as.sum
    · obtain ⟨h1, h2, h3, h4⟩ := hhdr
      have htrue : (decide (2 ≤ (W :: as).length) &&
          ((List.range (W :: as).tail.length).all fun j ↦ decide (1 ≤ (W :: as).tail.getD j 0)) &&
          decide (1 ≤ (W :: as).headD 0) &&
          decide ((W :: as).headD 0 ≤ (W :: as).tail.sum)) = true := by
        simp only [Bool.and_eq_true, List.length_cons, List.tail_cons, List.headD_cons]
        exact ⟨⟨⟨decide_eq_true (by omega), (forall_mem_one_le_iff_all_range as).mp h2⟩,
          decide_eq_true h3⟩, decide_eq_true h4⟩
      rw [htrue]
      simp only [↓reduceIte, List.tail_cons, List.headD_cons]
      let S : SubsetSumInstance :=
        ⟨as.length, fun j ↦ as[j], W, fun j ↦ h2 as[j] (List.getElem_mem j.isLt), h3⟩
      have htot_eq : S.totalSum = as.sum := by
        rw [S.totalSum_def]; exact list_sum_eq_fin_sum as
      have htoList :
          (2 * as.sum - W + 1) :: W ::
            (((List.range as.length).flatMap fun k ↦
              [1, (∑ j ∈ Finset.range (k + 1), as.getD j 0) + 1,
                as.getD k 0, (∑ j ∈ Finset.range k, as.getD j 0) + 1]) ++
              [1, as.sum + 1]) =
          (CompactNTPInstance.ofSubsetSum S).toNatList := by
        rw [CompactNTPInstance.toNatList_def, CompactNTPInstance.ofSubsetSum_H,
          CompactNTPInstance.ofSubsetSum_Bstar, CompactNTPInstance.ofSubsetSum_blocks,
          List.flatMap_append, List.flatMap_assoc, htot_eq]
        have hfin : List.finRange S.N = (List.finRange as.length) := rfl
        rw [hfin]
        congr 3
        have hmap_fr : (List.finRange as.length).map Fin.val = List.range as.length :=
          List.ext_getElem (by simp) fun i _ _ ↦ by simp
        have hfr : (List.finRange as.length).flatMap
            (fun k ↦ [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)].flatMap
              fun blk ↦ [blk.1, blk.2]) =
            ((List.finRange as.length).map Fin.val).flatMap
              (fun k ↦ [1, (∑ j ∈ Finset.range (k + 1), as.getD j 0) + 1,
                as.getD k 0, (∑ j ∈ Finset.range k, as.getD j 0) + 1]) := by
          rw [List.flatMap_map]
          refine List.flatMap_congr fun k _ ↦ ?_
          have hk1 := prefixSum_ofList_eq_sum_range S as rfl (fun _ ↦ rfl)
            (Nat.succ_le_of_lt (show k.1 < as.length from k.isLt))
          have hk0 := prefixSum_ofList_eq_sum_range S as rfl (fun _ ↦ rfl) (le_of_lt k.isLt)
          have ha_eq : S.a k = as.getD k.1 0 := by
            simp [S, List.getD_eq_getElem?_getD]
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            hk1, hk0, ha_eq]
        rw [hmap_fr] at hfr
        exact hfr.symm
      rw [htoList, toNatList_mem_compactNTPDecisionLanguage_iff,
        exists_isFeasibleSchedule_ofSubsetSum_bumps_le_iff_hasSolution S (htot_eq.symm ▸ h4),
        S.hasSolution_iff, cons_mem_posSubsetSumLanguage_iff]
      exact ⟨fun ⟨_, _, _, _, hsol⟩ ↦ hsol, fun hsol ↦ ⟨h1, h2, h3, h4, hsol⟩⟩
    · have hfalse : (decide (2 ≤ (W :: as).length) &&
          ((List.range (W :: as).tail.length).all fun j ↦ decide (1 ≤ (W :: as).tail.getD j 0)) &&
          decide (1 ≤ (W :: as).headD 0) &&
          decide ((W :: as).headD 0 ≤ (W :: as).tail.sum)) = false := by
        rw [Bool.eq_false_iff]
        intro ht
        simp only [List.length_cons, List.tail_cons, List.headD_cons, Bool.and_eq_true] at ht
        have hlen := of_decide_eq_true ht.1.1.1
        exact hhdr ⟨by omega, (forall_mem_one_le_iff_all_range as).mpr ht.1.1.2,
          of_decide_eq_true ht.1.2, of_decide_eq_true ht.2⟩
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, cons_mem_posSubsetSumLanguage_iff]
      exact ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦ (hhdr ⟨h1, h2, h3, h4⟩).elim,
        fun h ↦ (infeasible_notMem_compactNTPDecisionLanguage h).elim⟩

/-- `compactNTPDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeBinaryNatList`. -/
theorem compactNTPDecisionLanguage_isNPHard :
    IsNPHard encodeBinaryNatList compactNTPDecisionLanguage :=
  posSubsetSumLanguage_isNPHard.of_manyOneReducible polyTimeManyOneReducible_posSubsetSum_compactNTP

/-- `compactNTPDecisionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeBinaryNatList`. -/
theorem compactNTPDecisionLanguage_isNPComplete :
    IsNPComplete encodeBinaryNatList compactNTPDecisionLanguage :=
  posSubsetSumLanguage_isNPComplete.of_manyOneReducible compactNTPDecisionLanguage_inNP
    polyTimeManyOneReducible_posSubsetSum_compactNTP

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for `compactNTPDecisionLanguage`:
deciding compact block-encoded `NTP` in polynomial time is equivalent to `P = NP` over
`encodeBinaryNatList`. -/
theorem compactNTPDecisionLanguage_inP_iff_inP_eq_inNP :
    InP encodeBinaryNatList compactNTPDecisionLanguage ↔
      {S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S} :=
  compactNTPDecisionLanguage_isNPComplete.inP_iff_eq

/-! ### 5. Concrete Positive and Negative Benchmark Witnesses -/

private lemma listToNTPInstance_example1 :
    listToNTPInstance 10 [4, 1, 5, 3, 2, 5] = example1Instance := by
  have h : ([4, 1, 5, 3, 2, 5] : List ℕ) = List.ofFn example1Instance.r := by decide
  rw [h]; exact listToNTPInstance_ofFn example1Instance

/-- Concrete positive benchmark witness in `ntpDecisionLanguage`: `example1Instance` (`H = 10`,
`r = [4, 1, 5, 3, 2, 5]`) achieves bump target `Bstar = 1` via `example1ScheduleB`. -/
theorem example1_mem_ntpDecisionLanguage :
    ([10, 1, 4, 1, 5, 3, 2, 5] : List ℕ) ∈ ntpDecisionLanguage := by
  rw [mem_ntpDecisionLanguage_iff]
  refine ⟨10, 1, [4, 1, 5, 3, 2, 5], rfl, by decide, by decide, ?_⟩
  have heq : (∃ s : Fin 6 → ℕ,
        IsFeasibleSchedule (listToNTPInstance 10 [4, 1, 5, 3, 2, 5]) s ∧
        totalPotentialBumps (listToNTPInstance 10 [4, 1, 5, 3, 2, 5]) s ≤ 1) ↔
      (∃ s : Fin example1Instance.M → ℕ,
        IsFeasibleSchedule example1Instance s ∧ totalPotentialBumps example1Instance s ≤ 1) :=
    Eq.to_iff (congrArg
      (fun I : NTPInstance ↦ ∃ s : Fin I.M → ℕ,
        IsFeasibleSchedule I s ∧ totalPotentialBumps I s ≤ 1) listToNTPInstance_example1)
  exact heq.mpr ⟨example1ScheduleB, isFeasibleSchedule_example1ScheduleB,
    le_of_eq totalPotentialBumps_example1ScheduleB⟩

/-- Concrete negative benchmark witness in `ntpDecisionLanguage`: `example1Instance` (`H = 10`,
`r = [4, 1, 5, 3, 2, 5]`) admits feasible schedules, yet no feasible schedule achieves `0`
potential bumps. -/
theorem example1_zero_notMem_ntpDecisionLanguage :
    ([10, 0, 4, 1, 5, 3, 2, 5] : List ℕ) ∉ ntpDecisionLanguage := by
  rw [mem_ntpDecisionLanguage_iff]
  rintro ⟨H, Bstar, rs, heq, _, _, hs⟩
  injection heq with hH heq2
  injection heq2 with hB hrs
  subst hH hB hrs
  have heqv : (∃ s : Fin 6 → ℕ,
        IsFeasibleSchedule (listToNTPInstance 10 [4, 1, 5, 3, 2, 5]) s ∧
        totalPotentialBumps (listToNTPInstance 10 [4, 1, 5, 3, 2, 5]) s ≤ 0) ↔
      (∃ s : Fin example1Instance.M → ℕ,
        IsFeasibleSchedule example1Instance s ∧ totalPotentialBumps example1Instance s ≤ 0) :=
    Eq.to_iff (congrArg
      (fun I : NTPInstance ↦ ∃ s : Fin I.M → ℕ,
        IsFeasibleSchedule I s ∧ totalPotentialBumps I s ≤ 0) listToNTPInstance_example1)
  obtain ⟨s, hfeas, hle0⟩ := heqv.mp hs
  exact not_exists_feasible_noBumpSchedule_example1Instance ⟨s, hfeas, Nat.eq_zero_of_le_zero hle0⟩

/-- Explicit serialized list of `CompactNTPInstance.ofSubsetSum example2SubsetSum` (`H = 20`,
`Bstar = 5`, `7` blocks representing `16` employees). -/
theorem example2_toNatList_eq :
    (CompactNTPInstance.ofSubsetSum example2SubsetSum).toNatList =
      [20, 5, 1, 2, 1, 1, 1, 6, 4, 2, 1, 13, 7, 6, 1, 13] := by
  rw [CompactNTPInstance.toNatList_def, CompactNTPInstance.ofSubsetSum_H,
    CompactNTPInstance.ofSubsetSum_Bstar, CompactNTPInstance.ofSubsetSum_blocks,
    totalSum_example2SubsetSum]
  have hp0 : example2SubsetSum.prefixSum 0 = 0 := example2SubsetSum.prefixSum_zero
  have hp1 : example2SubsetSum.prefixSum 1 = 1 := by
    rw [example2SubsetSum.prefixSum_succ (by decide : 0 < example2SubsetSum.N), hp0]; rfl
  have hp2 : example2SubsetSum.prefixSum 2 = 5 := by
    rw [example2SubsetSum.prefixSum_succ (by decide : 1 < example2SubsetSum.N), hp1]; rfl
  have hp3 : example2SubsetSum.prefixSum 3 = 12 := by
    rw [example2SubsetSum.prefixSum_succ (by decide : 2 < example2SubsetSum.N), hp2]; rfl
  have hfr : List.finRange example2SubsetSum.N = [0, 1, 2] := by decide
  rw [hfr]
  simp [hp0, hp1, hp2, hp3]

/-- Concrete positive benchmark witness in `compactNTPDecisionLanguage`: the compact Subset-Sum
reduction of `example2SubsetSum` (`a = ![1, 4, 7]`, `W = 5`) belongs to
`compactNTPDecisionLanguage`. -/
theorem example2_mem_compactNTPDecisionLanguage :
    (CompactNTPInstance.ofSubsetSum example2SubsetSum).toNatList ∈ compactNTPDecisionLanguage := by
  rw [toNatList_mem_compactNTPDecisionLanguage_iff,
    exists_isFeasibleSchedule_ofSubsetSum_bumps_le_iff_hasSolution example2SubsetSum
      (by rw [totalSum_example2SubsetSum]; decide),
    example2SubsetSum.hasSolution_iff]
  exact ⟨{0, 1}, by decide⟩

/-- Horizon-feasible negative benchmark witness in `compactNTPDecisionLanguage`: the compact
encoding of `example1Instance` with target `Bstar = 0` admits feasible schedules yet lies outside
`compactNTPDecisionLanguage`. -/
theorem example1_compact_zero_notMem_compactNTPDecisionLanguage :
    explicitToCompactNTPList [10, 0, 4, 1, 5, 3, 2, 5] ∉ compactNTPDecisionLanguage := by
  let C₁ : CompactNTPInstance :=
    CompactNTPInstance.ofExplicitNTP 10 0 [4, 1, 5, 3, 2, 5] (by decide) (by decide)
  have heq : explicitToCompactNTPList [10, 0, 4, 1, 5, 3, 2, 5] = C₁.toNatList := by
    rw [explicitToCompactNTPList_def, C₁.toNatList_def, CompactNTPInstance.ofExplicitNTP_H,
      CompactNTPInstance.ofExplicitNTP_Bstar, CompactNTPInstance.ofExplicitNTP_blocks]
    decide
  rw [heq, toNatList_mem_compactNTPDecisionLanguage_iff]
  rintro ⟨s, hfeas, hle⟩
  rw [CompactNTPInstance.ofExplicitNTP_Bstar] at hle
  have hI : C₁.toNTPInstance = example1Instance :=
    (CompactNTPInstance.toNTPInstance_ofExplicitNTP 10 0 [4, 1, 5, 3, 2, 5] _ _).trans
      listToNTPInstance_example1
  have hex : ∃ s' : Fin example1Instance.M → ℕ,
      IsFeasibleSchedule example1Instance s' ∧ totalPotentialBumps example1Instance s' ≤ 0 := by
    rw [← hI]; exact ⟨s, hfeas, hle⟩
  obtain ⟨s', hs', h0⟩ := hex
  exact not_exists_feasible_noBumpSchedule_example1Instance ⟨s', hs', Nat.eq_zero_of_le_zero h0⟩

end Papers.arxiv_2312_06139
