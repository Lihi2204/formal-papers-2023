module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Application: Class-Constrained Bin Packing Problem (CCBPP)
Section 8.4 (`article.tex:593-625`) of `arXiv:2308.03595` under standard Lean axioms.

## Main declarations
- `CcbppInstance`, `patternClasses`, `IsValidCcbppPattern`, `ValidCcbppPattern`.
- `cckpDPLiteral`, `cckbp_dp_zero_class_unsound` (Case 1 note: `c = 0` returning `1` in
  `ineq::dp_CCBPP` when `u = true` is unsound).
- `cckpDP`, `IsClassGrouped`, `cckpDP_correct` (repaired `O(n W C)` CCKP DP correctness).
- `cckbpClassPatterns`, `cckbp_c1_aggregated_lower_bound`,
  `cckbp_c1_aggregated_strictly_stronger` (`C = 1` aggregated bound).
- `MultiClassCcbppInstance`, `multiClass_maxClass_card_le`,
  `cckpDP_multiClass_maxClass_lower_bound`, `multiClass_maxClass_strict_relaxation` (`line 613`).
-/

public section
namespace Papers.arxiv_2308_03595

/-! ### Class-Constrained Bin Packing Problem (`article.tex:593-625`) -/
section CCBPP

/-- CCBPP instance: capacity `W > 0`, class limit `C > 0`, classes `Q > 0`, weights `w_i ≤ W`,
and class identifiers `q_i : Fin Q` (`article.tex:594`). -/
@[ext] structure CcbppInstance (ι : Type*) where
  /-- Bin capacity `W > 0`. -/ capacity : ℕ
  /-- Max distinct classes `C > 0` per bin. -/ classLimit : ℕ
  /-- Number of classes `Q > 0`. -/ numClasses : ℕ
  /-- Item weights `w_i`. -/ weight : ι → ℕ
  /-- Item classes `q_i`. -/ itemClass : ι → Fin numClasses
  /-- Positivity of `W`. -/ cap_pos : 0 < capacity
  /-- Positivity of `C`. -/ classLimit_pos : 0 < classLimit
  /-- Positivity of `Q`. -/ numClasses_pos : 0 < numClasses
  /-- Positivity of `w_i`. -/ weight_pos : ∀ i, 0 < weight i
  /-- Weight fits (`w_i ≤ W`). -/ weight_le : ∀ i, weight i ≤ capacity

variable {ι : Type*}

/-- Set of distinct item classes present in pattern `P`. -/
def patternClasses [Fintype ι] (inst : CcbppInstance ι) (P : CspPattern ι) :
    Finset (Fin inst.numClasses) :=
  (Finset.univ.filter fun i ↦ 0 < P.count i).image inst.itemClass
/-- Valid CCBPP pattern: binary multiplicities (`≤ 1`), weight `≤ W`, and `≤ C` classes. -/
def IsValidCcbppPattern [Fintype ι] (inst : CcbppInstance ι) (P : CspPattern ι) : Prop :=
  (∀ i, P.count i ≤ 1) ∧ (∑ i : ι, P.count i * inst.weight i) ≤ inst.capacity ∧
    (patternClasses inst P).card ≤ inst.classLimit
@[simp] lemma isValidCcbppPattern_iff [Fintype ι] {inst : CcbppInstance ι} {P : CspPattern ι} :
    IsValidCcbppPattern inst P ↔ (∀ i, P.count i ≤ 1) ∧
      (∑ i : ι, P.count i * inst.weight i) ≤ inst.capacity ∧
      (patternClasses inst P).card ≤ inst.classLimit := Iff.rfl
/-- Subtype of valid CCBPP patterns. -/
@[expose] def ValidCcbppPattern [Fintype ι] (inst : CcbppInstance ι) : Type _ :=
  {P : CspPattern ι // IsValidCcbppPattern inst P}
@[ext] theorem ValidCcbppPattern.ext [Fintype ι] {inst : CcbppInstance ι}
    {P Q : ValidCcbppPattern inst} (h : P.1 = Q.1) : P = Q := Subtype.ext h
noncomputable scoped instance instFiniteValidCcbppPattern [Fintype ι] (inst : CcbppInstance ι) :
    Finite (ValidCcbppPattern inst) :=
  Finite.of_injective (fun P i ↦ (⟨P.1.count i, Nat.lt_succ_of_le (P.2.1 i)⟩ : Fin 2))
    fun _ _ h ↦ ValidCcbppPattern.ext (CspPattern.ext (funext fun i ↦
      congrArg Fin.val (congr_fun h i)))
/-- Scoped `Fintype` instance on `ValidCcbppPattern inst`. -/
noncomputable scoped instance instFintypeValidCcbppPattern [Fintype ι] (inst : CcbppInstance ι) :
    Fintype (ValidCcbppPattern inst) := Fintype.ofFinite _
/-- CCBPP SCF integer feasibility (`article.tex:596`). -/
def IsCcbppIntFeasible [Fintype ι] (inst : CcbppInstance ι) (x : ValidCcbppPattern inst → ℕ) :
    Prop := ∀ i, 1 ≤ ∑ P : ValidCcbppPattern inst, P.1.count i * x P
/-- CCBPP integer objective `∑ P, x_P`. -/
noncomputable def cckbpIntObj [Fintype ι] {inst : CcbppInstance ι}
    (x : ValidCcbppPattern inst → ℕ) : ℕ := ∑ P : ValidCcbppPattern inst, x P
/-- CCBPP LP relaxation feasibility (`article.tex:619`). -/
def IsCcbppLpFeasible [Fintype ι] (inst : CcbppInstance ι) (lam : ValidCcbppPattern inst → ℝ) :
    Prop :=
  (∀ P, 0 ≤ lam P) ∧ ∀ i, (1 : ℝ) ≤ ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam P
/-- CCBPP LP objective `∑ P, λ_P`. -/
noncomputable def cckbpLpObj [Fintype ι] {inst : CcbppInstance ι}
    (lam : ValidCcbppPattern inst → ℝ) : ℝ := ∑ P : ValidCcbppPattern inst, lam P
/-- Reduced cost `c_P(π, 0, 1) = 1 - ∑_i a_i^P π_i` for the CCKP pricing subproblem. -/
def cckbpReducedCost [Fintype ι] (inst : CcbppInstance ι) (pi : ι → ℝ)
    (P : ValidCcbppPattern inst) : ℝ := 1 - ∑ i : ι, (P.1.count i : ℝ) * pi i

private def dpEdge (inst : CcbppInstance ι) (L : List ι) (i : ℕ) (x : ι) : Bool :=
  match i with
  | 0 => false | j + 1 => match L[j]? with
    | none => false | some prev => decide (inst.itemClass prev = inst.itemClass x)

/-- Literal recurrence `ineq::dp_CCBPP` (`article.tex:601-606`), returning `1` when `c = 0`. -/
def cckpDPLiteral (inst : CcbppInstance ι) (pi : ι → ℝ) (L : List ι) :
    ℕ → ℕ → ℕ → Bool → ℝ
  | 0, _, _, _ => 1
  | i + 1, r, c, u => if r = 0 ∨ c = 0 then 1 else match L[i]? with
      | none => 1 | some x =>
        let e := dpEdge inst L i x; let skip := cckpDPLiteral inst pi L i r c (u && e)
        if inst.weight x ≤ r then
          min skip (cckpDPLiteral inst pi L i (r - inst.weight x) (if u then c else c - 1) e - pi x)
        else skip

/-- Repaired `O(n W C)` DP recurrence (`article.tex:601-606`): returns `1` at `c = 0` only when
`u = false` (and repairs `w = 0` to `r = 0`). -/
def cckpDP (inst : CcbppInstance ι) (pi : ι → ℝ) (L : List ι) : ℕ → ℕ → ℕ → Bool → ℝ
  | 0, _, _, _ => 1
  | i + 1, r, c, u => if r = 0 ∨ (c = 0 ∧ !u) then 1 else match L[i]? with
      | none => 1 | some x =>
        let e := dpEdge inst L i x; let skip := cckpDP inst pi L i r c (u && e)
        if inst.weight x ≤ r then
          min skip (cckpDP inst pi L i (r - inst.weight x) (if u then c else c - 1) e - pi x)
        else skip

/-- **Case 1 formalization note (`article.tex:602`, `ineq::dp_CCBPP`)**: returning `1` whenever
`c = 0` is unsound when `u = true`: for `C = 1`, `W = 2`, two items of class `0` with weight `1`,
`π = ![3/5, 3/5]`, and a duplicate-free exhaustive list `L`, the valid pattern `{0, 1}` has
reduced cost `-1/5` and the repaired `cckpDP` recovers `-1/5`, yet `cckpDPLiteral` returns
`2/5 > -1/5`. -/
theorem cckbp_dp_zero_class_unsound :
    ∃ (inst : CcbppInstance (Fin 2)) (pi : Fin 2 → ℝ) (L : List (Fin 2))
      (P : ValidCcbppPattern inst), inst.capacity = 2 ∧ inst.classLimit = 1 ∧
      L.Pairwise (fun a b ↦ inst.itemClass a ≤ inst.itemClass b) ∧
      L.Nodup ∧ (∀ a : Fin 2, a ∈ L) ∧
      cckpDPLiteral inst pi L L.length inst.capacity inst.classLimit false = 2 / 5 ∧
      cckpDP inst pi L L.length inst.capacity inst.classLimit false = -1 / 5 ∧
      cckbpReducedCost inst pi P = -1 / 5 ∧
      cckbpReducedCost inst pi P <
        cckpDPLiteral inst pi L L.length inst.capacity inst.classLimit false := by
  let inst : CcbppInstance (Fin 2) :=
    ⟨2, 1, 1, ![1, 1], ![0, 0], by decide, by decide, by decide,
      fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  let pi : Fin 2 → ℝ := ![3 / 5, 3 / 5]
  let P : ValidCcbppPattern inst := ⟨⟨fun _ ↦ 1⟩, isValidCcbppPattern_iff.mpr ⟨fun _ ↦ le_rfl,
    by simp [inst, Fin.sum_univ_two], (Finset.card_le_univ _).trans_eq (by simp [inst])⟩⟩
  refine ⟨inst, pi, [0, 1], P, rfl, rfl, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp [cckpDPLiteral, inst, pi]; norm_num
  · simp [cckpDP, dpEdge, inst, pi]; norm_num
  · simp [cckbpReducedCost, P, pi, Fin.sum_univ_two]; norm_num
  · simp [cckpDPLiteral, cckbpReducedCost, inst, pi, P, Fin.sum_univ_two]

/-- Contiguity of identical classes along item list `L`. -/
def IsClassGrouped (inst : CcbppInstance ι) (L : List ι) : Prop :=
  ∀ j₁ j₂ j₃, (h₁₂ : j₁ < j₂) → (h₂₃ : j₂ < j₃) → (h₃ : j₃ < L.length) →
    inst.itemClass (L[j₁]'(Nat.lt_trans h₁₂ (Nat.lt_trans h₂₃ h₃))) = inst.itemClass (L[j₃]'h₃) →
      inst.itemClass (L[j₁]'(Nat.lt_trans h₁₂ (Nat.lt_trans h₂₃ h₃))) =
        inst.itemClass (L[j₂]'(Nat.lt_trans h₂₃ h₃))
theorem pairwise_le_isClassGrouped {inst : CcbppInstance ι} {L : List ι}
    (h : L.Pairwise fun a b ↦ inst.itemClass a ≤ inst.itemClass b) : IsClassGrouped inst L := by
  intro j₁ j₂ j₃ h12 h23 h3 heq
  have h1 := List.pairwise_iff_getElem.mp h j₁ j₂ (by omega) (by omega) h12
  have h2 := List.pairwise_iff_getElem.mp h j₂ j₃ (by omega) h3 h23
  rw [← heq] at h2; exact le_antisymm h1 h2
theorem pairwise_ge_isClassGrouped {inst : CcbppInstance ι} {L : List ι}
    (h : L.Pairwise fun a b ↦ inst.itemClass b ≤ inst.itemClass a) : IsClassGrouped inst L := by
  intro j₁ j₂ j₃ h12 h23 h3 heq
  have h1 := List.pairwise_iff_getElem.mp h j₁ j₂ (by omega) (by omega) h12
  have h2 := List.pairwise_iff_getElem.mp h j₂ j₃ (by omega) h3 h23
  rw [← heq] at h2; exact le_antisymm h2 h1

private def dpWeight (inst : CcbppInstance ι) (L : List ι) (S : Finset ℕ) : ℕ :=
  ∑ k ∈ S, (L[k]?.map inst.weight).getD 0
private def dpRawClasses (inst : CcbppInstance ι) (L : List ι) (S : Finset ℕ) :
    Finset (Fin inst.numClasses) :=
  S.image fun k ↦ (L[k]?.map inst.itemClass).getD ⟨0, inst.numClasses_pos⟩
private def dpClasses (inst : CcbppInstance ι) (L : List ι) (i : ℕ) (u : Bool)
    (S : Finset ℕ) : Finset (Fin inst.numClasses) :=
  if u then match i with
    | 0 => dpRawClasses inst L S | j + 1 => match L[j]? with
      | some prev => (dpRawClasses inst L S).erase (inst.itemClass prev)
      | none => dpRawClasses inst L S
  else dpRawClasses inst L S
private def ValidDPState (inst : CcbppInstance ι) (L : List ι) (i r c : ℕ) (u : Bool)
    (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range i ∧ dpWeight inst L S ≤ r ∧ (dpClasses inst L i u S).card ≤ c
private def dpVal (pi : ι → ℝ) (L : List ι) (S : Finset ℕ) : ℝ :=
  1 - ∑ k ∈ S, (L[k]?.map pi).getD 0

private lemma dpRawClasses_not_mem_of_ne {inst : CcbppInstance ι} {L : List ι}
    (hgrp : IsClassGrouped inst L) {j : ℕ} (hj : j + 1 < L.length)
    (hne : inst.itemClass (L[j]'(by omega)) ≠ inst.itemClass (L[j + 1]'hj))
    {S : Finset ℕ} (hS : S ⊆ Finset.range (j + 1)) :
    inst.itemClass (L[j + 1]'hj) ∉ dpRawClasses inst L S := by
  intro hm; obtain ⟨k, hkS, hkq⟩ := Finset.mem_image.mp hm
  have hkj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hkS))
  have hLk : L[k]? = some (L[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp only [hLk, Option.map_some, Option.getD_some] at hkq
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · exact hne hkq
  · exact hne ((hgrp k j (j + 1) hlt (Nat.lt_succ_self _) hj hkq).symm.trans hkq)

private lemma dpClasses_skip_eq {inst : CcbppInstance ι} {L : List ι} (hgrp : IsClassGrouped inst L)
    {i : ℕ} (hi : i + 1 ≤ L.length) {u : Bool} {S : Finset ℕ} (hS : S ⊆ Finset.range i) :
    dpClasses inst L (i + 1) u S =
      dpClasses inst L i (u && dpEdge inst L i (L[i]'(by omega))) S := by
  have hLi : L[i]? = some (L[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  cases i with
  | zero => obtain rfl := Finset.subset_empty.mp hS; cases u <;> simp [dpClasses, dpRawClasses, hLi]
  | succ j =>
    have hLj : L[j]? = some (L[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    cases u with
    | false => simp [dpClasses]
    | true =>
      simp only [dpClasses, dpEdge, Bool.true_and, hLi, hLj]
      by_cases he : inst.itemClass (L[j]'(by omega)) = inst.itemClass (L[j + 1]'hi)
      · simp [he]
      · simp [he, Finset.erase_eq_of_notMem (dpRawClasses_not_mem_of_ne hgrp hi he hS)]

private lemma dpClasses_insert {inst : CcbppInstance ι} {L : List ι} (hgrp : IsClassGrouped inst L)
    {i : ℕ} (hi : i + 1 ≤ L.length) {u : Bool} {S : Finset ℕ} (hS : S ⊆ Finset.range i) :
    let q0 := inst.itemClass (L[i]'(by omega)); let e := dpEdge inst L i (L[i]'(by omega))
    (u = true → dpClasses inst L (i + 1) true (insert i S) = dpClasses inst L i e S) ∧
    (u = false → dpClasses inst L (i + 1) false (insert i S) =
      insert q0 (dpClasses inst L i e S) ∧ q0 ∉ dpClasses inst L i e S) := by
  intro q0 e
  have hLi : L[i]? = some (L[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hraw : dpRawClasses inst L (insert i S) = insert q0 (dpRawClasses inst L S) := by
    simp [dpRawClasses, Finset.image_insert, hLi, q0]
  have hnot : q0 ∉ dpClasses inst L i e S := by
    cases i with
    | zero => simp [dpClasses, dpRawClasses, Finset.subset_empty.mp hS]
    | succ j =>
      have hLj : L[j]? = some (L[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [dpClasses, e, dpEdge, hLj]
      by_cases he : inst.itemClass (L[j]'(by omega)) = inst.itemClass (L[j + 1]'hi)
      · simp [he, q0]
      · simp only [decide_eq_true_eq, he, ↓reduceIte]
        exact dpRawClasses_not_mem_of_ne hgrp hi he hS
  constructor <;> rintro rfl
  · cases i with
    | zero => obtain rfl := Finset.subset_empty.mp hS; simp [dpClasses, hLi, dpRawClasses]
    | succ j =>
      have hLj : L[j]? = some (L[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [dpClasses, hLi, hraw, e, dpEdge, hLj]
      by_cases he : inst.itemClass (L[j]'(by omega)) = inst.itemClass (L[j + 1]'hi)
      · simp [he, q0]
      · simp [he, q0, Finset.erase_eq_of_notMem (dpRawClasses_not_mem_of_ne hgrp hi he hS)]
  · refine ⟨?_, hnot⟩; simp only [dpClasses, Bool.false_eq_true, ↓reduceIte, hraw]
    cases i with
    | zero => simp [e, dpEdge]
    | succ j =>
      have hLj : L[j]? = some (L[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [e, dpEdge, hLj]
      by_cases he : inst.itemClass (L[j]'(by omega)) = inst.itemClass (L[j + 1]'hi)
      · simp only [he, decide_true, ↓reduceIte]; ext x
        simp only [Finset.mem_insert, Finset.mem_erase]; by_cases hx : x = q0 <;> simp [hx, q0]
      · simp [he]

private lemma validDPState_insert {inst : CcbppInstance ι} {L : List ι}
    (hgrp : IsClassGrouped inst L) {i r c : ℕ} (hi : i + 1 ≤ L.length) {u : Bool}
    (hbase : ¬ (r = 0 ∨ (c = 0 ∧ !u))) {S : Finset ℕ} (hS : S ⊆ Finset.range i)
    (hfit : inst.weight (L[i]'(by omega)) ≤ r) :
    ValidDPState inst L i (r - inst.weight (L[i]'(by omega))) (if u then c else c - 1)
      (dpEdge inst L i (L[i]'(by omega))) S ↔ ValidDPState inst L (i + 1) r c u (insert i S) := by
  have hLi : L[i]? = some (L[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hi_not : i ∉ S := fun hm ↦ Nat.lt_irrefl i (Finset.mem_range.mp (hS hm))
  have hw_eq : dpWeight inst L (insert i S) =
      inst.weight (L[i]'(by omega)) + dpWeight inst L S := by
    rw [dpWeight, Finset.sum_insert hi_not, hLi, Option.map_some, Option.getD_some]; rfl
  have hsub_ins : insert i S ⊆ Finset.range (i + 1) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      hS.trans (Finset.range_mono (Nat.le_succ _))⟩
  have hci := dpClasses_insert hgrp hi (u := u) hS
  cases u with
  | true =>
    simp only [ValidDPState, hS, hsub_ins, true_and, hw_eq, ↓reduceIte, hci.1 rfl]
    constructor <;> rintro ⟨hw, hc⟩ <;> exact ⟨by omega, hc⟩
  | false =>
    obtain ⟨hins, hnotin⟩ := hci.2 rfl
    have hc_pos : 0 < c := by by_contra h; exact hbase (Or.inr ⟨by omega, rfl⟩)
    simp only [ValidDPState, hS, hsub_ins, true_and, hw_eq, Bool.false_eq_true, ↓reduceIte,
      hins, Finset.card_insert_of_notMem hnotin]
    constructor <;> rintro ⟨hw, hc⟩ <;> exact ⟨by omega, by omega⟩

private lemma cckpDP_invariant (inst : CcbppInstance ι) (pi : ι → ℝ) {L : List ι}
    (hgrp : IsClassGrouped inst L) :
    ∀ (i r c : ℕ) (u : Bool), i ≤ L.length →
      (∀ S, ValidDPState inst L i r c u S → cckpDP inst pi L i r c u ≤ dpVal pi L S) ∧
      (∃ S, ValidDPState inst L i r c u S ∧ cckpDP inst pi L i r c u = dpVal pi L S) := by
  intro i; induction i with
  | zero =>
    intro r c u _; refine ⟨fun S ⟨hS, _⟩ ↦ ?_, ∅, ⟨Finset.empty_subset _, by simp [dpWeight],
      by simp [dpClasses, dpRawClasses]⟩, by simp [cckpDP, dpVal]⟩
    rw [Finset.range_zero, Finset.subset_empty] at hS; subst hS; simp [cckpDP, dpVal]
  | succ i ih =>
    intro r c u hi
    have hLi : L[i]? = some (L[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    set x := L[i]'(by omega); set e := dpEdge inst L i x
    have hcard0 : (dpClasses inst L (i + 1) u ∅).card ≤ c := by
      have hmt : dpClasses inst L (i + 1) u ∅ = ∅ := by
        rw [dpClasses]; split_ifs <;> [cases L[i]? <;> simp [dpRawClasses]; simp [dpRawClasses]]
      simp [hmt]
    by_cases hbase : r = 0 ∨ (c = 0 ∧ !u)
    · have hdp : cckpDP inst pi L (i + 1) r c u = 1 := by
        rw [cckpDP, ite_eq_left_iff.mpr fun h ↦ absurd hbase h]
      refine ⟨fun S ⟨hS, hw, hc⟩ ↦ ?_, ∅, ⟨Finset.empty_subset _, by simp [dpWeight], hcard0⟩,
        by simp [hdp, dpVal]⟩
      have hSe : S = ∅ := by
        by_contra hne; obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hki : k < i + 1 := Finset.mem_range.mp (hS hk)
        have hLk : L[k]? = some (L[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rcases hbase with rfl | ⟨rfl, hu⟩
        · have hw0 := (Finset.single_le_sum (f := fun j ↦ (L[j]?.map inst.weight).getD 0)
            (fun _ _ ↦ Nat.zero_le _) hk).trans hw
          simp only [hLk, Option.map_some, Option.getD_some] at hw0
          exact absurd hw0 (not_le.mpr (inst.weight_pos _))
        · have huf : u = false := by simpa using hu
          have hmem : inst.itemClass (L[k]'(by omega)) ∈ dpClasses inst L (i + 1) false S := by
            simp only [dpClasses, dpRawClasses, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
            exact ⟨k, hk, by simp [hLk]⟩
          have := Finset.card_pos.mpr ⟨_, hmem⟩; rw [huf] at hc; omega
      subst hSe; simp [hdp, dpVal]
    · have hdp : cckpDP inst pi L (i + 1) r c u =
          if inst.weight x ≤ r then
            min (cckpDP inst pi L i r c (u && e))
              (cckpDP inst pi L i (r - inst.weight x) (if u then c else c - 1) e - pi x)
          else cckpDP inst pi L i r c (u && e) := by
        rw [cckpDP, ite_eq_right_iff.mpr fun h ↦ absurd h hbase, hLi]
      obtain ⟨ih_s_le, S_s, hSs, hSs_eq⟩ := ih r c (u && e) (by omega)
      have hSs_valid : ValidDPState inst L (i + 1) r c u S_s :=
        ⟨hSs.1.trans (Finset.range_mono (Nat.le_succ _)), hSs.2.1,
          (dpClasses_skip_eq hgrp hi hSs.1).symm ▸ hSs.2.2⟩
      by_cases hfit : inst.weight x ≤ r
      · obtain ⟨ih_t_le, S_t, hSt, hSt_eq⟩ :=
          ih (r - inst.weight x) (if u then c else c - 1) e (by omega)
        have hi_not : i ∉ S_t := fun hm ↦ Nat.lt_irrefl i (Finset.mem_range.mp (hSt.1 hm))
        have hSt_valid := (validDPState_insert hgrp hi hbase hSt.1 hfit).mp hSt
        have hval_ins : dpVal pi L (insert i S_t) = dpVal pi L S_t - pi x := by
          simp only [dpVal, Finset.sum_insert hi_not]; rw [hLi]
          simp only [Option.map_some, Option.getD_some, x]; ring
        refine ⟨fun S ⟨hS, hw, hc⟩ ↦ ?_, ?_⟩
        · rw [hdp]; simp only [hfit, ↓reduceIte]
          by_cases hiS : i ∈ S
          · refine min_le_of_right_le ?_; let S' := S.erase i
            have hS'_sub : S' ⊆ Finset.range i := fun k hk ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_erase.mp hk).1
              have := Finset.mem_range.mp (hS (Finset.mem_erase.mp hk).2); omega)
            have hS_ins : insert i S' = S := Finset.insert_erase hiS
            have hS'_valid := (validDPState_insert hgrp hi hbase hS'_sub hfit).mpr
              (hS_ins.symm ▸ ⟨hS, hw, hc⟩)
            have hval_S : dpVal pi L S = dpVal pi L S' - pi x := by
              rw [← hS_ins, dpVal, dpVal, Finset.sum_insert (Finset.notMem_erase i S), hLi]
              simp only [Option.map_some, Option.getD_some, x]; ring
            linarith [ih_t_le S' hS'_valid]
          · have hS_sub : S ⊆ Finset.range i := fun k hk ↦ Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (hS hk); have : k ≠ i := fun heq ↦ hiS (heq ▸ hk); omega)
            exact min_le_of_left_le
              (ih_s_le S ⟨hS_sub, hw, (dpClasses_skip_eq hgrp hi hS_sub) ▸ hc⟩)
        · rw [hdp]; simp only [hfit, ↓reduceIte]
          rcases le_total (cckpDP inst pi L i r c (u && e))
              (cckpDP inst pi L i (r - inst.weight x) (if u then c else c - 1) e - pi x) with h | h
          · exact ⟨S_s, hSs_valid, by rw [min_eq_left h, hSs_eq]⟩
          · exact ⟨insert i S_t, hSt_valid, by rw [min_eq_right h, hSt_eq, hval_ins]⟩
      · rw [hdp]; simp only [hfit, ↓reduceIte]
        refine ⟨fun S ⟨hS, hw, hc⟩ ↦ ?_, S_s, hSs_valid, hSs_eq⟩
        have hiS : i ∉ S := fun hm ↦ by
          have hw_j := (Finset.single_le_sum (f := fun j ↦ (L[j]?.map inst.weight).getD 0)
            (fun _ _ ↦ Nat.zero_le _) hm).trans hw
          simp only [hLi, Option.map_some, Option.getD_some, x] at hw_j
          exact hfit hw_j
        have hS_sub : S ⊆ Finset.range i := fun k hk ↦ Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (hS hk); have : k ≠ i := fun heq ↦ hiS (heq ▸ hk); omega)
        exact ih_s_le S ⟨hS_sub, hw, (dpClasses_skip_eq hgrp hi hS_sub) ▸ hc⟩

private lemma sum_idxOf_eq [Fintype ι] [DecidableEq ι] {R : Type*} [Semiring R]
    {L : List ι} (hnod : L.Nodup) (hmem : ∀ a : ι, a ∈ L)
    {S : Finset ℕ} (hS : S ⊆ Finset.range L.length) {c : ι → ℕ}
    (hc : ∀ a : ι, c a = if L.idxOf a ∈ S then 1 else 0) (g : ι → R) (f : ℕ → R)
    (hf : ∀ k (hk : k < L.length), g (L[k]'hk) = f k) :
    ∑ a : ι, (c a : R) * g a = ∑ k ∈ S, f k := by
  have hsub :
      ∑ a : ι, (c a : R) * g a = ∑ a ∈ Finset.univ.filter (fun a ↦ L.idxOf a ∈ S), g a := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hc a]; split_ifs <;> simp
  rw [hsub]
  refine Finset.sum_bij (fun a _ ↦ L.idxOf a) (fun a ha ↦ (Finset.mem_filter.mp ha).2)
    (fun a _ b _ hab ↦ (List.idxOf_inj (hmem a)).mp hab) (fun k hk ↦ ?_) (fun a ha ↦ ?_)
  · have hkl := Finset.mem_range.mp (hS hk)
    exact ⟨L[k]'hkl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [List.Nodup.idxOf_getElem hnod k hkl]; exact hk⟩, List.Nodup.idxOf_getElem hnod k hkl⟩
  · have hk := Finset.mem_range.mp (hS (Finset.mem_filter.mp ha).2)
    have := hf (L.idxOf a) hk; rwa [List.getElem_idxOf hk] at this

/-- **CCBPP DP Correctness Theorem (`article.tex:601-608, 613`)**: for any item list `L` grouping
identical classes (both non-decreasing `line 608` and non-increasing `line 613`),
`cckpDP inst pi L L.length inst.capacity inst.classLimit false` equals the exact minimum reduced
cost over all `ValidCcbppPattern inst`. -/
theorem cckpDP_correct [Fintype ι] (inst : CcbppInstance ι) (pi : ι → ℝ)
    (L : List ι) (hgrp : IsClassGrouped inst L) (hnod : L.Nodup) (hmem : ∀ a : ι, a ∈ L) :
    (∀ P : ValidCcbppPattern inst,
        cckpDP inst pi L L.length inst.capacity inst.classLimit false ≤
          cckbpReducedCost inst pi P) ∧
      ∃ P : ValidCcbppPattern inst,
        cckpDP inst pi L L.length inst.capacity inst.classLimit false =
          cckbpReducedCost inst pi P := by
  classical
  obtain ⟨hle, S₀, hS₀, hS₀_eq⟩ :=
    cckpDP_invariant inst pi hgrp L.length inst.capacity inst.classLimit false le_rfl
  let patOf : Finset ℕ → CspPattern ι := fun S ↦ ⟨fun a ↦ if L.idxOf a ∈ S then 1 else 0⟩
  have hcl_eq : ∀ (S : Finset ℕ) (hS : S ⊆ Finset.range L.length) (c : ι → ℕ),
      (∀ a, c a = if L.idxOf a ∈ S then 1 else 0) →
      patternClasses inst ⟨c⟩ = dpClasses inst L L.length false S := fun S hS c hc ↦ by
    ext q; simp only [patternClasses, dpClasses, dpRawClasses, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hidx : L.idxOf a ∈ S := by by_contra hm; simp [hc a, hm] at ha
      have hk := Finset.mem_range.mp (hS hidx)
      exact ⟨L.idxOf a, hidx, by simp [List.getElem?_eq_getElem hk, List.getElem_idxOf hk]⟩
    · rintro ⟨k, hk, hkq⟩
      have hkl := Finset.mem_range.mp (hS hk)
      simp only [List.getElem?_eq_getElem hkl, Option.map_some, Option.getD_some] at hkq
      exact ⟨L[k]'hkl, by simp [hc, List.Nodup.idxOf_getElem hnod k hkl, hk], hkq⟩
  constructor
  · intro P
    let S : Finset ℕ := (Finset.range L.length).filter fun k ↦
      (L[k]?.map fun a ↦ decide (0 < P.1.count a)).getD false
    have hS_sub : S ⊆ Finset.range L.length := Finset.filter_subset _ _
    have hcnt : ∀ a : ι, P.1.count a = if L.idxOf a ∈ S then 1 else 0 := fun a ↦ by
      have hidx := List.idxOf_lt_length_iff.mpr (hmem a); have := P.2.1 a
      have hm : L.idxOf a ∈ S ↔ 0 < P.1.count a := by simp [S, hidx, List.getElem_idxOf hidx]
      by_cases hp : 0 < P.1.count a <;> simp [hm.mpr, hm.not.mpr, hp] <;> omega
    have hwS : dpWeight inst L S ≤ inst.capacity :=
      (sum_idxOf_eq (R := ℕ) hnod hmem hS_sub hcnt inst.weight
        (fun k ↦ (L[k]?.map inst.weight).getD 0)
        fun k hk ↦ by simp [List.getElem?_eq_getElem hk]).symm.trans_le P.2.2.1
    have hvalS : dpVal pi L S = cckbpReducedCost inst pi P := by
      simp only [dpVal, cckbpReducedCost]; congr 1
      exact (sum_idxOf_eq hnod hmem hS_sub hcnt pi (fun k ↦ (L[k]?.map pi).getD 0)
        fun k hk ↦ by simp [List.getElem?_eq_getElem hk]).symm
    exact hvalS ▸ hle S ⟨hS_sub, hwS, (hcl_eq S hS_sub P.1.count hcnt) ▸ P.2.2.2⟩
  · have hw0 : ∑ a : ι, (patOf S₀).count a * inst.weight a = dpWeight inst L S₀ :=
      sum_idxOf_eq (R := ℕ) hnod hmem hS₀.1 (fun _ ↦ rfl) inst.weight
        (fun k ↦ (L[k]?.map inst.weight).getD 0)
        fun k hk ↦ by simp [List.getElem?_eq_getElem hk]
    refine ⟨⟨patOf S₀, ⟨fun a ↦ by dsimp [patOf]; split_ifs <;> omega,
      hw0 ▸ hS₀.2.1, (hcl_eq S₀ hS₀.1 (patOf S₀).count (fun _ ↦ rfl)) ▸ hS₀.2.2⟩⟩, ?_⟩
    rw [hS₀_eq]; simp only [dpVal, cckbpReducedCost]; congr 1
    exact (sum_idxOf_eq hnod hmem hS₀.1 (fun _ ↦ rfl) pi (fun k ↦ (L[k]?.map pi).getD 0)
      fun k hk ↦ by simp [List.getElem?_eq_getElem hk]).symm

/-- Patterns containing at least one item of class `q` (`P ∈ P_q`, `article.tex:619`). -/
noncomputable def cckbpClassPatterns [Fintype ι] (inst : CcbppInstance ι)
    (q : Fin inst.numClasses) : Finset (ValidCcbppPattern inst) :=
  Finset.univ.filter fun P ↦ q ∈ patternClasses inst P.1

/-- **Aggregated `C = 1` Lower Bound (`article.tex:619`)**: for `C = 1`, any LP-optimal `λ` and
integer-feasible `x` satisfy `⌈∑ λ⌉ ≤ ∑_{q=1}^Q ⌈∑_{P ∈ P_q} λ_P⌉ ≤ z_ILP`. -/
theorem cckbp_c1_aggregated_lower_bound [Fintype ι] {inst : CcbppInstance ι}
    (hC1 : inst.classLimit = 1) {lam : ValidCcbppPattern inst → ℝ}
    (hLP : IsCcbppLpFeasible inst lam ∧ ∀ lam', IsCcbppLpFeasible inst lam' →
      cckbpLpObj lam ≤ cckbpLpObj lam')
    {x : ValidCcbppPattern inst → ℕ} (hx : IsCcbppIntFeasible inst x) :
    ⌈cckbpLpObj lam⌉ ≤ ∑ q : Fin inst.numClasses, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉ ∧
      ∑ q : Fin inst.numClasses, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉ ≤
        (cckbpIntObj x : ℤ) := by
  classical
  have hdisj : ∀ q₁ q₂ : Fin inst.numClasses, q₁ ≠ q₂ →
      Disjoint (cckbpClassPatterns inst q₁) (cckbpClassPatterns inst q₂) := fun q₁ q₂ hne ↦ by
    dsimp only [cckbpClassPatterns]; rw [Finset.disjoint_filter]; intro P _ h1 h2
    have hcard := P.2.2.2; rw [hC1] at hcard; exact hne (Finset.card_le_one.mp hcard q₁ h1 q₂ h2)
  have hzero_empty : ∀ P : ValidCcbppPattern inst, (∀ i, P.1.count i = 0) → lam P = 0 := by
    intro P hP0; let lam' : ValidCcbppPattern inst → ℝ := fun Q ↦ if Q = P then 0 else lam Q
    have hfeas' : IsCcbppLpFeasible inst lam' := ⟨fun Q ↦ by
      dsimp [lam']; split_ifs <;> [exact le_rfl; exact hLP.1.1 Q], fun i ↦ by
      have heq : ∑ Q : ValidCcbppPattern inst, (Q.1.count i : ℝ) * lam' Q =
          ∑ Q : ValidCcbppPattern inst, (Q.1.count i : ℝ) * lam Q :=
        Finset.sum_congr rfl fun Q _ ↦ by
          dsimp [lam']; split_ifs with hQ
          · subst hQ; simp [hP0]
          · simp
      exact heq ▸ hLP.1.2 i⟩
    have hle := hLP.2 lam' hfeas'
    have hdiff : cckbpLpObj lam' = cckbpLpObj lam - lam P := by
      rw [cckbpLpObj, cckbpLpObj, ← Finset.add_sum_erase _ _ (Finset.mem_univ P),
        ← Finset.add_sum_erase _ lam (Finset.mem_univ P)]
      have hrest : ∑ Q ∈ Finset.univ.erase P, lam' Q = ∑ Q ∈ Finset.univ.erase P, lam Q :=
        Finset.sum_congr rfl fun Q hQ ↦ by simp [lam', (Finset.mem_erase.mp hQ).1]
      rw [hrest]; simp [lam']
    linarith [hLP.1.1 P]
  have hsum_lam : cckbpLpObj lam =
      ∑ q : Fin inst.numClasses, ∑ P ∈ cckbpClassPatterns inst q, lam P := by
    rw [← Finset.sum_biUnion fun q₁ _ q₂ _ hne ↦ hdisj q₁ q₂ hne, cckbpLpObj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun P _ hPn ↦ hzero_empty P fun i ↦ by
      by_contra hne; exact hPn (Finset.mem_biUnion.mpr ⟨inst.itemClass i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩, rfl⟩⟩⟩)).symm
  constructor
  · refine Int.ceil_le.mpr ?_; rw [hsum_lam, Int.cast_sum]
    exact Finset.sum_le_sum fun q _ ↦ Int.le_ceil _
  · have hq_le : ∀ q : Fin inst.numClasses,
        ∑ P ∈ cckbpClassPatterns inst q, lam P ≤
          ∑ P ∈ cckbpClassPatterns inst q, (x P : ℝ) := fun q ↦ by
      let lam' : ValidCcbppPattern inst → ℝ :=
        fun P ↦ if P ∈ cckbpClassPatterns inst q then (x P : ℝ) else lam P
      have hfeas' : IsCcbppLpFeasible inst lam' := ⟨fun P ↦ by
        dsimp [lam']; split_ifs <;> [exact Nat.cast_nonneg _; exact hLP.1.1 P], fun i ↦ by
        by_cases hiq : inst.itemClass i = q
        · have heq : ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam' P =
              ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * (x P : ℝ) :=
            Finset.sum_congr rfl fun P _ ↦ by
              by_cases hc0 : P.1.count i = 0
              · simp [hc0]
              · have hm : P ∈ cckbpClassPatterns inst q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hiq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Nat.pos_of_ne_zero hc0⟩, rfl⟩⟩
                simp [lam', hm]
          rw [heq]; exact_mod_cast hx i
        · have heq : ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam' P =
              ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam P :=
            Finset.sum_congr rfl fun P _ ↦ by
              dsimp [lam']; split_ifs with hm
              · have hc0 : P.1.count i = 0 := by
                  by_contra hne
                  have hi_mem : inst.itemClass i ∈ patternClasses inst P.1 := Finset.mem_image.mpr
                    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩, rfl⟩
                  have hcard := P.2.2.2; rw [hC1] at hcard
                  exact hiq (Finset.card_le_one.mp hcard _ hi_mem q (Finset.mem_filter.mp hm).2)
                simp [hc0]
              · rfl
          exact heq ▸ hLP.1.2 i⟩
      have hopt := hLP.2 lam' hfeas'
      rw [cckbpLpObj, cckbpLpObj, ← Finset.sum_add_sum_compl (cckbpClassPatterns inst q) lam,
        ← Finset.sum_add_sum_compl (cckbpClassPatterns inst q) lam'] at hopt
      have hsame : ∑ P ∈ cckbpClassPatterns inst q, lam' P =
          ∑ P ∈ cckbpClassPatterns inst q, (x P : ℝ) :=
        Finset.sum_congr rfl fun P hP ↦ by simp [lam', hP]
      have hcomp : ∑ P ∈ (cckbpClassPatterns inst q)ᶜ, lam' P =
          ∑ P ∈ (cckbpClassPatterns inst q)ᶜ, lam P :=
        Finset.sum_congr rfl fun P hP ↦ by simp [lam', Finset.mem_compl.mp hP]
      linarith
    calc ∑ q : Fin inst.numClasses, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉
        ≤ ∑ q : Fin inst.numClasses, ∑ P ∈ cckbpClassPatterns inst q, (x P : ℤ) := by
          refine Finset.sum_le_sum fun q _ ↦ Int.ceil_le.mpr ?_; push_cast; exact hq_le q
      _ = ∑ P ∈ Finset.univ.biUnion (cckbpClassPatterns inst), (x P : ℤ) :=
          (Finset.sum_biUnion fun q₁ _ q₂ _ hne ↦ hdisj q₁ q₂ hne).symm
      _ ≤ (cckbpIntObj x : ℤ) := by
          rw [cckbpIntObj, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Nat.cast_nonneg _

/-- Strict dominance witness (`article.tex:619`): for `Q = 2`, 3 items of weight `2` in each class
with `W = 5`, `C = 1`, `⌈∑ λ⌉ = 3 < 4 = ∑_q ⌈∑_{P ∈ P_q} λ_P⌉ = z_ILP`. -/
theorem cckbp_c1_aggregated_strictly_stronger :
    ∃ (inst : CcbppInstance (Fin 6)) (lam : ValidCcbppPattern inst → ℝ),
      inst.classLimit = 1 ∧ IsCcbppLpFeasible inst lam ∧
      (∀ lam', IsCcbppLpFeasible inst lam' → cckbpLpObj lam ≤ cckbpLpObj lam') ∧
      ⌈cckbpLpObj lam⌉ = 3 ∧
      (∑ q : Fin inst.numClasses, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉) = 4 ∧
      (∀ x : ValidCcbppPattern inst → ℕ, IsCcbppIntFeasible inst x → 4 ≤ cckbpIntObj x) := by
  classical
  let inst : CcbppInstance (Fin 6) :=
    ⟨5, 1, 2, ![2, 2, 2, 2, 2, 2], ![0, 0, 0, 1, 1, 1], by decide, by decide, by decide,
      fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hle2 : ∀ P : ValidCcbppPattern inst, ∑ i : Fin 6, P.1.count i ≤ 2 := fun P ↦ by
    have hw : ∑ i : Fin 6, P.1.count i * inst.weight i ≤ 5 := P.2.2.1
    have heq : ∑ i : Fin 6, P.1.count i * inst.weight i = 2 * ∑ i : Fin 6, P.1.count i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        fin_cases i <;> simp [inst, mul_comm]
    omega
  let mkPat (a b : Fin 6) : CspPattern (Fin 6) := ⟨fun i ↦ if i = a ∨ i = b then 1 else 0⟩
  have hmk_cl : ∀ a b, inst.itemClass a = inst.itemClass b →
      patternClasses inst (mkPat a b) = {inst.itemClass a} := fun a b hab ↦
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkPat]⟩, rfl⟩, fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have : i = a ∨ i = b := by by_contra h; simp [mkPat, h] at hi
      rcases this with rfl | rfl <;> simp [hab]⟩
  let mkPair (a b : Fin 6) (hab : inst.itemClass a = inst.itemClass b) :
      ValidCcbppPattern inst :=
    ⟨mkPat a b, ⟨fun _ ↦ by dsimp [mkPat]; split_ifs <;> omega, by
      have hw : ∑ i : Fin 6, (mkPat a b).count i * inst.weight i =
          (Finset.univ.filter fun i : Fin 6 ↦ i = a ∨ i = b).card * 2 := by
        rw [Finset.card_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : inst.weight i = 2 := by fin_cases i <;> rfl
        simp [mkPat, this]
      have := ((Finset.card_le_card (fun i hi ↦ by simpa using hi :
        (Finset.univ.filter fun i : Fin 6 ↦ i = a ∨ i = b) ⊆ {a, b})).trans Finset.card_le_two)
      change (∑ i : Fin 6, (mkPat a b).count i * inst.weight i) ≤ 5; omega, by
      change (patternClasses inst (mkPat a b)).card ≤ 1; rw [hmk_cl a b hab]; simp⟩⟩
  let pats : Fin 6 → ValidCcbppPattern inst :=
    ![mkPair 0 1 rfl, mkPair 0 2 rfl, mkPair 1 2 rfl,
      mkPair 3 4 rfl, mkPair 3 5 rfl, mkPair 4 5 rfl]
  let lam : ValidCcbppPattern inst → ℝ :=
    fun P ↦ ∑ k : Fin 6, if P = pats k then (1 / 2 : ℝ) else 0
  have hlam_sum : cckbpLpObj lam = 3 := by
    rw [cckbpLpObj]; dsimp only [lam]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; norm_num
  have hfeas : IsCcbppLpFeasible inst lam := ⟨fun P ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> norm_num, fun i ↦ by
    dsimp only [lam]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ k : Fin 6,
        (∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) *
          if P = pats k then (1 / 2 : ℝ) else 0) = ((pats k).1.count i : ℝ) * (1 / 2 : ℝ) :=
      fun k ↦ by
        rw [Finset.sum_eq_single (pats k) (fun P _ hP ↦ by simp [hP]) (fun h ↦ by simp at h)]; simp
    simp_rw [hinner]; fin_cases i <;> simp [pats, mkPair, mkPat, Fin.sum_univ_six] <;> norm_num⟩
  have hopt : ∀ lam', IsCcbppLpFeasible inst lam' → cckbpLpObj lam ≤ cckbpLpObj lam' := by
    intro lam' hlam'
    have h6 : (6 : ℝ) ≤ ∑ i : Fin 6, ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam' P :=
      (by simp : (6 : ℝ) = ∑ _i : Fin 6, (1 : ℝ)) ▸ Finset.sum_le_sum fun i _ ↦ hlam'.2 i
    rw [Finset.sum_comm] at h6
    have h2 : ∑ P : ValidCcbppPattern inst, ∑ i : Fin 6, (P.1.count i : ℝ) * lam' P ≤
        2 * cckbpLpObj lam' := by
      rw [cckbpLpObj, Finset.mul_sum]; refine Finset.sum_le_sum fun P _ ↦ ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle2 P) (hlam'.1 P)
    linarith
  have hsum_cl : (∑ q : Fin inst.numClasses, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉) = 4 := by
    have hmk_mem : ∀ a b hab q, mkPair a b hab ∈ cckbpClassPatterns inst q ↔
        q = inst.itemClass a := fun a b hab q ↦ by
      rw [cckbpClassPatterns, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨Finset.mem_univ _, ?_⟩⟩
      · have h2 := h.2; change q ∈ patternClasses inst (mkPat a b) at h2
        rw [hmk_cl a b hab, Finset.mem_singleton] at h2; exact h2
      · change q ∈ patternClasses inst (mkPat a b)
        rw [hmk_cl a b hab, Finset.mem_singleton]; exact h
    have hmem_p : ∀ (k : Fin 6) (q : Fin 2),
        pats k ∈ cckbpClassPatterns inst q ↔ (q = 0 ∧ k.1 < 3) ∨ (q = 1 ∧ 3 ≤ k.1) := by
      intro k q; fin_cases k
      · exact (hmk_mem 0 1 rfl q).trans (by change (q = 0) ↔ _; simp)
      · exact (hmk_mem 0 2 rfl q).trans (by change (q = 0) ↔ _; simp)
      · exact (hmk_mem 1 2 rfl q).trans (by change (q = 0) ↔ _; simp)
      · exact (hmk_mem 3 4 rfl q).trans (by change (q = 1) ↔ _; simp)
      · exact (hmk_mem 3 5 rfl q).trans (by change (q = 1) ↔ _; simp)
      · exact (hmk_mem 4 5 rfl q).trans (by change (q = 1) ↔ _; simp)
    have hq : ∀ q : Fin 2, ∑ P ∈ cckbpClassPatterns inst q, lam P = 3 / 2 := fun q ↦ by
      dsimp only [lam]; rw [Finset.sum_comm]
      have hinner : ∀ k : Fin 6,
          (∑ P ∈ cckbpClassPatterns inst q, if P = pats k then (1 / 2 : ℝ) else 0) =
            if pats k ∈ cckbpClassPatterns inst q then (1 / 2 : ℝ) else 0 := fun k ↦ by
        simp [Finset.sum_ite_eq']
      simp_rw [hinner, hmem_p]; fin_cases q <;> simp [Fin.sum_univ_six] <;> norm_num
    change (∑ q : Fin 2, ⌈∑ P ∈ cckbpClassPatterns inst q, lam P⌉) = 4
    simp only [Fin.sum_univ_two, hq 0, hq 1]
    have hceil : ⌈(3 / 2 : ℝ)⌉ = 2 := by norm_num
    rw [hceil]; norm_num
  have hilp : ∀ x : ValidCcbppPattern inst → ℕ, IsCcbppIntFeasible inst x → 4 ≤ cckbpIntObj x := by
    intro x hx
    have hq_bd : ∀ (q : Fin 2) (S_i : Finset (Fin 6)), S_i.card = 3 →
        (∀ i ∈ S_i, inst.itemClass i = q) → 2 ≤ ∑ P ∈ cckbpClassPatterns inst q, x P := by
      intro q S_i hcard hqi
      have h3 : 3 ≤ ∑ P : ValidCcbppPattern inst, (∑ i ∈ S_i, P.1.count i) * x P := by
        calc 3 = ∑ _i ∈ S_i, 1 := by simp [hcard]
          _ ≤ ∑ i ∈ S_i, ∑ P : ValidCcbppPattern inst, P.1.count i * x P :=
              Finset.sum_le_sum fun i _ ↦ hx i
          _ = ∑ P : ValidCcbppPattern inst, ∑ i ∈ S_i, P.1.count i * x P := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun P _ ↦ (Finset.sum_mul _ _ _).symm
      have h2x : ∑ P : ValidCcbppPattern inst, (∑ i ∈ S_i, P.1.count i) * x P ≤
          2 * ∑ P ∈ cckbpClassPatterns inst q, x P := by
        calc ∑ P : ValidCcbppPattern inst, (∑ i ∈ S_i, P.1.count i) * x P
            = ∑ P ∈ cckbpClassPatterns inst q, (∑ i ∈ S_i, P.1.count i) * x P +
                ∑ P ∈ (cckbpClassPatterns inst q)ᶜ, (∑ i ∈ S_i, P.1.count i) * x P := by
              rw [Finset.sum_add_sum_compl]
          _ ≤ ∑ P ∈ cckbpClassPatterns inst q, 2 * x P + 0 := by
              refine add_le_add (Finset.sum_le_sum fun P _ ↦ Nat.mul_le_mul_right (x P)
                ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hle2 P))) ?_
              refine (Finset.sum_eq_zero fun P hP ↦ ?_).le
              have hnot : P ∉ cckbpClassPatterns inst q := Finset.mem_compl.mp hP
              have hsz : ∑ i ∈ S_i, P.1.count i = 0 := Finset.sum_eq_zero fun i hi ↦ by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hqi i hi) ▸
                  Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩, rfl⟩⟩)
              simp [hsz]
          _ = 2 * ∑ P ∈ cckbpClassPatterns inst q, x P := by rw [add_zero, Finset.mul_sum]
      omega
    have h0 := hq_bd 0 {0, 1, 2} (by decide) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    have h1 := hq_bd 1 {3, 4, 5} (by decide) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    have hdisj : Disjoint (cckbpClassPatterns inst 0) (cckbpClassPatterns inst 1) := by
      dsimp only [cckbpClassPatterns]; rw [Finset.disjoint_filter]; intro P _ hp0 hp1
      have hcard := P.2.2.2; change (patternClasses inst P.1).card ≤ 1 at hcard
      exact absurd (Finset.card_le_one.mp hcard 0 hp0 1 hp1) (by decide)
    have hun : ∑ P ∈ cckbpClassPatterns inst 0 ∪ cckbpClassPatterns inst 1, x P ≤ cckbpIntObj x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_union hdisj] at hun; omega
  exact ⟨inst, lam, rfl, hfeas, hopt, by rw [hlam_sum]; norm_num, hsum_cl, hilp⟩

/-- Unconditional non-degenerate joint witness for `cckbp_c1_aggregated_lower_bound`: on the
`Fin 6` instance with `W = 5`, `C = 1`, `Q = 2`, weights `![2, 2, 2, 2, 2, 2]`, and classes
`![0, 0, 0, 1, 1, 1]`, the fractional solution `λ` (`1 / 2` on `{0, 1}, {0, 2}, {1, 2}, {3, 4},
{3, 5}, {4, 5}`) is LP-optimal with objective `3`, while the integer solution `x` (`1` on
`{0, 1}, {2}, {3, 4}, {5}`) is integer-feasible with objective `4`. -/
theorem cckbp_c1_int_witness :
    ∃ (inst : CcbppInstance (Fin 6)) (lam : ValidCcbppPattern inst → ℝ)
      (x : ValidCcbppPattern inst → ℕ),
      inst.classLimit = 1 ∧ IsCcbppLpFeasible inst lam ∧
      (∀ lam', IsCcbppLpFeasible inst lam' → cckbpLpObj lam ≤ cckbpLpObj lam') ∧
      IsCcbppIntFeasible inst x ∧ cckbpLpObj lam = 3 ∧ cckbpIntObj x = 4 := by
  classical
  let inst : CcbppInstance (Fin 6) :=
    ⟨5, 1, 2, ![2, 2, 2, 2, 2, 2], ![0, 0, 0, 1, 1, 1], by decide, by decide, by decide,
      fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hle2 : ∀ P : ValidCcbppPattern inst, ∑ i : Fin 6, P.1.count i ≤ 2 := fun P ↦ by
    have hw : ∑ i : Fin 6, P.1.count i * inst.weight i ≤ 5 := P.2.2.1
    have heq : ∑ i : Fin 6, P.1.count i * inst.weight i = 2 * ∑ i : Fin 6, P.1.count i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        fin_cases i <;> simp [inst, mul_comm]
    omega
  let mkPat (a b : Fin 6) : CspPattern (Fin 6) := ⟨fun i ↦ if i = a ∨ i = b then 1 else 0⟩
  have hmk_cl : ∀ a b, inst.itemClass a = inst.itemClass b →
      patternClasses inst (mkPat a b) = {inst.itemClass a} := fun a b hab ↦
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkPat]⟩, rfl⟩, fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have : i = a ∨ i = b := by by_contra h; simp [mkPat, h] at hi
      rcases this with rfl | rfl <;> simp [hab]⟩
  let mkPair (a b : Fin 6) (hab : inst.itemClass a = inst.itemClass b) :
      ValidCcbppPattern inst :=
    ⟨mkPat a b, ⟨fun _ ↦ by dsimp [mkPat]; split_ifs <;> omega, by
      have hw : ∑ i : Fin 6, (mkPat a b).count i * inst.weight i =
          (Finset.univ.filter fun i : Fin 6 ↦ i = a ∨ i = b).card * 2 := by
        rw [Finset.card_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : inst.weight i = 2 := by fin_cases i <;> rfl
        simp [mkPat, this]
      have := ((Finset.card_le_card (fun i hi ↦ by simpa using hi :
        (Finset.univ.filter fun i : Fin 6 ↦ i = a ∨ i = b) ⊆ {a, b})).trans Finset.card_le_two)
      change (∑ i : Fin 6, (mkPat a b).count i * inst.weight i) ≤ 5; omega, by
      change (patternClasses inst (mkPat a b)).card ≤ 1; rw [hmk_cl a b hab]; simp⟩⟩
  let pats : Fin 6 → ValidCcbppPattern inst :=
    ![mkPair 0 1 rfl, mkPair 0 2 rfl, mkPair 1 2 rfl,
      mkPair 3 4 rfl, mkPair 3 5 rfl, mkPair 4 5 rfl]
  let lam : ValidCcbppPattern inst → ℝ :=
    fun P ↦ ∑ k : Fin 6, if P = pats k then (1 / 2 : ℝ) else 0
  have hlam_sum : cckbpLpObj lam = 3 := by
    rw [cckbpLpObj]; dsimp only [lam]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; norm_num
  have hfeas : IsCcbppLpFeasible inst lam := ⟨fun P ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> norm_num, fun i ↦ by
    dsimp only [lam]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ k : Fin 6,
        (∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) *
          if P = pats k then (1 / 2 : ℝ) else 0) = ((pats k).1.count i : ℝ) * (1 / 2 : ℝ) :=
      fun k ↦ by
        rw [Finset.sum_eq_single (pats k) (fun P _ hP ↦ by simp [hP]) (fun h ↦ by simp at h)]; simp
    simp_rw [hinner]; fin_cases i <;> simp [pats, mkPair, mkPat, Fin.sum_univ_six] <;> norm_num⟩
  have hopt : ∀ lam', IsCcbppLpFeasible inst lam' → cckbpLpObj lam ≤ cckbpLpObj lam' := by
    intro lam' hlam'
    have h6 : (6 : ℝ) ≤ ∑ i : Fin 6, ∑ P : ValidCcbppPattern inst, (P.1.count i : ℝ) * lam' P :=
      (by simp : (6 : ℝ) = ∑ _i : Fin 6, (1 : ℝ)) ▸ Finset.sum_le_sum fun i _ ↦ hlam'.2 i
    rw [Finset.sum_comm] at h6
    have h2 : ∑ P : ValidCcbppPattern inst, ∑ i : Fin 6, (P.1.count i : ℝ) * lam' P ≤
        2 * cckbpLpObj lam' := by
      rw [cckbpLpObj, Finset.mul_sum]; refine Finset.sum_le_sum fun P _ ↦ ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle2 P) (hlam'.1 P)
    linarith
  let xpats : Fin 4 → ValidCcbppPattern inst :=
    ![mkPair 0 1 rfl, mkPair 2 2 rfl, mkPair 3 4 rfl, mkPair 5 5 rfl]
  let x : ValidCcbppPattern inst → ℕ :=
    fun P ↦ ∑ k : Fin 4, if P = xpats k then 1 else 0
  have hx_sum : cckbpIntObj x = 4 := by
    rw [cckbpIntObj]; dsimp only [x]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one]
  have hx_feas : IsCcbppIntFeasible inst x := fun i ↦ by
    dsimp only [x]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ k : Fin 4,
        (∑ P : ValidCcbppPattern inst, P.1.count i * if P = xpats k then 1 else 0) =
          (xpats k).1.count i := fun k ↦ by
      rw [Finset.sum_eq_single (xpats k) (fun P _ hP ↦ by simp [hP]) (fun h ↦ by simp at h)]
      simp
    simp_rw [hinner]; fin_cases i <;> simp [xpats, mkPair, mkPat, Fin.sum_univ_four]
  exact ⟨inst, lam, x, rfl, hfeas, hopt, hx_feas, hlam_sum, hx_sum⟩

/-! ### Multi-Class Superitem Highest-Class Lower Bound (`article.tex:613`) -/

/-- Multi-class CCBPP superitem instance (`article.tex:613`): each merged superitem `i` carries a
nonempty finite set of class identifiers `itemClasses i : Finset (Fin numClasses)`. -/
@[ext] structure MultiClassCcbppInstance (ι : Type*) where
  /-- Bin capacity `W > 0`. -/ capacity : ℕ
  /-- Max distinct classes `C > 0` per bin. -/ classLimit : ℕ
  /-- Number of classes `Q > 0`. -/ numClasses : ℕ
  /-- Superitem weights `w_i`. -/ weight : ι → ℕ
  /-- Nonempty set of classes carried by superitem `i`. -/
  itemClasses : ι → Finset (Fin numClasses)
  /-- Positivity of `W`. -/ cap_pos : 0 < capacity
  /-- Positivity of `C`. -/ classLimit_pos : 0 < classLimit
  /-- Positivity of `Q`. -/ numClasses_pos : 0 < numClasses
  /-- Positivity of `w_i`. -/ weight_pos : ∀ i, 0 < weight i
  /-- Weight fits (`w_i ≤ W`). -/ weight_le : ∀ i, weight i ≤ capacity
  /-- Each superitem carries at least one class. -/
  itemClasses_nonempty : ∀ i, (itemClasses i).Nonempty

/-- Highest class identifier carried by superitem `i` (`article.tex:613`). -/
def MultiClassCcbppInstance.maxClass (inst : MultiClassCcbppInstance ι) (i : ι) :
    Fin inst.numClasses :=
  (inst.itemClasses i).max' (inst.itemClasses_nonempty i)

lemma MultiClassCcbppInstance.maxClass_mem (inst : MultiClassCcbppInstance ι) (i : ι) :
    inst.maxClass i ∈ inst.itemClasses i :=
  Finset.max'_mem _ (inst.itemClasses_nonempty i)

lemma MultiClassCcbppInstance.le_maxClass (inst : MultiClassCcbppInstance ι) {i : ι}
    {q : Fin inst.numClasses} (hq : q ∈ inst.itemClasses i) : q ≤ inst.maxClass i :=
  Finset.le_max' _ _ hq

/-- Single-class CCBPP relaxation using each superitem's highest class identifier `maxClass`. -/
@[expose] def MultiClassCcbppInstance.toMaxClassInstance (inst : MultiClassCcbppInstance ι) :
    CcbppInstance ι where
  capacity := inst.capacity
  classLimit := inst.classLimit
  numClasses := inst.numClasses
  weight := inst.weight
  itemClass := inst.maxClass
  cap_pos := inst.cap_pos
  classLimit_pos := inst.classLimit_pos
  numClasses_pos := inst.numClasses_pos
  weight_pos := inst.weight_pos
  weight_le := inst.weight_le

/-- Distinct classes across all superitems present in pattern `P`. -/
def multiPatternClasses [Fintype ι] (inst : MultiClassCcbppInstance ι) (P : CspPattern ι) :
    Finset (Fin inst.numClasses) :=
  (Finset.univ.filter fun i ↦ 0 < P.count i).biUnion inst.itemClasses

/-- Valid multi-class CCBPP superitem pattern (`article.tex:613`). -/
def IsValidMultiCcbppPattern [Fintype ι] (inst : MultiClassCcbppInstance ι)
    (P : CspPattern ι) : Prop :=
  (∀ i, P.count i ≤ 1) ∧ (∑ i : ι, P.count i * inst.weight i) ≤ inst.capacity ∧
    (multiPatternClasses inst P).card ≤ inst.classLimit

@[simp] lemma isValidMultiCcbppPattern_iff [Fintype ι] {inst : MultiClassCcbppInstance ι}
    {P : CspPattern ι} : IsValidMultiCcbppPattern inst P ↔
      (∀ i, P.count i ≤ 1) ∧ (∑ i : ι, P.count i * inst.weight i) ≤ inst.capacity ∧
      (multiPatternClasses inst P).card ≤ inst.classLimit := Iff.rfl

/-- Every highest-class identifier of a selected subset `S` lies in the union of all classes
carried by `S`, hence `(S.image maxClass).card ≤ (S.biUnion itemClasses).card`. -/
theorem multiClass_image_maxClass_subset_biUnion (inst : MultiClassCcbppInstance ι)
    (S : Finset ι) : S.image inst.maxClass ⊆ S.biUnion inst.itemClasses := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_biUnion.mpr ⟨i, hi, inst.maxClass_mem i⟩

theorem multiClass_maxClass_card_le (inst : MultiClassCcbppInstance ι) (S : Finset ι) :
    (S.image inst.maxClass).card ≤ (S.biUnion inst.itemClasses).card :=
  Finset.card_le_card (multiClass_image_maxClass_subset_biUnion inst S)

theorem isValidMaxClassPattern_of_multi [Fintype ι] {inst : MultiClassCcbppInstance ι}
    {P : CspPattern ι} (hP : IsValidMultiCcbppPattern inst P) :
    IsValidCcbppPattern inst.toMaxClassInstance P :=
  ⟨hP.1, hP.2.1, (multiClass_maxClass_card_le inst _).trans hP.2.2⟩

/-- **Multi-Class Highest-Class DP Lower Bound (`article.tex:613`)**: sorting superitems
non-increasingly by highest class identifier and running the single-class `cckpDP` on
`toMaxClassInstance` lower-bounds the reduced cost of every valid multi-class pattern `P`. -/
theorem cckpDP_multiClass_maxClass_lower_bound [Fintype ι] (inst : MultiClassCcbppInstance ι)
    (pi : ι → ℝ) (L : List ι)
    (hsorted : L.Pairwise fun a b ↦ inst.maxClass b ≤ inst.maxClass a)
    (hnod : L.Nodup) (hmem : ∀ a : ι, a ∈ L) {P : CspPattern ι}
    (hP : IsValidMultiCcbppPattern inst P) :
    cckpDP inst.toMaxClassInstance pi L L.length inst.capacity inst.classLimit false ≤
      1 - ∑ i : ι, (P.count i : ℝ) * pi i :=
  (cckpDP_correct inst.toMaxClassInstance pi L (pairwise_ge_isClassGrouped hsorted) hnod hmem).1
    ⟨P, isValidMaxClassPattern_of_multi hP⟩

/-- The `maxClass` relaxation can strictly underestimate class count on merged superitems, which
is why `article.tex:613` still checks `multiPatternClasses` feasibility at base cases. -/
theorem multiClass_maxClass_strict_relaxation :
    ∃ (inst : MultiClassCcbppInstance (Fin 1)) (P : CspPattern (Fin 1)),
      IsValidCcbppPattern inst.toMaxClassInstance P ∧ ¬ IsValidMultiCcbppPattern inst P := by
  let inst : MultiClassCcbppInstance (Fin 1) :=
    { capacity := 2, classLimit := 1, numClasses := 2, weight := fun _ ↦ 1,
      itemClasses := fun _ ↦ {0, 1}, cap_pos := by decide, classLimit_pos := by decide,
      numClasses_pos := by decide, weight_pos := fun _ ↦ by decide,
      weight_le := fun _ ↦ by decide, itemClasses_nonempty := fun _ ↦ ⟨0, by simp⟩ }
  let P : CspPattern (Fin 1) := ⟨fun _ ↦ 1⟩
  refine ⟨inst, P, ⟨fun _ ↦ le_rfl,
    by simp [inst, P, MultiClassCcbppInstance.toMaxClassInstance], ?_⟩, fun h ↦ ?_⟩
  · have : (patternClasses inst.toMaxClassInstance P).card ≤ 1 :=
      (Finset.card_le_one.mpr fun a ha b hb ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        simp [Fin.eq_zero i, Fin.eq_zero j])
    exact this
  · have hm : multiPatternClasses inst P = {0, 1} := by
      ext q; simp [multiPatternClasses, P, inst]
    have hc := h.2.2; rw [hm, Finset.card_pair (by decide)] at hc; simp [inst] at hc

/-- Unconditional non-degenerate joint witness for `cckpDP_multiClass_maxClass_lower_bound`:
with `W = 3`, `C = 2`, `Q = 2`, weights `![1, 2]`, superitem classes `![{0}, {0, 1}]`,
non-increasing order `L = [1, 0]`, dual prices `![1 / 2, 1 / 2]`, and pattern `P = ⟨![1, 1]⟩`,
all hypotheses hold, both the DP and reduced cost equal `0`, and the lower bound is tight. -/
theorem multiClass_maxClass_joint_witness :
    ∃ (inst : MultiClassCcbppInstance (Fin 2)) (L : List (Fin 2)) (P : CspPattern (Fin 2)),
      (inst.itemClasses 1).image Fin.val = {0, 1} ∧
      (L.Pairwise fun a b ↦ inst.maxClass b ≤ inst.maxClass a) ∧
      L.Nodup ∧ (∀ a : Fin 2, a ∈ L) ∧ IsValidMultiCcbppPattern inst P ∧
      cckpDP inst.toMaxClassInstance ![1 / 2, 1 / 2] L L.length
        inst.capacity inst.classLimit false = 0 ∧
      1 - ∑ i : Fin 2, (P.count i : ℝ) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 0 ∧
      cckpDP inst.toMaxClassInstance ![1 / 2, 1 / 2] L L.length
        inst.capacity inst.classLimit false ≤
        1 - ∑ i : Fin 2, (P.count i : ℝ) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
  let inst : MultiClassCcbppInstance (Fin 2) :=
    { capacity := 3, classLimit := 2, numClasses := 2, weight := ![1, 2],
      itemClasses := ![{0}, {0, 1}], cap_pos := by decide, classLimit_pos := by decide,
      numClasses_pos := by decide, weight_pos := fun i ↦ by fin_cases i <;> decide,
      weight_le := fun i ↦ by fin_cases i <;> decide,
      itemClasses_nonempty := fun i ↦ by fin_cases i <;> simp }
  let L : List (Fin 2) := [1, 0]
  let P : CspPattern (Fin 2) := ⟨![1, 1]⟩
  have hmax0 : inst.maxClass 0 = 0 := by simpa [inst] using inst.maxClass_mem 0
  have hmax1 : inst.maxClass 1 = 1 :=
    le_antisymm (Fin.le_last _) (inst.le_maxClass (by simp [inst]))
  have hsorted : L.Pairwise fun a b ↦ inst.maxClass b ≤ inst.maxClass a := by
    simp [L, hmax0, hmax1]
  have hnod : L.Nodup := by decide
  have hmem : ∀ a : Fin 2, a ∈ L := by decide
  have hP : IsValidMultiCcbppPattern inst P :=
    ⟨fun i ↦ by fin_cases i <;> simp [P], by simp [P, inst, Fin.sum_univ_two],
      (Finset.card_le_univ _).trans_eq (by simp [inst])⟩
  have hdp : cckpDP inst.toMaxClassInstance ![1 / 2, 1 / 2] L L.length
      inst.capacity inst.classLimit false = 0 := by
    simp [cckpDP, dpEdge, L, inst, MultiClassCcbppInstance.toMaxClassInstance, hmax0, hmax1]
    norm_num
  have hrc : 1 - ∑ i : Fin 2, (P.count i : ℝ) * (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 0 := by
    simp [P, Fin.sum_univ_two]; norm_num
  have hlb := cckpDP_multiClass_maxClass_lower_bound inst ![1 / 2, 1 / 2] L hsorted hnod hmem hP
  exact ⟨inst, L, P, by simp [inst], hsorted, hnod, hmem, hP, hdp, hrc, hlb⟩

end CCBPP
end Papers.arxiv_2308_03595
