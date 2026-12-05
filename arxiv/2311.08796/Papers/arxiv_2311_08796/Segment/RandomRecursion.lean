module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_08796.Segment.RandomPaths

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Excursion Recursion for Two Random-Selection LERRW Walkers on $P_3$

Recursive decomposition of $\mathrm{Path}_{2(l+1)}$ over $\mathrm{Path}_{2l}$ and exact
coupled linear recursion for two interacting linearly edge-reinforced random walkers with random
walker selection on $P_3 = \{-1, 0, 1\}$, formalized from Nina Gantert, Fabian Michel, and
Guilherme Reis, *Interacting Edge-Reinforced Random Walks* (`arXiv:2311.08796v1`, `main.tex`).

Deleting the final step of an excursion path of length $2l$ and inserting one of four 3-step
completions (`extendPath`) partitions $\mathrm{Path}_{2(l+1)}$ into disjoint 4-element fibers
over $\mathrm{Path}_{2l}$. Tracking path probabilities, left-edge traversals, and whether the
final returning walker comes from $-1$ yields a coupled linear recursion whose closed-form
solution shows that the expected final left-edge proportion on $\{\tau_{n+1} - \tau_n = 2l\}$
equals $2^{-l} \cdot \frac{a}{a + b}$.

## Main declarations

- `Papers.arxiv_2311_08796.excursionPaths_succ_eq_biUnion`, `sum_excursionPaths_succ`:
  disjoint union decomposition of $\mathrm{Path}_{2(l+1)}$ over $\mathrm{Path}_{2l}$.
- `Papers.arxiv_2311_08796.pathProb_extendPath`, `pathRatio_extendPath`,
  `leftCrossings_extendPath`, `isOuterLeft_extendPath`: exact transformation of path probability,
  weight proportion, crossing count, and final-return side under `extendPath`.
- `Papers.arxiv_2311_08796.pathExpectation`, `pathLeftLastProb`, `pathReturnProb`:
  the quantities $\mathbb{E}_{a, b, l}$, $q_{a, b, l}$, and excursion-length probability
  $\sum_{\rho \in \mathrm{Path}_{2l}} \mathbb{P}_{\rho, a, b}$.
- `Papers.arxiv_2311_08796.pathExpectation_succ`, `pathLeftLastProb_succ`,
  `pathReturnProb_succ`: coupled recursive equations for $\mathbb{E}_{a, b, l+1}$,
  $q_{a, b, l+1}$, and the total return probability.
- `Papers.arxiv_2311_08796.excursionPaths_one`, `pathExpectation_eq`,
  `pathLeftLastProb_eq`, `pathReturnProb_eq`: base-case enumeration and closed-form formulas
  $\mathbb{E}_{a, b, l} = q_{a, b, l} = 2^{-l} \frac{a}{a + b}$ and
  $\sum_{\rho \in \mathrm{Path}_{2l}} \mathbb{P}_{\rho, a, b} = 2^{-l}$.

## Source correspondence

- `\label{lem:rec_path_union}`: `excursionPaths_succ_eq_biUnion`,
  `pairwiseDisjoint_extendPath_image`, `sum_excursionPaths_succ`.
- `\label{lem:rec_path_construc}`: `pathProb_extendPath`, `pathRatio_extendPath`,
  `leftCrossings_extendPath`, `isOuterLeft_extendPath`.
- `\label{lem:two_pl_urn_rand_recursion}`: `pathExpectation_succ`, `pathLeftLastProb_succ`.
- `\label{cor:two_pl_urn_rand_recursion_solved}`: `pathExpectation_eq`, `pathLeftLastProb_eq`,
  `pathReturnProb_eq`.

## Formalization notes

In the proof of `\label{lem:two_pl_urn_rand_recursion}` (`main.tex`, lines 1508--1509 and 1518),
the text states that when $\mathrm{left}(\rho) = 1$, the last walker to return to the center comes
from $-1$ for $p_1(\rho), p_2(\rho), p_4(\rho)$ and not for $p_3(\rho)$. Under the definitions of
$p_3(\rho)$ (center walker moves right and returns before the outer walker) and $p_4(\rho)$
(center walker moves right and returns after the outer walker), the outer walker at $-1$ returns
last in $p_3(\rho)$ whereas the center walker at $+1$ returns last in $p_4(\rho)$, so the event
holds for $p_1(\rho), p_2(\rho), p_3(\rho)$ and fails for $p_4(\rho)$ (`isOuterLeft_extendPath`).
Because $\mathbb{P}_{p_3(\rho), a, b} = \mathbb{P}_{p_4(\rho), a, b}$, the resulting recursion
in `\label{lem:two_pl_urn_rand_recursion}` is unaffected.
-/

namespace Papers.arxiv_2311_08796

public section

/-! ### Recursive decomposition of $\mathrm{Path}_{2(l+1)}$ -/

private lemma extendSuffix_valid {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) (k : Fin 4) :
    allStepsValidFrom pos (extendSuffix pos k) = true := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide

private lemma extendSuffix_walkPosFrom {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) (k : Fin 4) :
    walkPosFrom pos (extendSuffix pos k) = fun _ ↦ 0 := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;>
    fin_cases k <;> exact fin2_fun_ext (by decide) (by decide)

private lemma extendSuffix_take_ne_origin {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) (k : Fin 4)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 3) :
    walkPosFrom pos ((extendSuffix pos k).take m) ≠ fun _ ↦ 0 := by
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl <;>
    (rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl) <;>
    fin_cases k <;>
    exact fun h ↦ absurd ((isOrigin_eq_true_iff _).mpr h) (by decide)

private lemma extendSuffix_injective {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) :
    Function.Injective (extendSuffix pos) := by
  intro k₁ k₂ h
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;>
    fin_cases k₁ <;> fin_cases k₂ <;>
    first | rfl | exact absurd h (by decide)

/-- Every recursive extension `extendPath k ρ` of an excursion path `ρ ∈ excursionPaths l` belongs
to `excursionPaths (l + 1)`. -/
theorem extendPath_mem_excursionPaths {l : ℕ} {ρ : List SegmentStep}
    (hρ : ρ ∈ excursionPaths l) (k : Fin 4) :
    extendPath k ρ ∈ excursionPaths (l + 1) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨_, hlen, hval, _, hmid⟩
  have hmix := excursionPath_dropLast_isMixedPos hρ
  have hdl_len : ρ.dropLast.length = 2 * l - 1 := by rw [List.length_dropLast, hlen]
  have hdl_val : allStepsValid ρ.dropLast = true := by
    rw [List.dropLast_eq_take]; exact allStepsValid_take hval (ρ.length - 1)
  rw [mem_excursionPaths, isExcursionPath_eq_true_iff]
  refine ⟨by omega, extendPath_length hρ k, ?_, ?_, ?_⟩
  · rw [extendPath_def, allStepsValid_append, hdl_val, extendSuffix_valid hmix k, Bool.and_self]
  · rw [extendPath_def, walkPos_append, extendSuffix_walkPosFrom hmix k]
  · intro m hm1 hm2
    by_cases hle : m ≤ 2 * l - 1
    · have htake : (extendPath k ρ).take m = ρ.take m := by
        rw [extendPath_def, List.take_append_of_le_length (by omega), List.dropLast_eq_take,
          List.take_take, Nat.min_eq_left (by omega)]
      rw [htake]; exact hmid m hm1 (by omega)
    · have htake : (extendPath k ρ).take m =
          ρ.dropLast ++ (extendSuffix (walkPos ρ.dropLast) k).take (m - (2 * l - 1)) := by
        rw [extendPath_def, List.take_append, List.take_of_length_le (by omega), hdl_len]
      rw [htake, walkPos_append]
      exact extendSuffix_take_ne_origin hmix k (by omega) (by omega)

/-- The extension map `(ρ, k) ↦ extendPath k ρ` is injective on `excursionPaths l × Fin 4`. -/
theorem extendPath_injective_on {l : ℕ} {ρ₁ ρ₂ : List SegmentStep}
    (hρ₁ : ρ₁ ∈ excursionPaths l) (hρ₂ : ρ₂ ∈ excursionPaths l)
    {k₁ k₂ : Fin 4} (heq : extendPath k₁ ρ₁ = extendPath k₂ ρ₂) :
    ρ₁ = ρ₂ ∧ k₁ = k₂ := by
  have hlen₁ : ρ₁.dropLast.length = 2 * l - 1 := by
    rw [List.length_dropLast,
      ((isExcursionPath_eq_true_iff l ρ₁).mp (mem_excursionPaths.mp hρ₁)).2.1]
  have hlen₂ : ρ₂.dropLast.length = 2 * l - 1 := by
    rw [List.length_dropLast,
      ((isExcursionPath_eq_true_iff l ρ₂).mp (mem_excursionPaths.mp hρ₂)).2.1]
  have hdl : ρ₁.dropLast = ρ₂.dropLast := by
    have htake := congrArg (List.take (2 * l - 1)) heq
    simpa [extendPath_def, List.take_append_of_le_length, hlen₁, hlen₂] using htake
  have hρ : ρ₁ = ρ₂ := excursionPath_eq_of_dropLast_eq hρ₁ hρ₂ hdl
  subst hρ
  have hsuf : extendSuffix (walkPos ρ₁.dropLast) k₁ = extendSuffix (walkPos ρ₁.dropLast) k₂ := by
    rw [extendPath_def, extendPath_def] at heq
    exact List.append_cancel_left heq
  exact ⟨rfl, extendSuffix_injective (excursionPath_dropLast_isMixedPos hρ₁) hsuf⟩

private lemma suffix_eq_extendSuffix {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos)
    {s₁ s₂ s₃ : SegmentStep}
    (hval : allStepsValidFrom pos [s₁, s₂, s₃] = true)
    (hne₁ : walkPosFrom pos [s₁] ≠ fun _ ↦ 0)
    (hend : walkPosFrom pos [s₁, s₂, s₃] = fun _ ↦ 0) :
    ∃ k : Fin 4, [s₁, s₂, s₃] = extendSuffix pos k := by
  have hcheck :
      (allStepsValidFrom pos [s₁, s₂, s₃] &&
        !isOrigin (walkPosFrom pos [s₁]) &&
        isOrigin (walkPosFrom pos [s₁, s₂, s₃])) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      isOrigin_eq_true_iff]
    exact ⟨⟨hval, hne₁⟩, hend⟩
  have hex :
      (List.finRange 4).any (fun k ↦ decide ([s₁, s₂, s₃] = extendSuffix pos k)) = true := by
    rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;>
      cases s₁ <;> cases s₂ <;> cases s₃ <;>
      first | decide | (exfalso; revert hcheck; decide)
  rw [List.any_eq_true] at hex
  rcases hex with ⟨k, _, hk⟩
  exact ⟨k, decide_eq_true_eq.mp hk⟩

/-- The 4-element extension fibers over `excursionPaths l` are pairwise disjoint. -/
theorem pairwiseDisjoint_extendPath_image {l : ℕ} :
    (excursionPaths l : Set (List SegmentStep)).PairwiseDisjoint
      (fun ρ ↦ Finset.univ.image (fun k : Fin 4 ↦ extendPath k ρ)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro σ hσ₁ hσ₂
  rw [Finset.mem_image] at hσ₁ hσ₂
  rcases hσ₁ with ⟨k₁, _, rfl⟩
  rcases hσ₂ with ⟨k₂, _, heq⟩
  exact hne (extendPath_injective_on hρ₁ hρ₂ heq.symm).1

/-- Disjoint-union characterization of $\mathrm{Path}_{2(l+1)}$ as the union of the 4-element
extension fibers `{extendPath 0 ρ, extendPath 1 ρ, extendPath 2 ρ, extendPath 3 ρ}` over
`ρ ∈ excursionPaths l` (`1 ≤ l`). -/
theorem excursionPaths_succ_eq_biUnion {l : ℕ} (hl : 1 ≤ l) :
    excursionPaths (l + 1) =
      (excursionPaths l).biUnion
        (fun ρ ↦ Finset.univ.image (fun k : Fin 4 ↦ extendPath k ρ)) := by
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨ρ, hρ, k, hk⟩ ↦ hk ▸ extendPath_mem_excursionPaths hρ k⟩
  intro hσ
  rcases (isExcursionPath_eq_true_iff (l + 1) σ).mp (mem_excursionPaths.mp hσ) with
    ⟨_, hlen, hval, hend, hmid⟩
  set pref := σ.take (2 * l - 1)
  set suf := σ.drop (2 * l - 1)
  have hsplit : pref ++ suf = σ := List.take_append_drop (2 * l - 1) σ
  have hpref_len : pref.length = 2 * l - 1 := by rw [List.length_take, hlen]; omega
  have hsuf_len : suf.length = 3 := by rw [List.length_drop, hlen]; omega
  have hmix : IsMixedPos (walkPos pref) := by
    have hodd : pref = σ.take (2 * (l - 1) + 1) := by dsimp [pref]; congr 1; omega
    rw [hodd]; exact excursionPath_odd_pos hσ (by omega)
  set ρ := pref ++ [outerReturnStep (walkPos pref)]
  have hρ_valid : allStepsValid ρ = true := by
    rw [allStepsValid_append, allStepsValid_take hval (2 * l - 1), Bool.true_and]
    simp only [allStepsValidFrom_cons, allStepsValidFrom_nil, Bool.and_true]
    rcases isMixedPos_cases hmix with h | h | h | h <;> rw [h] <;> decide
  have hρ_end : walkPos ρ = fun _ ↦ 0 := by
    rw [walkPos_concat]
    rcases isMixedPos_cases hmix with h | h | h | h <;>
      rw [h] <;> exact fin2_fun_ext (by decide) (by decide)
  have hρ_mem : ρ ∈ excursionPaths l := by
    rw [mem_excursionPaths, isExcursionPath_eq_true_iff]
    refine ⟨hl, ?_, hρ_valid, hρ_end, ?_⟩
    · simp only [ρ, List.length_append, hpref_len, List.length_singleton]; omega
    · intro m hm1 hm2
      have htake : ρ.take m = σ.take m := by
        rw [show ρ = pref ++ [outerReturnStep (walkPos pref)] from rfl,
          List.take_append_of_le_length (by omega), show pref = σ.take (2 * l - 1) from rfl,
          List.take_take, Nat.min_eq_left (by omega)]
      rw [htake]; exact hmid m hm1 (by omega)
  cases hsuf_eq : suf with
  | nil => simp [hsuf_eq] at hsuf_len
  | cons s₁ t₁ =>
    cases t₁ with
    | nil => simp [hsuf_eq] at hsuf_len
    | cons s₂ t₂ =>
      cases t₂ with
      | nil => simp [hsuf_eq] at hsuf_len
      | cons s₃ t₃ =>
        cases t₃ with
        | cons s₄ t₄ => simp [hsuf_eq] at hsuf_len
        | nil =>
          have hσ_eq : σ = pref ++ [s₁, s₂, s₃] := by rw [← hsplit, hsuf_eq]
          have hval_suf : allStepsValidFrom (walkPos pref) [s₁, s₂, s₃] = true := by
            have h := hval
            rw [hσ_eq, allStepsValid_append, Bool.and_eq_true] at h
            exact h.2
          have hne₁ : walkPosFrom (walkPos pref) [s₁] ≠ fun _ ↦ 0 := by
            have htake : σ.take (2 * l) = pref ++ [s₁] := by
              rw [hσ_eq, List.take_append, List.take_of_length_le (by omega), hpref_len]
              have hsub : 2 * l - (2 * l - 1) = 1 := by omega
              rw [hsub]; rfl
            rw [← walkPos_append, ← htake]
            exact hmid (2 * l) (by omega) (by omega)
          have hend_suf : walkPosFrom (walkPos pref) [s₁, s₂, s₃] = fun _ ↦ 0 := by
            rw [← walkPos_append, ← hσ_eq, hend]
          rcases suffix_eq_extendSuffix hmix hval_suf hne₁ hend_suf with ⟨k, hk⟩
          refine ⟨ρ, hρ_mem, k, ?_⟩
          rw [extendPath_def, show ρ.dropLast = pref by simp [ρ], ← hk, ← hσ_eq]

/-- Summation decomposition over $\mathrm{Path}_{2(l+1)}$ into sums over $\mathrm{Path}_{2l}$ and
the four recursive extensions `k : Fin 4` (`1 ≤ l`). -/
theorem sum_excursionPaths_succ {M : Type*} [AddCommMonoid M] {l : ℕ} (hl : 1 ≤ l)
    (g : List SegmentStep → M) :
    ∑ ρ ∈ excursionPaths (l + 1), g ρ =
      ∑ ρ ∈ excursionPaths l, ∑ k : Fin 4, g (extendPath k ρ) := by
  rw [excursionPaths_succ_eq_biUnion hl, Finset.sum_biUnion pairwiseDisjoint_extendPath_image]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [Finset.sum_image]
  exact fun k₁ _ k₂ _ heq ↦ (extendPath_injective_on hρ hρ heq).2

/-! ### Exact transformation of probability, ratio, and return side under `extendPath` -/

/-- Exact value of `isOuterLeft (extendPath k ρ)` for `ρ ∈ excursionPaths l`:
for `isOuterLeft ρ = true`, the values for `k = 0, 1, 2, 3` are `true, true, true, false`;
for `isOuterLeft ρ = false`, the values are `false, true, false, false`. -/
theorem isOuterLeft_extendPath {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l)
    (k : Fin 4) :
    isOuterLeft (extendPath k ρ) =
      match k with
      | 0 => isOuterLeft ρ
      | 1 => true
      | 2 => isOuterLeft ρ
      | 3 => false := by
  have hmix := excursionPath_dropLast_isMixedPos hρ
  have hdl : (extendPath k ρ).dropLast =
      ρ.dropLast ++ (extendSuffix (walkPos ρ.dropLast) k).dropLast := by
    rw [extendPath_def, List.dropLast_append_of_ne_nil]
    intro h
    have hlen := extendSuffix_length (walkPos ρ.dropLast) k
    rw [h] at hlen; simp at hlen
  simp only [isOuterLeft_def, hdl, walkPos_append]
  rcases isMixedPos_cases hmix with h | h | h | h <;> rw [h] <;> fin_cases k <;> decide

private lemma leftCrossingsFrom_extendSuffix {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos)
    (k : Fin 4) :
    leftCrossingsFrom pos (extendSuffix pos k) =
      (if isLeftEdgeStep pos (outerReturnStep pos) then 1 else 0) +
        (if k = 0 ∨ k = 1 then 2 else 0) := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;> fin_cases k <;> decide

/-- Number of left-edge crossings of `extendPath k ρ` compared to `ρ ∈ excursionPaths l`:
increases by `2` when the center walker moves left (`k = 0, 1`) and is unchanged when the center
walker moves right (`k = 2, 3`). -/
theorem leftCrossings_extendPath {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l)
    (k : Fin 4) :
    leftCrossings (extendPath k ρ) =
      if k = 0 ∨ k = 1 then leftCrossings ρ + 2 else leftCrossings ρ := by
  have hmix := excursionPath_dropLast_isMixedPos hρ
  have hρ_left : leftCrossings ρ =
      leftCrossings ρ.dropLast +
        if isLeftEdgeStep (walkPos ρ.dropLast) (outerReturnStep (walkPos ρ.dropLast)) then 1
        else 0 := by
    conv_lhs => rw [← List.dropLast_append_getLast (excursionPath_ne_nil hρ)]
    rw [leftCrossings_append, excursionPath_getLast_eq hρ]
    simp [leftCrossingsFrom_cons, leftCrossingsFrom_nil]
  rw [extendPath_def, leftCrossings_append, leftCrossingsFrom_extendSuffix hmix k, hρ_left]
  split_ifs <;> omega

/-- Final left-edge weight proportion of `extendPath k ρ` for `ρ ∈ excursionPaths l`. -/
theorem pathRatio_extendPath (a b : ℕ) {l : ℕ} {ρ : List SegmentStep}
    (hρ : ρ ∈ excursionPaths l) (k : Fin 4) :
    pathRatio a b (extendPath k ρ) =
      if k = 0 ∨ k = 1 then
        ((a : ℝ) + leftCrossings ρ + 2) / ((a : ℝ) + b + 2 * l + 2)
      else
        ((a : ℝ) + leftCrossings ρ) / ((a : ℝ) + b + 2 * l + 2) := by
  rw [pathRatio_def, leftCrossings_extendPath hρ k, extendPath_length hρ k]
  split_ifs <;> push_cast <;> ring

private lemma stepProb_outerReturn {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) (wL wR : ℕ) :
    stepProb pos wL wR (outerReturnStep pos) = 1 / 2 := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;>
    simp [stepProb_def, outerReturnStep_def, SegmentStep.ofWalker_def,
      stepValid_def, applyStep_def]

private lemma pathProbFrom_extendSuffix {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos)
    (wL wR : ℕ) (k : Fin 4) :
    pathProbFrom pos wL wR (extendSuffix pos k) =
      (1 / 8 : ℝ) *
        (if k = 0 ∨ k = 1 then (wL : ℝ) / ((wL : ℝ) + wR)
         else (wR : ℝ) / ((wL : ℝ) + wR)) := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;>
    fin_cases k <;>
    simp only [extendSuffix_def, outerReturnStep_def, SegmentStep.ofWalker_def,
      pathProbFrom_cons, pathProbFrom_nil, stepProb_def, stepValid_def, applyStep_def,
      isLeftEdgeStep_def] <;>
    norm_num <;>
    ring

private lemma isLeftEdgeStep_outerReturn_eq {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) :
    isLeftEdgeStep pos (outerReturnStep pos) = (pos 0 == -1 || pos 1 == -1) := by
  rcases isMixedPos_cases hmix with rfl | rfl | rfl | rfl <;> decide

/-- Exact path probability formula for `extendPath k ρ` compared to `ρ ∈ excursionPaths l`,
covering both cases `isOuterLeft ρ = true` and `isOuterLeft ρ = false`. -/
theorem pathProb_extendPath (a b : ℕ) {l : ℕ} {ρ : List SegmentStep}
    (hρ : ρ ∈ excursionPaths l) (k : Fin 4) :
    pathProb a b (extendPath k ρ) =
      pathProb a b ρ * (1 / 4 : ℝ) *
        if isOuterLeft ρ then
          if k = 0 ∨ k = 1 then
            ((a : ℝ) + leftCrossings ρ - 1) / ((a : ℝ) + b + 2 * l - 1)
          else
            ((b : ℝ) + 2 * l - leftCrossings ρ) / ((a : ℝ) + b + 2 * l - 1)
        else
          if k = 0 ∨ k = 1 then
            ((a : ℝ) + leftCrossings ρ) / ((a : ℝ) + b + 2 * l - 1)
          else
            ((b : ℝ) + 2 * l - leftCrossings ρ - 1) / ((a : ℝ) + b + 2 * l - 1) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨hl, hlen, hval, _, _⟩
  have hne := excursionPath_ne_nil hρ
  have hmix := excursionPath_dropLast_isMixedPos hρ
  have hdl_val : allStepsValid ρ.dropLast = true := by
    rw [List.dropLast_eq_take]; exact allStepsValid_take hval (ρ.length - 1)
  have hdl_len : ρ.dropLast.length = 2 * l - 1 := by rw [List.length_dropLast, hlen]
  have hle_dl : leftCrossings ρ.dropLast ≤ 2 * l - 1 :=
    hdl_len ▸ leftCrossings_le_length ρ.dropLast
  set wL := a + leftCrossings ρ.dropLast
  set wR := b + (ρ.dropLast.length - leftCrossings ρ.dropLast)
  have hprob_ρ : pathProb a b ρ = pathProb a b ρ.dropLast * (1 / 2 : ℝ) := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [pathProb_append hdl_val, excursionPath_getLast_eq hρ, pathProbFrom_cons,
      pathProbFrom_nil, mul_one, stepProb_outerReturn hmix]
  have hprob_ext : pathProb a b (extendPath k ρ) =
      pathProb a b ρ * (1 / 4 : ℝ) *
        (if k = 0 ∨ k = 1 then (wL : ℝ) / ((wL : ℝ) + wR)
         else (wR : ℝ) / ((wL : ℝ) + wR)) := by
    rw [extendPath_def, pathProb_append hdl_val, pathProbFrom_extendSuffix hmix wL wR k, hprob_ρ]
    ring
  have hsum : (wL : ℝ) + (wR : ℝ) = (a : ℝ) + b + 2 * l - 1 := by
    have hnat : wL + wR = a + b + (2 * l - 1) := by dsimp [wL, wR]; rw [hdl_len]; omega
    have hcast : ((wL + wR : ℕ) : ℝ) = ((a + b + (2 * l - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (show 1 ≤ 2 * l by omega)] at hcast
    linarith
  have hd_rel : leftCrossings ρ =
      leftCrossings ρ.dropLast + if isOuterLeft ρ then 1 else 0 := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [leftCrossings_append, excursionPath_getLast_eq hρ, leftCrossingsFrom_cons,
      leftCrossingsFrom_nil, Nat.add_zero, isLeftEdgeStep_outerReturn_eq hmix]
    rfl
  rw [hprob_ext, hsum]
  congr 1
  cases hout : isOuterLeft ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd_eq : leftCrossings ρ = leftCrossings ρ.dropLast := by simpa [hout] using hd_rel
    have hwL : (wL : ℝ) = (a : ℝ) + leftCrossings ρ := by
      dsimp [wL]; rw [hd_eq]; push_cast; ring
    have hwR : (wR : ℝ) = (b : ℝ) + 2 * l - leftCrossings ρ - 1 := by
      have h1 : leftCrossings ρ ≤ 2 * l - 1 := hd_eq ▸ hle_dl
      have hcast : (wR : ℝ) = ((b + (2 * l - 1 - leftCrossings ρ) : ℕ) : ℝ) := by
        exact_mod_cast show wR = b + (2 * l - 1 - leftCrossings ρ) by
          dsimp [wR]; rw [hdl_len, hd_eq]
      rw [hcast, Nat.cast_add, Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ 2 * l by omega)]
      push_cast; ring
    split_ifs
    · rw [hwL]
    · rw [hwR]
  · simp only [↓reduceIte]
    have hd_eq : leftCrossings ρ = leftCrossings ρ.dropLast + 1 := by simpa [hout] using hd_rel
    have hwL : (wL : ℝ) = (a : ℝ) + leftCrossings ρ - 1 := by
      dsimp [wL]; rw [hd_eq]; push_cast; ring
    have hwR : (wR : ℝ) = (b : ℝ) + 2 * l - leftCrossings ρ := by
      have hle : leftCrossings ρ ≤ 2 * l := by omega
      have hcast : (wR : ℝ) = ((b + (2 * l - leftCrossings ρ) : ℕ) : ℝ) := by
        exact_mod_cast show wR = b + (2 * l - leftCrossings ρ) by
          dsimp [wR]; rw [hdl_len]; omega
      rw [hcast, Nat.cast_add, Nat.cast_sub hle]
      push_cast; ring
    split_ifs
    · rw [hwL]
    · rw [hwR]

/-! ### Excursion expectations, coupled recursion, and closed-form solution -/

/-- Weighted expectation of the final left-edge weight proportion over excursions of length $2l$:
$\mathbb{E}_{a, b, l} = \sum_{\rho \in \mathrm{Path}_{2l}} \mathbb{P}_{\rho, a, b}
f_{\rho, a, b}$. -/
noncomputable def pathExpectation (a b l : ℕ) : ℝ :=
  ∑ ρ ∈ excursionPaths l, pathProb a b ρ * pathRatio a b ρ

lemma pathExpectation_def (a b l : ℕ) :
    pathExpectation a b l = ∑ ρ ∈ excursionPaths l, pathProb a b ρ * pathRatio a b ρ := by rfl

/-- Probability $q_{a, b, l}$ that an excursion has length $2l$ and its final returning walker
comes from the left vertex $-1$. -/
noncomputable def pathLeftLastProb (a b l : ℕ) : ℝ :=
  ∑ ρ ∈ excursionPaths l, if isOuterLeft ρ then pathProb a b ρ else 0

lemma pathLeftLastProb_def (a b l : ℕ) :
    pathLeftLastProb a b l =
      ∑ ρ ∈ excursionPaths l, if isOuterLeft ρ then pathProb a b ρ else 0 := by rfl

/-- Total probability $\sum_{\rho \in \mathrm{Path}_{2l}} \mathbb{P}_{\rho, a, b}$ that the two
walkers return together to `(0, 0)` for the first time after $2l$ steps. -/
noncomputable def pathReturnProb (a b l : ℕ) : ℝ :=
  ∑ ρ ∈ excursionPaths l, pathProb a b ρ

lemma pathReturnProb_def (a b l : ℕ) :
    pathReturnProb a b l = ∑ ρ ∈ excursionPaths l, pathProb a b ρ := by rfl

/-- First coupled recursion equation for $\mathbb{E}_{a, b, l+1}$ in terms of
$\mathbb{E}_{a, b, l}$ and $q_{a, b, l}$ (`1 ≤ l`). -/
theorem pathExpectation_succ (a b : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    pathExpectation a b (l + 1) =
      (1 / 2 : ℝ) * pathExpectation a b l +
        1 / (((a : ℝ) + b + 2 * l - 1) * ((a : ℝ) + b + 2 * l + 2)) *
          (pathExpectation a b l - pathLeftLastProb a b l) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have ha := Nat.cast_nonneg (α := ℝ) a
  have hb := Nat.cast_nonneg (α := ℝ) b
  have hS1 : ((a : ℝ) + b + 2 * l - 1) ≠ 0 := by linarith
  have hS0 : ((a : ℝ) + b + 2 * l) ≠ 0 := by linarith
  have hS2 : ((a : ℝ) + b + 2 * l + 2) ≠ 0 := by linarith
  simp only [pathExpectation_def, pathLeftLastProb_def]
  rw [sum_excursionPaths_succ hl, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hlen : ρ.length = 2 * l :=
    ((isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ)).2.1
  rw [Fin.sum_univ_four]
  simp only [pathProb_extendPath a b hρ, pathRatio_extendPath a b hρ, pathRatio_def, hlen,
    Nat.cast_mul, Nat.cast_ofNat]
  cases isOuterLeft ρ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, or_false, or_true, Fin.isValue, Fin.reduceEq] <;>
    field_simp <;> ring

/-- Second coupled recursion equation for $q_{a, b, l+1}$ in terms of $q_{a, b, l}$ and
$\mathbb{E}_{a, b, l}$ (`1 ≤ l`). -/
theorem pathLeftLastProb_succ (a b : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    pathLeftLastProb a b (l + 1) =
      (1 / 2 : ℝ) * pathLeftLastProb a b l +
        (1 / 4 : ℝ) * (((a : ℝ) + b + 2 * l) / ((a : ℝ) + b + 2 * l - 1)) *
          (pathExpectation a b l - pathLeftLastProb a b l) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have ha := Nat.cast_nonneg (α := ℝ) a
  have hb := Nat.cast_nonneg (α := ℝ) b
  have hS1 : ((a : ℝ) + b + 2 * l - 1) ≠ 0 := by linarith
  have hS0 : ((a : ℝ) + b + 2 * l) ≠ 0 := by linarith
  simp only [pathLeftLastProb_def, pathExpectation_def]
  rw [sum_excursionPaths_succ hl, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hlen : ρ.length = 2 * l :=
    ((isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ)).2.1
  rw [Fin.sum_univ_four]
  simp only [isOuterLeft_extendPath hρ, pathProb_extendPath a b hρ, pathRatio_def, hlen,
    Nat.cast_mul, Nat.cast_ofNat]
  cases isOuterLeft ρ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, or_false, or_true, Fin.isValue, Fin.reduceEq] <;>
    field_simp <;> ring

/-- Recursion for the total excursion-length probability: each additional pair of steps multiplies
the return probability by `1 / 2` (`1 ≤ l`). -/
theorem pathReturnProb_succ (a b : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    pathReturnProb a b (l + 1) = (1 / 2 : ℝ) * pathReturnProb a b l := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hS1 : ((a : ℝ) + b + 2 * l - 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  simp only [pathReturnProb_def]
  rw [sum_excursionPaths_succ hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [Fin.sum_univ_four]
  simp only [pathProb_extendPath a b hρ]
  cases isOuterLeft ρ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, or_false, or_true, Fin.isValue, Fin.reduceEq] <;>
    field_simp <;> ring

/-- Explicit enumeration of the four excursion paths of length $2$. -/
theorem excursionPaths_one :
    excursionPaths 1 =
      {[.w1Left, .w1Right], [.w1Right, .w1Left], [.w2Left, .w2Right], [.w2Right, .w2Left]} := by
  ext ρ
  simp only [mem_excursionPaths, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> decide⟩
  intro h
  have hlen : ρ.length = 2 := ((isExcursionPath_eq_true_iff 1 ρ).mp h).2.1
  cases ρ with
  | nil => simp at hlen
  | cons s₁ t₁ =>
    cases t₁ with
    | nil => simp at hlen
    | cons s₂ t₂ =>
      cases t₂ with
      | cons s₃ t₃ => simp at hlen
      | nil =>
        cases s₁ <;> cases s₂ <;> first | (simp; done) | (exfalso; exact absurd h (by decide))

private lemma pathProb_len_two (a b : ℕ) :
    pathProb a b [.w1Left, .w1Right] = (1 / 4 : ℝ) * ((a : ℝ) / ((a : ℝ) + b)) ∧
      pathProb a b [.w1Right, .w1Left] = (1 / 4 : ℝ) * ((b : ℝ) / ((a : ℝ) + b)) ∧
      pathProb a b [.w2Left, .w2Right] = (1 / 4 : ℝ) * ((a : ℝ) / ((a : ℝ) + b)) ∧
      pathProb a b [.w2Right, .w2Left] = (1 / 4 : ℝ) * ((b : ℝ) / ((a : ℝ) + b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pathProb_def, pathProbFrom_cons, pathProbFrom_nil, stepProb_def, stepValid_def,
      applyStep_def, isLeftEdgeStep_def, SegmentStep.walker_w1Left, SegmentStep.walker_w1Right,
      SegmentStep.walker_w2Left, SegmentStep.walker_w2Right, SegmentStep.stepDelta_w1Left,
      SegmentStep.stepDelta_w1Right, SegmentStep.stepDelta_w2Left,
      SegmentStep.stepDelta_w2Right] <;>
    norm_num <;> ring

private lemma pathRatio_len_two (a b : ℕ) :
    pathRatio a b [.w1Left, .w1Right] = ((a : ℝ) + 2) / ((a : ℝ) + b + 2) ∧
      pathRatio a b [.w1Right, .w1Left] = (a : ℝ) / ((a : ℝ) + b + 2) ∧
      pathRatio a b [.w2Left, .w2Right] = ((a : ℝ) + 2) / ((a : ℝ) + b + 2) ∧
      pathRatio a b [.w2Right, .w2Left] = (a : ℝ) / ((a : ℝ) + b + 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pathRatio_def, leftCrossings_def, leftCrossingsFrom_cons, leftCrossingsFrom_nil,
      isLeftEdgeStep_def, applyStep_def, List.length_cons, List.length_nil,
      SegmentStep.walker_w1Left, SegmentStep.walker_w1Right, SegmentStep.walker_w2Left,
      SegmentStep.walker_w2Right, SegmentStep.stepDelta_w1Left, SegmentStep.stepDelta_w1Right,
      SegmentStep.stepDelta_w2Left, SegmentStep.stepDelta_w2Right] <;>
    norm_num

private lemma pathExpectation_and_leftLastProb_one {a b : ℕ} (hab : 0 < a + b) :
    pathExpectation a b 1 = (1 / 2 : ℝ) * ((a : ℝ) / ((a : ℝ) + b)) ∧
      pathLeftLastProb a b 1 = (1 / 2 : ℝ) * ((a : ℝ) / ((a : ℝ) + b)) := by
  have hab' : ((a : ℝ) + b) ≠ 0 := by
    have : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast hab
    push_cast at this; linarith
  have hab2 : ((a : ℝ) + b + 2) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  rcases pathProb_len_two a b with ⟨hp1, hp2, hp3, hp4⟩
  rcases pathRatio_len_two a b with ⟨hr1, hr2, hr3, hr4⟩
  have hl1 : isOuterLeft [.w1Left, .w1Right] = true := by decide
  have hl2 : isOuterLeft [.w1Right, .w1Left] = false := by decide
  have hl3 : isOuterLeft [.w2Left, .w2Right] = true := by decide
  have hl4 : isOuterLeft [.w2Right, .w2Left] = false := by decide
  constructor
  · simp only [pathExpectation_def, excursionPaths_one]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hp2, hp3, hp4,
      hr1, hr2, hr3, hr4]
    field_simp; ring
  · simp only [pathLeftLastProb_def, excursionPaths_one]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hl1, hl2, hl3, hl4, hp1, hp3]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]; ring

private lemma pathExpectation_and_leftLastProb_eq {a b l : ℕ} (hab : 0 < a + b) (hl : 1 ≤ l) :
    pathExpectation a b l = (1 / 2 : ℝ) ^ l * ((a : ℝ) / ((a : ℝ) + b)) ∧
      pathLeftLastProb a b l = (1 / 2 : ℝ) ^ l * ((a : ℝ) / ((a : ℝ) + b)) := by
  induction l, hl using Nat.le_induction with
  | base => simpa [pow_one] using pathExpectation_and_leftLastProb_one hab
  | succ k hk ih =>
    rcases ih with ⟨ihE, ihq⟩
    have hdiff : pathExpectation a b k - pathLeftLastProb a b k = 0 := by rw [ihE, ihq, sub_self]
    exact ⟨by rw [pathExpectation_succ a b hk, hdiff, mul_zero, add_zero, ihE]; ring,
      by rw [pathLeftLastProb_succ a b hk, hdiff, mul_zero, add_zero, ihq]; ring⟩

/-- Closed-form solution for the weighted excursion expectation:
$\mathbb{E}_{a, b, l} = 2^{-l} \frac{a}{a + b}$ for all `0 < a + b` and `1 ≤ l`. -/
theorem pathExpectation_eq {a b l : ℕ} (hab : 0 < a + b) (hl : 1 ≤ l) :
    pathExpectation a b l = (1 / 2 : ℝ) ^ l * ((a : ℝ) / ((a : ℝ) + b)) :=
  (pathExpectation_and_leftLastProb_eq hab hl).1

/-- Closed-form solution for the left-return excursion probability:
$q_{a, b, l} = 2^{-l} \frac{a}{a + b}$ for all `0 < a + b` and `1 ≤ l`. -/
theorem pathLeftLastProb_eq {a b l : ℕ} (hab : 0 < a + b) (hl : 1 ≤ l) :
    pathLeftLastProb a b l = (1 / 2 : ℝ) ^ l * ((a : ℝ) / ((a : ℝ) + b)) :=
  (pathExpectation_and_leftLastProb_eq hab hl).2

/-- Closed-form solution for the total probability of an excursion of length $2l$:
$\sum_{\rho \in \mathrm{Path}_{2l}} \mathbb{P}_{\rho, a, b} = 2^{-l}$ for all `0 < a + b` and
`1 ≤ l`. -/
theorem pathReturnProb_eq {a b l : ℕ} (hab : 0 < a + b) (hl : 1 ≤ l) :
    pathReturnProb a b l = (1 / 2 : ℝ) ^ l := by
  have hab' : ((a : ℝ) + b) ≠ 0 := by
    have : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast hab
    push_cast at this; linarith
  induction l, hl using Nat.le_induction with
  | base =>
    rcases pathProb_len_two a b with ⟨hp1, hp2, hp3, hp4⟩
    simp only [pathReturnProb_def, excursionPaths_one, pow_one]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hp2, hp3, hp4]
    field_simp; ring
  | succ k hk ih =>
    rw [pathReturnProb_succ a b hk, ih]; ring

end

end Papers.arxiv_2311_08796
