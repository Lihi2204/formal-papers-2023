/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v1), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.InitialHeuristics.TwoByTwo

import Mathlib.Tactic.Linarith

/-!
# Matheuristic Stage C: GRASP Pattern Selection and Randomized Two-by-Two

Formalization of the GRASP candidate-list construction, unpacked sub-instance reduction, and
randomized Two-by-Two heuristic from Section 7 (`sn-article.tex:528-536`) of da Silva, Borges, and
Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem*
(`arXiv:2310.04471v1`), verified under standard Lean axioms:

1. **GRASP pattern selection (`graspCandSize`, `graspSupport`, `graspTopCands`,
   `graspAddCandidates`, `graspBuild`)**: candidate-list cardinality bounds, `PartialBinsInv`
   preservation, and termination (`graspBuild_step_dec`, `graspBuild_disjoint_all`).
2. **Sub-instance & randomized Two-by-Two (`subInstance`, `isPattern_map_val`,
   `randTwoByTwoBestMove`, `randTwoByTwoFillBin`, `randTwoByTwoBins`, `randTwoByTwoPacking`)**:
   greedy optimality at index `0` (`randTwoByTwoBestMove_greedy_min`), `PackInv` invariance, and
   single-pattern bin count (`randTwoByTwoPacking_singlePattern_length`).
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section StageCGrasp

/-- Candidate list size `⌈α · n⌉` for GRASP restricted candidate lists (`sn-article.tex:530`). -/
@[expose] noncomputable def graspCandSize (α : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (α * (n : ℝ))

/-- Definitional formula for `graspCandSize`. -/
theorem graspCandSize_def (α : ℝ) (n : ℕ) :
    graspCandSize α n = Nat.ceil (α * (n : ℝ)) :=
  rfl

/-- For `0 < α < 1` and `n > 0`, `1 ≤ graspCandSize α n ≤ n`. -/
theorem graspCandSize_bounds {α : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < n) :
    1 ≤ graspCandSize α n ∧ graspCandSize α n ≤ n := by
  rw [graspCandSize_def]
  have hpos : 0 < α * (n : ℝ) := mul_pos hα0 (Nat.cast_pos.mpr hn)
  have hle : α * (n : ℝ) ≤ (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact ⟨Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos), Nat.ceil_le.mpr hle⟩

/-- Positive-weight pattern support `S* = {p ∈ pool | λ*_p > 0}` (`sn-article.tex:530`). -/
noncomputable def graspSupport {ι : Type*} (pool : Finset (Finset ι)) (lam : Finset ι → ℝ) :
    Finset (Finset ι) := by
  classical
  exact pool.filter fun B ↦ 0 < lam B

/-- Membership characterization of `graspSupport`. -/
@[simp]
theorem mem_graspSupport {ι : Type*} {pool : Finset (Finset ι)} {lam : Finset ι → ℝ}
    {B : Finset ι} :
    B ∈ graspSupport pool lam ↔ B ∈ pool ∧ 0 < lam B := by
  classical
  rw [graspSupport, Finset.mem_filter]

/-- Top-`⌈α · |S*|⌉` candidate patterns in `S*` sorted by non-increasing `lam B`
(`sn-article.tex:530`). -/
noncomputable def graspTopCands {ι : Type*} (Sstar : Finset (Finset ι)) (lam : Finset ι → ℝ)
    (α : ℝ) : List (Finset ι) := by
  classical
  exact (Sstar.toList.mergeSort fun A B ↦ decide (lam B ≤ lam A)).take
    (graspCandSize α Sstar.card)

private lemma mergeSort_ge_pairwise {α : Type*} (f : α → ℝ) (L : List α) :
    (L.mergeSort fun a b ↦ by classical exact decide (f b ≤ f a)).Pairwise fun a b ↦
      f b ≤ f a := by
  classical
  refine (List.pairwise_mergeSort ?_ ?_ L).imp fun h ↦ decide_eq_true_eq.mp h
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hbc hab
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (f b) (f a)

private lemma mergeSort_le_pairwise {α : Type*} (f : α → ℝ) (L : List α) :
    (L.mergeSort fun a b ↦ by classical exact decide (f a ≤ f b)).Pairwise fun a b ↦
      f a ≤ f b := by
  classical
  refine (List.pairwise_mergeSort ?_ ?_ L).imp fun h ↦ decide_eq_true_eq.mp h
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hab hbc
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (f a) (f b)

/-- Every pattern in `graspTopCands Sstar lam α` belongs to `Sstar`. -/
theorem graspTopCands_subset {ι : Type*} {Sstar : Finset (Finset ι)} {lam : Finset ι → ℝ}
    {α : ℝ} {B : Finset ι} (hB : B ∈ graspTopCands Sstar lam α) : B ∈ Sstar := by
  classical
  rw [graspTopCands] at hB
  exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).subset (List.mem_of_mem_take hB))

/-- For `0 < α < 1` and nonempty `Sstar`, `graspTopCands` has exact length
`graspCandSize α Sstar.card ≥ 1`. -/
theorem graspTopCands_length {ι : Type*} {Sstar : Finset (Finset ι)} {lam : Finset ι → ℝ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hne : Sstar.Nonempty) :
    (graspTopCands Sstar lam α).length = graspCandSize α Sstar.card ∧
      1 ≤ (graspTopCands Sstar lam α).length := by
  classical
  have hbounds := graspCandSize_bounds hα0 hα1 (Finset.card_pos.mpr hne)
  have hlen : (Sstar.toList.mergeSort fun A B ↦ decide (lam B ≤ lam A)).length = Sstar.card := by
    rw [List.length_mergeSort, Finset.length_toList]
  rw [graspTopCands, List.length_take, hlen, Nat.min_eq_left hbounds.2]
  exact ⟨rfl, hbounds.1⟩

/-- Every pattern in `graspTopCands Sstar lam α` has `lam`-weight at least that of every pattern
in `Sstar` outside `graspTopCands Sstar lam α`. -/
theorem graspTopCands_ge_rest {ι : Type*} {Sstar : Finset (Finset ι)} {lam : Finset ι → ℝ}
    {α : ℝ} {A B : Finset ι} (hA : A ∈ graspTopCands Sstar lam α) (hB : B ∈ Sstar)
    (hBnot : B ∉ graspTopCands Sstar lam α) : lam B ≤ lam A := by
  classical
  let sorted := Sstar.toList.mergeSort fun X Y ↦ decide (lam Y ≤ lam X)
  have hpw : sorted.Pairwise fun X Y ↦ lam Y ≤ lam X := mergeSort_ge_pairwise lam Sstar.toList
  have hsplit : sorted.take (graspCandSize α Sstar.card) ++
      sorted.drop (graspCandSize α Sstar.card) = sorted := List.take_append_drop _ _
  have hBmem : B ∈ sorted := (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr hB)
  rw [← hsplit, List.mem_append] at hBmem
  have hBdrop : B ∈ sorted.drop (graspCandSize α Sstar.card) := hBmem.resolve_left hBnot
  rw [← hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 A hA B hBdrop

/-- Disjoint partial-solution invariant for GRASP (`F_part`). -/
@[expose] def PartialBinsInv {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (F_part : List (Finset ι)) : Prop :=
  (∀ B ∈ F_part, B.Nonempty ∧ inst.IsPattern B) ∧ F_part.Pairwise Disjoint

/-- The empty partial bin list satisfies `PartialBinsInv`. -/
theorem partialBinsInv_nil {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    PartialBinsInv inst [] :=
  ⟨by simp, List.Pairwise.nil⟩

/-- Set of items covered by a partial list of bins `F_part`. -/
@[expose] def partialCovered {ι : Type*} [DecidableEq ι] (F_part : List (Finset ι)) : Finset ι :=
  F_part.foldr (· ∪ ·) ∅

/-- Membership characterization of `partialCovered F_part`. -/
theorem mem_partialCovered {ι : Type*} [DecidableEq ι] {F_part : List (Finset ι)} {x : ι} :
    x ∈ partialCovered F_part ↔ ∃ B ∈ F_part, x ∈ B := by
  induction F_part with
  | nil => simp [partialCovered]
  | cons A rest ih =>
    simp only [partialCovered, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- Scan an ordering `ord` of candidate patterns, greedily appending every valid nonempty pattern
disjoint from all bins already in `F_part` (`sn-article.tex:530`). -/
noncomputable def graspAddCandidates {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    List (Finset ι) → List (Finset ι) → List (Finset ι)
  | F_part, [] => F_part
  | F_part, B :: rest => by
    classical
    exact if B.Nonempty ∧ inst.IsPattern B ∧ ∀ P ∈ F_part, Disjoint B P then
      graspAddCandidates inst (F_part ++ [B]) rest
    else graspAddCandidates inst F_part rest

/-- `graspAddCandidates` preserves `PartialBinsInv`. -/
theorem graspAddCandidates_inv {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    ∀ (ord F_part : List (Finset ι)), PartialBinsInv inst F_part →
      PartialBinsInv inst (graspAddCandidates inst F_part ord)
  | [], F_part, hinv => by
    rw [graspAddCandidates]
    exact hinv
  | B :: rest, F_part, hinv => by
    classical
    rw [graspAddCandidates]
    split_ifs with hc
    · refine graspAddCandidates_inv inst rest (F_part ++ [B]) ⟨?_, ?_⟩
      · intro X hX
        rcases List.mem_append.mp hX with hF | hB
        · exact hinv.1 X hF
        · rw [List.mem_singleton] at hB
          exact hB ▸ ⟨hc.1, hc.2.1⟩
      · rw [List.pairwise_append]
        refine ⟨hinv.2, List.pairwise_singleton _ _, fun P hP Q hQ ↦ ?_⟩
        rw [List.mem_singleton] at hQ
        exact hQ ▸ (hc.2.2 P hP).symm
    · exact graspAddCandidates_inv inst rest F_part hinv

/-- Every bin in `graspAddCandidates inst F_part ord` comes from `F_part` or `ord`. -/
theorem graspAddCandidates_mem {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    ∀ (ord F_part : List (Finset ι)) {B : Finset ι},
      B ∈ graspAddCandidates inst F_part ord → B ∈ F_part ∨ B ∈ ord
  | [], _, _, hB => by
    rw [graspAddCandidates] at hB
    exact Or.inl hB
  | C :: rest, F_part, B, hB => by
    classical
    rw [graspAddCandidates] at hB
    split_ifs at hB with hc
    · rcases graspAddCandidates_mem inst rest (F_part ++ [C]) hB with h1 | h2
      · rcases List.mem_append.mp h1 with hF | hC
        · exact Or.inl hF
        · rw [List.mem_singleton] at hC
          exact Or.inr (hC ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem C h2)
    · rcases graspAddCandidates_mem inst rest F_part hB with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem C h2)

/-- Every bin previously in `F_part` remains in `graspAddCandidates inst F_part ord`. -/
theorem graspAddCandidates_subset {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    ∀ (ord F_part : List (Finset ι)) {B : Finset ι},
      B ∈ F_part → B ∈ graspAddCandidates inst F_part ord
  | [], _, _, hB => by
    rw [graspAddCandidates]
    exact hB
  | C :: rest, F_part, _, hB => by
    classical
    rw [graspAddCandidates]
    split_ifs
    · exact graspAddCandidates_subset inst rest (F_part ++ [C])
        (List.mem_append.mpr (Or.inl hB))
    · exact graspAddCandidates_subset inst rest F_part hB

/-- Iterative GRASP pattern-selection phase (`sn-article.tex:530`): repeatedly extracts the
top-`α` candidate list `L` from `Sstar`, applies `orderCands L`, inserts disjoint valid patterns
into `F_part`, and removes `L` from `Sstar` until termination. -/
noncomputable def graspBuild {ι κ : Type*} [Fintype ι] [DecidableEq ι] (inst : CBPPInstance ι κ)
    (orderCands : List (Finset ι) → List (Finset ι))
    (lam : Finset ι → ℝ) (α : ℝ)
    (F_part : List (Finset ι)) (Sstar : Finset (Finset ι)) : List (Finset ι) :=
  if _hne : Sstar.Nonempty then
    let L := graspTopCands Sstar lam α
    let Snext := Sstar \ L.toFinset
    if _hdec : Snext.card < Sstar.card then
      graspBuild inst orderCands lam α (graspAddCandidates inst F_part (orderCands L)) Snext
    else F_part
  else F_part
termination_by Sstar.card
decreasing_by exact _hdec

/-- For `0 < α < 1` and nonempty `Sstar`, removing `graspTopCands Sstar lam α` strictly decreases
`Sstar.card`, so `graspBuild` always progresses until `Sstar = ∅`. -/
theorem graspBuild_step_dec {ι : Type*} [DecidableEq ι] {Sstar : Finset (Finset ι)}
    {lam : Finset ι → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hne : Sstar.Nonempty) :
    (Sstar \ (graspTopCands Sstar lam α).toFinset).card < Sstar.card := by
  have hlen := (graspTopCands_length (lam := lam) hα0 hα1 hne).2
  have hneL : graspTopCands Sstar lam α ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hneL
  have hBS : B ∈ Sstar := graspTopCands_subset hB
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
  have hnot : B ∉ Sstar \ (graspTopCands Sstar lam α).toFinset :=
    fun hm ↦ (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hB)
  rw [heq] at hnot
  exact hnot hBS

/-- `graspBuild` preserves `PartialBinsInv`. -/
theorem graspBuild_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι] (inst : CBPPInstance ι κ)
    (orderCands : List (Finset ι) → List (Finset ι))
    (lam : Finset ι → ℝ) (α : ℝ) :
    ∀ (Sstar : Finset (Finset ι)) (F_part : List (Finset ι)),
      PartialBinsInv inst F_part →
        PartialBinsInv inst (graspBuild inst orderCands lam α F_part Sstar) := by
  intro Sstar F_part hinv
  rw [graspBuild]
  split_ifs with hne
  · dsimp only
    split_ifs with hdec
    · exact graspBuild_inv inst orderCands lam α _ _
        (graspAddCandidates_inv inst _ F_part hinv)
    · exact hinv
  · exact hinv
termination_by Sstar _ _ => Sstar.card
decreasing_by exact hdec

/-- When `orderCands` permutes each candidate list, every bin in `graspBuild` comes from `F_part`
or `Sstar`. -/
theorem graspBuild_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι] (inst : CBPPInstance ι κ)
    (orderCands : List (Finset ι) → List (Finset ι))
    (hperm : ∀ L, (orderCands L).Perm L) (lam : Finset ι → ℝ) (α : ℝ) :
    ∀ (Sstar : Finset (Finset ι)) (F_part : List (Finset ι)) {B : Finset ι},
      B ∈ graspBuild inst orderCands lam α F_part Sstar → B ∈ F_part ∨ B ∈ Sstar := by
  intro Sstar F_part B hB
  rw [graspBuild] at hB
  split_ifs at hB with hne
  · dsimp only at hB
    split_ifs at hB with hdec
    · rcases graspBuild_mem inst orderCands hperm lam α _ _ hB with h1 | h2
      · rcases graspAddCandidates_mem inst _ F_part h1 with hF | hord
        · exact Or.inl hF
        · exact Or.inr (graspTopCands_subset ((hperm _).subset hord))
      · exact Or.inr (Finset.sdiff_subset h2)
    · exact Or.inl hB
  · exact Or.inl hB
termination_by Sstar _ _ _ => Sstar.card
decreasing_by exact hdec

private lemma graspBuild_subset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (orderCands : List (Finset ι) → List (Finset ι))
    (lam : Finset ι → ℝ) (α : ℝ) :
    ∀ (Sstar : Finset (Finset ι)) (F_part : List (Finset ι)) {B : Finset ι},
      B ∈ F_part → B ∈ graspBuild inst orderCands lam α F_part Sstar := by
  intro Sstar F_part B hB
  rw [graspBuild]
  split_ifs with hne
  · dsimp only
    split_ifs with hdec
    · exact graspBuild_subset inst orderCands lam α _ _
        (graspAddCandidates_subset inst _ F_part hB)
    · exact hB
  · exact hB
termination_by Sstar _ _ _ => Sstar.card
decreasing_by exact hdec

/-- Every pairwise-disjoint collection of valid nonempty patterns in `Sstar` disjoint from
`F_part` is completely inserted into `graspBuild inst id lam α F_part Sstar`. -/
theorem graspBuild_disjoint_all {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : Finset ι → ℝ) :
    ∀ (Sstar : Finset (Finset ι)) (F_part : List (Finset ι)),
      (∀ B ∈ Sstar, B.Nonempty ∧ inst.IsPattern B) →
      (∀ A ∈ Sstar, ∀ B ∈ Sstar, A ≠ B → Disjoint A B) →
      (∀ B ∈ Sstar, ∀ P ∈ F_part, Disjoint B P) →
      ∀ B ∈ Sstar, B ∈ graspBuild inst id lam α F_part Sstar := by
  intro Sstar F_part hSvalid hSdisj hSF B hBS
  rw [graspBuild]
  have hne : Sstar.Nonempty := ⟨B, hBS⟩
  have hdec : (Sstar \ (graspTopCands Sstar lam α).toFinset).card < Sstar.card :=
    graspBuild_step_dec hα0 hα1 hne
  rw [dite_eq_left hne, dite_eq_left hdec]
  let L := graspTopCands Sstar lam α
  have hadd_in : ∀ (ord F : List (Finset ι)),
      (∀ X ∈ ord, X ∈ Sstar) →
      (∀ X ∈ ord, ∀ P ∈ F, Disjoint X P) →
      ord.Nodup →
      ∀ X ∈ ord, X ∈ graspAddCandidates inst F ord := by
    intro ord
    induction ord with
    | nil => intro _ _ _ _ _ hX; simp at hX
    | cons C rest ih =>
      intro F hsub hdisjF hnd X hX
      classical
      rw [graspAddCandidates]
      have hCS : C ∈ Sstar := hsub C List.mem_cons_self
      have hcond : C.Nonempty ∧ inst.IsPattern C ∧ ∀ P ∈ F, Disjoint C P :=
        ⟨(hSvalid C hCS).1, (hSvalid C hCS).2, hdisjF C List.mem_cons_self⟩
      split_ifs
      rcases List.mem_cons.mp hX with rfl | hXr
      · exact graspAddCandidates_subset inst rest (F ++ [X])
          (List.mem_append.mpr (Or.inr List.mem_cons_self))
      · refine ih (F ++ [C]) (fun Y hY ↦ hsub Y (List.mem_cons_of_mem C hY))
          (fun Y hY P hP ↦ ?_) (List.nodup_cons.mp hnd).2 X hXr
        rcases List.mem_append.mp hP with hPF | hPC
        · exact hdisjF Y (List.mem_cons_of_mem C hY) P hPF
        · rw [List.mem_singleton] at hPC
          subst hPC
          exact hSdisj Y (hsub Y (List.mem_cons_of_mem P hY)) P hCS
            fun hEq ↦ (List.nodup_cons.mp hnd).1 (hEq ▸ hY)
  have hLnd : L.Nodup := by
    classical
    exact ((List.mergeSort_perm _ _).nodup_iff.mpr Sstar.nodup_toList).take
  have hLsub : ∀ X ∈ L, X ∈ Sstar := fun _ hX ↦ graspTopCands_subset hX
  by_cases hBL : B ∈ L
  · have hBinF' : B ∈ graspAddCandidates inst F_part L :=
      hadd_in L F_part hLsub (fun X hX ↦ hSF X (hLsub X hX)) hLnd B hBL
    exact graspBuild_subset inst id lam α _ _ hBinF'
  · have hBnext : B ∈ Sstar \ L.toFinset :=
      Finset.mem_sdiff.mpr ⟨hBS, fun hm ↦ hBL (List.mem_toFinset.mp hm)⟩
    refine graspBuild_disjoint_all inst hα0 hα1 lam (Sstar \ L.toFinset)
      (graspAddCandidates inst F_part L)
      (fun X hX ↦ hSvalid X (Finset.sdiff_subset hX))
      (fun X hX Y hY ↦ hSdisj X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
      (fun X hX P hP ↦ ?_) B hBnext
    rcases graspAddCandidates_mem inst L F_part hP with hPF | hPL
    · exact hSF X (Finset.sdiff_subset hX) P hPF
    · refine hSdisj X (Finset.sdiff_subset hX) P (hLsub P hPL) fun hEq ↦ ?_
      exact (Finset.mem_sdiff.mp hX).2 (List.mem_toFinset.mpr (hEq ▸ hPL))
termination_by Sstar _ _ _ _ _ _ => Sstar.card
decreasing_by exact hdec

end StageCGrasp

section SubInstanceAndRandTwoByTwo

/-- Induced CBPP sub-instance on the subset `rem` of unpacked items (`sn-article.tex:532`). -/
@[expose] noncomputable def subInstance {ι κ : Type*} [Fintype ι]
    (inst : CBPPInstance ι κ) (rem : Finset ι) : CBPPInstance {x : ι // x ∈ rem} κ where
  capacity := inst.capacity
  hcap := inst.hcap
  weight := fun x ↦ inst.weight x.1
  hweight_pos := fun x ↦ inst.hweight_pos x.1
  hweight_le := fun x ↦ inst.hweight_le x.1
  color := fun x ↦ inst.color x.1

/-- Lifting a valid pattern of `subInstance inst rem` via `Subtype.val` yields a valid pattern
of `inst`. -/
theorem isPattern_map_val {ι κ : Type*} [Fintype ι]
    (inst : CBPPInstance ι κ) (rem : Finset ι) {B : Finset {x : ι // x ∈ rem}}
    (hB : (subInstance inst rem).IsPattern B) :
    inst.IsPattern (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  rw [CBPPInstance.isPattern_iff] at hB ⊢
  refine ⟨?_, ?_⟩
  · simpa [subInstance, Finset.sum_map] using hB.1
  · rw [Finset.hasNonAdjColorPerm_iff]
    intro g
    have hfilt : (B.map ⟨Subtype.val, Subtype.val_injective⟩).filter (fun i ↦ inst.color i = g) =
        (B.filter fun x ↦ (subInstance inst rem).color x = g).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      rw [Finset.mem_filter, Finset.mem_map, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, haeq⟩, hc⟩
        have haeq' : a.1 = i := haeq
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, show inst.color a.1 = g from haeq'.symm ▸ hc⟩, haeq⟩
      · rintro ⟨a, ha, haeq⟩
        have haeq' : a.1 = i := haeq
        rw [Finset.mem_filter] at ha
        exact ⟨⟨a, ha.1, haeq⟩, haeq' ▸ (ha.2 : inst.color a.1 = g)⟩
    rw [hfilt, Finset.card_map, Finset.card_map]
    exact (Finset.hasNonAdjColorPerm_iff B (subInstance inst rem).color).mp hB.2 g

/-- All valid 1-item and 2-item insertion moves into `Bbar` from `rem`. -/
noncomputable def twoByTwoCandMoves {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (Bbar rem : Finset ι) : List (Sum ι (ι × ι)) := by
  classical
  exact (rem.toList.filterMap fun i ↦
      if i ∉ Bbar ∧ inst.IsPattern (insert i Bbar) then some (Sum.inl i) else none) ++
    (rem.toList.flatMap fun i ↦ (rem.erase i).toList.filterMap fun j ↦
      if i ∉ Bbar ∧ j ∉ Bbar ∧ inst.IsPattern (insert j (insert i Bbar))
      then some (Sum.inr (i, j)) else none)

private lemma twoByTwoCandMoves_inl_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {Bbar rem : Finset ι} {i : ι}
    (h : Sum.inl i ∈ twoByTwoCandMoves inst Bbar rem) :
    i ∈ rem ∧ i ∉ Bbar ∧ inst.IsPattern (insert i Bbar) := by
  classical
  rw [twoByTwoCandMoves] at h
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_filterMap.mp h1 with ⟨i', hi', heq⟩
    split_ifs at heq with hcond
    cases Option.some.inj heq
    exact ⟨Finset.mem_toList.mp hi', hcond.1, hcond.2⟩
  · rcases List.mem_flatMap.mp h2 with ⟨a, _, ha⟩
    rcases List.mem_filterMap.mp ha with ⟨b, _, hb⟩
    split_ifs at hb
    simp at hb

private lemma twoByTwoCandMoves_inr_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {Bbar rem : Finset ι} {i j : ι}
    (h : Sum.inr (i, j) ∈ twoByTwoCandMoves inst Bbar rem) :
    i ∈ rem ∧ j ∈ rem.erase i ∧ i ∉ Bbar ∧ j ∉ Bbar ∧
      inst.IsPattern (insert j (insert i Bbar)) := by
  classical
  rw [twoByTwoCandMoves] at h
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_filterMap.mp h1 with ⟨a, _, ha⟩
    split_ifs at ha
    simp at ha
  · rcases List.mem_flatMap.mp h2 with ⟨i', hi', hi'_fm⟩
    rcases List.mem_filterMap.mp hi'_fm with ⟨j', hj', hj'_eq⟩
    split_ifs at hj'_eq with hcond
    cases Option.some.inj hj'_eq
    exact ⟨Finset.mem_toList.mp hi', Finset.mem_toList.mp hj', hcond.1, hcond.2.1, hcond.2.2⟩

/-- Top-`α` candidate moves sorted by non-decreasing `twoByTwoMoveScore` (`sn-article.tex:532`). -/
noncomputable def randTwoByTwoTopMoves {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) (g : κ) (α : ℝ) :
    List (Sum ι (ι × ι)) := by
  classical
  let cands := twoByTwoCandMoves inst Bbar rem
  let sorted := cands.mergeSort fun m₁ m₂ ↦
    decide (twoByTwoMoveScore inst s0Card sg0Card Bbar rem g m₁ ≤
      twoByTwoMoveScore inst s0Card sg0Card Bbar rem g m₂)
  exact sorted.take (max 1 (graspCandSize α cands.length))

/-- Select a move from the top-`α` moves via `pickTopMove`, falling back to the best move when
`pickTopMove` is out of bounds (`sn-article.tex:532`). -/
noncomputable def randTwoByTwoBestMove {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) (g : κ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) : Option (Sum ι (ι × ι)) :=
  let top := randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α
  match top with
  | [] => none
  | m₀ :: _ => some (top.getD (pickTopMove top) m₀)

private lemma list_getD_mem {α : Type*} {L : List α} {a : α} (ha : a ∈ L) (k : ℕ) :
    L.getD k a ∈ L := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[k]? with
  | none => simpa using ha
  | some x => simpa using List.mem_of_getElem? h

private lemma randTwoByTwoBestMove_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {s0Card sg0Card : ℕ} {Bbar rem : Finset ι} {g : κ} {α : ℝ}
    {pickTopMove : List (Sum ι (ι × ι)) → ℕ} {mv : Sum ι (ι × ι)}
    (h : randTwoByTwoBestMove inst s0Card sg0Card Bbar rem g α pickTopMove = some mv) :
    mv ∈ twoByTwoCandMoves inst Bbar rem := by
  classical
  rw [randTwoByTwoBestMove] at h
  cases htop : randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α with
  | nil => rw [htop] at h; cases h
  | cons m₀ t =>
    rw [htop] at h
    cases Option.some.inj h
    have hmemTop : (m₀ :: t).getD (pickTopMove (m₀ :: t)) m₀ ∈
        randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α := by
      rw [htop]
      exact list_getD_mem List.mem_cons_self _
    rw [randTwoByTwoTopMoves] at hmemTop
    exact (List.mergeSort_perm _ _).subset (List.mem_of_mem_take hmemTop)

/-- Greedy optimality of `randTwoByTwoBestMove`: when `pickTopMove` selects index `0` or
`graspCandSize α cands.length ≤ 1`, the returned move minimizes `twoByTwoMoveScore` over all
valid 1- and 2-item moves. -/
theorem randTwoByTwoBestMove_greedy_min {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {s0Card sg0Card : ℕ} {Bbar rem : Finset ι} {g : κ} {α : ℝ}
    {pickTopMove : List (Sum ι (ι × ι)) → ℕ} {mv : Sum ι (ι × ι)}
    (h : randTwoByTwoBestMove inst s0Card sg0Card Bbar rem g α pickTopMove = some mv)
    (hgreedy : pickTopMove (randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α) = 0 ∨
      graspCandSize α (twoByTwoCandMoves inst Bbar rem).length ≤ 1) :
    ∀ mv' ∈ twoByTwoCandMoves inst Bbar rem,
      twoByTwoMoveScore inst s0Card sg0Card Bbar rem g mv ≤
        twoByTwoMoveScore inst s0Card sg0Card Bbar rem g mv' := by
  classical
  let cands := twoByTwoCandMoves inst Bbar rem
  let score := twoByTwoMoveScore inst s0Card sg0Card Bbar rem g
  let sorted := cands.mergeSort fun m₁ m₂ ↦ decide (score m₁ ≤ score m₂)
  have hpw : sorted.Pairwise fun m₁ m₂ ↦ score m₁ ≤ score m₂ :=
    mergeSort_le_pairwise score cands
  have hperm : sorted.Perm cands := List.mergeSort_perm _ _
  have htop_eq : randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α =
      sorted.take (max 1 (graspCandSize α cands.length)) := rfl
  rw [randTwoByTwoBestMove] at h
  cases hsorted : sorted with
  | nil =>
    have htopNil : randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α = [] := by
      rw [htop_eq, hsorted, List.take_nil]
    rw [htopNil] at h
    cases h
  | cons m₀ tail =>
    have hmax : 1 ≤ max 1 (graspCandSize α cands.length) := le_max_left _ _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hmax
    have htopCons : randTwoByTwoTopMoves inst s0Card sg0Card Bbar rem g α =
        m₀ :: tail.take k := by
      rw [htop_eq, hsorted, hk, List.take_succ_cons]
    rw [htopCons] at h
    cases Option.some.inj h
    have hmv : (m₀ :: tail.take k).getD (pickTopMove (m₀ :: tail.take k)) m₀ = m₀ := by
      rcases hgreedy with h0 | h1
      · rw [htopCons] at h0
        rw [h0]
        rfl
      · have hm1 : max 1 (graspCandSize α cands.length) = 1 := Nat.max_eq_left h1
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [List.take_zero]
        cases pickTopMove [m₀] <;> rfl
    rw [hmv]
    intro mv' hmv'
    have hm' : mv' ∈ m₀ :: tail := by
      rw [← hsorted]
      exact hperm.mem_iff.mpr hmv'
    rw [hsorted, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hm' with rfl | htail
    · exact le_rfl
    · exact hpw.1 mv' htail

/-- Select a seed item for a new bin from the top-`α` single-item moves. -/
noncomputable def randTwoByTwoSeed {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (rem : Finset ι) (g : κ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) : Option ι := by
  classical
  let sorted := (rem.toList.mergeSort fun a b ↦
    decide (twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl a) ≤
      twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl b))).take
        (max 1 (graspCandSize α rem.card))
  exact match sorted with
    | [] => none
    | i₀ :: _ => some (sorted.getD (pickTopMove (sorted.map Sum.inl)) i₀)

private lemma randTwoByTwoSeed_eq_some_of_nonempty {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) {rem : Finset ι} (g : κ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) (hne : rem.Nonempty) :
    ∃ i₀ ∈ rem, randTwoByTwoSeed inst s0Card sg0Card rem g α pickTopMove = some i₀ := by
  classical
  rw [randTwoByTwoSeed]
  let raw := rem.toList.mergeSort fun a b ↦
    decide (twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl a) ≤
      twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl b))
  have hperm : raw.Perm rem.toList := List.mergeSort_perm _ _
  have hneRaw : raw ≠ [] := by
    obtain ⟨x, hx⟩ := hne
    intro hnil
    have hm : x ∈ raw := hperm.mem_iff.mpr (Finset.mem_toList.mpr hx)
    simp [hnil] at hm
  cases hraw : raw with
  | nil => exact False.elim (hneRaw hraw)
  | cons a t =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (le_max_left 1 (graspCandSize α rem.card))
    have htake : raw.take (max 1 (graspCandSize α rem.card)) = a :: t.take k := by
      rw [hraw, hk, List.take_succ_cons]
    change ∃ i₀ ∈ rem,
      (match raw.take (max 1 (graspCandSize α rem.card)) with
        | [] => none
        | i₀ :: _ => some ((raw.take (max 1 (graspCandSize α rem.card))).getD
            (pickTopMove ((raw.take (max 1 (graspCandSize α rem.card))).map Sum.inl)) i₀)) =
        some i₀
    rw [htake]
    refine ⟨(a :: t.take k).getD (pickTopMove ((a :: t.take k).map Sum.inl)) a, ?_, rfl⟩
    have hmem : (a :: t.take k).getD (pickTopMove ((a :: t.take k).map Sum.inl)) a ∈
        raw.take (max 1 (graspCandSize α rem.card)) := by
      rw [htake]
      exact list_getD_mem List.mem_cons_self _
    exact Finset.mem_toList.mp (hperm.subset (List.mem_of_mem_take hmem))

private lemma randTwoByTwoSeed_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {s0Card sg0Card : ℕ} {rem : Finset ι} {g : κ} {α : ℝ}
    {pickTopMove : List (Sum ι (ι × ι)) → ℕ} {i₀ : ι}
    (h : randTwoByTwoSeed inst s0Card sg0Card rem g α pickTopMove = some i₀) : i₀ ∈ rem := by
  classical
  by_cases hne : rem.Nonempty
  · obtain ⟨j, hj, hjeq⟩ :=
      randTwoByTwoSeed_eq_some_of_nonempty inst s0Card sg0Card g α pickTopMove hne
    rw [hjeq] at h
    cases Option.some.inj h
    exact hj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h
    simp [randTwoByTwoSeed] at h

/-- Inner bin-filling loop of randomized Two-by-Two (`sn-article.tex:532`). -/
noncomputable def randTwoByTwoFillBin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) (Bbar rem : Finset ι) : Finset ι × Finset ι :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => (Bbar, rem)
    | some g => match randTwoByTwoBestMove inst s0Card sg0Card Bbar rem g α pickTopMove with
      | none => (Bbar, rem)
      | some (Sum.inl i) => if _hi : i ∈ rem then
          randTwoByTwoFillBin inst s0Card sg0Card α pickTopMove (insert i Bbar) (rem.erase i)
        else (Bbar, rem)
      | some (Sum.inr (i, j)) => if _hij : i ∈ rem ∧ j ∈ rem.erase i then
          randTwoByTwoFillBin inst s0Card sg0Card α pickTopMove
            (insert j (insert i Bbar)) ((rem.erase i).erase j)
        else (Bbar, rem)
  else (Bbar, rem)
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem _hi
  · exact lt_trans (Finset.card_erase_lt_of_mem _hij.2) (Finset.card_erase_lt_of_mem _hij.1)

/-- Loop invariant for `randTwoByTwoFillBin`. -/
theorem randTwoByTwoFillBin_invariant {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) (Bbar rem : Finset ι)
    (hne : Bbar.Nonempty) (hpat : inst.IsPattern Bbar) (hdisj : Disjoint Bbar rem) :
    let res := randTwoByTwoFillBin inst s0Card sg0Card α pickTopMove Bbar rem
    res.1.Nonempty ∧ inst.IsPattern res.1 ∧ Disjoint res.1 res.2 ∧
      res.1 ∪ res.2 = Bbar ∪ rem ∧ Bbar ⊆ res.1 := by
  dsimp only
  rw [randTwoByTwoFillBin]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none => simp [hne, hpat, hdisj]
    | some g =>
      dsimp only
      cases hmin : randTwoByTwoBestMove inst s0Card sg0Card Bbar rem g α pickTopMove with
      | none => simp [hne, hpat, hdisj]
      | some mv =>
        cases mv with
        | inl i =>
          obtain ⟨hi_rem, _, hpat'⟩ :=
            twoByTwoCandMoves_inl_spec (randTwoByTwoBestMove_mem hmin)
          dsimp only
          rw [dite_eq_left hi_rem]
          have ih := randTwoByTwoFillBin_invariant inst s0Card sg0Card α pickTopMove
            (insert i Bbar) (rem.erase i) ⟨i, Finset.mem_insert_self i _⟩ hpat'
            (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase i rem,
              hdisj.mono_right (Finset.erase_subset _ _)⟩)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans (by
            ext x; by_cases hxi : x = i <;> simp [hxi, hi_rem]),
            (Finset.subset_insert i Bbar).trans ih.2.2.2.2⟩
        | inr p =>
          rcases p with ⟨i, j⟩
          obtain ⟨hi_rem, hj_er, _, _, hpat'⟩ :=
            twoByTwoCandMoves_inr_spec (randTwoByTwoBestMove_mem hmin)
          dsimp only
          rw [dite_eq_left ⟨hi_rem, hj_er⟩]
          have ih := randTwoByTwoFillBin_invariant inst s0Card sg0Card α pickTopMove
            (insert j (insert i Bbar)) ((rem.erase i).erase j) ⟨j, Finset.mem_insert_self j _⟩
            hpat' (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j _,
              Finset.disjoint_insert_left.mpr ⟨fun hm ↦ Finset.notMem_erase i rem
                (Finset.mem_erase.mp hm).2,
                hdisj.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans (by
            ext x; by_cases hxj : x = j <;> by_cases hxi : x = i <;>
              simp [hxj, hxi, (Finset.mem_erase.mp hj_er).2, hi_rem]),
            ((Finset.subset_insert i Bbar).trans (Finset.subset_insert j _)).trans ih.2.2.2.2⟩
  · simp [hne, hpat, hdisj]
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hi_rem
  · exact lt_trans (Finset.card_erase_lt_of_mem hj_er) (Finset.card_erase_lt_of_mem hi_rem)

/-- Bin list constructed by randomized Two-by-Two (`sn-article.tex:532`). -/
noncomputable def randTwoByTwoBins {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ)
    (bins : List (Finset ι)) (rem : Finset ι) : List (Finset ι) :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => bins
    | some g => match randTwoByTwoSeed inst s0Card sg0Card rem g α pickTopMove with
      | none => bins
      | some i₀ =>
        let res := randTwoByTwoFillBin inst s0Card sg0Card α pickTopMove {i₀} (rem.erase i₀)
        if _hdec : res.2.card < rem.card then
          randTwoByTwoBins inst s0Card sg0Card α pickTopMove (bins ++ [res.1]) res.2
        else bins
  else bins
termination_by rem.card
decreasing_by exact _hdec

/-- `randTwoByTwoBins` preserves `PackInv` down to the empty remaining set. -/
theorem randTwoByTwoBins_packInv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) :
    ∀ (bins : List (Finset ι)) (rem : Finset ι), PackInv inst bins rem →
      PackInv inst (randTwoByTwoBins inst s0Card sg0Card α pickTopMove bins rem) ∅ := by
  intro bins rem hinv
  rw [randTwoByTwoBins]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none =>
      exfalso
      obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hrem
      rw [hmf] at hg
      cases hg
    | some g =>
      dsimp only
      cases hi_eq : randTwoByTwoSeed inst s0Card sg0Card rem g α pickTopMove with
      | none =>
        exfalso
        obtain ⟨j, _, hj⟩ :=
          randTwoByTwoSeed_eq_some_of_nonempty inst s0Card sg0Card g α pickTopMove hrem
        rw [hi_eq] at hj
        cases hj
      | some i₀ =>
        dsimp only
        have hi₀_rem : i₀ ∈ rem := randTwoByTwoSeed_mem hi_eq
        have hfill := randTwoByTwoFillBin_invariant inst s0Card sg0Card α pickTopMove
          {i₀} (rem.erase i₀) ⟨i₀, Finset.mem_singleton_self i₀⟩
          (CBPPInstance.isPattern_singleton inst i₀) (by simp)
        dsimp only at hfill
        let res := randTwoByTwoFillBin inst s0Card sg0Card α pickTopMove {i₀} (rem.erase i₀)
        have hunion : res.1 ∪ res.2 = rem := hfill.2.2.2.1.trans (by
          ext x; by_cases hxi : x = i₀ <;> simp [hxi, hi₀_rem])
        have h2_eq : rem \ res.1 = res.2 := by
          ext x
          simp only [Finset.mem_sdiff, ← hunion, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ ↦ h.elim (False.elim ∘ hn) id,
            fun h ↦ ⟨Or.inr h, fun h1 ↦ Finset.disjoint_left.mp hfill.2.2.1 h1 h⟩⟩
        have hdec : res.2.card < rem.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ hunion ▸ Finset.mem_union_right _ hx, fun heq ↦ Finset.disjoint_left.mp
            hfill.2.2.1 (hfill.2.2.2.2 (Finset.mem_singleton_self i₀))
            (by rw [heq]; exact hi₀_rem)⟩)
        rw [dite_eq_left hdec]
        have hinv' := packInv_append hinv hfill.1
          (fun x hx ↦ hunion ▸ Finset.mem_union_left _ hx) hfill.2.1
        rw [h2_eq] at hinv'
        exact randTwoByTwoBins_packInv inst s0Card sg0Card α pickTopMove
          (bins ++ [res.1]) res.2 hinv'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hrem] at hinv
    exact hinv
termination_by _ rem _ => rem.card

/-- Randomized Two-by-Two heuristic returning a feasible `CBPPPacking inst`
(`sn-article.tex:532`). -/
noncomputable def randTwoByTwoPacking {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (α : ℝ)
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ) : CBPPPacking inst := by
  classical
  let S0 : Finset ι := Finset.univ
  let sg0Card : ℕ := match mostFreqColor S0 inst.color with
    | none => 0
    | some g0 => (S0.filter fun x ↦ inst.color x = g0).card
  exact packInv_toPacking
    (randTwoByTwoBins_packInv inst S0.card sg0Card α pickTopMove [] S0 (packInv_empty inst))

/-- When `1 ≤ Fintype.card ι ≤ 2` and `Finset.univ` is already a valid pattern,
`randTwoByTwoPacking` packs all items into a single bin. -/
theorem randTwoByTwoPacking_singlePattern_length {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (α : ℝ) (pickTopMove : List (Sum ι (ι × ι)) → ℕ)
    (hcard1 : 1 ≤ Fintype.card ι) (hcard2 : Fintype.card ι ≤ 2)
    (huniv : inst.IsPattern Finset.univ) :
    (randTwoByTwoPacking inst α pickTopMove).bins.length = 1 := by
  classical
  change (randTwoByTwoBins inst Finset.univ.card
      (match mostFreqColor (Finset.univ : Finset ι) inst.color with
        | none => 0
        | some g0 => ((Finset.univ : Finset ι).filter fun x ↦ inst.color x = g0).card)
      α pickTopMove [] Finset.univ).length = 1
  rw [randTwoByTwoBins]
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  rw [dite_eq_left hne]
  obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hne
  rw [hg]
  dsimp only
  set S0 : Finset ι := Finset.univ
  set sg0Card : ℕ := (S0.filter fun x ↦ inst.color x = g).card
  obtain ⟨i₀, hi₀, hseed⟩ :=
    randTwoByTwoSeed_eq_some_of_nonempty inst S0.card sg0Card g α pickTopMove hne
  erw [hseed]
  dsimp only
  have her_card : (S0.erase i₀).card ≤ 1 := by
    have h1 := Finset.card_erase_of_mem hi₀
    have h2 : S0.card ≤ 2 := by simpa [S0] using hcard2
    omega
  have hfill_rem :
      (randTwoByTwoFillBin inst S0.card sg0Card α pickTopMove {i₀} (S0.erase i₀)).2 = ∅ := by
    by_cases hrem : (S0.erase i₀).Nonempty
    · have hcard_er : (S0.erase i₀).card = 1 :=
        le_antisymm her_card (Finset.card_pos.mpr hrem)
      obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hcard_er
      rw [randTwoByTwoFillBin, dite_eq_left hrem]
      obtain ⟨g', hg'⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hrem
      rw [hg']
      dsimp only
      have hj₀ne : j₀ ≠ i₀ := by
        have hm : j₀ ∈ S0.erase i₀ := by rw [hj₀eq]; exact Finset.mem_singleton_self j₀
        exact (Finset.mem_erase.mp hm).1
      have hins_univ : insert j₀ {i₀} = Finset.univ := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hxi : x = i₀
        · exact Or.inr hxi
        · have hx : x ∈ S0.erase i₀ := Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩
          rw [hj₀eq, Finset.mem_singleton] at hx
          exact Or.inl hx
      have hcand : Sum.inl j₀ ∈ twoByTwoCandMoves inst {i₀} (S0.erase i₀) := by
        rw [twoByTwoCandMoves, List.mem_append]
        refine Or.inl (List.mem_filterMap.mpr ⟨j₀, Finset.mem_toList.mpr (by
          rw [hj₀eq]; exact Finset.mem_singleton_self j₀), ?_⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by simp [hj₀ne], hins_univ ▸ huniv⟩)]
      have hneTop : randTwoByTwoTopMoves inst S0.card sg0Card {i₀} (S0.erase i₀) g' α ≠ [] := by
        intro hnil
        rw [randTwoByTwoTopMoves] at hnil
        have hlen0 := congrArg List.length hnil
        rw [List.length_take, List.length_mergeSort] at hlen0
        have hpos : 0 < (twoByTwoCandMoves inst {i₀} (S0.erase i₀)).length :=
          List.length_pos_of_mem hcand
        have h1 : 1 ≤ max 1 (graspCandSize α
            (twoByTwoCandMoves inst {i₀} (S0.erase i₀)).length) := le_max_left _ _
        exact absurd hlen0 (Nat.ne_of_gt (lt_min (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) hpos))
      cases hmv : randTwoByTwoBestMove inst S0.card sg0Card {i₀} (S0.erase i₀) g' α pickTopMove
        with
      | none =>
        rw [randTwoByTwoBestMove] at hmv
        cases ht : randTwoByTwoTopMoves inst S0.card sg0Card {i₀} (S0.erase i₀) g' α with
        | nil => exact False.elim (hneTop ht)
        | cons _ _ => rw [ht] at hmv; cases hmv
      | some mv =>
        cases mv with
        | inl j =>
          obtain ⟨hj_rem, _, _⟩ := twoByTwoCandMoves_inl_spec (randTwoByTwoBestMove_mem hmv)
          dsimp only
          rw [dite_eq_left hj_rem]
          have hj_eq : j = j₀ := by
            rw [hj₀eq, Finset.mem_singleton] at hj_rem
            exact hj_rem
          have her2 : (S0.erase i₀).erase j = ∅ := by
            rw [hj₀eq, hj_eq, Finset.erase_singleton]
          rw [her2, randTwoByTwoFillBin, dite_eq_right_iff.mpr fun h ↦ False.elim (by simp at h)]
        | inr p =>
          rcases p with ⟨a, b⟩
          obtain ⟨ha, hb, _, _, _⟩ := twoByTwoCandMoves_inr_spec (randTwoByTwoBestMove_mem hmv)
          have hba := Finset.mem_erase.mp hb
          rw [hj₀eq, Finset.mem_singleton] at ha
          have hb' := hba.2
          rw [hj₀eq, Finset.mem_singleton] at hb'
          exact False.elim (hba.1 (hb'.trans ha.symm))
    · rw [randTwoByTwoFillBin, dite_eq_right_iff.mpr fun h ↦ False.elim (hrem h)]
      exact Finset.not_nonempty_iff_eq_empty.mp hrem
  have hdec : (randTwoByTwoFillBin inst S0.card sg0Card α pickTopMove
      {i₀} (S0.erase i₀)).2.card < S0.card := by
    rw [hfill_rem, Finset.card_empty]
    exact Finset.card_pos.mpr hne
  rw [dite_eq_left hdec, hfill_rem, randTwoByTwoBins,
    dite_eq_right_iff.mpr fun h ↦ False.elim (by simp at h)]
  rfl

end SubInstanceAndRandTwoByTwo

end Papers.arxiv_2310_04471
