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

public import Papers.arxiv_2310_04471.InitialHeuristics.GoodOrdering
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum Bin Slack (MMBS' and MMBS'-GO) Heuristics for the CBPP

Formalization of Section 5.3 of da Silva, Borges, and Schouery, *Fast Neighborhood Search
Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v1`):

1. **Bounded branch-and-bound single-bin search (`mbsDfs`, `mbsSearch`)**: searches candidate
   items up to an iteration cap while preserving `seed` containment, CBPP pattern validity, and
   monotone residual-capacity improvement (`mbsSearch_spec`, `sum_weights_le_mbsSearch`).
2. **Modified MBS' (`mmbsPrimeIterLimit`, `mmbsPrimeBins`, `mmbsPrimeWithOrder`,
   `mmbsPrimePacking`)**: sets the iteration cap to `n * ⌊log₂ n⌋` and greedily builds a
   feasible `CBPPPacking` along `bfdOrder`.
3. **MMBS'-GO (`mmbsPrimeGoPacking`)**: replaces the non-increasing weight order with
   `goodOrdering`.

## Main declarations

- `Papers.arxiv_2310_04471.mbsDfs`, `Papers.arxiv_2310_04471.mbsSearch`,
  `Papers.arxiv_2310_04471.mbsSearch_def`, `Papers.arxiv_2310_04471.mbsSearch_spec`,
  `Papers.arxiv_2310_04471.sum_weights_le_mbsSearch`.
- `Papers.arxiv_2310_04471.mmbsPrimeIterLimit`,
  `Papers.arxiv_2310_04471.mmbsPrimeIterLimit_def`,
  `Papers.arxiv_2310_04471.mmbsPrimeBins`,
  `Papers.arxiv_2310_04471.mmbsPrimeWithOrder`,
  `Papers.arxiv_2310_04471.mmbsPrimePacking`,
  `Papers.arxiv_2310_04471.mmbsPrimePacking_def`,
  `Papers.arxiv_2310_04471.mmbsPrimeGoPacking`,
  `Papers.arxiv_2310_04471.mmbsPrimeGoPacking_def`.

## Source correspondence

- `sn-article.tex:200-208` (Section 5.3): `mbsDfs`, `mbsSearch`, `mmbsPrimeIterLimit`,
  `mmbsPrimeBins`, `mmbsPrimeWithOrder`, `mmbsPrimePacking`, `mmbsPrimeGoPacking`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Section5_3_MBS

variable {ι κ : Type*} [Fintype ι]

/-- Bounded branch-and-bound DFS helper for MBS / MMBS'. -/
@[expose] noncomputable def mbsDfs (inst : CBPPInstance ι κ) [DecidableEq ι]
    (curr : Finset ι) : List ι → Finset ι → ℕ → Finset ι × ℕ
  | [], best, budget => (best, budget)
  | _ :: _, best, 0 => (best, 0)
  | a :: t, best, budget + 1 => by
    classical
    exact if a ∉ curr ∧ inst.weight a ≤ inst.resCap curr ∧
        curr.tightColor inst.color ≠ some (inst.color a) then
      let curr' := insert a curr
      let best' := if inst.resCap curr' < inst.resCap best then curr' else best
      if inst.resCap best' = 0 then (best', 0)
      else
        let r1 := mbsDfs inst curr' t best' budget
        if inst.resCap r1.1 = 0 then (r1.1, 0)
        else mbsDfs inst curr t r1.1 r1.2
    else
      mbsDfs inst curr t best budget

private lemma mbsDfs_invariant (inst : CBPPInstance ι κ) [DecidableEq ι] :
    ∀ (cands : List ι) (curr best seed U : Finset ι) (budget : ℕ),
      seed ⊆ curr → seed ⊆ best → curr ∪ cands.toFinset ⊆ U → best ⊆ U →
      inst.IsPattern curr → inst.IsPattern best →
      let res := (mbsDfs inst curr cands best budget).1
      seed ⊆ res ∧ res ⊆ U ∧ inst.IsPattern res ∧ inst.resCap res ≤ inst.resCap best
  | [], _, best, _, _, _, _, hsb, _, hbU, _, hpb => by simp [mbsDfs, hsb, hbU, hpb]
  | _ :: _, _, best, _, _, 0, _, hsb, _, hbU, _, hpb => by simp [mbsDfs, hsb, hbU, hpb]
  | a :: t, curr, best, seed, U, budget + 1, hsc, hsb, hU, hbU, hpc, hpb => by
    classical
    rw [mbsDfs]
    by_cases hfit : a ∉ curr ∧ inst.weight a ≤ inst.resCap curr ∧
        curr.tightColor inst.color ≠ some (inst.color a)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hfit)]
      have hpc' : inst.IsPattern (insert a curr) :=
        (isPattern_insert_iff hpc hfit.1).mpr ⟨hfit.2.1, hfit.2.2⟩
      have hsc' : seed ⊆ insert a curr := hsc.trans (Finset.subset_insert a curr)
      have haU : a ∈ U := hU (Finset.mem_union_right _ (by simp))
      have hU' : insert a curr ∪ t.toFinset ⊆ U := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hxins | hxt
        · exact (Finset.mem_insert.mp hxins).elim (fun h ↦ h ▸ haU)
            fun h ↦ hU (Finset.mem_union_left _ h)
        · exact hU (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hxt))))
      let best' :=
        if inst.resCap (insert a curr) < inst.resCap best then insert a curr else best
      have hbest' :
          seed ⊆ best' ∧ best' ⊆ U ∧ inst.IsPattern best' ∧ inst.resCap best' ≤ inst.resCap best :=
        by_cases
          (fun hlt : inst.resCap (insert a curr) < inst.resCap best ↦ by
            have hb : best' = insert a curr := ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
            rw [hb]
            exact ⟨hsc', Finset.insert_subset_iff.mpr
              ⟨haU, Finset.Subset.trans Finset.subset_union_left hU⟩, hpc', le_of_lt hlt⟩)
          (fun hlt : ¬ inst.resCap (insert a curr) < inst.resCap best ↦ by
            have hb : best' = best := ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)
            rw [hb]
            exact ⟨hsb, hbU, hpb, le_rfl⟩)
      obtain ⟨hsb', hbU', hpb', hres_le'⟩ := hbest'
      dsimp only
      by_cases hzero1 : inst.resCap best' = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzero1)]
        exact ⟨hsb', hbU', hpb', hres_le'⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hzero1 h)]
        have ih1 := mbsDfs_invariant inst t (insert a curr) best' seed U budget
          hsc' hsb' hU' hbU' hpc' hpb'
        dsimp only at ih1
        by_cases hzero2 : inst.resCap (mbsDfs inst (insert a curr) t best' budget).1 = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzero2)]
          exact ⟨ih1.1, ih1.2.1, ih1.2.2.1, le_trans ih1.2.2.2 hres_le'⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hzero2 h)]
          have hUt : curr ∪ t.toFinset ⊆ U := fun x hx ↦
            Finset.mem_union.mp hx |>.elim (fun h ↦ hU (Finset.mem_union_left _ h))
              (fun h ↦ hU (Finset.mem_union_right _
                (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp h)))))
          have ih2 := mbsDfs_invariant inst t curr
            (mbsDfs inst (insert a curr) t best' budget).1
            seed U (mbsDfs inst (insert a curr) t best' budget).2
            hsc ih1.1 hUt ih1.2.1 hpc ih1.2.2.1
          dsimp only at ih2
          exact ⟨ih2.1, ih2.2.1, ih2.2.2.1,
            le_trans ih2.2.2.2 (le_trans ih1.2.2.2 hres_le')⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hfit h)]
      have hUt : curr ∪ t.toFinset ⊆ U := fun x hx ↦
        Finset.mem_union.mp hx |>.elim (fun h ↦ hU (Finset.mem_union_left _ h))
          (fun h ↦ hU (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp h)))))
      exact mbsDfs_invariant inst t curr best seed U budget hsc hsb hUt hbU hpc hpb

/-- Bounded branch-and-bound single-bin search (`Section 5.3`): starting from a forced pattern
`seed` and candidate list `candidates`, explores up to `iterLimit` pack attempts and returns the
best valid CBPP pattern found. -/
@[expose] noncomputable def mbsSearch (inst : CBPPInstance ι κ) [DecidableEq ι]
    (seed : Finset ι) (candidates : List ι) (iterLimit : ℕ) : Finset ι :=
  (mbsDfs inst seed candidates seed iterLimit).1

/-- Definitional formula for `mbsSearch`. -/
theorem mbsSearch_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (seed : Finset ι) (candidates : List ι) (iterLimit : ℕ) :
    mbsSearch inst seed candidates iterLimit = (mbsDfs inst seed candidates seed iterLimit).1 :=
  rfl

/-- `mbsSearch` preserves containment of `seed`, stays inside `seed ∪ candidates.toFinset`,
maintains `IsPattern`, and achieves residual capacity at most `inst.resCap seed`. -/
theorem mbsSearch_spec {inst : CBPPInstance ι κ} [DecidableEq ι]
    {seed : Finset ι} (hseed : inst.IsPattern seed) (candidates : List ι) (iterLimit : ℕ) :
    seed ⊆ mbsSearch inst seed candidates iterLimit ∧
      mbsSearch inst seed candidates iterLimit ⊆ seed ∪ candidates.toFinset ∧
      inst.IsPattern (mbsSearch inst seed candidates iterLimit) ∧
      inst.resCap (mbsSearch inst seed candidates iterLimit) ≤ inst.resCap seed :=
  mbsDfs_invariant inst candidates seed seed seed (seed ∪ candidates.toFinset) iterLimit
    Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl Finset.subset_union_left hseed hseed

/-- Monotone bin-weight improvement: the pattern returned by `mbsSearch` has weight at least the
weight of `seed`. -/
theorem sum_weights_le_mbsSearch {inst : CBPPInstance ι κ} [DecidableEq ι]
    {seed : Finset ι} (hseed : inst.IsPattern seed) (candidates : List ι) (iterLimit : ℕ) :
    ∑ i ∈ seed, inst.weight i ≤
      ∑ i ∈ mbsSearch inst seed candidates iterLimit, inst.weight i := by
  have hres := (mbsSearch_spec hseed candidates iterLimit).2.2.2
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply] at hres; linarith

/-- Empirical iteration cap `n * ⌊log₂ n⌋` used by MMBS' and MMBS'-GO (`Section 5.3`). -/
@[expose] def mmbsPrimeIterLimit (n : ℕ) : ℕ :=
  n * Nat.log 2 n

/-- Definitional formula for `mmbsPrimeIterLimit`. -/
theorem mmbsPrimeIterLimit_def (n : ℕ) : mmbsPrimeIterLimit n = n * Nat.log 2 n :=
  rfl

/-- Bin list produced by MMBS' along item ordering `order` with iteration limit `iterLimit`. -/
noncomputable def mmbsPrimeBins (inst : CBPPInstance ι κ) [DecidableEq ι]
    (iterLimit : ℕ) (order : List ι) (bins : List (Finset ι)) (rem : Finset ι) :
    List (Finset ι) := by
  classical
  exact if _hrem : rem.Nonempty then
    match order.filter fun x ↦ decide (x ∈ rem) with
    | [] => bins
    | x₀ :: rest =>
      let B₁ := mbsSearch inst {x₀} rest iterLimit
      let rem' := rem \ B₁
      if _hdec : rem'.card < rem.card then
        mmbsPrimeBins inst iterLimit order (bins ++ [B₁]) rem'
      else bins
  else bins
termination_by rem.card
decreasing_by
  exact _hdec

/-- `mmbsPrimeBins` preserves `PackInv` down to the empty remaining set. -/
theorem mmbsPrimeBins_packInv (inst : CBPPInstance ι κ) [DecidableEq ι]
    (iterLimit : ℕ) (order : List ι) (hord_cov : ∀ x, x ∈ order) :
    ∀ (bins : List (Finset ι)) (rem : Finset ι), PackInv inst bins rem →
      PackInv inst (mmbsPrimeBins inst iterLimit order bins rem) ∅ := by
  intro bins rem hinv
  classical
  rw [mmbsPrimeBins]
  split_ifs with hrem
  · cases hord : order.filter fun x ↦ decide (x ∈ rem) with
    | nil =>
      exfalso
      obtain ⟨x, hx⟩ := hrem
      have hm : x ∈ order.filter fun y ↦ decide (y ∈ rem) :=
        List.mem_filter.mpr ⟨hord_cov x, decide_eq_true hx⟩
      rw [hord] at hm; simp at hm
    | cons x₀ rest =>
      dsimp only
      let B₁ := mbsSearch inst {x₀} rest iterLimit
      have hx₀_rem : x₀ ∈ rem := by
        have hm : x₀ ∈ order.filter fun x ↦ decide (x ∈ rem) := hord ▸ List.mem_cons_self
        exact decide_eq_true_eq.mp (List.mem_filter.mp hm).2
      have hspec := mbsSearch_spec (inst := inst) (CBPPInstance.isPattern_singleton inst x₀)
        rest iterLimit
      have hx₀_B₁ : x₀ ∈ B₁ := hspec.1 (Finset.mem_singleton_self x₀)
      have hB₁_sub : B₁ ⊆ rem := fun y hy ↦ by
        rcases Finset.mem_union.mp (hspec.2.1 hy) with hs | hr
        · rw [Finset.mem_singleton] at hs; exact hs ▸ hx₀_rem
        · have hm : y ∈ order.filter fun x ↦ decide (x ∈ rem) :=
            hord ▸ List.mem_cons_of_mem x₀ (List.mem_toFinset.mp hr)
          exact decide_eq_true_eq.mp (List.mem_filter.mp hm).2
      have hdec : (rem \ B₁).card < rem.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
          (Finset.mem_sdiff.mp (heq ▸ hx₀_rem)).2 hx₀_B₁⟩)
      rw [dite_eq_left hdec]
      exact mmbsPrimeBins_packInv inst iterLimit order hord_cov (bins ++ [B₁]) (rem \ B₁)
        (packInv_append hinv ⟨x₀, hx₀_B₁⟩ hB₁_sub hspec.2.2.1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hrem] at hinv; exact hinv
termination_by _ rem _ => rem.card

/-- Feasibility invariants for `mmbsPrimeBins` starting from all items. -/
theorem mmbsPrimeBins_feasible (inst : CBPPInstance ι κ)
    (iterLimit : ℕ) (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    let bins : List (Finset ι) := by
      classical exact mmbsPrimeBins inst iterLimit order [] Finset.univ
    (∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧
      (∀ i : ι, ∃ B ∈ bins, i ∈ B) ∧ (∀ B ∈ bins, inst.IsPattern B) := by
  classical
  have h := mmbsPrimeBins_packInv inst iterLimit order
    (fun x ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x)))
    [] Finset.univ (packInv_empty inst)
  exact ⟨h.1, h.2.1, fun i ↦ h.2.2.2.1 i (Finset.notMem_empty i), h.2.2.2.2⟩

/-- General MMBS' packing parameterized by item ordering `order` and iteration cap `iterLimit`. -/
@[expose] noncomputable def mmbsPrimeWithOrder (inst : CBPPInstance ι κ) (iterLimit : ℕ)
    (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    CBPPPacking inst := by
  classical
  have hf := mmbsPrimeBins_feasible inst iterLimit order hperm
  exact
    { bins := mmbsPrimeBins inst iterLimit order [] Finset.univ
      nonempty := hf.1
      pairwiseDisjoint := hf.2.1
      cover := hf.2.2.1
      valid := hf.2.2.2 }

/-- MMBS' heuristic (`Section 5.3`): MBS' with iteration limit `n * ⌊log₂ n⌋` and non-increasing
weight ordering `bfdOrder`. -/
@[expose] noncomputable def mmbsPrimePacking (inst : CBPPInstance ι κ) : CBPPPacking inst :=
  mmbsPrimeWithOrder inst (mmbsPrimeIterLimit (Fintype.card ι))
    (bfdOrder inst) (bfdOrder_perm inst)

/-- Definitional formula for `mmbsPrimePacking`. -/
theorem mmbsPrimePacking_def (inst : CBPPInstance ι κ) :
    mmbsPrimePacking inst =
      mmbsPrimeWithOrder inst (mmbsPrimeIterLimit (Fintype.card ι))
        (bfdOrder inst) (bfdOrder_perm inst) :=
  rfl

/-- MMBS'-GO heuristic (`Section 5.3`): MMBS' with non-increasing order replaced by Good
Ordering. -/
@[expose] noncomputable def mmbsPrimeGoPacking (inst : CBPPInstance ι κ) : CBPPPacking inst :=
  mmbsPrimeWithOrder inst (mmbsPrimeIterLimit (Fintype.card ι))
    (goodOrdering inst) (goodOrdering_perm inst)

/-- Definitional formula for `mmbsPrimeGoPacking`. -/
theorem mmbsPrimeGoPacking_def (inst : CBPPInstance ι κ) :
    mmbsPrimeGoPacking inst =
      mmbsPrimeWithOrder inst (mmbsPrimeIterLimit (Fintype.card ι))
        (goodOrdering inst) (goodOrdering_perm inst) :=
  rfl

end Section5_3_MBS

end Papers.arxiv_2310_04471
