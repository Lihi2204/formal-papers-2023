module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v2), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import Papers.arxiv_2312_17130.SchrijverCycle

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Odd Hadwiger's Conjecture for Schrijver and Kneser Graphs

This module formalizes Section 3 of Raphael Steiner, *"Hadwiger's conjecture and topological
bounds"* (`arXiv:2312.17130v2`), building on the $S(2k - 1, k - 1) \cong C_{2k - 1}$
parameterization in `Papers.arxiv_2312_17130.SchrijverCycle` to prove that for all positive
integers $n, k$ with $n \ge 2k$, the Schrijver graph $S(n, k)$ and the Kneser graph $K(n, k)$
contain $K_{n - 2k + 2}$ as an odd minor, and hence satisfy Odd Hadwiger's conjecture.

## Main declarations

* `schrijverOddMinorBranchSet`, `schrijverOddMinorBranchTree`, `schrijverOddMinorColoring`,
  `schrijverGraph_isOddCliqueExpansion`: explicit odd $K_{n - 2k + 2}$-expansion of
  `SimpleGraph.schrijverGraph n k`.
* `schrijverGraph_hasOddCliqueMinor`, `kneserGraph_hasOddCliqueMinor`: odd $K_{n - 2k + 2}$-minors
  in $S(n, k)$ and $K(n, k)$ for `1 ≤ k` and `2 * k ≤ n`.
* `oddHadwiger_for_schrijverGraph`, `oddHadwiger_for_kneserGraph`: Odd Hadwiger's conjecture for
  $S(n, k)$ and $K(n, k)$.
* `schrijverGraph_fourteen_four_hasOddCliqueMinor_eight`: concrete odd $K_8$-minor witness in
  $S(14, 4)$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{thm:schrijver}` and
its proof).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset

/-! ### 1. Odd $K_{n - 2k + 2}$-Expansion of `S(n, k)` -/

section OddCliqueExpansionConstruction

private lemma extraCycleElem_val_bounds {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k) (b : Bool) :
    2 * k - 1 ≤ i + (if b then 1 else 0) + (2 * k - 1) ∧
      i + (if b then 1 else 0) + (2 * k - 1) < n := by
  cases b <;> simp <;> omega

private def liftFinEmb {n k : ℕ} (hn : 2 * k ≤ n) : Fin (2 * k - 1) ↪ Fin n :=
  ⟨fun x ↦ ⟨x.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

@[simp] private lemma liftFinEmb_val {n k : ℕ} (hn : 2 * k ≤ n) (x : Fin (2 * k - 1)) :
    (liftFinEmb hn x).val = x.val := rfl

private def extraCycleElem {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) : Fin n :=
  ⟨i + (if schrijverCycleColoring k A then 1 else 0) + (2 * k - 1),
    (extraCycleElem_val_bounds hk hn i hi _).2⟩

@[simp] private lemma extraCycleElem_val {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    (extraCycleElem hk hn i hi A).val =
      i + (if schrijverCycleColoring k A then 1 else 0) + (2 * k - 1) := rfl

private def liftCycleFinset {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) : Finset (Fin n) :=
  insert (extraCycleElem hk hn i hi A) (A.1.map (liftFinEmb hn))

private lemma liftCycleFinset_filter_lt {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    (liftCycleFinset hk hn i hi A).filter (fun x : Fin n ↦ x.val < 2 * k - 1) =
      A.1.map (liftFinEmb hn) := by
  have hb := extraCycleElem_val_bounds hk hn i hi (schrijverCycleColoring k A)
  ext x; simp only [liftCycleFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨rfl | ⟨a, ha, rfl⟩, hxlt⟩
    · simp only [extraCycleElem_val] at hxlt; omega
    · exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨Or.inr ⟨a, ha, rfl⟩, by simp⟩

private lemma disjoint_liftCycleFinset_iff {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < n - 2 * k) (hi₂ : i₂ < n - 2 * k)
    (A₁ A₂ : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    Disjoint (liftCycleFinset hk hn i₁ hi₁ A₁) (liftCycleFinset hk hn i₂ hi₂ A₂) ↔
      extraCycleElem hk hn i₁ hi₁ A₁ ≠ extraCycleElem hk hn i₂ hi₂ A₂ ∧ Disjoint A₁.1 A₂.1 := by
  have hb₁ := extraCycleElem_val_bounds hk hn i₁ hi₁ (schrijverCycleColoring k A₁)
  have hb₂ := extraCycleElem_val_bounds hk hn i₂ hi₂ (schrijverCycleColoring k A₂)
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    refine ⟨fun heq ↦ hdisj (Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_self _ _), ?_⟩
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact hdisj (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx₁, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx₂, rfl⟩))
  · rintro ⟨hne, hdisjA⟩ x hx₁ hx₂
    simp only [liftCycleFinset, Finset.mem_insert, Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with rfl | ⟨a, ha, rfl⟩ <;> rcases hx₂ with hx₂ | ⟨b, hb, hbeq⟩
    · exact hne hx₂
    · have := b.isLt; have hval := congrArg Fin.val hbeq; simp at hval; omega
    · have := a.isLt; have hval := congrArg Fin.val hx₂; simp at hval; omega
    · exact Finset.disjoint_left.mp hdisjA ha (((liftFinEmb hn).injective hbeq) ▸ hb)

private lemma mem_cyclicallyStableFinsets_liftCycleFinset {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    liftCycleFinset hk hn i hi A ∈ Finset.cyclicallyStableFinsets n k := by
  have hA := Finset.mem_cyclicallyStableFinsets.mp A.2
  have hb := extraCycleElem_val_bounds hk hn i hi (schrijverCycleColoring k A)
  have hnotmem : extraCycleElem hk hn i hi A ∉ A.1.map (liftFinEmb hn) := by
    simp only [Finset.mem_map, Fin.ext_iff, extraCycleElem_val, liftFinEmb_val]
    rintro ⟨x, _, hx⟩; have := x.isLt; omega
  rw [Finset.mem_cyclicallyStableFinsets]
  refine ⟨?_, ?_⟩
  · rw [liftCycleFinset, Finset.card_insert_of_notMem hnotmem, Finset.card_map, hA.1]; omega
  · rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega)]
    refine ⟨Finset.isLinearlyStable_iff.mpr fun m hm ⟨hm0, hm1⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ?_⟩
    · simp only [liftCycleFinset, Finset.mem_insert, Finset.mem_map, Fin.ext_iff,
        extraCycleElem_val, liftFinEmb_val] at hm0 hm1
      rcases hm0 with hm0 | ⟨x, hx, hxm⟩ <;> rcases hm1 with hm1 | ⟨y, hy, hym⟩
      · omega
      · have := y.isLt; omega
      · have hxlt := x.isLt; have hxm' : x.val = 2 * k - 2 := by omega
        have hc : schrijverCycleColoring k A = true :=
          schrijverCycleColoring_eq_true_iff.mpr ⟨x, hx, hxm'⟩
        simp [hc] at hm1; omega
      · have hxlt := x.isLt; have hylt := y.isLt
        have hadj : (cycleGraph (2 * k - 1)).Adj x y :=
          (cycleGraph_fin_adj_iff (by omega) x y).mpr
            (Or.inl (by rw [show x.val + 1 = y.val by omega, Nat.mod_eq_of_lt hylt]))
        exact hA.2 hx hy ((cycleGraph (2 * k - 1)).ne_of_adj hadj) hadj
    · simp only [liftCycleFinset, Finset.mem_insert, Finset.mem_map, Fin.ext_iff,
        extraCycleElem_val, liftFinEmb_val] at h0 hlast
      rcases h0 with h0 | ⟨x, hx, hx0⟩
      · omega
      · rcases hlast with hlast | ⟨y, _, hylast⟩
        · have hc : schrijverCycleColoring k A = true := by
            by_contra hnc; simp only [Bool.not_eq_true] at hnc; simp [hnc] at hlast; omega
          obtain ⟨z, hz, hzk⟩ := schrijverCycleColoring_eq_true_iff.mp hc
          have hadj : (cycleGraph (2 * k - 1)).Adj z x :=
            (cycleGraph_fin_adj_iff (by omega) z x).mpr (Or.inl (by
              have heq : z.val + 1 = 2 * k - 1 := by omega
              rw [heq, Nat.mod_self]; exact hx0.symm))
          exact hA.2 hz hx ((cycleGraph (2 * k - 1)).ne_of_adj hadj) hadj
        · have := y.isLt; omega

private def liftCycleVertex {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (i : ℕ) (hi : i < n - 2 * k)
    (A : Finset.cyclicallyStableFinsets (2 * k - 1) (k - 1)) :
    Finset.cyclicallyStableFinsets n k :=
  ⟨liftCycleFinset hk hn i hi A, mem_cyclicallyStableFinsets_liftCycleFinset hk hn i hi A⟩

private def evenSingletonFinset {n k : ℕ} (hn : 2 * k ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image fun j ↦ ⟨2 * j.val, by omega⟩

private lemma mem_cyclicallyStableFinsets_evenSingleton {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    evenSingletonFinset hn ∈ Finset.cyclicallyStableFinsets n k := by
  rw [Finset.mem_cyclicallyStableFinsets]
  refine ⟨?_, ?_⟩
  · rw [evenSingletonFinset, Finset.card_image_of_injective, Finset.card_fin]
    intro a b hab; exact Fin.ext (by have := Fin.mk.inj hab; omega)
  · rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega)]
    refine ⟨Finset.isLinearlyStable_iff.mpr fun m hm ⟨h0, h1⟩ ↦ ?_, fun ⟨_, hlast⟩ ↦ ?_⟩
    · simp only [evenSingletonFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff] at h0 h1; omega
    · simp only [evenSingletonFinset, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff] at hlast; obtain ⟨j, hj⟩ := hlast; have := j.isLt; omega

private def evenSingletonVertex {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Finset.cyclicallyStableFinsets n k :=
  ⟨evenSingletonFinset hn, mem_cyclicallyStableFinsets_evenSingleton hk hn⟩

private def oddSingletonFinset {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩
    ((Finset.univ : Finset (Fin (k - 1))).image fun j ↦ ⟨2 * j.val + 1, by omega⟩)

private lemma mem_cyclicallyStableFinsets_oddSingleton {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    oddSingletonFinset hk hn ∈ Finset.cyclicallyStableFinsets n k := by
  have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉
      (Finset.univ : Finset (Fin (k - 1))).image fun j ↦ ⟨2 * j.val + 1, by omega⟩ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
    rintro ⟨j, hj⟩; have := j.isLt; omega
  rw [Finset.mem_cyclicallyStableFinsets]
  refine ⟨?_, ?_⟩
  · rw [oddSingletonFinset, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective,
      Finset.card_fin]
    · omega
    · intro a b hab; exact Fin.ext (by have := Fin.mk.inj hab; omega)
  · rw [Finset.isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega)]
    refine ⟨Finset.isLinearlyStable_iff.mpr fun m hm ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, _⟩ ↦ ?_⟩
    · simp only [oddSingletonFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, Fin.ext_iff] at h0 h1
      rcases h0 with h0 | ⟨j₀, hj₀⟩ <;> rcases h1 with h1 | ⟨j₁, hj₁⟩
      · omega
      · have := j₁.isLt; omega
      · have := j₀.isLt; omega
      · omega
    · simp only [oddSingletonFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, Fin.ext_iff] at h0; omega

private def oddSingletonVertex {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    Finset.cyclicallyStableFinsets n k :=
  ⟨oddSingletonFinset hk hn, mem_cyclicallyStableFinsets_oddSingleton hk hn⟩

private def oneSingletonVertex {n : ℕ} (i : Fin n) : Finset.cyclicallyStableFinsets n 1 :=
  ⟨{i}, Finset.mem_cyclicallyStableFinsets.mpr
    ⟨Finset.card_singleton i, Finset.isCyclicallyStable_singleton i⟩⟩

private noncomputable def pathBranchVertex {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k) (s : Fin (2 * k - 1)) :
    Finset.cyclicallyStableFinsets n k :=
  liftCycleVertex hk hn i hi
    (schrijverOddCycleIso hk ⟨(s.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩)

private lemma pathBranchVertex_injective {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k) :
    Function.Injective (pathBranchVertex hk hn i hi) := by
  intro s₁ s₂ h
  have hmap : (schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1),
      Nat.mod_lt _ (by omega)⟩).1.map (liftFinEmb hn) =
      (schrijverOddCycleIso hk ⟨(s₂.val + 1) % (2 * k - 1),
      Nat.mod_lt _ (by omega)⟩).1.map (liftFinEmb hn) := by
    rw [← liftCycleFinset_filter_lt hk hn i hi, ← liftCycleFinset_filter_lt hk hn i hi]
    exact congrArg (fun X : Finset.cyclicallyStableFinsets n k ↦
      X.1.filter fun x : Fin n ↦ x.val < 2 * k - 1) h
  have hA : (⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) =
      ⟨(s₂.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ :=
    (schrijverOddCycleIso hk).injective (Subtype.ext (Finset.map_injective _ hmap))
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt; have hval := Fin.mk.inj hA
  rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hval; exact Fin.ext (by omega)

private noncomputable def branchSetTwoLe {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : Fin (n - 2 * k + 2)) : Set (Finset.cyclicallyStableFinsets n k) :=
  if hi : i.val < n - 2 * k then Set.range (pathBranchVertex hk hn i.val hi)
  else if i.val = n - 2 * k then {evenSingletonVertex (by omega) hn}
  else {oddSingletonVertex hk hn}

private noncomputable def branchPathEquiv {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : Fin (n - 2 * k + 2)) (hi : i.val < n - 2 * k) :
    branchSetTwoLe hk hn i ≃ Fin (2 * k - 1) :=
  have hset : branchSetTwoLe hk hn i = Set.range (pathBranchVertex hk hn i.val hi) := by
    simp [branchSetTwoLe, hi]
  { toFun := fun x ↦ (by rw [← hset]; exact x.2 :
        x.1 ∈ Set.range (pathBranchVertex hk hn i.val hi)).choose
    invFun := fun s ↦ ⟨pathBranchVertex hk hn i.val hi s, by rw [hset]; exact ⟨s, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext (by rw [← hset]; exact x.2 :
        x.1 ∈ Set.range (pathBranchVertex hk hn i.val hi)).choose_spec
    right_inv := fun s ↦ pathBranchVertex_injective hk hn i.val hi
      (by rw [← hset]; exact (by rw [hset]; exact ⟨s, rfl⟩) :
        pathBranchVertex hk hn i.val hi s ∈
          Set.range (pathBranchVertex hk hn i.val hi)).choose_spec }

private noncomputable def branchTreeTwoLe {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : Fin (n - 2 * k + 2)) : SimpleGraph (branchSetTwoLe hk hn i) :=
  if hi : i.val < n - 2 * k then (pathGraph (2 * k - 1)).comap (branchPathEquiv hk hn i hi)
  else ⊥

/-- The `n - 2 * k + 2` branch sets of the odd $K_{n - 2k + 2}$-expansion of
`SimpleGraph.schrijverGraph n k` for `1 ≤ k` and `2 * k ≤ n`. -/
noncomputable def schrijverOddMinorBranchSet {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Fin (n - 2 * k + 2) → Set (Finset.cyclicallyStableFinsets n k) :=
  if hk2 : 2 ≤ k then branchSetTwoLe hk2 hn
  else fun i ↦
    have hk1 : k = 1 := by omega
    hk1 ▸ {oneSingletonVertex ⟨i.val, by omega⟩}

/-- Spanning tree structure on each branch set `schrijverOddMinorBranchSet hk hn i`:
`pathGraph (2 * k - 1)` on each of the first `n - 2 * k` path branches (when `2 ≤ k`), and `⊥`
on singleton branches. -/
noncomputable def schrijverOddMinorBranchTree {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (i : Fin (n - 2 * k + 2)) : SimpleGraph (schrijverOddMinorBranchSet hk hn i) :=
  if hk2 : 2 ≤ k then
    have hset : schrijverOddMinorBranchSet hk hn i = branchSetTwoLe hk2 hn i := by
      simp [schrijverOddMinorBranchSet, hk2]
    (branchTreeTwoLe hk2 hn i).comap fun x ↦ ⟨x.1, by rw [← hset]; exact x.2⟩
  else ⊥

/-- The vertex $2$-coloring `Finset.cyclicallyStableFinsets n k → Bool` of the odd
$K_{n - 2k + 2}$-expansion of `SimpleGraph.schrijverGraph n k`. -/
@[expose] def schrijverOddMinorColoring (n k : ℕ)
    (X : Finset.cyclicallyStableFinsets n k) : Bool :=
  decide (2 ≤ k ∧ (∃ x ∈ X.1, x.val = 2 * k - 2) ∧ (∃ x ∈ X.1, 2 * k - 1 ≤ x.val))

private lemma schrijverOddMinorColoring_pathBranchVertex {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k) (s : Fin (2 * k - 1)) :
    schrijverOddMinorColoring n k (pathBranchVertex hk hn i hi s) = decide (s.val % 2 = 1) := by
  set A := schrijverOddCycleIso hk ⟨(s.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
  have hb := extraCycleElem_val_bounds hk hn i hi (schrijverCycleColoring k A)
  have hge : ∃ x ∈ (pathBranchVertex hk hn i hi s).1, 2 * k - 1 ≤ x.val :=
    ⟨extraCycleElem hk hn i hi A, Finset.mem_insert_self _ _, by simp⟩
  have hex : (∃ x ∈ (pathBranchVertex hk hn i hi s).1, x.val = 2 * k - 2) ↔
      ∃ x ∈ A.1, x.val = 2 * k - 2 := by
    simp only [pathBranchVertex, liftCycleVertex, liftCycleFinset, Finset.mem_insert,
      Finset.mem_map]
    constructor
    · rintro ⟨x, rfl | ⟨a, ha, rfl⟩, hxval⟩
      · simp only [extraCycleElem_val] at hxval; omega
      · exact ⟨a, ha, hxval⟩
    · rintro ⟨a, ha, haval⟩; exact ⟨⟨a.val, by omega⟩, Or.inr ⟨a, ha, rfl⟩, haval⟩
  rw [← schrijverCycleColoring_oddCycle hk s, schrijverCycleColoring_eq_decide]
  simp only [schrijverOddMinorColoring, hk, hge, hex, true_and, and_true, decide_eq_decide]
  exact Iff.rfl

private lemma pathBranchVertex_adj_iff {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    (i : ℕ) (hi : i < n - 2 * k) (s₁ s₂ : Fin (2 * k - 1)) :
    (schrijverGraph n k).Adj (pathBranchVertex hk hn i hi s₁) (pathBranchVertex hk hn i hi s₂) ↔
      (pathGraph (2 * k - 1)).Adj s₁ s₂ := by
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  rw [schrijverGraph_adj_iff_disjoint (by omega), pathGraph_adj]
  set t₁ : Fin (2 * k - 1) := ⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
  set t₂ : Fin (2 * k - 1) := ⟨(s₂.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
  set A₁ := schrijverOddCycleIso hk t₁; set A₂ := schrijverOddCycleIso hk t₂
  change Disjoint (liftCycleFinset hk hn i hi A₁) (liftCycleFinset hk hn i hi A₂) ↔ _
  rw [disjoint_liftCycleFinset_iff hk hn hi hi A₁ A₂,
    ← schrijverGraph_adj_iff_disjoint (by omega), (schrijverOddCycleIso hk).map_rel_iff,
    cycleGraph_fin_adj_iff (by omega)]
  have hne_iff : extraCycleElem hk hn i hi A₁ ≠ extraCycleElem hk hn i hi A₂ ↔
      decide (s₁.val % 2 = 1) ≠ decide (s₂.val % 2 = 1) := by
    rw [← schrijverCycleColoring_oddCycle hk s₁, ← schrijverCycleColoring_oddCycle hk s₂]
    simp only [ne_eq, Fin.ext_iff, extraCycleElem_val]
    cases h1 : schrijverCycleColoring k A₁ <;> cases h2 : schrijverCycleColoring k A₂ <;> simp
  rw [hne_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · have hmod : (s₁.val + 1 + 1) % (2 * k - 1) = (s₂.val + 1) % (2 * k - 1) := by
        simpa [t₁, t₂, Nat.mod_add_mod] using h
      rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hmod
      by_cases h1 : s₁.val % 2 = 1 <;> by_cases h2 : s₂.val % 2 = 1 <;> simp_all <;> omega
    · have hmod : (s₂.val + 1 + 1) % (2 * k - 1) = (s₁.val + 1) % (2 * k - 1) := by
        simpa [t₁, t₂, Nat.mod_add_mod] using h
      rw [mod_eq_mod_iff_of_lt (by omega) (by omega)] at hmod
      by_cases h1 : s₁.val % 2 = 1 <;> by_cases h2 : s₂.val % 2 = 1 <;> simp_all <;> omega
  · intro hadjP
    refine ⟨?_, ?_⟩
    · rcases hadjP with h | h <;>
        by_cases h1 : s₁.val % 2 = 1 <;> by_cases h2 : s₂.val % 2 = 1 <;> simp_all <;> omega
    · rcases hadjP with h | h
      · left; simp [t₁, t₂, Nat.mod_add_mod, h]
      · right; simp [t₁, t₂, Nat.mod_add_mod, h]

private lemma isTree_of_eq_singleton {V : Type*} {S : Set V} (G : SimpleGraph S) {v : V}
    (hS : S = {v}) : G.IsTree := by
  subst hS
  have : Nonempty ({v} : Set V) := ⟨⟨v, Set.mem_singleton v⟩⟩
  have : Subsingleton ({v} : Set V) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  exact IsTree.of_subsingleton

private theorem schrijverGraph_isOddCliqueExpansion_twoLe {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k ≤ n) :
    IsOddCliqueExpansion (schrijverGraph n k) (n - 2 * k + 2)
      (branchSetTwoLe hk hn) (branchTreeTwoLe hk hn) (schrijverOddMinorColoring n k) := by
  have hbranch_lt : ∀ (i : Fin (n - 2 * k + 2)) (hi : i.val < n - 2 * k),
      branchSetTwoLe hk hn i = Set.range (pathBranchVertex hk hn i.val hi) := by
    intro i hi; simp [branchSetTwoLe, hi]
  have hbranch_even : ∀ (i : Fin (n - 2 * k + 2)) (_ : i.val = n - 2 * k),
      branchSetTwoLe hk hn i = {evenSingletonVertex (by omega) hn} := by
    intro i heq; simp [branchSetTwoLe, heq]
  have hbranch_odd : ∀ (i : Fin (n - 2 * k + 2)) (_ : ¬ i.val < n - 2 * k)
      (_ : i.val ≠ n - 2 * k),
      branchSetTwoLe hk hn i = {oddSingletonVertex hk hn} := by
    intro i hlt hne; simp [branchSetTwoLe, hlt, hne]
  refine IsOddCliqueExpansion.of_proper_on_branch ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    by_cases hi : i.val < n - 2 * k
    · rw [hbranch_lt i hi]
      exact ⟨pathBranchVertex hk hn i.val hi ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    · by_cases heq : i.val = n - 2 * k
      · rw [hbranch_even i heq]; exact Set.singleton_nonempty _
      · rw [hbranch_odd i hi heq]; exact Set.singleton_nonempty _
  · intro i
    by_cases hi : i.val < n - 2 * k
    · have htree : branchTreeTwoLe hk hn i = (pathGraph (2 * k - 1)).comap
          (branchPathEquiv hk hn i hi) := by simp [branchTreeTwoLe, hi]
      rw [htree]
      let iso : ((pathGraph (2 * k - 1)).comap (branchPathEquiv hk hn i hi)) ≃g
          pathGraph (2 * k - 1) :=
        { toEquiv := branchPathEquiv hk hn i hi, map_rel_iff' := Iff.rfl }
      exact iso.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
    · by_cases heq : i.val = n - 2 * k
      · exact isTree_of_eq_singleton _ (hbranch_even i heq)
      · exact isTree_of_eq_singleton _ (hbranch_odd i hi heq)
  · intro i u v hadj
    by_cases hi : i.val < n - 2 * k
    · have htree : branchTreeTwoLe hk hn i = (pathGraph (2 * k - 1)).comap
          (branchPathEquiv hk hn i hi) := by simp [branchTreeTwoLe, hi]
      rw [htree] at hadj
      have hu : pathBranchVertex hk hn i.val hi (branchPathEquiv hk hn i hi u) = u.1 :=
        (by rw [← hbranch_lt i hi]; exact u.2 :
          u.1 ∈ Set.range (pathBranchVertex hk hn i.val hi)).choose_spec
      have hv : pathBranchVertex hk hn i.val hi (branchPathEquiv hk hn i hi v) = v.1 :=
        (by rw [← hbranch_lt i hi]; exact v.2 :
          v.1 ∈ Set.range (pathBranchVertex hk hn i.val hi)).choose_spec
      rw [← hu, ← hv]; exact (pathBranchVertex_adj_iff hk hn i.val hi _ _).mpr hadj
    · have htree : branchTreeTwoLe hk hn i = ⊥ := by simp [branchTreeTwoLe, hi]
      rw [htree] at hadj; exact False.elim hadj
  · intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have hilt := i.isLt; have hjlt := j.isLt
    rw [Set.disjoint_left]; intro X hXi hXj
    by_cases hj : j.val < n - 2 * k
    · rw [hbranch_lt i (by omega)] at hXi; rw [hbranch_lt j hj] at hXj
      obtain ⟨s₁, rfl⟩ := hXi; obtain ⟨s₂, hs₂⟩ := hXj
      set A₁ := schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
      set A₂ := schrijverOddCycleIso hk ⟨(s₂.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
      have hA_map : A₂.1.map (liftFinEmb hn) = A₁.1.map (liftFinEmb hn) := by
        rw [← liftCycleFinset_filter_lt hk hn j.val hj,
          ← liftCycleFinset_filter_lt hk hn i.val (by omega)]
        exact congrArg (fun Y : Finset.cyclicallyStableFinsets n k ↦
          Y.1.filter fun x : Fin n ↦ x.val < 2 * k - 1) hs₂
      have hA_eq : A₂ = A₁ := Subtype.ext (Finset.map_injective _ hA_map)
      have hb₁ := extraCycleElem_val_bounds hk hn i.val (by omega) (schrijverCycleColoring k A₁)
      have hextra : extraCycleElem hk hn j.val hj A₂ ∈
          liftCycleFinset hk hn i.val (by omega) A₁ := by
        have hset_eq : liftCycleFinset hk hn j.val hj A₂ =
            liftCycleFinset hk hn i.val (by omega) A₁ := congrArg Subtype.val hs₂
        rw [← hset_eq]; exact Finset.mem_insert_self _ _
      simp only [liftCycleFinset, Finset.mem_insert, Finset.mem_map, Fin.ext_iff,
        extraCycleElem_val, liftFinEmb_val, hA_eq] at hextra
      rcases hextra with hval | ⟨a, _, hval⟩
      · omega
      · have := a.isLt; omega
    · by_cases hi : i.val < n - 2 * k
      · rw [hbranch_lt i hi] at hXi; obtain ⟨s₁, rfl⟩ := hXi
        set A₁ := schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
        have hb₁ := extraCycleElem_val_bounds hk hn i.val hi (schrijverCycleColoring k A₁)
        by_cases hjeq : j.val = n - 2 * k
        · rw [hbranch_even j hjeq, Set.mem_singleton_iff] at hXj
          have hextra : extraCycleElem hk hn i.val hi A₁ ∈
              (evenSingletonVertex (by omega) hn).1 := by
            rw [← hXj]; exact Finset.mem_insert_self _ _
          simp only [evenSingletonVertex, evenSingletonFinset, Finset.mem_image,
            Finset.mem_univ, true_and, Fin.ext_iff, extraCycleElem_val] at hextra
          obtain ⟨m, hm⟩ := hextra; have := m.isLt; omega
        · rw [hbranch_odd j hj hjeq, Set.mem_singleton_iff] at hXj
          have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ (pathBranchVertex hk hn i.val hi s₁).1 := by
            rw [hXj]; exact Finset.mem_insert_self _ _
          simp only [pathBranchVertex, liftCycleVertex, liftCycleFinset, Finset.mem_insert,
            Finset.mem_map, Fin.ext_iff, extraCycleElem_val, liftFinEmb_val] at hlast
          rcases hlast with hval | ⟨a, _, hval⟩
          · have hc : schrijverCycleColoring k
                (schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1),
                  Nat.mod_lt _ (by omega)⟩) = true := by
              by_contra hnc; simp only [Bool.not_eq_true] at hnc; simp [hnc] at hval; omega
            obtain ⟨z, hz, hzk⟩ := schrijverCycleColoring_eq_true_iff.mp hc
            have hzmem : (⟨2 * k - 2, by omega⟩ : Fin n) ∈ (oddSingletonVertex hk hn).1 := by
              rw [← hXj]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hz, Fin.ext hzk⟩)
            simp only [oddSingletonVertex, oddSingletonFinset, Finset.mem_insert,
              Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at hzmem
            rcases hzmem with hz0 | ⟨m, hm⟩
            · omega
            · have := m.isLt; omega
          · have := a.isLt; omega
      · have hige : n - 2 * k ≤ i.val := Nat.not_lt.mp hi
        rw [hbranch_even i (by omega), Set.mem_singleton_iff] at hXi
        rw [hbranch_odd j hj (by omega), Set.mem_singleton_iff] at hXj
        have h0 : (⟨0, by omega⟩ : Fin n) ∈ (oddSingletonVertex hk hn).1 := by
          rw [← hXj, hXi]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        simp only [oddSingletonVertex, oddSingletonFinset, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at h0
        rcases h0 with h0 | ⟨m, hm⟩ <;> omega
  · intro i X Y hXi hYi hadj
    by_cases hi : i.val < n - 2 * k
    · rw [hbranch_lt i hi] at hXi hYi
      obtain ⟨s₁, rfl⟩ := hXi; obtain ⟨s₂, rfl⟩ := hYi
      have hadjP := (pathBranchVertex_adj_iff hk hn i.val hi s₁ s₂).mp hadj
      rw [schrijverOddMinorColoring_pathBranchVertex, schrijverOddMinorColoring_pathBranchVertex]
      rcases pathGraph_adj.mp hadjP with h | h <;>
        by_cases h1 : s₁.val % 2 = 1 <;> by_cases h2 : s₂.val % 2 = 1 <;> simp_all <;> omega
    · by_cases heq : i.val = n - 2 * k
      · rw [hbranch_even i heq, Set.mem_singleton_iff] at hXi hYi; subst hXi hYi
        exact False.elim ((schrijverGraph n k).loopless.irrefl _ hadj)
      · rw [hbranch_odd i hi heq, Set.mem_singleton_iff] at hXi hYi; subst hXi hYi
        exact False.elim ((schrijverGraph n k).loopless.irrefl _ hadj)
  · intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · obtain ⟨y, hy, x, hx, hadj, hc⟩ := this hij.symm (by omega)
      exact ⟨x, hx, y, hy, hadj.symm, hc.symm⟩
    have hilt := i.isLt; have hjlt := j.isLt
    let s₀ : Fin (2 * k - 1) := ⟨0, by omega⟩; let s₁ : Fin (2 * k - 1) := ⟨2 * k - 2, by omega⟩
    have hs₀_iso : (schrijverOddCycleIso hk ⟨(s₀.val + 1) % (2 * k - 1),
        Nat.mod_lt _ (by omega)⟩).1 = schrijverSpecialOddSet k := by
      have heq : (⟨(s₀.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) =
          ⟨1, by omega⟩ := Fin.ext (by dsimp only [s₀]; exact Nat.mod_eq_of_lt (by omega))
      rw [heq, schrijverSpecialOddSet_eq_oddCycle hk]
    have hs₁_iso : (schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1),
        Nat.mod_lt _ (by omega)⟩).1 = schrijverSpecialEvenSet k := by
      have heq : (⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) =
          ⟨0, by omega⟩ := Fin.ext (by
        dsimp only [s₁]
        have h1 : 2 * k - 2 + 1 = 2 * k - 1 := by omega
        rw [h1, Nat.mod_self])
      rw [heq, schrijverSpecialEvenSet_eq_oddCycle hk]
    have hcol_even_sing :
        schrijverOddMinorColoring n k (evenSingletonVertex (by omega) hn) = false := by
      simp only [schrijverOddMinorColoring, evenSingletonVertex, evenSingletonFinset,
        Finset.mem_image, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_and]
      intro _ _ ⟨x, ⟨m, hm⟩, hxge⟩; have := m.isLt; have := Fin.mk.inj hm; omega
    have hcol_odd_sing :
        schrijverOddMinorColoring n k (oddSingletonVertex hk hn) = false := by
      simp only [schrijverOddMinorColoring, oddSingletonVertex, oddSingletonFinset,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
        decide_eq_false_iff_not, not_and]
      intro _ ⟨x, hx, hxval⟩
      rcases hx with hx0 | ⟨m, hm⟩
      · omega
      · have := m.isLt; omega
    by_cases hj : j.val < n - 2 * k
    · refine ⟨pathBranchVertex hk hn i.val (by omega) s₀,
        by rw [hbranch_lt i (by omega)]; exact ⟨s₀, rfl⟩,
        pathBranchVertex hk hn j.val hj s₁, by rw [hbranch_lt j hj]; exact ⟨s₁, rfl⟩, ?_, ?_⟩
      · rw [schrijverGraph_adj_iff_disjoint (by omega)]
        change Disjoint (liftCycleFinset hk hn i.val (by omega) _)
          (liftCycleFinset hk hn j.val hj _)
        rw [disjoint_liftCycleFinset_iff hk hn (by omega) hj]
        refine ⟨fun heq ↦ ?_, ?_⟩
        · have hval := congrArg Fin.val heq
          simp only [extraCycleElem_val] at hval
          rw [schrijverCycleColoring_oddCycle, schrijverCycleColoring_oddCycle,
            show decide (s₀.val % 2 = 1) = false from rfl,
            show decide (s₁.val % 2 = 1) = false from decide_eq_false (by dsimp [s₁]; omega)]
            at hval
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval; omega
        · rw [hs₀_iso, hs₁_iso]; exact disjoint_schrijverSpecialOddSet_evenSet k
      · rw [schrijverOddMinorColoring_pathBranchVertex,
          schrijverOddMinorColoring_pathBranchVertex]; simp [s₀, s₁]; omega
    · by_cases hi : i.val < n - 2 * k
      · have hbi0 := (extraCycleElem_val_bounds hk hn i.val hi false)
        have hbi1 := (extraCycleElem_val_bounds hk hn i.val hi true)
        by_cases hjeq : j.val = n - 2 * k
        · refine ⟨pathBranchVertex hk hn i.val hi s₀,
            by rw [hbranch_lt i hi]; exact ⟨s₀, rfl⟩,
            evenSingletonVertex (by omega) hn,
            by rw [hbranch_even j hjeq]; exact Set.mem_singleton _, ?_, ?_⟩
          · rw [schrijverGraph_adj_iff_disjoint (by omega), Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [pathBranchVertex, liftCycleVertex, liftCycleFinset,
              Finset.mem_insert, Finset.mem_map] at hx₁
            simp only [evenSingletonVertex, evenSingletonFinset, Finset.mem_image,
              Finset.mem_univ, true_and] at hx₂
            obtain ⟨m, hm⟩ := hx₂; have := m.isLt
            rcases hx₁ with rfl | ⟨a, ha, rfl⟩
            · have := Fin.mk.inj hm
              cases schrijverCycleColoring k (schrijverOddCycleIso hk ⟨(s₀.val + 1) % (2 * k - 1),
                Nat.mod_lt _ (by omega)⟩) <;> simp_all <;> omega
            · have := Fin.mk.inj hm; rw [hs₀_iso, mem_schrijverSpecialOddSet_iff] at ha
              obtain ⟨r, hr⟩ := ha; omega
          · rw [schrijverOddMinorColoring_pathBranchVertex, hcol_even_sing]; simp [s₀]
        · refine ⟨pathBranchVertex hk hn i.val hi s₁,
            by rw [hbranch_lt i hi]; exact ⟨s₁, rfl⟩,
            oddSingletonVertex hk hn,
            by rw [hbranch_odd j hj hjeq]; exact Set.mem_singleton _, ?_, ?_⟩
          · rw [schrijverGraph_adj_iff_disjoint (by omega), Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [pathBranchVertex, liftCycleVertex, liftCycleFinset,
              Finset.mem_insert, Finset.mem_map] at hx₁
            simp only [oddSingletonVertex, oddSingletonFinset, Finset.mem_insert,
              Finset.mem_image, Finset.mem_univ, true_and] at hx₂
            rcases hx₁ with rfl | ⟨a, ha, rfl⟩
            · rcases hx₂ with hx₂ | ⟨m, hm⟩
              · have hc1 : schrijverCycleColoring k
                    (schrijverOddCycleIso hk ⟨(s₁.val + 1) % (2 * k - 1),
                      Nat.mod_lt _ (by omega)⟩) = false := by
                  rw [schrijverCycleColoring_oddCycle]; simp [s₁]; omega
                have hval := congrArg Fin.val hx₂
                simp [extraCycleElem_val, hc1] at hval; omega
              · have := m.isLt; have := Fin.mk.inj hm
                cases schrijverCycleColoring k (schrijverOddCycleIso hk
                  ⟨(s₁.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩) <;> simp_all <;> omega
            · rw [hs₁_iso, mem_schrijverSpecialEvenSet_iff] at ha; obtain ⟨r, hr⟩ := ha
              rcases hx₂ with hx₂ | ⟨m, hm⟩
              · have := a.isLt; have := Fin.mk.inj hx₂; omega
              · have := Fin.mk.inj hm; omega
          · rw [schrijverOddMinorColoring_pathBranchVertex, hcol_odd_sing]; simp [s₁]; omega
      · have hige : n - 2 * k ≤ i.val := Nat.not_lt.mp hi
        have hieq : i.val = n - 2 * k := by omega
        have hjne : j.val ≠ n - 2 * k := by omega
        refine ⟨evenSingletonVertex (by omega) hn,
          by rw [hbranch_even i hieq]; exact Set.mem_singleton _,
          oddSingletonVertex hk hn,
          by rw [hbranch_odd j hj hjne]; exact Set.mem_singleton _, ?_, ?_⟩
        · rw [schrijverGraph_adj_iff_disjoint (by omega), Finset.disjoint_left]; intro x hx₁ hx₂
          simp only [evenSingletonVertex, evenSingletonFinset, Finset.mem_image,
            Finset.mem_univ, true_and] at hx₁
          simp only [oddSingletonVertex, oddSingletonFinset, Finset.mem_insert,
            Finset.mem_image, Finset.mem_univ, true_and] at hx₂
          obtain ⟨m₁, hm₁⟩ := hx₁; have := m₁.isLt
          rcases hx₂ with hx₂ | ⟨m₂, hm₂⟩
          · have := Fin.mk.inj hm₁; have := Fin.mk.inj hx₂; omega
          · have := Fin.mk.inj hm₁; have := Fin.mk.inj hm₂; omega
        · rw [hcol_even_sing, hcol_odd_sing]

private theorem schrijverGraph_isOddCliqueExpansion_one {n : ℕ} (hn : 2 ≤ n) :
    IsOddCliqueExpansion (schrijverGraph n 1) (n - 2 * 1 + 2)
      (schrijverOddMinorBranchSet (le_refl 1) hn) (schrijverOddMinorBranchTree (le_refl 1) hn)
      (schrijverOddMinorColoring n 1) := by
  have hbranch : ∀ i : Fin (n - 2 * 1 + 2),
      schrijverOddMinorBranchSet (le_refl 1) hn i = {oneSingletonVertex ⟨i.val, by omega⟩} := by
    intro i; simp [schrijverOddMinorBranchSet]
  refine IsOddCliqueExpansion.of_proper_on_branch ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; rw [hbranch i]; exact Set.singleton_nonempty _
  · intro i; exact isTree_of_eq_singleton _ (hbranch i)
  · intro i u v hadj; simp [schrijverOddMinorBranchTree] at hadj
  · intro i j hij; rw [hbranch i, hbranch j, Set.disjoint_singleton]; intro heq
    exact hij (Fin.ext (Fin.mk.inj (Finset.singleton_injective (Subtype.mk.inj heq))))
  · intro i X Y hXi hYi hadj
    rw [hbranch i, Set.mem_singleton_iff] at hXi hYi; subst hXi hYi
    exact False.elim ((schrijverGraph n 1).loopless.irrefl _ hadj)
  · intro i j hij
    refine ⟨oneSingletonVertex ⟨i.val, by omega⟩, by rw [hbranch i]; exact Set.mem_singleton _,
      oneSingletonVertex ⟨j.val, by omega⟩, by rw [hbranch j]; exact Set.mem_singleton _, ?_, ?_⟩
    · rw [schrijverGraph_adj_iff_disjoint (le_refl 1)]
      simp [oneSingletonVertex, Fin.ext_iff, Fin.val_ne_of_ne hij]
    · simp [schrijverOddMinorColoring]

/-- The family `schrijverOddMinorBranchSet`, `schrijverOddMinorBranchTree`, and
`schrijverOddMinorColoring` forms an odd $K_{n - 2k + 2}$-expansion of
`SimpleGraph.schrijverGraph n k` for every `1 ≤ k` and `2 * k ≤ n`. -/
theorem schrijverGraph_isOddCliqueExpansion {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    IsOddCliqueExpansion (schrijverGraph n k) (n - 2 * k + 2)
      (schrijverOddMinorBranchSet hk hn) (schrijverOddMinorBranchTree hk hn)
      (schrijverOddMinorColoring n k) := by
  by_cases hk2 : 2 ≤ k
  · have hset : schrijverOddMinorBranchSet hk hn = branchSetTwoLe hk2 hn := by
      simp [schrijverOddMinorBranchSet, hk2]
    have htree : schrijverOddMinorBranchTree hk hn =
        fun i ↦ (branchTreeTwoLe hk2 hn i).comap fun x ↦ ⟨x.1, by rw [← hset]; exact x.2⟩ := by
      funext i; simp [schrijverOddMinorBranchTree, hk2]
    obtain ⟨hne, htr, hsub, hdisj, hprop, hmono⟩ :=
      schrijverGraph_isOddCliqueExpansion_twoLe hk2 hn
    refine ⟨fun i ↦ by rw [hset]; exact hne i, fun i ↦ ?_, fun i u v hadj ↦ ?_,
      fun _ _ hij ↦ by rw [hset]; exact hdisj hij,
      fun i u v hadj ↦ ?_,
      fun _ _ hij ↦ by simpa only [hset] using hmono hij⟩
    · rw [htree]
      let iso : ((branchTreeTwoLe hk2 hn i).comap
          (fun x : schrijverOddMinorBranchSet hk hn i ↦ ⟨x.1, by rw [← hset]; exact x.2⟩)) ≃g
          branchTreeTwoLe hk2 hn i :=
        { toEquiv := { toFun := fun x ↦ ⟨x.1, by rw [← hset]; exact x.2⟩
                       invFun := fun x ↦ ⟨x.1, by rw [hset]; exact x.2⟩
                       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      exact iso.isTree_iff.mpr (htr i)
    · rw [htree] at hadj
      exact hsub i ⟨u.1, by rw [← hset]; exact u.2⟩ ⟨v.1, by rw [← hset]; exact v.2⟩ hadj
    · rw [htree] at hadj
      exact hprop i ⟨u.1, by rw [← hset]; exact u.2⟩ ⟨v.1, by rw [← hset]; exact v.2⟩ hadj
  · have hk1 : k = 1 := by omega
    subst hk1; exact schrijverGraph_isOddCliqueExpansion_one hn

end OddCliqueExpansionConstruction

/-! ### 2. Main Theorems: Odd Clique Minors in Schrijver and Kneser Graphs -/

section MainTheorems

/-- For all positive integers `n, k` with `2 * k ≤ n`, the Schrijver graph
`SimpleGraph.schrijverGraph n k` contains $K_{n - 2k + 2}$ as an odd minor. -/
theorem schrijverGraph_hasOddCliqueMinor {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (schrijverGraph n k).HasOddCliqueMinor (n - 2 * k + 2) :=
  (hasOddCliqueMinor_iff_exists_isOddCliqueExpansion _ _).mpr
    ⟨schrijverOddMinorBranchSet hk hn, schrijverOddMinorBranchTree hk hn,
      schrijverOddMinorColoring n k, schrijverGraph_isOddCliqueExpansion hk hn⟩

/-- For all positive integers `n, k` with `2 * k ≤ n`, the Kneser graph
`SimpleGraph.kneserGraph (Fin n) k` contains $K_{n - 2k + 2}$ as an odd minor. -/
theorem kneserGraph_hasOddCliqueMinor {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph (Fin n) k).HasOddCliqueMinor (n - 2 * k + 2) :=
  IsOddMinor.of_embedding (schrijverGraphEmbeddingKneser n k)
    (schrijverGraph_hasOddCliqueMinor hk hn)

/-- Odd Hadwiger's conjecture for Schrijver graphs: for `1 ≤ k` and `2 * k ≤ n`,
`SimpleGraph.schrijverGraph n k` contains $K_t$ as an odd minor whenever
`(t : ℕ∞) ≤ (SimpleGraph.schrijverGraph n k).chromaticNumber`. -/
theorem oddHadwiger_for_schrijverGraph {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : (t : ℕ∞) ≤ (schrijverGraph n k).chromaticNumber) :
    (schrijverGraph n k).HasOddCliqueMinor t := by
  rw [chromaticNumber_schrijverGraph hk hn, Nat.cast_le] at ht
  exact (schrijverGraph_hasOddCliqueMinor hk hn).mono ht

/-- Odd Hadwiger's conjecture for Kneser graphs: for `1 ≤ k` and `2 * k ≤ n`,
`SimpleGraph.kneserGraph (Fin n) k` contains $K_t$ as an odd minor whenever
`(t : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber`. -/
theorem oddHadwiger_for_kneserGraph {n k t : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : (t : ℕ∞) ≤ (kneserGraph (Fin n) k).chromaticNumber) :
    (kneserGraph (Fin n) k).HasOddCliqueMinor t := by
  rw [chromaticNumber_kneserGraph_fin hk hn, Nat.cast_le] at ht
  exact (kneserGraph_hasOddCliqueMinor hk hn).mono ht

/-- Concrete odd $K_8$-minor witness in the Schrijver graph $S(14, 4)$. -/
theorem schrijverGraph_fourteen_four_hasOddCliqueMinor_eight :
    (schrijverGraph 14 4).HasOddCliqueMinor 8 :=
  schrijverGraph_hasOddCliqueMinor (by omega) (by omega)

end MainTheorems

end Papers.arxiv_2312_17130
