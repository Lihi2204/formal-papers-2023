module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.LPT
public import Papers.arxiv_2305_04788.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fairness Among Three Agents (`tEFX` or Proportionality) and Non-Degenerate Reduction

This module formalizes Section 4 and Appendix A of *Fair and Efficient Allocation of Indivisible
Chores with Surplus* (`arXiv:2305.04788`):

* **Algorithm 2 (`\label{greedy}`, `EFX-Identical`) & Lemma 3:**
  directly instantiated via `Cslib.Algorithms.Lean.Scheduling.lptSchedule` on
  `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`.
* **Invariants 1–3, Observation 7, Lemma 4, Lemma 5 (`main.tex:558-575`), and
  Observations 8–10.**
* **Theorem 2 (`\label{EFXmainthmintro2}`, `main.tex:202-209`):** constructive `≤ m`-iteration
  algorithm returning a complete allocation for 3 agents that is either proportional or `tEFX`
  (directly for all additive disutility instances).
* **Appendix A Lemma (`\label{non-degeneracy-technical}` / `\label{non-degeneracy-main}`,
  `main.tex:636-657`):** perturbation reduction to non-degenerate instances for `tEFX`.

## Main definitions

* `Papers.arxiv_2305_04788.efxIdenticalAlloc`: Algorithm 2 (`EFX-Identical`) built on
  `Cslib.Algorithms.Lean.Scheduling.lptSchedule`.
* `Papers.arxiv_2305_04788.Inv1`, `Papers.arxiv_2305_04788.Inv2`,
  `Papers.arxiv_2305_04788.Inv3`, `Papers.arxiv_2305_04788.potential`: the three loop
  invariants and potential `|X_1| + |X_2|` of Section 4.
* `Papers.arxiv_2305_04788.perturbedValuation`: Appendix A perturbation
  `d'_i(c_j) = d_i(c_j) + ε · 2^{j+1}`.

## Main results

* `Papers.arxiv_2305_04788.isChoreEFX_efxIdenticalAlloc`: Lemma 3.
* `Papers.arxiv_2305_04788.obs_move_c`: Observation 7.
* `Papers.arxiv_2305_04788.lemma_good_case`: Lemma 4.
* `Papers.arxiv_2305_04788.lemma_bad_case_invariants`: Lemma at `main.tex:558-560`.
* `Papers.arxiv_2305_04788.obs_prop_3`, `Papers.arxiv_2305_04788.obs_prop_2`,
  `Papers.arxiv_2305_04788.obs_prop_1`: Observations 8–10.
* `Papers.arxiv_2305_04788.exists_proportional_or_tEFX_three_agents` and
  `Papers.arxiv_2305_04788.three_agents_per_agent_prop_or_tEFX`: Theorem 2.
* `Papers.arxiv_2305_04788.nonDegeneracy_strict_preserved`,
  `Papers.arxiv_2305_04788.nonDegeneracy_perturbed_isNonDegenerate`,
  `Papers.arxiv_2305_04788.nonDegeneracy_tEFX_transfer`,
  `Papers.arxiv_2305_04788.exists_tEFX_of_forall_nonDegenerate`: Appendix A.
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean.Scheduling

private lemma bundleVal_erase_add {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (i : Fin n) {S : Finset (Fin m)} {c : Fin m} (hc : c ∈ S) :
    d.bundleVal i (S.erase c) + d.weight i c = d.bundleVal i S := by
  rw [← Finset.sdiff_singleton_eq_erase]
  exact d.bundleVal_sdiff_singleton_add hc

/-! ### Algorithm 2 (`\label{greedy}`, `EFX-Identical`) and Lemma 3 -/

/-- Algorithm 2 (`main.tex:487-500`, `EFX-Identical`): sorts chores in
non-increasing order of disutility `w` and greedily assigns each chore to an agent of minimum
current bundle disutility, instantiated via `Cslib.Algorithms.Lean.Scheduling.lptSchedule`. -/
noncomputable def efxIdenticalAlloc {n m : ℕ} [NeZero n] (w : Fin m → ℝ) : BundleAllocation n m :=
  BundleAllocation.ofAssignment (lptSchedule (m := n) w)

/-- Algorithm 2 returns a complete allocation of all `m` chores. -/
theorem isComplete_efxIdenticalAlloc {n m : ℕ} [NeZero n] (w : Fin m → ℝ) :
    (efxIdenticalAlloc (n := n) w).IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

/-- Lemma 3 (`main.tex:503-515`): when all agents share the same
nonnegative additive disutility function `w`, Algorithm 2 (`efxIdenticalAlloc`, executing `m`
greedy rounds on the sorted order `lptOrder w`) returns a complete `EFX` allocation. -/
theorem isChoreEFX_efxIdenticalAlloc {n m : ℕ} [NeZero n]
    {d : AdditiveValuation n m ℝ} {w : Fin m → ℝ}
    (hident : ∀ i c, d.weight i c = w c) :
    IsChoreEFX d (efxIdenticalAlloc (n := n) w) := by
  have hw_nn : ∀ c, 0 ≤ w c := fun c ↦ by
    rw [← hident ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ c]
    exact d.weight_nonneg _ c
  let e : Equiv.Perm (Fin m) := lptOrder w
  let q : Fin m → ℝ := w ∘ e
  let τ : Fin m → Fin n := listSchedule (m := n) q
  let σ : Fin m → Fin n := lptSchedule (m := n) w
  have hanti : Antitone q := antitone_comp_lptOrder w
  have hls : IsListSchedule q τ := isListSchedule_listSchedule (m := n) q
  have hσ_eq : ∀ c : Fin m, σ c = τ (e.symm c) := fun c ↦ by
    simp [σ, τ, q, e, lptSchedule_def]
  have hbundle_eq_load : ∀ i k : Fin n,
      d.bundleVal i ((efxIdenticalAlloc (n := n) w).bundle k) = load q τ k := by
    intro i k
    rw [load_def]
    simp only [AdditiveValuation.bundleVal, efxIdenticalAlloc, BundleAllocation.ofAssignment]
    have h1 : ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ σ c = k), d.weight i c =
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ σ c = k), w c :=
      Finset.sum_congr rfl fun c _ ↦ hident i c
    rw [h1]
    refine Finset.sum_bij (fun c _ ↦ e.symm c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rwa [← hσ_eq c]
    · intro c₁ _ c₂ _ hEq
      exact e.symm.injective hEq
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨e r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply r⟩
      rw [hσ_eq, e.symm_apply_apply]
      exact hr
    · intro c _
      simp [q]
  intro i j c hc
  have hσc : σ c = i := BundleAllocation.mem_ofAssignment.mp hc
  let k₀ : Fin m := e.symm c
  have hτk₀ : τ k₀ = i := by rw [← hσ_eq c]; exact hσc
  let S_i : Finset (Fin m) := Finset.univ.filter fun k ↦ τ k = i
  have hS_i_ne : S_i.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτk₀⟩⟩
  let kMax : Fin m := S_i.max' hS_i_ne
  have hkMax_mem : kMax ∈ S_i := Finset.max'_mem S_i hS_i_ne
  have hτkMax : τ kMax = i := (Finset.mem_filter.mp hkMax_mem).2
  have hk₀_le : k₀ ≤ kMax := Finset.le_max' S_i k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτk₀⟩)
  have hq_le : q kMax ≤ w c := by
    have h1 : q kMax ≤ q k₀ := hanti hk₀_le
    simpa [q, k₀] using h1
  -- load q τ i - q kMax = prefixLoad q τ kMax i
  have herase_eq_pref : load q τ i - q kMax = prefixLoad q τ kMax i := by
    have hfilt_eq : S_i.erase kMax =
        Finset.univ.filter fun k : Fin m ↦ k.val < kMax.val ∧ τ k = i := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S_i]
      constructor
      · rintro ⟨hne, hτk⟩
        have hle : k ≤ kMax := Finset.le_max' S_i k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτk⟩)
        have hlt : k < kMax := lt_of_le_of_ne hle hne
        exact ⟨hlt, hτk⟩
      · rintro ⟨hlt, hτk⟩
        exact ⟨Fin.ne_of_lt hlt, hτk⟩
    have hsum_add : ∑ k ∈ S_i.erase kMax, q k + q kMax = load q τ i := by
      rw [load_def]
      exact Finset.sum_erase_add S_i q hkMax_mem
    have hpref : prefixLoad q τ kMax i = ∑ k ∈ S_i.erase kMax, q k := by
      rw [prefixLoad_def, hfilt_eq]
    linarith
  have hpref_le_j : prefixLoad q τ kMax i ≤ prefixLoad q τ kMax j := by
    have h := hls.prefixLoad_le kMax j
    rwa [hτkMax] at h
  have hpref_le_load : prefixLoad q τ kMax j ≤ load q τ j := by
    rw [prefixLoad_def, load_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hw_nn (e k))
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.2
  have herase_val := bundleVal_erase_add d i hc
  rw [hbundle_eq_load i i] at herase_val
  rw [hbundle_eq_load i j, hident i c] at *
  linarith

/-! ### Invariants 1–3, potential function, and 3-agent matching lemma -/

/-- Invariant 1 (`main.tex:476-478`): bundles `0` and `1` (`X_1` and `X_2`) are
`tEFX`-feasible for agent `0` (agent `1`). -/
@[expose] def Inv1 {m : ℕ} (d : AdditiveValuation 3 m ℝ) (A : BundleAllocation 3 m) : Prop :=
  IsTEFXFeasible d A 0 0 ∧ IsTEFXFeasible d A 0 1

/-- Invariant 2 (`main.tex:479-481`): for `k ∈ {0, 1}` and every `c ∈ A_k`,
`d_0(A_k \ {c}) ≤ d_0(A_2)` (`X_i \ c ≤_1 X_3`). -/
@[expose] def Inv2 {m : ℕ} (d : AdditiveValuation 3 m ℝ) (A : BundleAllocation 3 m) : Prop :=
  ∀ k : Fin 3, (k = 0 ∨ k = 1) → ∀ c ∈ A.bundle k,
    d.bundleVal 0 ((A.bundle k).erase c) ≤ d.bundleVal 0 (A.bundle 2)

/-- Invariant 3 (`main.tex:482-484`): bundle `2` (`X_3`) is `tEFX`-feasible for
agent `2` (agent `3`). -/
@[expose] def Inv3 {m : ℕ} (d : AdditiveValuation 3 m ℝ) (A : BundleAllocation 3 m) : Prop :=
  IsTEFXFeasible d A 2 2

/-- Potential function `Φ(X) = |X_1| + |X_2|` (`main.tex:485`). -/
@[expose] def potential {m : ℕ} (A : BundleAllocation 3 m) : ℕ :=
  (A.bundle 0).card + (A.bundle 1).card

private lemma potential_le {m : ℕ} (A : BundleAllocation 3 m) : potential A ≤ m := by
  have hdisj : Disjoint (A.bundle 0) (A.bundle 1) := A.pairwiseDisjoint (by decide)
  have hcard : (A.bundle 0 ∪ A.bundle 1).card = (A.bundle 0).card + (A.bundle 1).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (A.bundle 0 ∪ A.bundle 1).card ≤ m := by
    simpa using Finset.card_le_univ (A.bundle 0 ∪ A.bundle 1)
  simpa [potential, hcard] using hle

/-- Total disutility of a complete 3-agent partition equals the sum of its 3 bundle disutilities. -/
private lemma bundleVal_univ_eq_sum_three {m : ℕ} (d : AdditiveValuation 3 m ℝ)
    {A : BundleAllocation 3 m} (hcomp : A.IsComplete) (i : Fin 3) :
    d.bundleVal i Finset.univ =
      d.bundleVal i (A.bundle 0) + d.bundleVal i (A.bundle 1) + d.bundleVal i (A.bundle 2) := by
  have huniv : (Finset.univ : Finset (Fin m)) = Finset.univ.biUnion A.bundle :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hcomp).symm
  rw [AdditiveValuation.bundleVal, huniv,
    Finset.sum_biUnion fun a _ b _ hab ↦ A.pairwiseDisjoint hab, Fin.sum_univ_three]
  rfl

/-- Abstract 3-agent matching lemma used for both `tEFX` (`main.tex:517`) and proportionality
(`main.tex:616`): if agent `0` accepts `{0, 1}`, agent `2` accepts `2` and one of `{0, 1}`, and
agent `1` accepts some bundle `r`, then there is a permutation `σ` assigning each agent an
acceptable bundle. -/
private lemma exists_perm_matching_three {P0 P1 P2 : Fin 3 → Prop}
    (h0 : P0 0 ∧ P0 1) (h1 : ∃ r : Fin 3, P1 r) (h2 : P2 2 ∧ (P2 0 ∨ P2 1)) :
    ∃ σ : Equiv.Perm (Fin 3), P0 (σ 0) ∧ P1 (σ 1) ∧ P2 (σ 2) := by
  obtain ⟨r, hr⟩ := h1
  rcases h2 with ⟨h22, h20 | h21⟩
  · fin_cases r
    · exact ⟨Equiv.swap 0 1, h0.2, hr, h22⟩
    · exact ⟨1, h0.1, hr, h22⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, h0.2, hr, h20⟩
  · fin_cases r
    · exact ⟨Equiv.swap 0 1, h0.2, hr, h22⟩
    · exact ⟨1, h0.1, hr, h22⟩
    · exact ⟨Equiv.swap 1 2, h0.1, hr, h21⟩

/-- `IsTEFXFeasible` transfers cleanly under bundle permutation `A.relabel σ`. -/
private lemma isTEFXFeasible_relabel {n m : ℕ} {d : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} {i k : Fin n} (σ : Equiv.Perm (Fin n))
    (h : IsTEFXFeasible d A i (σ k)) :
    IsTEFXFeasible d (A.relabel σ) i k := by
  intro c hc j
  exact h c hc (σ j)

/-! ### Observation 7, Lemma 4, and Lemma 5 -/

/-- If bundle `k` is not `tEFX`-feasible to agent `i`, then bundle `k` must be nonempty. -/
theorem bundle_nonempty_of_not_isTEFXFeasible {n m : ℕ} {d : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} {i k : Fin n} (h : ¬ IsTEFXFeasible d A i k) :
    (A.bundle k).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply h
  intro c hc
  rw [hempty] at hc
  exact absurd hc (Finset.notMem_empty c)

/-- Observation 7 (`main.tex:520-531`): let `c₁ = argmin_{c ∈ A_0} d_2(c)`.
If `A_0` is not `tEFX`-feasible for agent `2` and `d_2(A_0) ≤ d_2(A_1)`, then
`d_2(A_2 ∪ {c₁}) < d_2(A_0 \ {c₁})`. -/
theorem obs_move_c {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A : BundleAllocation 3 m}
    (hnot0 : ¬ IsTEFXFeasible d A 2 0)
    (hle01 : d.bundleVal 2 (A.bundle 0) ≤ d.bundleVal 2 (A.bundle 1))
    {c₁ : Fin m} (hc₁_mem : c₁ ∈ A.bundle 0)
    (hc₁_min : ∀ c ∈ A.bundle 0, d.weight 2 c₁ ≤ d.weight 2 c) :
    d.bundleVal 2 (insert c₁ (A.bundle 2)) < d.bundleVal 2 ((A.bundle 0).erase c₁) := by
  by_contra hle
  push Not at hle
  apply hnot0
  intro c hc j
  have hc_not2 : c ∉ A.bundle 2 := fun h2 ↦ by
    have := A.eq_of_mem_bundle hc h2; contradiction
  have hc₁_not2 : c₁ ∉ A.bundle 2 := fun h2 ↦ by
    have := A.eq_of_mem_bundle hc₁_mem h2; contradiction
  have h1 : d.bundleVal 2 ((A.bundle 0).erase c) ≤ d.bundleVal 2 ((A.bundle 0).erase c₁) := by
    have ha := bundleVal_erase_add d 2 hc
    have hb := bundleVal_erase_add d 2 hc₁_mem
    linarith [hc₁_min c hc]
  fin_cases j
  · exact (d.toMonotoneValuation.mono 2 (Finset.erase_subset c _)).trans
      (d.toMonotoneValuation.mono 2 (Finset.subset_insert c _))
  · exact (d.toMonotoneValuation.mono 2 (Finset.erase_subset c _)).trans
      (hle01.trans (d.toMonotoneValuation.mono 2 (Finset.subset_insert c _)))
  · have h2 : d.bundleVal 2 (insert c₁ (A.bundle 2)) ≤ d.bundleVal 2 (insert c (A.bundle 2)) := by
      rw [d.bundleVal_insert hc₁_not2, d.bundleVal_insert hc_not2]
      linarith [hc₁_min c hc]
    exact h1.trans (hle.trans h2)

private lemma transferGood_0_to_2_bundles {m : ℕ} (A : BundleAllocation 3 m) {c₁ : Fin m}
    (hc₁ : c₁ ∈ A.bundle 0) :
    (A.transferGood 0 2 c₁ hc₁).bundle 0 = (A.bundle 0).erase c₁ ∧
    (A.transferGood 0 2 c₁ hc₁).bundle 1 = A.bundle 1 ∧
    (A.transferGood 0 2 c₁ hc₁).bundle 2 = insert c₁ (A.bundle 2) :=
  ⟨by rw [BundleAllocation.transferGood_bundle_source A c₁ hc₁ (by decide),
      Finset.sdiff_singleton_eq_erase],
    BundleAllocation.transferGood_bundle_other A c₁ hc₁ (by decide) (by decide),
    BundleAllocation.transferGood_bundle_target A 0 2 c₁ hc₁⟩

/-- Invariant 2 always transfers from `A` to `A' = A.transferGood 0 2 c₁` (used in both Lemma 4
and Lemma 5, `main.tex:545-550, 565`). -/
theorem inv2_transferGood {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A : BundleAllocation 3 m}
    (hinv2 : Inv2 d A) {c₁ : Fin m} (hc₁ : c₁ ∈ A.bundle 0) :
    Inv2 d (A.transferGood 0 2 c₁ hc₁) := by
  let A' := A.transferGood 0 2 c₁ hc₁
  obtain ⟨h0_eq, h1_eq, h2_eq⟩ := transferGood_0_to_2_bundles A hc₁
  intro k hk c hc
  rw [h2_eq]
  rcases hk with rfl | rfl
  · rw [h0_eq] at hc ⊢
    have hmem0 : c ∈ A.bundle 0 := Finset.mem_of_mem_erase hc
    have hsub : ((A.bundle 0).erase c₁).erase c ⊆ (A.bundle 0).erase c :=
      Finset.erase_subset_erase c (Finset.erase_subset c₁ _)
    exact (d.toMonotoneValuation.mono 0 hsub).trans
      ((hinv2 0 (Or.inl rfl) c hmem0).trans
        (d.toMonotoneValuation.mono 0 (Finset.subset_insert c₁ _)))
  · rw [h1_eq] at hc ⊢
    exact (hinv2 1 (Or.inr rfl) c hc).trans
      (d.toMonotoneValuation.mono 0 (Finset.subset_insert c₁ _))

/-- Lemma 4 (`main.tex:533-552`): after moving `c₁ = argmin_{c ∈ A_0} d_2(c)`
from `A_0` to `A_2` to obtain `A'`, if `A'_1` is `tEFX`-feasible for agent `0`, then Invariants 1,
2, and 3 all hold for `A'` and `potential A' < potential A`. -/
theorem lemma_good_case {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A : BundleAllocation 3 m}
    (hinv1 : Inv1 d A) (hinv2 : Inv2 d A)
    (hnot0 : ¬ IsTEFXFeasible d A 2 0)
    (hle01 : d.bundleVal 2 (A.bundle 0) ≤ d.bundleVal 2 (A.bundle 1))
    {c₁ : Fin m} (hc₁ : c₁ ∈ A.bundle 0)
    (hc₁_min : ∀ c ∈ A.bundle 0, d.weight 2 c₁ ≤ d.weight 2 c)
    (hgood : IsTEFXFeasible d (A.transferGood 0 2 c₁ hc₁) 0 1) :
    let A' := A.transferGood 0 2 c₁ hc₁
    Inv1 d A' ∧ Inv2 d A' ∧ Inv3 d A' ∧ potential A' < potential A := by
  let A' := A.transferGood 0 2 c₁ hc₁
  obtain ⟨h0_eq, h1_eq, h2_eq⟩ := transferGood_0_to_2_bundles A hc₁
  have hinv1' : Inv1 d A' := by
    refine ⟨?_, hgood⟩
    intro c hc j
    rw [h0_eq] at hc ⊢
    have hmem0 : c ∈ A.bundle 0 := Finset.mem_of_mem_erase hc
    have hsub : ((A.bundle 0).erase c₁).erase c ⊆ (A.bundle 0).erase c :=
      Finset.erase_subset_erase c (Finset.erase_subset c₁ _)
    fin_cases j
    · change d.bundleVal 0 (((A.bundle 0).erase c₁).erase c) ≤
          d.bundleVal 0 (insert c (A'.bundle 0))
      rw [h0_eq]
      exact (d.toMonotoneValuation.mono 0 (Finset.erase_subset c _)).trans
        (d.toMonotoneValuation.mono 0 (Finset.subset_insert c _))
    · change d.bundleVal 0 (((A.bundle 0).erase c₁).erase c) ≤
          d.bundleVal 0 (insert c (A'.bundle 1))
      rw [h1_eq]
      exact (d.toMonotoneValuation.mono 0 hsub).trans (hinv1.1 c hmem0 1)
    · change d.bundleVal 0 (((A.bundle 0).erase c₁).erase c) ≤
          d.bundleVal 0 (insert c (A'.bundle 2))
      rw [h2_eq]
      exact (d.toMonotoneValuation.mono 0 hsub).trans
        ((hinv1.1 c hmem0 2).trans
          (d.toMonotoneValuation.mono 0
            (Finset.insert_subset_insert c (Finset.subset_insert c₁ _))))
  have hinv2' : Inv2 d A' := inv2_transferGood hinv2 hc₁
  have hmove := obs_move_c hnot0 hle01 hc₁ hc₁_min
  have hinv3' : Inv3 d A' := by
    refine (isEFXFeasible_of_favorite (i := 2) (k := 2) fun j ↦ ?_).isTEFXFeasible
    rw [h2_eq]
    fin_cases j
    · change d.bundleVal 2 (insert c₁ (A.bundle 2)) ≤ d.bundleVal 2 (A'.bundle 0)
      rw [h0_eq]; exact hmove.le
    · change d.bundleVal 2 (insert c₁ (A.bundle 2)) ≤ d.bundleVal 2 (A'.bundle 1)
      rw [h1_eq]
      have hsub : d.bundleVal 2 ((A.bundle 0).erase c₁) ≤ d.bundleVal 2 (A.bundle 0) :=
        d.toMonotoneValuation.mono 2 (Finset.erase_subset c₁ _)
      linarith
    · change d.bundleVal 2 (insert c₁ (A.bundle 2)) ≤ d.bundleVal 2 (A'.bundle 2)
      rw [h2_eq]
  have hpot : potential A' < potential A := by
    simp only [A', potential, h0_eq, h1_eq, Finset.card_erase_of_mem hc₁]
    have hpos : 0 < (A.bundle 0).card := Finset.card_pos.mpr ⟨c₁, hc₁⟩
    omega
  exact ⟨hinv1', hinv2', hinv3', hpot⟩

/-- Move a subset `P ⊆ A.bundle 1` from bundle `1` to bundle `0` in a 3-agent allocation. -/
private def moveSubsetToZero {m : ℕ} (A : BundleAllocation 3 m) (P : Finset (Fin m))
    (hP : P ⊆ A.bundle 1) : BundleAllocation 3 m where
  bundle k :=
    if k = 0 then A.bundle 0 ∪ P
    else if k = 1 then A.bundle 1 \ P
    else A.bundle 2
  pairwiseDisjoint x y hxy := by
    have h01 := A.pairwiseDisjoint (show (0 : Fin 3) ≠ 1 by decide)
    have h02 := A.pairwiseDisjoint (show (0 : Fin 3) ≠ 2 by decide)
    have h12 := A.pairwiseDisjoint (show (1 : Fin 3) ≠ 2 by decide)
    have hP2 : Disjoint P (A.bundle 2) := h12.mono_left hP
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one]
      exact Finset.disjoint_union_left.mpr
        ⟨h01.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
    · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.reduceFinMk,
        Fin.reduceEq]
      exact Finset.disjoint_union_left.mpr ⟨h02, hP2⟩
    · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one]
      exact (Finset.disjoint_union_left.mpr
        ⟨h01.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩).symm
    · exact absurd rfl hxy
    · simp only [Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq]
      exact h12.mono_left Finset.sdiff_subset
    · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.reduceFinMk,
        Fin.reduceEq]
      exact (Finset.disjoint_union_left.mpr ⟨h02, hP2⟩).symm
    · simp only [Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq]
      exact (h12.mono_left Finset.sdiff_subset).symm
    · exact absurd rfl hxy

private lemma isComplete_moveSubsetToZero {m : ℕ} {A : BundleAllocation 3 m}
    (hcomp : A.IsComplete) (P : Finset (Fin m)) (hP : P ⊆ A.bundle 1) :
    (moveSubsetToZero A P hP).IsComplete := by
  intro c
  obtain ⟨k, hk⟩ := hcomp c
  fin_cases k
  · exact ⟨0, Finset.mem_union_left P hk⟩
  · by_cases hcP : c ∈ P
    · exact ⟨0, Finset.mem_union_right _ hcP⟩
    · exact ⟨1, by
        change c ∈ if (1 : Fin 3) = 0 then A.bundle 0 ∪ P else if (1 : Fin 3) = 1 then
          A.bundle 1 \ P else A.bundle 2
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        exact Finset.mem_sdiff.mpr ⟨hk, hcP⟩⟩
  · exact ⟨2, by
      change c ∈ if (2 : Fin 3) = 0 then A.bundle 0 ∪ P else if (2 : Fin 3) = 1 then
        A.bundle 1 \ P else A.bundle 2
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      exact hk⟩

private lemma potential_moveSubsetToZero {m : ℕ} (A : BundleAllocation 3 m)
    (P : Finset (Fin m)) (hP : P ⊆ A.bundle 1) :
    potential (moveSubsetToZero A P hP) = potential A := by
  have hdisj : Disjoint (A.bundle 0) P :=
    (A.pairwiseDisjoint (show (0 : Fin 3) ≠ 1 by decide)).mono_right hP
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [potential, moveSubsetToZero, ↓reduceIte, h10,
    Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hP]
  have hle : P.card ≤ (A.bundle 1).card := Finset.card_le_card hP
  omega

/-- Bad-case construction (`main.tex:556`): when `A'_1` is not `tEFX`-feasible for agent `0`
(and `Inv2 d A'` holds), moving the `ℓ` cheapest chores of `A'_1` (under `d_0`, for maximal
`ℓ ≥ 1` keeping `Y_0 <_0 Y_1`) from `A'_1` to `A'_0` produces a complete partition `Y` with a
nonempty moved prefix `P ⊆ A'_1` containing `c'₁ = argmin_{c ∈ A'_1} d_0(c)`, an unmoved chore
`c_next ∈ Y_1` minimizing `d_0` on `Y_1`, `Y_0 <_0 Y_1`, and `Y_1 \ c_next ≤_0 Y_0 ∪ c_next`. -/
private lemma exists_bad_case_Y {m : ℕ} {d : AdditiveValuation 3 m ℝ}
    {A' : BundleAllocation 3 m} (hcomp : A'.IsComplete)
    (hinv2' : Inv2 d A') (hbad : ¬ IsTEFXFeasible d A' 0 1) :
    ∃ (Y : BundleAllocation 3 m) (c1' cNext : Fin m),
      Y.IsComplete ∧
      potential Y = potential A' ∧
      A'.bundle 0 ⊆ Y.bundle 0 ∧
      Y.bundle 2 = A'.bundle 2 ∧
      c1' ∈ A'.bundle 1 ∧
      Y.bundle 1 ⊆ (A'.bundle 1).erase c1' ∧
      d.bundleVal 0 (Y.bundle 0) < d.bundleVal 0 (Y.bundle 1) ∧
      cNext ∈ Y.bundle 1 ∧
      (∀ c ∈ Y.bundle 1, d.weight 0 cNext ≤ d.weight 0 c) ∧
      d.bundleVal 0 ((Y.bundle 1).erase cNext) ≤ d.bundleVal 0 (insert cNext (Y.bundle 0)) := by
  classical
  have hne1 : (A'.bundle 1).Nonempty := bundle_nonempty_of_not_isTEFXFeasible hbad
  let L : List (Fin m) :=
    ((List.finRange m).filter fun c ↦ c ∈ A'.bundle 1).mergeSort
      fun a b ↦ decide (d.weight 0 a ≤ d.weight 0 b)
  have hL_perm : L.Perm ((List.finRange m).filter fun c ↦ c ∈ A'.bundle 1) :=
    List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr ((List.nodup_finRange m).filter _)
  have hL_mem : ∀ c : Fin m, c ∈ L ↔ c ∈ A'.bundle 1 := fun c ↦ by
    rw [hL_perm.mem_iff, List.mem_filter]
    exact ⟨fun h ↦ of_decide_eq_true h.2, fun h ↦ ⟨List.mem_finRange c, decide_eq_true h⟩⟩
  have hL_pw : L.Pairwise fun a b ↦ d.weight 0 a ≤ d.weight 0 b := by
    have hsorted := List.pairwise_mergeSort
      (le := fun a b : Fin m ↦ decide (d.weight 0 a ≤ d.weight 0 b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      ((List.finRange m).filter fun c ↦ c ∈ A'.bundle 1)
    exact hsorted.imp fun h ↦ of_decide_eq_true h
  have hL_pos : 0 < L.length := by
    obtain ⟨c, hc⟩ := hne1
    exact List.length_pos_of_mem ((hL_mem c).mpr hc)
  have htake_sub : ∀ r : ℕ, (L.take r).toFinset ⊆ A'.bundle 1 := by
    intro r c hc
    exact (hL_mem c).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  let Yof : ℕ → BundleAllocation 3 m := fun r ↦
    moveSubsetToZero A' (L.take r).toFinset (htake_sub r)
  let c1' : Fin m := L[0]'hL_pos
  have hc1'_mem : c1' ∈ A'.bundle 1 := (hL_mem c1').mp (List.getElem_mem hL_pos)
  have hc1'_min : ∀ c ∈ A'.bundle 1, d.weight 0 c1' ≤ d.weight 0 c := by
    intro c hc
    have hmemL : c ∈ L := (hL_mem c).mpr hc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmemL
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_pw 0 idx hL_pos hidx hpos
  -- At r = 1: d_0(Yof 1 .bundle 0) < d_0(Yof 1 .bundle 1)
  have htake1 : (L.take 1).toFinset = {c1'} := by
    cases hL : L with
    | nil => simp [hL] at hL_pos
    | cons a t =>
      have ha : c1' = a := by simp [c1', hL]
      simp [ha]
  have hlt1 : d.bundleVal 0 ((Yof 1).bundle 0) < d.bundleVal 0 ((Yof 1).bundle 1) := by
    -- Since A'_1 is not tEFX-feasible for agent 0, ∃ c ∈ A'_1, j with A'_1 \ c >_0 A'_j ∪ c.
    -- j ≠ 1 trivially, j ≠ 2 by Inv2 for A', so j = 0!
    obtain ⟨c, hc, j, hgt⟩ := not_isTEFXFeasible_iff.mp hbad
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exfalso
        have hgt' : d.bundleVal 0 (insert c (A'.bundle 1)) <
            d.bundleVal 0 ((A'.bundle 1).erase c) := hgt
        have hle := (d.toMonotoneValuation.mono 0 (Finset.erase_subset c (A'.bundle 1))).trans
          (d.toMonotoneValuation.mono 0 (Finset.subset_insert c (A'.bundle 1)))
        dsimp only [AdditiveValuation.toMonotoneValuation] at hle
        linarith
      · exfalso
        have hgt' : d.bundleVal 0 (insert c (A'.bundle 2)) <
            d.bundleVal 0 ((A'.bundle 1).erase c) := hgt
        have hle := (hinv2' 1 (Or.inr rfl) c hc).trans
          (d.toMonotoneValuation.mono 0 (Finset.subset_insert c _))
        dsimp only [AdditiveValuation.toMonotoneValuation] at hle
        linarith
    subst hj0
    have hc_not0 : c ∉ A'.bundle 0 := fun h0 ↦ by
      have := A'.eq_of_mem_bundle hc h0; contradiction
    have hc1'_not0 : c1' ∉ A'.bundle 0 := fun h0 ↦ by
      have := A'.eq_of_mem_bundle hc1'_mem h0; contradiction
    have h0_eq : (Yof 1).bundle 0 = insert c1' (A'.bundle 0) := by
      dsimp only [Yof, moveSubsetToZero]
      rw [ite_eq_left rfl, htake1, Finset.union_singleton]
    have h1_eq : (Yof 1).bundle 1 = (A'.bundle 1).erase c1' := by
      dsimp only [Yof, moveSubsetToZero]
      rw [ite_eq_right (by decide), ite_eq_left rfl, htake1, Finset.sdiff_singleton_eq_erase]
    rw [h0_eq, h1_eq, d.bundleVal_insert hc1'_not0]
    rw [d.bundleVal_insert hc_not0] at hgt
    have he1 := bundleVal_erase_add d 0 hc
    have he2 := bundleVal_erase_add d 0 hc1'_mem
    linarith [hc1'_min c hc]
  -- At r = L.length: Yof L.length .bundle 1 = ∅, so NOT strictly less
  have hnot_end : ¬ d.bundleVal 0 ((Yof L.length).bundle 0) <
      d.bundleVal 0 ((Yof L.length).bundle 1) := by
    have hfull : (L.take L.length).toFinset = A'.bundle 1 := by
      ext c; simp [hL_mem]
    have hempty : (Yof L.length).bundle 1 = ∅ := by
      dsimp only [Yof, moveSubsetToZero]
      rw [ite_eq_right (by decide), ite_eq_left rfl, hfull, Finset.sdiff_self]
    rw [hempty, AdditiveValuation.bundleVal_empty]
    exact not_lt.mpr (Finset.sum_nonneg fun c _ ↦ d.weight_nonneg 0 c)
  -- Pick maximal ℓ ∈ range (L.length) with d_0(Yof ℓ .bundle 0) < d_0(Yof ℓ .bundle 1)
  have h1_lt_len : 1 < L.length := by
    by_contra hle
    have hlen1 : L.length = 1 := by omega
    rw [← hlen1] at hlt1
    exact hnot_end hlt1
  let goodR : Finset ℕ := (Finset.range L.length).filter fun r ↦
    d.bundleVal 0 ((Yof r).bundle 0) < d.bundleVal 0 ((Yof r).bundle 1)
  have h1_mem : 1 ∈ goodR := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1_lt_len, hlt1⟩
  let ℓ : ℕ := goodR.max' ⟨1, h1_mem⟩
  have hℓ_mem : ℓ ∈ goodR := Finset.max'_mem goodR ⟨1, h1_mem⟩
  have hℓ_lt : ℓ < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hℓ_mem).1
  have hℓ_cond : d.bundleVal 0 ((Yof ℓ).bundle 0) < d.bundleVal 0 ((Yof ℓ).bundle 1) :=
    (Finset.mem_filter.mp hℓ_mem).2
  have h1_le_ℓ : 1 ≤ ℓ := Finset.le_max' goodR 1 h1_mem
  have hℓ_succ_not : ¬ d.bundleVal 0 ((Yof (ℓ + 1)).bundle 0) <
      d.bundleVal 0 ((Yof (ℓ + 1)).bundle 1) := by
    by_cases hlt' : ℓ + 1 < L.length
    · intro hcond'
      have hmem' : ℓ + 1 ∈ goodR := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hcond'⟩
      have hle' := Finset.le_max' goodR (ℓ + 1) hmem'
      omega
    · have heq : ℓ + 1 = L.length := by omega
      rw [heq]; exact hnot_end
  let cNext : Fin m := L[ℓ]'hℓ_lt
  have htake_succ : (L.take (ℓ + 1)).toFinset = insert cNext (L.take ℓ).toFinset := by
    rw [List.take_add_one, List.getElem?_eq_getElem hℓ_lt, Option.toList_some,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_insert,
      Finset.union_empty]
  have hcNext_not_take : cNext ∉ (L.take ℓ).toFinset := by
    intro hmem
    have hmem' : L[ℓ]'hℓ_lt ∈ L.take ℓ := List.mem_toFinset.mp hmem
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hmem'
    have hidx_lt : idx < ℓ := by
      have := List.length_take_le ℓ L; omega
    have h1 : (L.take ℓ)[idx]'hidx = L[idx]'(by omega) := List.getElem_take
    rw [h1] at hEq
    have hinj := (List.nodup_iff_injective_getElem.mp hL_nodup)
      (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨ℓ, hℓ_lt⟩) hEq
    have : idx = ℓ := Fin.mk.inj hinj
    omega
  have hYof_bundle1 : ∀ r : ℕ, (Yof r).bundle 1 = A'.bundle 1 \ (L.take r).toFinset := fun r ↦ by
    dsimp only [Yof, moveSubsetToZero]
    rw [ite_eq_right (by decide), ite_eq_left rfl]
  have hcNext_in_Y1 : cNext ∈ (Yof ℓ).bundle 1 := by
    rw [hYof_bundle1 ℓ, Finset.mem_sdiff]
    exact ⟨(hL_mem cNext).mp (List.getElem_mem hℓ_lt), hcNext_not_take⟩
  have hcNext_min : ∀ c ∈ (Yof ℓ).bundle 1, d.weight 0 cNext ≤ d.weight 0 c := by
    intro c hc
    rw [hYof_bundle1 ℓ, Finset.mem_sdiff] at hc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hL_mem c).mpr hc.1)
    have hℓ_le_idx : ℓ ≤ idx := by
      by_contra hlt_i
      push Not at hlt_i
      apply hc.2
      rw [List.mem_toFinset]
      have h1 : (L.take ℓ)[idx]'(by rw [List.length_take]; omega) = L[idx]'hidx :=
        List.getElem_take
      rw [← h1]
      exact List.getElem_mem _
    rcases eq_or_lt_of_le hℓ_le_idx with rfl | hlt_i
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_pw ℓ idx hℓ_lt hidx hlt_i
  have hY_succ_0 : (Yof (ℓ + 1)).bundle 0 = insert cNext ((Yof ℓ).bundle 0) := by
    dsimp only [Yof, moveSubsetToZero]
    rw [ite_eq_left rfl, ite_eq_left rfl, htake_succ, Finset.union_insert]
  have hY_succ_1 : (Yof (ℓ + 1)).bundle 1 = ((Yof ℓ).bundle 1).erase cNext := by
    rw [hYof_bundle1 (ℓ + 1), hYof_bundle1 ℓ, htake_succ]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hY1_sub_erase : (Yof ℓ).bundle 1 ⊆ (A'.bundle 1).erase c1' := by
    intro c hc
    rw [hYof_bundle1 ℓ, Finset.mem_sdiff] at hc
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hc.2 ?_, hc.1⟩
    rw [heq, List.mem_toFinset]
    have h1 : (L.take ℓ)[0]'(by rw [List.length_take]; omega) = L[0]'hL_pos :=
      List.getElem_take
    change L[0]'hL_pos ∈ L.take ℓ
    rw [← h1]
    exact List.getElem_mem _
  refine ⟨Yof ℓ, c1', cNext, isComplete_moveSubsetToZero hcomp _ _,
    potential_moveSubsetToZero A' _ _, ?_, ?_, hc1'_mem, hY1_sub_erase, hℓ_cond,
    hcNext_in_Y1, hcNext_min, ?_⟩
  · dsimp only [Yof, moveSubsetToZero]; rw [ite_eq_left rfl]; exact Finset.subset_union_left
  · dsimp only [Yof, moveSubsetToZero]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [← hY_succ_0, ← hY_succ_1]
    exact not_lt.mp hℓ_succ_not

/-- Lemma 5 (`main.tex:558-575`, unlabelled lemma): for the partition `Y` constructed in the bad
case from `A'` satisfying `Inv2 d A'`, Invariants 1 and 2 hold for `Y`. -/
theorem lemma_bad_case_invariants {m : ℕ} {d : AdditiveValuation 3 m ℝ}
    {A' Y : BundleAllocation 3 m} {c1' cNext : Fin m}
    (hinv2' : Inv2 d A') (hY2 : Y.bundle 2 = A'.bundle 2)
    (hc1' : c1' ∈ A'.bundle 1) (hY1_sub : Y.bundle 1 ⊆ (A'.bundle 1).erase c1')
    (hY0_lt_Y1 : d.bundleVal 0 (Y.bundle 0) < d.bundleVal 0 (Y.bundle 1))
    (hcNext_mem : cNext ∈ Y.bundle 1)
    (hcNext_min : ∀ c ∈ Y.bundle 1, d.weight 0 cNext ≤ d.weight 0 c)
    (hstep : d.bundleVal 0 ((Y.bundle 1).erase cNext) ≤ d.bundleVal 0 (insert cNext (Y.bundle 0))) :
    Inv1 d Y ∧ Inv2 d Y := by
  have hY1_le_Y2 : d.bundleVal 0 (Y.bundle 1) ≤ d.bundleVal 0 (Y.bundle 2) := by
    rw [hY2]
    exact (d.toMonotoneValuation.mono 0 hY1_sub).trans (hinv2' 1 (Or.inr rfl) c1' hc1')
  have hY0_lt_Y2 : d.bundleVal 0 (Y.bundle 0) < d.bundleVal 0 (Y.bundle 2) :=
    lt_of_lt_of_le hY0_lt_Y1 hY1_le_Y2
  have hinv2Y : Inv2 d Y := by
    intro k hk c _
    rcases hk with rfl | rfl
    · exact (d.toMonotoneValuation.mono 0 (Finset.erase_subset c _)).trans hY0_lt_Y2.le
    · exact (d.toMonotoneValuation.mono 0 (Finset.erase_subset c _)).trans hY1_le_Y2
  have hY0_feas : IsTEFXFeasible d Y 0 0 := by
    refine (isEFXFeasible_of_favorite (i := 0) (k := 0) fun j ↦ ?_).isTEFXFeasible
    fin_cases j
    · exact le_rfl
    · exact hY0_lt_Y1.le
    · exact hY0_lt_Y2.le
  have hY1_feas : IsTEFXFeasible d Y 0 1 := by
    intro c hc j
    fin_cases j
    · change d.bundleVal 0 ((Y.bundle 1).erase c) ≤ d.bundleVal 0 (insert c (Y.bundle 0))
      have hc_not0 : c ∉ Y.bundle 0 := fun h0 ↦ by
        have := Y.eq_of_mem_bundle hc h0; contradiction
      have hcN_not0 : cNext ∉ Y.bundle 0 := fun h0 ↦ by
        have := Y.eq_of_mem_bundle hcNext_mem h0; contradiction
      have he1 := bundleVal_erase_add d 0 hc
      have he2 := bundleVal_erase_add d 0 hcNext_mem
      have hi1 := d.bundleVal_insert (i := 0) hc_not0
      have hi2 := d.bundleVal_insert (i := 0) hcN_not0
      linarith [hcNext_min c hc]
    · change d.bundleVal 0 ((Y.bundle 1).erase c) ≤ d.bundleVal 0 (insert c (Y.bundle 1))
      exact (d.toMonotoneValuation.mono 0 (Finset.erase_subset c _)).trans
        (d.toMonotoneValuation.mono 0 (Finset.subset_insert c _))
    · change d.bundleVal 0 ((Y.bundle 1).erase c) ≤ d.bundleVal 0 (insert c (Y.bundle 2))
      exact (hinv2Y 1 (Or.inr rfl) c hc).trans
        (d.toMonotoneValuation.mono 0 (Finset.subset_insert c _))
  exact ⟨⟨hY0_feas, hY1_feas⟩, hinv2Y⟩

/-! ### Section 4.1 Observations 8, 9, 10 -/

/-- Observation 8 (`main.tex:581-593`): `d_2(Y_2) < d_2(M) / 3`. -/
theorem obs_prop_3 {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A Y : BundleAllocation 3 m}
    (hcomp : A.IsComplete)
    (hnot0 : ¬ IsTEFXFeasible d A 2 0)
    (hle01 : d.bundleVal 2 (A.bundle 0) ≤ d.bundleVal 2 (A.bundle 1))
    {c₁ : Fin m} (hc₁ : c₁ ∈ A.bundle 0)
    (hc₁_min : ∀ c ∈ A.bundle 0, d.weight 2 c₁ ≤ d.weight 2 c)
    (hY2 : Y.bundle 2 = insert c₁ (A.bundle 2)) :
    d.bundleVal 2 (Y.bundle 2) < d.bundleVal 2 Finset.univ / 3 := by
  let A' := A.transferGood 0 2 c₁ hc₁
  have hcomp' : A'.IsComplete := BundleAllocation.isComplete_transferGood 0 2 c₁ hc₁ hcomp
  obtain ⟨h0_eq, h1_eq, h2_eq⟩ := transferGood_0_to_2_bundles A hc₁
  have hmove := obs_move_c hnot0 hle01 hc₁ hc₁_min
  have hlt0 : d.bundleVal 2 (A'.bundle 2) < d.bundleVal 2 (A'.bundle 0) := by
    rw [h0_eq, h2_eq]; exact hmove
  have hlt1 : d.bundleVal 2 (A'.bundle 2) < d.bundleVal 2 (A'.bundle 1) := by
    rw [h1_eq, h2_eq]
    have hsub : d.bundleVal 2 ((A.bundle 0).erase c₁) ≤ d.bundleVal 2 (A.bundle 0) :=
      d.toMonotoneValuation.mono 2 (Finset.erase_subset c₁ _)
    linarith
  have htot := bundleVal_univ_eq_sum_three d hcomp' 2
  rw [hY2, ← h2_eq]
  linarith

/-- Observation 9 (`main.tex:595-606`): if `Y_2` (`Y_3`) is not `tEFX`-feasible
for agent `2` (agent `3`), then `d_2(Y_1) < d_2(M) / 3`. -/
theorem obs_prop_2 {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A Y : BundleAllocation 3 m}
    (hcomp : A.IsComplete)
    (hnot0 : ¬ IsTEFXFeasible d A 2 0)
    (hle01 : d.bundleVal 2 (A.bundle 0) ≤ d.bundleVal 2 (A.bundle 1))
    {c₁ : Fin m} (hc₁ : c₁ ∈ A.bundle 0)
    (hc₁_min : ∀ c ∈ A.bundle 0, d.weight 2 c₁ ≤ d.weight 2 c)
    (hsub0 : (A.bundle 0).erase c₁ ⊆ Y.bundle 0)
    (hY2 : Y.bundle 2 = insert c₁ (A.bundle 2))
    (hnotY2 : ¬ IsTEFXFeasible d Y 2 2) :
    d.bundleVal 2 (Y.bundle 1) < d.bundleVal 2 Finset.univ / 3 := by
  have hprop3 := obs_prop_3 hcomp hnot0 hle01 hc₁ hc₁_min hY2
  have hmove := obs_move_c hnot0 hle01 hc₁ hc₁_min
  have hY2_lt_Y0 : d.bundleVal 2 (Y.bundle 2) < d.bundleVal 2 (Y.bundle 0) := by
    rw [hY2]
    exact lt_of_lt_of_le hmove (d.toMonotoneValuation.mono 2 hsub0)
  have hY1_lt_Y2 : d.bundleVal 2 (Y.bundle 1) < d.bundleVal 2 (Y.bundle 2) := by
    by_contra hle
    push Not at hle
    apply hnotY2
    refine (isEFXFeasible_of_favorite (i := 2) (k := 2) fun j ↦ ?_).isTEFXFeasible
    fin_cases j
    · exact hY2_lt_Y0.le
    · exact hle
    · exact le_rfl
  linarith

/-- Observation 10 (`main.tex:609-614`):
`d_0(Y_0) ≤ d_0(M) / 3` and `d_0(Y_1) ≤ d_0(M) / 3`. -/
theorem obs_prop_1 {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A Y : BundleAllocation 3 m}
    (hcomp : A.IsComplete) (hinv1 : Inv1 d A) (hinv2 : Inv2 d A)
    {c1' : Fin m} (hc1' : c1' ∈ A.bundle 1)
    (hY1_sub : Y.bundle 1 ⊆ (A.bundle 1).erase c1')
    (hY0_lt_Y1 : d.bundleVal 0 (Y.bundle 0) < d.bundleVal 0 (Y.bundle 1)) :
    d.bundleVal 0 (Y.bundle 0) ≤ d.bundleVal 0 Finset.univ / 3 ∧
    d.bundleVal 0 (Y.bundle 1) ≤ d.bundleVal 0 Finset.univ / 3 := by
  let B := A.transferGood 1 0 c1' hc1'
  have hcompB : B.IsComplete := BundleAllocation.isComplete_transferGood 1 0 c1' hc1' hcomp
  have hB0 : B.bundle 0 = insert c1' (A.bundle 0) :=
    BundleAllocation.transferGood_bundle_target A 1 0 c1' hc1'
  have hB1 : B.bundle 1 = (A.bundle 1).erase c1' := by
    rw [BundleAllocation.transferGood_bundle_source A c1' hc1' (by decide),
      Finset.sdiff_singleton_eq_erase]
  have hB2 : B.bundle 2 = A.bundle 2 :=
    BundleAllocation.transferGood_bundle_other A c1' hc1' (by decide) (by decide)
  have hle0 : d.bundleVal 0 (B.bundle 1) ≤ d.bundleVal 0 (B.bundle 0) := by
    rw [hB0, hB1]; exact hinv1.2 c1' hc1' 0
  have hle2 : d.bundleVal 0 (B.bundle 1) ≤ d.bundleVal 0 (B.bundle 2) := by
    rw [hB1, hB2]; exact hinv2 1 (Or.inr rfl) c1' hc1'
  have htot := bundleVal_univ_eq_sum_three d hcompB 0
  have hB1_prop : d.bundleVal 0 ((A.bundle 1).erase c1') ≤ d.bundleVal 0 Finset.univ / 3 := by
    rw [← hB1]; linarith
  have hY1_le : d.bundleVal 0 (Y.bundle 1) ≤ d.bundleVal 0 ((A.bundle 1).erase c1') :=
    d.toMonotoneValuation.mono 0 hY1_sub
  exact ⟨by linarith, hY1_le.trans hB1_prop⟩

/-! ### Main 3-agent loop and Theorem 2 -/

/-- Normalize bundles `0` and `1` so `d_2(A_0) ≤ d_2(A_1)` while preserving completeness,
Invariants 1–3, and `potential`. -/
private lemma normalize_01 {m : ℕ} {d : AdditiveValuation 3 m ℝ} {A : BundleAllocation 3 m}
    (hcomp : A.IsComplete) (hinv1 : Inv1 d A) (hinv2 : Inv2 d A) (hinv3 : Inv3 d A) :
    ∃ B : BundleAllocation 3 m,
      B.IsComplete ∧ Inv1 d B ∧ Inv2 d B ∧ Inv3 d B ∧
      potential B = potential A ∧
      d.bundleVal 2 (B.bundle 0) ≤ d.bundleVal 2 (B.bundle 1) := by
  by_cases hle : d.bundleVal 2 (A.bundle 0) ≤ d.bundleVal 2 (A.bundle 1)
  · exact ⟨A, hcomp, hinv1, hinv2, hinv3, rfl, hle⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let B := A.relabel σ
    have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hB0 : B.bundle 0 = A.bundle 1 := by simp [B, σ]
    have hB1 : B.bundle 1 = A.bundle 0 := by simp [B, σ]
    have hB2 : B.bundle 2 = A.bundle 2 := by simp [B, hσ2]
    refine ⟨B, (BundleAllocation.isComplete_relabel σ).mpr hcomp, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨isTEFXFeasible_relabel σ (by simpa [σ] using hinv1.2),
        isTEFXFeasible_relabel σ (by simpa [σ] using hinv1.1)⟩
    · intro k hk c hc
      rw [hB2]
      rcases hk with rfl | rfl
      · rw [hB0] at hc ⊢; exact hinv2 1 (Or.inr rfl) c hc
      · rw [hB1] at hc ⊢; exact hinv2 0 (Or.inl rfl) c hc
    · exact isTEFXFeasible_relabel σ (by rwa [hσ2])
    · simp only [potential, hB0, hB1, add_comm]
    · rw [hB0, hB1]; linarith

/-- Inductive loop proving that from any complete 3-agent allocation satisfying Invariants 1–3,
at most `potential A` iterations reach either a proportional or a `tEFX` complete allocation. -/
private lemma exists_prop_or_tEFX_from_invariants {m : ℕ} (d : AdditiveValuation 3 m ℝ) :
    ∀ (k : ℕ) (A : BundleAllocation 3 m),
      A.IsComplete → Inv1 d A → Inv2 d A → Inv3 d A → potential A ≤ k →
      ∃ X : BundleAllocation 3 m,
        X.IsComplete ∧ (IsChoreProportional d X ∨ IsChoreTEFX d X)
  | k, A, hcomp, hinv1, hinv2, hinv3, hpot => by
    classical
    obtain ⟨B, hBcomp, hBinv1, hBinv2, hBinv3, hBpot, hBle01⟩ :=
      normalize_01 hcomp hinv1 hinv2 hinv3
    -- Check if bundle 0 or bundle 1 is already tEFX-feasible for agent 2
    by_cases hfeas2 : IsTEFXFeasible d B 2 0 ∨ IsTEFXFeasible d B 2 1
    · -- Agent 1 picks her favorite bundle; match all 3 agents to tEFX-feasible bundles
      obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image Finset.univ
        (fun j : Fin 3 ↦ d.bundleVal 1 (B.bundle j)) Finset.univ_nonempty
      have hr_feas : IsTEFXFeasible d B 1 r :=
        (isEFXFeasible_of_favorite fun j ↦ hr_min j (Finset.mem_univ j)).isTEFXFeasible
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_matching_three
        (P0 := fun j ↦ IsTEFXFeasible d B 0 j)
        (P1 := fun j ↦ IsTEFXFeasible d B 1 j)
        (P2 := fun j ↦ IsTEFXFeasible d B 2 j)
        hBinv1 ⟨r, hr_feas⟩ ⟨hBinv3, hfeas2⟩
      refine ⟨B.relabel σ, (BundleAllocation.isComplete_relabel σ).mpr hBcomp, Or.inr ?_⟩
      rw [isChoreTEFX_iff_forall_isTEFXFeasible]
      intro i
      fin_cases i
      · exact isTEFXFeasible_relabel σ hσ0
      · exact isTEFXFeasible_relabel σ hσ1
      · exact isTEFXFeasible_relabel σ hσ2
    · -- Only bundle 2 is tEFX-feasible for agent 2; in particular B.bundle 0 is nonempty
      push Not at hfeas2
      have hne0 : (B.bundle 0).Nonempty := bundle_nonempty_of_not_isTEFXFeasible hfeas2.1
      obtain ⟨c₁, hc₁_mem, hc₁_min⟩ := Finset.exists_min_image (B.bundle 0) (d.weight 2) hne0
      let B' := B.transferGood 0 2 c₁ hc₁_mem
      have hB'comp : B'.IsComplete :=
        BundleAllocation.isComplete_transferGood 0 2 c₁ hc₁_mem hBcomp
      have hB'pot : potential B' < potential B := by
        have h0_eq : B'.bundle 0 = (B.bundle 0).erase c₁ := by
          rw [BundleAllocation.transferGood_bundle_source B c₁ hc₁_mem (by decide),
            Finset.sdiff_singleton_eq_erase]
        have h1_eq : B'.bundle 1 = B.bundle 1 :=
          BundleAllocation.transferGood_bundle_other B c₁ hc₁_mem (by decide) (by decide)
        simp only [potential, h0_eq, h1_eq, Finset.card_erase_of_mem hc₁_mem]
        have hpos := hne0.card_pos
        omega
      cases k with
      | zero =>
        omega
      | succ k' =>
        by_cases hgood : IsTEFXFeasible d B' 0 1
        · obtain ⟨hi1, hi2, hi3, _⟩ :=
            lemma_good_case hBinv1 hBinv2 hfeas2.1 hBle01 hc₁_mem hc₁_min hgood
          exact exists_prop_or_tEFX_from_invariants d k' B' hB'comp hi1 hi2 hi3 (by omega)
        · have hB'inv2 : Inv2 d B' := inv2_transferGood hBinv2 hc₁_mem
          obtain ⟨Y, c1', cNext, hYcomp, hYpot, hY0_sub, hY2_eq, hc1'_mem, hY1_sub,
            hY0_lt_Y1, hcNext_mem, hcNext_min, hstep⟩ :=
            exists_bad_case_Y hB'comp hB'inv2 hgood
          obtain ⟨hYinv1, hYinv2⟩ := lemma_bad_case_invariants hB'inv2 hY2_eq hc1'_mem hY1_sub
            hY0_lt_Y1 hcNext_mem hcNext_min hstep
          by_cases hY3 : IsTEFXFeasible d Y 2 2
          · exact exists_prop_or_tEFX_from_invariants d k' Y hYcomp hYinv1 hYinv2 hY3 (by omega)
          · -- Section 4.1: Y yields a proportional allocation!
            have hB'0_eq : B'.bundle 0 = (B.bundle 0).erase c₁ := by
              rw [BundleAllocation.transferGood_bundle_source B c₁ hc₁_mem (by decide),
                Finset.sdiff_singleton_eq_erase]
            have hB'1_eq : B'.bundle 1 = B.bundle 1 :=
              BundleAllocation.transferGood_bundle_other B c₁ hc₁_mem (by decide) (by decide)
            have hB'2_eq : B'.bundle 2 = insert c₁ (B.bundle 2) :=
              BundleAllocation.transferGood_bundle_target B 0 2 c₁ hc₁_mem
            have hY2_ins : Y.bundle 2 = insert c₁ (B.bundle 2) := hY2_eq.trans hB'2_eq
            have hprop3 := obs_prop_3 hBcomp hfeas2.1 hBle01 hc₁_mem hc₁_min hY2_ins
            have hprop2 := obs_prop_2 hBcomp hfeas2.1 hBle01 hc₁_mem hc₁_min
              (hB'0_eq ▸ hY0_sub) hY2_ins hY3
            have hprop1 := obs_prop_1 hBcomp hBinv1 hBinv2 (hB'1_eq ▸ hc1'_mem)
              (hB'1_eq ▸ hY1_sub) hY0_lt_Y1
            -- Agent 1 picks her favorite bundle r, which satisfies d_1(Y_r) ≤ d_1(M) / 3
            obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image Finset.univ
              (fun j : Fin 3 ↦ d.bundleVal 1 (Y.bundle j)) Finset.univ_nonempty
            have hr_prop : d.bundleVal 1 (Y.bundle r) ≤ d.bundleVal 1 Finset.univ / 3 := by
              have htot := bundleVal_univ_eq_sum_three d hYcomp 1
              have h0 := hr_min 0 (Finset.mem_univ 0)
              have h1 := hr_min 1 (Finset.mem_univ 1)
              have h2 := hr_min 2 (Finset.mem_univ 2)
              linarith
            obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_matching_three
              (P0 := fun j ↦ d.bundleVal 0 (Y.bundle j) ≤ d.bundleVal 0 Finset.univ / 3)
              (P1 := fun j ↦ d.bundleVal 1 (Y.bundle j) ≤ d.bundleVal 1 Finset.univ / 3)
              (P2 := fun j ↦ d.bundleVal 2 (Y.bundle j) ≤ d.bundleVal 2 Finset.univ / 3)
              hprop1 ⟨r, hr_prop⟩ ⟨hprop3.le, Or.inr hprop2.le⟩
            refine ⟨Y.relabel σ, (BundleAllocation.isComplete_relabel σ).mpr hYcomp, Or.inl ?_⟩
            intro i
            fin_cases i
            · simpa using hσ0
            · simpa using hσ1
            · simpa using hσ2

/-- Theorem 2 (`main.tex:201-209`, global disjunction): for any
instance with 3 agents, `m` indivisible chores, and additive disutilities `d`, there exists a
complete allocation `X` (determined in at most `m` iterations starting from Algorithm 2) that is
either proportional (`IsChoreProportional d X`) or `tEFX` (`IsChoreTEFX d X`). -/
theorem exists_proportional_or_tEFX_three_agents {m : ℕ} (d : AdditiveValuation 3 m ℝ) :
    ∃ X : BundleAllocation 3 m,
      X.IsComplete ∧ (IsChoreProportional d X ∨ IsChoreTEFX d X) := by
  -- Start with Algorithm 2 (EFX-Identical) using agent 0's disutility d_0
  let d0 : AdditiveValuation 3 m ℝ :=
    { weight := fun _ c ↦ d.weight 0 c
      weight_nonneg := fun _ c ↦ d.weight_nonneg 0 c }
  let A₀ : BundleAllocation 3 m := efxIdenticalAlloc (n := 3) (d.weight 0)
  have hA₀_comp : A₀.IsComplete := isComplete_efxIdenticalAlloc (d.weight 0)
  have hA₀_efx0 : IsChoreEFX d0 A₀ := isChoreEFX_efxIdenticalAlloc (fun _ _ ↦ rfl)
  -- Relabel so agent 2's favorite bundle is bundle 2
  obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin 3 ↦ d.bundleVal 2 (A₀.bundle j)) Finset.univ_nonempty
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 r
  let A := A₀.relabel σ
  have hA_comp : A.IsComplete := (BundleAllocation.isComplete_relabel σ).mpr hA₀_comp
  have hA_efx0 : ∀ k : Fin 3, IsEFXFeasible d A 0 k := by
    intro k c hc j
    exact hA₀_efx0 (σ k) (σ j) c hc
  have hinv1 : Inv1 d A := ⟨(hA_efx0 0).isTEFXFeasible, (hA_efx0 1).isTEFXFeasible⟩
  have hinv2 : Inv2 d A := fun k _ c hc ↦ hA_efx0 k c hc 2
  have hinv3 : Inv3 d A := by
    refine (isEFXFeasible_of_favorite (i := 2) (k := 2) fun j ↦ ?_).isTEFXFeasible
    simpa [A, σ] using hr_min (σ j) (Finset.mem_univ (σ j))
  exact exists_prop_or_tEFX_from_invariants d m A hA_comp hinv1 hinv2 hinv3 (potential_le A)

/-- Verbatim per-agent form of Theorem 2 (`main.tex:202-209`):
there exists a complete allocation `X` such that for every agent `i : Fin 3`, either
`d_i(X_i) ≤ d_i(M) / 3` or `∀ c ∈ X_i, ∀ j, d_i(X_i \ {c}) ≤ d_i(X_j ∪ {c})`. -/
theorem three_agents_per_agent_prop_or_tEFX {m : ℕ} (d : AdditiveValuation 3 m ℝ) :
    ∃ X : BundleAllocation 3 m,
      X.IsComplete ∧
      ∀ i : Fin 3,
        d.bundleVal i (X.bundle i) ≤ d.bundleVal i Finset.univ / 3 ∨
          ∀ c ∈ X.bundle i, ∀ j : Fin 3,
            d.bundleVal i ((X.bundle i).erase c) ≤ d.bundleVal i (insert c (X.bundle j)) := by
  obtain ⟨X, hcomp, hprop | htefx⟩ := exists_proportional_or_tEFX_three_agents d
  · exact ⟨X, hcomp, fun i ↦ Or.inl (by
      have hi := hprop i
      norm_num at hi
      exact hi)⟩
  · exact ⟨X, hcomp, fun i ↦ Or.inr fun c hc j ↦ htefx i j c hc⟩

/-! ### Appendix A: Non-Degenerate Instances -/

/-- Perturbed additive disutility profile `d'_i(c_j) = d_i(c_j) + ε · 2^{j+1}`
(`main.tex:634`). -/
@[expose] def perturbedValuation {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) : AdditiveValuation n m ℝ where
  weight i c := d.weight i c + ε * (2 : ℝ) ^ (c.val + 1)
  weight_nonneg i c := add_nonneg (d.weight_nonneg i c) (by positivity)

private lemma sum_two_pow_lt {m : ℕ} (S : Finset (Fin m)) :
    ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) < (2 : ℝ) ^ (m + 1) := by
  have hle : ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) ≤ ∑ c : Fin m, (2 : ℝ) ^ (c.val + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  have hfull : ∀ k : ℕ, ∑ c : Fin k, (2 : ℝ) ^ (c.val + 1) = (2 : ℝ) ^ (k + 1) - 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ih]
      ring
  linarith [hfull m]

/-- Binary-encoding injectivity: distinct subsets of `Fin m` have distinct `∑ 2^{c+1}` sums. -/
private lemma sum_two_pow_ne_of_ne {m : ℕ} {S T : Finset (Fin m)} (hne : S ≠ T) :
    ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) ≠ ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) := by
  have hnat : ∀ (A B : Finset (Fin m)), A ≠ B →
      ∑ c ∈ A, 2 ^ (c.val + 1) ≠ ∑ c ∈ B, 2 ^ (c.val + 1) := by
    intro A B hAB
    have hsym_ne : (symmDiff A B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro heq
      exact hAB (symmDiff_eq_bot.mp heq)
    let cMax : Fin m := (symmDiff A B).max' hsym_ne
    have hcMax_mem : cMax ∈ symmDiff A B := Finset.max'_mem _ hsym_ne
    have hlow_sum : ∀ U : Finset (Fin m), (∀ c ∈ U, c < cMax) →
        ∑ c ∈ U, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
      intro U hU
      have hsub : U ⊆ Finset.univ.filter fun c : Fin m ↦ c.val < cMax.val :=
        fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU c hc⟩
      have h1 : ∑ c ∈ U, 2 ^ (c.val + 1) ≤
          ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.val < cMax.val), 2 ^ (c.val + 1) :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.val < cMax.val), 2 ^ (c.val + 1) =
          ∑ k ∈ Finset.range cMax.val, 2 ^ (k + 1) := by
        refine Finset.sum_bij (fun c _ ↦ c.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
        · intro c₁ _ c₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < cMax.val := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hk' cMax.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      have h3 : ∀ t : ℕ, ∑ k ∈ Finset.range t, 2 ^ (k + 1) + 2 = 2 ^ (t + 1) := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [Finset.sum_range_succ]; omega
      have := h3 cMax.val
      omega
    -- Compare (A \ B) and (B \ A): exact same difference as A vs B
    have hsplitA : ∑ c ∈ A, 2 ^ (c.val + 1) =
        ∑ c ∈ A ∩ B, 2 ^ (c.val + 1) + ∑ c ∈ A \ B, 2 ^ (c.val + 1) := by
      have h1 := Finset.sum_sdiff (f := fun c : Fin m ↦ 2 ^ (c.val + 1))
        (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      rw [Finset.sdiff_inter_self_left] at h1
      omega
    have hsplitB : ∑ c ∈ B, 2 ^ (c.val + 1) =
        ∑ c ∈ A ∩ B, 2 ^ (c.val + 1) + ∑ c ∈ B \ A, 2 ^ (c.val + 1) := by
      have h1 := Finset.sum_sdiff (f := fun c : Fin m ↦ 2 ^ (c.val + 1))
        (Finset.inter_subset_right (s₁ := A) (s₂ := B))
      rw [Finset.sdiff_inter_self_right] at h1
      omega
    intro heq
    have hdiff_eq : ∑ c ∈ A \ B, 2 ^ (c.val + 1) = ∑ c ∈ B \ A, 2 ^ (c.val + 1) := by omega
    rcases Finset.mem_symmDiff.mp hcMax_mem with ⟨hcA, hcB⟩ | ⟨hcB, hcA⟩
    · have hge : 2 ^ (cMax.val + 1) ≤ ∑ c ∈ A \ B, 2 ^ (c.val + 1) :=
        Finset.single_le_sum (f := fun c : Fin m ↦ 2 ^ (c.val + 1)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨hcA, hcB⟩)
      have hlt : ∑ c ∈ B \ A, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
        refine hlow_sum (B \ A) fun c hc ↦ ?_
        have hmem_sym : c ∈ symmDiff A B :=
          Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hc))
        have hle := Finset.le_max' (symmDiff A B) c hmem_sym
        have hne_c : c ≠ cMax := fun h ↦ hcB (h ▸ (Finset.mem_sdiff.mp hc).1)
        exact lt_of_le_of_ne hle hne_c
      omega
    · have hge : 2 ^ (cMax.val + 1) ≤ ∑ c ∈ B \ A, 2 ^ (c.val + 1) :=
        Finset.single_le_sum (f := fun c : Fin m ↦ 2 ^ (c.val + 1)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨hcB, hcA⟩)
      have hlt : ∑ c ∈ A \ B, 2 ^ (c.val + 1) < 2 ^ (cMax.val + 1) := by
        refine hlow_sum (A \ B) fun c hc ↦ ?_
        have hmem_sym : c ∈ symmDiff A B :=
          Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hc))
        have hle := Finset.le_max' (symmDiff A B) c hmem_sym
        have hne_c : c ≠ cMax := fun h ↦ hcA (h ▸ (Finset.mem_sdiff.mp hc).1)
        exact lt_of_le_of_ne hle hne_c
      omega
  intro heq
  apply hnat S T hne
  exact_mod_cast heq

/-- Appendix A Lemma part 1 (`main.tex:636-641`):
if `0 < ε` satisfies `ε * 2^{m+1} < |d_i(S) - d_i(T)|` for every unequal pair `(S, T)`, then
strict bundle comparisons `d_i(S) > d_i(T)` are preserved under `perturbedValuation d ε`. -/
theorem nonDegeneracy_strict_preserved {n m : ℕ} {d : AdditiveValuation n m ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hsmall : ∀ (i : Fin n) (S T : Finset (Fin m)),
      d.bundleVal i S ≠ d.bundleVal i T →
      ε * (2 : ℝ) ^ (m + 1) < |d.bundleVal i S - d.bundleVal i T|)
    {i : Fin n} {S T : Finset (Fin m)}
    (hgt : d.bundleVal i T < d.bundleVal i S) :
    (perturbedValuation d ε hε.le).bundleVal i T <
      (perturbedValuation d ε hε.le).bundleVal i S := by
  have hgap : ε * (2 : ℝ) ^ (m + 1) < d.bundleVal i S - d.bundleVal i T := by
    have h1 := hsmall i S T (ne_of_gt hgt)
    rwa [abs_of_pos (sub_pos.mpr hgt)] at h1
  have hS : (perturbedValuation d ε hε.le).bundleVal i S =
      d.bundleVal i S + ε * ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) := by
    simp only [AdditiveValuation.bundleVal, perturbedValuation, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hT : (perturbedValuation d ε hε.le).bundleVal i T =
      d.bundleVal i T + ε * ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) := by
    simp only [AdditiveValuation.bundleVal, perturbedValuation, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hS_nn : 0 ≤ ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hT_lt : ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) < (2 : ℝ) ^ (m + 1) := sum_two_pow_lt T
  rw [hS, hT]
  nlinarith

/-- Appendix A Lemma part 2a (`main.tex:642`): the perturbed
instance `perturbedValuation d ε` is non-degenerate. -/
theorem nonDegeneracy_perturbed_isNonDegenerate {n m : ℕ} {d : AdditiveValuation n m ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hsmall : ∀ (i : Fin n) (S T : Finset (Fin m)),
      d.bundleVal i S ≠ d.bundleVal i T →
      ε * (2 : ℝ) ^ (m + 1) < |d.bundleVal i S - d.bundleVal i T|) :
    IsNonDegenerate (perturbedValuation d ε hε.le) := by
  intro i S T hne
  rcases lt_trichotomy (d.bundleVal i S) (d.bundleVal i T) with hlt | heq | hgt
  · exact ne_of_lt (nonDegeneracy_strict_preserved hε hsmall hlt)
  · have hS : (perturbedValuation d ε hε.le).bundleVal i S =
        d.bundleVal i S + ε * ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) := by
      simp only [AdditiveValuation.bundleVal, perturbedValuation, Finset.sum_add_distrib,
        Finset.mul_sum]
    have hT : (perturbedValuation d ε hε.le).bundleVal i T =
        d.bundleVal i T + ε * ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) := by
      simp only [AdditiveValuation.bundleVal, perturbedValuation, Finset.sum_add_distrib,
        Finset.mul_sum]
    rw [hS, hT, heq]
    intro hEq
    have hmul : ε * ∑ c ∈ S, (2 : ℝ) ^ (c.val + 1) = ε * ∑ c ∈ T, (2 : ℝ) ^ (c.val + 1) := by
      linarith
    exact sum_two_pow_ne_of_ne hne (mul_left_cancel₀ hε.ne' hmul)
  · exact ne_of_gt (nonDegeneracy_strict_preserved hε hsmall hgt)

/-- Appendix A Lemma part 2b (`main.tex:642-643`): any `tEFX`
allocation for the perturbed instance `perturbedValuation d ε` is also `tEFX` for `d`. -/
theorem nonDegeneracy_tEFX_transfer {n m : ℕ} {d : AdditiveValuation n m ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hsmall : ∀ (i : Fin n) (S T : Finset (Fin m)),
      d.bundleVal i S ≠ d.bundleVal i T →
      ε * (2 : ℝ) ^ (m + 1) < |d.bundleVal i S - d.bundleVal i T|)
    {A : BundleAllocation n m}
    (htefx : IsChoreTEFX (perturbedValuation d ε hε.le) A) :
    IsChoreTEFX d A := by
  intro i j c hc
  by_contra hlt
  push Not at hlt
  have hgt' := nonDegeneracy_strict_preserved hε hsmall hlt
  linarith [htefx i j c hc]

/-- Appendix A reduction (`main.tex:630`): if every non-degenerate `n`-agent, `m`-chore
additive instance admits a complete `tEFX` allocation, then every additive instance admits one. -/
theorem exists_tEFX_of_forall_nonDegenerate {n m : ℕ}
    (hnd : ∀ d' : AdditiveValuation n m ℝ, IsNonDegenerate d' →
      ∃ A : BundleAllocation n m, A.IsComplete ∧ IsChoreTEFX d' A)
    (d : AdditiveValuation n m ℝ) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ IsChoreTEFX d A := by
  classical
  let gaps : Finset (Fin n × Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter fun t ↦ d.bundleVal t.1 t.2.1 ≠ d.bundleVal t.1 t.2.2
  by_cases hg : gaps.Nonempty
  · let δ : ℝ := gaps.inf' hg fun t ↦ |d.bundleVal t.1 t.2.1 - d.bundleVal t.1 t.2.2|
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro t ht
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp ht).2)
    let ε : ℝ := δ / (2 * (2 : ℝ) ^ (m + 1))
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    have hsmall : ∀ (i : Fin n) (S T : Finset (Fin m)),
        d.bundleVal i S ≠ d.bundleVal i T →
        ε * (2 : ℝ) ^ (m + 1) < |d.bundleVal i S - d.bundleVal i T| := by
      intro i S T hne
      have hmem : (i, S, T) ∈ gaps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle : δ ≤ |d.bundleVal i S - d.bundleVal i T| :=
        Finset.inf'_le (fun t : Fin n × Finset (Fin m) × Finset (Fin m) ↦
          |d.bundleVal t.1 t.2.1 - d.bundleVal t.1 t.2.2|) hmem
      have hmul : ε * (2 : ℝ) ^ (m + 1) = δ / 2 := by
        dsimp only [ε]
        have hpow : ((2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
        field_simp [hpow]
      linarith
    obtain ⟨A, hcomp, htefx'⟩ := hnd (perturbedValuation d ε hε_pos.le)
      (nonDegeneracy_perturbed_isNonDegenerate hε_pos hsmall)
    exact ⟨A, hcomp, nonDegeneracy_tEFX_transfer hε_pos hsmall htefx'⟩
  · -- Degenerate zero-gap case: every agent values all subsets equally, so any perturbation works
    have hsmall : ∀ (i : Fin n) (S T : Finset (Fin m)),
        d.bundleVal i S ≠ d.bundleVal i T →
        (1 : ℝ) * (2 : ℝ) ^ (m + 1) < |d.bundleVal i S - d.bundleVal i T| := by
      intro i S T hne
      exact absurd ⟨(i, S, T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩ hg
    obtain ⟨A, hcomp, htefx'⟩ := hnd (perturbedValuation d 1 zero_le_one)
      (nonDegeneracy_perturbed_isNonDegenerate zero_lt_one hsmall)
    exact ⟨A, hcomp, nonDegeneracy_tEFX_transfer zero_lt_one hsmall htefx'⟩

end Papers.arxiv_2305_04788
