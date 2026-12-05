module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.InapproxGadget
public import Papers.arxiv_2310_12269.Discrete
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Balanced Bipartite Graphs, Augmentation, Duplication, and Section 5 Gap Problems

This module provides the discrete graph-theoretic foundation for Section 5 (`main.tex:476-550`)
of `arXiv:2310.12269`:
* finite bipartite matching augmentation (`exists_augment_matching`,
  `exists_maximalMatching_eq_of_le`, `main.tex:547`);
* encodable balanced bipartite graphs (`BalancedBipGraph`, `encBalancedBipGraph`) and the Section 5
  promise gap problems `GapBipartiteEMM` (Theorem 4, Dudycz et al., `main.tex:480-486`) and
  `GapMaxWeakPM`;
* `c`-fold disjoint graph duplication (`dupBalanced`) with maximal-matching lifting and splitting;
* the polynomial-time translation `toCslibGraph` into `Cslib.Complexity.Graph` connecting our
  bipartite matchings to `Cslib.Complexity.Graph.maximumMatching`.

## Main definitions

* `Papers.arxiv_2310_12269.BalancedBipGraph`, `Papers.arxiv_2310_12269.encBalancedBipGraph`.
* `Papers.arxiv_2310_12269.GapBipartiteEMM`, `Papers.arxiv_2310_12269.GapMaxWeakPM`.
* `Papers.arxiv_2310_12269.DudyczEMMInapproxHypothesis`,
  `Papers.arxiv_2310_12269.IsApproxWeakPMAlg`.
* `Papers.arxiv_2310_12269.dupBalanced`, `Papers.arxiv_2310_12269.toCslibGraph`.

## Main results

* `Papers.arxiv_2310_12269.exists_maximalMatching`,
  `Papers.arxiv_2310_12269.exists_augment_matching`,
  `Papers.arxiv_2310_12269.exists_maximalMatching_eq_of_le`.
* `Papers.arxiv_2310_12269.dupBalanced_lift_matching`,
  `Papers.arxiv_2310_12269.dupBalanced_maximalMatching_card_ge`.
* `Papers.arxiv_2310_12269.toCslibGraph_matching_le`,
  `Papers.arxiv_2310_12269.exists_matching_of_toCslibGraph`,
  `Papers.arxiv_2310_12269.computableInPolyTime_toCslibGraph`.
-/

open Finset Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### List length helper and bipartite matching augmentation (`main.tex:547`) -/

/-- Length of `l.flatMap f` when every fiber `f a` has constant length `k`. -/
lemma list_flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    ring

/-- Every finite bipartite graph admits a maximal matching. -/
theorem exists_maximalMatching {U W E : Type*} [Finite E] (G : BipartiteGraph U W E) :
    ∃ M : Finset E, G.IsMaximalMatching M := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let S : Finset (Finset E) := Finset.univ.filter fun M => G.IsMatching M
  have hEmptyMatch : G.IsMatching ∅ :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hEmptyMatch⟩⟩
  obtain ⟨M, hMS, hMax⟩ := Finset.exists_max_image S Finset.card hne
  have hM : G.IsMatching M := (Finset.mem_filter.1 hMS).2
  refine ⟨M, BipartiteGraph.isMaximalMatching_iff.2 ⟨hM, fun e => ?_⟩⟩
  by_contra hNeither
  push Not at hNeither
  obtain ⟨huUnm, hwUnm⟩ := hNeither
  have heNot : e ∉ M := fun he => huUnm (BipartiteGraph.matchedU_iff.2 ⟨e, he, rfl⟩)
  have hIns : G.IsMatching (insert e M) := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.1 h₂ with rfl | h₂'
      · rfl
      · exact False.elim (huUnm (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂', hu.symm⟩))
      · exact False.elim (huUnm (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁', hu⟩))
      · exact hM.uEnd_inj e₁ h₁' e₂ h₂' hu
    · intro e₁ h₁ e₂ h₂ hw
      rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.1 h₂ with rfl | h₂'
      · rfl
      · exact False.elim (hwUnm (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂', hw.symm⟩))
      · exact False.elim (hwUnm (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁', hw⟩))
      · exact hM.wEnd_inj e₁ h₁' e₂ h₂' hw
  have hLe := hMax (insert e M) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIns⟩)
  rw [Finset.card_insert_of_notMem heNot] at hLe
  omega

/-- Bipartite matching augmentation: if `M` and `Mstar` are matchings in `G` with
`|M| < |Mstar|`, then there is a matching `M₁ ⊆ M ∪ Mstar` of size `|M| + 1` covering every
vertex covered by `M`. -/
theorem exists_augment_matching {U W E : Type*} [DecidableEq E]
    {G : BipartiteGraph U W E} :
    ∀ (k : ℕ) {M Mstar : Finset E}, M.card = k →
      G.IsMatching M → G.IsMatching Mstar → M.card < Mstar.card →
      ∃ M₁ : Finset E, M₁ ⊆ M ∪ Mstar ∧ G.IsMatching M₁ ∧ M₁.card = M.card + 1 ∧
        (∀ u, G.MatchedU M u → G.MatchedU M₁ u) ∧ (∀ w, G.MatchedW M w → G.MatchedW M₁ w) := by
  classical
  intro k
  induction k with
  | zero =>
    intro M Mstar hMk hM hMs hlt
    have hEmpty : M = ∅ := Finset.card_eq_zero.1 hMk
    subst hEmpty
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < Mstar.card)
    refine ⟨{e}, fun x hx => Finset.mem_union_right _ (Finset.mem_singleton.1 hx ▸ he),
      ⟨fun e₁ h₁ e₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂],
       fun e₁ h₁ e₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂]⟩,
      by simp,
      fun u hu => (by obtain ⟨_, h, _⟩ := BipartiteGraph.matchedU_iff.1 hu; cases h),
      fun w hw => (by obtain ⟨_, h, _⟩ := BipartiteGraph.matchedW_iff.1 hw; cases h)⟩
  | succ k ih =>
    intro M Mstar hMk hM hMs hlt
    have hCardU : (M.image G.uEnd).card < (Mstar.image G.uEnd).card := by
      rw [Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hM.uEnd_inj e₁ h₁ e₂ h₂ h,
          Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hMs.uEnd_inj e₁ h₁ e₂ h₂ h]
      exact hlt
    have hNotSub : ¬ Mstar.image G.uEnd ⊆ M.image G.uEnd := fun h =>
      not_le_of_gt hCardU (Finset.card_le_card h)
    rw [Finset.not_subset] at hNotSub
    obtain ⟨u₀, hu₀Ms, hu₀NotM⟩ := hNotSub
    obtain ⟨e₀, he₀Ms, he₀u⟩ := Finset.mem_image.1 hu₀Ms
    have hu₀Unm : ¬ G.MatchedU M u₀ := by
      rw [BipartiteGraph.matchedU_iff]; rintro ⟨f, hf, hfu⟩
      exact hu₀NotM (Finset.mem_image.2 ⟨f, hf, hfu⟩)
    let w₀ := G.wEnd e₀
    by_cases hw₀M : G.MatchedW M w₀
    · obtain ⟨f₀, hf₀M, hf₀w⟩ := BipartiteGraph.matchedW_iff.1 hw₀M
      let u₁ := G.uEnd f₀
      let M' := M.erase f₀
      let Mstar' := Mstar.erase e₀
      have hM'card : M'.card = k := by rw [Finset.card_erase_of_mem hf₀M, hMk]; omega
      have hMs'card : Mstar'.card = Mstar.card - 1 := Finset.card_erase_of_mem he₀Ms
      have hM' : G.IsMatching M' := hM.subset (Finset.erase_subset _ _)
      have hMs' : G.IsMatching Mstar' := hMs.subset (Finset.erase_subset _ _)
      obtain ⟨M₁', hSub', hM₁', hCard', hCovU', hCovW'⟩ := ih hM'card hM' hMs' (by omega)
      have hw₀Unm : ¬ G.MatchedW M₁' w₀ := by
        rw [BipartiteGraph.matchedW_iff]; rintro ⟨g, hg, hgw⟩
        rcases Finset.mem_union.1 (hSub' hg) with hgM | hgMs
        · exact (Finset.mem_erase.1 hgM).1
            (hM.wEnd_inj g (Finset.mem_of_mem_erase hgM) f₀ hf₀M (hgw.trans hf₀w.symm))
        · exact (Finset.mem_erase.1 hgMs).1
            (hMs.wEnd_inj g (Finset.mem_of_mem_erase hgMs) e₀ he₀Ms hgw)
      have hu₀Unm' : ¬ G.MatchedU M₁' u₀ := by
        rw [BipartiteGraph.matchedU_iff]; rintro ⟨g, hg, hgu⟩
        rcases Finset.mem_union.1 (hSub' hg) with hgM | hgMs
        · exact hu₀Unm (BipartiteGraph.matchedU_iff.2 ⟨g, Finset.mem_of_mem_erase hgM, hgu⟩)
        · exact (Finset.mem_erase.1 hgMs).1
            (hMs.uEnd_inj g (Finset.mem_of_mem_erase hgMs) e₀ he₀Ms (hgu.trans he₀u.symm))
      by_cases hu₁M₁' : G.MatchedU M₁' u₁
      · refine ⟨insert e₀ M₁', ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact Finset.mem_union_right _ he₀Ms
          · rcases Finset.mem_union.1 (hSub' hg) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h)
        · constructor
          · intro e₁ h₁ e₂ h₂ hu
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim
                (hu₀Unm' (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂', hu.symm.trans he₀u⟩))
            · exact False.elim (hu₀Unm' (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁', hu.trans he₀u⟩))
            · exact hM₁'.uEnd_inj e₁ h₁' e₂ h₂' hu
          · intro e₁ h₁ e₂ h₂ hw
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim (hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂', hw.symm⟩))
            · exact False.elim (hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁', hw⟩))
            · exact hM₁'.wEnd_inj e₁ h₁' e₂ h₂' hw
        · have hnot : e₀ ∉ M₁' := fun h => hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨e₀, h, rfl⟩)
          rw [Finset.card_insert_of_notMem hnot, hCard', hM'card, hMk]
        · intro u hu
          obtain ⟨g, hgM, hgu⟩ := BipartiteGraph.matchedU_iff.1 hu
          by_cases hgf : g = f₀
          · subst hgf; rw [← hgu]
            obtain ⟨g', hg', hg'u⟩ := BipartiteGraph.matchedU_iff.1 hu₁M₁'
            exact BipartiteGraph.matchedU_iff.2 ⟨g', Finset.mem_insert_of_mem hg', hg'u⟩
          · obtain ⟨g', hg', hg'u⟩ := BipartiteGraph.matchedU_iff.1
              (hCovU' u (BipartiteGraph.matchedU_iff.2 ⟨g, Finset.mem_erase.2 ⟨hgf, hgM⟩, hgu⟩))
            exact BipartiteGraph.matchedU_iff.2 ⟨g', Finset.mem_insert_of_mem hg', hg'u⟩
        · intro w hw
          obtain ⟨g, hgM, hgw⟩ := BipartiteGraph.matchedW_iff.1 hw
          by_cases hgf : g = f₀
          · subst hgf; rw [← hgw, hf₀w]
            exact BipartiteGraph.matchedW_iff.2 ⟨e₀, Finset.mem_insert_self _ _, rfl⟩
          · obtain ⟨g', hg', hg'w⟩ := BipartiteGraph.matchedW_iff.1
              (hCovW' w (BipartiteGraph.matchedW_iff.2 ⟨g, Finset.mem_erase.2 ⟨hgf, hgM⟩, hgw⟩))
            exact BipartiteGraph.matchedW_iff.2 ⟨g', Finset.mem_insert_of_mem hg', hg'w⟩
      · refine ⟨insert f₀ M₁', ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact Finset.mem_union_left _ hf₀M
          · rcases Finset.mem_union.1 (hSub' hg) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h)
        · constructor
          · intro e₁ h₁ e₂ h₂ hu
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim (hu₁M₁' (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂', hu.symm⟩))
            · exact False.elim (hu₁M₁' (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁', hu⟩))
            · exact hM₁'.uEnd_inj e₁ h₁' e₂ h₂' hu
          · intro e₁ h₁ e₂ h₂ hw
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim
                (hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂', hw.symm.trans hf₀w⟩))
            · exact False.elim (hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁', hw.trans hf₀w⟩))
            · exact hM₁'.wEnd_inj e₁ h₁' e₂ h₂' hw
        · have hnot : f₀ ∉ M₁' := fun h => hw₀Unm (BipartiteGraph.matchedW_iff.2 ⟨f₀, h, hf₀w⟩)
          rw [Finset.card_insert_of_notMem hnot, hCard', hM'card, hMk]
        · intro u hu
          obtain ⟨g, hgM, hgu⟩ := BipartiteGraph.matchedU_iff.1 hu
          by_cases hgf : g = f₀
          · rw [hgf] at hgu
            exact BipartiteGraph.matchedU_iff.2 ⟨f₀, Finset.mem_insert_self _ _, hgu⟩
          · obtain ⟨g', hg', hg'u⟩ := BipartiteGraph.matchedU_iff.1
              (hCovU' u (BipartiteGraph.matchedU_iff.2 ⟨g, Finset.mem_erase.2 ⟨hgf, hgM⟩, hgu⟩))
            exact BipartiteGraph.matchedU_iff.2 ⟨g', Finset.mem_insert_of_mem hg', hg'u⟩
        · intro w hw
          obtain ⟨g, hgM, hgw⟩ := BipartiteGraph.matchedW_iff.1 hw
          by_cases hgf : g = f₀
          · rw [hgf] at hgw
            exact BipartiteGraph.matchedW_iff.2 ⟨f₀, Finset.mem_insert_self _ _, hgw⟩
          · obtain ⟨g', hg', hg'w⟩ := BipartiteGraph.matchedW_iff.1
              (hCovW' w (BipartiteGraph.matchedW_iff.2 ⟨g, Finset.mem_erase.2 ⟨hgf, hgM⟩, hgw⟩))
            exact BipartiteGraph.matchedW_iff.2 ⟨g', Finset.mem_insert_of_mem hg', hg'w⟩
    · have hnot : e₀ ∉ M := fun h => hu₀Unm (BipartiteGraph.matchedU_iff.2 ⟨e₀, h, he₀u⟩)
      refine ⟨insert e₀ M,
        fun g hg => by
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact Finset.mem_union_right _ he₀Ms
          · exact Finset.mem_union_left _ hg,
        ⟨fun e₁ h₁ e₂ h₂ hu => by
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim
                (hu₀Unm (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂', hu.symm.trans he₀u⟩))
            · exact False.elim (hu₀Unm (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁', hu.trans he₀u⟩))
            · exact hM.uEnd_inj e₁ h₁' e₂ h₂' hu,
         fun e₁ h₁ e₂ h₂ hw => by
            rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂'
            · rfl
            · exact False.elim (hw₀M (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂', hw.symm⟩))
            · exact False.elim (hw₀M (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁', hw⟩))
            · exact hM.wEnd_inj e₁ h₁' e₂ h₂' hw⟩,
        Finset.card_insert_of_notMem hnot,
        fun u hu => by
          obtain ⟨g, hg, hgu⟩ := BipartiteGraph.matchedU_iff.1 hu
          exact BipartiteGraph.matchedU_iff.2 ⟨g, Finset.mem_insert_of_mem hg, hgu⟩,
        fun w hw => by
          obtain ⟨g, hg, hgw⟩ := BipartiteGraph.matchedW_iff.1 hw
          exact BipartiteGraph.matchedW_iff.2 ⟨g, Finset.mem_insert_of_mem hg, hgw⟩⟩

/-- If `G` admits a maximal matching `M` of size `≤ m` and a matching `Mstar` of size `≥ m`, then
`G` admits a maximal matching of size exactly `m` (`main.tex:547`). -/
theorem exists_maximalMatching_eq_of_le {U W E : Type*}
    {G : BipartiteGraph U W E} {M Mstar : Finset E} {m : ℕ}
    (hMmax : G.IsMaximalMatching M) (hMs : G.IsMatching Mstar)
    (hLe : M.card ≤ m) (hMsGe : m ≤ Mstar.card) :
    ∃ M' : Finset E, G.IsMaximalMatching M' ∧ M'.card = m := by
  classical
  suffices h : ∀ d : ℕ, ∀ M₀ : Finset E, G.IsMaximalMatching M₀ → M₀.card + d = m →
      ∃ M' : Finset E, G.IsMaximalMatching M' ∧ M'.card = m from
    h (m - M.card) M hMmax (by omega)
  intro d
  induction d with
  | zero => intro M₀ hM₀ hEq; exact ⟨M₀, hM₀, by omega⟩
  | succ d ih =>
    intro M₀ hM₀ hEq
    have hlt : M₀.card < Mstar.card := by omega
    obtain ⟨M₁, _, hM₁, hCard₁, hCovU, hCovW⟩ :=
      exists_augment_matching M₀.card rfl hM₀.isMatching hMs hlt
    have hM₁max : G.IsMaximalMatching M₁ := by
      rw [BipartiteGraph.isMaximalMatching_iff]
      refine ⟨hM₁, fun e => ?_⟩
      rcases (BipartiteGraph.isMaximalMatching_iff.1 hM₀).2 e with h1 | h2
      · exact Or.inl (hCovU _ h1)
      · exact Or.inr (hCovW _ h2)
    exact ih M₁ hM₁max (by omega)

/-! ### Balanced bipartite graphs and Section 5 promise gap problems -/

/-- A discrete balanced bipartite graph $G = (U, W, E)$ with $|U| = |W| = n$ and an edge list of
pairs $(u, w) \in [n] \times [n]$. -/
@[ext]
structure BalancedBipGraph where
  /-- Number of vertices on each side. -/
  n : ℕ
  /-- List of edges `(u, w)`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Bitstring encoding of `BalancedBipGraph`, storing `n` in unary and `edges` as a list of binary
pairs. -/
@[expose] def encBalancedBipGraph : BalancedBipGraph ↪ List Bool :=
  (⟨fun G => (G.n, G.edges), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩ :
    BalancedBipGraph ↪ ℕ × List (ℕ × ℕ)).trans
    (encPair encUnary (encList (encPair encNat encNat)))

theorem computableInPolyTime_balancedBip_n {α : Type} {enc : α ↪ List Bool}
    {f : α → BalancedBipGraph} (hf : ComputableInPolyTime f enc encBalancedBipGraph) :
    ComputableInPolyTime (fun a => (f a).n) enc encUnary := by
  have h1 : ComputableInPolyTime (fun G : BalancedBipGraph => (G.n, G.edges))
      encBalancedBipGraph (encPair encUnary (encList (encPair encNat encNat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ComputableInPolyTime.fst' (h1.comp' hf)

theorem computableInPolyTime_balancedBip_edges {α : Type} {enc : α ↪ List Bool}
    {f : α → BalancedBipGraph} (hf : ComputableInPolyTime f enc encBalancedBipGraph) :
    ComputableInPolyTime (fun a => (f a).edges) enc (encList (encPair encNat encNat)) := by
  have h1 : ComputableInPolyTime (fun G : BalancedBipGraph => (G.n, G.edges))
      encBalancedBipGraph (encPair encUnary (encList (encPair encNat encNat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ComputableInPolyTime.snd' (h1.comp' hf)

namespace BalancedBipGraph

/-- Valid edge indices of a `BalancedBipGraph`. -/
abbrev Edge (G : BalancedBipGraph) : Type :=
  { i : Fin G.edges.length // G.edges[i].1 < G.n ∧ G.edges[i].2 < G.n }

/-- Underlying `BipartiteGraph` on `Fin G.n` and `Fin G.n`. -/
@[expose] def toBipGraph (G : BalancedBipGraph) : BipartiteGraph (Fin G.n) (Fin G.n) G.Edge where
  uEnd e := ⟨G.edges[e.1].1, e.2.1⟩
  wEnd e := ⟨G.edges[e.1].2, e.2.2⟩

/-- The $U$-endpoint of an edge in `G.toBipGraph`. -/
@[simp] theorem toBipGraph_uEnd (G : BalancedBipGraph) (e : G.Edge) :
    G.toBipGraph.uEnd e = ⟨G.edges[e.1].1, e.2.1⟩ := rfl

/-- The $W$-endpoint of an edge in `G.toBipGraph`. -/
@[simp] theorem toBipGraph_wEnd (G : BalancedBipGraph) (e : G.Edge) :
    G.toBipGraph.wEnd e = ⟨G.edges[e.1].2, e.2.2⟩ := rfl

/-- A `BalancedBipGraph` is simple when all edges are in bounds and distinct. -/
@[expose] def Simple (G : BalancedBipGraph) : Prop :=
  (∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n) ∧ G.edges.Nodup

/-- Minimum cardinality of a maximal matching in `G`. -/
@[expose] noncomputable def minMaximalMatchingCard (G : BalancedBipGraph) : ℕ :=
  sInf { k : ℕ | ∃ M : Finset G.Edge, G.toBipGraph.IsMaximalMatching M ∧ M.card = k }

theorem minMaximalMatchingCard_attained (G : BalancedBipGraph) :
    ∃ M : Finset G.Edge, G.toBipGraph.IsMaximalMatching M ∧
      M.card = G.minMaximalMatchingCard := by
  obtain ⟨M₀, hM₀⟩ := exists_maximalMatching G.toBipGraph
  have hne : ({ k : ℕ | ∃ M : Finset G.Edge,
      G.toBipGraph.IsMaximalMatching M ∧ M.card = k }).Nonempty :=
    ⟨M₀.card, M₀, hM₀, rfl⟩
  exact Nat.sInf_mem hne

theorem minMaximalMatchingCard_le {G : BalancedBipGraph} {M : Finset G.Edge}
    (hM : G.toBipGraph.IsMaximalMatching M) :
    G.minMaximalMatchingCard ≤ M.card :=
  Nat.sInf_le ⟨M, hM, rfl⟩

end BalancedBipGraph

/-- **Theorem 4 promise gap problem** (`thm:EMM-inappr`, `main.tex:480-486`): distinguish balanced
simple bipartite graphs with a maximal matching of size $\le (1/2 + \delta) n$ from those where
every maximal matching has size $\ge (1 - \delta) n$. -/
@[expose] noncomputable def GapBipartiteEMM (δ : ℝ) : PromiseProblem BalancedBipGraph :=
  (PromiseProblem.gapMin
    (fun G : BalancedBipGraph => (G.minMaximalMatchingCard : ℝ))
    (fun G => (1 / 2 + δ) * (G.n : ℝ))
    (fun G => (1 - δ) * (G.n : ℝ))).restrict {G | G.Simple ∧ 0 < G.n}

/-- YES-instance characterization for `GapBipartiteEMM δ`. -/
theorem mem_yes_gapBipartiteEMM_iff (δ : ℝ) (G : BalancedBipGraph) :
    G ∈ (GapBipartiteEMM δ).yes ↔
      (G.minMaximalMatchingCard : ℝ) ≤ (1 / 2 + δ) * (G.n : ℝ) ∧ G.Simple ∧ 0 < G.n := by
  simp only [GapBipartiteEMM, PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq,
    PromiseProblem.mem_yes_gapMin]

/-- NO-instance characterization for `GapBipartiteEMM δ`. -/
theorem mem_no_gapBipartiteEMM_iff (δ : ℝ) (G : BalancedBipGraph) :
    G ∈ (GapBipartiteEMM δ).no ↔
      ((1 - δ) * (G.n : ℝ) ≤ (G.minMaximalMatchingCard : ℝ) ∧
        (1 / 2 + δ) * (G.n : ℝ) < (1 - δ) * (G.n : ℝ)) ∧
      G.Simple ∧ 0 < G.n := by
  simp only [GapBipartiteEMM, PromiseProblem.no_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq,
    PromiseProblem.mem_no_gapMin]

/-- **Gap problem for `MAX-WEAK-PM`** at approximation factor `r`: distinguish simple discrete
instances with $\mathrm{maxWeakPMCard}(I) \ge t$ from those with
$\mathrm{maxWeakPMCard}(I) \le r \cdot t$ (with $t > 0$). -/
@[expose] noncomputable def GapMaxWeakPM (r : ℝ) :
    PromiseProblem (DiscretePrefInstance × ℕ) :=
  (PromiseProblem.gapMax
    (fun p : DiscretePrefInstance × ℕ => (p.1.maxWeakPMCard : ℝ))
    (fun p => (p.2 : ℝ))
    (fun p => r * (p.2 : ℝ))).restrict {p | p.1.Simple ∧ 0 < p.2}

/-- YES-instance characterization for `GapMaxWeakPM r`. -/
theorem mem_yes_gapMaxWeakPM_iff (r : ℝ) (p : DiscretePrefInstance × ℕ) :
    p ∈ (GapMaxWeakPM r).yes ↔
      (p.2 : ℝ) ≤ (p.1.maxWeakPMCard : ℝ) ∧ p.1.Simple ∧ 0 < p.2 := by
  simp only [GapMaxWeakPM, PromiseProblem.yes_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq,
    PromiseProblem.mem_yes_gapMax]

/-- NO-instance characterization for `GapMaxWeakPM r`. -/
theorem mem_no_gapMaxWeakPM_iff (r : ℝ) (p : DiscretePrefInstance × ℕ) :
    p ∈ (GapMaxWeakPM r).no ↔
      ((p.1.maxWeakPMCard : ℝ) ≤ r * (p.2 : ℝ) ∧ r * (p.2 : ℝ) < (p.2 : ℝ)) ∧
      p.1.Simple ∧ 0 < p.2 := by
  simp only [GapMaxWeakPM, PromiseProblem.no_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq,
    PromiseProblem.mem_no_gapMax]

/-- The conditional gap-hardness conclusion of **Theorem 4** (Dudycz et al., `thm:EMM-inappr`,
`main.tex:480-486`), which holds assuming either the strong Unique Games Conjecture (strong-UGC)
or the Small Set Expansion Hypothesis (SSEH). -/
@[expose] def DudyczEMMInapproxHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → PromiseProblem.NPHard encBalancedBipGraph (GapBipartiteEMM δ)

/-- A polynomial-time `r`-approximation algorithm for `MAX-WEAK-PM` on simple discrete instances. -/
@[expose] def IsApproxWeakPMAlg (r : ℝ) (A : DiscretePrefInstance → ℕ) : Prop :=
  ComputableInPolyTime A encDiscretePrefInstance encNat ∧
    ∀ I : DiscretePrefInstance, I.Simple →
      r * (I.maxWeakPMCard : ℝ) ≤ (A I : ℝ) ∧ (A I : ℝ) ≤ (I.maxWeakPMCard : ℝ)

/-! ### `c`-fold disjoint graph duplication -/

/-- `c` disjoint copies of a `BalancedBipGraph`. -/
@[expose] def dupBalanced (c : ℕ) (G : BalancedBipGraph) : BalancedBipGraph where
  n := c * G.n
  edges := (List.range c).flatMap fun r => G.edges.map fun e => (r * G.n + e.1, r * G.n + e.2)

/-- Side size of `dupBalanced c G`. -/
@[simp] theorem dupBalanced_n (c : ℕ) (G : BalancedBipGraph) :
    (dupBalanced c G).n = c * G.n := rfl

/-- Edge list of `dupBalanced c G`. -/
@[simp] theorem dupBalanced_edges (c : ℕ) (G : BalancedBipGraph) :
    (dupBalanced c G).edges =
      (List.range c).flatMap fun r => G.edges.map fun e => (r * G.n + e.1, r * G.n + e.2) := rfl

private lemma dupBalanced_edges_length (c : ℕ) (G : BalancedBipGraph) :
    (dupBalanced c G).edges.length = c * G.edges.length := by
  dsimp only [dupBalanced]
  rw [list_flatMap_length_const _ _ G.edges.length (fun _ _ => List.length_map _),
      List.length_range]

private lemma dupBalanced_edges_getElem (c : ℕ) (G : BalancedBipGraph) (r : ℕ) (hr : r < c)
    (i : ℕ) (hi : i < G.edges.length) :
    (dupBalanced c G).edges[r * G.edges.length + i]'(by
      rw [dupBalanced_edges_length]; have : r + 1 ≤ c := hr; nlinarith) =
    (r * G.n + G.edges[i].1, r * G.n + G.edges[i].2) := by
  have hflat : ∀ (k : ℕ) (hrk : r < k),
      ((List.range k).flatMap fun r' =>
        G.edges.map fun e => (r' * G.n + e.1, r' * G.n + e.2))[r * G.edges.length + i]'(by
          rw [list_flatMap_length_const _ _ G.edges.length (fun _ _ => List.length_map _),
              List.length_range]; have : r + 1 ≤ k := hrk; nlinarith) =
      (r * G.n + G.edges[i].1, r * G.n + G.edges[i].2) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hrk
      have hsplit : (List.range (k + 1)).flatMap (fun r' =>
          G.edges.map fun e => (r' * G.n + e.1, r' * G.n + e.2)) =
          ((List.range k).flatMap fun r' =>
            G.edges.map fun e => (r' * G.n + e.1, r' * G.n + e.2)) ++
          (G.edges.map fun e => (k * G.n + e.1, k * G.n + e.2)) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
      have hlenK : ((List.range k).flatMap fun r' =>
          G.edges.map fun e => (r' * G.n + e.1, r' * G.n + e.2)).length = k * G.edges.length := by
        rw [list_flatMap_length_const _ _ G.edges.length (fun _ _ => List.length_map _),
            List.length_range]
      by_cases hlt : r < k
      · have hlt' : r * G.edges.length + i < k * G.edges.length := by
          have : r + 1 ≤ k := hlt; nlinarith
        simp only [hsplit]
        rw [List.getElem_append_left (by rw [hlenK]; exact hlt')]
        exact ih hlt
      · have heq : r = k := by omega
        subst heq
        simp only [hsplit]
        rw [List.getElem_append_right (by rw [hlenK]; omega)]
        have hsub : r * G.edges.length + i -
            ((List.range r).flatMap fun r' =>
              G.edges.map fun e => (r' * G.n + e.1, r' * G.n + e.2)).length = i := by
          rw [hlenK]; omega
        simp only [hsub, List.getElem_map]
  exact hflat c hr

theorem dupBalanced_simple {c : ℕ} {G : BalancedBipGraph} (hS : G.Simple) :
    (dupBalanced c G).Simple := by
  constructor
  · intro e he
    simp only [dupBalanced, List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨r, hr, ⟨u, w⟩, huw, rfl⟩ := he
    obtain ⟨hu, hw⟩ := hS.1 _ huw
    have : r + 1 ≤ c := hr
    dsimp only [dupBalanced] at *
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hEq
    have hL := dupBalanced_edges_length c G
    have ha : a.val < c * G.edges.length := by have := a.isLt; omega
    have hb : b.val < c * G.edges.length := by have := b.isLt; omega
    have hLpos : 0 < G.edges.length := by
      by_contra h0; push Not at h0
      have : G.edges.length = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at ha; omega
    let ra := a.val / G.edges.length
    let ia := a.val % G.edges.length
    let rb := b.val / G.edges.length
    let ib := b.val % G.edges.length
    have hra : ra < c := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hia : ia < G.edges.length := Nat.mod_lt _ hLpos
    have hrb : rb < c := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hib : ib < G.edges.length := Nat.mod_lt _ hLpos
    have haEq : ra * G.edges.length + ia = a.val := by
      have := Nat.div_add_mod a.val G.edges.length; rw [mul_comm]; exact this
    have hbEq : rb * G.edges.length + ib = b.val := by
      have := Nat.div_add_mod b.val G.edges.length; rw [mul_comm]; exact this
    have hga : (dupBalanced c G).edges[a.val] =
        (ra * G.n + G.edges[ia].1, ra * G.n + G.edges[ia].2) := by
      simp only [← haEq]
      exact dupBalanced_edges_getElem c G ra hra ia hia
    have hgb : (dupBalanced c G).edges[b.val] =
        (rb * G.n + G.edges[ib].1, rb * G.n + G.edges[ib].2) := by
      simp only [← hbEq]
      exact dupBalanced_edges_getElem c G rb hrb ib hib
    dsimp only at hEq
    rw [hga, hgb, Prod.mk.injEq] at hEq
    have hua := (hS.1 _ (List.getElem_mem hia)).1
    have hub := (hS.1 _ (List.getElem_mem hib)).1
    have hNpos : 0 < G.n := by omega
    have hReq : ra = rb := by
      have h1 : (ra * G.n + G.edges[ia].1) / G.n = ra := by
        rw [mul_comm ra G.n, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hua, add_zero]
      have h2 : (rb * G.n + G.edges[ib].1) / G.n = rb := by
        rw [mul_comm rb G.n, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hub, add_zero]
      rw [← h1, hEq.1, h2]
    have hEdgeEq : G.edges[ia] = G.edges[ib] := by
      apply Prod.ext
      · rw [hReq] at hEq; omega
      · rw [hReq] at hEq; omega
    have hIeq : ia = ib := by
      have hinj := (List.nodup_iff_injective_getElem.1 hS.2)
        (a₁ := ⟨ia, hia⟩) (a₂ := ⟨ib, hib⟩) hEdgeEq
      exact congrArg Fin.val hinj
    exact Fin.ext (by rw [← haEq, ← hbEq, hReq, hIeq])

/-- Lifting a matching (or maximal matching) of `G` across `c` disjoint copies in `dupBalanced c G`.
-/
theorem dupBalanced_lift_matching {c : ℕ} {G : BalancedBipGraph} (hS : G.Simple)
    {M : Finset G.Edge} (hM : G.toBipGraph.IsMatching M) :
    ∃ M' : Finset (dupBalanced c G).Edge,
      (dupBalanced c G).toBipGraph.IsMatching M' ∧ M'.card = c * M.card ∧
      (G.toBipGraph.IsMaximalMatching M → (dupBalanced c G).toBipGraph.IsMaximalMatching M') := by
  classical
  have hS' := dupBalanced_simple (c := c) hS
  let mkE : Fin c × G.Edge → (dupBalanced c G).Edge := fun p =>
    ⟨⟨p.1.val * G.edges.length + p.2.1.val, by
        rw [dupBalanced_edges_length]; have : p.1.val + 1 ≤ c := p.1.isLt
        nlinarith [p.2.1.isLt]⟩,
      hS'.1 _ (List.getElem_mem _)⟩
  have hmkE_get : ∀ p : Fin c × G.Edge,
      (dupBalanced c G).edges[(mkE p).1] =
        (p.1.val * G.n + G.edges[p.2.1].1, p.1.val * G.n + G.edges[p.2.1].2) := fun p => by
    rw [Fin.getElem_fin]; exact dupBalanced_edges_getElem c G p.1.val p.1.isLt p.2.1.val p.2.1.isLt
  have hmkE_inj : Function.Injective mkE := by
    intro p₁ p₂ h
    have hval : p₁.1.val * G.edges.length + p₁.2.1.val =
        p₂.1.val * G.edges.length + p₂.2.1.val :=
      congrArg (fun x : (dupBalanced c G).Edge => x.1.val) h
    have hLpos : 0 < G.edges.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.2.1.isLt
    have hr : p₁.1 = p₂.1 := Fin.ext (by
      have h1 : (p₁.1.val * G.edges.length + p₁.2.1.val) / G.edges.length = p₁.1.val := by
        rw [mul_comm p₁.1.val _, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p₁.2.1.isLt, add_zero]
      have h2 : (p₂.1.val * G.edges.length + p₂.2.1.val) / G.edges.length = p₂.1.val := by
        rw [mul_comm p₂.1.val _, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p₂.2.1.isLt, add_zero]
      rw [← h1, hval, h2])
    have he : p₁.2 = p₂.2 := Subtype.ext (Fin.ext (by rw [hr] at hval; omega))
    exact Prod.ext hr he
  let M' : Finset (dupBalanced c G).Edge :=
    ((Finset.univ : Finset (Fin c)) ×ˢ M).map ⟨mkE, hmkE_inj⟩
  have hM' : (dupBalanced c G).toBipGraph.IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ hu
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.1 h₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.1 h₂
      have huV : ((dupBalanced c G).edges[(mkE p₁).1]).1 =
          ((dupBalanced c G).edges[(mkE p₂).1]).1 := congrArg Fin.val hu
      rw [hmkE_get, hmkE_get] at huV; dsimp only at huV
      have hNpos : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.2.2.1
      have hr : p₁.1 = p₂.1 := Fin.ext (by
        have h1 : (p₁.1.val * G.n + G.edges[p₁.2.1].1) / G.n = p₁.1.val := by
          rw [mul_comm p₁.1.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt p₁.2.2.1, add_zero]
        have h2 : (p₂.1.val * G.n + G.edges[p₂.2.1].1) / G.n = p₂.1.val := by
          rw [mul_comm p₂.1.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt p₂.2.2.1, add_zero]
        rw [← h1, huV, h2])
      have he : p₁.2 = p₂.2 := hM.uEnd_inj p₁.2 (Finset.mem_product.1 hp₁).2
        p₂.2 (Finset.mem_product.1 hp₂).2
        (Fin.ext (by
          rw [hr] at huV; dsimp [BalancedBipGraph.toBipGraph]
          simp only [Fin.getElem_fin] at huV ⊢; omega))
      exact congrArg mkE (Prod.ext hr he)
    · intro d₁ h₁ d₂ h₂ hw
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.1 h₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.1 h₂
      have hwV : ((dupBalanced c G).edges[(mkE p₁).1]).2 =
          ((dupBalanced c G).edges[(mkE p₂).1]).2 := congrArg Fin.val hw
      rw [hmkE_get, hmkE_get] at hwV; dsimp only at hwV
      have hNpos : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.2.2.2
      have hr : p₁.1 = p₂.1 := Fin.ext (by
        have h1 : (p₁.1.val * G.n + G.edges[p₁.2.1].2) / G.n = p₁.1.val := by
          rw [mul_comm p₁.1.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt p₁.2.2.2, add_zero]
        have h2 : (p₂.1.val * G.n + G.edges[p₂.2.1].2) / G.n = p₂.1.val := by
          rw [mul_comm p₂.1.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt p₂.2.2.2, add_zero]
        rw [← h1, hwV, h2])
      have he : p₁.2 = p₂.2 := hM.wEnd_inj p₁.2 (Finset.mem_product.1 hp₁).2
        p₂.2 (Finset.mem_product.1 hp₂).2
        (Fin.ext (by
          rw [hr] at hwV; dsimp [BalancedBipGraph.toBipGraph]
          simp only [Fin.getElem_fin] at hwV ⊢; omega))
      exact congrArg mkE (Prod.ext hr he)
  refine ⟨M', hM', by simp [M', Finset.card_product], fun hMax => ?_⟩
  rw [BipartiteGraph.isMaximalMatching_iff]
  refine ⟨hM', fun d => ?_⟩
  have hL := dupBalanced_edges_length c G
  have hdlt : d.1.val < c * G.edges.length := by have := d.1.isLt; omega
  have hLpos : 0 < G.edges.length := by
    by_contra h0; push Not at h0
    have : G.edges.length = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at hdlt; omega
  let r : Fin c := ⟨d.1.val / G.edges.length, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let e : G.Edge := ⟨⟨d.1.val % G.edges.length, Nat.mod_lt _ hLpos⟩, hS.1 _ (List.getElem_mem _)⟩
  have hdEq : d = mkE (r, e) := Subtype.ext (Fin.ext (by
    change d.1.val = d.1.val / G.edges.length * G.edges.length + d.1.val % G.edges.length
    have := Nat.div_add_mod d.1.val G.edges.length; rw [mul_comm]; exact this.symm))
  rcases (BipartiteGraph.isMaximalMatching_iff.1 hMax).2 e with hu | hw
  · obtain ⟨f, hfM, hfu⟩ := BipartiteGraph.matchedU_iff.1 hu
    refine Or.inl (BipartiteGraph.matchedU_iff.2 ⟨mkE (r, f),
      Finset.mem_map.2 ⟨(r, f), Finset.mem_product.2 ⟨Finset.mem_univ r, hfM⟩, rfl⟩, ?_⟩)
    rw [hdEq]; apply Fin.ext
    change ((dupBalanced c G).edges[(mkE (r, f)).1]).1 = ((dupBalanced c G).edges[(mkE (r, e)).1]).1
    rw [hmkE_get, hmkE_get]; dsimp only
    have hVal := congrArg Fin.val hfu
    dsimp [BalancedBipGraph.toBipGraph] at hVal
    simp only [Fin.getElem_fin] at hVal ⊢; omega
  · obtain ⟨f, hfM, hfw⟩ := BipartiteGraph.matchedW_iff.1 hw
    refine Or.inr (BipartiteGraph.matchedW_iff.2 ⟨mkE (r, f),
      Finset.mem_map.2 ⟨(r, f), Finset.mem_product.2 ⟨Finset.mem_univ r, hfM⟩, rfl⟩, ?_⟩)
    rw [hdEq]; apply Fin.ext
    change ((dupBalanced c G).edges[(mkE (r, f)).1]).2 = ((dupBalanced c G).edges[(mkE (r, e)).1]).2
    rw [hmkE_get, hmkE_get]; dsimp only
    have hVal := congrArg Fin.val hfw
    dsimp [BalancedBipGraph.toBipGraph] at hVal
    simp only [Fin.getElem_fin] at hVal ⊢; omega

/-- Splitting a maximal matching of `dupBalanced c G` gives a lower bound
`c * G.minMaximalMatchingCard ≤ M'.card`. -/
theorem dupBalanced_maximalMatching_card_ge {c : ℕ} {G : BalancedBipGraph} (hS : G.Simple)
    {M' : Finset (dupBalanced c G).Edge} (hM' : (dupBalanced c G).toBipGraph.IsMaximalMatching M') :
    c * G.minMaximalMatchingCard ≤ M'.card := by
  classical
  have hS' := dupBalanced_simple (c := c) hS
  let mkE : Fin c × G.Edge → (dupBalanced c G).Edge := fun p =>
    ⟨⟨p.1.val * G.edges.length + p.2.1.val, by
        rw [dupBalanced_edges_length]; have : p.1.val + 1 ≤ c := p.1.isLt
        nlinarith [p.2.1.isLt]⟩,
      hS'.1 _ (List.getElem_mem _)⟩
  have hmkE_get : ∀ p : Fin c × G.Edge,
      (dupBalanced c G).edges[(mkE p).1] =
        (p.1.val * G.n + G.edges[p.2.1].1, p.1.val * G.n + G.edges[p.2.1].2) := fun p => by
    rw [Fin.getElem_fin]; exact dupBalanced_edges_getElem c G p.1.val p.1.isLt p.2.1.val p.2.1.isLt
  have hmkE_surj : ∀ d : (dupBalanced c G).Edge, ∃ p : Fin c × G.Edge, mkE p = d := by
    intro d
    have hL := dupBalanced_edges_length c G
    have hdlt : d.1.val < c * G.edges.length := by have := d.1.isLt; omega
    have hLpos : 0 < G.edges.length := by
      by_contra h0; push Not at h0
      have : G.edges.length = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hdlt; omega
    refine ⟨(⟨d.1.val / G.edges.length, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
      ⟨⟨d.1.val % G.edges.length, Nat.mod_lt _ hLpos⟩, hS.1 _ (List.getElem_mem _)⟩),
      Subtype.ext (Fin.ext ?_)⟩
    change d.1.val / G.edges.length * G.edges.length + d.1.val % G.edges.length = d.1.val
    have := Nat.div_add_mod d.1.val G.edges.length; rw [mul_comm]; exact this
  have hmkE_inj : Function.Injective mkE := by
    intro p₁ p₂ h
    have hval : p₁.1.val * G.edges.length + p₁.2.1.val =
        p₂.1.val * G.edges.length + p₂.2.1.val :=
      congrArg (fun x : (dupBalanced c G).Edge => x.1.val) h
    have hLpos : 0 < G.edges.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.2.1.isLt
    have hr : p₁.1 = p₂.1 := Fin.ext (by
      have h1 : (p₁.1.val * G.edges.length + p₁.2.1.val) / G.edges.length = p₁.1.val := by
        rw [mul_comm p₁.1.val _, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p₁.2.1.isLt, add_zero]
      have h2 : (p₂.1.val * G.edges.length + p₂.2.1.val) / G.edges.length = p₂.1.val := by
        rw [mul_comm p₂.1.val _, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p₂.2.1.isLt, add_zero]
      rw [← h1, hval, h2])
    exact Prod.ext hr (Subtype.ext (Fin.ext (by rw [hr] at hval; omega)))
  let slice : Fin c → Finset G.Edge := fun r => Finset.univ.filter fun e => mkE (r, e) ∈ M'
  have hSliceMax : ∀ r : Fin c, G.toBipGraph.IsMaximalMatching (slice r) := by
    intro r
    rw [BipartiteGraph.isMaximalMatching_iff]
    refine ⟨⟨?_, ?_⟩, fun e => ?_⟩
    · intro e₁ h₁ e₂ h₂ hu
      have hEq := hM'.isMatching.uEnd_inj (mkE (r, e₁)) (Finset.mem_filter.1 h₁).2
        (mkE (r, e₂)) (Finset.mem_filter.1 h₂).2 (by
          apply Fin.ext
          change ((dupBalanced c G).edges[(mkE (r, e₁)).1]).1 =
            ((dupBalanced c G).edges[(mkE (r, e₂)).1]).1
          rw [hmkE_get, hmkE_get]; dsimp only
          have hVal := congrArg Fin.val hu
          dsimp [BalancedBipGraph.toBipGraph] at hVal
          simp only [Fin.getElem_fin] at hVal ⊢; omega)
      exact congrArg Prod.snd (hmkE_inj hEq)
    · intro e₁ h₁ e₂ h₂ hw
      have hEq := hM'.isMatching.wEnd_inj (mkE (r, e₁)) (Finset.mem_filter.1 h₁).2
        (mkE (r, e₂)) (Finset.mem_filter.1 h₂).2 (by
          apply Fin.ext
          change ((dupBalanced c G).edges[(mkE (r, e₁)).1]).2 =
            ((dupBalanced c G).edges[(mkE (r, e₂)).1]).2
          rw [hmkE_get, hmkE_get]; dsimp only
          have hVal := congrArg Fin.val hw
          dsimp [BalancedBipGraph.toBipGraph] at hVal
          simp only [Fin.getElem_fin] at hVal ⊢; omega)
      exact congrArg Prod.snd (hmkE_inj hEq)
    · rcases (BipartiteGraph.isMaximalMatching_iff.1 hM').2 (mkE (r, e)) with hu | hw
      · obtain ⟨d, hdM', hdu⟩ := BipartiteGraph.matchedU_iff.1 hu
        obtain ⟨⟨r', f⟩, rfl⟩ := hmkE_surj d
        have huV : ((dupBalanced c G).edges[(mkE (r', f)).1]).1 =
            ((dupBalanced c G).edges[(mkE (r, e)).1]).1 := congrArg Fin.val hdu
        rw [hmkE_get, hmkE_get] at huV; dsimp only at huV
        have hNpos : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.1
        have hreq : r' = r := Fin.ext (by
          have h1 : (r'.val * G.n + G.edges[f.1].1) / G.n = r'.val := by
            rw [mul_comm r'.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt f.2.1, add_zero]
          have h2 : (r.val * G.n + G.edges[e.1].1) / G.n = r.val := by
            rw [mul_comm r.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt e.2.1, add_zero]
          rw [← h1, huV, h2])
        subst hreq
        exact Or.inl (BipartiteGraph.matchedU_iff.2 ⟨f,
          Finset.mem_filter.2 ⟨Finset.mem_univ f, hdM'⟩,
          Fin.ext (by
            dsimp [BalancedBipGraph.toBipGraph]; simp only [Fin.getElem_fin] at huV ⊢; omega)⟩)
      · obtain ⟨d, hdM', hdw⟩ := BipartiteGraph.matchedW_iff.1 hw
        obtain ⟨⟨r', f⟩, rfl⟩ := hmkE_surj d
        have hwV : ((dupBalanced c G).edges[(mkE (r', f)).1]).2 =
            ((dupBalanced c G).edges[(mkE (r, e)).1]).2 := congrArg Fin.val hdw
        rw [hmkE_get, hmkE_get] at hwV; dsimp only at hwV
        have hNpos : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.2
        have hreq : r' = r := Fin.ext (by
          have h1 : (r'.val * G.n + G.edges[f.1].2) / G.n = r'.val := by
            rw [mul_comm r'.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt f.2.2, add_zero]
          have h2 : (r.val * G.n + G.edges[e.1].2) / G.n = r.val := by
            rw [mul_comm r.val _, Nat.mul_add_div hNpos, Nat.div_eq_of_lt e.2.2, add_zero]
          rw [← h1, hwV, h2])
        subst hreq
        exact Or.inr (BipartiteGraph.matchedW_iff.2 ⟨f,
          Finset.mem_filter.2 ⟨Finset.mem_univ f, hdM'⟩,
          Fin.ext (by
            dsimp [BalancedBipGraph.toBipGraph]; simp only [Fin.getElem_fin] at hwV ⊢; omega)⟩)
  have hSum : ∑ r : Fin c, (slice r).card = M'.card := by
    have hEq : M' = (Finset.univ : Finset (Fin c)).biUnion fun r =>
        (slice r).map ⟨fun e => mkE (r, e), fun _ _ h => congrArg Prod.snd (hmkE_inj h)⟩ := by
      ext d; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        slice, Finset.mem_filter]
      constructor
      · intro hd; obtain ⟨⟨r, e⟩, rfl⟩ := hmkE_surj d; exact ⟨r, e, hd, rfl⟩
      · rintro ⟨r, e, hd, rfl⟩; exact hd
    have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c))
        (fun r => (slice r).map ⟨fun e => mkE (r, e),
          fun _ _ h => congrArg Prod.snd (hmkE_inj h)⟩) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro d h₁ h₂
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.1 h₁
      obtain ⟨e₂, _, hEq'⟩ := Finset.mem_map.1 h₂
      exact hne (congrArg Prod.fst (hmkE_inj hEq')).symm
    conv_rhs => rw [hEq]
    rw [Finset.card_biUnion hDisj]
    exact Finset.sum_congr rfl fun r _ => (Finset.card_map _).symm
  calc c * G.minMaximalMatchingCard
      = ∑ _r : Fin c, G.minMaximalMatchingCard := by simp
    _ ≤ ∑ r : Fin c, (slice r).card := Finset.sum_le_sum fun r _ =>
        G.minMaximalMatchingCard_le (hSliceMax r)
    _ = M'.card := hSum

/-! ### Polynomial-time maximum-matching size check via `Cslib.Complexity.Graph` -/

/-- Convert a `BalancedBipGraph` into a `Cslib.Complexity.Graph` with vertices `0 .. 2n - 1` and
edges `(u, n + w)`. -/
@[expose] def toCslibGraph (G : BalancedBipGraph) : Cslib.Complexity.Graph where
  vertices := List.range (2 * G.n)
  edges := G.edges.map fun e => (e.1, G.n + e.2)

theorem toCslibGraph_matching_le {G : BalancedBipGraph}
    {M : Finset G.Edge} (hM : G.toBipGraph.IsMatching M) :
    M.card ≤ (toCslibGraph G).maximumMatching.length := by
  classical
  let CG := toCslibGraph G
  have hmemV : ∀ x, x < 2 * G.n → x ∈ CG.vertices := fun x hx => List.mem_range.2 hx
  let S : CG.induced.Subgraph :=
    { verts := {v | ∃ e ∈ M,
        v.val = (G.toBipGraph.uEnd e).val ∨ v.val = G.n + (G.toBipGraph.wEnd e).val}
      Adj := fun a b => ∃ e ∈ M,
        (a.val = (G.toBipGraph.uEnd e).val ∧ b.val = G.n + (G.toBipGraph.wEnd e).val) ∨
        (b.val = (G.toBipGraph.uEnd e).val ∧ a.val = G.n + (G.toBipGraph.wEnd e).val)
      adj_sub := by
        rintro a b ⟨e, _, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
          refine ⟨fun h => by have := e.2.1; dsimp [BalancedBipGraph.toBipGraph] at *; omega,
            Or.inl ?_⟩
          simp only [CG, toCslibGraph, List.mem_map]
          exact ⟨G.edges[e.1], List.getElem_mem _, by rw [ha, hb]; rfl⟩
        · rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
          refine ⟨fun h => by have := e.2.1; dsimp [BalancedBipGraph.toBipGraph] at *; omega,
            Or.inr ?_⟩
          simp only [CG, toCslibGraph, List.mem_map]
          exact ⟨G.edges[e.1], List.getElem_mem _, by rw [ha, hb]; rfl⟩
      edge_vert := by
        rintro a b ⟨e, heM, ⟨ha, _⟩ | ⟨_, ha⟩⟩
        · exact ⟨e, heM, Or.inl ha⟩
        · exact ⟨e, heM, Or.inr ha⟩
      symm := ⟨by
        rintro a b ⟨e, heM, h | h⟩
        · exact ⟨e, heM, Or.inr h⟩
        · exact ⟨e, heM, Or.inl h⟩⟩ }
  have hSMatch : S.IsMatching := by
    rintro v ⟨e, heM, hv | hv⟩
    · refine ⟨⟨G.n + (G.toBipGraph.wEnd e).val, hmemV _ (by have := e.2.2; omega)⟩,
        ⟨e, heM, Or.inl ⟨hv, rfl⟩⟩, ?_⟩
      rintro w ⟨e', he'M, ⟨hv', hw'⟩ | ⟨hw', hv'⟩⟩
      · have heEq : e' = e := hM.uEnd_inj e' he'M e heM (Fin.ext (hv'.symm.trans hv))
        subst heEq; exact Subtype.ext hw'
      · have := e.2.1; omega
    · refine ⟨⟨(G.toBipGraph.uEnd e).val, hmemV _ (by have := e.2.1; omega)⟩,
        ⟨e, heM, Or.inr ⟨rfl, hv⟩⟩, ?_⟩
      rintro w ⟨e', he'M, ⟨hv', hw'⟩ | ⟨hw', hv'⟩⟩
      · have := e'.2.1; omega
      · have heEq : e' = e := hM.wEnd_inj e' he'M e heM (Fin.ext (by omega))
        subst heEq; exact Subtype.ext hw'
  let f : G.Edge → Sym2 {v // v ∈ CG.vertices} := fun e =>
    s(⟨(G.toBipGraph.uEnd e).val, hmemV _ (by have := e.2.1; omega)⟩,
      ⟨G.n + (G.toBipGraph.wEnd e).val, hmemV _ (by have := e.2.2; omega)⟩)
  have hfInj : Set.InjOn f (M : Set G.Edge) := by
    intro e₁ h₁ e₂ h₂ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩
    · exact hM.uEnd_inj e₁ h₁ e₂ h₂ (Fin.ext (congrArg Subtype.val hA))
    · have hAv := congrArg Subtype.val hA
      have h1 := e₁.2.1; dsimp [BalancedBipGraph.toBipGraph] at hAv
      simp only [Fin.getElem_fin] at hAv h1; omega
  have hEdgeEq : S.edgeSet = ((M.image f : Finset _) : Set _) := by
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨e, heM, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · exact ⟨e, heM, by
            rw [Sym2.eq_iff]; exact Or.inl ⟨Subtype.ext ha.symm, Subtype.ext hb.symm⟩⟩
        · exact ⟨e, heM, by
            rw [Sym2.eq_iff]; exact Or.inr ⟨Subtype.ext hb.symm, Subtype.ext ha.symm⟩⟩
      · rintro ⟨e, heM, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ⟨e, heM, Or.inl ⟨(congrArg Subtype.val hA).symm, (congrArg Subtype.val hB).symm⟩⟩
        · exact ⟨e, heM, Or.inr ⟨(congrArg Subtype.val hA).symm, (congrArg Subtype.val hB).symm⟩⟩
  have hNcard : S.edgeSet.ncard = M.card := by
    rw [hEdgeEq, Set.ncard_coe_finset, Finset.card_image_of_injOn hfInj]
  have hLe := Cslib.Complexity.Graph.maximumMatching_cardinality CG S hSMatch
  exact hNcard ▸ hLe

theorem exists_matching_of_toCslibGraph {G : BalancedBipGraph} (hS : G.Simple) :
    ∃ Mstar : Finset G.Edge, G.toBipGraph.IsMatching Mstar ∧
      Mstar.card = (toCslibGraph G).maximumMatching.length := by
  classical
  let CG := toCslibGraph G
  let S := CG.maximumMatchingSubgraph
  have hSmax := Cslib.Complexity.Graph.maximumMatchingSubgraph_isMaximumMatching CG
  have hSMatch : S.IsMatching := hSmax.1
  have hCardS : S.edgeSet.ncard = CG.maximumMatching.length :=
    (Cslib.Complexity.Graph.length_maximumMatching CG).symm
  have hEdgeMap : ∀ x ∈ S.edgeSet, ∃ e : G.Edge,
      x = s(⟨(G.toBipGraph.uEnd e).val, List.mem_range.2 (by have := e.2.1; omega)⟩,
            ⟨G.n + (G.toBipGraph.wEnd e).val, List.mem_range.2 (by have := e.2.2; omega)⟩) := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      have hadj : S.Adj a b := hx
      rw [Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff] at hadj
      rcases hadj with hmem | hmem
      · have hCG := (Cslib.Complexity.Graph.of_mem_maximumMatching hmem).1
        simp only [CG, toCslibGraph, List.mem_map] at hCG
        obtain ⟨⟨u, w⟩, huw, hEq⟩ := hCG
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 huw
        let e : G.Edge := ⟨⟨i, hi⟩, hS.1 _ (List.getElem_mem hi)⟩
        refine ⟨e, ?_⟩
        rw [Sym2.eq_iff]; left
        exact ⟨Subtype.ext (by
            have h1 := congrArg Prod.fst hEq; dsimp at h1
            change a.val = G.edges[i].1; rw [hget]; exact h1.symm),
          Subtype.ext (by
            have h2 := congrArg Prod.snd hEq; dsimp at h2
            change b.val = G.n + G.edges[i].2; rw [hget]; exact h2.symm)⟩
      · have hCG := (Cslib.Complexity.Graph.of_mem_maximumMatching hmem).1
        simp only [CG, toCslibGraph, List.mem_map] at hCG
        obtain ⟨⟨u, w⟩, huw, hEq⟩ := hCG
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 huw
        let e : G.Edge := ⟨⟨i, hi⟩, hS.1 _ (List.getElem_mem hi)⟩
        refine ⟨e, ?_⟩
        rw [Sym2.eq_iff]; right
        exact ⟨Subtype.ext (by
            have h2 := congrArg Prod.snd hEq; dsimp at h2
            change a.val = G.n + G.edges[i].2; rw [hget]; exact h2.symm),
          Subtype.ext (by
            have h1 := congrArg Prod.fst hEq; dsimp at h1
            change b.val = G.edges[i].1; rw [hget]; exact h1.symm)⟩
  have hFinS : S.edgeSet.Finite := Set.toFinite S.edgeSet
  let E_fin : Finset (Sym2 {v // v ∈ CG.vertices}) := hFinS.toFinset
  have hEfin_card : E_fin.card = CG.maximumMatching.length := by
    rw [← hCardS, ← Set.ncard_coe_finset]
    simp [E_fin]
  choose φ hφ using hEdgeMap
  let Mstar : Finset G.Edge :=
    E_fin.attach.image fun x => φ x.1 (hFinS.mem_toFinset.1 x.2)
  have hMstar_adj : ∀ e ∈ Mstar, S.Adj
      ⟨(G.toBipGraph.uEnd e).val, List.mem_range.2 (by have := e.2.1; omega)⟩
      ⟨G.n + (G.toBipGraph.wEnd e).val, List.mem_range.2 (by have := e.2.2; omega)⟩ := by
    intro e he
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 he
    have hxS : x ∈ S.edgeSet := hFinS.mem_toFinset.1 hx
    rw [hφ x hxS] at hxS
    exact hxS
  have hInj : Function.Injective
      (fun x : {x // x ∈ E_fin} => φ x.1 (hFinS.mem_toFinset.1 x.2)) := by
    rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ hEq
    have hx1 : x₁ ∈ S.edgeSet := hFinS.mem_toFinset.1 h₁
    have hx2 : x₂ ∈ S.edgeSet := hFinS.mem_toFinset.1 h₂
    dsimp only at hEq
    apply Subtype.ext; dsimp only
    rw [hφ x₁ hx1, hφ x₂ hx2, hEq]
  have hMstar_match : G.toBipGraph.IsMatching Mstar := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      have hadj1 := hMstar_adj e₁ h₁
      have hadj2 := hMstar_adj e₂ h₂
      have huV : (⟨(G.toBipGraph.uEnd e₁).val, List.mem_range.2 (by have := e₁.2.1; omega)⟩ :
          {v // v ∈ CG.vertices}) =
          ⟨(G.toBipGraph.uEnd e₂).val, List.mem_range.2 (by have := e₂.2.1; omega)⟩ :=
        Subtype.ext (congrArg Fin.val hu)
      rw [huV] at hadj1
      have hwSub := hSMatch.eq_of_adj_left hadj1 hadj2
      have hwV : (G.toBipGraph.wEnd e₁).val = (G.toBipGraph.wEnd e₂).val := by
        have := congrArg Subtype.val hwSub; dsimp only at this; omega
      have hPair : G.edges[e₁.1] = G.edges[e₂.1] :=
        Prod.ext (congrArg Fin.val hu) hwV
      exact Subtype.ext (List.nodup_iff_injective_getElem.1 hS.2 hPair)
    · intro e₁ h₁ e₂ h₂ hw
      have hadj1 := hMstar_adj e₁ h₁
      have hadj2 := hMstar_adj e₂ h₂
      have hwV : (⟨G.n + (G.toBipGraph.wEnd e₁).val, List.mem_range.2 (by have := e₁.2.2; omega)⟩ :
          {v // v ∈ CG.vertices}) =
          ⟨G.n + (G.toBipGraph.wEnd e₂).val, List.mem_range.2 (by have := e₂.2.2; omega)⟩ :=
        Subtype.ext (by dsimp only; rw [congrArg Fin.val hw])
      rw [hwV] at hadj1
      have huSub := hSMatch.eq_of_adj_right hadj1 hadj2
      have huV : (G.toBipGraph.uEnd e₁).val = (G.toBipGraph.uEnd e₂).val :=
        congrArg Subtype.val huSub
      have hPair : G.edges[e₁.1] = G.edges[e₂.1] :=
        Prod.ext huV (congrArg Fin.val hw)
      exact Subtype.ext (List.nodup_iff_injective_getElem.1 hS.2 hPair)
  refine ⟨Mstar, hMstar_match, ?_⟩
  rw [Finset.card_image_of_injective _ hInj, Finset.card_attach, hEfin_card]

theorem computableInPolyTime_toCslibGraph :
    ComputableInPolyTime toCslibGraph encBalancedBipGraph encGraph := by
  unfold toCslibGraph
  have hn : ComputableInPolyTime (fun G : BalancedBipGraph => G.n)
      encBalancedBipGraph encUnary :=
    computableInPolyTime_balancedBip_n ComputableInPolyTime.id'
  have hE : ComputableInPolyTime (fun G : BalancedBipGraph => G.edges)
      encBalancedBipGraph (encList (encPair encNat encNat)) :=
    computableInPolyTime_balancedBip_edges ComputableInPolyTime.id'
  have h2n : ComputableInPolyTime (fun G : BalancedBipGraph => 2 * G.n)
      encBalancedBipGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have hV : ComputableInPolyTime (fun G : BalancedBipGraph => List.range (2 * G.n))
      encBalancedBipGraph (encList encNat) := by
    have hR : ComputableInPolyTime (fun G : BalancedBipGraph => List.range (2 * G.n))
        encBalancedBipGraph (encList encUnary) :=
      ComputableInPolyTime.range.comp' h2n
    have hmap : ComputableInPolyTime
        (fun G : BalancedBipGraph => (List.range (2 * G.n)).map id)
        encBalancedBipGraph (encList encNat) :=
      ComputableInPolyTime.mapWithInput hR
        (ComputableInPolyTime.unary_to_binary.comp'
          (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
    simpa [List.map_id] using hmap
  have hEdges : ComputableInPolyTime
      (fun G : BalancedBipGraph => G.edges.map fun e => (e.1, G.n + e.2))
      encBalancedBipGraph (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.mapWithInput hE
    have hG : ComputableInPolyTime (fun p : BalancedBipGraph × (ℕ × ℕ) => p.1)
        (encPair encBalancedBipGraph (encPair encNat encNat)) encBalancedBipGraph :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have he : ComputableInPolyTime (fun p : BalancedBipGraph × (ℕ × ℕ) => p.2)
        (encPair encBalancedBipGraph (encPair encNat encNat)) (encPair encNat encNat) :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have hnB : ComputableInPolyTime (fun p : BalancedBipGraph × (ℕ × ℕ) => p.1.n)
        (encPair encBalancedBipGraph (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (hn.comp' hG)
    exact (ComputableInPolyTime.fst' he).prod
      (ComputableInPolyTime.binary_add' hnB (ComputableInPolyTime.snd' he))
  exact encGraph_mk_polyTime hV hEdges

end

end Papers.arxiv_2310_12269
