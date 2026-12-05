module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SublinearExpander
public import Papers.arxiv_2304_12303.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander Graphs and Dismantling-Resistance Price of Anarchy Bounds

Formalizes the expander-graph definitions and lemmas of Appendix A.3 (`main.tex:629-678`) of
Mason DiCicco, Henry Poskanzer, and Daniel Reichman, *Inoculation strategies for bounded degree
graphs* (`arXiv:2304.12303`).

## Main definitions

* `Papers.arxiv_2304_12303.IsAlphaExpander`: an `n`-node graph `G` is an `α`-expander if every
  subset `S` with `|S| ≤ n / 2` has at least `α |S|` external neighbors (`main.tex:633-635`),
  defined using `SimpleGraph.extNeighborhood` from
  `PaperLib.Combinatorics.SimpleGraph.SublinearExpander`.
* `Papers.arxiv_2304_12303.IsDismantlingResistant`: removing at most `δ n` inoculated vertices
  from `G` leaves a connected component of size at least `ε n` (`main.tex:640-642, 661-663`).

## Main results

* `isDismantlingResistant_of_isAlphaExpander`: **Lemma `lemma:dismanteling`** (`main.tex:639-653`)
  with explicit constants `δ = min (α / 4) (1 / 4)` and `ε = 1 / 8`.
* `isDismantlingResistant_of_subgraph_isAlphaExpander`: **Remark** (`main.tex:655-657`) extending
  dismantling resistance to graphs containing a linear-size `α`-expander induced subgraph.
* `inoculationPoA_le_of_isDismantlingResistant`: **Lemma `lemma:PoA expanders`**
  (`main.tex:660-678`), proving `PoA(G) ≤ max (1 / δ) (1 / ε ^ 2)` for all `C, L > 0`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset SimpleGraph

section Definitions

/-- **Definition** (`main.tex:633-635`): an `n`-node graph `G` is an `α`-expander if every vertex
subset `S` with `|S| ≤ n / 2` has at least `α |S|` neighbors in `V \ S`. Reuses
`SimpleGraph.extNeighborhood` from `PaperLib.Combinatorics.SimpleGraph.SublinearExpander`. -/
@[expose] def IsAlphaExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    α * (S.card : ℝ) ≤
      ((@SimpleGraph.extNeighborhood V _ _ G (Classical.decRel G.Adj) S).card : ℝ)

/-- Characterization of `IsAlphaExpander` for any `DecidableRel G.Adj` instance. -/
theorem isAlphaExpander_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsAlphaExpander G α ↔
      ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
        α * (S.card : ℝ) ≤ ((G.extNeighborhood S).card : ℝ) := by
  have heq : ∀ S : Finset V,
      @SimpleGraph.extNeighborhood V _ _ G (Classical.decRel G.Adj) S = G.extNeighborhood S := by
    intro S
    ext v
    simp only [SimpleGraph.mem_extNeighborhood_iff]
  simp only [IsAlphaExpander, heq]

/-- A graph `G` on `n` vertices is `(δ, ε)`-dismantling-resistant (`main.tex:640-642, 661-663`) if
every inoculation strategy `s` inoculating at most `δ n` nodes leaves a connected component in the
attack graph of size at least `ε n`. -/
@[expose] def IsDismantlingResistant {V : Type*} [Fintype V]
    (G : SimpleGraph V) (δ ε : ℝ) : Prop :=
  ∀ s : V → Bool, ((inoculatedSet s).card : ℝ) ≤ δ * (Fintype.card V : ℝ) →
    ∃ K ∈ attackComponents G s, ε * (Fintype.card V : ℝ) ≤ (K.supp.ncard : ℝ)

/-- Dismantling resistance is monotone under adding edges (`G ≤ H`). -/
theorem IsDismantlingResistant.mono_graph {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hGH : G ≤ H) {δ ε : ℝ} (hG : IsDismantlingResistant G δ ε) :
    IsDismantlingResistant H δ ε := by
  classical
  intro s hs
  obtain ⟨K, _, hK⟩ := hG s hs
  obtain ⟨u, hu⟩ := K.exists_rep
  let KH : (attackGraph H s).ConnectedComponent := (attackGraph H s).connectedComponentMk u
  have hsub : K.supp ⊆ KH.supp := by
    intro v hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    rw [← hu] at hv
    have hreach : (attackGraph G s).Reachable v u := SimpleGraph.ConnectedComponent.eq.mp hv
    obtain ⟨w⟩ := hreach
    have hle : attackGraph G s ≤ attackGraph H s := fun a b hab ↦ by
      rw [attackGraph_adj] at hab ⊢
      exact hGH hab
    exact SimpleGraph.ConnectedComponent.eq.mpr ⟨w.map (SimpleGraph.Hom.ofLE hle)⟩
  have hcard : K.supp.ncard ≤ KH.supp.ncard := Set.ncard_le_ncard hsub
  exact ⟨KH, mem_attackComponents H s KH, hK.trans (by exact_mod_cast hcard)⟩

end Definitions

section SubsetGrouping

/-- Greedy subset-sum grouping helper: if `s` has nonnegative weights strictly below `B` summing to
at least `T ≥ 0`, then some subset `t ⊆ s` has total weight in `[T, T + B)`. -/
theorem exists_subset_sum_between {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {T B : ℝ} (hT : 0 ≤ T) (hB : 0 < B) (hbound : ∀ i ∈ s, 0 ≤ w i ∧ w i < B)
    (hsum : T ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, T ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i < T + B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · simpa using hsum
    · simp; linarith
  | @insert a s' ha ih =>
    by_cases hle : T ≤ ∑ i ∈ s', w i
    · obtain ⟨t, hts, h1, h2⟩ := ih (fun i hi ↦ hbound i (Finset.mem_insert_of_mem hi)) hle
      exact ⟨t, hts.trans (Finset.subset_insert a s'), h1, h2⟩
    · refine ⟨insert a s', Finset.Subset.refl _, hsum, ?_⟩
      rw [Finset.sum_insert ha]
      have haB := (hbound a (Finset.mem_insert_self a s')).2
      linarith

end SubsetGrouping

section ExpanderDismantling

/-- **Lemma `lemma:dismanteling`** (`main.tex:639-653`): every `α`-expander (`α > 0`) on a nonempty
finite vertex set is `(min (α / 4) (1 / 4), 1 / 8)`-dismantling-resistant. -/
theorem isDismantlingResistant_of_isAlphaExpander {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {α : ℝ} (hα : 0 < α) (hG : IsAlphaExpander G α) :
    IsDismantlingResistant G (min (α / 4) (1 / 4)) (1 / 8) := by
  classical
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [isAlphaExpander_iff] at hG
  set n := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro s hs
  by_contra hno
  push Not at hno
  have hsum_nat : ∑ K ∈ attackComponents G s, K.supp.ncard = n - (inoculatedSet s).card :=
    sum_attackComponents_ncard G s
  have hI_le : ((inoculatedSet s).card : ℝ) ≤ (n : ℝ) / 4 := by
    have hmin : min (α / 4) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hmin hn_pos.le
    linarith
  have hI_le_n : (inoculatedSet s).card ≤ n := Finset.card_le_univ _
  have hsum_ge : (3 / 8 : ℝ) * (n : ℝ) ≤ ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) := by
    have hsum_r : ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) =
        (n : ℝ) - ((inoculatedSet s).card : ℝ) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub hI_le_n]
    linarith
  obtain ⟨T, hTsub, hTlo, hThi⟩ := exists_subset_sum_between (attackComponents G s)
    (fun K ↦ (K.supp.ncard : ℝ)) (T := (3 / 8 : ℝ) * (n : ℝ)) (B := (1 / 8 : ℝ) * (n : ℝ))
    (by positivity) (by positivity)
    (fun K hK ↦ ⟨Nat.cast_nonneg _, hno K hK⟩) hsum_ge
  let compFinset : (attackGraph G s).ConnectedComponent → Finset V := fun K ↦
    Finset.univ.filter fun v ↦ ∃ hv : s v = false, ⟨v, hv⟩ ∈ K.supp
  have hcomp_card : ∀ K : (attackGraph G s).ConnectedComponent,
      (compFinset K).card = K.supp.ncard := by
    intro K
    have h1 : K.supp.ncard =
        (Finset.univ.filter fun v : {x : V // s x = false} ↦ v ∈ K.supp).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [h1]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2.choose⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.choose_spec⟩
    · intro v₁ _ v₂ _ hEq
      exact congrArg Subtype.val hEq
    · intro v hv
      exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (T : Set (attackGraph G s).ConnectedComponent) compFinset := by
    intro K₁ _ K₂ _ hne
    change Disjoint (compFinset K₁) (compFinset K₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hv, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  let S : Finset V := T.biUnion compFinset
  have hS_card : (S.card : ℝ) = ∑ K ∈ T, (K.supp.ncard : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [hcomp_card K]
  have hS_half : 2 * S.card ≤ n := by
    have hSr : (S.card : ℝ) < (n : ℝ) / 2 := by rw [hS_card]; linarith
    have h2r : (2 * S.card : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2r.le
  have hnbhd_sub : G.extNeighborhood S ⊆ inoculatedSet s := by
    intro w hw
    rw [SimpleGraph.mem_extNeighborhood_iff] at hw
    obtain ⟨hwS, u, huS, huw⟩ := hw
    rw [mem_inoculatedSet]
    by_contra hsf
    have hwf : s w = false := Bool.eq_false_iff.mpr hsf
    obtain ⟨K, hKT, huK⟩ := Finset.mem_biUnion.mp huS
    obtain ⟨huf, huK_supp⟩ := (Finset.mem_filter.mp huK).2
    have hadj : (attackGraph G s).Adj ⟨u, huf⟩ ⟨w, hwf⟩ := (attackGraph_adj G s _ _).mpr huw
    have hwK_supp : ⟨w, hwf⟩ ∈ K.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huK_supp ⊢
      rw [← huK_supp, SimpleGraph.ConnectedComponent.eq]
      exact (SimpleGraph.Adj.reachable hadj).symm
    exact hwS (Finset.mem_biUnion.mpr
      ⟨K, hKT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf, hwK_supp⟩⟩)
  have hexp := hG S hS_half
  have hnbhd_le : ((G.extNeighborhood S).card : ℝ) ≤ ((inoculatedSet s).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hnbhd_sub
  have hI_le_alpha : ((inoculatedSet s).card : ℝ) ≤ (α / 4) * (n : ℝ) := by
    have hmin : min (α / 4) (1 / 4) ≤ α / 4 := min_le_left _ _
    exact hs.trans (mul_le_mul_of_nonneg_right hmin hn_pos.le)
  have hlo_alpha : (3 / 8 : ℝ) * α * (n : ℝ) ≤ α * (S.card : ℝ) := by
    rw [hS_card]
    have := mul_le_mul_of_nonneg_left hTlo hα.le
    linarith
  nlinarith

/-- **Remark** (`main.tex:655-657`): if `G` contains an induced subgraph on a subset `U` of size
at least `c * n` (`c > 0`) that is an `α`-expander (`α > 0`), then `G` is
`(c * min (α / 4) (1 / 4), c / 8)`-dismantling-resistant. -/
theorem isDismantlingResistant_of_subgraph_isAlphaExpander {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {U : Finset V} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hUcard : c * (Fintype.card V : ℝ) ≤ (U.card : ℝ))
    (hUexp : IsAlphaExpander (G.induce (U : Set V)) α) :
    IsDismantlingResistant G (c * min (α / 4) (1 / 4)) (c / 8) := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hUpos : 0 < U.card := by
    have : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (mul_pos hc hn_pos) hUcard
    exact_mod_cast this
  have : Nonempty {v : V // v ∈ U} := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hUpos
    exact ⟨⟨u, hu⟩⟩
  have hUdr := isDismantlingResistant_of_isAlphaExpander hα hUexp
  intro s hs
  let sU : {v : V // v ∈ U} → Bool := fun u ↦ s u.1
  have hsU_card : (inoculatedSet sU).card ≤ (inoculatedSet s).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
    intro u hu
    simp only [Finset.mem_coe, mem_inoculatedSet] at hu ⊢
    exact hu
  have hcardU_set : Fintype.card (U : Set V) = U.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hsU_le : ((inoculatedSet sU).card : ℝ) ≤
      min (α / 4) (1 / 4) * (Fintype.card (U : Set V) : ℝ) := by
    rw [hcardU_set]
    have hmin_nn : 0 ≤ min (α / 4) (1 / 4) := le_min (by positivity) (by norm_num)
    calc ((inoculatedSet sU).card : ℝ)
        ≤ ((inoculatedSet s).card : ℝ) := by exact_mod_cast hsU_card
      _ ≤ (c * min (α / 4) (1 / 4)) * (Fintype.card V : ℝ) := hs
      _ = min (α / 4) (1 / 4) * (c * (Fintype.card V : ℝ)) := by ring
      _ ≤ min (α / 4) (1 / 4) * (U.card : ℝ) := mul_le_mul_of_nonneg_left hUcard hmin_nn
  obtain ⟨KU, _, hKU⟩ := hUdr sU hsU_le
  rw [hcardU_set] at hKU
  obtain ⟨u₀, hu₀⟩ := KU.exists_rep
  let KG : (attackGraph G s).ConnectedComponent :=
    (attackGraph G s).connectedComponentMk ⟨u₀.1.1, u₀.2⟩
  have hcard_le : KU.supp.ncard ≤ KG.supp.ncard := by
    let S₁ : Finset {x : {v : V // v ∈ U} // sU x = false} := Finset.univ.filter fun v ↦ v ∈ KU.supp
    let S₂ : Finset {x : V // s x = false} := Finset.univ.filter fun v ↦ v ∈ KG.supp
    have h1 : KU.supp.ncard = S₁.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₁]
    have h2 : KG.supp.ncard = S₂.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₂]
    rw [h1, h2]
    refine Finset.card_le_card_of_injOn (fun v ↦ ⟨v.1.1, v.2⟩) ?_ ?_
    · intro v hv
      have hv_mem : v ∈ KU.supp := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hu₀' : (attackGraph (G.induce (U : Set V)) sU).connectedComponentMk u₀ = KU := hu₀
      have hreach : (attackGraph (G.induce (U : Set V)) sU).Reachable v u₀ := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu₀',
          SimpleGraph.ConnectedComponent.eq] at hv_mem
        exact hv_mem
      obtain ⟨w⟩ := hreach
      simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.ConnectedComponent.mem_supp_iff, KG, SimpleGraph.ConnectedComponent.eq]
      let f : attackGraph (G.induce (U : Set V)) sU →g attackGraph G s :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_rel' := fun hab ↦ (attackGraph_adj G s _ _).mpr ((attackGraph_adj _ sU _ _).mp hab) }
      exact ⟨w.map f⟩
    · intro v₁ _ v₂ _ hEq
      have hv : v₁.1.1 = v₂.1.1 := congrArg (fun x : {y : V // s y = false} ↦ x.1) hEq
      exact Subtype.ext (Subtype.ext hv)
  refine ⟨KG, mem_attackComponents G s KG, ?_⟩
  calc (c / 8) * (Fintype.card V : ℝ)
      = (1 / 8 : ℝ) * (c * (Fintype.card V : ℝ)) := by ring
    _ ≤ (1 / 8 : ℝ) * (U.card : ℝ) := by linarith
    _ ≤ (KU.supp.ncard : ℝ) := hKU
    _ ≤ (KG.supp.ncard : ℝ) := by exact_mod_cast hcard_le

/-- **Lemma `lemma:PoA expanders`** (`main.tex:660-678`): if `G` is `(δ, ε)`-dismantling-resistant
with `δ, ε > 0`, then `PoA(G) ≤ max (1 / δ) (1 / ε ^ 2)` for every `C, L > 0`. -/
theorem inoculationPoA_le_of_isDismantlingResistant {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hG : IsDismantlingResistant G δ ε) {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    inoculationPoA G C L ≤ max (1 / δ) (1 / ε ^ 2) := by
  classical
  set n := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨s, hs_opt, _⟩ := exists_pure_socialCost_eq_optCost (inoculationGame G C L)
  have hpoa := inoculationPoA_le_min_mul_card_div_optCost G hC hL
  rw [← hn_def, ← hs_opt] at hpoa
  have hopt_pos : 0 < (inoculationGame G C L).socialCost s := by
    rw [hs_opt]; exact optCost_inoculationGame_pos G hC hL
  by_cases hI : ((inoculatedSet s).card : ℝ) ≤ δ * (n : ℝ)
  · obtain ⟨K₀, hK₀, hK₀_size⟩ := hG s hI
    have hcost_ge : L * ε ^ 2 * (n : ℝ) ≤ (inoculationGame G C L).socialCost s := by
      rw [socialCost_pure_eq, ← hn_def]
      have hterm1 : 0 ≤ C * ((inoculatedSet s).card : ℝ) := by positivity
      have hsingle : (K₀.supp.ncard : ℝ) ^ 2 ≤
          ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun K : (attackGraph G s).ConnectedComponent ↦
          (K.supp.ncard : ℝ) ^ 2) (fun K _ ↦ sq_nonneg _) hK₀
      have hsq_ge : (ε * (n : ℝ)) ^ 2 ≤ (K₀.supp.ncard : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hε.le hn_pos.le]
      have hterm2 : L * ε ^ 2 * (n : ℝ) ≤
          (L / (n : ℝ)) * ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) ^ 2 := by
        have h1 : L * ε ^ 2 * (n : ℝ) = (L / (n : ℝ)) * (ε * (n : ℝ)) ^ 2 := by field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hsq_ge.trans hsingle) (by positivity)
      linarith
    have hbound : min C L * (n : ℝ) / (inoculationGame G C L).socialCost s ≤ 1 / ε ^ 2 := by
      calc min C L * (n : ℝ) / (inoculationGame G C L).socialCost s
          ≤ L * (n : ℝ) / (inoculationGame G C L).socialCost s := by
            gcongr; exact min_le_right _ _
        _ ≤ L * (n : ℝ) / (L * ε ^ 2 * (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hcost_ge
        _ = 1 / ε ^ 2 := by field_simp
    exact hpoa.trans (hbound.trans (le_max_right _ _))
  · push Not at hI
    have hcost_ge : C * δ * (n : ℝ) ≤ (inoculationGame G C L).socialCost s := by
      rw [socialCost_pure_eq, ← hn_def]
      have hterm2 : 0 ≤ (L / (n : ℝ)) * ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm1 : C * δ * (n : ℝ) ≤ C * ((inoculatedSet s).card : ℝ) := by nlinarith
      linarith
    have hbound : min C L * (n : ℝ) / (inoculationGame G C L).socialCost s ≤ 1 / δ := by
      calc min C L * (n : ℝ) / (inoculationGame G C L).socialCost s
          ≤ C * (n : ℝ) / (inoculationGame G C L).socialCost s := by
            gcongr; exact min_le_left _ _
        _ ≤ C * (n : ℝ) / (C * δ * (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hcost_ge
        _ = 1 / δ := by field_simp
    exact hpoa.trans (hbound.trans (le_max_left _ _))

end ExpanderDismantling

end Papers.arxiv_2304_12303
