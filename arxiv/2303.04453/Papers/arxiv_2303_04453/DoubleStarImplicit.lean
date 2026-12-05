module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.HIndex

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_04453.PartialCovering

/-!
# Unbalanced $2K_{1,t}$-Free Bipartite Graphs and Double-Star Partition Implicit Representations

This module formalizes the first part of Subsection 4.1 (*$F_{t,p}$-free bipartite graphs*) of
Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph
parameters, implicit representations and factorial properties* (`arXiv:2303.04453`), proving
the bounded degree / bi-codegree theorem for unbalanced $2K_{1,t}$-free bipartite graphs and
deriving implicit representations for `unbalancedDoubleStarFreeClass t`, classes of bounded
double-star partition number, and classes of bounded $h$-index.

All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
including `cor_hIndex_implicit` via `bounded_doubleStarPartition_of_bounded_hIndex` and
`SimpleGraph.exists_doubleStarPartition_of_avoidsMinimalDoubleStarClasses`.

## Main definitions

- `Papers.arxiv_2303_04453.doubleStarBiCodegreeBound`: explicit bi-codegree upper bound
  $(t - 1)(t^2 - 4t + 5)$.
- `Papers.arxiv_2303_04453.unbalancedDoubleStarFreeClass`: class of finite bipartite graphs
  excluding unbalanced induced copies of $2K_{1,t}$.

## Main results

- `Papers.arxiv_2303_04453.doubleStarBiCodegreeBound_coe_int`,
  `Papers.arxiv_2303_04453.lem_double_star_deg_or_biCodegree`: bounded degree or bi-codegree in
  unbalanced $2K_{1,t}$-free bipartite graphs (`main.tex` lines 745–769).
- `Papers.arxiv_2303_04453.cor_two_stars`,
  `Papers.arxiv_2303_04453.cor_two_stars_all_bipartitions`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_hasDoubleStarPartitionLE`,
  `Papers.arxiv_2303_04453.cor_dspn_implicit`,
  `Papers.arxiv_2303_04453.cor_hIndex_implicit`,
  `Papers.arxiv_2303_04453.hasBoundedHIndex_witness`,
  `Papers.arxiv_2303_04453.cor_hIndex_implicit_witness`: Corollary `\label{cor:2stars}`,
  double-star-partition / $h$-index implicit representations (`main.tex` lines 776–784), and
  unconditional witnesses for `HasBoundedHIndex`.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

section DoubleStarImplicit

/-- The bi-codegree upper bound $(t - 1)(t^2 - 4t + 5) = (t - 1)((t - 2)^2 + 1)$ of Section 4.1,
written on `ℕ` without subtraction underflow at $t = 2$. -/
def doubleStarBiCodegreeBound (t : ℕ) : ℕ := (t - 1) * (t ^ 2 + 5 - 4 * t)

theorem doubleStarBiCodegreeBound_def (t : ℕ) :
    doubleStarBiCodegreeBound t = (t - 1) * (t ^ 2 + 5 - 4 * t) := by rfl

/-- Over `ℤ`, `doubleStarBiCodegreeBound t` equals $(t - 1)(t^2 - 4t + 5)$ for all `t ≥ 1`. -/
theorem doubleStarBiCodegreeBound_coe_int {t : ℕ} (ht : 1 ≤ t) :
    ((doubleStarBiCodegreeBound t : ℕ) : ℤ) =
      ((t : ℤ) - 1) * ((t : ℤ) ^ 2 - 4 * (t : ℤ) + 5) := by
  rw [doubleStarBiCodegreeBound_def]
  have hle : 4 * t ≤ t ^ 2 + 5 := by
    rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
    · omega
    · have : (t - 2) * (t - 2) ≥ 0 := Nat.zero_le _
      nlinarith
  push_cast [Nat.cast_sub ht, Nat.cast_sub hle]
  ring

private lemma deg_le_doubleStarBiCodegreeBound (t : ℕ) :
    t - 1 ≤ doubleStarBiCodegreeBound t := by
  rw [doubleStarBiCodegreeBound_def]
  rcases (by omega : t ≤ 1 ∨ 2 ≤ t) with ht1 | ht2
  · have : t - 1 = 0 := by omega
    simp [this]
  · have h4 : 4 * t + 1 ≤ t ^ 2 + 5 := by nlinarith
    have h1 : 1 ≤ t ^ 2 + 5 - 4 * t := by omega
    exact Nat.le_mul_of_pos_right (t - 1) h1

private lemma subsingleton_top_of_nLambda_zero {A B : Type*} {G : BipartiteGraph A B}
    (h : G.IsInducedSubgraphFree (BipartiteGraph.nLambda 2 0)) : Subsingleton A :=
  ⟨fun a₁ a₂ ↦ by_contra fun hne ↦ by
    have hinj : Function.Injective (fun p : Fin 2 × Unit ↦ if p.1 = 0 then a₁ else a₂) := by
      rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    exact (BipartiteGraph.isInducedSubgraphFree_iff _ _).mp h |>.false
      ⟨⟨_, hinj⟩, ⟨fun q : Fin 2 × Fin 0 ↦ q.2.elim0, fun q ↦ q.2.elim0⟩, fun {p q} ↦ q.2.elim0⟩⟩

private lemma subsingleton_bot_of_nUpsilon_zero {A B : Type*} {G : BipartiteGraph A B}
    (h : G.IsInducedSubgraphFree (BipartiteGraph.nUpsilon 2 0)) : Subsingleton B :=
  ⟨fun b₁ b₂ ↦ by_contra fun hne ↦ by
    have hinj : Function.Injective (fun q : Fin 2 × Unit ↦ if q.1 = 0 then b₁ else b₂) := by
      rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    exact (BipartiteGraph.isInducedSubgraphFree_iff _ _).mp h |>.false
      ⟨⟨fun p : Fin 2 × Fin 0 ↦ p.2.elim0, fun p ↦ p.2.elim0⟩, ⟨_, hinj⟩, fun {p q} ↦ p.2.elim0⟩⟩

private lemma exists_antitone_emb_of_le_ncard {α : Type*} [Finite α] {Z : Set α} {m : ℕ}
    (hm : m ≤ Z.ncard) (key : α → ℕ) :
    ∃ z : Fin m ↪ α, (∀ i, z i ∈ Z) ∧ Antitone (fun i ↦ key (z i)) := by
  let e₀ : Fin Z.ncard ≃ Z :=
    (finCongr (Nat.card_coe_set_eq Z).symm).trans (Finite.equivFin Z).symm
  let kFun : Fin Z.ncard → ℕ := fun i ↦ key (e₀ i).1
  let sorted : Fin Z.ncard ≃ Z := (Fin.revPerm.trans (Tuple.sort kFun)).trans e₀
  have hant : Antitone (fun i : Fin Z.ncard ↦ key (sorted i).1) :=
    fun _ _ hij ↦ Tuple.monotone_sort kFun (Fin.rev_le_rev.mpr hij)
  let emb : Fin m ↪ α :=
    ((Fin.castLEEmb hm).trans sorted.toEmbedding).trans (Function.Embedding.subtype (· ∈ Z))
  exact ⟨emb, fun i ↦ (sorted (Fin.castLE hm i)).2,
    fun i j hij ↦ hant (Fin.le_def.mpr hij)⟩

/-- **Section 4.1 Lemma (`main.tex` lines 745–769)**: Every finite nonempty bipartite graph
`G = (A, B, E)` excluding an unbalanced induced copy of $2K_{1,t}$
(`G.IsUnbalancedDoubleStarFree t`) contains a vertex `v : A ⊕ B` of degree at most `t - 1` or
bi-codegree at most `doubleStarBiCodegreeBound t = (t - 1)(t^2 + 5 - 4t)`. -/
theorem lem_double_star_deg_or_biCodegree {A B : Type*} [Finite A] [Finite B]
    [Nonempty (A ⊕ B)] (t : ℕ) (G : BipartiteGraph A B)
    (hfree : G.IsUnbalancedDoubleStarFree t) :
    ∃ v : A ⊕ B,
      (match v with
        | .inl a => (G.topNeighborSet a).ncard
        | .inr b => (G.botNeighborSet b).ncard) ≤ t - 1 ∨
      biCodegree G v ≤ doubleStarBiCodegreeBound t := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  by_cases hA_emp : IsEmpty A
  · rcases ‹Nonempty (A ⊕ B)› with ⟨a | b⟩
    · exact isEmptyElim a
    · refine ⟨.inr b, Or.inl ?_⟩
      have hemp : G.botNeighborSet b = ∅ := Set.eq_empty_of_isEmpty _
      simp [hemp]
  · obtain ⟨a₀⟩ : Nonempty A := not_isEmpty_iff.mp hA_emp
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
    · obtain ⟨hL, hU⟩ := BipartiteGraph.isUnbalancedDoubleStarFree_iff.mp hfree
      have : Subsingleton A := subsingleton_top_of_nLambda_zero hL
      have : Subsingleton B := subsingleton_bot_of_nUpsilon_zero hU
      by_cases hB_emp : IsEmpty B
      · refine ⟨.inl a₀, Or.inl ?_⟩
        have hemp : G.topNeighborSet a₀ = ∅ := Set.eq_empty_of_isEmpty _
        simp [hemp]
      · obtain ⟨b₀⟩ : Nonempty B := not_isEmpty_iff.mp hB_emp
        by_cases hadj : G.Adj a₀ b₀
        · refine ⟨.inl a₀, Or.inr ?_⟩
          have hc : (G.topNeighborSet a₀)ᶜ = ∅ := by
            ext b; simp [Subsingleton.elim b b₀, hadj]
          rw [biCodegree_inl, topBiCodegree_eq_ncard_compl, hc]
          simp
        · refine ⟨.inl a₀, Or.inl ?_⟩
          have hn : G.topNeighborSet a₀ = ∅ := by
            ext b; simp [Subsingleton.elim b b₀, hadj]
          simp [hn]
    · obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset A)
        (fun a ↦ (G.topNeighborSet a).ncard) ⟨a₀, Finset.mem_univ a₀⟩
      let Y : Set B := G.topNeighborSet x
      let Z : Set B := Yᶜ
      by_cases hZ0 : Z.ncard = 0
      · refine ⟨.inl x, Or.inr ?_⟩
        rw [biCodegree_inl, topBiCodegree_eq_ncard_compl]
        change Z.ncard ≤ doubleStarBiCodegreeBound 1
        rw [hZ0]; exact Nat.zero_le _
      · obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero hZ0
        refine ⟨.inr z, Or.inl ?_⟩
        have hemp : G.botNeighborSet z = ∅ := by
          ext w; simp only [BipartiteGraph.mem_botNeighborSet, Set.mem_empty_iff_false, iff_false]
          intro hwz
          obtain ⟨hL, _⟩ := BipartiteGraph.isUnbalancedDoubleStarFree_iff.mp hfree
          have hcmp := (BipartiteGraph.isInducedSubgraphFree_nLambda_two_iff le_rfl).mp hL x w
          change (Y \ G.topNeighborSet w).ncard < 1 ∨
            (G.topNeighborSet w \ Y).ncard < 1 at hcmp
          have h1 : 0 < (G.topNeighborSet w \ Y).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hwz, hz⟩
          have h0 : (Y \ G.topNeighborSet w).ncard = 0 := by omega
          have hsub : Y ⊆ G.topNeighborSet w :=
            Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (s := Y \ G.topNeighborSet w)).mp h0)
          have hssub : Y ⊂ G.topNeighborSet w := ⟨hsub, fun h2 ↦ hz (h2 hwz)⟩
          have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
          have hle := hx_max w (Finset.mem_univ w)
          dsimp only [Y] at hlt; omega
        simp [hemp]
    · obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset A)
        (fun a ↦ (G.topNeighborSet a).ncard) ⟨a₀, Finset.mem_univ a₀⟩
      let Y : Set B := G.topNeighborSet x
      let Z : Set B := Yᶜ
      by_cases hY : Y.ncard ≤ t - 1
      · exact ⟨.inl x, Or.inl hY⟩
      by_cases hZ : Z.ncard ≤ doubleStarBiCodegreeBound t
      · refine ⟨.inl x, Or.inr ?_⟩
        rw [biCodegree_inl, topBiCodegree_eq_ncard_compl]
        exact hZ
      push Not at hY hZ
      obtain ⟨hL, hU⟩ := BipartiteGraph.isUnbalancedDoubleStarFree_iff.mp hfree
      have hL_iff := (BipartiteGraph.isInducedSubgraphFree_nLambda_two_iff (by omega)).mp hL
      have hU_iff := (BipartiteGraph.isInducedSubgraphFree_nUpsilon_two_iff (by omega)).mp hU
      have hw_Z_le : ∀ w : A, (G.topNeighborSet w ∩ Z).ncard ≤ t - 1 := fun w ↦ by
        by_contra! hgt
        have heq_sd : G.topNeighborSet w ∩ Z = G.topNeighborSet w \ G.topNeighborSet x := rfl
        rw [heq_sd] at hgt
        have hlt : (Y \ G.topNeighborSet w).ncard < t :=
          (hL_iff x w).resolve_right (by omega)
        have hcard1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y (G.topNeighborSet w)
        have hcard2 := Set.inter_comm Y (G.topNeighborSet w) ▸
          Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.topNeighborSet w) Y
        have hmax_w : (G.topNeighborSet w).ncard ≤ Y.ncard := hx_max w (Finset.mem_univ w)
        dsimp only [Y] at hlt hcard1 hcard2 hmax_w
        omega
      let m := t - 1
      have hm_le_Z : m ≤ Z.ncard := by
        have := deg_le_doubleStarBiCodegreeBound t; omega
      obtain ⟨z, hz_mem, hz_ant⟩ := exists_antitone_emb_of_le_ncard hm_le_Z
        (fun b : B ↦ (G.botNeighborSet b).ncard)
      let last : Fin m := ⟨m - 1, by omega⟩
      let W_last : Set A := G.botNeighborSet (z last)
      have hdiff_le : ∀ i : Fin (t - 2),
          (W_last \ G.botNeighborSet (z ⟨i.1, by omega⟩)).ncard ≤ t - 1 := fun i ↦ by
        let i' : Fin m := ⟨i.1, by omega⟩
        have hdeg_le : W_last.ncard ≤ (G.botNeighborSet (z i')).ncard :=
          hz_ant (Fin.mk_le_mk.mpr (by omega))
        have hcard1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard W_last (G.botNeighborSet (z i'))
        have hcard2 := Set.inter_comm W_last (G.botNeighborSet (z i')) ▸
          Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.botNeighborSet (z i')) W_last
        have hU_case := hU_iff (z last) (z i')
        dsimp only [W_last, i'] at hdeg_le hcard1 hcard2 hU_case ⊢
        rcases hU_case with h1 | h2 <;> omega
      let I : Set A := {w ∈ W_last | ∀ i : Fin m, w ∈ G.botNeighborSet (z i)}
      let D : Set A := W_last \ I
      have hD_sub : D ⊆ ⋃ i : Fin (t - 2), (W_last \ G.botNeighborSet (z ⟨i.1, by omega⟩)) := by
        rintro w ⟨hw_last, hw_notI⟩
        have hnot_all : ¬ ∀ i : Fin m, w ∈ G.botNeighborSet (z i) := fun h ↦ hw_notI ⟨hw_last, h⟩
        push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        have hi_ne : i ≠ last := fun heq ↦ hi (heq ▸ hw_last)
        have hi_lt : i.1 < t - 2 := by
          have := i.2; have : i.1 ≠ m - 1 := fun h ↦ hi_ne (Fin.ext h); omega
        exact Set.mem_iUnion.mpr ⟨⟨i.1, hi_lt⟩, hw_last, hi⟩
      have hD_card : D.ncard ≤ (t - 2) * (t - 1) := by
        have hfin : ∀ i : Fin (t - 2),
            ((W_last \ G.botNeighborSet (z ⟨i.1, by omega⟩)).toFinset).card ≤ t - 1 := fun i ↦ by
          rw [← Set.ncard_eq_toFinset_card' _]; exact hdiff_le i
        let U_fin := Finset.univ.biUnion fun i : Fin (t - 2) ↦
          (W_last \ G.botNeighborSet (z ⟨i.1, by omega⟩)).toFinset
        have hsubF : D.toFinset ⊆ U_fin := fun w hw ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hD_sub (Set.mem_toFinset.mp hw))
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr hi⟩
        have h1 : D.ncard = D.toFinset.card := Set.ncard_eq_toFinset_card' D
        rw [h1]
        exact (Finset.card_le_card hsubF).trans
          ((Finset.card_biUnion_le).trans
            ((Finset.sum_le_sum fun i _ ↦ hfin i).trans (by simp)))
      have hI_eq : ∀ w ∈ I, G.topNeighborSet w ∩ Z = Set.range z := fun w hwI ↦ by
        have hsub : Set.range z ⊆ G.topNeighborSet w ∩ Z := by
          rintro _ ⟨i, rfl⟩; exact ⟨hwI.2 i, hz_mem i⟩
        have hrcard : (Set.range z).ncard = t - 1 := by
          rw [Set.ncard_range_of_injective z.injective, Nat.card_fin]
        exact (Set.eq_of_subset_of_ncard_le hsub (hrcard ▸ hw_Z_le w) (Set.toFinite _)).symm
      have hD_rem : ∀ w ∈ D, ((G.topNeighborSet w ∩ Z) \ {z last}).ncard ≤ t - 2 := fun w hwD ↦ by
        have hmem_last : z last ∈ G.topNeighborSet w ∩ Z := ⟨hwD.1, hz_mem last⟩
        have hadd := Set.ncard_sdiff_singleton_add_one hmem_last (Set.toFinite _)
        have hle := hw_Z_le w; omega
      let TouchF : Finset B := (Set.range z).toFinset ∪
        D.toFinset.biUnion (fun w ↦ ((G.topNeighborSet w ∩ Z) \ {z last}).toFinset)
      have hTouch_card : TouchF.card ≤ doubleStarBiCodegreeBound t := by
        have hr_card : (Set.range z).toFinset.card = t - 1 := by
          rw [← Set.ncard_eq_toFinset_card', Set.ncard_range_of_injective z.injective, Nat.card_fin]
        have hbi_card : (D.toFinset.biUnion
            (fun w ↦ ((G.topNeighborSet w ∩ Z) \ {z last}).toFinset)).card ≤
            D.ncard * (t - 2) := by
          calc _ ≤ ∑ w ∈ D.toFinset, ((G.topNeighborSet w ∩ Z) \ {z last}).toFinset.card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ D.toFinset, (t - 2) := Finset.sum_le_sum fun w hw ↦ by
                rw [← Set.ncard_eq_toFinset_card']; exact hD_rem w (Set.mem_toFinset.mp hw)
            _ = D.ncard * (t - 2) := by
                rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
        have hmul : D.ncard * (t - 2) ≤ (t - 1) * (t - 2) * (t - 2) := by
          have := Nat.mul_le_mul_right (t - 2) hD_card; linarith
        have hident : (t - 1) + (t - 1) * (t - 2) * (t - 2) = doubleStarBiCodegreeBound t := by
          rw [doubleStarBiCodegreeBound_def]
          have hle4 : 4 * t ≤ t ^ 2 + 5 := by nlinarith
          zify [ (by omega : 1 ≤ t), (by omega : 2 ≤ t), hle4 ]
          ring
        calc TouchF.card ≤ (Set.range z).toFinset.card +
              (D.toFinset.biUnion _).card := Finset.card_union_le _ _
          _ ≤ (t - 1) + (t - 1) * (t - 2) * (t - 2) := by omega
          _ = doubleStarBiCodegreeBound t := hident
      have hZ_not_sub : ¬ Z.toFinset ⊆ TouchF := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card' Z] at hle; omega
      obtain ⟨b₀, hb₀Z_f, hb₀_not⟩ := Finset.not_subset.mp hZ_not_sub
      have hb₀Z : b₀ ∈ Z := Set.mem_toFinset.mp hb₀Z_f
      have hdisj_W : G.botNeighborSet b₀ ∩ W_last = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hwb₀, hw_last⟩
        by_cases hwI : w ∈ I
        · have hb₀_range : b₀ ∈ Set.range z := hI_eq w hwI ▸ ⟨hwb₀, hb₀Z⟩
          exact hb₀_not (Finset.mem_union_left _ (Set.mem_toFinset.mpr hb₀_range))
        · have hwD : w ∈ D := ⟨hw_last, hwI⟩
          by_cases hb_eq : b₀ = z last
          · exact hb₀_not (Finset.mem_union_left _ (Set.mem_toFinset.mpr ⟨last, hb_eq.symm⟩))
          · have hb_mem : b₀ ∈ (G.topNeighborSet w ∩ Z) \ {z last} :=
              ⟨⟨hwb₀, hb₀Z⟩, hb_eq⟩
            exact hb₀_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨w, Set.mem_toFinset.mpr hwD, Set.mem_toFinset.mpr hb_mem⟩))
      have hsdiff1 : G.botNeighborSet b₀ \ W_last = G.botNeighborSet b₀ := by
        ext a; simp only [Set.mem_sdiff, and_iff_left_iff_imp]
        exact fun ha hW ↦ Set.notMem_empty a (hdisj_W ▸ ⟨ha, hW⟩)
      have hsdiff2 : W_last \ G.botNeighborSet b₀ = W_last := by
        ext a; simp only [Set.mem_sdiff, and_iff_left_iff_imp]
        exact fun hW ha ↦ Set.notMem_empty a (hdisj_W ▸ ⟨ha, hW⟩)
      rcases hU_iff b₀ (z last) with hlt1 | hlt2
      · rw [hsdiff1] at hlt1
        exact ⟨.inr b₀, Or.inl (show (G.botNeighborSet b₀).ncard ≤ t - 1 by omega)⟩
      · rw [hsdiff2] at hlt2
        dsimp only [W_last] at hlt2
        exact ⟨.inr (z last), Or.inl (show (G.botNeighborSet (z last)).ncard ≤ t - 1 by omega)⟩

/-- The hereditary graph class of bipartite graphs admitting a vertex bipartition `(A, B)` that
excludes unbalanced induced copies of $2K_{1,t}$ (`IsUnbalancedDoubleStarFree t`). -/
def unbalancedDoubleStarFreeClass (t : ℕ) : GraphClass :=
  fun ⦃V⦄ G ↦ ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
    (BipartiteGraph.betweenParts G A B).IsUnbalancedDoubleStarFree t

theorem unbalancedDoubleStarFreeClass_def (t : ℕ) :
    unbalancedDoubleStarFreeClass t = fun ⦃V⦄ G ↦
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (BipartiteGraph.betweenParts G A B).IsUnbalancedDoubleStarFree t := by rfl

@[grind =]
theorem unbalancedDoubleStarFreeClass_apply (t : ℕ) {V : Type} (G : SimpleGraph V) :
    unbalancedDoubleStarFreeClass t G ↔
      ∃ A B : Set V, G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
        (BipartiteGraph.betweenParts G A B).IsUnbalancedDoubleStarFree t := by rfl

private lemma unbalancedDoubleStarFreeClass_of_embedding {t : ℕ} {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : unbalancedDoubleStarFreeClass t H) : unbalancedDoubleStarFreeClass t G := by
  obtain ⟨A, B, hbip, huniv, hfree⟩ := hH
  refine ⟨f ⁻¹' A, f ⁻¹' B,
    ⟨hbip.disjoint.preimage f, fun {_ _} hadj ↦ hbip.mem_of_adj (f.map_rel_iff.mpr hadj)⟩,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ], hfree.of_embedding ?_⟩
  exact ⟨⟨fun a ↦ ⟨f a.1, a.2⟩, fun _ _ h ↦ Subtype.ext (f.injective (Subtype.ext_iff.mp h))⟩,
    ⟨fun b ↦ ⟨f b.1, b.2⟩, fun _ _ h ↦ Subtype.ext (f.injective (Subtype.ext_iff.mp h))⟩,
    f.map_rel_iff⟩

theorem isHereditaryGraphClass_unbalancedDoubleStarFreeClass (t : ℕ) :
    IsHereditaryGraphClass (unbalancedDoubleStarFreeClass t) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ unbalancedDoubleStarFreeClass_of_embedding e.symm.toEmbedding hG,
    fun _ _ s hG ↦ unbalancedDoubleStarFreeClass_of_embedding (Embedding.induce s) hG⟩

/-- **Corollary (`\label{cor:2stars}`, `main.tex` lines 776–778)**: For every fixed `t : ℕ`, the
class of bipartite graphs excluding an unbalanced induced copy of $2K_{1,t}$ admits an implicit
representation. -/
theorem cor_two_stars (t : ℕ) :
    AdmitsImplicitRepresentation (unbalancedDoubleStarFreeClass t) := by
  refine admitsImplicitRepresentation_of_bipartite_deg_or_biCodegree
    (isHereditaryGraphClass_unbalancedDoubleStarFreeClass t)
    (fun _ _ _ ⟨A, B, hbip, _, _⟩ ↦ hbip.isBipartite)
    (doubleStarBiCodegreeBound t) fun V _ _ G ⟨A, B, hbip, huniv, hfree⟩ ↦ ?_
  have : Nonempty (A ⊕ B) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rcases (Set.mem_union v₀ A B).mp (huniv ▸ Set.mem_univ v₀) with hvA | hvB
    exacts [⟨.inl ⟨v₀, hvA⟩⟩, ⟨.inr ⟨v₀, hvB⟩⟩]
  let BP := BipartiteGraph.betweenParts G A B
  obtain ⟨v, hv⟩ := lem_double_star_deg_or_biCodegree t BP hfree
  refine ⟨A, B, hbip, huniv, ?_⟩
  rcases v with ⟨a, ha⟩ | ⟨b, hb⟩
  · refine ⟨a, ?_⟩
    have hdeg_eq : (BP.topNeighborSet ⟨a, ha⟩).ncard = (G.neighborSet a).ncard := by
      have himg : Subtype.val '' BP.topNeighborSet ⟨a, ha⟩ = G.neighborSet a := by
        ext y; simp only [Set.mem_image, BipartiteGraph.mem_topNeighborSet, BP,
          BipartiteGraph.betweenParts_adj, mem_neighborSet]
        exact ⟨fun ⟨⟨y', _⟩, hadj, hy⟩ ↦ hy ▸ hadj,
          fun hadj ↦ ⟨⟨y, hbip.mem_of_mem_adj ha hadj⟩, hadj, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hcodeg_eq : topBiCodegree BP ⟨a, ha⟩ = (B \ G.neighborSet a).ncard := by
      rw [topBiCodegree_eq_ncard_compl]
      have himg : Subtype.val '' (BP.topNeighborSet ⟨a, ha⟩)ᶜ = B \ G.neighborSet a := by
        ext y; simp only [Set.mem_image, Set.mem_compl_iff, BipartiteGraph.mem_topNeighborSet,
          BP, BipartiteGraph.betweenParts_adj, Set.mem_sdiff, mem_neighborSet]
        exact ⟨fun ⟨⟨y', hyB⟩, hna, hy⟩ ↦ hy ▸ ⟨hyB, hna⟩,
          fun ⟨hyB, hna⟩ ↦ ⟨⟨y, hyB⟩, hna, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    simp only [ha, ↓reduceIte]
    rcases hv with h1 | h2
    · exact Or.inl (hdeg_eq ▸ h1.trans (deg_le_doubleStarBiCodegreeBound t))
    · rw [biCodegree_inl] at h2
      exact Or.inr (hcodeg_eq ▸ h2)
  · refine ⟨b, ?_⟩
    have hb_notA : b ∉ A := Set.disjoint_right.mp hbip.disjoint hb
    have hdeg_eq : (BP.botNeighborSet ⟨b, hb⟩).ncard = (G.neighborSet b).ncard := by
      have himg : Subtype.val '' BP.botNeighborSet ⟨b, hb⟩ = G.neighborSet b := by
        ext x; simp only [Set.mem_image, BipartiteGraph.mem_botNeighborSet, BP,
          BipartiteGraph.betweenParts_adj, mem_neighborSet]
        exact ⟨fun ⟨⟨x', _⟩, hadj, hx⟩ ↦ hx ▸ hadj.symm,
          fun hadj ↦ ⟨⟨x, hbip.symm.mem_of_mem_adj hb hadj⟩, hadj.symm, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hcodeg_eq : botBiCodegree BP ⟨b, hb⟩ = (A \ G.neighborSet b).ncard := by
      rw [botBiCodegree_eq_ncard_compl]
      have himg : Subtype.val '' (BP.botNeighborSet ⟨b, hb⟩)ᶜ = A \ G.neighborSet b := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, BipartiteGraph.mem_botNeighborSet,
          BP, BipartiteGraph.betweenParts_adj, Set.mem_sdiff, mem_neighborSet]
        exact ⟨fun ⟨⟨x', hxA⟩, hna, hx⟩ ↦ hx ▸ ⟨hxA, fun h ↦ hna h.symm⟩,
          fun ⟨hxA, hna⟩ ↦ ⟨⟨x, hxA⟩, fun h ↦ hna h.symm, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    simp only [hb_notA, ↓reduceIte]
    rcases hv with h1 | h2
    · exact Or.inl (hdeg_eq ▸ h1.trans (deg_le_doubleStarBiCodegreeBound t))
    · rw [biCodegree_inr] at h2
      exact Or.inr (hcodeg_eq ▸ h2)

/-- Variant of `cor_two_stars` requiring every bipartition of `G` to avoid unbalanced $2K_{1,t}$. -/
theorem cor_two_stars_all_bipartitions (t : ℕ) :
    AdmitsImplicitRepresentation (fun ⦃V⦄ G ↦ G.IsBipartite ∧
      ∀ A B : Set V, G.IsBipartiteWith A B → A ∪ B = Set.univ →
        (BipartiteGraph.betweenParts G A B).IsUnbalancedDoubleStarFree t) := by
  refine (cor_two_stars t).mono fun V G ⟨⟨c⟩, hall⟩ ↦ ?_
  let A : Set V := {v | c v = 0}; let B : Set V := {v | c v ≠ 0}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hB hA
  have huniv : A ∪ B = Set.univ := Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (c v = 0)⟩
  have hbip : G.IsBipartiteWith A B :=
    ⟨hdisj, fun {u v} hadj ↦ by
      by_cases hu : c u = 0
      · exact Or.inl ⟨hu, fun hv ↦ c.valid hadj (hu.trans hv.symm)⟩
      · by_cases hv : c v = 0
        · exact Or.inr ⟨hu, hv⟩
        · exact False.elim (c.valid hadj (by omega))⟩
  exact ⟨A, B, hbip, huniv, hall A B hbip huniv⟩

/-- For fixed `(k, p)`, `{G | G.HasDoubleStarPartitionLE k p}` admits an implicit representation. -/
theorem admitsImplicitRepresentation_hasDoubleStarPartitionLE (k p : ℕ) :
    AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.HasDoubleStarPartitionLE k p) := by
  refine admitsImplicitRepresentation_of_partition_covering
    isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    (isHereditaryGraphClass_unbalancedDoubleStarFreeClass p).isGraphClass
    admitsImplicitRepresentation_cliqueOrIndepClass (cor_two_stars p) k fun n _ G hG ↦ ?_
  obtain ⟨P, hdisj, hcov, hdiag, hcross⟩ := G.hasDoubleStarPartitionLE_iff.mp hG
  refine ⟨P, hdisj, hcov, ?_, fun i j hij ↦ ?_⟩
  · intro i
    rw [GraphClass.cliqueOrIndepClass_apply]
    rcases hdiag i with hcl | hind
    · refine Or.inl ?_
      ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
      exact ⟨fun hadj h ↦ G.ne_of_adj hadj (congrArg Subtype.val h),
        fun hne ↦ hcl x.2 y.2 (Subtype.val_injective.ne hne)⟩
    · refine Or.inr ?_
      ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      exact fun hadj ↦ hind x.2 y.2 (G.ne_of_adj hadj) hadj
  · let K := G.inducedBipartite (P i) (P j)
    let A' : Set (P i ∪ P j : Set (Fin n)) := {x | x.1 ∈ P i}
    let B' : Set (P i ∪ P j : Set (Fin n)) := {x | x.1 ∈ P j}
    have hd : Disjoint A' B' :=
      Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hdisj hij.ne) hx hy
    have hbip : K.IsBipartiteWith A' B' :=
      ⟨hd, fun {_ _} hadj ↦ ((inducedBipartite_adj G (P i) (P j) _ _).mp hadj).2⟩
    have huniv : A' ∪ B' = Set.univ := Set.eq_univ_of_forall fun x ↦ x.2
    refine ⟨A', B', hbip, huniv, (hcross i j hij.ne).of_embedding ?_⟩
    exact ⟨⟨fun a ↦ ⟨a.1.1, a.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩,
      ⟨fun b ↦ ⟨b.1.1, b.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩,
      fun {a b} ↦ ⟨fun hadj ↦ (inducedBipartite_adj G (P i) (P j) a.1 b.1).mpr
        ⟨hadj, Or.inl ⟨a.2, b.2⟩⟩,
        fun hadj ↦ ((inducedBipartite_adj G (P i) (P j) a.1 b.1).mp hadj).1⟩⟩

/-- **Corollary (`main.tex` lines 782–784, first claim)**: Every graph class of bounded
double-star partition number on finite graphs admits an implicit representation. -/
theorem cor_dspn_implicit {X : GraphClass}
    (hbdd : ∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      X G → G.HasDoubleStarPartitionLE k p) :
    AdmitsImplicitRepresentation X := by
  obtain ⟨k, p, hkp⟩ := hbdd
  obtain ⟨C, hC⟩ := (admitsImplicitRepresentation_iff _).mp
    (admitsImplicitRepresentation_hasDoubleStarPartitionLE k p)
  exact (admitsImplicitRepresentation_iff X).mpr ⟨C, fun n hn ↦
    let ⟨b, dec, hb, hlab⟩ := hC n hn
    ⟨b, dec, hb, fun G hXG ↦ hlab G (hkp G hXG)⟩⟩

/-- **Corollary (`main.tex` lines 782–784, second claim)**: Every graph class of bounded
$h$-index on finite graphs admits an implicit representation. -/
theorem cor_hIndex_implicit {X : GraphClass}
    (hbdd : HasBoundedHIndex X) : AdmitsImplicitRepresentation X :=
  cor_dspn_implicit
    (bounded_doubleStarPartition_of_bounded_hIndex (hasBoundedHIndex_iff.mp hbdd))

/-- Unconditional non-degenerate witness for `HasBoundedHIndex`: the class `Y` of finite graphs of
$h$-index at most `1` is hereditary, satisfies `HasBoundedHIndex Y`, contains the nontrivial
matching `starForest 3 1`, and excludes `completeGraph (Fin 3)` (whose $h$-index is at least
`2`). -/
theorem hasBoundedHIndex_witness :
    let Y : GraphClass := fun ⦃V⦄ G ↦ Finite V ∧ G.hIndex ≤ 1
    IsHereditaryGraphClass Y ∧ HasBoundedHIndex Y ∧
      Y (starForest 3 1) ∧ ¬ Y (completeGraph (Fin 3)) := by
  let Y : GraphClass := fun ⦃V⦄ G ↦ Finite V ∧ G.hIndex ≤ 1
  refine ⟨(isHereditaryGraphClass_def Y).mpr
      ⟨(isGraphClass_def Y).mpr fun _ _ _ _ e ⟨h, hg⟩ ↦
          let _ := h; ⟨Finite.of_equiv _ e.toEquiv, e.symm.hIndex_eq.symm ▸ hg⟩,
        fun _ _ s ⟨h, hg⟩ ↦ let _ := h; ⟨Subtype.finite, (hIndex_induce_le _ s).trans hg⟩⟩,
    hasBoundedHIndex_iff.mpr ⟨1, fun _ _ _ h ↦ h.2⟩, ⟨inferInstance, ?_⟩, fun ⟨_, h3⟩ ↦ ?_⟩
  · rw [hIndex_le_iff, hasHIndexLE_iff]
    intro m hm
    by_contra! hm2
    obtain ⟨S, _, hScard, hSdeg⟩ := (hasHIndexAtLeast_iff _ _).mp hm
    obtain ⟨v, hvS⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
    have hdeg := hSdeg v hvS
    have hnb : ((starForest 3 1).neighborSet v).ncard = 1 := by
      rcases v with ⟨i, _ | j⟩
      · have heq : (starForest 3 1).neighborSet (i, none) = {(i, some 0)} := by
          ext ⟨i', _ | j'⟩ <;>
            simp [starForest_adj, optionStarGraph_adj, Prod.ext_iff, Fin.eq_zero, eq_comm]
        rw [heq, Set.ncard_singleton]
      · have heq : (starForest 3 1).neighborSet (i, some j) = {(i, none)} := by
          ext ⟨i', _ | j'⟩ <;> simp [starForest_adj, optionStarGraph_adj, Prod.ext_iff, eq_comm]
        rw [heq, Set.ncard_singleton]
    omega
  · have hge : 2 ≤ (completeGraph (Fin 3)).hIndex := by
      rw [le_hIndex_iff, hasHIndexAtLeast_iff]
      refine ⟨({0, 1} : Set (Fin 3)), Set.toFinite _, Set.ncard_pair (by decide), fun v _ ↦ ?_⟩
      have hsub : (Set.univ \ {v} : Set (Fin 3)) ⊆ (completeGraph (Fin 3)).neighborSet v :=
        fun w hw h ↦ hw.2 (Set.mem_singleton_iff.mpr h.symm)
      have hc : (Set.univ \ {v} : Set (Fin 3)).ncard = 2 := by
        have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_fin] at this; omega
      exact hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- Unconditional non-degenerate witness for `HasBoundedHIndex` and `cor_hIndex_implicit` on the
nontrivial class of finite graphs of $h$-index at most `1` (containing `starForest 3 1` and
excluding `completeGraph (Fin 3)`). -/
theorem cor_hIndex_implicit_witness :
    let Y : GraphClass := fun ⦃V⦄ G ↦ Finite V ∧ G.hIndex ≤ 1
    HasBoundedHIndex Y ∧ AdmitsImplicitRepresentation Y ∧
      Y (starForest 3 1) ∧ ¬ Y (completeGraph (Fin 3)) :=
  let ⟨_, hbdd, hsf, hcg⟩ := hasBoundedHIndex_witness
  ⟨hbdd, cor_hIndex_implicit hbdd, hsf, hcg⟩

end DoubleStarImplicit

end Papers.arxiv_2303_04453
