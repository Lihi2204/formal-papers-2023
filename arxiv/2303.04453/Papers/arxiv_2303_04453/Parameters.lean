module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.ChainStarPartition
public import Papers.arxiv_2303_04453.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Graph Parameters: Symmetric Difference, Chain Partitions, and Double-Star Partitions

This module formalizes Subsections 3.1–3.3 of Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas,
Vadim Lozin, and Viktor Zamaraev, *Graph parameters, implicit representations and factorial
properties* (`arXiv:2303.04453v1`). Subsection 3.4 ($h$-index and Theorem 10) is formalized in
`Papers.arxiv_2303_04453.HIndex`.

## Main declarations

- `Papers.arxiv_2303_04453.thm_symdif`, `Papers.arxiv_2303_04453.thm_symdif_of_contiguity_le`,
  `Papers.arxiv_2303_04453.thm_symdif_of_hasContiguityLE`: graphs of contiguity $k$ have
  symmetric difference at most $2k$ (under standard Lean axioms).
- `Papers.arxiv_2303_04453.thm_ftt`,
  `Papers.arxiv_2303_04453.hasSymmDiffLE_of_isBipartite_ftpGraph_free`: every $F_{t,t}$-free
  bipartite graph ($t \ge 2$) has symmetric difference at most $2t$ (under standard Lean axioms).
- `Papers.arxiv_2303_04453.conjecture_one_iff`,
  `Papers.arxiv_2303_04453.conjecture_two_iff`,
  `Papers.arxiv_2303_04453.conjecture_one_and_two_imp_p7FreeBipartite_implicit`: open
  symmetric-difference conjectures and their implication for $P_7$-free bipartite graphs.
- `Papers.arxiv_2303_04453.thm_cpn`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_of_bounded_chainPartition`,
  `Papers.arxiv_2303_04453.exists_hasDoubleStarPartitionLE_diag_iff`,
  `Papers.arxiv_2303_04453.thm_dspn`: characterizations of unbounded chain partition number and
  double-star partition number, and implicit representations of bounded chain partition classes.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Symmetric Difference: Contiguity, $F_{t,t}$-Free Bipartite Graphs, and Conjectures -/

section SymmetricDifference

/-- Any finite graph satisfying `G.HasContiguityLE k` has symmetric difference at most `2 * k`. -/
theorem thm_symdif_of_hasContiguityLE {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hG : G.HasContiguityLE k) : G.symmDiff ≤ 2 * k :=
  (G.symmDiff_le_iff (2 * k)).mpr hG.hasSymmDiffLE_two_mul

/-- Any finite graph of contiguity at most `k` has symmetric difference at most `2 * k`. -/
theorem thm_symdif_of_contiguity_le {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hG : G.contiguity ≤ k) : G.symmDiff ≤ 2 * k :=
  thm_symdif_of_hasContiguityLE G ((G.contiguity_le_iff k).mp hG)

/-- Any finite graph of contiguity `k` has symmetric difference at most `2 * k`. -/
theorem thm_symdif {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hG : G.contiguity = k) : G.symmDiff ≤ 2 * k :=
  thm_symdif_of_contiguity_le G hG.le

private lemma exists_bipartition_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : ∃ B W : Set V, G.IsBipartiteWith B W ∧ B ∪ W = Set.univ := by
  obtain ⟨c⟩ := hbip
  let B : Set V := {v | c v = 0}
  let W : Set V := {v | c v ≠ 0}
  refine ⟨B, W, ⟨Set.disjoint_left.mpr fun _ hB hW ↦ hW hB, fun {u v} hadj ↦ ?_⟩,
    Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (c v = 0)⟩⟩
  by_cases hu : c u = 0
  · exact Or.inl ⟨hu, fun hv ↦ c.valid hadj (hu.trans hv.symm)⟩
  · by_cases hv : c v = 0
    · exact Or.inr ⟨hu, hv⟩
    · exact False.elim (c.valid hadj (by omega))

private lemma neighborSet_subset_right_of_bip {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hbip : G.IsBipartiteWith B W) {u : V} (hu : u ∈ B) : G.neighborSet u ⊆ W := fun _ hadj ↦
  (hbip.mem_of_adj hadj).elim And.right fun ⟨h, _⟩ ↦
    (Set.disjoint_left.mp hbip.disjoint hu h).elim

private lemma not_adj_of_mem_left {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hbip : G.IsBipartiteWith B W) {u v : V} (hu : u ∈ B) (hv : v ∈ B) : ¬ G.Adj u v := fun h ↦
  Set.disjoint_left.mp hbip.disjoint hv (neighborSet_subset_right_of_bip hbip hu h)

private lemma symmDiffPair_le_other_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {B W : Set V} (hbip : G.IsBipartiteWith B W) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    G.symmDiffPair u v ≤ W.ncard := by
  rw [G.symmDiffPair_def]
  refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite W)
  by_cases huz : G.Adj u z
  · exact neighborSet_subset_right_of_bip hbip hu huz
  · exact neighborSet_subset_right_of_bip hbip hv (by_contra fun h ↦ huz (hz.2.2.mpr h))

private noncomputable def maxDegDiff {V : Type*} [Finite V] (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((Set.toFinite U).toFinset ×ˢ (Set.toFinite U).toFinset).sup fun p ↦ degDiff G p.1 p.2

private lemma degDiff_le_maxDegDiff {V : Type*} [Finite V] (G : SimpleGraph V) {U : Set V}
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) : degDiff G x y ≤ maxDegDiff G U :=
  Finset.le_sup (f := fun p : V × V ↦ degDiff G p.1 p.2) (b := (x, y))
    (Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hx, (Set.Finite.mem_toFinset _).mpr hy⟩)

private lemma exists_pair_eq_maxDegDiff {V : Type*} [Finite V] (G : SimpleGraph V) {U : Set V}
    (hU : 2 ≤ U.ncard) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard ∧
      degDiff G x y = maxDegDiff G U := by
  have orient : ∀ a b : V, a ∈ U → b ∈ U → a ≠ b → degDiff G a b = maxDegDiff G U →
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard ∧
        degDiff G x y = maxDegDiff G U := fun a b ha hb hab heq ↦ by
    rcases le_total (G.neighborSet b).ncard (G.neighborSet a).ncard with h | h
    · exact ⟨a, ha, b, hb, hab, h, heq⟩
    · exact ⟨b, hb, a, ha, hab.symm, h, (degDiff_comm G b a).trans heq⟩
  by_cases hd0 : maxDegDiff G U = 0
  · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite U)).mp (by omega)
    have hle := degDiff_le_maxDegDiff G ha hb
    exact orient a b ha hb hab (by omega)
  · obtain ⟨a₀, _, ha₀, _, _⟩ := (Set.one_lt_ncard_iff (Set.toFinite U)).mp (by omega)
    have hne : ((Set.toFinite U).toFinset ×ˢ (Set.toFinite U).toFinset).Nonempty :=
      ⟨(a₀, a₀), Finset.mem_product.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ha₀, (Set.Finite.mem_toFinset _).mpr ha₀⟩⟩
    obtain ⟨⟨a, b⟩, hmem, hsup⟩ :=
      Finset.exists_mem_eq_sup _ hne (fun p : V × V ↦ degDiff G p.1 p.2)
    rcases Finset.mem_product.mp hmem with ⟨haF, hbF⟩
    exact orient a b ((Set.Finite.mem_toFinset _).mp haF) ((Set.Finite.mem_toFinset _).mp hbF)
      (fun h ↦ hd0 (by dsimp [maxDegDiff]; rw [hsup, h, degDiff_self])) hsup.symm

private lemma sum_antitone_sub_eq {a : ℕ → ℕ} :
    ∀ k : ℕ, (∀ i, i < k → a (i + 1) ≤ a i) →
      (∑ i ∈ Finset.range k, (a i - a (i + 1))) = a 0 - a k
  | 0, _ => by simp
  | k + 1, hant => by
    rw [Finset.sum_range_succ, sum_antitone_sub_eq k (fun i hi ↦ hant i (Nat.lt_succ_of_lt hi))]
    have h0k : a k ≤ a 0 := by
      induction k with
      | zero => exact le_rfl
      | succ r ih => exact (hant r (by omega)).trans (ih fun i hi ↦ hant i (by omega))
    have hk1 : a (k + 1) ≤ a k := hant k (Nat.lt_succ_self k)
    omega

private lemma exists_consec_sub_le_one_of_antitone {m : ℕ} (hm : 3 ≤ m) {d : Fin m → ℕ}
    (hant : Antitone d) (hspan : d ⟨0, by omega⟩ - d ⟨m - 1, by omega⟩ ≤ m) :
    ∃ i : Fin (m - 1), d ⟨i.1, by omega⟩ - d ⟨i.1 + 1, by omega⟩ ≤ 1 := by
  by_contra! hgt
  let a : ℕ → ℕ := fun i ↦ if hi : i < m then d ⟨i, hi⟩ else 0
  have ha_ant : ∀ i, i < m - 1 → a (i + 1) ≤ a i := fun i hi ↦ by
    simp only [a, show i < m by omega, show i + 1 < m by omega, ↓reduceDIte]
    exact hant (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hsum_eq : (∑ i ∈ Finset.range (m - 1), (a i - a (i + 1))) =
      d ⟨0, by omega⟩ - d ⟨m - 1, by omega⟩ := by
    rw [sum_antitone_sub_eq (m - 1) ha_ant]
    simp [a, show 0 < m by omega, show m - 1 < m by omega]
  have hsum_ge : 2 * (m - 1) ≤ ∑ i ∈ Finset.range (m - 1), (a i - a (i + 1)) := by
    calc 2 * (m - 1) = ∑ _i ∈ Finset.range (m - 1), 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.range (m - 1), (a i - a (i + 1)) := Finset.sum_le_sum fun i hi ↦ by
        have hi' : i < m - 1 := Finset.mem_range.mp hi
        have hstep : 1 < d ⟨i, by omega⟩ - d ⟨i + 1, by omega⟩ := hgt ⟨i, hi'⟩
        simp only [a, show i < m by omega, show i + 1 < m by omega, ↓reduceDIte]
        omega
  omega

private lemma exists_fin_emb_of_le_ncard {α : Type*} [Finite α] {S : Set α} {t : ℕ}
    (ht : t ≤ S.ncard) : Nonempty (Fin t ↪ S) :=
  ⟨(Fin.castLEEmb ((Nat.card_coe_set_eq S).symm ▸ ht)).trans (Finite.equivFin S).symm.toEmbedding⟩

private lemma exists_antitone_equiv {V : Type*} [Finite V] (G : SimpleGraph V) (X : Set V) :
    ∃ seq : Fin X.ncard ≃ X, Antitone (fun i ↦ (G.neighborSet (seq i).1).ncard) := by
  let e₀ : Fin X.ncard ≃ X :=
    (finCongr (Nat.card_coe_set_eq X).symm).trans (Finite.equivFin X).symm
  let degFun : Fin X.ncard → ℕ := fun i ↦ (G.neighborSet (e₀ i).1).ncard
  exact ⟨(Fin.revPerm.trans (Tuple.sort degFun)).trans e₀,
    fun _ _ hij ↦ Tuple.monotone_sort degFun (Fin.rev_le_rev.mpr hij)⟩

private def ftpEmbeddingOfConfig {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hbip : G.IsBipartiteWith B W) {t : ℕ} {x y p q : V}
    (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y) (hpW : p ∈ W) (hqW : q ∈ W) (hpq : p ≠ q)
    (hxp : G.Adj x p) (hxq : G.Adj x q) (hyp : ¬ G.Adj y p) (hyq : ¬ G.Adj y q)
    (embP : Fin t ↪ (G.neighborSet p \ G.neighborSet q : Set V))
    (embQ : Fin t ↪ (G.neighborSet q \ G.neighborSet p : Set V)) : ftpGraph t t ↪g G := by
  let topFun : Fin 2 → W := fun a ↦ if a = 0 then ⟨p, hpW⟩ else ⟨q, hqW⟩
  have htopInj : Function.Injective topFun := fun a₁ a₂ h ↦ by
    fin_cases a₁ <;> fin_cases a₂ <;> simp_all [topFun]
  let botFun : Fin t ⊕ Fin t ⊕ Bool → B := fun
    | .inl i => ⟨(embP i).1, neighborSet_subset_right_of_bip hbip.symm hpW (embP i).2.1⟩
    | .inr (.inl j) => ⟨(embQ j).1, neighborSet_subset_right_of_bip hbip.symm hqW (embQ j).2.1⟩
    | .inr (.inr true) => ⟨x, hxB⟩
    | .inr (.inr false) => ⟨y, hyB⟩
  have hbotInj : Function.Injective botFun := fun u v huv ↦ by
    have hval := congrArg Subtype.val huv
    rcases u with i₁ | j₁ | (_ | _) <;> rcases v with i₂ | j₂ | (_ | _) <;>
      dsimp [botFun] at hval
    · exact congrArg Sum.inl (embP.injective (Subtype.ext hval))
    · exact ((embQ j₂).2.2 (hval ▸ (embP i₁).2.1)).elim
    · exact (hyp (hval ▸ (embP i₁).2.1).symm).elim
    · exact ((embP i₁).2.2 (hval ▸ hxq.symm)).elim
    · exact ((embP i₂).2.2 (hval.symm ▸ (embQ j₁).2.1)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (embQ.injective (Subtype.ext hval))
    · exact (hyq (hval ▸ (embQ j₁).2.1).symm).elim
    · exact ((embQ j₁).2.2 (hval ▸ hxp.symm)).elim
    · exact (hyp (hval.symm ▸ (embP i₂).2.1).symm).elim
    · exact (hyq (hval.symm ▸ (embQ j₂).2.1).symm).elim
    · rfl
    · exact (hxy hval.symm).elim
    · exact ((embP i₂).2.2 (hval.symm ▸ hxq.symm)).elim
    · exact ((embQ j₂).2.2 (hval.symm ▸ hxp.symm)).elim
    · exact (hxy hval).elim
    · rfl
  let fBip : (ftpBipartite t t).Embedding (BipartiteGraph.betweenParts G W B) :=
    { topEmbedding := ⟨topFun, htopInj⟩
      botEmbedding := ⟨botFun, hbotInj⟩
      map_rel_iff' := fun {a b} ↦ by
        rw [BipartiteGraph.betweenParts_adj]
        change G.Adj (topFun a).1 (botFun b).1 ↔ (ftpBipartite t t).Adj a b
        rcases b with i | j | (_ | _) <;> fin_cases a
        · simpa [topFun, botFun] using (embP i).2.1
        · simpa [topFun, botFun] using (embP i).2.2
        · simpa [topFun, botFun] using (embQ j).2.2
        · simpa [topFun, botFun] using (embQ j).2.1
        · simpa [topFun, botFun] using show ¬ G.Adj p y from fun h ↦ hyp h.symm
        · simpa [topFun, botFun] using show ¬ G.Adj q y from fun h ↦ hyq h.symm
        · simpa [topFun, botFun] using hxp.symm
        · simpa [topFun, botFun] using hxq.symm }
  rw [ftpGraph_def]
  exact embeddingOfBetweenPartsEmbedding hbip.symm hbip.disjoint.symm fBip

private lemma exists_symmDiffPair_of_bipartite_wlog {V : Type*} [Finite V] {G : SimpleGraph V}
    {B W : Set V} (hbip : G.IsBipartiteWith B W) {t : ℕ} (ht : 2 ≤ t)
    (hfree : G.IsInducedSubgraphFree (ftpGraph t t))
    (hB2 : 2 ≤ B.ncard) (hdd : maxDegDiff G W ≤ maxDegDiff G B) :
    ∃ u v : V, u ≠ v ∧ G.symmDiffPair u v ≤ 2 * t := by
  obtain ⟨x, hxB, y, hyB, hxy, hyx_deg, hdd_xy⟩ := exists_pair_eq_maxDegDiff G hB2
  have hnot_xy := not_adj_of_mem_left hbip hxB hyB
  let X : Set V := G.neighborSet x \ G.neighborSet y
  let Y : Set V := G.neighborSet y \ G.neighborSet x
  have hXW : X ⊆ W := Set.sdiff_subset.trans (neighborSet_subset_right_of_bip hbip hxB)
  have hddB_le_X : maxDegDiff G B ≤ X.ncard := hdd_xy ▸ degDiff_le_ncard_sdiff hyx_deg
  have hY_le_X : Y.ncard ≤ X.ncard := by
    have hx := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (G.neighborSet y)
    have hy : (G.neighborSet x ∩ G.neighborSet y).ncard + Y.ncard = (G.neighborSet y).ncard := by
      rw [Set.inter_comm]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
    dsimp [X, Y] at hx hy ⊢; omega
  by_cases hX2 : X.ncard ≤ 2
  · refine ⟨x, y, hxy, ?_⟩
    rw [G.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hnot_xy]
    change X.ncard + Y.ncard ≤ 2 * t; omega
  · push Not at hX2
    obtain ⟨seq, hant⟩ := exists_antitone_equiv G X
    let m : ℕ := X.ncard
    have hm3 : 3 ≤ m := hX2
    have hspan : (G.neighborSet (seq ⟨0, by omega⟩).1).ncard -
        (G.neighborSet (seq ⟨m - 1, by omega⟩).1).ncard ≤ m := by
      rw [← degDiff_eq_sub_of_le G (hant (Fin.mk_le_mk.mpr (by omega)))]
      exact (degDiff_le_maxDegDiff G (hXW (seq ⟨0, by omega⟩).2)
        (hXW (seq ⟨m - 1, by omega⟩).2)).trans (hdd.trans hddB_le_X)
    obtain ⟨idx, hidx⟩ := exists_consec_sub_le_one_of_antitone hm3 hant hspan
    let p : V := (seq ⟨idx.1, by omega⟩).1
    let q : V := (seq ⟨idx.1 + 1, by omega⟩).1
    have hpX : p ∈ X := (seq ⟨idx.1, by omega⟩).2
    have hqX : q ∈ X := (seq ⟨idx.1 + 1, by omega⟩).2
    have hpq : p ≠ q := fun heq ↦ by
      have hfin := congrArg Fin.val (seq.injective (Subtype.ext heq))
      dsimp at hfin; omega
    have hdeg_qp : (G.neighborSet q).ncard ≤ (G.neighborSet p).ncard :=
      hant (Fin.mk_le_mk.mpr (Nat.le_succ idx.1))
    refine ⟨p, q, hpq, by_contra fun hgt ↦ ?_⟩
    push Not at hgt
    have hpW := hXW hpX; have hqW := hXW hqX
    have hnot_pq := not_adj_of_mem_left hbip.symm hpW hqW
    let P : Set V := G.neighborSet p \ G.neighborSet q
    let Q : Set V := G.neighborSet q \ G.neighborSet p
    have hsum_PQ : 2 * t + 1 ≤ P.ncard + Q.ncard := by
      have := G.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hnot_pq
      dsimp [P, Q]; omega
    have hPQ_diff : P.ncard ≤ Q.ncard + 1 ∧ Q.ncard ≤ P.ncard := by
      have hp_eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet p) (G.neighborSet q)
      have hq_eq : (G.neighborSet p ∩ G.neighborSet q).ncard + Q.ncard =
          (G.neighborSet q).ncard := by
        rw [Set.inter_comm]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
      dsimp [P, Q] at hp_eq hq_eq ⊢
      change (G.neighborSet p).ncard - (G.neighborSet q).ncard ≤ 1 at hidx
      omega
    obtain ⟨embP⟩ := exists_fin_emb_of_le_ncard (S := P) (t := t) (by omega)
    obtain ⟨embQ⟩ := exists_fin_emb_of_le_ncard (S := Q) (t := t) (by omega)
    exact ((isInducedSubgraphFree_iff G (ftpGraph t t)).mp hfree).false
      (ftpEmbeddingOfConfig hbip hxB hyB hxy hpW hqW hpq hpX.1 hqX.1 hpX.2 hqX.2 embP embQ)

private lemma exists_symmDiffPair_le_of_isBipartite_ftpGraph_free {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) (hcard : 2 ≤ Nat.card V)
    (hbip : G.IsBipartite) (hfree : G.IsInducedSubgraphFree (ftpGraph t t)) :
    ∃ u v : V, u ≠ v ∧ G.symmDiffPair u v ≤ 2 * t := by
  obtain ⟨B, W, hBW, huniv⟩ := exists_bipartition_of_isBipartite hbip
  have hsum : B.ncard + W.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hBW.disjoint (Set.toFinite B) (Set.toFinite W), huniv, Set.ncard_univ]
  by_cases hB1 : B.ncard ≤ 1
  · by_cases hW1 : W.ncard ≤ 1
    · obtain ⟨u, v, huv⟩ := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card V)
      exact ⟨u, v, huv, (G.symmDiffPair_le_natCard_sub_two huv).trans (by omega)⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff (Set.toFinite W)).mp (by omega)
      exact ⟨u, v, huv, (symmDiffPair_le_other_ncard hBW.symm hu hv).trans (by omega)⟩
  · by_cases hW1 : W.ncard ≤ 1
    · obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff (Set.toFinite B)).mp (by omega)
      exact ⟨u, v, huv, (symmDiffPair_le_other_ncard hBW hu hv).trans (by omega)⟩
    · rcases le_total (maxDegDiff G W) (maxDegDiff G B) with hle | hle
      · exact exists_symmDiffPair_of_bipartite_wlog hBW ht hfree (by omega) hle
      · exact exists_symmDiffPair_of_bipartite_wlog hBW.symm ht hfree (by omega) hle

/-- For every `t ≥ 2`, every `ftpGraph t t`-free bipartite graph `G` satisfies
`G.HasSymmDiffLE (2 * t)`. -/
theorem hasSymmDiffLE_of_isBipartite_ftpGraph_free {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hbip : G.IsBipartite) (hfree : G.IsInducedSubgraphFree (ftpGraph t t)) :
    G.HasSymmDiffLE (2 * t) := by
  rw [G.hasSymmDiffLE_iff_subtype]
  intro S hSfin hS2
  have : Finite S := hSfin.to_subtype
  obtain ⟨c⟩ := hbip
  exact exists_symmDiffPair_le_of_isBipartite_ftpGraph_free ht
    ((Nat.card_coe_set_eq S).symm ▸ hS2) ⟨c.comp (Embedding.induce S).toHom⟩ (hfree.induce S)

/-- For each `t ≥ 2`, every finite `ftpGraph t t`-free bipartite graph `G` has symmetric
difference at most `2 * t`. -/
theorem thm_ftt {V : Type*} [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hbip : G.IsBipartite) (hfree : G.IsInducedSubgraphFree (ftpGraph t t)) :
    G.symmDiff ≤ 2 * t :=
  (G.symmDiff_le_iff (2 * t)).mpr (hasSymmDiffLE_of_isBipartite_ftpGraph_free ht hbip hfree)

/-- Statement equivalence for the open conjecture that symmetric difference is bounded on the
class of $P_7$-free bipartite graphs. -/
theorem conjecture_one_iff :
    SymmetricDiffP7BipartiteConjecture ↔
      ∃ C : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        G.IsBipartite → G.IsInducedSubgraphFree (pathGraph 7) → G.symmDiff ≤ C :=
  symmetricDiffP7BipartiteConjecture_iff

/-- Statement equivalence for the open conjecture that every graph class of bounded symmetric
difference admits an implicit representation. -/
theorem conjecture_two_iff :
    BoundedSymmetricDiffImplicitConjecture ↔
      ∀ X : GraphClass,
        (∃ d : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.symmDiff ≤ d) →
          AdmitsImplicitRepresentation X :=
  boundedSymmetricDiffImplicitConjecture_iff_forall_graphClass

/-- Together, `SymmetricDiffP7BipartiteConjecture` and `BoundedSymmetricDiffImplicitConjecture`
imply that the class of $P_7$-free bipartite graphs admits an implicit representation. -/
theorem conjecture_one_and_two_imp_p7FreeBipartite_implicit
    (h₁ : SymmetricDiffP7BipartiteConjecture) (h₂ : BoundedSymmetricDiffImplicitConjecture) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (pathGraph 7)) := by
  obtain ⟨C, hC⟩ := symmetricDiffP7BipartiteConjecture_iff.mp h₁
  exact h₂.admitsImplicitRepresentation ⟨C, fun _ _ G ⟨hbip, hfree⟩ ↦ hC G hbip hfree⟩

end SymmetricDifference

/-! ### 2. Chain Partition Number and Double-Star Partition Number -/

section ChainAndDoubleStar

/-- On finite vertex types, `matchingDegOneClass G` holds if and only if every vertex of `G` has
degree at most `1`. -/
theorem matchingDegOneClass_iff_forall_ncard_neighborSet_le_one {V : Type} [Finite V]
    (G : SimpleGraph V) : matchingDegOneClass G ↔ ∀ v : V, (G.neighborSet v).ncard ≤ 1 := by
  rw [matchingDegOneClass_apply]
  constructor
  · rintro ⟨n, ⟨f⟩⟩ v
    have hdeg_sf : ∀ u : Fin n × Option (Fin 1),
        ((starForest n 1).neighborSet u).ncard ≤ 1 := by
      rintro ⟨i, _ | j⟩
      · refine (Set.ncard_le_ncard (s := _) (t := {(i, some 0)}) ?_ (Set.toFinite _)).trans_eq
          (Set.ncard_singleton _)
        rintro ⟨i', _ | j'⟩ hadj
        · rw [mem_neighborSet, starForest_adj, optionStarGraph_adj] at hadj; simp at hadj
        · rw [mem_neighborSet, starForest_adj] at hadj
          exact Set.mem_singleton_iff.mpr
            (Prod.ext hadj.1.symm (congrArg some (Subsingleton.elim j' 0)))
      · refine (Set.ncard_le_ncard (s := _) (t := {(i, none)}) ?_ (Set.toFinite _)).trans_eq
          (Set.ncard_singleton _)
        rintro ⟨i', _ | j'⟩ hadj
        · rw [mem_neighborSet, starForest_adj] at hadj
          exact Set.mem_singleton_iff.mpr (Prod.ext hadj.1.symm rfl)
        · rw [mem_neighborSet, starForest_adj, optionStarGraph_adj] at hadj; simp at hadj
    refine ((Set.ncard_image_of_injective _ f.injective).symm.trans_le
      (Set.ncard_le_ncard ?_ (Set.toFinite _))).trans (hdeg_sf (f v))
    rintro _ ⟨w, hw, rfl⟩; exact f.map_rel_iff.mpr hw
  · intro hdeg
    classical
    obtain ⟨e⟩ : Nonempty (V ≃ Fin (Nat.card V)) := ⟨Finite.equivFin V⟩
    have huniq : ∀ {v w₁ w₂ : V}, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ :=
        fun {v w₁ w₂} h1 h2 ↦ by
      by_contra hne
      have h2le : 2 ≤ (G.neighborSet v).ncard := (Set.ncard_pair hne).symm.trans_le
        (Set.ncard_le_ncard (fun z hz ↦ by
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          exacts [h1, (Set.mem_singleton_iff.mp hz') ▸ h2]) (Set.toFinite _))
      have := hdeg v; omega
    let P : V → Prop := fun v ↦ ∃ w, G.Adj v w ∧ e w < e v
    let g : V → Fin (Nat.card V) × Option (Fin 1) := fun v ↦
      if h : P v then (e h.choose, some 0) else (e v, none)
    have hginj : Function.Injective g := fun u v huv ↦ by
      by_cases hu : P u <;> by_cases hv : P v <;> simp only [g, hu, hv, ↓reduceDIte] at huv
      · exact huniq hu.choose_spec.1.symm
          ((e.injective (Prod.mk.inj huv).1) ▸ hv.choose_spec.1.symm)
      · simp at huv
      · simp at huv
      · exact e.injective (Prod.mk.inj huv).1
    refine ⟨Nat.card V, ⟨⟨⟨g, hginj⟩, fun {u v} ↦ ?_⟩⟩⟩
    change (starForest (Nat.card V) 1).Adj (g u) (g v) ↔ G.Adj u v
    constructor
    · intro hadj
      by_cases hu : P u <;> by_cases hv : P v <;>
        simp only [g, hu, hv, ↓reduceDIte, starForest_adj, optionStarGraph_adj] at hadj
      · simp at hadj
      · exact (e.injective hadj.1.symm) ▸ hu.choose_spec.1
      · exact (e.injective hadj.1) ▸ hv.choose_spec.1.symm
      · simp at hadj
    · intro huv
      rcases lt_or_gt_of_ne (e.injective.ne (G.ne_of_adj huv)) with hlt | hgt
      · have hnu : ¬ P u := fun ⟨w, hwu, hwlt⟩ ↦ lt_asymm hlt (huniq hwu huv ▸ hwlt)
        have hpv : P v := ⟨u, huv.symm, hlt⟩
        simp [g, hnu, hpv, huniq hpv.choose_spec.1 huv.symm, starForest_adj, optionStarGraph_adj]
      · have hpu : P u := ⟨v, huv, hgt⟩
        have hnv : ¬ P v := fun ⟨w, hwv, hwlt⟩ ↦ lt_asymm hgt (huniq hwv huv.symm ▸ hwlt)
        simp [g, hpu, hnv, huniq hpu.choose_spec.1 huv, starForest_adj, optionStarGraph_adj]

/-- The chain partition number is unbounded in a hereditary graph class `X` if and only if `X`
contains at least one of the six minimal matching-related classes. -/
theorem thm_cpn {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    (¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      X G → G.chainPartitionNumber ≤ k) ↔
      matchingDegOneClass.Subset X ∨ bipartiteComplMatchingClass.Subset X ∨
        complMatchingClass.Subset X ∨ complBipartiteComplMatchingClass.Subset X ∨
        splitMatchingClass.Subset X ∨ splitBipartiteComplMatchingClass.Subset X := by
  have heq : (∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      X G → G.chainPartitionNumber ≤ k) ↔
      (∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasChainPartitionLE k) :=
    exists_congr fun k ↦
      ⟨fun hk _ _ G hG ↦ (G.chainPartitionNumber_le_iff k).mp (hk G hG),
       fun hk _ _ G hG ↦ (G.chainPartitionNumber_le_iff k).mpr (hk G hG)⟩
  rw [heq, exists_hasChainPartitionLE_iff_avoidsMinimalChainClasses hX,
    avoidsMinimalChainClasses_iff]
  tauto

/-- Every graph class of bounded chain partition number on finite graphs admits an implicit
representation. -/
theorem admitsImplicitRepresentation_of_bounded_chainPartition {X : GraphClass}
    (hX : ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.chainPartitionNumber ≤ k) : AdmitsImplicitRepresentation X := by
  obtain ⟨k, hk⟩ := hX
  obtain ⟨C, hC⟩ := (admitsImplicitRepresentation_iff _).mp
    (admitsImplicitRepresentation_of_hasChainPartitionLE k)
  refine (admitsImplicitRepresentation_iff X).mpr ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨b, dec, hb, hlab⟩ := hC n hn
  exact ⟨b, dec, hb, fun G hG ↦ hlab G ((G.chainPartitionNumber_le_iff k).mp (hk G hG))⟩

/-- Equivalence between two-parameter `(k, p)` and single-parameter `(d, d)` boundedness of
double-star partitions on finite graphs. -/
theorem exists_hasDoubleStarPartitionLE_diag_iff (X : GraphClass) :
    (∃ d : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE d d) ↔
      (∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
        G.HasDoubleStarPartitionLE k p) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, d, hd⟩, fun ⟨k, p, hkp⟩ ↦ ⟨max (max k p) 1, fun _ _ G hG ↦ ?_⟩⟩
  exact ((hkp G hG).mono_right (le_max_left p 1)).mono
    ((le_max_left k p).trans (le_max_left _ 1))
    (max_le ((le_max_right k p).trans (le_max_left _ 1)) (le_max_right _ 1)) (le_max_right p 1)

/-- A hereditary graph class `X` has unbounded double-star partition number if and only if `X`
contains at least one of the ten minimal cluster and star-forest-related classes. -/
theorem thm_dspn {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    (¬ ∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE k p) ↔
      disjCliquesClass.Subset X ∨ complDisjCliquesClass.Subset X ∨
        starForestClass.Subset X ∨ bipartiteComplStarForestClass.Subset X ∨
        complStarForestClass.Subset X ∨ complBipartiteComplStarForestClass.Subset X ∨
        starForestCenterCliqueClass.Subset X ∨ complStarForestCenterCliqueClass.Subset X ∨
        starForestLeafCliqueClass.Subset X ∨ complStarForestLeafCliqueClass.Subset X := by
  rw [exists_hasDoubleStarPartitionLE_iff_avoidsMinimalDoubleStarClasses hX,
    avoidsMinimalDoubleStarClasses_iff]
  tauto

end ChainAndDoubleStar

end Papers.arxiv_2303_04453
