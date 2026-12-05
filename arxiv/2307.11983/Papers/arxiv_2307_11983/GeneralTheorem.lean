module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TutteBerge
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2307_11983.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# General Asymptotic and Exact Bounds for a Matching and Another Graph

This module proves the Tutte–Berge characterization of $M_{s+1}$-free graphs, the general
asymptotic formula and sharpened exact extremal characterization for
$\mathrm{ex}(n, K_r, \{M_{s+1}, F\})$, and the non-monotonicity example $F = C_5$, $r = 3$, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_11983.theorem7_tutteBerge`
- `Papers.arxiv_2307_11983.theorem3_asymptotic_bounds`,
  `Papers.arxiv_2307_11983.theorem3_isBigO`
- `Papers.arxiv_2307_11983.theorem3_exact_and_unique`,
  `Papers.arxiv_2307_11983.theorem3_exact_r_eq_two`
- `Papers.arxiv_2307_11983.remark4_cycleGraph_five`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Sections 1 and 3):
- Theorem 4 (`\label{Thm3}`, `main.tex:123–129`; proof `main.tex:201–256`):
  `theorem3_asymptotic_bounds`, `theorem3_isBigO`, `theorem3_exact_and_unique`,
  `theorem3_exact_r_eq_two`.
- Remark 1 (`main.tex:131–133`): `remark4_cycleGraph_five`.
- Theorem 7 (`\label{Tutte}`, `main.tex:211–217`): `theorem7_tutteBerge`.

## Formalization Notes

For $r \ge 3$, maximizing $\mathcal{N}_{r-1}(H)$ and maximizing $\mathcal{N}_r(H)$ over
$\mathcal{F}[s]$-free $s$-vertex graphs $H$ need not occur simultaneously (`main.tex:126–128`);
`theorem3_exact_and_unique` proves the sharp combined-maximum formula and extremal
characterization, while `Papers/arxiv_2307_11983/Errata.lean` gives a counterexample for $r = 3$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_11983

open Filter Finset SimpleGraph
open scoped Asymptotics

/-! ### 1. Tutte–Berge Characterization and Clique-Counting Helpers -/

section Helpers

/-- Tutte–Berge characterization of $M_{s+1}$-free graphs: a finite simple graph $G$ has no
$(s + 1)$-edge matching if and only if there exists a vertex subset $B$ such that the connected
components $A_1, \dots, A_m$ of $G - B$ satisfy
$|B| + \sum_{i=1}^m \lfloor |A_i| / 2 \rfloor \le s$. -/
theorem theorem7_tutteBerge {V : Type*} [Finite V] (G : SimpleGraph V) (s : ℕ) :
    (matchingGraph (s + 1)).2.Free G ↔
      ∃ (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
        (∀ i, Disjoint B (A i)) ∧ Pairwise (Function.onFun Disjoint A) ∧
        (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
        (∀ i, (G.induce (A i : Set V)).Connected) ∧
        (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
        B.card + ∑ i : Fin m, (A i).card / 2 ≤ s := by
  have := Fintype.ofFinite V
  rw [matchingGraph_free_iff, G.hasMatchingOfSize_iff_le_maxMatchingSize, not_le,
    Nat.lt_succ_iff]
  constructor
  · intro hle
    obtain ⟨B, m, A, hTB⟩ := exists_isTutteBergeOddDecomposition G
    refine ⟨B, m, A, hTB.disjoint_B, hTB.pairwise_disjoint, hTB.cover, hTB.connected,
      hTB.no_cross_adj, ?_⟩
    have hdiv : ∀ i : Fin m, (A i).card / 2 = ((A i).card - 1) / 2 := fun i ↦ by
      rcases hTB.odd_card i with ⟨k, hk⟩
      omega
    simp_rw [hdiv]
    exact hTB.maxMatchingSize_eq.trans_le hle
  · rintro ⟨B, m, A, _, _, hcov, _, hno, hsum⟩
    exact (maxMatchingSize_le_card_add_sum_div_two_of_separated_partition hcov hno).trans hsum

private lemma copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = #(G.cliqueFinset r) := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin r)) =
      r.factorial * #(G.cliqueFinset r) := by
    simpa only [Fintype.card_fin] using G.labelledCopyCount_top (V := Fin r)
  have haut : Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) =
      r.factorial := by
    let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin r))
  rw [hlab, haut] at horb
  exact Nat.mul_left_cancel (Nat.factorial_pos r) horb.symm

private lemma isFamilyFree_coveringFamily_bot {W : Type*} [Fintype W]
    {F : SimpleGraph W} {t : ℕ} (htp : (t : ℕ∞) < minIndepCovering F) :
    IsFamilyFree (coveringFamily F t) (⊥ : SimpleGraph (Fin t)) := by
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ t
  · rw [coveringFamily_of_exists F t hex]
    rintro _ ⟨S, ⟨hScov, hScard⟩, rfl⟩ ⟨f⟩
    let g : Copy (F.induce (S : Set W)) (⊥ : SimpleGraph (Fin t)) :=
      f.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    have hind : F.IsIndepSet (S : Set W) := by
      intro u hu v hv _ hadj
      exact g.toHom.map_adj (show (F.induce (S : Set W)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
    exact not_isCovering_of_lt_minIndepCovering htp ⟨S, ⟨hScov, hind⟩, hScard⟩
  · rw [coveringFamily_of_not_exists F t hex]
    rintro _ rfl ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega

private lemma lt_minIndepCovering_of_common_neighbors {W : Type*} [Fintype W]
    {F : SimpleGraph W} {n : ℕ} {G : SimpleGraph (Fin n)} (hFfree : F.Free G)
    {U A : Finset (Fin n)} (hdisj : Disjoint U A) (hA : Fintype.card W ≤ A.card)
    (hjoin : ∀ u ∈ U, ∀ v ∈ A, G.Adj u v) :
    (U.card : ℕ∞) < minIndepCovering F := by
  classical
  by_contra hnot
  have hle : minIndepCovering F ≤ (U.card : ℕ∞) := not_lt.mp hnot
  have hlt_top : minIndepCovering F < ⊤ := hle.trans_lt (ENat.natCast_lt_top U.card)
  have hbip : F.IsBipartite := (minIndepCovering_lt_top_iff_isBipartite F).mp hlt_top
  obtain ⟨_, S, hSind, hScard_eq⟩ := isIndepCovering_of_isBipartite hbip
  have hScard : S.card ≤ U.card := by
    have hcast : (S.card : ℕ∞) ≤ (U.card : ℕ∞) := by
      rw [hScard_eq, ENat.natCast_toNat hlt_top.ne]
      exact hle
    exact Nat.cast_le.mp hcast
  let Sc : Finset W := Finset.univ \ S
  have hSc_card : Sc.card ≤ A.card := (Finset.card_le_univ Sc).trans hA
  let embU : S ↪ U :=
    ((Fintype.equivFin S).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_coe] using hScard))).trans
      (Fintype.equivFin U).symm.toEmbedding
  let embA : Sc ↪ A :=
    ((Fintype.equivFin Sc).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_coe] using hSc_card))).trans
      (Fintype.equivFin A).symm.toEmbedding
  let f : W → Fin n := fun w ↦
    if hw : w ∈ S then (embU ⟨w, hw⟩).1
    else (embA ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩).1
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (embU.injective (Subtype.ext hxy))
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact (Finset.disjoint_left.mp hdisj (embU ⟨x, hx⟩).2 (hxy ▸ (embA _).2)).elim
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact (Finset.disjoint_left.mp hdisj (hxy ▸ (embU ⟨y, hy⟩).2) (embA _).2).elim
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (embA.injective (Subtype.ext hxy))
  refine hFfree ⟨{ toHom := { toFun := f, map_rel' := fun {x y} hadj ↦ ?_ }, injective' := hfinj }⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact (hSind.2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hadj.ne hadj).elim
  · simp only [f, hx, hy, ↓reduceDIte]
    exact hjoin _ (embU ⟨x, hx⟩).2 _ (embA _).2
  · simp only [f, hx, hy, ↓reduceDIte]
    exact (hjoin _ (embU ⟨y, hy⟩).2 _ (embA _).2).symm
  · rcases isCovering_iff.mp hSind.1 hadj with hx' | hy'
    · exact (hx hx').elim
    · exact (hy hy').elim

private lemma isFamilyFree_induce_of_common_neighbors {W : Type*} [Fintype W]
    {F : SimpleGraph W} {n : ℕ} {G : SimpleGraph (Fin n)} (hFfree : F.Free G)
    {U A : Finset (Fin n)} (hdisj : Disjoint U A) (hA : Fintype.card W ≤ A.card)
    (hjoin : ∀ u ∈ U, ∀ v ∈ A, G.Adj u v) :
    IsFamilyFree (coveringFamily F U.card) (G.induce (U : Set (Fin n))) := by
  classical
  intro K hK ⟨g⟩
  by_cases hex : ∃ S : Finset W, IsCovering F S ∧ S.card ≤ U.card
  · rw [coveringFamily_of_exists F U.card hex] at hK
    rcases hK with ⟨S, ⟨hScov, _⟩, rfl⟩
    let g' : Copy (F.induce (S : Set W)) (G.induce (U : Set (Fin n))) :=
      g.comp (toFinGraphIso (F.induce (S : Set W))).toCopy
    let Sc : Finset W := Finset.univ \ S
    have hSc_card : Sc.card ≤ A.card := (Finset.card_le_univ Sc).trans hA
    let embA : Sc ↪ A :=
      ((Fintype.equivFin Sc).toEmbedding.trans
        (Fin.castLEEmb (by simpa [Fintype.card_coe] using hSc_card))).trans
        (Fintype.equivFin A).symm.toEmbedding
    let f : W → Fin n := fun w ↦
      if hw : w ∈ S then (g' ⟨w, hw⟩).1
      else (embA ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩).1
    have hfinj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (g'.injective (Subtype.ext hxy))
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact (Finset.disjoint_left.mp hdisj (g' ⟨x, hx⟩).2 (hxy ▸ (embA _).2)).elim
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact (Finset.disjoint_left.mp hdisj (hxy ▸ (g' ⟨y, hy⟩).2) (embA _).2).elim
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (embA.injective (Subtype.ext hxy))
    refine hFfree
      ⟨{ toHom := { toFun := f, map_rel' := fun {x y} hadj ↦ ?_ }, injective' := hfinj }⟩
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [f, hx, hy, ↓reduceDIte]
      exact g'.toHom.map_adj (show (F.induce (S : Set W)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)
    · simp only [f, hx, hy, ↓reduceDIte]
      exact hjoin _ (g' ⟨x, hx⟩).2 _ (embA _).2
    · simp only [f, hx, hy, ↓reduceDIte]
      exact (hjoin _ (g' ⟨y, hy⟩).2 _ (embA _).2).symm
    · rcases isCovering_iff.mp hScov hadj with hx' | hy'
      · exact (hx hx').elim
      · exact (hy hy').elim
  · rw [coveringFamily_of_not_exists F U.card hex] at hK
    rcases hK with rfl
    have hle := Fintype.card_le_of_injective g g.injective
    have hcardU : Fintype.card (U : Set (Fin n)) = U.card := Fintype.card_coe U
    simp only [Fintype.card_fin] at hle
    omega

private noncomputable def neighborInB {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact B.filter fun b ↦ G.Adj v b

private noncomputable def commonNeighborSet {n : ℕ} (G : SimpleGraph (Fin n))
    (B U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (Finset.univ \ B).filter fun v ↦ neighborInB G B v = U

private noncomputable def largeCommonNeighborSets {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (m : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact B.powerset.filter fun U ↦ m ≤ (commonNeighborSet G B U).card

private def upperConst {W : Type*} [Fintype W] (_F : SimpleGraph W) (s r : ℕ) : ℕ :=
  s.choose r + (3 * s).choose r + 2 ^ s * (Fintype.card W * s.choose (r - 1))

private lemma sum_card_commonNeighborSet {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    ∑ U ∈ B.powerset, (commonNeighborSet G B U).card = n - B.card := by
  classical
  have h1 : (Finset.univ \ B).card =
      ∑ U ∈ B.powerset,
        ((Finset.univ \ B).filter fun v ↦ neighborInB G B v = U).card :=
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ B) (t := B.powerset)
      (f := neighborInB G B) fun v _ ↦ by
        rw [Finset.mem_coe, Finset.mem_powerset]
        exact Finset.filter_subset (fun b ↦ G.Adj v b) B
  have h2 : ∀ U : Finset (Fin n),
      ((Finset.univ \ B).filter fun v ↦ neighborInB G B v = U) = commonNeighborSet G B U := by
    intro U; ext v; simp [commonNeighborSet]
  simp_rw [h2] at h1
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

private lemma exists_tutteBerge_clique_bound {W : Type*} [Fintype W] (F : SimpleGraph W)
    {s r n : ℕ} (_hr : 2 ≤ r) {G : SimpleGraph (Fin n)}
    (hG : IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G) :
    ∃ B : Finset (Fin n),
      (B.card = s → ∀ u ∉ B, ∀ v ∉ B, ¬ G.Adj u v) ∧ B.card ≤ s ∧
      (∀ U ∈ largeCommonNeighborSets G B (Fintype.card W),
        U.card < s + 1 ∧ (U.card : ℕ∞) < minIndepCovering F ∧
        IsFamilyFree (coveringFamily F U.card) (G.induce (U : Set (Fin n)))) ∧
      G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
        (∑ U ∈ largeCommonNeighborSets G B (Fintype.card W),
          (commonNeighborSet G B U).card *
            familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
              (coveringFamily F U.card)) + upperConst F s r := by
  classical
  obtain ⟨hMfree, hFfreeFin⟩ := (isFamilyFree_pair _ _ G).mp hG
  have hFfree : F.Free G := (free_congr (toFinGraphIso F) .refl).mpr hFfreeFin
  have hnoM : ¬ G.HasMatchingOfSize (s + 1) :=
    (matchingGraph_free_iff G (s + 1)).mp hMfree
  have hmax_le : G.maxMatchingSize ≤ s := by
    by_contra hlt
    exact hnoM ((G.hasMatchingOfSize_iff_le_maxMatchingSize).mpr (by omega))
  obtain ⟨B, m, A, hTB⟩ := exists_isTutteBergeOddDecomposition G
  have hBcap : B.card + ∑ i : Fin m, ((A i).card - 1) / 2 ≤ s := by
    rw [hTB.maxMatchingSize_eq]
    exact hmax_le
  have hBcard : B.card ≤ s := by omega
  have hB_indep : B.card = s → ∀ u ∉ B, ∀ v ∉ B, ¬ G.Adj u v := by
    intro hB_eq_s u huB v hvB hadj
    have hsum0 : ∑ i : Fin m, ((A i).card - 1) / 2 = 0 := by omega
    obtain ⟨i, hui⟩ := (hTB.cover u).resolve_left huB
    obtain ⟨j, hvj⟩ := (hTB.cover v).resolve_left hvB
    have hij : i = j := by_contra fun hne ↦ hTB.no_cross_adj hne hui hvj hadj
    have hvi : v ∈ A i := hij ▸ hvj
    have hcard_ge2 : 2 ≤ (A i).card :=
      Finset.one_lt_card.mpr ⟨u, hui, v, hvi, G.ne_of_adj hadj⟩
    have hterm0 : ((A i).card - 1) / 2 = 0 :=
      Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    rcases hTB.odd_card i with ⟨k, hk⟩
    omega
  let nonIsoIdx : Finset (Fin m) := Finset.univ.filter fun i ↦ 2 ≤ (A i).card
  let Y : Finset (Fin n) := B ∪ nonIsoIdx.biUnion A
  have hYcard : Y.card ≤ 3 * s := by
    have hsum_nonIso : ∑ i ∈ nonIsoIdx, (A i).card ≤ 3 * ∑ i : Fin m, ((A i).card - 1) / 2 := by
      calc
        ∑ i ∈ nonIsoIdx, (A i).card
          ≤ ∑ i ∈ nonIsoIdx, 3 * (((A i).card - 1) / 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hge2 : 2 ≤ (A i).card := (Finset.mem_filter.mp hi).2
            rcases hTB.odd_card i with ⟨k, hk⟩
            omega
        _ = 3 * ∑ i ∈ nonIsoIdx, ((A i).card - 1) / 2 := by
            rw [Finset.mul_sum]
        _ ≤ 3 * ∑ i : Fin m, ((A i).card - 1) / 2 := by
            exact Nat.mul_le_mul_left 3
              (Finset.sum_le_sum_of_subset (Finset.subset_univ nonIsoIdx))
    have hbiU : (nonIsoIdx.biUnion A).card ≤ ∑ i ∈ nonIsoIdx, (A i).card :=
      Finset.card_biUnion_le
    have hunion : Y.card ≤ B.card + (nonIsoIdx.biUnion A).card := Finset.card_union_le _ _
    omega
  let R := largeCommonNeighborSets G B (Fintype.card W)
  let Q := B.powerset.filter fun U ↦ ¬ Fintype.card W ≤ (commonNeighborSet G B U).card
  have hA_disj : ∀ U ∈ B.powerset, Disjoint U (commonNeighborSet G B U) := by
    intro U hUpow
    rw [Finset.disjoint_left]
    intro u huU huA
    simp only [commonNeighborSet, Finset.mem_filter, Finset.mem_sdiff] at huA
    exact huA.1.2 (Finset.mem_powerset.mp hUpow huU)
  have hA_join : ∀ U : Finset (Fin n),
      ∀ u ∈ U, ∀ v ∈ commonNeighborSet G B U, G.Adj u v := by
    intro U u huU v hvA
    have hvA' : v ∈ Finset.univ \ B ∧ neighborInB G B v = U := by
      simpa [commonNeighborSet] using hvA
    have huB : u ∈ neighborInB G B v := hvA'.2.symm ▸ huU
    simp only [neighborInB, Finset.mem_filter] at huB
    exact huB.2.symm
  have hR_props : ∀ U ∈ R, U.card < s + 1 ∧ (U.card : ℕ∞) < minIndepCovering F ∧
      IsFamilyFree (coveringFamily F U.card) (G.induce (U : Set (Fin n))) := by
    intro U hUR
    have hUR' : U ∈ B.powerset ∧ Fintype.card W ≤ (commonNeighborSet G B U).card := by
      simpa [R, largeCommonNeighborSets] using hUR
    have hU_le : U.card ≤ s := (Finset.card_le_card (Finset.mem_powerset.mp hUR'.1)).trans hBcard
    exact ⟨by omega,
      lt_minIndepCovering_of_common_neighbors hFfree (hA_disj U hUR'.1) hUR'.2 (hA_join U),
      isFamilyFree_induce_of_common_neighbors hFfree (hA_disj U hUR'.1) hUR'.2 (hA_join U)⟩
  let K0 := (G.cliqueFinset r).filter fun C ↦ #(C \ B) = 0
  let K1 := (G.cliqueFinset r).filter fun C ↦ #(C \ B) = 1
  let K2 := (G.cliqueFinset r).filter fun C ↦ 2 ≤ #(C \ B)
  have hK_part : #(G.cliqueFinset r) = K0.card + K1.card + K2.card := by
    have h1 : K0.card + (K1.card + K2.card) = #(G.cliqueFinset r) := by
      rw [← Finset.card_filter_add_card_filter_not (fun C ↦ #(C \ B) = 0) (s := G.cliqueFinset r)]
      congr 1
      have h2 :
          ((G.cliqueFinset r).filter fun C ↦ ¬ #(C \ B) = 0) = K1 ∪ K2 := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_union, K1, K2]
        constructor
        · intro ⟨hC, hne⟩
          by_cases h1 : #(C \ B) = 1
          · exact Or.inl ⟨hC, h1⟩
          · exact Or.inr ⟨hC, by omega⟩
        · rintro (⟨hC, h1⟩ | ⟨hC, h2'⟩)
          · exact ⟨hC, by omega⟩
          · exact ⟨hC, by omega⟩
      have hdisj12 : Disjoint K1 K2 := by
        rw [Finset.disjoint_left]
        intro C hC1 hC2
        have h1 := (Finset.mem_filter.mp hC1).2
        have h2 := (Finset.mem_filter.mp hC2).2
        omega
      rw [h2, Finset.card_union_of_disjoint hdisj12]
    omega
  have hK0_le : K0.card ≤ s.choose r := by
    have hsub : K0 ⊆ B.powersetCard r := by
      intro C hC
      obtain ⟨hCr, h0⟩ := Finset.mem_filter.mp hC
      obtain ⟨_, hcard⟩ := mem_cliqueFinset_iff.mp hCr
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0), hcard⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_powersetCard r B).le.trans (Nat.choose_le_choose r hBcard))
  have hK2_le : K2.card ≤ (3 * s).choose r := by
    have hsub : K2 ⊆ Y.powersetCard r := by
      intro C hC
      obtain ⟨hCr, h2⟩ := Finset.mem_filter.mp hC
      obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hCr
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hzC ↦ ?_, hcard⟩
      by_cases hzB : z ∈ B
      · exact Finset.mem_union_left _ hzB
      · refine Finset.mem_union_right _ ?_
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < #(C \ B) by omega)
        have haC : a ∈ C := (Finset.mem_sdiff.mp ha).1
        have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
        have hbC : b ∈ C := (Finset.mem_sdiff.mp hb).1
        have hbB : b ∉ B := (Finset.mem_sdiff.mp hb).2
        obtain ⟨w, hwC, hwB, hwz⟩ : ∃ w ∈ C, w ∉ B ∧ w ≠ z := by
          by_cases haz : a = z
          · exact ⟨b, hbC, hbB, fun hbz ↦ hab (haz.trans hbz.symm)⟩
          · exact ⟨a, haC, haB, haz⟩
        have hadj : G.Adj z w := hclq hzC hwC hwz.symm
        obtain ⟨i, hzi⟩ := (hTB.cover z).resolve_left hzB
        obtain ⟨j, hwj⟩ := (hTB.cover w).resolve_left hwB
        have hij : i = j := by_contra fun hne ↦ hTB.no_cross_adj hne hzi hwj hadj
        have hwi : w ∈ A i := hij ▸ hwj
        have hge2 : 2 ≤ (A i).card :=
          Finset.one_lt_card.mpr ⟨z, hzi, w, hwi, hwz.symm⟩
        exact Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge2⟩, hzi⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_powersetCard r Y).le.trans (Nat.choose_le_choose r hYcard))
  have hK1_le : K1.card ≤
      ∑ U ∈ B.powerset,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1)) := by
    let Target := Σ U : B.powerset,
      (commonNeighborSet G B U.1) × ((G.induce (U.1 : Set (Fin n))).cliqueFinset (r - 1))
    have hex_v : ∀ C ∈ K1, ∃ v : Fin n, C \ B = {v} := fun C hC ↦
      Finset.card_eq_one.mp (Finset.mem_filter.mp hC).2
    let vOf : K1 → Fin n := fun C ↦ Classical.choose (hex_v C.1 C.2)
    have hvOf_spec : ∀ C : K1, C.1 \ B = {vOf C} := fun C ↦ Classical.choose_spec (hex_v C.1 C.2)
    have hvOf_mem_sdiff : ∀ C : K1, vOf C ∈ C.1 \ B := fun C ↦ by
      rw [hvOf_spec C]; exact Finset.mem_singleton_self _
    have hvOf_mem_VB : ∀ C : K1, vOf C ∈ Finset.univ \ B := fun C ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hvOf_mem_sdiff C)).2⟩
    let UOf : K1 → B.powerset := fun C ↦
      ⟨neighborInB G B (vOf C), Finset.mem_powerset.mpr (by
        simp only [neighborInB]; exact Finset.filter_subset _ _)⟩
    have hvOf_mem_A : ∀ C : K1, vOf C ∈ commonNeighborSet G B (UOf C).1 := fun C ↦ by
      simpa [commonNeighborSet, UOf] using hvOf_mem_VB C
    have hCB_sub_U : ∀ C : K1, C.1 ∩ B ⊆ (UOf C).1 := by
      intro C b hb
      obtain ⟨hbC, hbB⟩ := Finset.mem_inter.mp hb
      have hvC : vOf C ∈ C.1 := (Finset.mem_sdiff.mp (hvOf_mem_sdiff C)).1
      have hvnotB : vOf C ∉ B := (Finset.mem_sdiff.mp (hvOf_mem_sdiff C)).2
      have hvb : vOf C ≠ b := fun h ↦ hvnotB (h ▸ hbB)
      have hclq := (mem_cliqueFinset_iff.mp (Finset.mem_filter.mp C.2).1).1
      simp only [UOf, neighborInB, Finset.mem_filter]
      exact ⟨hbB, hclq hvC hbC hvb⟩
    let C'Of : ∀ C : K1, Finset (UOf C).1 := fun C ↦
      (C.1 ∩ B).preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
    have hC'Of_map : ∀ C : K1,
        (C'Of C).map ⟨Subtype.val, Subtype.val_injective⟩ = C.1 ∩ B := by
      intro C
      ext x
      simp only [C'Of, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hCB_sub_U C hx⟩, hx, rfl⟩⟩
    have hC'Of_mem : ∀ C : K1,
        C'Of C ∈ (G.induce ((UOf C).1 : Set (Fin n))).cliqueFinset (r - 1) := by
      intro C
      obtain ⟨hCr, h1⟩ := Finset.mem_filter.mp C.2
      obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hCr
      rw [mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · have hxCB : x.1 ∈ C.1 ∩ B := Finset.mem_preimage.mp hx
        have hyCB : y.1 ∈ C.1 ∩ B := Finset.mem_preimage.mp hy
        exact hclq (Finset.mem_inter.mp hxCB).1 (Finset.mem_inter.mp hyCB).1
          (Subtype.coe_ne_coe.mpr hxy)
      · have hpartC := Finset.card_sdiff_add_card_inter C.1 B
        have hmap_card : (C'Of C).card = (C.1 ∩ B).card := by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hC'Of_map C]
        omega
    let g : K1 → Target := fun C ↦ ⟨UOf C, ⟨vOf C, hvOf_mem_A C⟩, ⟨C'Of C, hC'Of_mem C⟩⟩
    have hginj : Function.Injective g := by
      intro C₁ C₂ heq
      have hrecon : ∀ C : K1,
          C.1 = insert (vOf C) ((C'Of C).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro C
        rw [hC'Of_map C, ← Finset.singleton_union, ← hvOf_spec C, Finset.sdiff_union_inter]
      have hveq : vOf C₁ = vOf C₂ :=
        congrArg (fun z : Target ↦ z.2.1.1) heq
      have hC'eq : ((C'Of C₁).map ⟨Subtype.val, Subtype.val_injective⟩) =
          ((C'Of C₂).map ⟨Subtype.val, Subtype.val_injective⟩) :=
        congrArg (fun z : Target ↦ (z.2.2.1).map ⟨Subtype.val, Subtype.val_injective⟩) heq
      apply Subtype.ext
      rw [hrecon C₁, hrecon C₂, hveq, hC'eq]
    have hcard_le := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_coe, Fintype.card_sigma] at hcard_le
    refine hcard_le.trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort B.powerset
      (fun U ↦ (commonNeighborSet G B U).card *
        #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1)))]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [Fintype.card_prod, Fintype.card_coe]
  have hsplit_pow :
      (∑ U ∈ B.powerset,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1))) =
      (∑ U ∈ R,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1))) +
      (∑ U ∈ Q,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1))) := by
    have hRQ : ∀ U : Finset (Fin n),
        (U ∈ R ↔ U ∈ B.powerset ∧ Fintype.card W ≤ (commonNeighborSet G B U).card) := by
      intro U; simp [R, largeCommonNeighborSets]
    have heqR : R = B.powerset.filter fun U ↦ Fintype.card W ≤ (commonNeighborSet G B U).card := by
      ext U; rw [hRQ, Finset.mem_filter]
    rw [heqR]
    exact (Finset.sum_filter_add_sum_filter_not B.powerset _ _).symm
  have hQ_le :
      (∑ U ∈ Q,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1))) ≤
      2 ^ s * (Fintype.card W * s.choose (r - 1)) := by
    calc
      (∑ U ∈ Q,
          (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1)))
        ≤ ∑ _U ∈ Q, Fintype.card W * s.choose (r - 1) := by
          refine Finset.sum_le_sum fun U hUQ ↦ ?_
          obtain ⟨hUpow, hnot⟩ := Finset.mem_filter.mp hUQ
          have hU_le : U.card ≤ s :=
            (Finset.card_le_card (Finset.mem_powerset.mp hUpow)).trans hBcard
          have hclq_le : #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1)) ≤
              s.choose (r - 1) := by
            have h1 : #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1)) ≤
                U.card.choose (r - 1) := by
              have hsub : (G.induce (U : Set (Fin n))).cliqueFinset (r - 1) ⊆
                  (Finset.univ : Finset U).powersetCard (r - 1) := fun C hC ↦
                Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ C, (mem_cliqueFinset_iff.mp hC).2⟩
              exact (Finset.card_le_card hsub).trans (by simp)
            exact h1.trans (Nat.choose_le_choose (r - 1) hU_le)
          exact Nat.mul_le_mul (by omega) hclq_le
      _ = Q.card * (Fintype.card W * s.choose (r - 1)) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ s * (Fintype.card W * s.choose (r - 1)) := by
          have hQcard : Q.card ≤ 2 ^ s :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans
              (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by omega) hBcard)
          exact Nat.mul_le_mul_right _ hQcard
  have hR_le :
      (∑ U ∈ R,
        (commonNeighborSet G B U).card * #((G.induce (U : Set (Fin n))).cliqueFinset (r - 1))) ≤
      ∑ U ∈ R, (commonNeighborSet G B U).card *
        familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
          (coveringFamily F U.card) := by
    refine Finset.sum_le_sum fun U hUR ↦ Nat.mul_le_mul_left _ ?_
    rw [← copyCount_top_fin_eq_card_cliqueFinset]
    exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_coe U) (hR_props U hUR).2.2
  refine ⟨B, hB_indep, hBcard, hR_props, ?_⟩
  rw [copyCount_top_fin_eq_card_cliqueFinset, hK_part]
  dsimp only [upperConst, R] at *
  omega

end Helpers

/-! ### 2. Asymptotic Formula for $\mathrm{ex}(n, K_r, \{M_{s+1}, F\})$ -/

section AsymptoticBounds

/-- Asymptotic upper and lower bounds for $\mathrm{ex}(n, K_r, \{M_{s+1}, F\})$: when
$t < \min\{s + 1, p(F)\}$ maximizes $\mathrm{ex}(p, K_{r-1}, \mathcal{F}[p])$, there is a
constant $C$ independent of $n$ such that
$\mathrm{ex}(t, K_{r-1}, \mathcal{F}[t])(n - t) \le \mathrm{ex}(n, K_r, \{M_{s+1}, F\}) \le
\mathrm{ex}(t, K_{r-1}, \mathcal{F}[t]) n + C$. -/
theorem theorem3_asymptotic_bounds {W : Type*} [Fintype W] (F : SimpleGraph W) {s r t : ℕ}
    (hr : 2 ≤ r) (hts : t < s + 1) (htp : (t : ℕ∞) < minIndepCovering F)
    (htmax : ∀ p : ℕ, p < s + 1 → (p : ℕ∞) < minIndepCovering F →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) ≤
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t)) :
    ∃ C : ℕ,
      (∀ n : ℕ, t + Fintype.card W ≤ n →
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t) *
          (n - t) ≤
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F}) ∧
      (∀ n : ℕ,
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F} ≤
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t) *
          n + C) := by
  classical
  refine ⟨upperConst F s r, ?_, ?_⟩
  · intro n hn
    obtain ⟨H₀, hH₀_free, hH₀_cnt⟩ := exists_isFamilyFree_copyCount_eq
      (H := (⊤ : SimpleGraph (Fin (r - 1))))
      ⟨(⊥ : SimpleGraph (Fin t)), isFamilyFree_coveringFamily_bot htp⟩
    have hlow := lower_bound_familyGeneralizedExtremalNumber_joinEmptyGraph
      (s := t) F hr hn hH₀_free
    have hanti :
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (t + 1), toFinGraph F} ≤
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F} := by
      rw [familyGeneralizedExtremalNumber_le_iff]
      intro G hG
      obtain ⟨hMt, hF⟩ := (isFamilyFree_pair _ _ G).mp hG
      have hMs : (matchingGraph (s + 1)).2.Free G := by
        rw [matchingGraph_free_iff] at hMt ⊢
        rw [G.hasMatchingOfSize_iff_le_maxMatchingSize] at hMt ⊢
        omega
      exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin n)
        ((isFamilyFree_pair _ _ G).mpr ⟨hMs, hF⟩)
    rw [hH₀_cnt] at hlow
    omega
  · intro n
    rw [familyGeneralizedExtremalNumber_le_iff]
    intro G hG
    obtain ⟨B, _, _, hR_props, hG_le⟩ := exists_tutteBerge_clique_bound F hr hG
    let R := largeCommonNeighborSets G B (Fintype.card W)
    let M_t :=
      familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t)
    have hsum_R :
        (∑ U ∈ R, (commonNeighborSet G B U).card *
          familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
            (coveringFamily F U.card)) ≤ M_t * n := by
      calc
        (∑ U ∈ R, (commonNeighborSet G B U).card *
            familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
              (coveringFamily F U.card))
          ≤ ∑ U ∈ R, (commonNeighborSet G B U).card * M_t := by
            refine Finset.sum_le_sum fun U hUR ↦ Nat.mul_le_mul_left _ ?_
            obtain ⟨hUs, hUp, _⟩ := hR_props U hUR
            exact htmax U.card hUs hUp
        _ = (∑ U ∈ R, (commonNeighborSet G B U).card) * M_t := (Finset.sum_mul R _ M_t).symm
        _ ≤ (∑ U ∈ B.powerset, (commonNeighborSet G B U).card) * M_t := by
            refine Nat.mul_le_mul_right M_t (Finset.sum_le_sum_of_subset fun U hU ↦ ?_)
            simp only [R, largeCommonNeighborSets, Finset.mem_filter] at hU
            exact hU.1
        _ = (n - B.card) * M_t := by rw [sum_card_commonNeighborSet]
        _ ≤ M_t * n := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left M_t (Nat.sub_le n B.card)
    exact hG_le.trans (Nat.add_le_add_right hsum_R _)

/-- Big-$O$ asymptotic form of the general bound:
$\mathrm{ex}(n, K_r, \{M_{s+1}, F\}) - \mathrm{ex}(t, K_{r-1}, \mathcal{F}[t]) n = O(1)$ as
$n \to \infty$. -/
theorem theorem3_isBigO {W : Type*} [Fintype W] (F : SimpleGraph W) {s r t : ℕ}
    (hr : 2 ≤ r) (hts : t < s + 1) (htp : (t : ℕ∞) < minIndepCovering F)
    (htmax : ∀ p : ℕ, p < s + 1 → (p : ℕ∞) < minIndepCovering F →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) ≤
        familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t)) :
    (fun n : ℕ ↦
      (familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} : ℝ) -
      (familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1)))
        (coveringFamily F t) : ℝ) * (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hlow, hhigh⟩ := theorem3_asymptotic_bounds F hr hts htp htmax
  let M_t :=
    familyGeneralizedExtremalNumber t (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F t)
  refine Asymptotics.IsBigO.of_bound ((M_t * t + C : ℕ) : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨t + Fintype.card W, fun n hn ↦ ?_⟩
  have h1 : (M_t : ℝ) * ((n : ℝ) - (t : ℝ)) ≤
      (familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} : ℝ) := by
    have hcast : ((M_t * (n - t) : ℕ) : ℝ) ≤
        (familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F} : ℝ) :=
      Nat.cast_le.mpr (hlow n hn)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : t ≤ n)] at hcast
    exact hcast
  have h2 : (familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} : ℝ) ≤
      (M_t : ℝ) * (n : ℝ) + (C : ℝ) := by
    have hcast : (familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F} : ℝ) ≤
        ((M_t * n + C : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hhigh n)
    rw [Nat.cast_add, Nat.cast_mul] at hcast
    exact hcast
  have hpos : (0 : ℝ) ≤ (M_t : ℝ) * (t : ℝ) :=
    mul_nonneg (Nat.cast_nonneg M_t) (Nat.cast_nonneg t)
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  push_cast
  dsimp only [M_t] at *
  constructor <;> linarith

end AsymptoticBounds

/-! ### 3. Exact Formula and Extremal Characterization when $p(F) \ge s + 1$ -/

section ExactAndUnique

private lemma spanning_subgraph_clique_eq_imp_iso {s n r : ℕ} (hr : 2 ≤ r) (_hsn : s ≤ n)
    {H : SimpleGraph (Fin s)} {G : SimpleGraph (Fin n)} (e : Fin n ≃ Fin s ⊕ Fin (n - s))
    (hle : G ≤ (joinEmptyGraph H n).comap e)
    (hagree_inl : ∀ (x y : Fin n) (u v : Fin s),
      e x = Sum.inl u → e y = Sum.inl v → (G.Adj x y ↔ H.Adj u v))
    (hcnt : G.copyCount (⊤ : SimpleGraph (Fin r)) =
      (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)))
    (hclq_cover : ∀ u : Fin s, ∃ C : Finset (Fin s), H.IsNClique (r - 1) C ∧ u ∈ C) :
    Nonempty (G ≃g joinEmptyGraph H n) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  let G' : SimpleGraph (Fin n) := (joinEmptyGraph H n).comap e
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  let isoG' : G' ≃g joinEmptyGraph H n :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hcntG' : G.copyCount (⊤ : SimpleGraph (Fin r)) =
      G'.copyCount (⊤ : SimpleGraph (Fin r)) :=
    hcnt.trans (copyCount_iso_congr isoG'.symm .refl)
  rw [copyCount_top_fin_eq_card_cliqueFinset, copyCount_top_fin_eq_card_cliqueFinset] at hcntG'
  have hsub : G.cliqueFinset r ⊆ G'.cliqueFinset r := by
    intro K hK
    obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
    exact mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy ↦ hle (hclq hx hy hxy), hcard⟩
  have hclq_eq : G.cliqueFinset r = G'.cliqueFinset r :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hG_eq : G = G' := by
    refine le_antisymm hle fun x y hadj' ↦ ?_
    have hadj_join : (joinEmptyGraph H n).Adj (e x) (e y) := hadj'
    have step_inl_inr : ∀ (a b : Fin n) (u : Fin s) (w : Fin (n - s)),
        e a = Sum.inl u → e b = Sum.inr w → G.Adj a b := by
      intro a b u w ha hb
      obtain ⟨C, ⟨hCclq, hCcard⟩, huC⟩ := hclq_cover u
      let embL : Fin s ↪ Fin n :=
        ⟨fun z ↦ e.symm (Sum.inl z), fun z₁ z₂ h ↦ Sum.inl.inj (e.symm.injective h)⟩
      let K : Finset (Fin n) := insert b (C.map embL)
      have hb_notMem : b ∉ C.map embL := by
        simp only [Finset.mem_map, embL]
        rintro ⟨z, _, hzb⟩
        have h1 : e (e.symm (Sum.inl z)) = e b := congrArg e hzb
        rw [e.apply_symm_apply, hb] at h1
        cases h1
      have hKG' : K ∈ G'.cliqueFinset r := by
        rw [mem_cliqueFinset_iff]
        refine ⟨?_, ?_⟩
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with hp_eq | hp' <;>
            rcases Finset.mem_insert.mp hq with hq_eq | hq'
          · exact (hpq (hp_eq.trans hq_eq.symm)).elim
          · rcases Finset.mem_map.mp hq' with ⟨z, _, hqz⟩
            rw [hp_eq, ← hqz]
            change (joinEmptyGraph H n).Adj (e b) (e (e.symm (Sum.inl z)))
            rw [hb, e.apply_symm_apply]
            exact joinEmptyGraph_adj_inr_inl w z
          · rcases Finset.mem_map.mp hp' with ⟨z, _, hpz⟩
            rw [hq_eq, ← hpz]
            change (joinEmptyGraph H n).Adj (e (e.symm (Sum.inl z))) (e b)
            rw [hb, e.apply_symm_apply]
            exact joinEmptyGraph_adj_inl_inr z w
          · rcases Finset.mem_map.mp hp' with ⟨z₁, hz₁, hpz₁⟩
            rcases Finset.mem_map.mp hq' with ⟨z₂, hz₂, hqz₂⟩
            rw [← hpz₁, ← hqz₂]
            change (joinEmptyGraph H n).Adj (e (e.symm (Sum.inl z₁))) (e (e.symm (Sum.inl z₂)))
            rw [e.apply_symm_apply, e.apply_symm_apply]
            exact hCclq hz₁ hz₂ (fun h ↦ hpq (hpz₁.symm.trans ((congrArg embL h).trans hqz₂)))
        · change #(insert b (C.map embL)) = r
          rw [Finset.card_insert_of_notMem hb_notMem, Finset.card_map, hCcard]
          omega
      rw [← hclq_eq, mem_cliqueFinset_iff] at hKG'
      have haK : a ∈ K := by
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, huC, ?_⟩)
        change e.symm (Sum.inl u) = a
        exact e.injective (by rw [e.apply_symm_apply, ha])
      have hbK : b ∈ K := Finset.mem_insert_self _ _
      have hab : a ≠ b := fun h ↦ by rw [h, hb] at ha; cases ha
      exact hKG'.1 haK hbK hab
    cases hex : e x with
    | inl u =>
      cases hey : e y with
      | inl v =>
        rw [hex, hey] at hadj_join
        exact (hagree_inl x y u v hex hey).mpr hadj_join
      | inr w => exact step_inl_inr x y u w hex hey
    | inr w =>
      cases hey : e y with
      | inl u => exact (step_inl_inr y x u w hey hex).symm
      | inr w' =>
        rw [hex, hey] at hadj_join
        exact (joinEmptyGraph_adj_inr w w' hadj_join).elim
  exact ⟨hG_eq ▸ isoG'⟩

/-- Exact formula and extremal characterization for $\mathrm{ex}(n, K_r, \{M_{s+1}, F\})$ when
$p(F) \ge s + 1$ and $\mathrm{ex}(p, K_{r-1}, \mathcal{F}[p])$ attains its strict maximum on
$p \le s$ at $p = s$. Every extremal graph is a spanning subgraph of $G(n, s, H)$ for an
$\mathcal{F}[s]$-free graph $H$ on $s$ vertices with the exact same $K_r$-count, and equals
$G(n, s, H)$ whenever every vertex of $H$ lies in a $K_{r-1}$. -/
theorem theorem3_exact_and_unique {W : Type*} [Fintype W] (F : SimpleGraph W) {s r : ℕ}
    (hr : 2 ≤ r) (hsp : ((s + 1 : ℕ) : ℕ∞) ≤ minIndepCovering F)
    (hsmax : ∀ p : ℕ, p < s →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) <
        familyGeneralizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F s)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph (s + 1), toFinGraph F} =
      sSup {k : ℕ | ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
        H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin r)) = k} ∧
      ∀ G : SimpleGraph (Fin n),
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        G.copyCount (⊤ : SimpleGraph (Fin r)) =
          familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
            {matchingGraph (s + 1), toFinGraph F} →
        ∃ H : SimpleGraph (Fin s),
          IsFamilyFree (coveringFamily F s) H ∧
          ∃ e : Fin n ≃ Fin s ⊕ Fin (n - s),
            G ≤ (joinEmptyGraph H n).comap e ∧
            ((∀ u : Fin s, ∃ C : Finset (Fin s), H.IsNClique (r - 1) C ∧ u ∈ C) →
              Nonempty (G ≃g joinEmptyGraph H n)) := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨0, fun n _ ↦ ?_⟩
    have hbot_free : IsFamilyFree (coveringFamily F 0) (⊥ : SimpleGraph (Fin 0)) :=
      isFamilyFree_coveringFamily_bot (lt_of_lt_of_le (by simp) hsp)
    have hH0_uniq : ∀ H : SimpleGraph (Fin 0), H = ⊥ := fun H ↦ by
      ext u; exact u.elim0
    have hcnt0_r1 : (⊥ : SimpleGraph (Fin 0)).copyCount (⊤ : SimpleGraph (Fin (r - 1))) = 0 := by
      rw [copyCount_top_fin_eq_card_cliqueFinset]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have hcard := (mem_cliqueFinset_iff.mp hC).2
      have hle : C.card ≤ 0 := by simpa using Finset.card_le_univ C
      omega
    have hcnt0_r : (⊥ : SimpleGraph (Fin 0)).copyCount (⊤ : SimpleGraph (Fin r)) = 0 := by
      rw [copyCount_top_fin_eq_card_cliqueFinset]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have hcard := (mem_cliqueFinset_iff.mp hC).2
      have hle : C.card ≤ 0 := by simpa using Finset.card_le_univ C
      omega
    have hG_bot : ∀ G : SimpleGraph (Fin n),
        IsFamilyFree {matchingGraph 1, toFinGraph F} G → G = ⊥ := by
      intro G hG
      obtain ⟨hM1, _⟩ := (isFamilyFree_pair _ _ G).mp hG
      have hno1 := (matchingGraph_free_iff G 1).mp hM1
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      refine hno1 ⟨{s(u, v)}, ⟨?_, ?_⟩, Finset.card_singleton _⟩
      · intro e he
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at he
        subst he
        exact G.mem_edgeSet.mpr huv
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
        exact (hne (he₁.trans he₂.symm)).elim
    have hset_eq :
        {k : ℕ | ∃ H : SimpleGraph (Fin 0), IsFamilyFree (coveringFamily F 0) H ∧
          H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - 0) +
            H.copyCount (⊤ : SimpleGraph (Fin r)) = k} = {0} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨H, _, rfl⟩
        rw [hH0_uniq H, hcnt0_r1, hcnt0_r]; simp
      · rintro rfl
        exact ⟨⊥, hbot_free, by rw [hcnt0_r1, hcnt0_r]; simp⟩
    have hex_eq : familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
        {matchingGraph 1, toFinGraph F} = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      rw [familyGeneralizedExtremalNumber_le_iff]
      intro G hG
      rw [hG_bot G hG, copyCount_top_fin_eq_card_cliqueFinset]
      apply le_of_eq
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have hcard := (mem_cliqueFinset_iff.mp hC).2
      rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨x, hx⟩
      rcases Finset.exists_mem_ne (by omega : 1 < C.card) x with ⟨y, hy, hyx⟩
      exact (mem_cliqueFinset_iff.mp hC).1 hx hy hyx.symm
    refine ⟨?_, ?_⟩
    · rw [hex_eq, hset_eq, csSup_singleton]
    · intro G hG _
      have hGb : G = ⊥ := hG_bot G hG
      let e : Fin n ≃ Fin 0 ⊕ Fin (n - 0) :=
        (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 0 ⊕ Fin (n - 0)) = n)).symm
      have hiso : G ≃g joinEmptyGraph (⊥ : SimpleGraph (Fin 0)) n :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            rw [hGb]
            simp only [bot_adj]
            rcases e a with u | w₁ <;> rcases e b with v | w₂
            · exact u.elim0
            · exact u.elim0
            · exact v.elim0
            · simp only [joinEmptyGraph_adj_inr] }
      exact ⟨⊥, hbot_free, e, fun {a b} hab ↦ by rw [hGb] at hab; exact hab.elim,
        fun _ ↦ ⟨hiso⟩⟩
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    let M_s :=
      familyGeneralizedExtremalNumber s (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F s)
    have hMs_pos : 1 ≤ M_s := by
      have h0lt := hsmax 0 (by omega)
      change familyGeneralizedExtremalNumber 0 (⊤ : SimpleGraph (Fin (r - 1)))
        (coveringFamily F 0) < M_s at h0lt
      omega
    have hp_lt_Ms : ∀ p < s,
        familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1))) (coveringFamily F p) ≤
          M_s - 1 := fun p hp ↦ by
      have hlt := hsmax p hp
      change familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (r - 1)))
        (coveringFamily F p) < M_s at hlt
      omega
    let C := upperConst F s r
    refine ⟨s + Fintype.card W + C + s.choose (r - 1) * s + s + 1, fun n hn ↦ ?_⟩
    let 𝒮 : Set ℕ := {k : ℕ | ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
      H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
        H.copyCount (⊤ : SimpleGraph (Fin r)) = k}
    have hsp_lt : (s : ℕ∞) < minIndepCovering F :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)) hsp
    have h𝒮_ne : 𝒮.Nonempty := ⟨_, ⊥, isFamilyFree_coveringFamily_bot hsp_lt, rfl⟩
    have h𝒮_bdd : BddAbove 𝒮 :=
      ((Set.finite_range (fun H : SimpleGraph (Fin s) ↦
        H.copyCount (⊤ : SimpleGraph (Fin (r - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin r)))).subset
        (by rintro _ ⟨H, _, rfl⟩; exact ⟨H, rfl⟩)).bddAbove
    have hsSup_le_ex : sSup 𝒮 ≤
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin r))
          {matchingGraph (s + 1), toFinGraph F} := by
      refine csSup_le h𝒮_ne ?_
      rintro _ ⟨H, hH, rfl⟩
      exact lower_bound_familyGeneralizedExtremalNumber_joinEmptyGraph F hr (by omega) hH
    have hMs_le_sSup : M_s * (n - s) ≤ sSup 𝒮 := by
      obtain ⟨H₀, hH₀_free, hH₀_cnt⟩ := exists_isFamilyFree_copyCount_eq
        (H := (⊤ : SimpleGraph (Fin (r - 1))))
        ⟨(⊥ : SimpleGraph (Fin s)), isFamilyFree_coveringFamily_bot hsp_lt⟩
      have hmem : M_s * (n - s) + H₀.copyCount (⊤ : SimpleGraph (Fin r)) ∈ 𝒮 :=
        ⟨H₀, hH₀_free, by rw [hH₀_cnt]⟩
      exact (Nat.le_add_right _ _).trans (le_csSup h𝒮_bdd hmem)
    have hMs_le_bound : M_s ≤ s.choose (r - 1) := by
      rw [familyGeneralizedExtremalNumber_le_iff]
      intro H _
      rw [copyCount_top_fin_eq_card_cliqueFinset]
      have hsub : H.cliqueFinset (r - 1) ⊆
          (Finset.univ : Finset (Fin s)).powersetCard (r - 1) := fun K hK ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, (mem_cliqueFinset_iff.mp hK).2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hgraph_structure : ∀ G : SimpleGraph (Fin n),
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        M_s * (n - s) ≤ G.copyCount (⊤ : SimpleGraph (Fin r)) →
        G.copyCount (⊤ : SimpleGraph (Fin r)) ≤ sSup 𝒮 ∧
          ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
            ∃ e : Fin n ≃ Fin s ⊕ Fin (n - s),
              G ≤ (joinEmptyGraph H n).comap e ∧
              (∀ (x y : Fin n) (u v : Fin s),
                e x = Sum.inl u → e y = Sum.inl v → (G.Adj x y ↔ H.Adj u v)) ∧
              (G.copyCount (⊤ : SimpleGraph (Fin r)) = sSup 𝒮 →
                G.copyCount (⊤ : SimpleGraph (Fin r)) =
                  (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r))) := by
      intro G hG hG_ge
      obtain ⟨B, hBcap, hBcard, hR_props, hG_le⟩ := exists_tutteBerge_clique_bound F hr hG
      let R := largeCommonNeighborSets G B (Fintype.card W)
      have hB_eq_s : B.card = s := by
        by_contra hne
        have hBlt : B.card < s := by omega
        have hsum_le :
            (∑ U ∈ R, (commonNeighborSet G B U).card *
              familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
                (coveringFamily F U.card)) ≤ n * (M_s - 1) := by
          calc
            (∑ U ∈ R, (commonNeighborSet G B U).card *
                familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
                  (coveringFamily F U.card))
              ≤ ∑ U ∈ R, (commonNeighborSet G B U).card * (M_s - 1) := by
                refine Finset.sum_le_sum fun U hUR ↦ Nat.mul_le_mul_left _ ?_
                have hUpow : U ∈ B.powerset := by
                  simp only [R, largeCommonNeighborSets, Finset.mem_filter] at hUR
                  exact hUR.1
                have hUlt : U.card < s :=
                  (Finset.card_le_card (Finset.mem_powerset.mp hUpow)).trans_lt hBlt
                exact hp_lt_Ms U.card hUlt
            _ = (∑ U ∈ R, (commonNeighborSet G B U).card) * (M_s - 1) :=
                (Finset.sum_mul R _ _).symm
            _ ≤ (∑ U ∈ B.powerset, (commonNeighborSet G B U).card) * (M_s - 1) := by
                refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset fun U hU ↦ ?_)
                simp only [R, largeCommonNeighborSets, Finset.mem_filter] at hU
                exact hU.1
            _ ≤ n * (M_s - 1) := by
                rw [sum_card_commonNeighborSet]
                exact Nat.mul_le_mul_right _ (Nat.sub_le n B.card)
        have hcontra : M_s * (n - s) ≤ n * (M_s - 1) + C := by
          have hle1 : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤ n * (M_s - 1) + C :=
            hG_le.trans (Nat.add_le_add_right hsum_le _)
          exact hG_ge.trans hle1
        have hMs_split : M_s = (M_s - 1) + 1 := by omega
        have hn_split : n = (n - s) + s := by omega
        have h1 : M_s * (n - s) = (M_s - 1) * (n - s) + (n - s) := by
          calc M_s * (n - s) = ((M_s - 1) + 1) * (n - s) := by rw [← hMs_split]
            _ = (M_s - 1) * (n - s) + (n - s) := by ring
        have h2 : n * (M_s - 1) = (M_s - 1) * (n - s) + (M_s - 1) * s := by
          calc n * (M_s - 1) = ((n - s) + s) * (M_s - 1) := by rw [← hn_split]
            _ = (M_s - 1) * (n - s) + (M_s - 1) * s := by ring
        have h3 : (M_s - 1) * s ≤ s.choose (r - 1) * s :=
          Nat.mul_le_mul_right s (by omega)
        omega
      let x : ℕ := if B ∈ R then (commonNeighborSet G B B).card else 0
      let y : ℕ := ∑ U ∈ R.erase B, (commonNeighborSet G B U).card
      have hxy_le : x + y ≤ n - s := by
        have hsub : (if B ∈ R then {B} else ∅) ∪ R.erase B ⊆ B.powerset := by
          intro U hU
          rcases Finset.mem_union.mp hU with h1 | h2
          · split_ifs at h1 with hBR
            · rw [Finset.mem_singleton] at h1; subst h1; exact Finset.mem_powerset_self _
            · exact (Finset.notMem_empty _ h1).elim
          · have hUR := Finset.mem_of_mem_erase h2
            simp only [R, largeCommonNeighborSets, Finset.mem_filter] at hUR
            exact hUR.1
        have hdisj : Disjoint (if B ∈ R then ({B} : Finset (Finset (Fin n))) else ∅)
            (R.erase B) := by
          split_ifs <;> simp
        have hsum_xy : (∑ U ∈ (if B ∈ R then ({B} : Finset (Finset (Fin n))) else ∅) ∪ R.erase B,
            (commonNeighborSet G B U).card) = x + y := by
          rw [Finset.sum_union hdisj]
          dsimp [x, y]
          split_ifs <;> simp
        calc x + y
          _ = ∑ U ∈ (if B ∈ R then ({B} : Finset (Finset (Fin n))) else ∅) ∪ R.erase B,
              (commonNeighborSet G B U).card := hsum_xy.symm
          _ ≤ ∑ U ∈ B.powerset, (commonNeighborSet G B U).card := Finset.sum_le_sum_of_subset hsub
          _ = n - s := by rw [sum_card_commonNeighborSet, hB_eq_s]
      have hR_split :
          (∑ U ∈ R, (commonNeighborSet G B U).card *
            familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
              (coveringFamily F U.card)) ≤ x * M_s + y * (M_s - 1) := by
        have hsplitB : R = (if B ∈ R then {B} else ∅) ∪ R.erase B := by
          ext U; split_ifs with hBR <;> simp [hBR]
        have hdisj : Disjoint (if B ∈ R then ({B} : Finset (Finset (Fin n))) else ∅)
            (R.erase B) := by
          split_ifs <;> simp
        rw [hsplitB, Finset.sum_union hdisj]
        refine Nat.add_le_add ?_ ?_
        · dsimp [x]
          split_ifs with hBR
          · simp [hB_eq_s, M_s]
          · simp
        · calc
            (∑ U ∈ R.erase B, (commonNeighborSet G B U).card *
                familyGeneralizedExtremalNumber U.card (⊤ : SimpleGraph (Fin (r - 1)))
                  (coveringFamily F U.card))
              ≤ ∑ U ∈ R.erase B, (commonNeighborSet G B U).card * (M_s - 1) := by
                refine Finset.sum_le_sum fun U hU ↦ Nat.mul_le_mul_left _ ?_
                obtain ⟨hneB, hUR⟩ := Finset.mem_erase.mp hU
                have hUpow : U ∈ B.powerset := by
                  simp only [R, largeCommonNeighborSets, Finset.mem_filter] at hUR
                  exact hUR.1
                have hUssub : U ⊂ B :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hUpow, hneB⟩
                have hUlt : U.card < s := (Finset.card_lt_card hUssub).trans_eq hB_eq_s
                exact hp_lt_Ms U.card hUlt
            _ = y * (M_s - 1) := (Finset.sum_mul (R.erase B) _ _).symm
      have hx_large : n - s - C ≤ x := by
        have h1 : M_s * (n - s) ≤ x * M_s + y * (M_s - 1) + C :=
          hG_ge.trans (hG_le.trans (Nat.add_le_add_right hR_split _))
        have hMs_split : M_s = (M_s - 1) + 1 := by omega
        have h2 : M_s * (n - s) = (M_s - 1) * (n - s) + (n - s) := by
          calc M_s * (n - s) = ((M_s - 1) + 1) * (n - s) := by rw [← hMs_split]
            _ = (M_s - 1) * (n - s) + (n - s) := by ring
        have h3 : x * M_s = x * (M_s - 1) + x := by
          calc x * M_s = x * ((M_s - 1) + 1) := by rw [← hMs_split]
            _ = x * (M_s - 1) + x := by ring
        have h4 : x * (M_s - 1) + y * (M_s - 1) ≤ (n - s) * (M_s - 1) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hxy_le
        have h5 : (n - s) * (M_s - 1) = (M_s - 1) * (n - s) := Nat.mul_comm _ _
        omega
      have hBR : B ∈ R := by
        by_contra hnotBR
        have hx0 : x = 0 := ite_eq_right_iff.mpr fun h ↦ (hnotBR h).elim
        omega
      have hB_free : IsFamilyFree (coveringFamily F s) (G.induce (B : Set (Fin n))) := by
        have h := (hR_props B hBR).2.2
        rw [hB_eq_s] at h
        exact h
      have hGB_indep : ∀ u ∉ B, ∀ v ∉ B, ¬ G.Adj u v := hBcap hB_eq_s
      let VB : Finset (Fin n) := Finset.univ \ B
      let eB : B ≃ Fin s :=
        Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hB_eq_s)
      let eVB : VB ≃ Fin (n - s) := Fintype.equivFinOfCardEq (by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        simp only [Fintype.card_coe, VB]
        omega)
      let e : Fin n ≃ Fin s ⊕ Fin (n - s) :=
        { toFun := fun v ↦
            if hv : v ∈ B then Sum.inl (eB ⟨v, hv⟩)
            else Sum.inr (eVB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
          invFun := fun z ↦
            match z with
            | Sum.inl u => (eB.symm u).1
            | Sum.inr w => (eVB.symm w).1
          left_inv := fun v ↦ by
            by_cases hv : v ∈ B
            · simp [hv]
            · simp [hv]
          right_inv := fun z ↦ by
            cases z with
            | inl u =>
              have huB : (eB.symm u).1 ∈ B := (eB.symm u).2
              simp [huB]
            | inr w =>
              have hwVB : (eVB.symm w).1 ∈ VB := (eVB.symm w).2
              have hwnotB : (eVB.symm w).1 ∉ B := (Finset.mem_sdiff.mp hwVB).2
              simp [hwnotB] }
      let isoB : G.induce (B : Set (Fin n)) ≃g
          (G.induce (B : Set (Fin n))).map eB.toEmbedding :=
        Iso.map eB (G.induce (B : Set (Fin n)))
      let H : SimpleGraph (Fin s) := (G.induce (B : Set (Fin n))).map eB.toEmbedding
      have hH_free : IsFamilyFree (coveringFamily F s) H :=
        (isFamilyFree_congr isoB).mp hB_free
      have he_inl : ∀ (v : Fin n) (hv : v ∈ B), e v = Sum.inl (eB ⟨v, hv⟩) := fun _ hv ↦ by
        simp only [e, Equiv.coe_fn_mk, hv, ↓reduceDIte]
      have he_inr : ∀ (v : Fin n) (hv : v ∉ B),
          e v = Sum.inr (eVB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) := fun _ hv ↦ by
        simp only [e, Equiv.coe_fn_mk, hv, ↓reduceDIte]
      have hagree_inl : ∀ (a b : Fin n) (u v : Fin s),
          e a = Sum.inl u → e b = Sum.inl v → (G.Adj a b ↔ H.Adj u v) := by
        intro a b u v ha hb
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · rw [he_inl a haB, Sum.inl.injEq] at ha
          rw [he_inl b hbB, Sum.inl.injEq] at hb
          have ha' : eB.symm u = ⟨a, haB⟩ := eB.symm_apply_eq.mpr ha.symm
          have hb' : eB.symm v = ⟨b, hbB⟩ := eB.symm_apply_eq.mpr hb.symm
          have hiso_iff := isoB.symm.map_rel_iff (a := u) (b := v)
          change (G.induce (B : Set (Fin n))).Adj (eB.symm u) (eB.symm v) ↔ H.Adj u v at hiso_iff
          rw [ha', hb'] at hiso_iff
          exact hiso_iff
        · rw [he_inr b hbB] at hb; cases hb
        · rw [he_inr a haB] at ha; cases ha
        · rw [he_inr a haB] at ha; cases ha
      have hle_join : G ≤ (joinEmptyGraph H n).comap e := by
        intro a b hab
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · change (joinEmptyGraph H n).Adj (e a) (e b)
          rw [he_inl a haB, he_inl b hbB, joinEmptyGraph_adj_inl]
          exact (hagree_inl a b (eB ⟨a, haB⟩) (eB ⟨b, hbB⟩)
            (he_inl a haB) (he_inl b hbB)).mp hab
        · change (joinEmptyGraph H n).Adj (e a) (e b)
          rw [he_inl a haB, he_inr b hbB]
          exact joinEmptyGraph_adj_inl_inr _ _
        · change (joinEmptyGraph H n).Adj (e a) (e b)
          rw [he_inr a haB, he_inl b hbB]
          exact joinEmptyGraph_adj_inr_inl _ _
        · exact (hGB_indep a haB b hbB hab).elim
      let G' : SimpleGraph (Fin n) := (joinEmptyGraph H n).comap e
      let isoG' : G' ≃g joinEmptyGraph H n :=
        { toEquiv := e
          map_rel_iff' := Iff.rfl }
      have hG_le_G' : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
          (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)) := by
        have hcntG' : (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)) =
            G'.copyCount (⊤ : SimpleGraph (Fin r)) :=
          copyCount_iso_congr isoG'.symm .refl
        rw [hcntG', copyCount_top_fin_eq_card_cliqueFinset,
          copyCount_top_fin_eq_card_cliqueFinset]
        refine Finset.card_le_card fun K hK ↦ ?_
        obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
        exact mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ hle_join (hclq ha hb hab), hcard⟩
      have hjoin_mem : (joinEmptyGraph H n).copyCount (⊤ : SimpleGraph (Fin r)) ∈ 𝒮 :=
        ⟨H, hH_free, (copyCount_top_joinEmptyGraph H n r hr (by omega)).symm⟩
      have hG_le_sSup : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤ sSup 𝒮 :=
        hG_le_G'.trans (le_csSup h𝒮_bdd hjoin_mem)
      refine ⟨hG_le_sSup, H, hH_free, e, hle_join, hagree_inl, fun heq_sSup ↦ ?_⟩
      exact le_antisymm hG_le_G' (heq_sSup ▸ le_csSup h𝒮_bdd hjoin_mem)
    refine ⟨?_, ?_⟩
    · apply le_antisymm _ hsSup_le_ex
      rw [familyGeneralizedExtremalNumber_le_iff]
      intro G hG
      by_cases hge : M_s * (n - s) ≤ G.copyCount (⊤ : SimpleGraph (Fin r))
      · exact (hgraph_structure G hG hge).1
      · exact (Nat.lt_of_not_ge hge).le.trans hMs_le_sSup
    · intro G hG hG_eq
      have hG_ge : M_s * (n - s) ≤ G.copyCount (⊤ : SimpleGraph (Fin r)) := by
        rw [hG_eq]; exact hMs_le_sSup.trans hsSup_le_ex
      obtain ⟨hG_le_sSup, H, hH_free, e, hle_join, hagree_inl, hcnt_eq⟩ :=
        hgraph_structure G hG hG_ge
      have heq_sSup : G.copyCount (⊤ : SimpleGraph (Fin r)) = sSup 𝒮 :=
        le_antisymm hG_le_sSup (hG_eq ▸ hsSup_le_ex)
      refine ⟨H, hH_free, e, hle_join, fun hclq_cover ↦ ?_⟩
      exact spanning_subgraph_clique_eq_imp_iso hr (by omega) e hle_join hagree_inl
        (hcnt_eq heq_sSup) hclq_cover

/-- Classical Turán specialization ($r = 2$) when $p(F) \ge s + 1$: for all sufficiently large
$n$, $\mathrm{ex}(n, \{M_{s+1}, F\}) = s(n - s) + \mathrm{ex}(s, \mathcal{F}[s])$, and
$G(n, s, \mathcal{F}[s])$ is the unique extremal graph. -/
theorem theorem3_exact_r_eq_two {W : Type*} [Fintype W] (F : SimpleGraph W) {s : ℕ}
    (hsp : ((s + 1 : ℕ) : ℕ∞) ≤ minIndepCovering F) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} =
        s * (n - s) + familyExtremalNumber s (coveringFamily F s) ∧
      ∀ G : SimpleGraph (Fin n),
        IsFamilyFree {matchingGraph (s + 1), toFinGraph F} G →
        G.copyCount (⊤ : SimpleGraph (Fin 2)) =
          familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} →
        ∃ H : SimpleGraph (Fin s),
          IsFamilyFree (coveringFamily F s) H ∧ Nonempty (G ≃g joinEmptyGraph H n) := by
  classical
  have copyCount_top_fin_one : ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      H.copyCount (⊤ : SimpleGraph (Fin 1)) = m := by
    intro m H
    rw [copyCount_top_fin_eq_card_cliqueFinset]
    have huniv : H.cliqueFinset 1 = (Finset.univ : Finset (Fin m)).map
        ⟨fun u ↦ ({u} : Finset (Fin m)), fun _ _ h ↦ Finset.singleton_injective h⟩ := by
      ext K
      simp only [mem_cliqueFinset_iff, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, hcard⟩
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_singleton u⟩
        exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    rw [huniv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hex_k1 : ∀ p : ℕ, (p : ℕ∞) < minIndepCovering F →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1)) (coveringFamily F p) = p := by
    intro p hp
    apply le_antisymm
    · rw [familyGeneralizedExtremalNumber_le_iff]
      intro H _
      rw [copyCount_top_fin_one]
    · obtain ⟨H₀, hH₀_free, hH₀_cnt⟩ := exists_isFamilyFree_copyCount_eq
        (H := (⊤ : SimpleGraph (Fin 1)))
        ⟨(⊥ : SimpleGraph (Fin p)), isFamilyFree_coveringFamily_bot hp⟩
      rw [← hH₀_cnt, copyCount_top_fin_one]
  have hsmax : ∀ p : ℕ, p < s →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F p) <
        familyGeneralizedExtremalNumber s (⊤ : SimpleGraph (Fin (2 - 1))) (coveringFamily F s) := by
    intro p hp
    change familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 1)) (coveringFamily F p) <
      familyGeneralizedExtremalNumber s (⊤ : SimpleGraph (Fin 1)) (coveringFamily F s)
    rw [hex_k1 p (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hsp),
      hex_k1 s (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)) hsp)]
    exact hp
  obtain ⟨N₀, hN₀⟩ := theorem3_exact_and_unique F (r := 2) le_rfl hsp hsmax
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hex_eq, huniq⟩ := hN₀ n hn
  have hsSup_eq :
      sSup {k : ℕ | ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
        H.copyCount (⊤ : SimpleGraph (Fin (2 - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin 2)) = k} =
      s * (n - s) + familyExtremalNumber s (coveringFamily F s) := by
    have hsp_lt : (s : ℕ∞) < minIndepCovering F :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)) hsp
    obtain ⟨H₀, hH₀_free, hH₀_cnt⟩ := exists_isFamilyFree_copyCount_eq
      (H := (⊤ : SimpleGraph (Fin 2)))
      ⟨(⊥ : SimpleGraph (Fin s)), isFamilyFree_coveringFamily_bot hsp_lt⟩
    have hbdd : BddAbove {k : ℕ | ∃ H : SimpleGraph (Fin s), IsFamilyFree (coveringFamily F s) H ∧
        H.copyCount (⊤ : SimpleGraph (Fin (2 - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin 2)) = k} :=
      ((Set.finite_range (fun H : SimpleGraph (Fin s) ↦
        H.copyCount (⊤ : SimpleGraph (Fin (2 - 1))) * (n - s) +
          H.copyCount (⊤ : SimpleGraph (Fin 2)))).subset
        (by rintro _ ⟨H, _, rfl⟩; exact ⟨H, rfl⟩)).bddAbove
    apply le_antisymm
    · refine csSup_le ⟨_, H₀, hH₀_free, rfl⟩ ?_
      rintro _ ⟨H, hH, rfl⟩
      have hk1 : H.copyCount (⊤ : SimpleGraph (Fin (2 - 1))) = s := copyCount_top_fin_one s H
      rw [hk1, familyExtremalNumber_def]
      exact Nat.add_le_add_left
        (copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin s) hH) _
    · refine le_csSup hbdd ⟨H₀, hH₀_free, ?_⟩
      have hk1 : H₀.copyCount (⊤ : SimpleGraph (Fin (2 - 1))) = s := copyCount_top_fin_one s H₀
      rw [hk1, hH₀_cnt, familyExtremalNumber_def]
  have hgoal_eq :
      familyExtremalNumber n {matchingGraph (s + 1), toFinGraph F} =
        s * (n - s) + familyExtremalNumber s (coveringFamily F s) := by
    rw [familyExtremalNumber_def, hex_eq, hsSup_eq]
  refine ⟨hgoal_eq, fun G hG hG_eq ↦ ?_⟩
  rw [familyExtremalNumber_def] at hG_eq
  obtain ⟨H, hH, _, _, hiso⟩ := huniq G hG hG_eq
  refine ⟨H, hH, hiso fun u ↦ ⟨{u}, ?_, Finset.mem_singleton_self u⟩⟩
  refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_singleton u⟩
  exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

end ExactAndUnique

/-! ### 4. Non-Monotonicity on the $5$-Cycle $C_5$ ($r = 3$) -/

section Remark4

/-- Non-monotonicity of $\mathrm{ex}(p, K_{r-1}, \mathcal{F}[p])$ in $p$: for $F = C_5$ and
$r = 3$, $\mathcal{F}[2] = \{K_3\}$ gives $\mathrm{ex}(2, K_2, \mathcal{F}[2]) = 1$, whereas
$K_2 \cup K_1 \in \mathcal{F}[p]$ for every $p \ge 3$ gives
$\mathrm{ex}(p, K_2, \mathcal{F}[p]) = 0$. -/
theorem remark4_cycleGraph_five :
    familyGeneralizedExtremalNumber 2 (⊤ : SimpleGraph (Fin 2))
        (coveringFamily (cycleGraph 5) 2) = 1 ∧
      ∀ p : ℕ, 3 ≤ p →
        familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 2))
          (coveringFamily (cycleGraph 5) p) = 0 := by
  classical
  have hno_cov2 : ¬ ∃ S : Finset (Fin 5), IsCovering (cycleGraph 5) S ∧ S.card ≤ 2 := by
    rintro ⟨S, hcov, hcard⟩
    have h01 : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S :=
      isCovering_iff.mp hcov (by decide : (cycleGraph 5).Adj 0 1)
    have h12 : (1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S :=
      isCovering_iff.mp hcov (by decide : (cycleGraph 5).Adj 1 2)
    have h23 : (2 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S :=
      isCovering_iff.mp hcov (by decide : (cycleGraph 5).Adj 2 3)
    have h34 : (3 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S :=
      isCovering_iff.mp hcov (by decide : (cycleGraph 5).Adj 3 4)
    have h40 : (4 : Fin 5) ∈ S ∨ (0 : Fin 5) ∈ S :=
      isCovering_iff.mp hcov (by decide : (cycleGraph 5).Adj 4 0)
    have hcard_ge3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        a ∈ S → b ∈ S → c ∈ S → False := by
      intro a b c hab hac hbc ha hb hc
      have hsub : ({a, b, c} : Finset (Fin 5)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hac]
      have := Finset.card_le_card hsub
      omega
    rcases h01 with h0 | h1
    · rcases h23 with h2 | h3
      · rcases h34 with h3 | h4
        · exact hcard_ge3 0 2 3 (by decide) (by decide) (by decide) h0 h2 h3
        · exact hcard_ge3 0 2 4 (by decide) (by decide) (by decide) h0 h2 h4
      · rcases h12 with h1 | h2
        · exact hcard_ge3 0 1 3 (by decide) (by decide) (by decide) h0 h1 h3
        · exact hcard_ge3 0 2 3 (by decide) (by decide) (by decide) h0 h2 h3
    · rcases h40 with h4 | h0
      · rcases h23 with h2 | h3
        · exact hcard_ge3 1 2 4 (by decide) (by decide) (by decide) h1 h2 h4
        · exact hcard_ge3 1 3 4 (by decide) (by decide) (by decide) h1 h3 h4
      · rcases h23 with h2 | h3
        · exact hcard_ge3 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
        · exact hcard_ge3 0 1 3 (by decide) (by decide) (by decide) h0 h1 h3
  have hfam2 : coveringFamily (cycleGraph 5) 2 = {⟨3, ⊤⟩} :=
    coveringFamily_of_not_exists (cycleGraph 5) 2 hno_cov2
  refine ⟨?_, ?_⟩
  · rw [hfam2]
    apply le_antisymm
    · rw [familyGeneralizedExtremalNumber_le_iff]
      intro G _
      rw [copyCount_top_fin_eq_card_cliqueFinset]
      have hsub : G.cliqueFinset 2 ⊆ (Finset.univ : Finset (Fin 2)).powersetCard 2 := fun K hK ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, (mem_cliqueFinset_iff.mp hK).2⟩
      exact (Finset.card_le_card hsub).trans (by decide)
    · have htop_free : IsFamilyFree ({⟨3, ⊤⟩} : Set (Σ m : ℕ, SimpleGraph (Fin m)))
          (⊤ : SimpleGraph (Fin 2)) := by
        rintro _ rfl ⟨f⟩
        have hle := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hle
        omega
      have htop_cnt : (⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
        rw [copyCount_top_fin_eq_card_cliqueFinset]
        have heq : (⊤ : SimpleGraph (Fin 2)).cliqueFinset 2 = {Finset.univ} := by
          ext K
          simp only [mem_cliqueFinset_iff, Finset.mem_singleton]
          constructor
          · intro ⟨_, hcard⟩
            exact Finset.eq_univ_of_card K (by simpa using hcard)
          · rintro rfl
            exact ⟨fun _ _ _ _ h ↦ h, by simp⟩
        rw [heq, Finset.card_singleton]
      rw [← htop_cnt]
      exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin 2) htop_free
  · intro p hp
    let S₀ : Finset (Fin 5) := {0, 2, 3}
    have hS₀_cov : IsCovering (cycleGraph 5) S₀ := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> revert huv <;> decide
    have hS₀_card : S₀.card ≤ p := by
      have : S₀.card = 3 := by decide
      omega
    have hmem : toFinGraph ((cycleGraph 5).induce (S₀ : Set (Fin 5))) ∈
        coveringFamily (cycleGraph 5) p := by
      rw [coveringFamily_of_exists (cycleGraph 5) p ⟨S₀, hS₀_cov, hS₀_card⟩]
      exact ⟨S₀, ⟨hS₀_cov, hS₀_card⟩, rfl⟩
    apply le_antisymm _ (Nat.zero_le _)
    rw [familyGeneralizedExtremalNumber_le_iff]
    intro G hG
    rw [copyCount_top_fin_eq_card_cliqueFinset]
    apply le_of_eq
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro K hK
    obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hK
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hadj : G.Adj a b := hclq ha hb hab
    have hex_c : ((Finset.univ.erase a).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : #(Finset.univ.erase a) = p - 1 := by simp [Finset.card_erase_of_mem]
      by_cases hba : b ∈ Finset.univ.erase a
      · rw [Finset.card_erase_of_mem hba]; omega
      · rw [Finset.erase_eq_of_notMem hba]; omega
    obtain ⟨c, hc⟩ := hex_c
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    let gfun : S₀ → Fin p := fun x ↦
      if x.1 = 0 then c else if x.1 = 2 then a else b
    have hginj : Function.Injective gfun := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      have hx' : x ∈ S₀ := hx
      have hy' : y ∈ S₀ := hy
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
        simp only [gfun] at hxy <;> simp_all
    have hcopy : Copy ((cycleGraph 5).induce (S₀ : Set (Fin 5))) G :=
      { toHom :=
          { toFun := gfun
            map_rel' := fun {x y} hadjS ↦ by
              rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
              change (cycleGraph 5).Adj x y at hadjS
              have hx' : x ∈ S₀ := hx
              have hy' : y ∈ S₀ := hy
              simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
              rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 0 0) hadjS)
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 0 2) hadjS)
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 0 3) hadjS)
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 2 0) hadjS)
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 2 2) hadjS)
              · exact hadj
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 3 0) hadjS)
              · exact hadj.symm
              · exact False.elim ((by decide : ¬ (cycleGraph 5).Adj 3 3) hadjS) }
        injective' := hginj }
    exact hG _ hmem
      ⟨hcopy.comp (toFinGraphIso ((cycleGraph 5).induce (S₀ : Set (Fin 5)))).symm.toCopy⟩

end Remark4

end Papers.arxiv_2307_11983

end
