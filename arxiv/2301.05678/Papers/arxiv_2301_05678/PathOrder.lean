module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
public import Papers.arxiv_2301_05678.PathOrderBound

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

/-!
# Localized Path-Order Equality Characterization and Luo's Path-Free Clique Bound

This module completes the formalization of Section 4.1 ("Paths in graphs of fixed order") of
Kirsch and Nir, *A Localized Approach to Generalized Turán Problems* (`arXiv:2301.05678v2`),
proved under standard Lean axioms.

Building on the localized fixed-order upper bound and strict-loss lemmas in
`Papers.arxiv_2301_05678.PathOrderBound`, we prove the disjoint-clique-union equality
characterization for the localized path-order weight sum, deduce Luo's clique bound and extremal
graph characterization for $P_{r+1}$-free graphs on $n$ vertices (together with the corresponding
bound on `SimpleGraph.generalizedExtremalNumber`), and establish concrete non-vacuity and
boundary/counterexample witnesses.

## Main declarations

* Localized path-order equality characterization:
  `sum_pathOrderWeight_eq_iff_components`, `sum_pathOrderWeight_eq_iff`.
* Luo's clique bound and equality characterization for $P_{r+1}$-free graphs:
  `copyCount_top_le_of_free_pathGraph`, `generalizedExtremalNumber_top_pathGraph_le`,
  `copyCount_top_eq_of_free_pathGraph_iff_components`,
  `copyCount_top_eq_of_free_pathGraph_iff`.
* Source discrepancy counterexample, `0`-indexed `ℕ` boundary witness, and benchmark witness:
  `pathGraph_three_luo_one_counterexample`, `not_forall_copyCount_top_eq_luo_one_iff`,
  `not_forall_copyCount_top_le_luo_zero`, `cliqueUnion_two_three_pathOrder_witness`.

## Source correspondence

From `version2.tex`, §4.1 (`subsec:pathorder`, lines 306–395):
* `thm:local_luo_path` equality characterization (lines 311, 341, 365–371):
  `sum_pathOrderWeight_eq_iff_components`, `sum_pathOrderWeight_eq_iff`.
* `thm:luo_path` (lines 376–394): `copyCount_top_le_of_free_pathGraph`,
  `generalizedExtremalNumber_top_pathGraph_le`,
  `copyCount_top_eq_of_free_pathGraph_iff_components`,
  `copyCount_top_eq_of_free_pathGraph_iff`.

## Formalization Notes

In `thm:luo_path` (lines 377–379), the source states "for any $t \le r$" (under the paper's
standing convention $\mathbb{N} = \mathbb{Z}_{\ge 1}$, i.e., $1 \le t \le r$) and asserts that
equality holds if and only if $r \mid n$ and $G$ is a disjoint union of copies of $K_r$ (deriving
this from `thm:local_luo_path`, which requires $t \ge 2$). At $t = 1$, however,
$\mathcal{N}(K_1, G) = n = \frac{n}{r}\binom{r}{1}$ holds identically for every $P_{r+1}$-free
graph on $n$ vertices: even on a connected graph with $r \mid n$, `P₃ = pathGraph 3` (`n = 3`,
`r = 3`, `t = 1`) is `P₄`-free and achieves equality while not being isomorphic to $K_3$
(`pathGraph_three_luo_one_counterexample`, `not_forall_copyCount_top_eq_luo_one_iff`). The sharp
guard for the equality characterization is `2 ≤ t`. (Separately, under Lean's `0`-indexed `ℕ`, the
inequality requires `1 ≤ t`, as witnessed at `t = 0` by `not_forall_copyCount_top_le_luo_zero`.)
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Equality Characterization for the Localized Path-Order Bound -/

section LocalPathOrderEquality

variable {V : Type*}

private lemma choose_div_choose_pred_eq {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (n.choose t : ℝ) / ((n - 1).choose (t - 1) : ℝ) = (n : ℝ) / (t : ℝ) := by
  have hn1 : 1 ≤ n := ht.trans htn
  have habs := genChoose_mul_genChoose_sub (n : ℝ) (i := 1) (t := t) ht
  have hn_sub : (n : ℝ) - ((1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn1]
  rw [genChoose_natCast, hn_sub, genChoose_natCast, genChoose_natCast,
    Nat.choose_one_right, Nat.choose_one_right] at habs
  have hch_ne : ((n - 1).choose (t - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hch_ne ht_ne]
  linarith

private lemma sum_card_connectedComponent_supp_eq [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  simpa [Fintype.card_sigma] using
    (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm

private lemma card_compl_singleton [Fintype V] (v : V) [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  rw [Fintype.card_of_subtype (univ.erase v) fun x ↦ by simp [Set.mem_compl_iff],
    card_erase_of_mem (mem_univ v), card_univ]

private lemma exists_not_reachable_of_not_connected {G : SimpleGraph V} [Nonempty V]
    (hconn : ¬G.Connected) : ∃ x y : V, ¬G.Reachable x y := by
  by_contra! hall
  exact hconn ⟨hall⟩

private lemma induce_eq_top_of_isClique {G : SimpleGraph V} {S : Set V} (hcl : G.IsClique S) :
    G.induce S = (⊤ : SimpleGraph S) := by
  ext x y
  simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
  exact ⟨fun h ↦ Subtype.coe_ne_coe.mp h.ne, fun hne ↦ hcl x.2 y.2 (Subtype.coe_ne_coe.mpr hne)⟩

private lemma card_cliqueFinset_induce_of_isClique {G : SimpleGraph V} {S : Set V} [Fintype S]
    [DecidableEq S] [DecidableRel (G.induce S).Adj] (hcl : G.IsClique S) (t : ℕ) :
    #((G.induce S).cliqueFinset t) = (Fintype.card S).choose t := by
  have heq : (G.induce S).cliqueFinset t = univ.powersetCard t := by
    ext T'
    rw [mem_cliqueFinset_iff, mem_powersetCard, (G.induce S).isNClique_iff]
    exact ⟨fun h ↦ ⟨subset_univ _, h.2⟩,
      fun ⟨_, hc⟩ ↦ ⟨fun a _ b _ hab ↦ hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab), hc⟩⟩
  rw [heq, card_powersetCard, card_univ]

private lemma isClique_univ_of_cliqueFinset_eq_powersetCard [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (htn : t ≤ Fintype.card V)
    (heq : G.cliqueFinset t = univ.powersetCard t) :
    G.IsClique (Set.univ : Set V) := by
  intro x _ y _ hxy
  have hsub_card : #(univ \ ({x, y} : Finset V)) = Fintype.card V - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]
  have hne : ((univ \ ({x, y} : Finset V)).powersetCard (t - 2)).Nonempty :=
    card_pos.mp (by rw [card_powersetCard, hsub_card]; exact Nat.choose_pos (by omega))
  obtain ⟨S, hS⟩ := hne
  rw [mem_powersetCard] at hS
  have hdisj : Disjoint ({x, y} : Finset V) S :=
    disjoint_right.mpr fun z hzS hzxy ↦ (mem_sdiff.mp (hS.1 hzS)).2 hzxy
  let T : Finset V := ({x, y} : Finset V) ∪ S
  have hT_card : #T = t := by
    rw [card_union_of_disjoint hdisj, card_pair hxy, hS.2]; omega
  have hT_mem : T ∈ G.cliqueFinset t := by
    rw [heq, mem_powersetCard]; exact ⟨subset_univ T, hT_card⟩
  exact (mem_cliqueFinset_iff.mp hT_mem).isClique
    (mem_union_left S (mem_insert_self x {y}))
    (mem_union_left S (mem_insert_of_mem (mem_singleton_self y))) hxy

private lemma sum_pathOrderWeight_eq_imp_components_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ},
      Fintype.card V = n → 2 ≤ t →
        ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T = (Fintype.card V : ℝ) / (t : ℝ) →
          ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ t ≤ C.supp.ncard := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ t hn ht heq C₀
    classical
    by_cases hneV : Nonempty V
    · by_cases htn : t ≤ Fintype.card V
      · by_cases hconn : G.Connected
        · rcases exists_spanning_isPath_or_longest_isPath hconn (by omega) with
            ⟨_, _, p, hp, hplen, hpsupp, _⟩ | ⟨v, _, p, hp, hmax, hdeg1, hdeg2, hnb⟩
          · have hw : ∀ T ∈ G.cliqueFinset t,
                pathOrderWeight G t T =
                  1 / ((Fintype.card V - 1).choose (t - 1) : ℝ) := fun T _ ↦ by
              rw [pathOrderWeight_eq_one_div,
                cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath hp hplen hpsupp T]
            have hsum_lhs : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T =
                (#(G.cliqueFinset t) : ℝ) / ((Fintype.card V - 1).choose (t - 1) : ℝ) := by
              rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one_div]
            have hchoose_rhs := choose_div_choose_pred_eq (n := Fintype.card V) (by omega) htn
            have hch_ne : ((Fintype.card V - 1).choose (t - 1) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hcard_eq : #(G.cliqueFinset t) = (Fintype.card V).choose t := by
              have hreal : (#(G.cliqueFinset t) : ℝ) = ((Fintype.card V).choose t : ℝ) :=
                (div_left_inj₀ hch_ne).mp (hsum_lhs.symm.trans (heq.trans hchoose_rhs.symm))
              exact_mod_cast hreal
            have hsub : G.cliqueFinset t ⊆ univ.powersetCard t := fun T hT ↦
              mem_powersetCard.mpr ⟨subset_univ T, (mem_cliqueFinset_iff.mp hT).card_eq⟩
            have hfin_eq : G.cliqueFinset t = univ.powersetCard t :=
              eq_of_subset_of_card_le hsub (by rw [card_powersetCard, card_univ, hcard_eq])
            have hclU := isClique_univ_of_cliqueFinset_eq_powersetCard ht htn hfin_eq
            have hsupp_univ : C₀.supp = Set.univ := by
              induction C₀ using ConnectedComponent.ind with | h u₀ =>
              ext z; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
              exact ConnectedComponent.eq.mpr (hconn.preconnected z u₀)
            rw [hsupp_univ]
            exact ⟨hclU, by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact htn⟩
          · exfalso
            rcases eq_or_lt_of_le ht with rfl | ht3
            · have hcardG' : Fintype.card ↥({v}ᶜ : Set V) < n := by
                rw [← hn, card_compl_singleton v]
                have : 1 ≤ Fintype.card V := Fintype.card_pos
                omega
              exact not_sum_pathOrderWeight_eq_case_two_two hp hmax hdeg1 hdeg2 hnb
                (ih _ hcardG' (G.induce ({v}ᶜ : Set V)) rfl (by omega)) heq
            · exact not_sum_pathOrderWeight_eq_case_two_three_le ht3 hp hmax hdeg2 hnb heq
        · have _ : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
            fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
          let _ := Fintype.ofFinite G.ConnectedComponent
          obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hconn
          have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C.supp < n := fun C ↦ by
            obtain ⟨z, hz⟩ : ∃ z : V, z ∉ C.supp :=
              if hxC : x ∈ C.supp then ⟨y, fun hyC ↦ hxy (C.reachable_of_mem_supp hxC hyC)⟩
              else ⟨x, hxC⟩
            exact hn ▸ Fintype.card_subtype_lt hz
          have hsum_decomp := sum_pathOrderWeight_eq_sum_connectedComponent G (t := t) (by omega)
          have hrhs_decomp : (Fintype.card V : ℝ) / (t : ℝ) =
              ∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ) / (t : ℝ) := by
            rw [← sum_card_connectedComponent_supp_eq G, Nat.cast_sum]
            simp_rw [div_eq_mul_inv, ← sum_mul]
          have hterm_le : ∀ C ∈ (univ : Finset G.ConnectedComponent),
              ∑ T' ∈ (G.induce C.supp).cliqueFinset t,
                pathOrderWeight (G.induce C.supp) t T' ≤
                  (Fintype.card C.supp : ℝ) / (t : ℝ) :=
            fun C _ ↦ sum_pathOrderWeight_le (G.induce C.supp) ht
          have heqC₀ := (sum_eq_sum_iff_of_le hterm_le).mp
            (hsum_decomp.symm.trans (heq.trans hrhs_decomp)) C₀ (mem_univ C₀)
          have hihC₀ := ih _ (hcomp_lt C₀) (G.induce C₀.supp) rfl ht heqC₀
          have hconnC₀ : (G.induce C₀.supp).Connected := C₀.connected_toSimpleGraph
          obtain ⟨u₀⟩ := hconnC₀.nonempty
          let D₀ := (G.induce C₀.supp).connectedComponentMk u₀
          have hD₀_univ : D₀.supp = Set.univ := by
            ext z; simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true, D₀]
            exact ConnectedComponent.eq.mpr (hconnC₀.preconnected z u₀)
          obtain ⟨hclD₀, hcardD₀⟩ := hihC₀ D₀
          rw [hD₀_univ] at hclD₀ hcardD₀
          refine ⟨fun a ha b hb hab ↦ hclD₀ (Set.mem_univ (⟨a, ha⟩ : C₀.supp))
            (Set.mem_univ (⟨b, hb⟩ : C₀.supp)) (fun h ↦ hab (congrArg Subtype.val h)), ?_⟩
          rwa [Set.ncard_univ, Nat.card_coe_set_eq] at hcardD₀
      · exfalso
        have hemp : G.cliqueFinset t = ∅ := by
          ext T
          simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
          intro hT
          have hle : #T ≤ Fintype.card V := card_le_univ T
          rw [hT.card_eq] at hle; omega
        rw [hemp, sum_empty] at heq
        have hpos : (0 : ℝ) < (Fintype.card V : ℝ) / (t : ℝ) := by
          have : 1 ≤ Fintype.card V := Fintype.card_pos
          positivity
        linarith
    · induction C₀ using ConnectedComponent.ind with | h u₀ =>
      exact (hneV ⟨u₀⟩).elim

/-- Componentwise equality characterization for `sum_pathOrderWeight_le` (`2 ≤ t`): equality holds
if and only if every connected component of `G` is a clique of order at least `t`. -/
theorem sum_pathOrderWeight_eq_iff_components [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T = (Fintype.card V : ℝ) / (t : ℝ) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ t ≤ C.supp.ncard := by
  refine ⟨sum_pathOrderWeight_eq_imp_components_aux (Fintype.card V) G rfl ht, fun hcomp ↦ ?_⟩
  classical
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [sum_pathOrderWeight_eq_sum_connectedComponent G (by omega)]
  have hterm : ∀ C : G.ConnectedComponent,
      ∑ T' ∈ (G.induce C.supp).cliqueFinset t, pathOrderWeight (G.induce C.supp) t T' =
        (Fintype.card C.supp : ℝ) / (t : ℝ) := by
    intro C
    obtain ⟨hclC, hcardC⟩ := hcomp C
    have hcard_ge : t ≤ Fintype.card C.supp := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have htop := induce_eq_top_of_isClique hclC
    have hw : ∀ T' ∈ (G.induce C.supp).cliqueFinset t,
        pathOrderWeight (G.induce C.supp) t T' =
          1 / ((Fintype.card C.supp - 1).choose (t - 1) : ℝ) := by
      intro T' _
      rw [htop, pathOrderWeight_top, pathOrderAuxWeight_def]
    have hcard_cl : #((G.induce C.supp).cliqueFinset t) = (Fintype.card C.supp).choose t :=
      card_cliqueFinset_induce_of_isClique hclC t
    rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one_div, hcard_cl]
    exact choose_div_choose_pred_eq (by omega) hcard_ge
  calc ∑ C : G.ConnectedComponent,
        ∑ T' ∈ (G.induce C.supp).cliqueFinset t, pathOrderWeight (G.induce C.supp) t T'
      = ∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ) / (t : ℝ) :=
        sum_congr rfl fun C _ ↦ hterm C
    _ = (∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ)) / (t : ℝ) := by
        simp_rw [div_eq_mul_inv, ← sum_mul]
    _ = (Fintype.card V : ℝ) / (t : ℝ) := by
        rw [← Nat.cast_sum, sum_card_connectedComponent_supp_eq G]

/-- **Localized Path-Order Equality Characterization**: for `2 ≤ t` and any finite simple graph
`G`, `∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T = Fintype.card V / t` holds if and only if `G`
is isomorphic to a disjoint union `cliqueUnion ns` of complete graphs of orders at least `t`. -/
theorem sum_pathOrderWeight_eq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T = (Fintype.card V : ℝ) / (t : ℝ) ↔
      ∃ (k : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧ Nonempty (G ≃g cliqueUnion ns) :=
  (sum_pathOrderWeight_eq_iff_components G ht).trans
    (nonempty_iso_cliqueUnion_iff G (t := t)).symm

end LocalPathOrderEquality

/-! ### 2. Luo's Clique Bound for Path-Free Graphs -/

section LuoPathBound

variable {V : Type*}

/-- **Luo's Clique Bound for Path-Free Graphs**: for `1 ≤ t ≤ r`, every `(pathGraph (r + 1))`-free
finite simple graph `G` satisfies
`(G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤ (Fintype.card V / r) * r.choose t`. -/
theorem copyCount_top_le_of_free_pathGraph [Fintype V] (G : SimpleGraph V) {r t : ℕ}
    (ht : 1 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (ht.trans htr)
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [G.copyCount_top_fin_one, Nat.choose_one_right, div_mul_cancel₀ _ hr_pos.ne']
  · rw [G.copyCount_top_eq_card_cliqueFinset t]
    have hlow : ∀ T ∈ G.cliqueFinset t,
        1 / ((r - 1).choose (t - 1) : ℝ) ≤ pathOrderWeight G t T := by
      intro T hT
      have hclT : G.IsNClique t T := mem_cliqueFinset_iff.mp hT
      rw [pathOrderWeight_def, ← pathOrderAuxWeight_def t (r - 1)]
      exact (strictAntiOn_pathOrderAuxWeight ht2).antitoneOn
        (sub_one_le_cliqueMaxPathLength hclT)
        (by omega : t - 1 ≤ r - 1)
        (cliqueMaxPathLength_le_of_free_pathGraph hG T)
    have hsum_le : (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) ≤
        (Fintype.card V : ℝ) / (t : ℝ) := by
      calc (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ)
          = ∑ _T ∈ G.cliqueFinset t, (1 / ((r - 1).choose (t - 1) : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T := sum_le_sum hlow
        _ ≤ (Fintype.card V : ℝ) / (t : ℝ) := sum_pathOrderWeight_le G ht2
    have hch_pos : (0 : ℝ) < ((r - 1).choose (t - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul := (div_le_iff₀ hch_pos).mp hsum_le
    have hid := choose_div_choose_pred_eq ht htr
    have hid' : ((r - 1).choose (t - 1) : ℝ) / (t : ℝ) = (r.choose t : ℝ) / (r : ℝ) := by
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff ht_ne hr_pos.ne']
      have h := (div_eq_div_iff hch_pos.ne' ht_ne).mp hid
      linarith
    calc (#(G.cliqueFinset t) : ℝ)
        ≤ (Fintype.card V : ℝ) * (((r - 1).choose (t - 1) : ℝ) / (t : ℝ)) :=
          hmul.trans_eq (by ring)
      _ = (Fintype.card V : ℝ) * ((r.choose t : ℝ) / (r : ℝ)) := by rw [hid']
      _ = ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by ring

/-- Extremal-number corollary of `copyCount_top_le_of_free_pathGraph`: for `1 ≤ t ≤ r` and all
`n : ℕ`, `ex(n, K_t, P_{r+1}) ≤ (n / r) * r.choose t`. -/
theorem generalizedExtremalNumber_top_pathGraph_le (n : ℕ) {r t : ℕ}
    (ht : 1 ≤ t) (htr : t ≤ r) :
    (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin t)) (pathGraph (r + 1)) : ℝ) ≤
      ((n : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  have hr1 : 1 ≤ r := ht.trans htr
  have hbot_free : (pathGraph (r + 1)).Free (⊥ : SimpleGraph (Fin n)) := by
    rintro ⟨f⟩
    have hadj : (pathGraph (r + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    exact absurd (f.toHom.map_rel hadj) (by simp)
  obtain ⟨G, hG, hcc⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
    (H := (⊤ : SimpleGraph (Fin t))) ⟨⊥, hbot_free⟩
  rw [← hcc]
  simpa [Fintype.card_fin] using copyCount_top_le_of_free_pathGraph G ht htr hG

/-- Componentwise equality characterization for Luo's path-free clique bound (`2 ≤ t ≤ r`):
equality holds if and only if every connected component of `G` is a clique of order `r`. -/
theorem copyCount_top_eq_of_free_pathGraph_iff_components [Fintype V] (G : SimpleGraph V)
    {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ C.supp.ncard = r := by
  classical
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((r - 1).choose (t - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨fun heq C ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [G.copyCount_top_eq_card_cliqueFinset t] at heq
    have hlow : ∀ T ∈ G.cliqueFinset t,
        pathOrderAuxWeight t (r - 1) ≤ pathOrderWeight G t T := by
      intro T hT
      have hclT : G.IsNClique t T := mem_cliqueFinset_iff.mp hT
      rw [pathOrderWeight_def]
      exact (strictAntiOn_pathOrderAuxWeight ht).antitoneOn
        (sub_one_le_cliqueMaxPathLength hclT) (by omega : t - 1 ≤ r - 1)
        (cliqueMaxPathLength_le_of_free_pathGraph hG T)
    have hsum1 : ∑ _T ∈ G.cliqueFinset t, pathOrderAuxWeight t (r - 1) ≤
        ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T := sum_le_sum hlow
    have hsum2 : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T ≤
        (Fintype.card V : ℝ) / (t : ℝ) := sum_pathOrderWeight_le G ht
    have hconst_sum : ∑ _T ∈ G.cliqueFinset t, pathOrderAuxWeight t (r - 1) =
        (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) := by
      rw [pathOrderAuxWeight_def, sum_const, nsmul_eq_mul, mul_one_div]
    have hends_eq : (#(G.cliqueFinset t) : ℝ) / ((r - 1).choose (t - 1) : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) := by
      have hid := (div_eq_div_iff hch_pos.ne' ht_pos.ne').mp
        (choose_div_choose_pred_eq (by omega : 1 ≤ t) htr)
      rw [div_eq_div_iff hch_pos.ne' ht_pos.ne']
      have heq' : (#(G.cliqueFinset t) : ℝ) * (r : ℝ) =
          (Fintype.card V : ℝ) * (r.choose t : ℝ) := by
        calc (#(G.cliqueFinset t) : ℝ) * (r : ℝ)
            = (((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ)) * (r : ℝ) := by rw [heq]
          _ = (Fintype.card V : ℝ) * (r.choose t : ℝ) := by
              rw [mul_right_comm, div_mul_cancel₀ _ hr_pos.ne']
      nlinarith
    have heq_w : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T =
        (Fintype.card V : ℝ) / (t : ℝ) := by linarith
    have heq_low : ∑ _T ∈ G.cliqueFinset t, pathOrderAuxWeight t (r - 1) =
        ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T := by linarith
    obtain ⟨hclC, hcardC_ge⟩ := (sum_pathOrderWeight_eq_iff_components G ht).mp heq_w C
    refine ⟨hclC, ?_⟩
    have hcard_fintype_ge : t ≤ Fintype.card C.supp := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hne_pow : ((univ : Finset C.supp).powersetCard t).Nonempty :=
      card_pos.mp (by rw [card_powersetCard, card_univ]; exact Nat.choose_pos hcard_fintype_ge)
    obtain ⟨T', hT'⟩ := hne_pow
    have hT'_card : #T' = t := (mem_powersetCard.mp hT').2
    let T₀ : Finset V := T'.map (Function.Embedding.subtype _)
    have hT₀_mem : T₀ ∈ G.cliqueFinset t := by
      rw [mem_cliqueFinset_iff, G.isNClique_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, by rw [card_map, hT'_card]⟩
      rcases mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', _, rfl⟩
      rcases mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', _, rfl⟩
      exact hclC a'.2 b'.2 hab
    have hterm_eq := (sum_eq_sum_iff_of_le hlow).mp heq_low T₀ hT₀_mem
    rw [pathOrderWeight_def] at hterm_eq
    have hbeta_eq : cliqueMaxPathLength G T₀ = r - 1 :=
      ((strictAntiOn_pathOrderAuxWeight ht).injOn (by omega : t - 1 ≤ r - 1)
        (sub_one_le_cliqueMaxPathLength (mem_cliqueFinset_iff.mp hT₀_mem)) hterm_eq).symm
    have hT'_ne : T'.Nonempty := card_pos.mp (by omega)
    have hbeta_comp : cliqueMaxPathLength G T₀ = Fintype.card C.supp - 1 := by
      rw [← cliqueMaxPathLength_induce_connectedComponent_supp G C hT'_ne,
        induce_eq_top_of_isClique hclC, cliqueMaxPathLength_top]
    have hncard_eq : Fintype.card C.supp = C.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  · rw [G.copyCount_top_eq_card_cliqueFinset t,
      G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t)]
    have hterm_cl : ∀ C : G.ConnectedComponent,
        #((G.induce C.supp).cliqueFinset t) = r.choose t := by
      intro C
      obtain ⟨hclC, hcardC⟩ := hcomp C
      have hfc : Fintype.card C.supp = r := by
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rw [card_cliqueFinset_induce_of_isClique hclC t, hfc]
    have hcardV : Fintype.card V = Fintype.card G.ConnectedComponent * r := by
      rw [← sum_card_connectedComponent_supp_eq G]
      have hfc : ∀ C : G.ConnectedComponent, Fintype.card C.supp = r := fun C ↦ by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (hcomp C).2]
      simp [hfc]
    simp only [hterm_cl, sum_const, card_univ, smul_eq_mul, Nat.cast_mul, hcardV]
    rw [mul_div_cancel_right₀ _ hr_pos.ne']

/-- **Luo's Equality Characterization for Path-Free Graphs**: for `2 ≤ t ≤ r` and any
`(pathGraph (r + 1))`-free finite simple graph `G`,
`(G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) = (Fintype.card V / r) * r.choose t` holds if and
only if `r ∣ Fintype.card V` and `G` is isomorphic to a disjoint union of `Fintype.card V / r`
copies of `K_r`. -/
theorem copyCount_top_eq_of_free_pathGraph_iff [Fintype V] (G : SimpleGraph V) {r t : ℕ}
    (ht : 2 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
      r ∣ Fintype.card V ∧
        Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card V / r) ↦ r)) :=
  (copyCount_top_eq_of_free_pathGraph_iff_components G ht htr hG).trans
    (nonempty_iso_cliqueUnion_const_iff G (by omega : 1 ≤ r)).symm

end LuoPathBound

/-! ### 3. Counterexamples, Boundary Witnesses, and Benchmark Witness -/

/-- Connected counterexample on `P₃` (`pathGraph 3`, `n = 3`, `r = 3`, `t = 1`) demonstrating that
the `2 ≤ t` guard in `copyCount_top_eq_of_free_pathGraph_iff` cannot be relaxed to `1 ≤ t` even
when `G` is connected and `r ∣ n`: `pathGraph 3` is connected, `(pathGraph 4)`-free, satisfies
`3 ∣ 3`, and attains `((pathGraph 3).copyCount K₁ : ℝ) = (3 / 3) * 3.choose 1`, yet is not
isomorphic to `cliqueUnion (fun _ : Fin (3 / 3) ↦ 3) ≅ K₃`. -/
theorem pathGraph_three_luo_one_counterexample :
    (pathGraph 3).Connected ∧
      (pathGraph 4).Free (pathGraph 3) ∧
      3 ∣ Fintype.card (Fin 3) ∧
      ((pathGraph 3).copyCount (⊤ : SimpleGraph (Fin 1)) : ℝ) =
        ((Fintype.card (Fin 3) : ℝ) / (3 : ℝ)) * ((3 : ℕ).choose 1 : ℝ) ∧
      ¬Nonempty (pathGraph 3 ≃g cliqueUnion (fun _ : Fin (Fintype.card (Fin 3) / 3) ↦ 3)) := by
  have hadj01 : (pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (pathGraph 3).Adj 1 2 := by decide
  have hconn : (pathGraph 3).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.reachable.trans hadj12.reachable
    · exact hadj01.symm.reachable
    · exact .rfl
    · exact hadj12.reachable
    · exact hadj12.symm.reachable.trans hadj01.symm.reachable
    · exact hadj12.symm.reachable
    · exact .rfl
  have hfree : (pathGraph 4).Free (pathGraph 3) := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_embedding f.toEmbedding
    simp at hcard
  have hnot_iso :
      ¬Nonempty (pathGraph 3 ≃g cliqueUnion (fun _ : Fin (Fintype.card (Fin 3) / 3) ↦ 3)) := by
    rintro ⟨e⟩
    have hdiv : Fintype.card (Fin 3) / 3 = 1 := by decide
    have hfst : (e 0).1 = (e 2).1 := Fin.ext <| by
      have h0 : (e 0).1.val < 1 := (e 0).1.isLt.trans_eq hdiv
      have h2 : (e 2).1.val < 1 := (e 2).1.isLt.trans_eq hdiv
      omega
    have hadj_cu : (cliqueUnion (fun _ : Fin (Fintype.card (Fin 3) / 3) ↦ 3)).Adj (e 0) (e 2) :=
      cliqueUnion_adj.mpr ⟨e.injective.ne (by decide), hfst⟩
    have hadj02 : (pathGraph 3).Adj 0 2 := e.map_rel_iff.mp hadj_cu
    exact absurd hadj02 (by decide)
  refine ⟨hconn, hfree, by rw [Fintype.card_fin], ?_, hnot_iso⟩
  rw [(pathGraph 3).copyCount_top_fin_one, Fintype.card_fin]
  norm_num

/-- Universal negation showing sharpness of `2 ≤ t` in `copyCount_top_eq_of_free_pathGraph_iff`:
at `t = 1` (witnessed on `G = pathGraph 3` with `n = 3`, `r = 3`), equality holds in Luo's bound
without `G` being a disjoint union of copies of `K_r`. -/
theorem not_forall_copyCount_top_eq_luo_one_iff :
    ¬∀ (n r t : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ t → t ≤ r → (pathGraph (r + 1)).Free G →
        ((G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
            ((Fintype.card (Fin n) : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ↔
          r ∣ Fintype.card (Fin n) ∧
            Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card (Fin n) / r) ↦ r))) := by
  intro h
  obtain ⟨_, hfree, _, heq, hnot_iso⟩ := pathGraph_three_luo_one_counterexample
  exact hnot_iso ((h 3 3 1 (pathGraph 3) le_rfl (by omega) hfree).mp heq).2

/-- Sharpness of the `1 ≤ t` guard in `copyCount_top_le_of_free_pathGraph` under `0`-indexed `ℕ`:
at `t = 0`, `r = 2`, and `G = (⊥ : SimpleGraph (Fin 1))`, `G` is `(pathGraph 3)`-free with `1 ≤ r`
and `t ≤ r`, yet `(G.copyCount (⊤ : SimpleGraph (Fin 0)) : ℝ) = 1 > (1 / 2) * 2.choose 0`. -/
theorem not_forall_copyCount_top_le_luo_zero :
    ¬∀ (n r t : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ r → t ≤ r → (pathGraph (r + 1)).Free G →
        (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
          ((Fintype.card (Fin n) : ℝ) / (r : ℝ)) * (r.choose t : ℝ) := by
  intro h
  have hfree : (pathGraph 3).Free (⊥ : SimpleGraph (Fin 1)) := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_embedding f.toEmbedding
    simp at hcard
  have hspec := h 1 2 0 ⊥ (by omega) (by omega) hfree
  have hcl0 : ((⊥ : SimpleGraph (Fin 1)).cliqueFinset 0) = {∅} := by
    ext S
    rw [mem_cliqueFinset_iff, mem_singleton, (⊥ : SimpleGraph (Fin 1)).isNClique_iff]
    exact ⟨fun h ↦ card_eq_zero.mp h.2, fun h ↦ by subst h; simp⟩
  rw [(⊥ : SimpleGraph (Fin 1)).copyCount_top_eq_card_cliqueFinset 0, hcl0, card_singleton,
    Fintype.card_fin] at hspec
  norm_num at hspec

/-- Non-degenerate benchmark witness on $2 K_3$ (`cliqueUnion (fun _ : Fin 2 ↦ 3)`, `6` vertices)
at `t = 3`, `r = 3`: `2 K₃` is `(pathGraph 4)`-free, contains `2` triangles, and attains equality
in both `sum_pathOrderWeight_le` (`2 = 6 / 3`) and `copyCount_top_le_of_free_pathGraph`
(`2 = (6 / 3) * 3.choose 3`). -/
theorem cliqueUnion_two_three_pathOrder_witness :
    let G := cliqueUnion (fun _ : Fin 2 ↦ 3)
    (pathGraph 4).Free G ∧
      #(G.cliqueFinset 3) = 2 ∧
      ∑ T ∈ G.cliqueFinset 3, pathOrderWeight G 3 T =
        (Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ) ∧
      (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ)) * ((3 : ℕ).choose 3 : ℝ) ∧
      3 ∣ Fintype.card (Σ _ : Fin 2, Fin 3) := by
  dsimp only
  let G := cliqueUnion (fun _ : Fin 2 ↦ 3)
  have hcard : Fintype.card (Σ _ : Fin 2, Fin 3) = 6 := by
    rw [card_cliqueUnion_verts]; decide
  have hfree : (pathGraph 4).Free G := by
    rintro ⟨f⟩
    have hadj01 : G.Adj (f 0) (f 1) := f.toHom.map_rel (by decide : (pathGraph 4).Adj 0 1)
    have hadj12 : G.Adj (f 1) (f 2) := f.toHom.map_rel (by decide : (pathGraph 4).Adj 1 2)
    have hadj23 : G.Adj (f 2) (f 3) := f.toHom.map_rel (by decide : (pathGraph 4).Adj 2 3)
    have h01 := (cliqueUnion_adj.mp hadj01).2
    have h12 := (cliqueUnion_adj.mp hadj12).2
    have h23 := (cliqueUnion_adj.mp hadj23).2
    have hfst : ∀ i : Fin 4, (f i).1 = (f 0).1 := fun i ↦ by
      fin_cases i <;> [rfl; exact h01.symm; exact (h01.trans h12).symm;
        exact ((h01.trans h12).trans h23).symm]
    have hinj2 : Function.Injective (fun i : Fin 4 ↦ (f i).2) := fun i j hij ↦
      f.injective (Sigma.ext ((hfst i).trans (hfst j).symm) (heq_of_eq hij))
    have hle := Fintype.card_le_of_injective _ hinj2
    simp at hle
  have heq_w : ∑ T ∈ G.cliqueFinset 3, pathOrderWeight G 3 T =
      (Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ) :=
    (sum_pathOrderWeight_eq_iff G (by omega)).mpr ⟨2, fun _ ↦ 3, fun _ ↦ le_rfl, ⟨Iso.refl⟩⟩
  have heq_luo : (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
      ((Fintype.card (Σ _ : Fin 2, Fin 3) : ℝ) / (3 : ℝ)) * ((3 : ℕ).choose 3 : ℝ) := by
    refine (copyCount_top_eq_of_free_pathGraph_iff G (by omega) le_rfl hfree).mpr ⟨?_, ?_⟩
    · rw [hcard]; omega
    · have hdiv : Fintype.card (Σ _ : Fin 2, Fin 3) / 3 = 2 := by rw [hcard]
      rw [hdiv]; exact ⟨Iso.refl⟩
  have hcl_card : #(G.cliqueFinset 3) = 2 := by
    rw [← G.copyCount_top_eq_card_cliqueFinset 3]
    have hreal : (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) = ((2 : ℕ) : ℝ) := by
      rw [heq_luo, hcard]; norm_num
    exact_mod_cast hreal
  exact ⟨hfree, hcl_card, heq_w, heq_luo, by rw [hcard]; omega⟩

end Papers.arxiv_2301_05678
