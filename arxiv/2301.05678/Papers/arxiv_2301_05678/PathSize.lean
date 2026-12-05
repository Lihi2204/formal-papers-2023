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
public import Papers.arxiv_2301_05678.LongestPath

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Localized Clique Bounds by Maximum Path Length in Graphs of Fixed Size

Formalization of Section 4.2 ("Paths in graphs of fixed size") of Kirsch and Nir, *A Localized
Approach to Generalized Turán Problems* (`arXiv:2301.05678v2`), proved under standard Lean axioms.

## Main declarations

* Weight $p'_G$: `pathSizeAuxWeight`, `pathSizeWeight`, `choose_sub_one_cliqueMaxPathLength_pos`,
  `pathSizeWeight_pos`, `strictAntiOn_pathSizeAuxWeight`.
* Localized fixed-size path bound and equality: `sum_pathSizeWeight_eq_sum_connectedComponent`,
  `sum_pathSizeWeight_le`, `sum_pathSizeWeight_eq_iff_components`, `sum_pathSizeWeight_eq_iff`.
* Chakraborti–Chen path-free bound, `mex` corollary, equality, and witnesses:
  `copyCount_top_le_of_free_pathGraph_edges`, `generalizedEdgeExtremalNumber_top_pathGraph_le`,
  `copyCount_top_eq_of_free_pathGraph_edges_iff_components`,
  `copyCount_top_eq_of_free_pathGraph_edges_iff`,
  `copyCount_top_eq_of_free_pathGraph_edges_iff_of_one_le_degree`,
  `top_three_sum_bot_one_cc_mex_counterexample`,
  `cliqueUnion_two_three_sum_bot_one_pathSize_witness`.

## Source correspondence & errata

From `version2.tex`, §4.2 (`subsec:pathsize`, lines 396–475):
`thm:local_mex_path` (`sum_pathSizeWeight_le`, `sum_pathSizeWeight_eq_iff`) and `thm:cc_mex_paths`
(`copyCount_top_le_of_free_pathGraph_edges`, `copyCount_top_eq_of_free_pathGraph_edges_iff`).
In `thm:cc_mex_paths` (lines 462–463), the equality characterization omits isolated vertices: at
$t = r = 3$, $G = K_3 \sqcup K_1$ (`(⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))`) has
$3$ edges, is $P_4$-free, and attains equality while not being isomorphic to $K_3$
(`top_three_sum_bot_one_cc_mex_counterexample`); minimum degree $\ge 1$ excludes isolated vertices
(`copyCount_top_eq_of_free_pathGraph_edges_iff_of_one_le_degree`).
-/

public section
namespace Papers.arxiv_2301_05678
open Finset SimpleGraph

/-! ### 1. Localized Path-Size Weight $p'_G(T)$ -/

section PathSizeWeight
variable {V : Type*}

/-- Auxiliary weight $1 / \binom{k - 1}{t - 2}$ for localized fixed-size path weighting. -/
noncomputable def pathSizeAuxWeight (t k : ℕ) : ℝ := 1 / ((k - 1).choose (t - 2) : ℝ)
/-- Definitional unfolding of `pathSizeAuxWeight`. -/
theorem pathSizeAuxWeight_def (t k : ℕ) :
    pathSizeAuxWeight t k = 1 / ((k - 1).choose (t - 2) : ℝ) := by rfl
/-- For `t ≤ 2`, `pathSizeAuxWeight t k = 1`. -/
theorem pathSizeAuxWeight_of_le_two {t : ℕ} (ht : t ≤ 2) (k : ℕ) : pathSizeAuxWeight t k = 1 := by
  rw [pathSizeAuxWeight_def, show t - 2 = 0 by omega, Nat.choose_zero_right, Nat.cast_one,
    div_one]
/-- Localized fixed-size path weight $p'_G(T) = 1 / \binom{\beta_G(T) - 1}{t - 2}$. -/
noncomputable def pathSizeWeight (G : SimpleGraph V) (t : ℕ) (T : Finset V) : ℝ :=
  pathSizeAuxWeight t (cliqueMaxPathLength G T)
/-- Definitional unfolding of `pathSizeWeight`. -/
theorem pathSizeWeight_def (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    pathSizeWeight G t T = pathSizeAuxWeight t (cliqueMaxPathLength G T) := by rfl
/-- Explicit reciprocal-binomial form of `pathSizeWeight`. -/
theorem pathSizeWeight_eq_one_div (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    pathSizeWeight G t T = 1 / ((cliqueMaxPathLength G T - 1).choose (t - 2) : ℝ) := by rfl
/-- On `⊤ : SimpleGraph V`, `pathSizeWeight` equals `pathSizeAuxWeight t (Fintype.card V - 1)`. -/
@[simp, grind =]
theorem pathSizeWeight_top [Fintype V] (t : ℕ) (T : Finset V) :
    pathSizeWeight (⊤ : SimpleGraph V) t T = pathSizeAuxWeight t (Fintype.card V - 1) := by
  rw [pathSizeWeight_def, cliqueMaxPathLength_top]
/-- Positivity of `(cliqueMaxPathLength G T - 1).choose (t - 2)` on `t`-cliques. -/
theorem choose_sub_one_cliqueMaxPathLength_pos [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (hT : G.IsNClique t T) : 0 < (cliqueMaxPathLength G T - 1).choose (t - 2) := by
  have hle := sub_one_le_cliqueMaxPathLength hT; exact Nat.choose_pos (by omega)
/-- Every `t`-clique `T` in a finite graph `G` has strictly positive `pathSizeWeight`. -/
theorem pathSizeWeight_pos [Finite V] {G : SimpleGraph V} {t : ℕ} {T : Finset V}
    (hT : G.IsNClique t T) : 0 < pathSizeWeight G t T :=
  pathSizeWeight_eq_one_div G t T ▸
    one_div_pos.mpr (Nat.cast_pos.mpr (choose_sub_one_cliqueMaxPathLength_pos hT))

private lemma cast_choose_lt_cast_choose {k a b : ℕ} (hk : 1 ≤ k) (ha : k ≤ a) (hab : a < b) :
    (a.choose k : ℝ) < (b.choose k : ℝ) := by
  rw [← genChoose_natCast, ← genChoose_natCast]
  have hka : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hkb : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab.le
  exact strictMonoOn_genChoose hk (Set.mem_Ici.mpr (by linarith))
    (Set.mem_Ici.mpr (by linarith)) (by exact_mod_cast hab)
/-- For `3 ≤ t`, `pathSizeAuxWeight t` is strictly decreasing on `Set.Ici (t - 1)`. -/
theorem strictAntiOn_pathSizeAuxWeight {t : ℕ} (ht : 3 ≤ t) :
    StrictAntiOn (pathSizeAuxWeight t) (Set.Ici (t - 1)) := by
  intro a ha b _ hab; rw [Set.mem_Ici] at ha; rw [pathSizeAuxWeight_def, pathSizeAuxWeight_def]
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (cast_choose_lt_cast_choose (by omega) (by omega) (by omega))
end PathSizeWeight

/-! ### 2. Localized Fixed-Size Path Inequality and Equality Characterization -/

section LocalPathSizeBound
universe u
variable {V : Type u}

private lemma fintype_card_eq_ncard (S : Set V) [Fintype S] : Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
private lemma finiteCC [Finite V] (G : SimpleGraph V) : Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
private lemma mul_choose_eq_mul_choose_pred {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (t : ℝ) * (n.choose t : ℝ) = (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) := by
  have habs := genChoose_mul_genChoose_sub (n : ℝ) (i := 1) (t := t) ht
  rw [genChoose_natCast, show (n : ℝ) - ((1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (ht.trans htn)],
    genChoose_natCast, genChoose_natCast, Nat.choose_one_right, Nat.choose_one_right] at habs
  linarith
private lemma choose_div_choose_sub_two_eq {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    (n.choose t : ℝ) / ((n - 2).choose (t - 2) : ℝ) = (n.choose 2 : ℝ) / (t.choose 2 : ℝ) := by
  have habs := genChoose_mul_genChoose_sub (n : ℝ) (i := 2) (t := t) ht
  rw [genChoose_natCast, show (n : ℝ) - ((2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (ht.trans htn), Nat.cast_ofNat],
    genChoose_natCast, genChoose_natCast] at habs
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne')]; linarith
private lemma nat_lt_two_pow_pred : ∀ {t : ℕ}, 3 ≤ t → t < 2 ^ (t - 1)
  | 3, _ => by norm_num
  | t + 4, _ => by
    have hih := nat_lt_two_pow_pred (t := t + 3) (by omega)
    have hpow : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ']
    change t + 4 < 2 ^ (t + 3); change t + 3 < 2 ^ (t + 2) at hih; omega
private lemma map_subtype_subtype_eq {p : V → Prop} [DecidablePred p] {u : Finset V}
    (hu : ∀ x ∈ u, p x) : (u.subtype p).map (Function.Embedding.subtype p) = u := by
  ext x; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hu x hx, hx⟩⟩
private lemma card_edgeFinset_eq_card_cliqueFinset_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #G.edgeFinset = #(G.cliqueFinset 2) := by
  rw [← G.copyCount_top_fin_two, G.copyCount_top_eq_card_cliqueFinset 2]
private lemma sum_card_edgeFinset_connectedComponent_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, #(G.induce C.supp).edgeFinset = #G.edgeFinset := by
  classical
  simp_rw [card_edgeFinset_eq_card_cliqueFinset_two]
  exact (G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ 2)).symm
private lemma sum_card_edgeFinset_connectedComponent_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] (d : ℝ) :
    (∑ C : G.ConnectedComponent, (#(G.induce C.supp).edgeFinset : ℝ) / d) =
      (#G.edgeFinset : ℝ) / d := by
  simp_rw [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_card_edgeFinset_connectedComponent_eq G]
private lemma cliqueFinset_eq_empty_of_card_edgeFinset_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hlt : #G.edgeFinset < t.choose 2) :
    G.cliqueFinset t = ∅ := by
  ext T; simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]; intro hT
  have hle : t.choose 2 ≤ #G.edgeFinset := by
    rw [card_edgeFinset_eq_card_cliqueFinset_two, ← hT.card_eq, ← card_powersetCard 2 T]
    exact card_le_card fun e he ↦ by
      rw [mem_powersetCard] at he; exact mem_cliqueFinset_iff.mpr ⟨hT.isClique.subset he.1, he.2⟩
  omega

/-- Connected-component decomposition of the localized fixed-size path weight sum (`1 ≤ t`). -/
theorem sum_pathSizeWeight_eq_sum_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T =
      ∑ C : G.ConnectedComponent,
        ∑ T' ∈ (G.induce C.supp).cliqueFinset t, pathSizeWeight (G.induce C.supp) t T' := by
  classical
  rw [Finset.sum_sigma' (univ : Finset G.ConnectedComponent)
    (fun C ↦ (G.induce C.supp).cliqueFinset t)
    (fun C T' ↦ pathSizeWeight (G.induce C.supp) t T')]
  refine (sum_bij (fun p _ ↦ p.2.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨C, T'⟩ hCT'
    simpa only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff]
      using hCT'
  · rintro ⟨C₁, T₁⟩ h₁ ⟨C₂, T₂⟩ _ heq
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff] at h₁
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [h₁.card_eq]; omega : 0 < #T₁)
    rcases mem_map.mp (heq ▸ mem_map_of_mem _ hx) with ⟨y, _, hyx⟩
    have hyx' : y.1 = x.1 := hyx
    have hC : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex x.2 (hyx' ▸ y.2)
    subst hC; exact Sigma.ext rfl (heq_of_eq (Finset.map_injective _ heq))
  · intro T hT; rw [mem_cliqueFinset_iff] at hT
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hT.card_eq]; omega : 0 < #T)
    let C := G.connectedComponentMk v
    have hTC : ∀ w ∈ T, w ∈ C.supp := fun w hw ↦
      if hvw : v = w then hvw ▸ rfl else (C.mem_supp_congr_adj (hT.isClique hv hw hvw)).mp rfl
    have hmap := map_subtype_subtype_eq (p := (· ∈ C.supp)) hTC
    exact ⟨⟨C, T.subtype (· ∈ C.supp)⟩, by
      simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff, hmap]
      exact hT, hmap⟩
  · rintro ⟨C, T'⟩ hCT'; simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff] at hCT'
    rw [pathSizeWeight_def, pathSizeWeight_def,
      cliqueMaxPathLength_induce_connectedComponent_supp G C
        (card_pos.mp (by rw [hCT'.card_eq]; omega))]

private lemma induce_eq_top_of_isClique {G : SimpleGraph V} {S : Set V} (hcl : G.IsClique S) :
    G.induce S = (⊤ : SimpleGraph S) := by
  ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
  exact ⟨fun h ↦ Subtype.coe_ne_coe.mp h.ne, fun hne ↦ hcl x.2 y.2 (Subtype.coe_ne_coe.mpr hne)⟩
private lemma card_cliqueFinset_induce_of_isClique {G : SimpleGraph V} {S : Set V} [Fintype S]
    [DecidableEq S] [DecidableRel (G.induce S).Adj] (hcl : G.IsClique S) (t : ℕ) :
    #((G.induce S).cliqueFinset t) = (Fintype.card S).choose t := by
  have heq : (G.induce S).cliqueFinset t = univ.powersetCard t := by
    ext T'; rw [mem_cliqueFinset_iff, mem_powersetCard, (G.induce S).isNClique_iff]
    exact ⟨fun h ↦ ⟨subset_univ _, h.2⟩,
      fun ⟨_, hc⟩ ↦ ⟨fun a _ b _ hab ↦ hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab), hc⟩⟩
  rw [heq, card_powersetCard, card_univ]
private lemma card_edgeFinset_induce_eq_zero_of_card_one {G : SimpleGraph V} {S : Set V}
    [Fintype S] [DecidableRel (G.induce S).Adj] (hfc : Fintype.card S = 1) :
    #(G.induce S).edgeFinset = 0 := by
  have hle := (G.induce S).card_edgeFinset_le_card_choose_two
  rw [hfc, show (1 : ℕ).choose 2 = 0 by decide] at hle; omega
private lemma isClique_univ_of_card_edgeFinset_eq_choose_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heq : #G.edgeFinset = (Fintype.card V).choose 2) :
    G.IsClique (Set.univ : Set V) := by
  classical
  rw [card_edgeFinset_eq_card_cliqueFinset_two] at heq
  have hsub : G.cliqueFinset 2 ⊆ univ.powersetCard 2 := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ e, (mem_cliqueFinset_iff.mp he).card_eq⟩
  have hfin := eq_of_subset_of_card_le hsub (by rw [card_powersetCard, card_univ, heq])
  intro x _ y _ hxy
  exact (mem_cliqueFinset_iff.mp (hfin ▸ mem_powersetCard.mpr ⟨subset_univ _, card_pair hxy⟩))
    |>.isClique (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y)) hxy
private lemma le_card_verts_of_choose_two_le_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hm : t.choose 2 ≤ #G.edgeFinset) :
    t ≤ Fintype.card V := by
  have hle := hm.trans G.card_edgeFinset_le_card_choose_two
  by_contra! hlt
  by_cases hn2 : 2 ≤ Fintype.card V
  · exact not_lt_of_ge (by exact_mod_cast hle) (cast_choose_lt_cast_choose (by omega) hn2 hlt)
  · have := (Nat.choose_pos (by omega : 2 ≤ t)).trans_le
      (hle.trans_eq (Nat.choose_eq_zero_of_lt (by omega))); omega

private lemma spanning_isPath_pathSizeWeight_le_and_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hmt : t.choose 2 ≤ #G.edgeFinset) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hplen : p.length = Fintype.card V - 1) (hpsupp : ∀ x : V, x ∈ p.support) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T ≤ (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) ∧
      (∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T = (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) →
        G.IsClique (Set.univ : Set V) ∧ t ≤ Fintype.card V) := by
  have htn : t ≤ Fintype.card V := le_card_verts_of_choose_two_le_edges ht hmt
  have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨x, ⟨hx1, hx_eq⟩, -⟩ := existsUnique_genChoose_eq (by omega : 1 ≤ 2)
    (Nat.cast_nonneg #G.edgeFinset)
  have htx : (t : ℝ) ≤ x := (genChoose_le_genChoose_iff (by omega : 1 ≤ 2)
    (by norm_num; exact_mod_cast (by omega : 1 ≤ t)) hx1).mp
    (by rw [genChoose_natCast, hx_eq]; exact_mod_cast hmt)
  have hm_pos : 1 ≤ #G.edgeFinset := (Nat.choose_pos (by omega : 2 ≤ t)).trans_le hmt
  have h3t : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hxV := le_card_verts_of_card_edgeFinset_eq_genChoose G hm_pos (by linarith) hx_eq.symm
  have hcl_le : (#(G.cliqueFinset t) : ℝ) ≤ genChoose x t :=
    G.copyCount_top_eq_card_cliqueFinset t ▸
      copyCount_top_le_genChoose G (by omega) (by linarith) hx_eq.symm
  have htsub : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hx2_pos : 0 < genChoose (x - 2) (t - 2) := (genChoose_pos_iff (by omega)).mpr (by linarith)
  have hden_le : genChoose (x - 2) (t - 2) ≤ ((Fintype.card V - 2).choose (t - 2) : ℝ) := by
    rw [← genChoose_natCast, Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat]
    exact monotone_genChoose (t - 2) (by linarith)
  have habs := genChoose_mul_genChoose_sub x (i := 2) (t := t) (by omega)
  rw [Nat.cast_ofNat, hx_eq] at habs
  have hdiv_eq : genChoose x t / genChoose (x - 2) (t - 2) =
      (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
    rw [div_eq_div_iff hx2_pos.ne' ht2_pos.ne']; linarith
  have hw : ∀ T ∈ G.cliqueFinset t,
      pathSizeWeight G t T = 1 / ((Fintype.card V - 2).choose (t - 2) : ℝ) := fun T _ ↦ by
    rw [pathSizeWeight_eq_one_div,
      cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath hp hplen hpsupp T,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]
  have hlhs_eq : ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T =
      (#(G.cliqueFinset t) : ℝ) / ((Fintype.card V - 2).choose (t - 2) : ℝ) := by
    rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one_div]
  have hstep1 := div_le_div_of_nonneg_left (Nat.cast_nonneg #(G.cliqueFinset t)) hx2_pos hden_le
  have hstep2 := div_le_div_of_nonneg_right hcl_le hx2_pos.le
  refine ⟨hlhs_eq.trans_le ((hstep1.trans hstep2).trans_eq hdiv_eq), fun heq ↦ ?_⟩
  have hcl_pos : 0 < (#(G.cliqueFinset t) : ℝ) := by
    by_contra hle0; have := div_pos (Nat.cast_pos.mpr hm_pos) ht2_pos
    rw [le_antisymm (not_lt.mp hle0) (Nat.cast_nonneg _), zero_div] at hlhs_eq; linarith
  have hden_eq : genChoose (x - 2) (t - 2) =
      genChoose ((Fintype.card V - 2 : ℕ) : ℝ) (t - 2) := by
    rw [genChoose_natCast]
    exact mul_left_cancel₀ hcl_pos.ne'
      ((div_eq_div_iff (hx2_pos.trans_le hden_le).ne' hx2_pos.ne').mp (by linarith))
  have hleV : ((t - 2 : ℕ) : ℝ) ≤ ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t - 2 ≤ Fintype.card V - 2)
  have hx_sub_eq :=
    (genChoose_eq_genChoose_iff (by omega : 1 ≤ t - 2) (by linarith) (by linarith)).mp hden_eq
  rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat] at hx_sub_eq
  rw [show x = (Fintype.card V : ℝ) by linarith, genChoose_natCast] at hx_eq
  exact ⟨isClique_univ_of_card_edgeFinset_eq_choose_two (by exact_mod_cast hx_eq.symm), htn⟩

private lemma longest_isPath_pathSizeWeight_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) {v w : V} {p : G.Walk v w}
    (hp : p.IsPath) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hdeg1 : 1 ≤ G.degree v) (hdeg2 : 2 * G.degree v ≤ p.length)
    (hnb : ∀ x : V, G.Adj v x → x ∈ p.support)
    (hG'_le : ∑ T' ∈ (G.induce ({v}ᶜ : Set V)).cliqueFinset t,
      pathSizeWeight (G.induce ({v}ᶜ : Set V)) t T' ≤
        (#(G.induce ({v}ᶜ : Set V)).edgeFinset : ℝ) / (t.choose 2 : ℝ)) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T < (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) := by
  classical
  let G' := G.induce ({v}ᶜ : Set V)
  have hcard_eG' : #G'.edgeFinset = #G.edgeFinset - G.degree v := by
    rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  have hout_eq : ∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathSizeWeight G t T =
      ∑ T' ∈ G'.cliqueFinset t, pathSizeWeight G t (T'.map (Function.Embedding.subtype _)) := by
    refine (sum_bij (fun T' _ ↦ T'.map (Function.Embedding.subtype _)) ?_
      (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ fun _ _ ↦ rfl).symm
    · intro T' hT'; rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hT'
      exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hT',
        fun hv ↦ by rcases mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv⟩
    · intro T hT; rw [mem_filter, mem_cliqueFinset_iff] at hT
      have hmap := map_subtype_subtype_eq (p := (· ∈ ({v}ᶜ : Set V)))
        fun x hx hxv ↦ hT.2 (hxv ▸ hx)
      exact ⟨T.subtype _, by rw [mem_cliqueFinset_iff, isNClique_induce_iff, hmap]; exact hT.1,
        hmap⟩
  have hout_le : ∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathSizeWeight G t T ≤
      ((#G.edgeFinset : ℝ) - (G.degree v : ℝ)) / (t.choose 2 : ℝ) := by
    rw [hout_eq]; refine (sum_le_sum fun T' hT' ↦ ?_).trans
      (hG'_le.trans_eq (by rw [hcard_eG', Nat.cast_sub (G.degree_le_card_edgeFinset v)]))
    have hclT' : G'.IsNClique t T' := mem_cliqueFinset_iff.mp hT'
    rw [pathSizeWeight_def, pathSizeWeight_def]
    exact (strictAntiOn_pathSizeAuxWeight ht).antitoneOn (sub_one_le_cliqueMaxPathLength hclT')
      ((sub_one_le_cliqueMaxPathLength hclT').trans (cliqueMaxPathLength_induce_le G _ T'))
      (cliqueMaxPathLength_induce_le G _ T')
  have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hdeg1
  set R := (G.cliqueFinset t).filter (v ∈ ·)
  have hin_lt : ∑ T ∈ R, pathSizeWeight G t T < (G.degree v : ℝ) / (t.choose 2 : ℝ) := by
    by_cases hR : R.Nonempty
    · have hR_le := card_filter_mem_cliqueFinset_le_choose_degree G v t
      have hd_ge : t - 1 ≤ G.degree v := by
        by_contra hlt; have := (Nat.succ_le_of_lt (card_pos.mpr hR)).trans
          (hR_le.trans_eq (Nat.choose_eq_zero_of_lt (by omega))); omega
      set d := G.degree v; set r := p.length
      have hin_eq : ∀ T ∈ R, pathSizeWeight G t T = 1 / ((r - 1).choose (t - 2) : ℝ) := fun T hT ↦
        by rw [mem_filter, mem_cliqueFinset_iff] at hT; rw [pathSizeWeight_eq_one_div,
             cliqueMaxPathLength_eq_of_longest_isPath_of_mem hp hmax hnb hT.1.isClique hT.2]
      have hr1_pos : (0 : ℝ) < ((r - 1).choose (t - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hd_abs := mul_choose_eq_mul_choose_pred (n := d) (t := t - 1) (by omega) hd_ge
      have ht_abs := mul_choose_eq_mul_choose_pred (n := t) (t := 2) (by omega) (by omega)
      rw [show t - 1 - 1 = t - 2 by omega] at hd_abs
      rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right, Nat.cast_ofNat] at ht_abs
      have hdoub : (2 : ℝ) ^ (t - 2) * ((d - 1).choose (t - 2) : ℝ) ≤
          ((r - 2).choose (t - 2) : ℝ) := by
        have h1 := two_pow_mul_genChoose_le (x := ((d - 1 : ℕ) : ℝ)) (n := t - 2) (by omega)
        have h2 : genChoose (2 * ((d - 1 : ℕ) : ℝ)) (t - 2) ≤
            genChoose ((r - 2 : ℕ) : ℝ) (t - 2) :=
          monotone_genChoose (t - 2) (by exact_mod_cast (by omega : 2 * (d - 1) ≤ r - 2))
        rw [genChoose_natCast] at h1; rw [genChoose_natCast] at h2; exact h1.trans h2
      have hr_lt := cast_choose_lt_cast_choose (k := t - 2) (a := r - 2) (b := r - 1)
        (by omega) (by omega) (by omega)
      have hpow_lt : (t : ℝ) < 2 * (2 : ℝ) ^ (t - 2) := by
        have hp' : (t : ℝ) < (2 : ℝ) ^ (t - 1) := by exact_mod_cast nat_lt_two_pow_pred ht
        rwa [show (t - 1 : ℕ) = (t - 2) + 1 by omega, pow_succ'] at hp'
      have hR_real : (#R : ℝ) ≤ (d.choose (t - 1) : ℝ) := by exact_mod_cast hR_le
      have hd1_pos : (0 : ℝ) < ((d - 1).choose (t - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hm1 : (t : ℝ) * ((d - 1).choose (t - 2) : ℝ) < 2 * ((r - 1).choose (t - 2) : ℝ) := by
        nlinarith
      have hm2 : 2 * (#R : ℝ) * (t.choose 2 : ℝ) ≤
          (d : ℝ) * ((t : ℝ) * ((d - 1).choose (t - 2) : ℝ)) := by
        have : (0 : ℝ) ≤ (t : ℝ) := by positivity
        nlinarith
      rw [sum_congr rfl hin_eq, sum_const, nsmul_eq_mul, mul_one_div,
        div_lt_div_iff₀ hr1_pos ht2_pos]; nlinarith
    · rw [not_nonempty_iff_eq_empty.mp hR, sum_empty]; exact div_pos hd_pos ht2_pos
  rw [show ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T =
    (∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathSizeWeight G t T) +
      ∑ T ∈ R, pathSizeWeight G t T by rw [add_comm, sum_filter_add_sum_filter_not]]
  exact (add_lt_add_of_le_of_lt hout_le hin_lt).trans_eq (by ring)

private def PathSizeClaim {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (t : ℕ) : Prop :=
  (∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T ≤ (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ)) ∧
    (G.Connected → ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T =
        (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) →
      Fintype.card W = 1 ∨ (G.IsClique (Set.univ : Set W) ∧ t ≤ Fintype.card W))

private lemma pathSizeWeight_le_and_connected_eq (m : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] {t : ℕ},
      #G.edgeFinset = m → 3 ≤ t → PathSizeClaim G t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ _ G _ t hm ht; classical
    have hconn_both : ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
        [DecidableRel H.Adj], #H.edgeFinset = m → H.Connected → PathSizeClaim H t := by
      intro U _ _ H _ hmH hconn
      by_cases hmt : t.choose 2 ≤ #H.edgeFinset
      · have htn : t ≤ Fintype.card U := le_card_verts_of_choose_two_le_edges ht hmt
        rcases exists_spanning_isPath_or_longest_isPath hconn (by omega) with
          ⟨_, _, p, hp, hplen, hpsupp, _⟩ | ⟨v, _, p, hp, hmax, hdeg1, hdeg2, hnb⟩
        · exact (spanning_isPath_pathSizeWeight_le_and_eq ht hmt hp hplen hpsupp).imp_right
            fun h _ heq ↦ Or.inr (h heq)
        · let H' := H.induce ({v}ᶜ : Set U)
          have hm'_lt : #H'.edgeFinset < m := by
            have := H.degree_le_card_edgeFinset v
            have : #H'.edgeFinset = #H.edgeFinset - H.degree v := by
              rw [H.card_edgeFinset_induce_compl_singleton v,
                H.card_edgeFinset_deleteIncidenceSet v]
            omega
          have hlt := longest_isPath_pathSizeWeight_lt ht hp hmax hdeg1 hdeg2 hnb
            (ih #H'.edgeFinset hm'_lt H' rfl ht).1
          exact ⟨hlt.le, fun _ heq ↦ absurd heq hlt.ne⟩
      · rw [PathSizeClaim, cliqueFinset_eq_empty_of_card_edgeFinset_lt (lt_of_not_ge hmt),
          sum_empty]; refine ⟨by positivity, fun _ heq ↦ ?_⟩
        by_cases hm0 : #H.edgeFinset = 0
        · left; obtain ⟨u₀⟩ := hconn.nonempty
          have : Unique U := ⟨⟨u₀⟩, fun w ↦ by
            obtain ⟨p⟩ := hconn.preconnected w u₀
            cases p with
            | nil => rfl
            | @cons _ z _ hadj _ =>
              have := card_pos.mpr ⟨s(w, z), H.mem_edgeFinset.mpr hadj⟩; omega⟩
          exact Fintype.card_unique
        · have ht2_pos : (0 : ℝ) < (t.choose 2 : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          linarith [div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) ht2_pos]
    refine ⟨?_, fun hconn ↦ (hconn_both G hm hconn).2 hconn⟩
    have _ := finiteCC G; let _ := Fintype.ofFinite G.ConnectedComponent
    rw [sum_pathSizeWeight_eq_sum_connectedComponent G (by omega),
      ← sum_card_edgeFinset_connectedComponent_div G (t.choose 2 : ℝ)]
    refine sum_le_sum fun C _ ↦ ?_
    have hle_m : #(G.induce C.supp).edgeFinset ≤ m := by
      rw [← hm, ← sum_card_edgeFinset_connectedComponent_eq G]
      exact single_le_sum (f := fun C' : G.ConnectedComponent ↦ #(G.induce C'.supp).edgeFinset)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ C)
    exact (lt_or_eq_of_le hle_m).elim (fun hlt ↦ (ih _ hlt (G.induce C.supp) rfl ht).1)
      (fun heq_m ↦ (hconn_both (G.induce C.supp) heq_m C.connected_toSimpleGraph).1)

/-- **Localized Fixed-Size Path Clique Inequality**: for `3 ≤ t` and any finite simple graph `G`,
`∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T ≤ #G.edgeFinset / t.choose 2`. -/
theorem sum_pathSizeWeight_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T ≤ (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) :=
  (pathSizeWeight_le_and_connected_eq #G.edgeFinset G rfl ht).1

/-- Componentwise equality characterization for `sum_pathSizeWeight_le` (`3 ≤ t`): equality holds
iff every connected component of `G` is an isolated vertex or a clique of order at least `t`. -/
theorem sum_pathSizeWeight_eq_iff_components [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T = (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) ↔
      ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ (G.IsClique C.supp ∧ t ≤ C.supp.ncard) := by
  classical
  have _ := finiteCC G; let _ := Fintype.ofFinite G.ConnectedComponent
  refine ⟨fun heq C ↦ ?_, fun hcomp ↦ ?_⟩
  · have heqC := (sum_eq_sum_iff_of_le fun C' _ ↦ sum_pathSizeWeight_le (G.induce C'.supp) ht).mp
      ((sum_pathSizeWeight_eq_sum_connectedComponent G (t := t) (by omega)).symm.trans
        (heq.trans (sum_card_edgeFinset_connectedComponent_div G (t.choose 2 : ℝ)).symm)) C
      (mem_univ C)
    rcases (pathSizeWeight_le_and_connected_eq _ (G.induce C.supp) rfl ht).2
      C.connected_toSimpleGraph heqC with h1 | ⟨hcl, hge⟩
    · exact Or.inl ((fintype_card_eq_ncard C.supp).symm.trans h1)
    · exact Or.inr ⟨fun a ha b hb hab ↦ hcl (Set.mem_univ (⟨a, ha⟩ : C.supp))
        (Set.mem_univ (⟨b, hb⟩ : C.supp)) (Subtype.coe_ne_coe.mp hab),
        fintype_card_eq_ncard C.supp ▸ hge⟩
  · rw [sum_pathSizeWeight_eq_sum_connectedComponent G (by omega),
      ← sum_card_edgeFinset_connectedComponent_div G (t.choose 2 : ℝ)]
    refine sum_congr rfl fun C _ ↦ ?_
    rcases hcomp C with h1 | ⟨hclC, hcardC⟩
    · have hedge0 := card_edgeFinset_induce_eq_zero_of_card_one (G := G)
        ((fintype_card_eq_ncard C.supp).trans h1)
      rw [cliqueFinset_eq_empty_of_card_edgeFinset_lt
        (by rw [hedge0]; exact Nat.choose_pos (by omega)), sum_empty, hedge0, Nat.cast_zero,
        zero_div]
    · have hfc_ge : t ≤ Fintype.card C.supp := (fintype_card_eq_ncard C.supp).symm ▸ hcardC
      have hw : ∀ T' ∈ (G.induce C.supp).cliqueFinset t, pathSizeWeight (G.induce C.supp) t T' =
          1 / ((Fintype.card C.supp - 2).choose (t - 2) : ℝ) := fun T' _ ↦ by
        rw [pathSizeWeight_def, induce_eq_top_of_isClique hclC, cliqueMaxPathLength_top,
          pathSizeAuxWeight_def, show Fintype.card C.supp - 1 - 1 = Fintype.card C.supp - 2
            by omega]
      rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one_div,
        card_cliqueFinset_induce_of_isClique hclC t, card_edgeFinset_eq_card_cliqueFinset_two,
        card_cliqueFinset_induce_of_isClique hclC 2]
      exact choose_div_choose_sub_two_eq (by omega) hfc_ge

/-- **Localized Fixed-Size Path Equality Characterization**: for `3 ≤ t`, equality holds in
`sum_pathSizeWeight_le` iff `G` is isomorphic to a disjoint union of complete graphs of orders at
least `t` together with isolated vertices. -/
theorem sum_pathSizeWeight_eq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathSizeWeight G t T = (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) ↔
      ∃ (k m₀ : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧
        Nonempty (G ≃g (cliqueUnion ns ⊕g (⊥ : SimpleGraph (Fin m₀)))) :=
  (sum_pathSizeWeight_eq_iff_components G ht).trans (nonempty_iso_cliqueUnion_sum_bot_iff G).symm

/-! ### 3. Chakraborti–Chen Fixed-Size Path-Free Clique Bound -/

private lemma cc_ratio_eq {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (x : ℝ) :
    (x / (t.choose 2 : ℝ)) * (((r - 2).choose (t - 2) : ℝ)) =
      (x / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  have hr2_ne : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ht2_ne : (t.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_ne : ((r - 2).choose (t - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hid := (div_eq_div_iff hch_ne ht2_ne).mp
    (choose_div_choose_sub_two_eq (n := r) (t := t) (by omega) htr)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff ht2_ne hr2_ne]
  calc x * ((r - 2).choose (t - 2) : ℝ) * (r.choose 2 : ℝ)
      = x * ((r.choose 2 : ℝ) * ((r - 2).choose (t - 2) : ℝ)) := by ring
    _ = x * (r.choose t : ℝ) * (t.choose 2 : ℝ) := by rw [← hid]; ring
private lemma pathSizeAuxWeight_le_of_free_pathGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r)
    (hG : (pathGraph (r + 1)).Free G) {T : Finset V} (hT : T ∈ G.cliqueFinset t) :
    pathSizeAuxWeight t (r - 1) ≤ pathSizeWeight G t T :=
  pathSizeWeight_def G t T ▸ (strictAntiOn_pathSizeAuxWeight ht).antitoneOn
    (sub_one_le_cliqueMaxPathLength (mem_cliqueFinset_iff.mp hT)) (by omega : t - 1 ≤ r - 1)
    (cliqueMaxPathLength_le_of_free_pathGraph hG T)
private lemma sum_pathSizeAuxWeight_const [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (hr : 2 ≤ r) :
    ∑ _T ∈ G.cliqueFinset t, pathSizeAuxWeight t (r - 1) =
      (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ) := by
  rw [pathSizeAuxWeight_def, show r - 1 - 1 = r - 2 by omega, sum_const, nsmul_eq_mul,
    mul_one_div]

/-- **Chakraborti–Chen Fixed-Size Clique Bound for Path-Free Graphs** (`3 ≤ t ≤ r`). -/
theorem copyCount_top_le_of_free_pathGraph_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤
      ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  classical
  rw [G.copyCount_top_eq_card_cliqueFinset t]
  have hch_pos : (0 : ℝ) < ((r - 2).choose (t - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum_le : (#(G.cliqueFinset t) : ℝ) / ((r - 2).choose (t - 2) : ℝ) ≤
      (#G.edgeFinset : ℝ) / (t.choose 2 : ℝ) :=
    (sum_pathSizeAuxWeight_const G (r := r) (t := t) (by omega)).symm.trans_le
      ((sum_le_sum fun _ hT ↦ pathSizeAuxWeight_le_of_free_pathGraph ht htr hG hT).trans
        (sum_pathSizeWeight_le G ht))
  exact ((div_le_iff₀ hch_pos).mp hsum_le).trans_eq (cc_ratio_eq ht htr (#G.edgeFinset : ℝ))

/-- Generalized edge Turán corollary: `mex(m, K_t, P_{r+1}) ≤ (m / r.choose 2) * r.choose t`. -/
theorem generalizedEdgeExtremalNumber_top_pathGraph_le (m : ℕ) {r t : ℕ}
    (ht : 3 ≤ t) (htr : t ≤ r) :
    (generalizedEdgeExtremalNumber m (⊤ : SimpleGraph (Fin t)) (pathGraph (r + 1)) : ℝ) ≤
      ((m : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) := by
  rw [generalizedEdgeExtremalNumber_def]
  set S := {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧
    (pathGraph (r + 1)).Free G ∧ G.copyCount (⊤ : SimpleGraph (Fin t)) = k}
  by_cases hne : S.Nonempty
  · have hH : ∀ w : Fin t, ∃ w', (⊤ : SimpleGraph (Fin t)).Adj w w' := fun w ↦
      if hw : w.val = 0 then ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, hw]⟩
      else ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, hw]⟩
    obtain ⟨n, G, hmG, hFG, hcc⟩ := Nat.sSup_mem (s := S) hne
      (bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj hH m (pathGraph (r + 1)))
    classical
    have hm_fin : #G.edgeFinset = m := by
      rw [← hmG, Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
    rw [← hcc, ← hm_fin]; exact copyCount_top_le_of_free_pathGraph_edges G ht htr hFG
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

/-- Componentwise equality characterization for `copyCount_top_le_of_free_pathGraph_edges`. -/
theorem copyCount_top_eq_of_free_pathGraph_edges_iff_components [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
      ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ (G.IsClique C.supp ∧ C.supp.ncard = r) := by
  classical
  have _ := finiteCC G; let _ := Fintype.ofFinite G.ConnectedComponent
  have hr2_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_pos : (0 : ℝ) < ((r - 2).choose (t - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨fun heq C ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [G.copyCount_top_eq_card_cliqueFinset t, ← cc_ratio_eq ht htr (#G.edgeFinset : ℝ)] at heq
    have hends_eq := (div_eq_iff hch_pos.ne').mpr heq
    have hlow : ∀ T ∈ G.cliqueFinset t, pathSizeAuxWeight t (r - 1) ≤ pathSizeWeight G t T :=
      fun _ hT ↦ pathSizeAuxWeight_le_of_free_pathGraph ht htr hG hT
    have hsum1 := sum_le_sum hlow; have hsum2 := sum_pathSizeWeight_le G ht
    have hconst := sum_pathSizeAuxWeight_const G (r := r) (t := t) (by omega)
    rcases (sum_pathSizeWeight_eq_iff_components G ht).mp (by linarith) C with h1 | ⟨hclC, hcardC⟩
    · exact Or.inl h1
    · right; refine ⟨hclC, ?_⟩
      have hfc_ge : t ≤ Fintype.card C.supp := (fintype_card_eq_ncard C.supp).symm ▸ hcardC
      obtain ⟨T', hT'⟩ := card_pos.mp (by
        rw [card_cliqueFinset_induce_of_isClique hclC t]; exact Nat.choose_pos hfc_ge)
      let T₀ : Finset V := T'.map (Function.Embedding.subtype _)
      have hT₀_mem : T₀ ∈ G.cliqueFinset t :=
        mem_cliqueFinset_iff.mpr ((G.isNClique_induce_iff C.supp T' t).mp
          (mem_cliqueFinset_iff.mp hT'))
      have hterm_eq := (sum_eq_sum_iff_of_le hlow).mp (by linarith) T₀ hT₀_mem
      rw [pathSizeWeight_def] at hterm_eq
      have hbeta_eq : cliqueMaxPathLength G T₀ = r - 1 :=
        ((strictAntiOn_pathSizeAuxWeight ht).injOn (by omega : t - 1 ≤ r - 1)
          (sub_one_le_cliqueMaxPathLength (mem_cliqueFinset_iff.mp hT₀_mem)) hterm_eq).symm
      have hT'_card := (mem_cliqueFinset_iff.mp hT').card_eq
      have hbeta_comp : cliqueMaxPathLength G T₀ = Fintype.card C.supp - 1 := by
        rw [← cliqueMaxPathLength_induce_connectedComponent_supp G C (card_pos.mp (by omega)),
          induce_eq_top_of_isClique hclC, cliqueMaxPathLength_top]
      have hncard_eq := fintype_card_eq_ncard C.supp; omega
  · rw [G.copyCount_top_eq_card_cliqueFinset t,
      G.card_cliqueFinset_eq_sum_connectedComponent (by omega : 1 ≤ t), Nat.cast_sum,
      ← sum_card_edgeFinset_connectedComponent_div G (r.choose 2 : ℝ), sum_mul]
    refine sum_congr rfl fun C _ ↦ ?_
    rcases hcomp C with h1 | ⟨hclC, hcardC⟩
    · have hedge0 := card_edgeFinset_induce_eq_zero_of_card_one (G := G)
        ((fintype_card_eq_ncard C.supp).trans h1)
      rw [cliqueFinset_eq_empty_of_card_edgeFinset_lt
        (by rw [hedge0]; exact Nat.choose_pos (by omega)), card_empty, hedge0]
      simp only [CharP.cast_eq_zero, zero_div, zero_mul]
    · rw [card_cliqueFinset_induce_of_isClique hclC t, card_edgeFinset_eq_card_cliqueFinset_two,
        card_cliqueFinset_induce_of_isClique hclC 2,
        (fintype_card_eq_ncard C.supp).trans hcardC, div_self hr2_pos.ne', one_mul]

/-- **Chakraborti–Chen Equality Characterization for Path-Free Graphs** (`3 ≤ t ≤ r`): equality
holds iff `r.choose 2 ∣ #G.edgeFinset` and `G` is a union of `K_r` copies and isolates. -/
theorem copyCount_top_eq_of_free_pathGraph_edges_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r) (hG : (pathGraph (r + 1)).Free G) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
      r.choose 2 ∣ #G.edgeFinset ∧ ∃ m₀ : ℕ, Nonempty
        (G ≃g (cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r) ⊕g
          (⊥ : SimpleGraph (Fin m₀)))) :=
  (copyCount_top_eq_of_free_pathGraph_edges_iff_components G ht htr hG).trans
    (nonempty_iso_cliqueUnion_const_sum_bot_iff G (by omega : 2 ≤ r)).symm

/-- Isolated-free specialization under minimum degree at least `1`. -/
theorem copyCount_top_eq_of_free_pathGraph_edges_iff_of_one_le_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (ht : 3 ≤ t) (htr : t ≤ r)
    (hG : (pathGraph (r + 1)).Free G) (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) =
        ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) * (r.choose t : ℝ) ↔
      r.choose 2 ∣ #G.edgeFinset ∧
        Nonempty (G ≃g cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r)) := by
  rw [copyCount_top_eq_of_free_pathGraph_edges_iff_components G ht htr hG]
  refine ⟨fun hcomp ↦ ?_, fun ⟨hdvd, ⟨φ⟩⟩ ↦
    (nonempty_iso_cliqueUnion_const_sum_bot_iff G (by omega : 2 ≤ r)).mp
      ⟨hdvd, 0, ⟨φ.trans { toEquiv := (Equiv.sumEmpty _ (Fin 0)).symm
                           map_rel_iff' := fun {_ _} ↦ by simp }⟩⟩⟩
  have hno_iso : ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ C.supp.ncard = r := fun C ↦ by
    refine (hcomp C).resolve_left ?_; induction C using ConnectedComponent.ind with | h u =>
    intro h1; obtain ⟨w, hw⟩ := card_pos.mp (G.card_neighborFinset_eq_degree u ▸ hdeg u)
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hsub : ({u, w} : Set V) ⊆ (G.connectedComponentMk u).supp := fun z hz ↦ by
      rcases hz with rfl | rfl
      · rw [ConnectedComponent.mem_supp_iff]
      · rw [ConnectedComponent.mem_supp_iff]; exact ConnectedComponent.eq.mpr hadj.symm.reachable
    have := (Set.ncard_pair hadj.ne).symm ▸ Set.ncard_le_ncard hsub; omega
  obtain ⟨_, ⟨φ⟩⟩ := (nonempty_iso_cliqueUnion_const_iff G (by omega : 1 ≤ r)).mpr hno_iso
  let k := Fintype.card V / r
  have hedge : #G.edgeFinset = r.choose 2 * k := by
    rw [← G.copyCount_top_fin_two, copyCount_iso_congr φ .refl, copyCount_top_fin_two,
      card_edgeFinset_cliqueUnion, sum_const, card_fin, smul_eq_mul, mul_comm]
  exact ⟨⟨k, hedge⟩, by
    rw [hedge, Nat.mul_div_cancel_left k (Nat.choose_pos (by omega : 2 ≤ r))]; exact ⟨φ⟩⟩
end LocalPathSizeBound

/-! ### 4. Source Discrepancy Counterexample and Concrete Benchmark Witness -/

private lemma free_pathGraph_four_sum_bot {α β : Type*} {H : SimpleGraph α}
    (hH : (pathGraph 4).Free H) : (pathGraph 4).Free (H ⊕g (⊥ : SimpleGraph β)) := by
  rintro ⟨f⟩
  have hinl : ∀ i : Fin 4, ∃ a : α, f i = .inl a := fun i ↦ by
    obtain ⟨j, hadj⟩ : ∃ j : Fin 4, (pathGraph 4).Adj i j := by
      fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩;
        exact ⟨2, by decide⟩]
    have hmap : (H ⊕g (⊥ : SimpleGraph β)).Adj (f i) (f j) := f.toHom.map_rel hadj
    rcases hfi : f i with a | b
    · exact ⟨a, rfl⟩
    · rcases hfj : f j with c | d <;> (rw [hfi, hfj] at hmap; simp at hmap)
  choose g hg using hinl
  refine hH ⟨{ toHom := { toFun := g, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j hij; have hmap : (H ⊕g (⊥ : SimpleGraph β)).Adj (f i) (f j) := f.toHom.map_rel hij
    rwa [hg i, hg j, sum_adj_inl] at hmap
  · exact fun i j hij ↦ f.injective ((hg i).trans ((congrArg Sum.inl hij).trans (hg j).symm))

/-- Counterexample on $G = K_3 \sqcup K_1$ at `t = 3`, `r = 3` attaining equality with an isolated
vertex while not isomorphic to `K_3`. -/
theorem top_three_sum_bot_one_cc_mex_counterexample :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
    #G.edgeFinset = 3 ∧ (pathGraph 4).Free G ∧ (3 : ℕ).choose 2 ∣ #G.edgeFinset ∧
      (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((#G.edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ)) * ((3 : ℕ).choose 3 : ℝ) ∧
      ¬Nonempty (G ≃g cliqueUnion (fun _ : Fin (#G.edgeFinset / (3 : ℕ).choose 2) ↦ 3)) := by
  dsimp only; let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
  have hedge : #G.edgeFinset = 3 := by
    rw [card_edgeFinset_sum, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have hfree : (pathGraph 4).Free G := free_pathGraph_four_sum_bot fun ⟨f⟩ ↦ by
    have hcard := Fintype.card_le_of_embedding f.toEmbedding; simp at hcard
  have hdvd : (3 : ℕ).choose 2 ∣ #G.edgeFinset := by rw [hedge]; decide
  have hdiv : #G.edgeFinset / (3 : ℕ).choose 2 = 1 := by rw [hedge]; decide
  have hiso_cu : (⊤ : SimpleGraph (Fin 3)) ≃g cliqueUnion (fun _ : Fin 1 ↦ 3) :=
    { toEquiv := { toFun := fun x ↦ ⟨0, x⟩, invFun := fun p ↦ p.2,
                   left_inv := fun _ ↦ rfl, right_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl }
      map_rel_iff' := fun {_ _} ↦ by simp [cliqueUnion_adj] }
  have heq_cc := (copyCount_top_eq_of_free_pathGraph_edges_iff G le_rfl le_rfl hfree).mpr
    ⟨hdvd, 1, by rw [hdiv]; exact ⟨Iso.sumCongr hiso_cu Iso.refl⟩⟩
  refine ⟨hedge, hfree, hdvd, heq_cc, fun ⟨e⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [hdiv, Fintype.card_sum, card_cliqueUnion_verts] at hcard; simp at hcard

/-- Non-vacuity benchmark witness on $2 K_3 \sqcup K_1$ (`7` vertices, `6` edges, `t = r = 3`). -/
theorem cliqueUnion_two_three_sum_bot_one_pathSize_witness :
    let G := cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))
    #G.edgeFinset = 6 ∧ (pathGraph 4).Free G ∧ #(G.cliqueFinset 3) = 2 ∧
      ∑ T ∈ G.cliqueFinset 3, pathSizeWeight G 3 T =
        (#G.edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ) ∧
      (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        ((#G.edgeFinset : ℝ) / ((3 : ℕ).choose 2 : ℝ)) * ((3 : ℕ).choose 3 : ℝ) ∧
      (3 : ℕ).choose 2 ∣ #G.edgeFinset := by
  dsimp only; let G := cliqueUnion (fun _ : Fin 2 ↦ 3) ⊕g (⊥ : SimpleGraph (Fin 1))
  have hedge : #G.edgeFinset = 6 := by
    rw [card_edgeFinset_sum, card_edgeFinset_cliqueUnion]; decide
  have hfree : (pathGraph 4).Free G := free_pathGraph_four_sum_bot fun ⟨f⟩ ↦ by
    have h01 := (cliqueUnion_adj.mp (f.toHom.map_rel (by decide : (pathGraph 4).Adj 0 1))).2
    have h12 := (cliqueUnion_adj.mp (f.toHom.map_rel (by decide : (pathGraph 4).Adj 1 2))).2
    have h23 := (cliqueUnion_adj.mp (f.toHom.map_rel (by decide : (pathGraph 4).Adj 2 3))).2
    have hfst : ∀ i : Fin 4, (f i).1 = (f 0).1 := fun i ↦ by
      fin_cases i <;> [rfl; exact h01.symm; exact (h01.trans h12).symm;
        exact ((h01.trans h12).trans h23).symm]
    have hinj2 : Function.Injective (fun i : Fin 4 ↦ (f i).2) := fun i j hij ↦
      f.injective (Sigma.ext ((hfst i).trans (hfst j).symm) (heq_of_eq hij))
    have hle := Fintype.card_le_of_injective _ hinj2; simp at hle
  have heq_w := (sum_pathSizeWeight_eq_iff G le_rfl).mpr
    ⟨2, 1, fun _ ↦ 3, fun _ ↦ le_rfl, ⟨Iso.refl⟩⟩
  have hdvd : (3 : ℕ).choose 2 ∣ #G.edgeFinset := by rw [hedge]; decide
  have hdiv : #G.edgeFinset / (3 : ℕ).choose 2 = 2 := by rw [hedge]; decide
  have heq_cc := (copyCount_top_eq_of_free_pathGraph_edges_iff G le_rfl le_rfl hfree).mpr
    ⟨hdvd, 1, by rw [hdiv]; exact ⟨Iso.refl⟩⟩
  have hcl_card : #(G.cliqueFinset 3) = 2 := by
    rw [← G.copyCount_top_eq_card_cliqueFinset 3]
    have hreal : (G.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) = ((2 : ℕ) : ℝ) := by
      rw [heq_cc, hedge]; norm_num
    exact_mod_cast hreal
  exact ⟨hedge, hfree, hcl_card, heq_w, heq_cc, hdvd⟩

end Papers.arxiv_2301_05678
