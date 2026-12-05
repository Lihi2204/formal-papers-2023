module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AvoidBranchSphere
public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.QuantifierElimination

import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Uniform Finite-Graph Definable Counting Partitions (`arXiv:2309.00991v1`)

Uniform polynomial counting partitions for $1$-object-variable first-order formulas across
sufficiently regular, sufficiently high-girth finite graphs, supporting Section 4.2 of
Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite
forest"*, *Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
verified under standard Lean axioms.

## Main declarations

* `exists_uniform_counting_partition_distLang`, `exists_uniform_counting_partition_graph`:
  uniform finite-graph counting partitions for `1`-variable formulas in `distLang` and
  `Language.graph` across all sufficiently regular, sufficiently high-girth finite graphs.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`, §4.2 `L1049–1137`):
  uniform finite-graph counting partitions via quantifier elimination, local high-girth tree
  geometry, branch-avoiding sphere counts, and inclusion-exclusion.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter

/-! ## High-Girth Local Tree Geometry and Inclusion-Exclusion Helpers -/

section LocalTreeHelpers

private lemma eq_of_isPath_of_length_add_lt_egirth {W : Type*} {G : SimpleGraph W} {u v : W}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : (p.length + q.length : ℕ∞) < G.egirth) : p = q := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma dist_lt_of_adj_in_ball {W : Type*} {G : SimpleGraph W} {z u w : W} {R : ℕ}
    (hu : u ∈ G.metricBall z R) (hw : w ∈ G.metricBall z R) (hadj : G.Adj u w)
    (hg : (2 * R + 2 : ℕ∞) ≤ G.egirth) : G.dist z u ≠ G.dist z w := by
  classical
  intro heq
  rw [mem_metricBall_iff] at hu hw
  have hzu_ne : G.edist z u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hu
  have hzw_ne : G.edist z w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hw
  obtain ⟨p, hp, hplen⟩ := (edist_ne_top_iff_reachable.mp hzu_ne).exists_path_of_dist
  obtain ⟨q, hq, hqlen⟩ := (edist_ne_top_iff_reachable.mp hzw_ne).exists_path_of_dist
  have hdist_u : G.dist z u ≤ R :=
    Nat.cast_le.mp ((edist_ne_top_iff_reachable.mp hzu_ne).coe_dist_eq_edist.trans_le hu)
  have hdist_w : G.dist z w ≤ R :=
    Nat.cast_le.mp ((edist_ne_top_iff_reachable.mp hzw_ne).coe_dist_eq_edist.trans_le hw)
  by_cases hmem : w ∈ p.support
  · let p' := p.takeUntil w hmem
    have hsum : p'.length + (p.dropUntil w hmem).length = p.length := by
      have hspec := congrArg Walk.length (Walk.take_spec p hmem); rwa [Walk.length_append] at hspec
    have hdrop_pos : 0 < (p.dropUntil w hmem).length := Nat.pos_iff_ne_zero.mpr fun h0 ↦
      hadj.ne (Walk.eq_of_length_eq_zero h0).symm
    have hle_dist : G.dist z w ≤ p'.length := G.dist_le p'; omega
  · let pcat := p.concat hadj
    have hpcat : pcat.IsPath := hp.concat hmem hadj
    have hsum : (pcat.length + q.length : ℕ∞) < G.egirth := by
      refine lt_of_lt_of_le ?_ hg; rw [Walk.length_concat]
      exact_mod_cast (by omega : p.length + 1 + q.length < 2 * R + 2)
    have hlen_eq := congrArg Walk.length (eq_of_isPath_of_length_add_lt_egirth hpcat hq hsum)
    rw [Walk.length_concat] at hlen_eq; omega

private lemma unique_pred_of_lt_dist_in_ball {W : Type*} {G : SimpleGraph W} {z w u₁ u₂ : W}
    {R : ℕ} (hu₁ : u₁ ∈ G.metricBall z R) (hu₂ : u₂ ∈ G.metricBall z R)
    (hw : w ∈ G.metricBall z R) (h₁ : G.Adj u₁ w) (h₂ : G.Adj u₂ w)
    (hlt₁ : G.dist z u₁ < G.dist z w) (hlt₂ : G.dist z u₂ < G.dist z w)
    (hg : (2 * R + 2 : ℕ∞) ≤ G.egirth) : u₁ = u₂ := by
  classical
  rw [mem_metricBall_iff] at hu₁ hu₂ hw
  have hz₁ : G.Reachable z u₁ :=
    edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hu₁)
  have hz₂ : G.Reachable z u₂ :=
    edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hu₂)
  obtain ⟨p₁, hp₁, hl₁⟩ := hz₁.exists_path_of_dist
  obtain ⟨p₂, hp₂, hl₂⟩ := hz₂.exists_path_of_dist
  have hdw_le : G.dist z w ≤ R :=
    Nat.cast_le.mp ((edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hw)).coe_dist_eq_edist.trans_le hw)
  have hnot₁ : w ∉ p₁.support := fun hm ↦ by
    have := (G.dist_le (p₁.takeUntil w hm)).trans (p₁.length_takeUntil_le_length hm)
    omega
  have hnot₂ : w ∉ p₂.support := fun hm ↦ by
    have := (G.dist_le (p₂.takeUntil w hm)).trans (p₂.length_takeUntil_le_length hm)
    omega
  have hsum : ((p₁.concat h₁).length + (p₂.concat h₂).length : ℕ∞) < G.egirth := by
    refine lt_of_lt_of_le ?_ hg
    rw [Walk.length_concat, Walk.length_concat]
    exact_mod_cast (by omega : p₁.length + 1 + (p₂.length + 1) < 2 * R + 2)
  have heq := eq_of_isPath_of_length_add_lt_egirth
    (hp₁.concat hnot₁ h₁) (hp₂.concat hnot₂ h₂) hsum
  have hpen := congrArg Walk.penultimate heq
  simpa [Walk.penultimate_concat] using hpen

private lemma isAcyclic_induce_metricBall {W : Type*} (G : SimpleGraph W) (z : W) (R : ℕ)
    (hg : (2 * R + 2 : ℕ∞) ≤ G.egirth) : (G.induce (G.metricBall z R)).IsAcyclic := by
  classical
  intro v₀ c hc
  let cG := c.map (SimpleGraph.Embedding.induce (G.metricBall z R)).toHom
  have hcG : cG.IsCycle := hc.map Subtype.val_injective
  have hsupp_in : ∀ u ∈ cG.support, u ∈ G.metricBall z R := by
    intro u hu
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨x, _, rfl⟩ := hu
    exact x.2
  obtain ⟨w, hw_mem, hw_max⟩ := cG.support.toFinset.exists_max_image (G.dist z)
    ⟨v₀.1, List.mem_toFinset.mpr cG.start_mem_support⟩
  have hw_supp : w ∈ cG.support := List.mem_toFinset.mp hw_mem
  let c' := cG.rotate w hw_supp
  have hc' : c'.IsCycle := hcG.rotate hw_supp
  have hc'_in : ∀ u ∈ c'.support, u ∈ G.metricBall z R := fun u hu ↦
    hsupp_in u ((cG.mem_support_rotate_iff w hw_supp).mp hu)
  have hwB : w ∈ G.metricBall z R := hsupp_in w hw_supp
  have hsndB : c'.snd ∈ G.metricBall z R := hc'_in c'.snd (c'.getVert_mem_support 1)
  have hpenB : c'.penultimate ∈ G.metricBall z R :=
    hc'_in c'.penultimate (c'.getVert_mem_support (c'.length - 1))
  have hadj₁ : G.Adj c'.snd w := (c'.adj_snd hc'.not_nil).symm
  have hadj₂ : G.Adj c'.penultimate w := c'.adj_penultimate hc'.not_nil
  have hle₁ : G.dist z c'.snd ≤ G.dist z w :=
    hw_max _ (List.mem_toFinset.mpr ((cG.mem_support_rotate_iff w hw_supp).mp
      (c'.getVert_mem_support 1)))
  have hle₂ : G.dist z c'.penultimate ≤ G.dist z w :=
    hw_max _ (List.mem_toFinset.mpr ((cG.mem_support_rotate_iff w hw_supp).mp
      (c'.getVert_mem_support (c'.length - 1))))
  have hne₁ := dist_lt_of_adj_in_ball hsndB hwB hadj₁ hg
  have hne₂ := dist_lt_of_adj_in_ball hpenB hwB hadj₂ hg
  exact hc'.snd_ne_penultimate (unique_pred_of_lt_dist_in_ball hsndB hpenB hwB hadj₁ hadj₂
    (lt_of_le_of_ne hle₁ hne₁) (lt_of_le_of_ne hle₂ hne₂) hg)

private lemma edist_induce_metricBall_eq_of_le {W : Type*} {G : SimpleGraph W} {z u v : W}
    {R₁ R₂ R k : ℕ} (hu : u ∈ G.metricBall z R₁) (hk : k ≤ R₂) (hR : R₁ + R₂ ≤ R)
    (hG : G.edist u v = k) :
    ∃ hv : v ∈ G.metricBall z R,
      (G.induce (G.metricBall z R)).edist ⟨u, G.metricBall_mono (by omega) hu⟩ ⟨v, hv⟩ = k := by
  classical
  have hne : G.edist u v ≠ ⊤ := hG ▸ ENat.natCast_ne_top k
  have hreach : G.Reachable u v := edist_ne_top_iff_reachable.mp hne
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  have hplen : p.length = k := hlen.trans (Nat.cast_injective (hreach.coe_dist_eq_edist.trans hG))
  have hp_in : ∀ w ∈ p.support, w ∈ G.metricBall z R := fun w hw ↦ by
    have hq_le : (p.takeUntil w hw).length ≤ k := (p.length_takeUntil_le_length hw).trans_eq hplen
    rw [mem_metricBall_iff] at hu ⊢
    calc G.edist z w ≤ G.edist z u + G.edist u w := G.edist_triangle
      _ ≤ (R₁ : ℕ∞) + (k : ℕ∞) :=
          add_le_add hu ((p.takeUntil w hw).edist_le.trans (Nat.cast_le.mpr hq_le))
      _ ≤ (R : ℕ∞) := by exact_mod_cast (by omega : R₁ + k ≤ R)
  refine ⟨hp_in v p.end_mem_support, le_antisymm ?_ ?_⟩
  · have hT := (p.induce (G.metricBall z R) hp_in).edist_le
    have hl : (p.induce (G.metricBall z R) hp_in).length = k := by
      have hmap := congrArg Walk.length (p.map_induce hp_in)
      rw [Walk.length_map] at hmap
      exact hmap.trans hplen
    exact hT.trans (by rw [hl])
  · rw [← hG]
    exact (Embedding.induce (G.metricBall z R)).toHom.edist_le
      ⟨u, G.metricBall_mono (by omega) hu⟩ ⟨v, hp_in v p.end_mem_support⟩

private lemma edist_induce_metricBall_eq_iff {W : Type*} {G : SimpleGraph W} {z u v : W}
    {R₁ R₂ R k : ℕ} (hu : u ∈ G.metricBall z R₁) (hk : k ≤ R₂) (hR : R₁ + R₂ ≤ R) :
    (∃ hv : v ∈ G.metricBall z R,
      (G.induce (G.metricBall z R)).edist ⟨u, G.metricBall_mono (by omega) hu⟩ ⟨v, hv⟩ = k) ↔
      G.edist u v = k := by
  refine ⟨fun ⟨hv, hT⟩ ↦ ?_, edist_induce_metricBall_eq_of_le hu hk hR⟩
  have hle : G.edist u v ≤ k := hT ▸ (Embedding.induce (G.metricBall z R)).toHom.edist_le
    ⟨u, G.metricBall_mono (by omega) hu⟩ ⟨v, hv⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hne : G.edist u v ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt (ENat.natCast_lt_top k).le)
    let r := (G.edist u v).toNat
    have hr : G.edist u v = r := (ENat.natCast_toNat hne).symm
    have hr_lt : r < k := Nat.cast_lt.mp (hr ▸ hlt)
    obtain ⟨hv', hT'⟩ := edist_induce_metricBall_eq_of_le hu (by omega : r ≤ R₂) hR hr
    have hsub : hv' = hv := Subsingleton.elim _ _
    subst hsub
    rw [hT] at hT'
    exact hr_lt.ne (Nat.cast_injective hT'.symm)
  · exact heq

private lemma edist_to_path_point_eq' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ c y : V} {d₁₂ r₁ d₁ d₂ : ℕ} (hd₁₂ : G.edist a₁ a₂ = d₁₂)
    (hc : c ∈ pathSet G a₁ a₂) (hr₁ : G.edist a₁ c = r₁)
    (hd₁ : G.edist y a₁ = d₁) (hd₂ : G.edist y a₂ = d₂) :
    let m := (d₁ + d₂ - d₁₂) / 2
    let s := d₁ - m
    G.edist y c = (m + if s ≤ r₁ then r₁ - s else s - r₁ : ℕ) := by
  intro m s
  obtain ⟨hd_le, hk₁, hk₂, ⟨m₀, hm₀⟩, _⟩ :=
    edistToSet_pathSet_eq_of_edist_pair hG hd₁₂ hd₁ hd₂
  have hm_eq : 2 * m = d₁ + d₂ - d₁₂ := by dsimp only [m]; omega
  obtain ⟨e, ⟨he_p, ha₁e, _, hiff⟩, _⟩ :=
    exists_center_in_pathSet_of_bounds hG hd₁₂ hk₁ hk₂ hd_le ⟨m₀, hm₀⟩
  have hye_pair := (hiff y).mp ⟨hd₁, hd₂⟩
  have hye : G.edist y e = m := by simpa [m] using hye_pair.1
  have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂)
    he_p (hye ▸ ENat.natCast_lt_top m) hye_pair.2 c hc
  have r₁_le : r₁ ≤ d₁₂ := by
    have hsp := (pathSet_split_of_mem hG hc).1
    rw [hd₁₂, hr₁] at hsp
    have hca₂ : G.edist c a₂ < ⊤ :=
      lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.natCast_lt_top d₁₂)
    rw [← ENat.natCast_toNat hca₂.ne, ← Nat.cast_add, Nat.cast_inj] at hsp
    omega
  have s_le : s ≤ d₁₂ := by dsimp only [m, s]; omega
  have hec : G.edist e c = (if s ≤ r₁ then r₁ - s else s - r₁ : ℕ) := by
    by_cases hsr : s ≤ r₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsr h]
      obtain ⟨⟨e', ⟨he'_p, ha₁e'⟩, _⟩, he'c⟩ := existsUnique_mem_pathSet_edist hG hr₁ hsr
      have he'_in : e' ∈ pathSet G a₁ a₂ := (pathSet_split_of_mem hG hc).2.1 ▸ Or.inl he'_p
      have he'_eq : e' = e :=
        (existsUnique_mem_pathSet_edist hG hd₁₂ s_le).1.unique ⟨he'_in, ha₁e'⟩ ⟨he_p, ha₁e⟩
      exact he'_eq ▸ he'c e' he'_p ha₁e'
    · have hrs : r₁ ≤ s := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
      obtain ⟨⟨c', ⟨hc'_p, ha₁c'⟩, _⟩, hc'e⟩ :=
        existsUnique_mem_pathSet_edist hG (by simpa [m, s] using ha₁e) hrs
      have hc'_in : c' ∈ pathSet G a₁ a₂ := (pathSet_split_of_mem hG he_p).2.1 ▸ Or.inl hc'_p
      have hc'_eq : c' = c :=
        (existsUnique_mem_pathSet_edist hG hd₁₂ r₁_le).1.unique ⟨hc'_in, ha₁c'⟩ ⟨hc, hr₁⟩
      rw [SimpleGraph.edist_comm]
      exact hc'_eq ▸ hc'e c' hc'_p ha₁c'
  rw [hadd, hye, hec, Nat.cast_add]

private lemma pathSet_subset_union_of_edist_lt_top' {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u c v : V} (huc : G.edist u c < ⊤) (hcv : G.edist c v < ⊤) :
    pathSet G u v ⊆ pathSet G u c ∪ pathSet G c v := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := existsUnique_isPath_of_edist_lt_top hG huc
  obtain ⟨p₂, hp₂, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcv
  rw [pathSet_eq_support_of_isPath hG (p₁.append p₂).bypass_isPath,
    pathSet_eq_support_of_isPath hG hp₁, pathSet_eq_support_of_isPath hG hp₂]
  exact fun x hx ↦ (p₁.mem_support_append_iff p₂).mp
    ((p₁.append p₂).support_bypass_subset_support hx)

private lemma first_step_unique_in_pathSet' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c y w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c y) (hw₂ : w₂ ∈ pathSet G c y) : w₁ = w₂ := by
  have hy : G.edist c y < ⊤ := edist_lt_top_of_mem_pathSet hw₁
  obtain ⟨p, _, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
  have hcy : G.edist c y = G.dist c y := by rw [p.reachable.coe_dist_eq_edist]
  have h1 : 1 ≤ G.dist c y := Nat.cast_le (α := ℕ∞).mp (by
    rw [← hcy, Nat.cast_one, ← edist_eq_one_iff_adj.mpr ha₁]
    exact le_self_add.trans (pathSet_split_of_mem hG hw₁).1.le)
  exact (existsUnique_mem_pathSet_edist hG hcy h1).1.unique
    ⟨hw₁, edist_eq_one_iff_adj.mpr ha₁⟩ ⟨hw₂, edist_eq_one_iff_adj.mpr ha₂⟩

private lemma inter_subset_singleton_of_ne_first_step' {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {c u v w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c u) (hw₂ : w₂ ∈ pathSet G c v) (hne : w₁ ≠ w₂) :
    pathSet G u c ∩ pathSet G c v ⊆ {c} := by
  intro z ⟨hz_u, hz_v⟩
  rw [Set.mem_singleton_iff]
  by_contra hzc
  rw [pathSet_comm] at hz_u
  have hcz : G.edist c z < ⊤ :=
    (ENat.add_lt_top.mp ((pathSet_split_of_mem hG hz_u).1.symm ▸
      edist_lt_top_of_mem_pathSet hz_u)).1
  obtain ⟨pz, _, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcz
  have hcz_eq : G.edist c z = G.dist c z := pz.reachable.coe_dist_eq_edist.symm
  have h1 : 1 ≤ G.dist c z := Nat.pos_of_ne_zero fun h0 ↦
    hzc (edist_eq_zero_iff.mp (hcz_eq.trans (by rw [h0]; rfl))).symm
  obtain ⟨w, ⟨hw_cz, hcw⟩, _⟩ := (existsUnique_mem_pathSet_edist hG hcz_eq h1).1
  have hadj_w : G.Adj c w := edist_eq_one_iff_adj.mp hcw
  exact hne ((first_step_unique_in_pathSet' hG ha₁ hadj_w hw₁
    ((pathSet_split_of_mem hG hz_u).2.1 ▸ Or.inl hw_cz)).trans
    (first_step_unique_in_pathSet' hG hadj_w ha₂
      ((pathSet_split_of_mem hG hz_v).2.1 ▸ Or.inl hw_cz) hw₂))

private lemma finset_inclusion_exclusion_int {W ι : Type*} [DecidableEq W]
    (A : Finset W) (J : Finset ι) (P : ι → Finset W) :
    ((A.filter fun x ↦ ∀ j ∈ J, x ∉ P j).card : ℤ) =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card * ((A.filter fun x ↦ ∀ j ∈ S, x ∈ P j).card : ℤ) := by
  classical
  have hprod : ∀ x : W, (if ∀ j ∈ J, x ∉ P j then (1 : ℤ) else 0) =
      ∏ j ∈ J, (1 + if x ∈ P j then (-1 : ℤ) else 0) := fun x ↦ by
    split_ifs with h
    · exact (Finset.prod_eq_one fun j hj ↦ by simp [h j hj]).symm
    · push Not at h; obtain ⟨j, hj, hxj⟩ := h
      exact (Finset.prod_eq_zero hj (by simp [hxj])).symm
  calc ((A.filter fun x ↦ ∀ j ∈ J, x ∉ P j).card : ℤ)
      = ∑ x ∈ A, if ∀ j ∈ J, x ∉ P j then (1 : ℤ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
    _ = ∑ x ∈ A, ∑ S ∈ J.powerset, ∏ j ∈ S, (if x ∈ P j then (-1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hprod x, Finset.prod_one_add]
    _ = ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card *
          ((A.filter fun x ↦ ∀ j ∈ S, x ∈ P j).card : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · simp only [Nat.cast_one, mul_one, ← Finset.prod_const]
            exact (Finset.prod_congr rfl fun j hj ↦ by simp [hx j hj]).symm
          · simp only [Nat.cast_zero, mul_zero]
            push Not at hx; obtain ⟨j, hj, hxj⟩ := hx
            exact Finset.prod_eq_zero hj (by simp [hxj])

end LocalTreeHelpers

/-! ## Uniform Finite-Graph Counting Partition (`distLang` and `Language.graph`) -/

section UniformCounting

private lemma realize_graphPathFormula_iff_edist_eq_of_le_egirth' {W : Type*}
    (G : SimpleGraph W) {k : ℕ} (hg : (2 * k + 2 : ℕ∞) ≤ G.egirth)
    {α : Type*} (x y : α) (v : α → W) :
    @Formula.Realize _ W G.structure α (graphPathFormula k x y) v ↔ G.edist (v x) (v y) = k := by
  classical
  rw [realize_graphPathFormula_iff_exists_isPath]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_in : ∀ w ∈ p.support, w ∈ G.metricBall (v x) p.length := fun w hw ↦ by
      rw [mem_metricBall_iff]
      exact (p.takeUntil w hw).edist_le.trans (Nat.cast_le.mpr (p.length_takeUntil_le_length hw))
    have hT : (G.induce (G.metricBall (v x) p.length)).IsAcyclic :=
      isAcyclic_induce_metricBall G (v x) p.length hg
    let q := p.induce (G.metricBall (v x) p.length) hp_in
    have hq : q.IsPath := by
      rw [Walk.isPath_def]
      have hsupp := congrArg Walk.support (p.map_induce hp_in)
      rw [Walk.support_map] at hsupp
      exact List.Nodup.of_map _ (hsupp.symm ▸ hp.support_nodup)
    have hql : q.length = p.length := by
      have hm := congrArg Walk.length (p.map_induce hp_in)
      rwa [Walk.length_map] at hm
    have hxB : v x ∈ G.metricBall (v x) 0 := G.mem_metricBall_iff.mpr (by simp)
    have hq_ed : (G.induce (G.metricBall (v x) p.length)).edist
        ⟨v x, G.metricBall_mono (Nat.zero_le _) hxB⟩
        ⟨v y, hp_in (v y) p.end_mem_support⟩ = p.length := by
      obtain ⟨q', hq', hq'_len⟩ := q.reachable.exists_path_of_dist
      have hqq' : q = q' := congrArg Subtype.val ((hT.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨q', hq'⟩)
      have hed_q : (G.induce (G.metricBall (v x) p.length)).edist
          ⟨v x, G.metricBall_mono (Nat.zero_le _) hxB⟩
          ⟨v y, hp_in (v y) p.end_mem_support⟩ = q.length := by
        rw [hqq', hq'_len, q'.reachable.coe_dist_eq_edist]
      exact hed_q.trans (congrArg Nat.cast hql)
    exact (edist_induce_metricBall_eq_iff hxB le_rfl (by simp)).mp
      ⟨hp_in (v y) p.end_mem_support, hq_ed⟩
  · intro hed
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hed
    refine ⟨w.bypass, w.bypass_isPath, le_antisymm (hw ▸ w.length_bypass_le_length) ?_⟩
    exact Nat.cast_le.mp (hed ▸ G.edist_le w.bypass)

private lemma finset_T_infty_dist_bounds (T₀ : Finset distLang.Sentence)
    (hsub : (T₀ : Set distLang.Sentence) ⊆ T_infty_dist) :
    ∃ D_qe G_qe : ℕ,
      ∀ (W : Type*) [Fintype W] [Nonempty W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d → D_qe ≤ d → (G_qe : ℕ∞) ≤ G.egirth →
        @Theory.Model distLang W (distStructure G) (T₀ : Set distLang.Sentence) := by
  classical
  induction T₀ using Finset.induction_on with
  | empty => exact ⟨0, 0, fun W _ _ G _ _ _ _ _ ↦ by simp⟩
  | @insert s T₀ hs ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
    obtain ⟨D₁, G₁, h1⟩ := ih hsub.2
    have hmem := hsub.1
    rw [T_infty_dist_def, Set.mem_union] at hmem
    rcases hmem with ⟨t, ht, rfl⟩ | ⟨k, rfl⟩
    · rw [T_infty_def, Set.mem_union, Set.mem_union] at ht
      rcases ht with (ht_sg | ⟨n, rfl⟩) | ⟨n, rfl⟩
      · refine ⟨D₁, G₁, fun W _ _ G _ d hreg hd hg ↦ ?_⟩
        let _ : Language.graph.Structure W := G.structure
        let _ : distLang.Structure W := distStructure G
        have _ : graphToDistLHom.IsExpansionOn W := graphToDistLHom_isExpansionOn G
        rw [Finset.coe_insert, Theory.model_insert_iff]
        exact ⟨(graphToDistLHom.onTheory_model Theory.simpleGraph).mpr inferInstance
          |>.realize_of_mem _ ⟨t, ht_sg, rfl⟩, h1 W G hreg hd hg⟩
      · refine ⟨max D₁ n, G₁, fun W _ _ G _ d hreg hd hg ↦ ?_⟩
        let _ : Language.graph.Structure W := G.structure
        let _ : distLang.Structure W := distStructure G
        have _ : graphToDistLHom.IsExpansionOn W := graphToDistLHom_isExpansionOn G
        rw [Finset.coe_insert, Theory.model_insert_iff]
        refine ⟨?_, h1 W G hreg (le_trans (le_max_left _ _) hd) hg⟩
        rw [LHom.realize_onSentence, realize_degAtLeastSentence]
        intro x
        have hcard : Fintype.card (G.neighborSet x) = d := by
          rw [G.card_neighborSet_eq_degree, hreg x]
        let e : G.neighborSet x ≃ Fin d := Fintype.equivFinOfCardEq hcard
        have hn : n ≤ d := le_trans (le_max_right _ _) hd
        exact ⟨fun i ↦ (e.symm (Fin.castLE hn i)).1,
          Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hn)),
          fun i ↦ (e.symm (Fin.castLE hn i)).2⟩
      · refine ⟨D₁, max G₁ (n + 1), fun W _ _ G _ d hreg hd hg ↦ ?_⟩
        let _ : Language.graph.Structure W := G.structure
        let _ : distLang.Structure W := distStructure G
        have _ : graphToDistLHom.IsExpansionOn W := graphToDistLHom_isExpansionOn G
        rw [Finset.coe_insert, Theory.model_insert_iff]
        have hg1 : (G₁ : ℕ∞) ≤ G.egirth := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hg
        have hg2 : (n + 1 : ℕ∞) ≤ G.egirth :=
          le_trans (by exact_mod_cast le_max_right G₁ (n + 1)) hg
        refine ⟨?_, h1 W G hreg hd hg1⟩
        rw [LHom.realize_onSentence]
        exact realize_noCycleSentence_of_le_egirth G hg2
    · refine ⟨D₁, max G₁ (2 * k + 2), fun W _ _ G _ d hreg hd hg ↦ ?_⟩
      let _ : Language.graph.Structure W := G.structure
      let _ : distLang.Structure W := distStructure G
      have _ : graphToDistLHom.IsExpansionOn W := graphToDistLHom_isExpansionOn G
      rw [Finset.coe_insert, Theory.model_insert_iff]
      have hg1 : (G₁ : ℕ∞) ≤ G.egirth := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hg
      have hg2 : (2 * k + 2 : ℕ∞) ≤ G.egirth :=
        le_trans (by exact_mod_cast le_max_right G₁ (2 * k + 2)) hg
      refine ⟨?_, h1 W G hreg hd hg1⟩
      simp only [distDefSentence_def, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iff,
        Formula.realize_relabel, realize_distAtomFormula, Term.realize_var, Sum.elim_inr,
        LHom.realize_onFormula]
      intro x
      exact (realize_graphPathFormula_iff_edist_eq_of_le_egirth' G hg2 0 1 x).symm

private lemma compactness_qf_equiv_of_T_infty_dist {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (ψ₀ : distLang.Formula (Fin 1 ⊕ Fin m)) (D_qe G_qe : ℕ),
      ψ₀.IsQF ∧
      ∀ (W : Type*) [Fintype W] [Nonempty W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d → D_qe ≤ d → (G_qe : ℕ∞) ≤ G.egirth →
        ∀ (v : Fin 1 ⊕ Fin m → W),
          @Formula.Realize distLang W (distStructure G) _ φ v ↔
            @Formula.Realize distLang W (distStructure G) _ ψ₀ v := by
  obtain ⟨ψ₀, hψ₀, hiff⟩ := qe_T_infty_dist.exists_isQF φ
  let σ : distLang.Sentence := Formula.iAlls (Fin 1 ⊕ Fin m) ((φ.iff ψ₀).relabel Sum.inr)
  have hTσ : T_infty_dist ⊨ᵇ σ := by
    rw [Theory.models_sentence_iff]
    intro M
    simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
    intro v
    have hcomp : Sum.elim (default : Empty → M) v ∘ (Sum.inr : _ → Empty ⊕ _) = v := rfl
    rw [hcomp]
    exact Formula.realize_iff.mpr (BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hiff M (v := v) (xs := default)))
  obtain ⟨T₀, hT₀_sub, hT₀⟩ := Theory.models_iff_finset_models.mp hTσ
  obtain ⟨D_qe, G_qe, hmod⟩ := finset_T_infty_dist_bounds T₀ hT₀_sub
  refine ⟨ψ₀, D_qe, G_qe, hψ₀, fun W _ _ G _ _ hreg hd hg v ↦ ?_⟩
  let _ : distLang.Structure W := distStructure G
  have _ : W ⊨ (T₀ : Set distLang.Sentence) := hmod W G hreg hd hg
  have hσ := hT₀.realize_sentence W
  simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel] at hσ
  have hcomp : Sum.elim (default : Empty → W) v ∘ (Sum.inr : _ → Empty ⊕ _) = v := rfl
  simpa only [hcomp, Formula.realize_iff] using hσ v

private def distTermVar0 {α : Type*} : distLang.Term (α ⊕ Fin 0) → α
  | .var (.inl x) => x
  | .var (.inr i) => Fin.elim0 i
  | .func f _ => Empty.elim f

private lemma realize_distTermVar0 {W : Type*} [distLang.Structure W] {α : Type*}
    (v : α → W) (t : distLang.Term (α ⊕ Fin 0)) :
    Term.realize (Sum.elim v default) t = v (distTermVar0 t) := by
  cases t with
  | var x =>
    rcases x with a | i
    · rfl
    · exact Fin.elim0 i
  | func f _ => exact Empty.elim f

private def maxQFDist {α : Type*} : ∀ {n : ℕ}, distLang.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel (.dist k) _ => k
  | _, .imp f₁ f₂ => max (maxQFDist f₁) (maxQFDist f₂)
  | _, .all f => maxQFDist f

private def evalDistPair {m K : ℕ} (δ : Fin m → Fin m → Option (Fin (4 * K + 1)))
    (π : Fin m → Option (Fin (K + 1))) (k : ℕ) : Fin 1 ⊕ Fin m → Fin 1 ⊕ Fin m → Bool
  | .inl _, .inl _ => decide (k = 0)
  | .inl _, .inr j => match π j with | some r => decide (r.1 = k) | none => false
  | .inr i, .inl _ => match π i with | some r => decide (r.1 = k) | none => false
  | .inr i, .inr j => match δ i j with | some r => decide (r.1 = k) | none => false

private def evalQF {m K : ℕ} (δ : Fin m → Fin m → Option (Fin (4 * K + 1)))
    (π : Fin m → Option (Fin (K + 1))) : distLang.Formula (Fin 1 ⊕ Fin m) → Bool
  | .falsum => false
  | .equal t₁ t₂ => evalDistPair δ π 0 (distTermVar0 t₁) (distTermVar0 t₂)
  | .rel (.dist k) ts => evalDistPair δ π k (distTermVar0 (ts 0)) (distTermVar0 (ts 1))
  | .imp f₁ f₂ => !(evalQF δ π f₁) || evalQF δ π f₂
  | .all _ => false

private noncomputable def edistTrunc {W : Type*} (G : SimpleGraph W) (M : ℕ) (u v : W) :
    Option (Fin (M + 1)) :=
  if h : G.edist u v ≤ M then
    some ⟨(G.edist u v).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast h)⟩
  else none

private lemma edistTrunc_eq_some_iff {W : Type*} (G : SimpleGraph W) {M : ℕ} {u v : W}
    {r : Fin (M + 1)} : edistTrunc G M u v = some r ↔ G.edist u v = r.1 := by
  dsimp only [edistTrunc]
  split_ifs with h
  · constructor
    · intro h'
      have hval := congrArg Fin.val (Option.some.inj h')
      rw [← hval]
      exact (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top M) h)).symm
    · intro hed; congr 1; ext; simp [hed]
  · exact iff_of_false (by simp) fun hed ↦ h (hed ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.2))

private lemma edistTrunc_eq_none_iff {W : Type*} (G : SimpleGraph W) {M : ℕ} {u v : W} :
    edistTrunc G M u v = none ↔ ∀ r : Fin (M + 1), G.edist u v ≠ r.1 := by
  dsimp only [edistTrunc]
  split_ifs with h
  · refine iff_of_false (by simp) fun hall ↦ ?_
    exact hall ⟨(G.edist u v).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast h)⟩
      (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top M) h)).symm
  · exact iff_of_true rfl fun r hed ↦ h (hed ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.2))

private noncomputable def diagramOf {W : Type*} (G : SimpleGraph W) {m : ℕ} (M : ℕ)
    (a : Fin m → W) : Fin m → Fin m → Option (Fin (M + 1)) :=
  fun i j ↦ edistTrunc G M (a i) (a j)

private noncomputable def diagLiteral' {m M : ℕ} (i j : Fin m) (o : Option (Fin (M + 1))) :
    distLang.Formula (Fin m) :=
  match o with
  | some d => distAtomFormula d.1 (.var i) (.var j)
  | none => Formula.iInf fun d : Fin (M + 1) ↦ ∼(distAtomFormula d.1 (.var i) (.var j))

private noncomputable def diagFormula' {m M : ℕ}
    (δ : Fin m → Fin m → Option (Fin (M + 1))) : distLang.Formula (Fin m) :=
  Formula.iInf fun p : Fin m × Fin m ↦ diagLiteral' p.1 p.2 (δ p.1 p.2)

private lemma realize_diagFormula' {W : Type*} (G : SimpleGraph W) {m M : ℕ}
    (δ : Fin m → Fin m → Option (Fin (M + 1))) (a : Fin m → W) :
    @Formula.Realize distLang W (distStructure G) (Fin m) (diagFormula' δ) a ↔
      diagramOf G M a = δ := by
  let _ : distLang.Structure W := distStructure G
  simp only [diagFormula', Formula.realize_iInf]
  refine ⟨fun h ↦ funext fun i ↦ funext fun j ↦ ?_, fun h ⟨i, j⟩ ↦ ?_⟩
  · have hij := h (i, j)
    cases hδ : δ i j with
    | some d =>
      rw [hδ] at hij
      simp only [diagLiteral', realize_distAtomFormula, Term.realize_var] at hij
      exact (edistTrunc_eq_some_iff G).mpr hij
    | none =>
      rw [hδ] at hij
      simp only [diagLiteral', Formula.realize_iInf, Formula.realize_not,
        realize_distAtomFormula, Term.realize_var] at hij
      exact (edistTrunc_eq_none_iff G).mpr hij
  · rw [← h]
    cases hδ : diagramOf G M a i j with
    | some d =>
      simp only [diagLiteral', realize_distAtomFormula, Term.realize_var]
      exact (edistTrunc_eq_some_iff G).mp hδ
    | none =>
      simp only [diagLiteral', Formula.realize_iInf, Formula.realize_not,
        realize_distAtomFormula, Term.realize_var]
      exact (edistTrunc_eq_none_iff G).mp hδ

private noncomputable def profileOf {W : Type*} (G : SimpleGraph W) {m : ℕ} (K : ℕ)
    (a : Fin m → W) (x : W) : Fin m → Option (Fin (K + 1)) :=
  fun i ↦ edistTrunc G K x (a i)

private lemma evalDistPair_eq_true_iff {W : Type*} (G : SimpleGraph W) {m K : ℕ}
    {δ : Fin m → Fin m → Option (Fin (4 * K + 1))} {π : Fin m → Option (Fin (K + 1))}
    {a : Fin m → W} {x : W} (hdiag : diagramOf G (4 * K) a = δ)
    (hprof : profileOf G K a x = π) {k : ℕ} (hk : k ≤ K) (z₁ z₂ : Fin 1 ⊕ Fin m) :
    evalDistPair δ π k z₁ z₂ = true ↔
      G.edist (Sum.elim ![x] a z₁) (Sum.elim ![x] a z₂) = k := by
  subst hdiag; subst hprof
  rcases z₁ with i₁ | i₁ <;> rcases z₂ with i₂ | i₂
  · simp [evalDistPair, Fin.eq_zero i₁, Fin.eq_zero i₂, eq_comm]
  · cases h : profileOf G K a x i₂ with
    | some r =>
      have hed := (edistTrunc_eq_some_iff G).mp h
      simp [evalDistPair, h, hed, eq_comm]
    | none =>
      have hne := (edistTrunc_eq_none_iff G).mp h ⟨k, Nat.lt_succ_of_le hk⟩
      simp [evalDistPair, h, hne]
  · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_fin_one]
    rw [@SimpleGraph.edist_comm _ G (a i₁) x]
    cases h : profileOf G K a x i₁ with
    | some r =>
      have hed := (edistTrunc_eq_some_iff G).mp h
      simp [evalDistPair, h, hed, eq_comm]
    | none =>
      have hne := (edistTrunc_eq_none_iff G).mp h ⟨k, Nat.lt_succ_of_le hk⟩
      simp [evalDistPair, h, hne]
  · cases h : diagramOf G (4 * K) a i₁ i₂ with
    | some r =>
      have hed := (edistTrunc_eq_some_iff G).mp h
      simp [evalDistPair, h, hed, eq_comm]
    | none =>
      have hne := (edistTrunc_eq_none_iff G).mp h ⟨k, Nat.lt_succ_of_le (hk.trans (by omega))⟩
      simp [evalDistPair, h, hne]

private lemma evalQF_eq_true_iff_realize {W : Type*} (G : SimpleGraph W) {m K : ℕ}
    {δ : Fin m → Fin m → Option (Fin (4 * K + 1))} {π : Fin m → Option (Fin (K + 1))}
    {a : Fin m → W} {x : W} (hdiag : diagramOf G (4 * K) a = δ)
    (hprof : profileOf G K a x = π) {ψ : distLang.Formula (Fin 1 ⊕ Fin m)}
    (hψ : ψ.IsQF) (hK : maxQFDist ψ ≤ K) :
    evalQF δ π ψ = true ↔
      @Formula.Realize distLang W (distStructure G) _ ψ (Sum.elim ![x] a) := by
  let _ : distLang.Structure W := distStructure G
  induction hψ with
  | falsum =>
    rw [evalQF]
    exact iff_of_false Bool.false_ne_true fun h ↦ h
  | @of_isAtomic φ hA =>
    cases hA with
    | equal t₁ t₂ =>
      change evalQF δ π (BoundedFormula.equal t₁ t₂) = true ↔
        (t₁ =' t₂).Realize (Sum.elim ![x] a) default
      rw [evalQF.eq_2, BoundedFormula.realize_bdEqual, realize_distTermVar0,
        realize_distTermVar0, ← SimpleGraph.edist_eq_zero_iff (G := G)]
      exact evalDistPair_eq_true_iff G hdiag hprof (Nat.zero_le K) _ _
    | @rel n R ts =>
      cases R with
      | dist k =>
        change evalQF δ π (BoundedFormula.rel (distRelSym k) ts) = true ↔
          (Relations.boundedFormula (distRelSym k) ts).Realize (Sum.elim ![x] a) default
        rw [evalQF.eq_3, BoundedFormula.realize_rel]
        simp only [relMap_distStructure, realize_distTermVar0]
        exact evalDistPair_eq_true_iff G hdiag hprof hK _ _
  | @imp φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    rw [evalQF]
    change (!(evalQF δ π φ₁) || evalQF δ π φ₂) = true ↔
      (φ₁.imp φ₂).Realize (Sum.elim ![x] a) default
    simp only [Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp]
    have h1 := ih₁ (le_trans (le_max_left _ _) hK)
    have h2 := ih₂ (le_trans (le_max_right _ _) hK)
    change evalQF δ π φ₁ = true ↔ φ₁.Realize (Sum.elim ![x] a) default at h1
    change evalQF δ π φ₂ = true ↔ φ₂.Realize (Sum.elim ![x] a) default at h2
    rw [← h1, ← h2]
    cases evalQF δ π φ₁ <;> cases evalQF δ π φ₂ <;> simp

private def posSet {m K : ℕ} (π : Fin m → Option (Fin (K + 1))) :
    Finset (Fin m × Fin (K + 1)) :=
  Finset.univ.filter fun p ↦ π p.1 = some p.2

private def negSet {m K : ℕ} (π : Fin m → Option (Fin (K + 1))) :
    Finset (Fin m × Fin (K + 1)) :=
  Finset.univ.filter fun p ↦ (π p.1).isNone

private lemma mem_posSet_negSet_iff {W : Type*} (G : SimpleGraph W) {m K : ℕ}
    (a : Fin m → W) (π : Fin m → Option (Fin (K + 1))) (x : W) :
    profileOf G K a x = π ↔
      (∀ p ∈ posSet π, G.edist x (a p.1) = p.2.1) ∧
      (∀ p ∈ negSet π, G.edist x (a p.1) ≠ p.2.1) := by
  simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    refine ⟨fun ⟨i, r⟩ h ↦ (edistTrunc_eq_some_iff G).mp h, fun ⟨i, r⟩ h ↦ ?_⟩
    have hnone : profileOf G K a x i = none := Option.isNone_iff_eq_none.mp h
    exact (edistTrunc_eq_none_iff G).mp hnone r
  · rintro ⟨hpos, hneg⟩
    refine funext fun i ↦ ?_
    cases hπ : π i with
    | some r => exact (edistTrunc_eq_some_iff G).mpr (hpos (i, r) hπ)
    | none => exact (edistTrunc_eq_none_iff G).mpr fun r ↦ hneg (i, r) (by simp [hπ])

private def swapTwo {n : ℕ} (hn : 2 ≤ n) (p₀ p₁ : Fin n) : Equiv.Perm (Fin n) :=
  let s₀ := Equiv.swap (⟨0, by omega⟩ : Fin n) p₀
  s₀.trans (Equiv.swap (s₀ ⟨1, by omega⟩) p₁)

private lemma swapTwo_zero {n : ℕ} (hn : 2 ≤ n) {p₀ p₁ : Fin n} (hne : p₀ ≠ p₁) :
    swapTwo hn p₀ p₁ ⟨0, by omega⟩ = p₀ := by
  dsimp only [swapTwo]
  have hs₀ : Equiv.swap (⟨0, by omega⟩ : Fin n) p₀ ⟨0, by omega⟩ = p₀ :=
    Equiv.swap_apply_left _ _
  have hne₁ : p₀ ≠ Equiv.swap (⟨0, by omega⟩ : Fin n) p₀ ⟨1, by omega⟩ := fun h ↦
    absurd (congrArg Fin.val ((Equiv.swap (⟨0, by omega⟩ : Fin n) p₀).injective (hs₀.trans h)))
      (by simp)
  simpa [Equiv.trans_apply, hs₀] using Equiv.swap_apply_of_ne_of_ne hne₁ hne

private lemma swapTwo_one {n : ℕ} (hn : 2 ≤ n) (p₀ p₁ : Fin n) :
    swapTwo hn p₀ p₁ ⟨1, by omega⟩ = p₁ := by
  simp [swapTwo, Equiv.trans_apply]

private def prop27Conds {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ) (d : Fin n → Fin n → ℕ) : Prop :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  (∀ i j : Fin n, i < j → d i j ≤ k i + k j ∧ Even (k i + k j - d i j)) ∧
  (∀ i j : Fin n, i < j → (k i₀ + k i₁ - d i₀ i₁) / 2 ≤ (k i + k j - d i j) / 2) ∧
  (∀ i j : Fin n, i < j → k i ≤ k j + d i j) ∧
  (∀ i : Fin n,
    (d i₀ i + k i₁ < k i₀ + d i₁ i ∧ k i + d i₀ i₁ = k i₀ + d i₁ i) ∨
    (k i₀ + d i₁ i ≤ d i₀ i + k i₁ ∧ k i + d i₀ i₁ = k i₁ + d i₀ i))

private noncomputable def posConjSmallPoly (k₀ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if k₀ = 0 then 1 else MvPolynomial.X 1 * (MvPolynomial.X 1 - 1) ^ (k₀ - 1)

private noncomputable def minPair {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ)
    (d_mat : Fin n → Fin n → ℕ) : Fin n × Fin n :=
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lpair : Fin n × Fin n → ℕ := fun p ↦ (k p.1 + k p.2 - d_mat p.1 p.2) / 2
  have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  Classical.choose (pairs.exists_min_image lpair hne)

private lemma minPair_spec {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ) (d_mat : Fin n → Fin n → ℕ) :
    (minPair hn k d_mat).1 < (minPair hn k d_mat).2 ∧
      ∀ p : Fin n × Fin n, p.1 < p.2 →
        (k (minPair hn k d_mat).1 + k (minPair hn k d_mat).2 -
          d_mat (minPair hn k d_mat).1 (minPair hn k d_mat).2) / 2 ≤
          (k p.1 + k p.2 - d_mat p.1 p.2) / 2 := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lpair : Fin n × Fin n → ℕ := fun p ↦ (k p.1 + k p.2 - d_mat p.1 p.2) / 2
  have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  have hsp := Classical.choose_spec (pairs.exists_min_image lpair hne)
  exact ⟨(Finset.mem_filter.mp hsp.1).2, fun p hp ↦
    hsp.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩

private noncomputable def posConjTreePoly {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ)
    (d_mat : Fin n → Fin n → ℕ) : MvPolynomial (Fin 2) ℤ :=
  let _ := Classical.propDecidable
  if ∀ p : Fin n × Fin n, p.1 < p.2 → d_mat p.1 p.2 ≤ k p.1 + k p.2 then
    let p₀ := minPair hn k d_mat
    let sw := swapTwo hn p₀.1 p₀.2
    let k' : Fin n → ℕ := fun i ↦ k (sw i)
    let d' : Fin n → Fin n → ℕ := fun i j ↦ d_mat (sw i) (sw j)
    if prop27Conds hn k' d' then
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      let ℓ := (k' i₀ + k' i₁ - d' i₀ i₁) / 2
      if ℓ = 0 then 1 else
        let r₁ := k' i₀ - ℓ
        let distC : Fin n → ℕ := fun q ↦
          let m := (d' i₀ q + d' i₁ q - d' i₀ i₁) / 2
          let s := d' i₀ q - m
          m + if s ≤ r₁ then r₁ - s else s - r₁
        let m_deg : ℕ := ((Finset.univ : Finset (Fin n)).filter fun q ↦
          distC q ≠ 0 ∧ ∀ q' < q, distC q' = 0 ∨ d' q' q = distC q' + distC q).card
        (MvPolynomial.X 1 - (m_deg : MvPolynomial (Fin 2) ℤ)) *
          (MvPolynomial.X 1 - 1) ^ (ℓ - 1)
    else 0
  else 0

private noncomputable def posConjRadii {m K : ℕ} (T : Finset (Fin m × Fin (K + 1)))
    (i : Fin (T.image Prod.fst).card) : ℕ :=
  let e : Fin (T.image Prod.fst).card ↪o Fin m := (T.image Prod.fst).orderEmbOfFin rfl
  if h : ∃ r, (e i, r) ∈ T then (Classical.choose h).1 else 0

private lemma exists_mem_of_posConjRadii {m K : ℕ} (T : Finset (Fin m × Fin (K + 1)))
    (i : Fin (T.image Prod.fst).card) :
    ∃ r : Fin (K + 1), ((T.image Prod.fst).orderEmbOfFin rfl i, r) ∈ T ∧
      r.1 = posConjRadii T i := by
  let e := (T.image Prod.fst).orderEmbOfFin rfl
  have hex : ∃ r, (e i, r) ∈ T := by
    obtain ⟨⟨j, r⟩, hjT, hj⟩ :=
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem (T.image Prod.fst) rfl i)
    exact ⟨r, by dsimp at hj; rw [← hj]; exact hjT⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  dsimp only [posConjRadii]; split_ifs with h
  · rfl
  · exact absurd hex h

private noncomputable def posConjPoly {m K : ℕ}
    (δ : Fin m → Fin m → Option (Fin (4 * K + 1)))
    (T : Finset (Fin m × Fin (K + 1))) : MvPolynomial (Fin 2) ℤ :=
  let S : Finset (Fin m) := T.image Prod.fst
  let n := S.card
  let e : Fin n ↪o Fin m := S.orderEmbOfFin rfl
  if T = ∅ then MvPolynomial.X 0 else
    if ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2 then
      if ∀ i j : Fin n, ∃ d : Fin (4 * K + 1), δ (e i) (e j) = some d ∧ d.1 ≤ 2 * K then
        let d_mat : Fin n → Fin n → ℕ := fun i j ↦ (δ (e i) (e j)).elim 0 Fin.val
        if hn2 : 2 ≤ n then posConjTreePoly hn2 (posConjRadii T) d_mat
        else if hn0 : 0 < n then posConjSmallPoly (posConjRadii T ⟨0, hn0⟩) else 0
      else 0
    else 0

private lemma card_posConjSmallPoly {W : Type*} [Fintype W] (G : SimpleGraph W)
    [G.LocallyFinite] {d K k₀ : ℕ} (hreg : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hk₀ : k₀ ≤ K)
    (hg : (8 * K + 2 : ℕ∞) ≤ G.egirth) (a₀ : W) :
    ((Finset.univ.filter fun x : W ↦ G.edist x a₀ = k₀).card : ℤ) =
      MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (posConjSmallPoly k₀) := by
  classical
  dsimp only [posConjSmallPoly]
  split_ifs with hk
  · subst hk
    have hset : (Finset.univ.filter fun x : W ↦ G.edist x a₀ = (0 : ℕ)) = {a₀} := by
      ext x; simp [SimpleGraph.edist_eq_zero_iff]
    rw [hset, Finset.card_singleton]; simp
  · have hpos : 1 ≤ k₀ := Nat.pos_of_ne_zero hk
    have hset : ((Finset.univ.filter fun x : W ↦ G.edist x a₀ = k₀) : Set W) =
        G.avoidBranchSphere a₀ k₀ {a₀} := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_avoidBranchSphere_iff]
      refine ⟨fun hed ↦ ?_, fun h ↦ by rw [SimpleGraph.edist_comm]; exact h.1⟩
      rw [SimpleGraph.edist_comm] at hed
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hed
      have hplen : w.bypass.length = k₀ := le_antisymm
        (hw ▸ w.length_bypass_le_length) (Nat.cast_le.mp (hed ▸ G.edist_le w.bypass))
      exact ⟨hed, w.bypass, w.bypass_isPath, hplen, fun v _ hvs ↦ by simpa using hvs⟩
    have hS : ∀ u ∈ ({a₀} : Set W), G.edist a₀ u ≤ k₀ → ∃ q : G.Walk u a₀,
        q.IsPath ∧ q.length = G.dist u a₀ ∧ ∀ v ∈ q.support, v ∈ ({a₀} : Set W) := by
      rintro u (rfl : u = a₀) _
      exact ⟨.nil, Walk.IsPath.nil, by simp, fun v hv ↦ by simpa using hv⟩
    have hg' : (2 * k₀ + 2 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * k₀ + 2 ≤ 8 * K + 2)) hg
    have hnc := G.ncard_avoidBranchSphere_eq hreg hpos hg' hS
    have hinter : G.neighborSet a₀ ∩ {a₀} = ∅ := by ext v; simp
    rw [hinter, Set.ncard_empty, Nat.sub_zero] at hnc
    have hcard :
        (Finset.univ.filter fun x : W ↦ G.edist x a₀ = k₀).card = d * (d - 1) ^ (k₀ - 1) := by
      rw [← Set.ncard_coe_finset, hset, hnc]
    rw [hcard]
    simp [Nat.cast_sub hd1]

private lemma convClosure_subset_metricBall_of_mem {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {z : V} {R : ℕ} {S : Set V} (hS : ∀ a ∈ S, G.edist z a ≤ R) :
    ∀ v ∈ convClosure G S, G.edist z v ≤ R := by
  intro v hv
  obtain ⟨a₁, ha₁, a₂, ha₂, hva⟩ := mem_convClosure_iff.mp hv
  have hlt₁ : G.edist a₁ z < ⊤ := by
    rw [SimpleGraph.edist_comm]; exact lt_of_le_of_lt (hS a₁ ha₁) (ENat.natCast_lt_top R)
  have hlt₂ : G.edist z a₂ < ⊤ := lt_of_le_of_lt (hS a₂ ha₂) (ENat.natCast_lt_top R)
  rcases pathSet_subset_union_of_edist_lt_top' hG hlt₁ hlt₂ hva with hv₁ | hv₂
  · rw [pathSet_comm] at hv₁
    exact (le_self_add.trans (pathSet_split_of_mem hG hv₁).1.le).trans (hS a₁ ha₁)
  · exact (le_self_add.trans (pathSet_split_of_mem hG hv₂).1.le).trans (hS a₂ ha₂)

private lemma card_neighborSet_inter_convClosure_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → V) (k : Fin n → ℕ)
    (d : Fin n → Fin n → ℕ) (hd : ∀ i j, G.edist (a i) (a j) = d i j) {c : V} {ℓ : ℕ}
    (hc_p : c ∈ pathSet G (a ⟨0, by omega⟩) (a ⟨1, by omega⟩))
    (hc₀ : G.edist (a ⟨0, by omega⟩) c = (k ⟨0, by omega⟩ - ℓ : ℕ))
    (hc_conv : c ∈ convClosure G (Set.range a)) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let r₁ := k i₀ - ℓ
    let distC : Fin n → ℕ := fun q ↦
      let m := (d i₀ q + d i₁ q - d i₀ i₁) / 2; let s := d i₀ q - m
      m + if s ≤ r₁ then r₁ - s else s - r₁
    (G.neighborSet c ∩ convClosure G (Set.range a)).ncard =
      ((Finset.univ : Finset (Fin n)).filter fun q ↦
        distC q ≠ 0 ∧ ∀ q' < q, distC q' = 0 ∨ d q' q = distC q' + distC q).card := by
  classical
  intro i₀ i₁ r₁ distC
  have hsym (i j : Fin n) : d i j = d j i :=
    Nat.cast_injective ((hd i j).symm.trans (SimpleGraph.edist_comm.trans (hd j i)))
  have hdistC (q : Fin n) : G.edist (a q) c = distC q := by
    have h := edist_to_path_point_eq' hG (hd i₀ i₁) hc_p hc₀ (hd q i₀) (hd q i₁)
    rwa [hsym q i₀, hsym q i₁] at h
  have hca (q : Fin n) : G.edist c (a q) = distC q := by
    rw [SimpleGraph.edist_comm]; exact hdistC q
  let Q : Finset (Fin n) := Finset.univ.filter fun q ↦
    distC q ≠ 0 ∧ ∀ q' < q, distC q' = 0 ∨ d q' q = distC q' + distC q
  let SN := G.neighborSet c ∩ convClosure G (Set.range a)
  have hstep : ∀ q : Fin n, distC q ≠ 0 →
      ∃! w : V, w ∈ G.neighborSet c ∧ w ∈ pathSet G c (a q) := fun q hq ↦ by
    obtain ⟨⟨w, hw, hw_u⟩, _⟩ := existsUnique_mem_pathSet_edist hG (hca q) (Nat.pos_of_ne_zero hq)
    exact ⟨w, ⟨(G.mem_neighborSet c w).mpr (edist_eq_one_iff_adj.mp hw.2), hw.1⟩,
      fun w' ⟨ha', hw'⟩ ↦ hw_u w' ⟨hw', edist_eq_one_iff_adj.mpr ((G.mem_neighborSet c w').mp ha')⟩⟩
  let stepOf : Fin n → V := fun q ↦
    if hq : distC q ≠ 0 then Classical.choose (hstep q hq).exists else c
  have hstepOf {q : Fin n} (hq : distC q ≠ 0) :
      stepOf q ∈ G.neighborSet c ∧ stepOf q ∈ pathSet G c (a q) := by
    dsimp only [stepOf]; split_ifs; exact Classical.choose_spec (hstep q hq).exists
  have hstep_uniq {q : Fin n} (hq : distC q ≠ 0) {w : V}
      (hw : w ∈ G.neighborSet c ∧ w ∈ pathSet G c (a q)) : stepOf q = w := by
    dsimp only [stepOf]; split_ifs
    exact (hstep q hq).unique (Classical.choose_spec (hstep q hq).exists) hw
  have hstepOf_eq {q₁ q₂ : Fin n} (h₁ : distC q₁ ≠ 0) (h₂ : distC q₂ ≠ 0) :
      stepOf q₁ = stepOf q₂ ↔ d q₁ q₂ ≠ distC q₁ + distC q₂ := by
    have hs₁ := hstepOf h₁; have hs₂ := hstepOf h₂
    have ha₁ : G.Adj c (stepOf q₁) := (G.mem_neighborSet c _).mp hs₁.1
    have ha₂ : G.Adj c (stepOf q₂) := (G.mem_neighborSet c _).mp hs₂.1
    constructor
    · intro heq hsum
      have hw_len (q : Fin n) (hs : stepOf q₁ ∈ pathSet G c (a q)) :
          G.edist (stepOf q₁) (a q) = (distC q - 1 : ℕ) := by
        have hp := (pathSet_split_of_mem hG hs).1
        rw [hca q, edist_eq_one_iff_adj.mpr ha₁] at hp
        have hfin : G.edist (stepOf q₁) (a q) < ⊤ :=
          (ENat.add_lt_top.mp (hp.symm ▸ ENat.natCast_lt_top (distC q))).2
        rw [← ENat.natCast_toNat hfin.ne, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hp
        rw [← ENat.natCast_toNat hfin.ne]; exact congrArg Nat.cast (by omega)
      have hw₁ := hw_len q₁ hs₁.2
      have hw₂ := hw_len q₂ (heq ▸ hs₂.2)
      have htri : G.edist (a q₁) (a q₂) ≤
          G.edist (a q₁) (stepOf q₁) + G.edist (stepOf q₁) (a q₂) := G.edist_triangle
      rw [hd q₁ q₂, @SimpleGraph.edist_comm _ G (a q₁) (stepOf q₁), hw₁, hw₂,
        ← Nat.cast_add, Nat.cast_le] at htri
      have h1' : 1 ≤ distC q₁ := Nat.pos_of_ne_zero h₁
      have h2' : 1 ≤ distC q₂ := Nat.pos_of_ne_zero h₂
      omega
    · intro hne_sum; by_contra hne_w
      have hinter := inter_subset_singleton_of_ne_first_step' hG ha₁ ha₂ hs₁.2 hs₂.2 hne_w
      have hlt₁ : G.edist (a q₁) c < ⊤ := (hdistC q₁) ▸ ENat.natCast_lt_top _
      have hlt₂ : G.edist c (a q₂) < ⊤ := (hca q₂) ▸ ENat.natCast_lt_top _
      have heq_ed := (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG hlt₁ hlt₂ hinter).1
      rw [hd q₁ q₂, hdistC q₁, hca q₂, ← Nat.cast_add, Nat.cast_inj] at heq_ed
      exact hne_sum heq_ed
  have hmem_SN {q : Fin n} (hq : distC q ≠ 0) : stepOf q ∈ SN := by
    refine ⟨(hstepOf hq).1, ?_⟩
    rw [← convClosure_idem hG (Set.range a)]
    exact mem_convClosure_iff.mpr ⟨c, hc_conv, a q, subset_convClosure G _ ⟨q, rfl⟩, (hstepOf hq).2⟩
  have hsurj : ∀ w ∈ SN, ∃ q ∈ Q, stepOf q = w := by
    intro w ⟨hw_nb, hw_conv⟩
    have hw_ne : w ≠ c := (G.ne_of_adj ((G.mem_neighborSet c w).mp hw_nb)).symm
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hw_p⟩ := mem_convClosure_iff.mp hw_conv
    have hlt_i : G.edist (a i) c < ⊤ := (hdistC i) ▸ ENat.natCast_lt_top _
    have hlt_j : G.edist c (a j) < ⊤ := (hca j) ▸ ENat.natCast_lt_top _
    have hex_q : ∃ q : Fin n, distC q ≠ 0 ∧ stepOf q = w := by
      have zero_absurd (q : Fin n) (hwq : w ∈ pathSet G c (a q)) (h0 : distC q = 0) : False := by
        have hca0 : G.edist c (a q) = 0 := by rw [hca q, h0]; rfl
        have hps0 : pathSet G c (a q) = {c} := by
          rw [edist_eq_zero_iff.mp hca0, pathSet_self hG]
        rw [hps0] at hwq; exact hw_ne hwq
      rcases pathSet_subset_union_of_edist_lt_top' hG hlt_i hlt_j hw_p with hwi | hwj
      · rw [pathSet_comm] at hwi
        have hqi : distC i ≠ 0 := zero_absurd i hwi
        exact ⟨i, hqi, hstep_uniq hqi ⟨hw_nb, hwi⟩⟩
      · have hqj : distC j ≠ 0 := zero_absurd j hwj
        exact ⟨j, hqj, hstep_uniq hqj ⟨hw_nb, hwj⟩⟩
    let S_w : Finset (Fin n) := Finset.univ.filter fun q ↦ distC q ≠ 0 ∧ stepOf q = w
    have hS_ne : S_w.Nonempty := let ⟨q, hq1, hq2⟩ := hex_q; ⟨q, by simp [S_w, hq1, hq2]⟩
    let q₀ := S_w.min' hS_ne
    have hq₀ := Finset.mem_filter.mp (S_w.min'_mem hS_ne)
    refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀.2.1, fun q' hlt ↦ ?_⟩, hq₀.2.2⟩
    by_cases hq' : distC q' = 0
    · exact Or.inl hq'
    · refine Or.inr (by_contra fun hne_sum ↦ ?_)
      have heq_step : stepOf q' = w := ((hstepOf_eq hq' hq₀.2.1).mpr hne_sum).trans hq₀.2.2
      exact not_le_of_gt hlt
        (S_w.min'_le q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq', heq_step⟩))
  have hinj : Set.InjOn stepOf (Q : Set (Fin n)) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have hf₁ := (Finset.mem_filter.mp hq₁).2; have hf₂ := (Finset.mem_filter.mp hq₂).2
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · rcases hf₂.2 q₁ hlt with h0 | hsum
      · exact absurd h0 hf₁.1
      · exact absurd heq ((hstepOf_eq hf₁.1 hf₂.1).not.mpr (not_not.mpr hsum))
    · rfl
    · rcases hf₁.2 q₂ hgt with h0 | hsum
      · exact absurd h0 hf₂.1
      · exact absurd heq.symm ((hstepOf_eq hf₂.1 hf₁.1).not.mpr (not_not.mpr hsum))
  have himg : stepOf '' (Q : Set (Fin n)) = SN := by
    ext w
    exact ⟨fun ⟨q, hq, hw⟩ ↦ hw ▸ hmem_SN (Finset.mem_filter.mp hq).2.1,
      fun hw ↦ let ⟨q, hq, hwq⟩ := hsurj w hw; ⟨q, hq, hwq⟩⟩
  change SN.ncard = Q.card; rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]

private lemma card_posConjTreePoly {W : Type*} [Fintype W] (G : SimpleGraph W)
    [G.LocallyFinite] {d m K n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hreg : G.IsRegularOfDegree d) (hd2 : max 2 (m + 1) ≤ d)
    (hg : (8 * K + 2 : ℕ∞) ≤ G.egirth) (a : Fin n → W) (k : Fin n → ℕ)
    (d_mat : Fin n → Fin n → ℕ) (hkK : ∀ i, k i ≤ K)
    (hd_mat : ∀ i j, G.edist (a i) (a j) = d_mat i j ∧ d_mat i j ≤ 2 * K) :
    ((Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i).card : ℤ) =
      MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (posConjTreePoly hn k d_mat) := by
  classical
  let z := a ⟨0, by omega⟩; let R := 4 * K; let B := G.metricBall z R; let T_B := G.induce B
  have hTB_acyc : T_B.IsAcyclic := isAcyclic_induce_metricBall G z R
    (le_trans (by exact_mod_cast (by omega : 2 * R + 2 ≤ 8 * K + 2)) hg)
  have ha_ball2K : ∀ i : Fin n, a i ∈ G.metricBall z (2 * K) := fun i ↦ by
    rw [mem_metricBall_iff, (hd_mat ⟨0, by omega⟩ i).1]; exact Nat.cast_le.mpr (hd_mat _ i).2
  have ha_ballR : ∀ i : Fin n, a i ∈ B := fun i ↦
    G.metricBall_mono (by omega) (ha_ball2K i)
  let a_B : Fin n → B := fun i ↦ ⟨a i, ha_ballR i⟩
  have hTB_dist (i j : Fin n) : T_B.edist (a_B i) (a_B j) = d_mat i j := by
    obtain ⟨hv, hT⟩ := (edist_induce_metricBall_eq_iff (R := R) (ha_ball2K i) (hd_mat i j).2
      (by omega)).mpr (hd_mat i j).1
    have hsub : (⟨a j, hv⟩ : B) = a_B j := rfl
    rwa [hsub] at hT
  have hsol_iff (x : W) : (∀ i : Fin n, G.edist x (a i) = k i) ↔
      ∃ hx : x ∈ B, ∀ i : Fin n, T_B.edist ⟨x, hx⟩ (a_B i) = k i := by
    refine ⟨fun hx ↦ ?_, fun ⟨hxB, hT⟩ i ↦ ?_⟩
    · have hxB : x ∈ B := by
        rw [mem_metricBall_iff, SimpleGraph.edist_comm, hx ⟨0, by omega⟩]
        exact Nat.cast_le.mpr (le_trans (hkK _) (by omega))
      refine ⟨hxB, fun i ↦ ?_⟩
      obtain ⟨hv, hT⟩ := (edist_induce_metricBall_eq_iff (R := R) (ha_ball2K i) (hkK i)
        (by omega)).mpr (by rw [SimpleGraph.edist_comm]; exact hx i)
      have hsub : (⟨x, hv⟩ : B) = ⟨x, hxB⟩ := rfl
      rw [hsub] at hT
      rw [SimpleGraph.edist_comm]; exact hT
    · rw [SimpleGraph.edist_comm]
      exact (edist_induce_metricBall_eq_iff (R := R) (ha_ball2K i) (hkK i) (by omega)).mp
        ⟨hxB, by rw [SimpleGraph.edist_comm]; exact hT i⟩
  let p₀ := minPair hn k d_mat
  have hp₀ := minPair_spec hn k d_mat
  let sw := swapTwo hn p₀.1 p₀.2
  let k' : Fin n → ℕ := fun i ↦ k (sw i)
  let d' : Fin n → Fin n → ℕ := fun i j ↦ d_mat (sw i) (sw j)
  let a'_B : Fin n → B := fun i ↦ a_B (sw i)
  have hTB_dist' (i j : Fin n) : T_B.edist (a'_B i) (a'_B j) = d' i j := hTB_dist (sw i) (sw j)
  have hTB_dist'_nat (i j : Fin n) : T_B.dist (a'_B i) (a'_B j) = d' i j :=
    Nat.cast_injective ((edist_ne_top_iff_reachable.mp
      ((hTB_dist' i j) ▸ ENat.natCast_ne_top _)).coe_dist_eq_edist.trans (hTB_dist' i j))
  have hd'_sym (i j : Fin n) : d' i j = d' j i := Nat.cast_injective
    ((hTB_dist' i j).symm.trans (SimpleGraph.edist_comm.trans (hTB_dist' j i)))
  dsimp only [posConjTreePoly]
  split_ifs with hvalid hcond hℓ0
  · obtain ⟨c_B, ⟨_, _, _, _, hiff_sph⟩, _⟩ := exists_center_in_convClosure_of_conds hTB_acyc hn
      hTB_dist' hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    have hset : (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i) = {c_B.1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hsol_iff x]
      refine ⟨fun ⟨hxB, hx⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
      · have hmem := (hiff_sph ⟨x, hxB⟩).mp fun i ↦ hx (sw i)
        have hℓ0' : (k' ⟨0, by omega⟩ + k' ⟨1, by omega⟩ - d' ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 =
            0 := hℓ0
        change ⟨x, hxB⟩ ∈ T_B.avoidBranchSphere c_B
          ((k' ⟨0, by omega⟩ + k' ⟨1, by omega⟩ - d' ⟨0, by omega⟩ ⟨1, by omega⟩) / 2)
          (convClosure T_B (Set.range a'_B)) at hmem
        rw [hℓ0', avoidBranchSphere_zero, Set.mem_singleton_iff] at hmem
        exact congrArg Subtype.val hmem
      · subst hx_eq
        refine ⟨c_B.2, fun i ↦ ?_⟩
        have hmem : c_B ∈ T_B.avoidBranchSphere c_B 0 (convClosure T_B (Set.range a'_B)) := by
          rw [avoidBranchSphere_zero, Set.mem_singleton_iff]
        have hℓ0' : (k' ⟨0, by omega⟩ + k' ⟨1, by omega⟩ - d' ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 =
            0 := hℓ0
        have hc' := (hiff_sph c_B).mpr (by
          change c_B ∈ T_B.avoidBranchSphere c_B
            ((k' ⟨0, by omega⟩ + k' ⟨1, by omega⟩ - d' ⟨0, by omega⟩ ⟨1, by omega⟩) / 2)
            (convClosure T_B (Set.range a'_B))
          rw [hℓ0']
          exact hmem)
        have hci := hc' (sw.symm i)
        dsimp only [a'_B, k'] at hci
        rwa [sw.apply_symm_apply] at hci
    rw [hset, Finset.card_singleton]; simp
  · obtain ⟨c_B, ⟨hc_p, hac₀, hc_conv, _, hiff_sph⟩, _⟩ := exists_center_in_convClosure_of_conds
      hTB_acyc hn hTB_dist' hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let ℓ := (k' i₀ + k' i₁ - d' i₀ i₁) / 2
    have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    have hℓ_le : ℓ ≤ k' i₀ := by
      have hd00 : d' i₀ i₀ = 0 := Nat.cast_injective ((hTB_dist' i₀ i₀).symm.trans edist_self)
      have hcond_ii0 := hcond.2.2.2 i₀
      have hk10 : k' i₁ ≤ k' i₀ + d' i₀ i₁ :=
        prop_2_7_symm_triangle_of_cond_ii (k := k') (d := d')
          hn hd00 (hd'_sym i₁ i₀) hcond_ii0
      dsimp only [ℓ]; omega
    have hℓ_leK : ℓ ≤ K := hℓ_le.trans (hkK (sw i₀))
    let A_B := convClosure T_B (Set.range a'_B); let S := Subtype.val '' A_B
    have hAB_2K (v : B) (hv : v ∈ A_B) : T_B.edist (a_B ⟨0, by omega⟩) v ≤ (2 * K : ℕ) := by
      refine convClosure_subset_metricBall_of_mem (S := Set.range a'_B) hTB_acyc ?_ v hv
      rintro u ⟨j, rfl⟩
      rw [hTB_dist ⟨0, by omega⟩ (sw j)]
      exact Nat.cast_le.mpr (hd_mat ⟨0, by omega⟩ (sw j)).2
    have hS_2K (u : W) (hu : u ∈ S) : G.edist z u ≤ (2 * K : ℕ) := by
      obtain ⟨v, hv, rfl⟩ := hu
      exact ((Embedding.induce B).toHom.edist_le (a_B ⟨0, by omega⟩) v).trans (hAB_2K v hv)
    have hc_2K : c_B.1 ∈ G.metricBall z (2 * K) := by
      rw [mem_metricBall_iff]; exact hS_2K c_B.1 ⟨c_B, hc_conv, rfl⟩
    have hset : ((Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i) : Set W) =
        G.avoidBranchSphere c_B.1 ℓ S := by
      ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsol_iff x]
      refine ⟨fun ⟨hxB, hx⟩ ↦ ?_, fun hxG ↦ ?_⟩
      · obtain ⟨hT_ed, q, hq, hqlen, hqA⟩ :=
          mem_avoidBranchSphere_iff.mp ((hiff_sph ⟨x, hxB⟩).mp fun i ↦ hx (sw i))
        have hG_ed : G.edist c_B.1 x = ℓ :=
          (edist_induce_metricBall_eq_iff (R := R) hc_2K hℓ_leK (by omega)).mp ⟨hxB, hT_ed⟩
        refine mem_avoidBranchSphere_iff.mpr ⟨hG_ed, q.map (Embedding.induce B).toHom,
          hq.map Subtype.val_injective, by erw [Walk.length_map]; exact hqlen, fun v hv hvS ↦ ?_⟩
        erw [Walk.support_map, List.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv; obtain ⟨u', hu', huu'⟩ := hvS
        exact congrArg Subtype.val (hqA u hu ((Subtype.ext huu') ▸ hu'))
      · obtain ⟨_, p, hp, hplen, hpS⟩ := mem_avoidBranchSphere_iff.mp hxG
        have hpB : ∀ w ∈ p.support, w ∈ B := fun w hw ↦ by
          rw [mem_metricBall_iff]
          have hle_p : G.edist c_B.1 w ≤ ℓ := (p.takeUntil w hw).edist_le.trans
            (Nat.cast_le.mpr ((p.length_takeUntil_le_length hw).trans_eq hplen))
          calc G.edist z w ≤ G.edist z c_B.1 + G.edist c_B.1 w := G.edist_triangle
            _ ≤ (2 * K : ℕ) + (ℓ : ℕ) := add_le_add (hS_2K c_B.1 ⟨c_B, hc_conv, rfl⟩) hle_p
            _ ≤ (R : ℕ∞) := by exact_mod_cast (by omega : 2 * K + ℓ ≤ R)
        have hxB : x ∈ B := hpB x p.end_mem_support
        refine ⟨hxB, fun i ↦ ?_⟩
        let q : T_B.Walk c_B ⟨x, hxB⟩ := p.induce B hpB
        have hq : q.IsPath := by
          rw [Walk.isPath_def]
          have hsupp := congrArg Walk.support (p.map_induce hpB)
          rw [Walk.support_map] at hsupp
          exact List.Nodup.of_map _ (hsupp.symm ▸ hp.support_nodup)
        have hqlen : q.length = ℓ := by
          have hlen := congrArg Walk.length (p.map_induce hpB); rw [Walk.length_map] at hlen
          exact hlen.trans hplen
        have hqA : ∀ u ∈ q.support, u ∈ A_B → u = c_B := fun u hu huA ↦ by
          have hu_supp : u.1 ∈ p.support := by
            have hsupp := congrArg Walk.support (p.map_induce hpB)
            erw [← hsupp, Walk.support_map, List.mem_map]; exact ⟨u, hu, rfl⟩
          exact Subtype.ext (hpS u.1 hu_supp ⟨u, huA, rfl⟩)
        have hx' := (hiff_sph ⟨x, hxB⟩).mpr
          ((mem_avoidBranchSphere_iff_of_isAcyclic hTB_acyc).mpr ⟨q, hq, hqlen, hqA⟩)
        have hxi := hx' (sw.symm i)
        dsimp only [a'_B, k'] at hxi
        rwa [sw.apply_symm_apply] at hxi
    have hS_star : ∀ u ∈ S, G.edist c_B.1 u ≤ ℓ →
        ∃ p : G.Walk u c_B.1, p.IsPath ∧ p.length = G.dist u c_B.1 ∧ ∀ v ∈ p.support, v ∈ S := by
      rintro u ⟨v, hvA, rfl⟩ _
      have hvc : T_B.edist v c_B ≤ (4 * K : ℕ) := by
        calc T_B.edist v c_B ≤ T_B.edist v (a_B ⟨0, by omega⟩) +
            T_B.edist (a_B ⟨0, by omega⟩) c_B := T_B.edist_triangle
          _ ≤ (2 * K : ℕ) + (2 * K : ℕ) := by
              rw [@SimpleGraph.edist_comm _ T_B v _]
              exact add_le_add (hAB_2K v hvA) (hAB_2K c_B hc_conv)
          _ = (4 * K : ℕ) := by exact_mod_cast (by omega : 2 * K + 2 * K = 4 * K)
      obtain ⟨q, hq, _⟩ := existsUnique_isPath_of_edist_lt_top hTB_acyc
        (lt_of_le_of_lt hvc (ENat.natCast_lt_top _))
      have hq_len : q.length ≤ 4 * K := by
        obtain ⟨q', hq', hq'_len⟩ := q.reachable.exists_path_of_dist
        have hqq' : q = q' :=
          congrArg Subtype.val ((hTB_acyc.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨q', hq'⟩)
        rw [hqq', hq'_len]; exact Nat.cast_le.mp (q.reachable.coe_dist_eq_edist.trans_le hvc)
      let p := q.map (Embedding.induce B).toHom
      have hp : p.IsPath := hq.map Subtype.val_injective
      have hp_len : p.length ≤ 4 * K := by rw [Walk.length_map]; exact hq_len
      have hp_dist : p.length = G.dist v.1 c_B.1 := by
        obtain ⟨p', hp', hp'_len⟩ := p.reachable.exists_path_of_dist
        have hp'_le : p'.length ≤ p.length := hp'_len ▸ G.dist_le p
        have hsum : (p.length + p'.length : ℕ∞) < G.egirth :=
          lt_of_lt_of_le (by exact_mod_cast (by omega : p.length + p'.length < 8 * K + 2)) hg
        rw [eq_of_isPath_of_length_add_lt_egirth hp hp' hsum, hp'_len]
        rfl
      refine ⟨p, hp, hp_dist, fun w hw ↦ ?_⟩
      erw [Walk.support_map, List.mem_map] at hw; obtain ⟨y, hy, rfl⟩ := hw
      refine ⟨y, ?_, rfl⟩
      change y ∈ convClosure T_B (Set.range a'_B)
      rw [← convClosure_idem hTB_acyc (Set.range a'_B)]
      exact mem_convClosure_iff.mpr
        ⟨v, hvA, c_B, hc_conv, (pathSet_eq_support_of_isPath hTB_acyc hq).symm ▸ hy⟩
    have hnc_sph := G.ncard_avoidBranchSphere_eq hreg hℓ_pos
      (le_trans (by exact_mod_cast (by omega : 2 * ℓ + 2 ≤ 8 * K + 2)) hg) hS_star
    have hdeg_eq : (G.neighborSet c_B.1 ∩ S).ncard = (T_B.neighborSet c_B ∩ A_B).ncard := by
      have himg : Subtype.val '' (T_B.neighborSet c_B ∩ A_B) = G.neighborSet c_B.1 ∩ S := by
        ext w; simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
        exact ⟨fun ⟨w', ⟨ha, hw'⟩, hw⟩ ↦ hw ▸ ⟨ha, w', hw', rfl⟩,
          fun ⟨ha, w', hw', hw⟩ ↦ ⟨w', ⟨by change G.Adj c_B.1 w'.1; rw [hw]; exact ha, hw'⟩, hw⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hdeg_mat := card_neighborSet_inter_convClosure_eq hTB_acyc hn a'_B k' d' hTB_dist'
      hc_p hac₀ hc_conv
    let r₁ := k' i₀ - ℓ
    let distC : Fin n → ℕ := fun q ↦
      let m := (d' i₀ q + d' i₁ q - d' i₀ i₁) / 2; let s := d' i₀ q - m
      m + if s ≤ r₁ then r₁ - s else s - r₁
    let m_deg := ((Finset.univ : Finset (Fin n)).filter fun q ↦
      distC q ≠ 0 ∧ ∀ q' < q, distC q' = 0 ∨ d' q' q = distC q' + distC q).card
    have hm_le : m_deg ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hd_m : m_deg ≤ d := by omega
    have hd_1 : 1 ≤ d := by omega
    have hcard_fin : (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i).card =
        (d - m_deg) * (d - 1) ^ (ℓ - 1) := by
      rw [← Set.ncard_coe_finset, hset, hnc_sph, hdeg_eq, hdeg_mat]
    rw [hcard_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hd_m, Nat.cast_sub hd_1]
    simp only [map_mul, map_pow, map_sub, map_natCast, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 2; convert rfl
  · simp only [map_zero]
    have hmin_T (i j : Fin n) (hij : i < j) :
        (k (sw ⟨0, by omega⟩) + k (sw ⟨1, by omega⟩) -
          T_B.dist (a_B (sw ⟨0, by omega⟩)) (a_B (sw ⟨1, by omega⟩))) / 2 ≤
          (k (sw i) + k (sw j) - T_B.dist (a_B (sw i)) (a_B (sw j))) / 2 := by
      rw [show T_B.dist (a_B (sw ⟨0, by omega⟩)) (a_B (sw ⟨1, by omega⟩)) =
          T_B.dist (a'_B ⟨0, by omega⟩) (a'_B ⟨1, by omega⟩) from rfl,
        show T_B.dist (a_B (sw i)) (a_B (sw j)) = T_B.dist (a'_B i) (a'_B j) from rfl,
        hTB_dist'_nat, hTB_dist'_nat]
      dsimp only [d']
      rw [swapTwo_zero hn hp₀.1.ne, swapTwo_one]
      rcases lt_or_gt_of_ne (sw.injective.ne hij.ne) with hlt | hgt
      · exact hp₀.2 (sw i, sw j) hlt
      · have hsym : d_mat (sw i) (sw j) = d_mat (sw j) (sw i) := hd'_sym i j
        rw [hsym, Nat.add_comm (k (sw i)) (k (sw j))]
        exact hp₀.2 (sw j, sw i) hgt
    have hempty : (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      have ⟨_, hnonneg, hci, hcii⟩ := converse_prop_2_7_of_exists_realization hTB_acyc hn
        (fun i ↦ ((hsol_iff x).mp hx).2 (sw i)) hmin_T
      have hTB_dist_sw (i j : Fin n) : T_B.dist (a_B (sw i)) (a_B (sw j)) = d_mat (sw i) (sw j) :=
        hTB_dist'_nat i j
      simp only [hTB_dist_sw] at hnonneg hci hcii hmin_T
      exact hcond ⟨hnonneg, hmin_T, hci, hcii⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  · simp only [map_zero]
    have hempty : (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a i) = k i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      obtain ⟨p, hp⟩ := not_forall.mp hvalid
      obtain ⟨_, hgt⟩ := not_imp.mp hp
      have htri : (d_mat p.1 p.2 : ℕ∞) ≤ (k p.1 : ℕ) + (k p.2 : ℕ) := by
        rw [← (hd_mat p.1 p.2).1, ← hx p.1, ← hx p.2, @SimpleGraph.edist_comm _ G x (a p.1)]
        exact G.edist_triangle
      have htri' : d_mat p.1 p.2 ≤ k p.1 + k p.2 := by exact_mod_cast htri
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma card_posConjPoly_eq_eval {W : Type*} [Fintype W] (G : SimpleGraph W)
    [G.LocallyFinite] {d m K : ℕ} (hreg : G.IsRegularOfDegree d) (hd2 : max 2 (m + 1) ≤ d)
    (hg : (8 * K + 2 : ℕ∞) ≤ G.egirth) (a : Fin m → W)
    {δ : Fin m → Fin m → Option (Fin (4 * K + 1))} (hdiag : diagramOf G (4 * K) a = δ)
    (T : Finset (Fin m × Fin (K + 1))) :
    ((Finset.univ.filter fun x : W ↦ ∀ p ∈ T, G.edist x (a p.1) = p.2.1).card : ℤ) =
      MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (posConjPoly δ T) := by
  classical
  dsimp only [posConjPoly]
  by_cases hT : T = ∅
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hT h]; subst hT; simp
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT]
  by_cases hfun : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfun h]
    let S := T.image Prod.fst; let n := S.card; let e : Fin n ↪o Fin m := S.orderEmbOfFin rfl
    let k : Fin n → ℕ := posConjRadii T
    have hk_mem (i : Fin n) : ∃ r : Fin (K + 1), (e i, r) ∈ T ∧ r.1 = k i :=
      exists_mem_of_posConjRadii T i
    have hkK (i : Fin n) : k i ≤ K :=
      let ⟨r, _, hr⟩ := hk_mem i; hr ▸ Nat.lt_succ_iff.mp r.2
    have hfilt_eq : (Finset.univ.filter fun x : W ↦ ∀ p ∈ T, G.edist x (a p.1) = p.2.1) =
        Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a (e i)) = k i := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h i ↦ let ⟨r, hrT, hrk⟩ := hk_mem i; hrk ▸ h (e i, r) hrT,
        fun h ⟨j, r⟩ hjT ↦ ?_⟩
      have ⟨i, hi⟩ : ∃ i : Fin n, e i = j := by
        have hjS : (j : Fin m) ∈ (S : Set (Fin m)) :=
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(j, r), hjT, rfl⟩)
        rwa [← Finset.range_orderEmbOfFin (s := S) rfl] at hjS
      obtain ⟨r', hr'T, hr'k⟩ := hk_mem i
      rw [hfun (j, r) hjT (e i, r') hr'T hi.symm, hr'k, ← hi]; exact h i
    rw [hfilt_eq]
    by_cases hbound : ∀ i j : Fin n, ∃ d : Fin (4 * K + 1), δ (e i) (e j) = some d ∧ d.1 ≤ 2 * K
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbound h]
      let d_mat : Fin n → Fin n → ℕ := fun i j ↦ (δ (e i) (e j)).elim 0 Fin.val
      have hd_mat (i j : Fin n) : G.edist (a (e i)) (a (e j)) = d_mat i j ∧ d_mat i j ≤ 2 * K := by
        obtain ⟨d', hδ, hd'⟩ := hbound i j
        rw [← hdiag] at hδ
        have hed := (edistTrunc_eq_some_iff G).mp hδ
        have hdm : d_mat i j = d'.1 := by dsimp only [d_mat]; rw [← hdiag, hδ]; rfl
        exact ⟨hdm.symm ▸ hed, hdm.symm ▸ hd'⟩
      by_cases hn2 : 2 ≤ n
      · split_ifs with hn2'
        · exact card_posConjTreePoly G hn2 ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))
            hreg hd2 hg (fun i ↦ a (e i)) k d_mat hkK hd_mat
        · exact absurd hn2 hn2'
      · have hpos : 0 < n := Finset.card_pos.mpr
          (Finset.image_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
        split_ifs with hn2'
        · exact absurd hn2' hn2
        · have hfilt1 : (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a (e i)) = k i) =
              Finset.univ.filter fun x : W ↦ G.edist x (a (e ⟨0, hpos⟩)) = k ⟨0, hpos⟩ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h ⟨0, hpos⟩, fun h i ↦ (show i = ⟨0, hpos⟩ from Fin.ext (by omega)) ▸ h⟩
          rw [hfilt1]
          exact card_posConjSmallPoly G hreg (by omega) (hkK ⟨0, hpos⟩) hg (a (e ⟨0, hpos⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbound, map_zero]
      have hempty :
          (Finset.univ.filter fun x : W ↦ ∀ i : Fin n, G.edist x (a (e i)) = k i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _ hx; apply hbound; intro i j
        have hed_le : G.edist (a (e i)) (a (e j)) ≤ (2 * K : ℕ) := by
          calc G.edist (a (e i)) (a (e j)) ≤ G.edist (a (e i)) x + G.edist x (a (e j)) :=
                G.edist_triangle
            _ = (k i : ℕ∞) + (k j : ℕ∞) := by
                rw [@SimpleGraph.edist_comm _ G (a (e i)) x, hx i, hx j]
            _ ≤ (2 * K : ℕ) := by
                exact_mod_cast (by have := hkK i; have := hkK j; omega : k i + k j ≤ 2 * K)
        have hne_top : G.edist (a (e i)) (a (e j)) ≠ ⊤ := ne_top_of_le_ne_top
          (ENat.natCast_ne_top (4 * K))
          (hed_le.trans (by exact_mod_cast (by omega : 2 * K ≤ 4 * K)))
        let d_val := (G.edist (a (e i)) (a (e j))).toNat
        have hd_eq : G.edist (a (e i)) (a (e j)) = d_val := (ENat.natCast_toNat hne_top).symm
        have hd_4K : d_val ≤ 4 * K := Nat.cast_le.mp
          (hd_eq ▸ hed_le.trans (by exact_mod_cast (by omega : 2 * K ≤ 4 * K)))
        refine ⟨⟨d_val, Nat.lt_succ_of_le hd_4K⟩, ?_, Nat.cast_le.mp (hd_eq ▸ hed_le)⟩
        rw [← hdiag]; exact (edistTrunc_eq_some_iff G).mpr hd_eq
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfun, map_zero]
    have hempty : (Finset.univ.filter fun x : W ↦ ∀ p ∈ T, G.edist x (a p.1) = p.2.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _ hx
      apply hfun; intro p hp q hq hpq
      have h1 := hx p hp; have h2 := hx q hq; rw [hpq, h2] at h1
      exact Fin.ext (Nat.cast_injective h1).symm
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private noncomputable def profilePoly {m K : ℕ}
    (δ : Fin m → Fin m → Option (Fin (4 * K + 1)))
    (π : Fin m → Option (Fin (K + 1))) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (negSet π).powerset, (-1 : ℤ) ^ S.card • posConjPoly δ (posSet π ∪ S)

private noncomputable def diagPoly {m K : ℕ} (ψ₀ : distLang.Formula (Fin 1 ⊕ Fin m))
    (δ : Fin m → Fin m → Option (Fin (4 * K + 1))) : MvPolynomial (Fin 2) ℤ :=
  ∑ π : Fin m → Option (Fin (K + 1)), if evalQF δ π ψ₀ then profilePoly δ π else 0

private lemma card_diagPoly_eq_eval {W : Type*} [Fintype W] (G : SimpleGraph W)
    [G.LocallyFinite] {d m K : ℕ} (hreg : G.IsRegularOfDegree d) (hd2 : max 2 (m + 1) ≤ d)
    (hg : (8 * K + 2 : ℕ∞) ≤ G.egirth) (a : Fin m → W)
    (ψ₀ : distLang.Formula (Fin 1 ⊕ Fin m)) (hψ₀ : ψ₀.IsQF) (hK : maxQFDist ψ₀ ≤ K)
    {δ : Fin m → Fin m → Option (Fin (4 * K + 1))} (hdiag : diagramOf G (4 * K) a = δ) :
    (@fiberCard distLang W (distStructure G) 1 m ψ₀ a : ℤ) =
      MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (diagPoly ψ₀ δ) := by
  classical
  let _ : distLang.Structure W := distStructure G
  let A : Finset W := Finset.univ.filter fun x : W ↦ evalQF δ (profileOf G K a x) ψ₀ = true
  have hcardA : fiberCard (M := W) ψ₀ a = A.card := by
    rw [fiberCard_def, ← Fintype.card_coe A, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        invFun := fun x ↦ ⟨fun _ ↦ x.1, ?_⟩
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    · have hreal := x.2
      rw [Set.mem_ofPred_eq, show Sum.elim x.1 a = Sum.elim ![x.1 0] a from by
        ext (i | j) <;> [fin_cases i; skip] <;> rfl] at hreal
      exact (evalQF_eq_true_iff_realize G hdiag rfl hψ₀ hK).mpr hreal
    · have hx := (Finset.mem_filter.mp x.2).2
      rw [Set.mem_ofPred_eq, show Sum.elim (fun _ : Fin 1 ↦ x.1) a = Sum.elim ![x.1] a from by
        ext (i | j) <;> [fin_cases i; skip] <;> rfl]
      exact (evalQF_eq_true_iff_realize G hdiag rfl hψ₀ hK).mp hx
  rw [hcardA, Finset.card_eq_sum_card_fiberwise (f := profileOf G K a)
    (t := Finset.univ) (fun x _ ↦ Finset.mem_univ _), Nat.cast_sum]
  dsimp only [diagPoly]; rw [map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hev : evalQF δ π ψ₀ = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    let P_set : Fin m × Fin (K + 1) → Finset W := fun q ↦
      Finset.univ.filter fun x ↦ G.edist x (a q.1) = q.2.1
    let A_pos : Finset W :=
      Finset.univ.filter fun x : W ↦ ∀ p ∈ posSet π, G.edist x (a p.1) = p.2.1
    have hfilt : (A.filter fun x : W ↦ profileOf G K a x = π) =
        A_pos.filter fun x : W ↦ ∀ q ∈ negSet π, x ∉ P_set q := by
      ext x; simp only [A, A_pos, P_set, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_posSet_negSet_iff G a π x]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [(mem_posSet_negSet_iff G a π x).mpr h, hev], h⟩⟩
    rw [hfilt, show ((A_pos.filter fun x : W ↦ ∀ q ∈ negSet π, x ∉ P_set q).card : ℤ) =
        ∑ S ∈ (negSet π).powerset, (-1 : ℤ) ^ S.card *
          ((A_pos.filter fun x : W ↦ ∀ q ∈ S, x ∈ P_set q).card : ℤ) from by
      convert finset_inclusion_exclusion_int A_pos (negSet π) P_set]
    dsimp only [profilePoly]; rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; congr 1
    have hfilt_S : (A_pos.filter fun x : W ↦ ∀ q ∈ S, x ∈ P_set q) =
        Finset.univ.filter fun x : W ↦ ∀ p ∈ posSet π ∪ S, G.edist x (a p.1) = p.2.1 := by
      ext x
      simp only [A_pos, P_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p),
        fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun q hq ↦ h q (Or.inr hq)⟩⟩
    rw [show (A_pos.filter fun x : W ↦ ∀ q ∈ S, x ∈ P_set q) =
        Finset.univ.filter fun x : W ↦ ∀ p ∈ posSet π ∪ S, G.edist x (a p.1) = p.2.1 from by
      convert hfilt_S]
    exact card_posConjPoly_eq_eval G hreg hd2 hg a hdiag (posSet π ∪ S)
  · have hfalse : evalQF δ π ψ₀ = false := Bool.eq_false_iff.mpr hev
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev, map_zero]
    have hempty : (A.filter fun x : W ↦ profileOf G K a x = π) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hxA hpx
      have h1 := (Finset.mem_filter.mp hxA).2; rw [hpx, hfalse] at h1
      exact Bool.false_ne_true h1
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private noncomputable def hasVertex (m : ℕ) : distLang.Formula (Fin m) :=
  Formula.iExs (Fin 1) (⊤ : distLang.Formula (Fin m ⊕ Fin 1))

private lemma realize_hasVertex {W : Type*} (G : SimpleGraph W) {m : ℕ} (a : Fin m → W) :
    @Formula.Realize distLang W (distStructure G) (Fin m) (hasVertex m) a ↔ Nonempty W := by
  let _ : distLang.Structure W := distStructure G
  simp only [hasVertex, Formula.realize_iExs, Formula.realize_top]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f 0⟩, fun ⟨w⟩ ↦ ⟨fun _ ↦ w, trivial⟩⟩

/-- **Uniform finite-graph counting partition (`distLang`)**: for every `1`-variable
`distLang`-formula `φ`, there exist finitely many pairwise distinct polynomials
`p : Fin r → MvPolynomial (Fin 2) ℤ`, parameter formulas `ψ : Fin r → distLang.Formula (Fin m)`,
and regularity/girth thresholds `D₀, G₀` such that in every finite `d`-regular graph with
`D₀ ≤ d` and `(G₀ : ℕ∞) ≤ G.egirth`, `{ψ i}` partitions `Fin m → W` and determines
`fiberCard φ a = p_i(|W|, d)`. -/
theorem exists_uniform_counting_partition_distLang {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → distLang.Formula (Fin m))
      (D₀ G₀ : ℕ),
      Function.Injective p ∧
      ∀ (W : Type*) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d → D₀ ≤ d → (G₀ : ℕ∞) ≤ G.egirth →
        (∀ a : Fin m → W, ∃! i : Fin r,
          @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → W) (i : Fin r),
          @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a →
          (@fiberCard distLang W (distStructure G) 1 m φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (p i)) := by
  classical
  obtain ⟨ψ₀, D_qe, G_qe, hψ₀, hiff_qe⟩ := compactness_qf_equiv_of_T_infty_dist φ
  let K := maxQFDist ψ₀; let D₀ := max D_qe (max 2 (m + 1)); let G₀ := max G_qe (8 * K + 2)
  let ι := Option (Fin m → Fin m → Option (Fin (4 * K + 1)))
  let g : ι → distLang.Formula (Fin m) := fun o ↦ match o with
    | none => ∼(hasVertex m) | some δ => hasVertex m ⊓ diagFormula' δ
  let q : ι → MvPolynomial (Fin 2) ℤ := fun o ↦ match o with | none => 0 | some δ => diagPoly ψ₀ δ
  let P : Finset (MvPolynomial (Fin 2) ℤ) := Finset.univ.image q
  let r := P.card; let p : Fin r → MvPolynomial (Fin 2) ℤ := fun i ↦ ((P.equivFin).symm i).1
  let ψ : Fin r → distLang.Formula (Fin m) := fun i ↦
    Formula.iSup (fun j : {j : ι // q j = p i} ↦ g j.1)
  refine ⟨r, p, ψ, D₀, G₀, Subtype.coe_injective.comp (P.equivFin).symm.injective,
    fun W _ G _ d hreg hd hg ↦ ?_⟩
  let _ : distLang.Structure W := distStructure G
  have hpart_ι (a : Fin m → W) : ∃! j : ι, (g j).Realize a := by
    by_cases hne : Nonempty W
    · refine ⟨some (diagramOf G (4 * K) a), Formula.realize_inf.mpr
        ⟨(realize_hasVertex G a).mpr hne, (realize_diagFormula' G _ a).mpr rfl⟩, ?_⟩
      rintro (_ | δ) hj
      · exact absurd ((realize_hasVertex G a).mpr hne) (Formula.realize_not.mp hj)
      · exact congrArg some ((realize_diagFormula' G δ a).mp (Formula.realize_inf.mp hj).2).symm
    · refine ⟨none, Formula.realize_not.mpr fun h ↦ hne ((realize_hasVertex G a).mp h), ?_⟩
      rintro (_ | δ) hj; · rfl
      · exact absurd ((realize_hasVertex G a).mp (Formula.realize_inf.mp hj).1) hne
  have hcard_ι (a : Fin m → W) (j : ι) (hj : (g j).Realize a) :
      (fiberCard (M := W) φ a : ℤ) =
        MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q j) := by
    rcases j with _ | δ
    · have hEmpty : IsEmpty W :=
        not_nonempty_iff.mp fun hne ↦ (Formula.realize_not.mp hj) ((realize_hasVertex G a).mpr hne)
      have _ : IsEmpty {x : Fin 1 → W | φ.Realize (Sum.elim x a)} :=
        ⟨fun x ↦ hEmpty.false (x.1 0)⟩
      rw [fiberCard_def, Nat.card_of_isEmpty]; simp [q]
    · have hj' := Formula.realize_inf.mp hj
      have _ : Nonempty W := (realize_hasVertex G a).mp hj'.1
      have hdiag : diagramOf G (4 * K) a = δ := (realize_diagFormula' G δ a).mp hj'.2
      have hcongr : fiberCard (M := W) φ a = fiberCard (M := W) ψ₀ a :=
        fiberCard_congr fun x ↦ hiff_qe W G hreg (le_trans (le_max_left _ _) hd)
          (le_trans (Nat.cast_le.mpr (le_max_left _ _)) hg) (Sum.elim x a)
      rw [hcongr]; exact card_diagPoly_eq_eval G hreg (le_trans (le_max_right _ _) hd)
        (le_trans (by exact_mod_cast le_max_right G_qe (8 * K + 2)) hg) a ψ₀ hψ₀ le_rfl hdiag
  refine ⟨fun a ↦ ?_, fun a i hi ↦ ?_⟩
  · obtain ⟨j₀, hj₀, hj₀_uniq⟩ := hpart_ι a
    let i₀ : Fin r := P.equivFin ⟨q j₀, Finset.mem_image_of_mem q (Finset.mem_univ j₀)⟩
    have hpi₀ : p i₀ = q j₀ := congrArg Subtype.val (P.equivFin.symm_apply_apply _)
    refine ⟨i₀, Formula.realize_iSup.mpr ⟨⟨j₀, hpi₀.symm⟩, hj₀⟩, fun i hi ↦ ?_⟩
    obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hi
    exact (Subtype.coe_injective.comp (P.equivFin).symm.injective)
      (by change p i = p i₀; rw [← hqj, hj₀_uniq j hj, hpi₀])
  · obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hi; exact hqj ▸ hcard_ι a j hj

/-- **Uniform finite-graph counting partition (`Language.graph`)**: for every `1`-variable
`Language.graph`-formula `φ`, there exist finitely many pairwise distinct polynomials
`p : Fin r → MvPolynomial (Fin 2) ℤ`, parameter formulas `ψ : Fin r → Language.graph.Formula
(Fin m)`, and regularity/girth thresholds `D₀, G₀` partitioning `Fin m → W` and determining
`fiberCard φ a = p_i(|W|, d)` on all sufficiently regular, sufficiently high-girth finite
graphs. -/
theorem exists_uniform_counting_partition_graph {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)) (D₀ G₀ : ℕ),
      Function.Injective p ∧
      ∀ (W : Type*) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d → D₀ ≤ d → (G₀ : ℕ∞) ≤ G.egirth →
        (∀ a : Fin m → W, ∃! i : Fin r,
          @Formula.Realize _ W G.structure (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → W) (i : Fin r),
          @Formula.Realize _ W G.structure (Fin m) (ψ i) a →
          (@fiberCard Language.graph W G.structure 1 m φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (p i)) := by
  obtain ⟨r, p, ψ_d, D₀, G₀, hinj, h⟩ :=
    exists_uniform_counting_partition_distLang (graphToDistLHom.onFormula φ)
  let ψ : Fin r → Language.graph.Formula (Fin m) := fun i ↦ distToGraphFormula (ψ_d i)
  refine ⟨r, p, ψ, D₀, G₀, hinj, fun W _ G _ d hreg hd hg ↦ ?_⟩
  obtain ⟨hpart, hcard⟩ := h W G hreg hd hg
  let _ : Language.graph.Structure W := G.structure; let _ : distLang.Structure W := distStructure G
  have hcongr (a : Fin m → W) : fiberCard (M := W) φ a =
      @fiberCard distLang W (distStructure G) 1 m (graphToDistLHom.onFormula φ) a :=
    Nat.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦
      (realize_onFormula_graphToDistLHom G φ (Sum.elim x a)).symm)
  refine ⟨fun a ↦ ?_, fun a i hi ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hi₀_u⟩ := hpart a
    exact ⟨i₀, (realize_distToGraphFormula G (ψ_d i₀) a).mpr hi₀, fun i hi ↦
      hi₀_u i ((realize_distToGraphFormula G (ψ_d i) a).mp hi)⟩
  · rw [hcongr a]; exact hcard a i ((realize_distToGraphFormula G (ψ_d i) a).mp hi)

end UniformCounting
end Papers.arxiv_2309_00991
