module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2307_03432.Defs

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Boundary-Law to Gibbs-Measure Correspondence on Cayley Trees

Establishes existence, uniqueness up to positive finite scalar, normalized uniqueness, and
non-normalisability (infinite total mass) of Gibbs measures `Measure (V → ℤ)` associated with
positive boundary laws of the countable-state $\mathrm{wand}$ Hard-Core model on Cayley trees,
under standard Lean axioms.

## Main declarations

* `exists_isGibbsMeasureOfBoundaryLaw`: every boundary law `IsBoundaryLaw T x₀ lam z` with
  positive activities on a Cayley tree induces a measure `μ : Measure (V → ℤ)` satisfying
  `IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ` and matching `finiteVolumeWeight` on `{x₀}`.
* `isGibbsMeasureOfBoundaryLaw_unique_up_to_scalar`,
  `existsUnique_isGibbsMeasureOfBoundaryLaw`: any two Gibbs measures for the same boundary law
  differ by a positive finite scalar `r : ℝ≥0∞`, giving a unique measure normalized by
  `μ (cylinder {x₀} {fun _ ↦ 0}) = ENNReal.ofReal (lam 0)`.
* `IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_not_summable_rootWeight`,
  `IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_ti_periodic`,
  `IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_twoPeriodicTree_periodic`: divergence of
  the root single-site partition sum forces `μ Set.univ = ⊤`, which holds for every $q$-periodic
  translation-invariant or $2$-periodic tree boundary law.
* `IsTIBoundaryLaw.exists_isGibbsMeasure`, `IsTwoPeriodicTreeBoundaryLaw.exists_isGibbsMeasure`:
  direct existence and infinite-mass bridges for translation-invariant and $2$-periodic tree
  boundary laws.

## Source correspondence

* Abstract and Section 1 (`RKhM-jezl-eng.tex`, Eq. `\label{e2}`): correspondence between
  boundary laws and (non-probability) Gibbs measures on $\Im^k$.
* Section 2 (`RKhM-jezl-eng.tex`, Definition 2, Remark 2): $q$-periodic translation-invariant
  boundary laws define non-normalisable Gibbs measures (`μ Set.univ = ⊤`).
* Section 3 (`RKhM-jezl-eng.tex`, Eq. `\label{e18}`, Definition 3): $q$-periodic $2$-periodic
  tree boundary laws define non-normalisable Gibbs measures (`μ Set.univ = ⊤`).
-/

public section

namespace Papers.arxiv_2307_03432

open SimpleGraph Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Rooted Subtree Geometry on Locally Finite Trees -/

private lemma connected_singleton {V : Type*} (T : SimpleGraph V) (x₀ : V) :
    (T.induce (({x₀} : Finset V) : Set V)).Connected := by
  have : Nonempty (({x₀} : Finset V) : Set V) := ⟨⟨x₀, Finset.mem_coe.mpr (by simp)⟩⟩
  refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  have hu' : u = x₀ := by simpa using hu
  have hv' : v = x₀ := by simpa using hv
  have huv : (⟨u, hu⟩ : (({x₀} : Finset V) : Set V)) = ⟨v, hv⟩ :=
    Subtype.ext (hu'.trans hv'.symm)
  rw [huv]

private lemma prod_coe_singleton {V M : Type*} [CommMonoid M] (x₀ : V)
    (g : ↥({x₀} : Finset V) → M) :
    (∏ x : ↥({x₀} : Finset V), g x) = g ⟨x₀, Finset.mem_singleton_self x₀⟩ := by
  classical
  have huniv :
      (Finset.univ : Finset ↥({x₀} : Finset V)) = {⟨x₀, Finset.mem_singleton_self x₀⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp hv
  rw [huniv, Finset.prod_singleton]

private noncomputable def uniqueTreePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (x₀ v : V) : T.Walk x₀ v :=
  Classical.choose (hT.connected.exists_path_of_dist x₀ v)

private lemma uniqueTreePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (x₀ v : V) : (uniqueTreePath hT x₀ v).IsPath :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist x₀ v)).1

private lemma uniqueTreePath_length {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (x₀ v : V) : (uniqueTreePath hT x₀ v).length = T.dist x₀ v :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist x₀ v)).2

private lemma walk_eq_uniqueTreePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ v : V} (p : T.Walk x₀ v) (hp : p.IsPath) :
    p = uniqueTreePath hT x₀ v :=
  congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path x₀ v).elim ⟨p, hp⟩ ⟨_, uniqueTreePath_isPath hT x₀ v⟩)

private lemma walk_reachable_induce {V : Type*} {T : SimpleGraph V} {Λ : Set V}
    {u v : V} (p : T.Walk u v) (hp : ∀ x ∈ p.support, x ∈ Λ) (hu : u ∈ Λ) (hv : v ∈ Λ) :
    (T.induce Λ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj q ih =>
    have hb : b ∈ Λ := hp b (List.mem_cons_of_mem a (Walk.start_mem_support q))
    have hadj' : (T.induce Λ).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hadj
    exact hadj'.reachable.trans (ih (fun x hx ↦ hp x (List.mem_cons_of_mem a hx)) hb hv)

private lemma induce_connected_iff_path_subset {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ : V} {Λ : Finset V} (hx₀ : x₀ ∈ Λ) :
    (T.induce (Λ : Set V)).Connected ↔
      ∀ y ∈ Λ, ∀ v ∈ (uniqueTreePath hT x₀ y).support, v ∈ Λ := by
  constructor
  · intro hconn y hy v hv
    obtain ⟨p, hp⟩ := (hconn ⟨x₀, hx₀⟩ ⟨y, hy⟩).exists_isPath
    let f : T.induce (Λ : Set V) →g T := (Embedding.induce (Λ : Set V)).toHom
    have hpT : (p.map f).IsPath := hp.map (f := f) Subtype.val_injective
    have heq : (p.map f : T.Walk x₀ y) = uniqueTreePath hT x₀ y :=
      walk_eq_uniqueTreePath hT (p.map f) hpT
    rw [← heq] at hv
    have hv' : v ∈ (p.map f).support := hv
    rw [Walk.support_map] at hv'
    rcases List.mem_map.mp hv' with ⟨w, _, rfl⟩
    exact w.2
  · intro hsub
    have : Nonempty (Λ : Set V) := ⟨⟨x₀, hx₀⟩⟩
    refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    have hu0 : (T.induce (Λ : Set V)).Reachable ⟨x₀, hx₀⟩ ⟨u, hu⟩ :=
      walk_reachable_induce (uniqueTreePath hT x₀ u) (hsub u hu) hx₀ hu
    have hv0 : (T.induce (Λ : Set V)).Reachable ⟨x₀, hx₀⟩ ⟨v, hv⟩ :=
      walk_reachable_induce (uniqueTreePath hT x₀ v) (hsub v hv) hx₀ hv
    exact hu0.symm.trans hv0

private noncomputable def treeHull {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (x₀ : V) (J : Finset V) : Finset V :=
  insert x₀ (J.biUnion fun y ↦ (uniqueTreePath hT x₀ y).support.toFinset)

private lemma mem_treeHull_root {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (x₀ : V) (J : Finset V) :
    x₀ ∈ treeHull hT x₀ J :=
  Finset.mem_insert_self x₀ _

private lemma subset_treeHull {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (x₀ : V) (J : Finset V) :
    J ⊆ treeHull hT x₀ J := by
  intro y hy
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩)
  exact List.mem_toFinset.mpr (Walk.end_mem_support _)

private lemma connected_treeHull {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (x₀ : V) (J : Finset V) :
    (T.induce (treeHull hT x₀ J : Set V)).Connected := by
  rw [induce_connected_iff_path_subset hT (mem_treeHull_root hT x₀ J)]
  intro y hy v hv
  rcases Finset.mem_insert.mp hy with hy0 | hy'
  · subst y
    have hnil : uniqueTreePath hT x₀ x₀ = Walk.nil :=
      (walk_eq_uniqueTreePath hT Walk.nil Walk.IsPath.nil).symm
    rw [hnil, Walk.support_nil, List.mem_singleton] at hv
    subst v
    exact mem_treeHull_root hT x₀ J
  · rcases Finset.mem_biUnion.mp hy' with ⟨z, hz, hyz⟩
    have hy_supp : y ∈ (uniqueTreePath hT x₀ z).support := List.mem_toFinset.mp hyz
    let p_take := (uniqueTreePath hT x₀ z).takeUntil y hy_supp
    have hp_take : p_take.IsPath := (uniqueTreePath_isPath hT x₀ z).takeUntil hy_supp
    have heq : p_take = uniqueTreePath hT x₀ y := walk_eq_uniqueTreePath hT p_take hp_take
    rw [← heq] at hv
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z, hz, List.mem_toFinset.mpr ?_⟩)
    exact Walk.support_takeUntil_subset_support _ hy_supp hv

private lemma connected_union_of_rooted {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {x₀ : V} {Λ₁ Λ₂ : Finset V}
    (h1 : x₀ ∈ Λ₁) (hc1 : (T.induce (Λ₁ : Set V)).Connected)
    (h2 : x₀ ∈ Λ₂) (hc2 : (T.induce (Λ₂ : Set V)).Connected) :
    (T.induce ((Λ₁ ∪ Λ₂ : Finset V) : Set V)).Connected := by
  rw [induce_connected_iff_path_subset hT (Finset.mem_union_left Λ₂ h1)]
  rw [induce_connected_iff_path_subset hT h1] at hc1
  rw [induce_connected_iff_path_subset hT h2] at hc2
  intro y hy v hv
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · exact Finset.mem_union_left Λ₂ (hc1 y hy1 v hv)
  · exact Finset.mem_union_right Λ₁ (hc2 y hy2 v hv)

private lemma unique_parent_of_adj_dist_lt {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ w u v : V} (hu_adj : T.Adj u w) (hu_lt : T.dist x₀ u < T.dist x₀ w)
    (hv_adj : T.Adj v w) (hv_lt : T.dist x₀ v < T.dist x₀ w) :
    u = v := by
  classical
  have hw_not_u : w ∉ (uniqueTreePath hT x₀ u).support := by
    intro hw
    have h1 : T.dist x₀ w ≤ ((uniqueTreePath hT x₀ u).takeUntil w hw).length := dist_le _
    have h2 :
        ((uniqueTreePath hT x₀ u).takeUntil w hw).length ≤ (uniqueTreePath hT x₀ u).length :=
      Walk.length_takeUntil_le_length _ hw
    have h3 := uniqueTreePath_length hT x₀ u
    omega
  have hw_not_v : w ∉ (uniqueTreePath hT x₀ v).support := by
    intro hw
    have h1 : T.dist x₀ w ≤ ((uniqueTreePath hT x₀ v).takeUntil w hw).length := dist_le _
    have h2 :
        ((uniqueTreePath hT x₀ v).takeUntil w hw).length ≤ (uniqueTreePath hT x₀ v).length :=
      Walk.length_takeUntil_le_length _ hw
    have h3 := uniqueTreePath_length hT x₀ v
    omega
  have hp_u := (uniqueTreePath_isPath hT x₀ u).concat hw_not_u hu_adj
  have hp_v := (uniqueTreePath_isPath hT x₀ v).concat hw_not_v hv_adj
  have heq : (uniqueTreePath hT x₀ u).concat hu_adj = (uniqueTreePath hT x₀ v).concat hv_adj :=
    (walk_eq_uniqueTreePath hT _ hp_u).trans (walk_eq_uniqueTreePath hT _ hp_v).symm
  have hpen := congrArg Walk.penultimate heq
  simpa [Walk.penultimate_concat] using hpen

private lemma exists_peel_leaf {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ : V} {Λ₁ Λ₂ : Finset V}
    (hx₀ : x₀ ∈ Λ₁) (hc1 : (T.induce (Λ₁ : Set V)).Connected)
    (hc2 : (T.induce (Λ₂ : Set V)).Connected)
    (hsub : Λ₁ ⊆ Λ₂) (hne : (Λ₂ \ Λ₁).Nonempty) :
    ∃ w ∈ Λ₂ \ Λ₁, ∃ u ∈ Λ₂.erase w,
      w ≠ x₀ ∧
      T.Adj u w ∧
      T.dist x₀ u < T.dist x₀ w ∧
      (∀ v ∈ Λ₂.erase w, T.Adj v w → v = u) ∧
      (∀ y, T.Adj w y → T.dist x₀ w < T.dist x₀ y → y ∉ Λ₂) ∧
      Λ₁ ⊆ Λ₂.erase w ∧
      (T.induce ((Λ₂.erase w : Finset V) : Set V)).Connected := by
  obtain ⟨w, hw_sdiff, hw_max⟩ := Finset.exists_max_image (Λ₂ \ Λ₁) (T.dist x₀) hne
  have hw_mem : w ∈ Λ₂ := (Finset.mem_sdiff.mp hw_sdiff).1
  have hw_not_1 : w ∉ Λ₁ := (Finset.mem_sdiff.mp hw_sdiff).2
  have hw_ne : w ≠ x₀ := fun h ↦ hw_not_1 (h ▸ hx₀)
  rw [induce_connected_iff_path_subset hT hx₀] at hc1
  rw [induce_connected_iff_path_subset hT (hsub hx₀)] at hc2
  let p := uniqueTreePath hT x₀ w
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_of_ne hw_ne.symm
  let u := p.penultimate
  have hu_adj : T.Adj u w := p.adj_penultimate hp_not_nil
  have hu_supp : u ∈ p.support := Walk.getVert_mem_support p (p.length - 1)
  have hu_mem : u ∈ Λ₂ := hc2 w hw_mem u hu_supp
  have hu_ne_w : u ≠ w := hu_adj.ne
  have hu_erase : u ∈ Λ₂.erase w := Finset.mem_erase.mpr ⟨hu_ne_w, hu_mem⟩
  have hu_lt : T.dist x₀ u < T.dist x₀ w := by
    have hpar := (tree_adj_dist_parity hT x₀ hu_adj).1
    have h1 : T.dist x₀ u ≤ (p.takeUntil u hu_supp).length := dist_le _
    have h2 : (p.takeUntil u hu_supp).length ≤ p.length :=
      Walk.length_takeUntil_le_length p hu_supp
    have h3 : p.length = T.dist x₀ w := uniqueTreePath_length hT x₀ w
    omega
  have hno_succ : ∀ y, T.Adj w y → T.dist x₀ w < T.dist x₀ y → y ∉ Λ₂ := by
    intro y hadj_wy hlt_wy hy_mem
    have hw_not_p : y ∉ p.support := by
      intro hy_supp
      have h1 : T.dist x₀ y ≤ (p.takeUntil y hy_supp).length := dist_le _
      have h2 : (p.takeUntil y hy_supp).length ≤ p.length :=
        Walk.length_takeUntil_le_length p hy_supp
      have h3 : p.length = T.dist x₀ w := uniqueTreePath_length hT x₀ w
      omega
    have hp_cat : (p.concat hadj_wy).IsPath :=
      (uniqueTreePath_isPath hT x₀ w).concat hw_not_p hadj_wy
    have heq_cat : p.concat hadj_wy = uniqueTreePath hT x₀ y :=
      walk_eq_uniqueTreePath hT _ hp_cat
    have hw_in_y : w ∈ (uniqueTreePath hT x₀ y).support := by
      rw [← heq_cat, Walk.support_concat]
      simp [Walk.end_mem_support p]
    have hy_not_1 : y ∉ Λ₁ := fun hy1 ↦ hw_not_1 (hc1 y hy1 w hw_in_y)
    have hy_sdiff : y ∈ Λ₂ \ Λ₁ := Finset.mem_sdiff.mpr ⟨hy_mem, hy_not_1⟩
    have hle := hw_max y hy_sdiff
    omega
  have huniq_nbr : ∀ v ∈ Λ₂.erase w, T.Adj v w → v = u := by
    intro v hv hadj_vw
    have hv_mem : v ∈ Λ₂ := Finset.mem_of_mem_erase hv
    rcases (tree_adj_dist_parity hT x₀ hadj_vw).1 with hstep1 | hstep2
    · exact unique_parent_of_adj_dist_lt hT hadj_vw (by omega) hu_adj hu_lt
    · exact absurd hv_mem (hno_succ v hadj_vw.symm (by omega))
  have hsub_erase : Λ₁ ⊆ Λ₂.erase w := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun hvw ↦ hw_not_1 (hvw ▸ hv), hsub hv⟩
  have hc_erase : (T.induce ((Λ₂.erase w : Finset V) : Set V)).Connected := by
    rw [induce_connected_iff_path_subset hT (hsub_erase hx₀)]
    intro y hy v hv
    have hy_ne_w : y ≠ w := (Finset.mem_erase.mp hy).1
    have hy_mem2 : y ∈ Λ₂ := (Finset.mem_erase.mp hy).2
    have hv_mem2 : v ∈ Λ₂ := hc2 y hy_mem2 v hv
    refine Finset.mem_erase.mpr ⟨?_, hv_mem2⟩
    intro hvw
    subst v
    let q := uniqueTreePath hT x₀ y
    have hdrop_not_nil : ¬ (q.dropUntil w hv).Nil :=
      Walk.not_nil_of_ne (Ne.symm hy_ne_w)
    have hspec : (q.takeUntil w hv).append (q.dropUntil w hv) = q := Walk.take_spec q hv
    have hnodup : q.support.Nodup := (uniqueTreePath_isPath hT x₀ y).support_nodup
    have htake_eq : q.takeUntil w hv = p :=
      walk_eq_uniqueTreePath hT _ ((uniqueTreePath_isPath hT x₀ y).takeUntil hv)
    have hu_in_take : u ∈ (q.takeUntil w hv).support := htake_eq.symm ▸ hu_supp
    rcases hdrop : q.dropUntil w hv with _ | @⟨_, z', _, hadj_wz', r'⟩
    · rw [hdrop] at hdrop_not_nil
      exact hdrop_not_nil Walk.Nil.nil
    · have hz'_supp : z' ∈ q.support := by
        refine Walk.support_dropUntil_subset_support q hv ?_
        rw [hdrop]
        exact List.mem_cons_of_mem w (Walk.start_mem_support r')
      have hz'_mem2 : z' ∈ Λ₂ := hc2 y hy_mem2 z' hz'_supp
      rcases (tree_adj_dist_parity hT x₀ hadj_wz').1 with h1 | h2
      · exact hno_succ z' hadj_wz' (by omega) hz'_mem2
      · have hz'_erase : z' ∈ Λ₂.erase w := Finset.mem_erase.mpr ⟨hadj_wz'.ne.symm, hz'_mem2⟩
        have hzu : z' = u := huniq_nbr z' hz'_erase hadj_wz'.symm
        subst z'
        rw [← hspec, hdrop, Walk.support_append, Walk.support_cons, List.tail_cons,
          List.nodup_append] at hnodup
        exact hnodup.2.2 u hu_in_take u (Walk.start_mem_support r') rfl
  exact ⟨w, hw_sdiff, u, hu_erase, hw_ne, hu_adj, hu_lt, huniq_nbr, hno_succ, hsub_erase, hc_erase⟩

/-! ### Single-Leaf Boundary-Law Reduction and Exact Subtree Scaling -/

private abbrev projSubtree {V : Type*} {I J : Finset V} (hJI : J ⊆ I) :
    (↥I → ℤ) → (↥J → ℤ) :=
  Finset.restrict₂ (π := fun _ : V ↦ ℤ) hJI

private lemma measurable_projSubtree {V : Type*} {I J : Finset V} (hJI : J ⊆ I) :
    Measurable (projSubtree hJI) :=
  Finset.measurable_restrict₂ hJI

private lemma wandBranchSum_pos {V : Type*} {z : V → ℤ → ℝ} (hz : ∀ x i, 0 < z x i)
    (y : V) (s : ℤ) : 0 < wandBranchSum z y s := by
  rw [wandBranchSum_def]
  split_ifs
  · linarith [hz y (s - 1), hz y (s + 1)]
  · linarith [hz y (s - 1), hz y s, hz y (s + 1)]

private lemma boundaryLaw_vertex_factor {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {x₀ : V} {lam : ℤ → ℝ} {z : V → ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z)
    {w : V} (hw : w ≠ x₀) (s : ℤ) :
    ENNReal.ofReal (lam s) *
      (∏ y ∈ (T.neighborFinset w).filter (fun y ↦ T.dist x₀ w < T.dist x₀ y),
        ENNReal.ofReal (wandBranchSum z y s / (z y (-1) + z y 1))) =
      ENNReal.ofReal (z w s) := by
  rw [isBoundaryLaw_def] at hz
  obtain ⟨hz_pos, _, hz_rec⟩ := hz
  let S := (T.neighborFinset w).filter (fun y ↦ T.dist x₀ w < T.dist x₀ y)
  have hS : (S : Set V) = directSuccessors T x₀ w := by
    ext y
    simp [S, mem_directSuccessors_iff]
  have hprod_nonneg : ∀ y ∈ S, 0 ≤ wandBranchSum z y s / (z y (-1) + z y 1) := fun y _ ↦
    div_nonneg (le_of_lt (wandBranchSum_pos hz_pos y s)) (by linarith [hz_pos y (-1), hz_pos y 1])
  rw [← ENNReal.ofReal_prod_of_nonneg hprod_nonneg, ← ENNReal.ofReal_mul (le_of_lt (hlam s))]
  congr 1
  rcases Int.even_or_odd s with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hs : s = 2 * i := by omega
    rw [hs]
    simpa [wandBranchSum_two_mul] using (hz_rec w hw S hS i).2.symm
  · rw [hi]
    simpa [wandBranchSum_two_mul_add_one] using (hz_rec w hw S hS i).1.symm

private lemma tsum_wandAdj_ofReal {V : Type*} {z : V → ℤ → ℝ} (hz : ∀ x i, 0 < z x i)
    (w : V) (s : ℤ) [DecidablePred (wandAdj s)] :
    (∑' t : ℤ, if wandAdj s t then ENNReal.ofReal (z w t) else 0) =
      ENNReal.ofReal (z w (-1) + z w 1) *
        ENNReal.ofReal (wandBranchSum z w s / (z w (-1) + z w 1)) := by
  have hden : 0 < z w (-1) + z w 1 := by linarith [hz w (-1), hz w 1]
  have hrhs : ENNReal.ofReal (z w (-1) + z w 1) *
      ENNReal.ofReal (wandBranchSum z w s / (z w (-1) + z w 1)) =
      ENNReal.ofReal (wandBranchSum z w s) := by
    rw [← ENNReal.ofReal_mul (le_of_lt hden), mul_div_cancel₀ _ (ne_of_gt hden)]
  rw [hrhs]
  rcases Int.even_or_odd s with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hs : s = 2 * i := by omega
    subst hs
    rw [wandBranchSum_two_mul]
    have hsum : (∑' t : ℤ, if wandAdj (2 * i) t then ENNReal.ofReal (z w t) else 0) =
        ∑ t ∈ ({2 * i - 1, 2 * i + 1} : Finset ℤ),
          (if wandAdj (2 * i) t then ENNReal.ofReal (z w t) else 0) := by
      refine tsum_eq_sum fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hnot : ¬ wandAdj (2 * i) t := by
        rw [wandAdj_two_mul]
        tauto
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hsum, Finset.sum_pair (by omega)]
    have h1 : wandAdj (2 * i) (2 * i - 1) := (wandAdj_two_mul i _).mpr (Or.inl rfl)
    have h2 : wandAdj (2 * i) (2 * i + 1) := (wandAdj_two_mul i _).mpr (Or.inr rfl)
    simp only [h1, h2, ↓reduceIte]
    rw [ENNReal.ofReal_add (le_of_lt (hz w _)) (le_of_lt (hz w _))]
  · subst hi
    rw [wandBranchSum_two_mul_add_one]
    have hsum : (∑' t : ℤ, if wandAdj (2 * i + 1) t then ENNReal.ofReal (z w t) else 0) =
        ∑ t ∈ ({2 * i, 2 * i + 1, 2 * i + 2} : Finset ℤ),
          (if wandAdj (2 * i + 1) t then ENNReal.ofReal (z w t) else 0) := by
      refine tsum_eq_sum fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hnot : ¬ wandAdj (2 * i + 1) t := by
        rw [wandAdj_two_mul_add_one]
        tauto
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hmem_ins : 2 * i ∉ ({2 * i + 1, 2 * i + 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [hsum, Finset.sum_insert hmem_ins, Finset.sum_pair (by omega)]
    have h1 : wandAdj (2 * i + 1) (2 * i) := (wandAdj_two_mul_add_one i _).mpr (Or.inl rfl)
    have h2 : wandAdj (2 * i + 1) (2 * i + 1) :=
      (wandAdj_two_mul_add_one i _).mpr (Or.inr (Or.inl rfl))
    have h3 : wandAdj (2 * i + 1) (2 * i + 2) :=
      (wandAdj_two_mul_add_one i _).mpr (Or.inr (Or.inr rfl))
    simp only [h1, h2, h3, ↓reduceIte]
    rw [← add_assoc, ← ENNReal.ofReal_add (le_of_lt (hz w _)) (le_of_lt (hz w _)),
      ← ENNReal.ofReal_add (by linarith [hz w (2 * i), hz w (2 * i + 1)]) (le_of_lt (hz w _))]

private def extLeafConfig {V : Type*} [DecidableEq V] (Λ₀ : Finset V) (w : V)
    (σ : ↥Λ₀ → ℤ) (t : ℤ) : ↥(insert w Λ₀ : Finset V) → ℤ :=
  fun x ↦ if hx : x.1 = w then t else σ ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩

private lemma restrict₂_extLeafConfig {V : Type*} [DecidableEq V] {Λ₀ : Finset V} {w : V}
    (hw : w ∉ Λ₀) (σ : ↥Λ₀ → ℤ) (t : ℤ) :
    projSubtree (Finset.subset_insert w Λ₀) (extLeafConfig Λ₀ w σ t) = σ := by
  ext ⟨v, hv⟩
  have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
  simp [projSubtree, extLeafConfig, hvw]

private lemma extLeafConfig_eq_self {V : Type*} [DecidableEq V] {Λ₀ : Finset V} {w : V}
    (τ : ↥(insert w Λ₀ : Finset V) → ℤ) :
    extLeafConfig Λ₀ w (projSubtree (Finset.subset_insert w Λ₀) τ)
      (τ ⟨w, Finset.mem_insert_self w Λ₀⟩) = τ := by
  ext ⟨v, hv⟩
  by_cases hvw : v = w
  · subst v
    simp [extLeafConfig]
  · simp [extLeafConfig, hvw, projSubtree]

private lemma tsum_finiteVolumeWeight_insert_leaf {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] {x₀ : V} {lam : ℤ → ℝ} {z : V → ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z)
    {Λ₀ : Finset V} {w u : V} (hw_not : w ∉ Λ₀) (hu_mem : u ∈ Λ₀) (hw_ne : w ≠ x₀)
    (hu_adj : T.Adj u w) (hu_lt : T.dist x₀ u < T.dist x₀ w)
    (huniq_nbr : ∀ v ∈ Λ₀, T.Adj v w → v = u)
    (hno_succ : ∀ y, T.Adj w y → T.dist x₀ w < T.dist x₀ y → y ∉ insert w Λ₀)
    (σ : ↥Λ₀ → ℤ) :
    (∑' t : ℤ, finiteVolumeWeight T x₀ lam z (insert w Λ₀) (extLeafConfig Λ₀ w σ t)) =
      ENNReal.ofReal (z w (-1) + z w 1) * finiteVolumeWeight T x₀ lam z Λ₀ σ := by
  classical
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  let Λ : Finset V := insert w Λ₀
  have hadm_iff : ∀ t : ℤ,
      (∀ x y : ↥Λ, T.Adj x.1 y.1 →
        wandAdj (extLeafConfig Λ₀ w σ t x) (extLeafConfig Λ₀ w σ t y)) ↔
        (∀ x y : ↥Λ₀, T.Adj x.1 y.1 → wandAdj (σ x) (σ y)) ∧ wandAdj (σ ⟨u, hu_mem⟩) t := by
    intro t
    constructor
    · intro hadm
      refine ⟨fun x y hxy ↦ ?_, ?_⟩
      · have hx : x.1 ≠ w := fun h ↦ hw_not (h ▸ x.2)
        have hy : y.1 ≠ w := fun h ↦ hw_not (h ▸ y.2)
        have h := hadm ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          ⟨y.1, Finset.mem_insert_of_mem y.2⟩ hxy
        simpa [extLeafConfig, hx, hy] using h
      · have hu_ne : u ≠ w := fun h ↦ hw_not (h ▸ hu_mem)
        have h := hadm ⟨u, Finset.mem_insert_of_mem hu_mem⟩
          ⟨w, Finset.mem_insert_self w Λ₀⟩ hu_adj
        simpa [extLeafConfig, hu_ne] using h
    · rintro ⟨hadm₀, hwt⟩ ⟨x, hx⟩ ⟨y, hy⟩ hxy
      by_cases hxw : x = w
      · subst x
        have hyw : y ≠ w := hxy.ne.symm
        have hy0 : y ∈ Λ₀ := Finset.mem_of_mem_insert_of_ne hy hyw
        have hyu : y = u := huniq_nbr y hy0 hxy.symm
        subst y
        simpa [extLeafConfig, hyw] using wandAdj_symm.symm _ _ hwt
      · have hx0 : x ∈ Λ₀ := Finset.mem_of_mem_insert_of_ne hx hxw
        by_cases hyw : y = w
        · subst y
          have hxu : x = u := huniq_nbr x hx0 hxy
          subst x
          simpa [extLeafConfig, hxw] using hwt
        · have hy0 : y ∈ Λ₀ := Finset.mem_of_mem_insert_of_ne hy hyw
          simpa [extLeafConfig, hxw, hyw] using hadm₀ ⟨x, hx0⟩ ⟨y, hy0⟩ hxy
  by_cases hadm₀ : ∀ x y : ↥Λ₀, T.Adj x.1 y.1 → wandAdj (σ x) (σ y)
  · let nodeFactor (M : Finset V) (v : V) (s : ℤ) : ℝ≥0∞ :=
      ENNReal.ofReal (lam s) *
        ∏ y ∈ (T.neighborFinset v).filter (fun y ↦ T.dist x₀ v < T.dist x₀ y ∧ y ∉ M),
          ENNReal.ofReal (wandBranchSum z y s / (z y (-1) + z y 1))
    have hw_factor : ∀ t : ℤ, nodeFactor Λ w t = ENNReal.ofReal (z w t) := by
      intro t
      have hfilt : (T.neighborFinset w).filter (fun y ↦ T.dist x₀ w < T.dist x₀ y ∧ y ∉ Λ) =
          (T.neighborFinset w).filter (fun y ↦ T.dist x₀ w < T.dist x₀ y) := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hno_succ y h1 h2⟩⟩
      dsimp only [nodeFactor]
      rw [hfilt]
      exact boundaryLaw_vertex_factor hlam hz hw_ne t
    have hprod_split : ∀ t : ℤ,
        (∏ x : ↥Λ, nodeFactor Λ x.1 (extLeafConfig Λ₀ w σ t x)) =
          ENNReal.ofReal (z w t) * ∏ x : ↥Λ₀, nodeFactor Λ x.1 (σ x) := by
      intro t
      let f : V → ℝ≥0∞ := fun v ↦
        if v = w then nodeFactor Λ w t
        else if hv0 : v ∈ Λ₀ then nodeFactor Λ v (σ ⟨v, hv0⟩) else 0
      have h1 : (∏ x : ↥Λ, nodeFactor Λ x.1 (extLeafConfig Λ₀ w σ t x)) = ∏ v ∈ Λ, f v := by
        rw [← Finset.prod_attach Λ f, Finset.univ_eq_attach]
        refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
        by_cases hvw : v = w
        · subst v
          simp [f, extLeafConfig]
        · have hv0 : v ∈ Λ₀ := Finset.mem_of_mem_insert_of_ne hv hvw
          simp [f, extLeafConfig, hvw, hv0]
      have h2 : (∏ v ∈ Λ₀, f v) = ∏ x : ↥Λ₀, nodeFactor Λ x.1 (σ x) := by
        rw [← Finset.prod_attach Λ₀ f, Finset.univ_eq_attach]
        refine Finset.prod_congr rfl fun ⟨v, hv0⟩ _ ↦ ?_
        have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hv0)
        simp [f, hvw, hv0]
      rw [h1, Finset.prod_insert hw_not, h2]
      simp [f, hw_factor t]
    have hprod_Λ₀ :
        ENNReal.ofReal (wandBranchSum z w (σ ⟨u, hu_mem⟩) / (z w (-1) + z w 1)) *
          (∏ x : ↥Λ₀, nodeFactor Λ x.1 (σ x)) =
          ∏ x : ↥Λ₀, nodeFactor Λ₀ x.1 (σ x) := by
      let u_sub : ↥Λ₀ := ⟨u, hu_mem⟩
      rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥Λ₀)
        (fun x : ↥Λ₀ ↦ nodeFactor Λ x.1 (σ x)) (Finset.mem_univ u_sub), ← mul_assoc]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥Λ₀)
        (fun x : ↥Λ₀ ↦ nodeFactor Λ₀ x.1 (σ x)) (Finset.mem_univ u_sub)]
      congr 1
      · dsimp only [nodeFactor, u_sub]
        have hfilt_u :
            (T.neighborFinset u).filter (fun y ↦ T.dist x₀ u < T.dist x₀ y ∧ y ∉ Λ₀) =
              insert w
                ((T.neighborFinset u).filter (fun y ↦ T.dist x₀ u < T.dist x₀ y ∧ y ∉ Λ)) := by
          ext y
          simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Λ]
          by_cases hyw : y = w
          · subst y
            simp [hu_adj, hu_lt, hw_not]
          · simp [hyw]
        have hw_not_filt :
            w ∉ (T.neighborFinset u).filter (fun y ↦ T.dist x₀ u < T.dist x₀ y ∧ y ∉ Λ) := by
          simp [Λ]
        rw [hfilt_u, Finset.prod_insert hw_not_filt]
        ring
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxu : x.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        dsimp only [nodeFactor]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Λ]
        by_cases hyw : y = w
        · subst y
          have hnot_adj : ¬ T.Adj x.1 w := fun hadj ↦ hxu (huniq_nbr x.1 x.2 hadj)
          simp [hnot_adj]
        · simp [hyw]
    have hterm : ∀ t : ℤ,
        finiteVolumeWeight T x₀ lam z (insert w Λ₀) (extLeafConfig Λ₀ w σ t) =
          (if wandAdj (σ ⟨u, hu_mem⟩) t then ENNReal.ofReal (z w t) else 0) *
            ∏ x : ↥Λ₀, nodeFactor Λ x.1 (σ x) := by
      intro t
      change finiteVolumeWeight T x₀ lam z Λ (extLeafConfig Λ₀ w σ t) = _
      rw [finiteVolumeWeight_def]
      by_cases hwt : wandAdj (σ ⟨u, hu_mem⟩) t
      · have hadm_t :
            ∀ x y : ↥Λ, T.Adj x.1 y.1 →
              wandAdj (extLeafConfig Λ₀ w σ t x) (extLeafConfig Λ₀ w σ t y) :=
          (hadm_iff t).mpr ⟨hadm₀, hwt⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hadm_t h,
          ite_eq_left_iff.mpr fun h ↦ absurd hwt h, ← hprod_split t]
        refine Finset.prod_congr rfl fun x _ ↦ congrArg _ (Finset.prod_congr ?_ fun _ _ ↦ rfl)
        ext y
        simp
      · have hnot_adm :
            ¬ ∀ x y : ↥Λ, T.Adj x.1 y.1 →
              wandAdj (extLeafConfig Λ₀ w σ t x) (extLeafConfig Λ₀ w σ t y) :=
          fun h ↦ hwt ((hadm_iff t).mp h).2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_adm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hwt, zero_mul]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, tsum_wandAdj_ofReal hz_pos w (σ ⟨u, hu_mem⟩),
      mul_assoc, hprod_Λ₀, finiteVolumeWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm₀ h]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    dsimp only [nodeFactor]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext y
    simp
  · have hzero : ∀ t : ℤ,
        finiteVolumeWeight T x₀ lam z (insert w Λ₀) (extLeafConfig Λ₀ w σ t) = 0 := by
      intro t
      have hnot_adm :
          ¬ ∀ x y : ↥Λ, T.Adj x.1 y.1 →
            wandAdj (extLeafConfig Λ₀ w σ t x) (extLeafConfig Λ₀ w σ t y) :=
        fun h ↦ hadm₀ ((hadm_iff t).mp h).1
      change finiteVolumeWeight T x₀ lam z Λ (extLeafConfig Λ₀ w σ t) = 0
      rw [finiteVolumeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_adm]
    simp_rw [hzero]
    rw [tsum_zero, finiteVolumeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hadm₀, mul_zero]

private lemma finiteVolumeGibbsMeasure_apply {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (Λ : Finset V)
    {S : Set (↥Λ → ℤ)} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    finiteVolumeGibbsMeasure T x₀ lam z Λ S =
      ∑' σ : ↥Λ → ℤ, if σ ∈ S then finiteVolumeWeight T x₀ lam z Λ σ else 0 := by
  rw [finiteVolumeGibbsMeasure_def, Measure.sum_apply _ hS]
  refine tsum_congr fun σ ↦ ?_
  by_cases hσ : σ ∈ S
  · simp [hσ, Measure.dirac_apply' _ hS]
  · simp [hσ, Measure.dirac_apply' _ hS]

private lemma map_restrict₂_insert_leaf {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] {x₀ : V} {lam : ℤ → ℝ} {z : V → ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z)
    {Λ₀ : Finset V} {w u : V} (hw_not : w ∉ Λ₀) (hu_mem : u ∈ Λ₀) (hw_ne : w ≠ x₀)
    (hu_adj : T.Adj u w) (hu_lt : T.dist x₀ u < T.dist x₀ w)
    (huniq_nbr : ∀ v ∈ Λ₀, T.Adj v w → v = u)
    (hno_succ : ∀ y, T.Adj w y → T.dist x₀ w < T.dist x₀ y → y ∉ insert w Λ₀) :
    (finiteVolumeGibbsMeasure T x₀ lam z (insert w Λ₀)).map
      (projSubtree (Finset.subset_insert w Λ₀)) =
      ENNReal.ofReal (z w (-1) + z w 1) • finiteVolumeGibbsMeasure T x₀ lam z Λ₀ := by
  classical
  ext S hS
  have hmeas : Measurable (projSubtree (Finset.subset_insert w Λ₀)) :=
    measurable_projSubtree _
  rw [Measure.map_apply hmeas hS, smul_apply, smul_eq_mul,
    finiteVolumeGibbsMeasure_apply x₀ lam z (insert w Λ₀) (hmeas hS),
    finiteVolumeGibbsMeasure_apply x₀ lam z Λ₀ hS]
  let e : ((↥Λ₀ → ℤ) × ℤ) ≃ (↥(insert w Λ₀ : Finset V) → ℤ) :=
    { toFun := fun p ↦ extLeafConfig Λ₀ w p.1 p.2
      invFun := fun τ ↦ (projSubtree (Finset.subset_insert w Λ₀) τ,
        τ ⟨w, Finset.mem_insert_self w Λ₀⟩)
      left_inv := fun ⟨σ, t⟩ ↦ by
        ext1
        · exact restrict₂_extLeafConfig hw_not σ t
        · simp [extLeafConfig]
      right_inv := extLeafConfig_eq_self }
  rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun σ ↦ ?_
  have hmem : ∀ t : ℤ,
      e (σ, t) ∈ projSubtree (Finset.subset_insert w Λ₀) ⁻¹' S ↔ σ ∈ S := by
    intro t
    simp [e, Set.mem_preimage, restrict₂_extLeafConfig hw_not]
  by_cases hσ : σ ∈ S
  · simp only [hmem, hσ, ↓reduceIte]
    exact tsum_finiteVolumeWeight_insert_leaf hlam hz hw_not hu_mem hw_ne hu_adj hu_lt
      huniq_nbr hno_succ σ
  · simp [hmem, hσ]

private lemma map_restrict₂_rootedSubtree {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z)
    {Λ₁ Λ₂ : Finset V} (hx₀ : x₀ ∈ Λ₁)
    (hc1 : (T.induce (Λ₁ : Set V)).Connected) (hc2 : (T.induce (Λ₂ : Set V)).Connected)
    (hsub : Λ₁ ⊆ Λ₂) :
    (finiteVolumeGibbsMeasure T x₀ lam z Λ₂).map (projSubtree hsub) =
      (∏ v ∈ Λ₂ \ Λ₁, ENNReal.ofReal (z v (-1) + z v 1)) •
        finiteVolumeGibbsMeasure T x₀ lam z Λ₁ := by
  suffices ∀ n : ℕ, ∀ Λ₂ : Finset V, (Λ₂ \ Λ₁).card = n →
      (T.induce (Λ₂ : Set V)).Connected → ∀ hsub : Λ₁ ⊆ Λ₂,
      (finiteVolumeGibbsMeasure T x₀ lam z Λ₂).map (projSubtree hsub) =
        (∏ v ∈ Λ₂ \ Λ₁, ENNReal.ofReal (z v (-1) + z v 1)) •
          finiteVolumeGibbsMeasure T x₀ lam z Λ₁ from
    this (Λ₂ \ Λ₁).card Λ₂ rfl hc2 hsub
  intro n
  induction n with
  | zero =>
    intro Λ₂ hcard _ hsub
    have hsdiff : Λ₂ \ Λ₁ = ∅ := Finset.card_eq_zero.mp hcard
    have heq : Λ₁ = Λ₂ := hsub.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff)
    subst heq
    rw [Finset.sdiff_self, Finset.prod_empty, one_smul]
    have hid : projSubtree (Finset.Subset.refl Λ₁) = id := by
      ext σ x
      rfl
    rw [hid, Measure.map_id]
  | succ n ih =>
    intro Λ₂ hcard hc2 hsub
    have hne : (Λ₂ \ Λ₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_sdiff, u, hu_erase, hw_ne, hu_adj, hu_lt, huniq_nbr, hno_succ,
      hsub_erase, hc_erase⟩ := exists_peel_leaf hT hx₀ hc1 hc2 hsub hne
    let Λ₀ := Λ₂.erase w
    have hw_mem2 : w ∈ Λ₂ := (Finset.mem_sdiff.mp hw_sdiff).1
    have hw_not0 : w ∉ Λ₀ := Finset.notMem_erase w Λ₂
    have hins : insert w Λ₀ = Λ₂ := Finset.insert_erase hw_mem2
    have hcard0 : (Λ₀ \ Λ₁).card = n := by
      have hsdiff_eq : Λ₀ \ Λ₁ = (Λ₂ \ Λ₁).erase w := by
        ext v
        simp [Λ₀, Finset.mem_sdiff, Finset.mem_erase, and_assoc]
      rw [hsdiff_eq, Finset.card_erase_of_mem hw_sdiff]
      omega
    have hsub0 : Λ₀ ⊆ Λ₂ := hins ▸ Finset.subset_insert w Λ₀
    have hstep :
        (finiteVolumeGibbsMeasure T x₀ lam z Λ₂).map (projSubtree hsub0) =
          ENNReal.ofReal (z w (-1) + z w 1) • finiteVolumeGibbsMeasure T x₀ lam z Λ₀ := by
      have hno_succ' : ∀ y, T.Adj w y → T.dist x₀ w < T.dist x₀ y → y ∉ insert w Λ₀ :=
        fun y hadj hlt ↦ hins ▸ hno_succ y hadj hlt
      clear ih hcard hc2 hsub hne hw_sdiff hw_mem2 hsub_erase hc_erase hcard0 hno_succ
      revert hsub0
      rw [← hins]
      intro hsub0'
      exact map_restrict₂_insert_leaf hlam hz hw_not0 hu_erase hw_ne hu_adj hu_lt
        huniq_nbr hno_succ'
    have hcomp : projSubtree hsub = (projSubtree hsub_erase) ∘ (projSubtree hsub0) := by
      ext σ x
      rfl
    rw [hcomp, ← Measure.map_map (measurable_projSubtree hsub_erase)
      (measurable_projSubtree hsub0), hstep,
      Measure.map_smul _ (measurable_projSubtree hsub_erase).aemeasurable,
      ih Λ₀ hcard0 hc_erase hsub_erase, smul_smul]
    have hsdiff_ins : Λ₂ \ Λ₁ = insert w (Λ₀ \ Λ₁) := by
      ext v
      by_cases hvw : v = w
      · subst v
        simp [hw_sdiff]
      · simp [Λ₀, hvw]
    have hw_not_sdiff0 : w ∉ Λ₀ \ Λ₁ := fun h ↦ hw_not0 (Finset.mem_sdiff.mp h).1
    rw [hsdiff_ins, Finset.prod_insert hw_not_sdiff0]

private noncomputable def subtreeScale {V : Type*} [DecidableEq V] (z : V → ℤ → ℝ) (x₀ : V)
    (Λ : Finset V) : ℝ≥0∞ :=
  ∏ v ∈ Λ.erase x₀, ENNReal.ofReal (z v (-1) + z v 1)

private lemma subtreeScale_ne_zero {V : Type*} [DecidableEq V] {z : V → ℤ → ℝ}
    (hz : ∀ x i, 0 < z x i) (x₀ : V) (Λ : Finset V) :
    subtreeScale z x₀ Λ ≠ 0 := by
  rw [subtreeScale, Finset.prod_ne_zero_iff]
  intro v _
  exact (ENNReal.ofReal_pos.mpr (by linarith [hz v (-1), hz v 1])).ne'

private lemma subtreeScale_ne_top {V : Type*} [DecidableEq V] (z : V → ℤ → ℝ)
    (x₀ : V) (Λ : Finset V) :
    subtreeScale z x₀ Λ ≠ ⊤ := by
  rw [subtreeScale]
  exact ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)

private lemma subtreeScale_singleton {V : Type*} [DecidableEq V] (z : V → ℤ → ℝ) (x₀ : V) :
    subtreeScale z x₀ {x₀} = 1 := by
  simp [subtreeScale]

private lemma subtreeScale_mul_sdiff {V : Type*} [DecidableEq V] (z : V → ℤ → ℝ)
    {x₀ : V} {Λ₁ Λ₂ : Finset V} (hx₀ : x₀ ∈ Λ₁) (hsub : Λ₁ ⊆ Λ₂) :
    (∏ v ∈ Λ₂ \ Λ₁, ENNReal.ofReal (z v (-1) + z v 1)) * subtreeScale z x₀ Λ₁ =
      subtreeScale z x₀ Λ₂ := by
  rw [subtreeScale, subtreeScale]
  have hdisj : Disjoint (Λ₂ \ Λ₁) (Λ₁.erase x₀) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      (Finset.mem_sdiff.mp hv1).2 (Finset.mem_of_mem_erase hv2)
  have hunion : (Λ₂ \ Λ₁) ∪ Λ₁.erase x₀ = Λ₂.erase x₀ := by
    ext v
    by_cases hvx : v = x₀
    · subst v
      simp [hx₀]
    · by_cases hv1 : v ∈ Λ₁
      · simp [hvx, hv1, hsub hv1]
      · simp [hvx, hv1]
  rw [← Finset.prod_union hdisj, hunion]

private noncomputable def rescaledSubtreeMeasure {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ)
    (Λ : Finset V) : Measure (↥Λ → ℤ) :=
  (subtreeScale z x₀ Λ)⁻¹ • finiteVolumeGibbsMeasure T x₀ lam z Λ

private lemma map_restrict₂_rescaledSubtreeMeasure {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z)
    {Λ₁ Λ₂ : Finset V} (hx₀ : x₀ ∈ Λ₁)
    (hc1 : (T.induce (Λ₁ : Set V)).Connected) (hc2 : (T.induce (Λ₂ : Set V)).Connected)
    (hsub : Λ₁ ⊆ Λ₂) :
    (rescaledSubtreeMeasure T x₀ lam z Λ₂).map (projSubtree hsub) =
      rescaledSubtreeMeasure T x₀ lam z Λ₁ := by
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  rw [rescaledSubtreeMeasure, rescaledSubtreeMeasure,
    Measure.map_smul _ (measurable_projSubtree hsub).aemeasurable,
    map_restrict₂_rootedSubtree hT hlam hz hx₀ hc1 hc2 hsub, smul_smul]
  congr 1
  have hp_ne0 : (∏ v ∈ Λ₂ \ Λ₁, ENNReal.ofReal (z v (-1) + z v 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v _
    exact (ENNReal.ofReal_pos.mpr (by linarith [hz_pos v (-1), hz_pos v 1])).ne'
  have hp_top : (∏ v ∈ Λ₂ \ Λ₁, ENNReal.ofReal (z v (-1) + z v 1)) ≠ ⊤ :=
    ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  rw [← subtreeScale_mul_sdiff z hx₀ hsub,
    ENNReal.mul_inv (Or.inl hp_ne0) (Or.inl hp_top),
    mul_right_comm, ENNReal.inv_mul_cancel hp_ne0 hp_top, one_mul]

/-! ### Kolmogorov Extension by Root-Spin Conditioning and Summation -/

private lemma measurableSet_discrete_pi {α : Type*} [Finite α] (S : Set (α → ℤ)) :
    MeasurableSet S := by
  have : DiscreteMeasurableSpace (α → ℤ) := inferInstance
  exact MeasurableSet.of_discrete

private noncomputable def rootSliceMeasure {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ)
    (s₀ : ℤ) (Λ : Finset V) (hx₀ : x₀ ∈ Λ) : Measure (↥Λ → ℤ) :=
  (rescaledSubtreeMeasure T x₀ lam z Λ).restrict {σ : ↥Λ → ℤ | σ ⟨x₀, hx₀⟩ = s₀}

private lemma map_restrict₂_rootSliceMeasure {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z) (s₀ : ℤ)
    {Λ₁ Λ₂ : Finset V} (hx₀1 : x₀ ∈ Λ₁)
    (hc1 : (T.induce (Λ₁ : Set V)).Connected) (hc2 : (T.induce (Λ₂ : Set V)).Connected)
    (hsub : Λ₁ ⊆ Λ₂) :
    (rootSliceMeasure T x₀ lam z s₀ Λ₂ (hsub hx₀1)).map (projSubtree hsub) =
      rootSliceMeasure T x₀ lam z s₀ Λ₁ hx₀1 := by
  ext S hS
  have hmeas : Measurable (projSubtree hsub) := measurable_projSubtree hsub
  have hA1 : MeasurableSet {σ : ↥Λ₁ → ℤ | σ ⟨x₀, hx₀1⟩ = s₀} := measurableSet_discrete_pi _
  rw [Measure.map_apply hmeas hS, rootSliceMeasure, Measure.restrict_apply (hmeas hS),
    rootSliceMeasure, Measure.restrict_apply hS]
  have hpre : projSubtree hsub ⁻¹' S ∩ {σ : ↥Λ₂ → ℤ | σ ⟨x₀, hsub hx₀1⟩ = s₀} =
      projSubtree hsub ⁻¹' (S ∩ {σ : ↥Λ₁ → ℤ | σ ⟨x₀, hx₀1⟩ = s₀}) := by
    ext σ
    simp [projSubtree, Finset.restrict₂_def]
  rw [hpre, ← Measure.map_apply hmeas (hS.inter hA1),
    map_restrict₂_rescaledSubtreeMeasure hT hlam hz hx₀1 hc1 hc2 hsub]

private lemma finiteVolumeGibbsMeasure_singleton_singleton {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (s₀ : ℤ) :
    finiteVolumeGibbsMeasure T x₀ lam z {x₀} {fun _ ↦ s₀} =
      finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) := by
  classical
  rw [finiteVolumeGibbsMeasure_apply x₀ lam z {x₀} (measurableSet_discrete_pi _),
    tsum_eq_single (fun _ : ↥({x₀} : Finset V) ↦ s₀)]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_singleton _) h
  · intro σ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_singleton_iff.mp h) hne

private lemma rootSliceMeasure_univ {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z) (s₀ : ℤ)
    {Λ : Finset V} (hx₀ : x₀ ∈ Λ) (hc : (T.induce (Λ : Set V)).Connected) :
    rootSliceMeasure T x₀ lam z s₀ Λ hx₀ Set.univ =
      finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) := by
  have hsub : ({x₀} : Finset V) ⊆ Λ := Finset.singleton_subset_iff.mpr hx₀
  have hc0 : (T.induce (({x₀} : Finset V) : Set V)).Connected := connected_singleton T x₀
  have hmap := map_restrict₂_rootSliceMeasure hT hlam hz s₀ (Finset.mem_singleton_self x₀)
    hc0 hc hsub
  have huniv : rootSliceMeasure T x₀ lam z s₀ Λ hx₀ Set.univ =
      rootSliceMeasure T x₀ lam z s₀ {x₀} (Finset.mem_singleton_self x₀) Set.univ := by
    rw [← hmap, Measure.map_apply (measurable_projSubtree hsub) MeasurableSet.univ,
      Set.preimage_univ]
  rw [huniv, rootSliceMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    rescaledSubtreeMeasure, subtreeScale_singleton, inv_one, one_smul]
  have hsing : {σ : ↥({x₀} : Finset V) → ℤ | σ ⟨x₀, Finset.mem_singleton_self x₀⟩ = s₀} =
      {fun _ ↦ s₀} := by
    ext σ
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    refine ⟨fun h ↦ funext fun ⟨v, hv⟩ ↦ ?_, fun h ↦ by rw [h]⟩
    have hv' : v = x₀ := Finset.mem_singleton.mp hv
    subst v
    exact h
  rw [hsing, finiteVolumeGibbsMeasure_singleton_singleton]

private lemma filter_neighborFinset_root_eq {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V) :
    (T.neighborFinset x₀).filter (fun y ↦ T.dist x₀ x₀ < T.dist x₀ y ∧ y ∉ ({x₀} : Finset V)) =
      T.neighborFinset x₀ := by
  ext y
  simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton, dist_self,
    and_iff_left_iff_imp]
  intro hadj
  refine ⟨?_, hadj.ne.symm⟩
  have hne0 : T.dist x₀ y ≠ 0 :=
    fun h ↦ hadj.ne ((SimpleGraph.Reachable.dist_eq_zero_iff hadj.reachable).mp h)
  omega

/-- Single-site root evaluation for `finiteVolumeWeight`. -/
theorem finiteVolumeWeight_singleton_apply {V : Type*}
    (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ)
    (σ : ↥({x₀} : Finset V) → ℤ) :
    finiteVolumeWeight T x₀ lam z {x₀} σ =
      ENNReal.ofReal (lam (σ ⟨x₀, Finset.mem_singleton_self x₀⟩)) *
        ∏ y ∈ T.neighborFinset x₀,
          ENNReal.ofReal
            (wandBranchSum z y (σ ⟨x₀, Finset.mem_singleton_self x₀⟩) / (z y (-1) + z y 1)) := by
  classical
  have hadm : ∀ x y : ↥({x₀} : Finset V), T.Adj x.1 y.1 → wandAdj (σ x) (σ y) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    have hu' : u = x₀ := Finset.mem_singleton.mp hu
    have hv' : v = x₀ := Finset.mem_singleton.mp hv
    subst u v
    exact absurd hadj (T.loopless.irrefl x₀)
  rw [finiteVolumeWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm h, prod_coe_singleton,
    filter_neighborFinset_root_eq T x₀]

private lemma finiteVolumeWeight_singleton_lt_top {V : Type*}
    (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (s₀ : ℤ) :
    finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) < ⊤ := by
  rw [finiteVolumeWeight_singleton_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)

private lemma finiteVolumeWeight_singleton_ne_zero {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V) {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i)
    {z : V → ℤ → ℝ} (hz : ∀ x i, 0 < z x i) (s₀ : ℤ) :
    finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) ≠ 0 := by
  rw [finiteVolumeWeight_singleton_apply]
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (hlam s₀)).ne' ?_
  rw [Finset.prod_ne_zero_iff]
  intro y _
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (wandBranchSum_pos hz y s₀) (by linarith [hz y (-1), hz y 1]))).ne'

private noncomputable def sliceProjectiveFamily {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (x₀ : V) (lam : ℤ → ℝ)
    (z : V → ℤ → ℝ) (s₀ : ℤ) (J : Finset V) : Measure (↥J → ℤ) :=
  (rootSliceMeasure T x₀ lam z s₀ (treeHull hT x₀ J) (mem_treeHull_root hT x₀ J)).map
    (projSubtree (subset_treeHull hT x₀ J))

private lemma sliceProjectiveFamily_eq_of_rootedSubtree {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z) (s₀ : ℤ)
    {J Λ : Finset V} (hx₀ : x₀ ∈ Λ) (hc : (T.induce (Λ : Set V)).Connected)
    (hJ : J ⊆ Λ) :
    sliceProjectiveFamily hT x₀ lam z s₀ J =
      (rootSliceMeasure T x₀ lam z s₀ Λ hx₀).map (projSubtree hJ) := by
  let H := treeHull hT x₀ J
  let U := H ∪ Λ
  have hxH : x₀ ∈ H := mem_treeHull_root hT x₀ J
  have hcH : (T.induce (H : Set V)).Connected := connected_treeHull hT x₀ J
  have hcU : (T.induce (U : Set V)).Connected := connected_union_of_rooted hT hxH hcH hx₀ hc
  have hHU : H ⊆ U := Finset.subset_union_left
  have hΛU : Λ ⊆ U := Finset.subset_union_right
  have h1 := map_restrict₂_rootSliceMeasure hT hlam hz s₀ hxH hcH hcU hHU
  have h2 := map_restrict₂_rootSliceMeasure hT hlam hz s₀ hx₀ hc hcU hΛU
  rw [sliceProjectiveFamily, ← h1, ← h2,
    Measure.map_map (measurable_projSubtree _) (measurable_projSubtree _),
    Measure.map_map (measurable_projSubtree _) (measurable_projSubtree _)]
  congr 1

private lemma isProjectiveMeasureFamily_slice {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z) (s₀ : ℤ) :
    IsProjectiveMeasureFamily (α := fun _ : V ↦ ℤ) (sliceProjectiveFamily hT x₀ lam z s₀) := by
  intro I J hJI
  change sliceProjectiveFamily hT x₀ lam z s₀ J =
    (sliceProjectiveFamily hT x₀ lam z s₀ I).map (projSubtree hJI)
  let H := treeHull hT x₀ I
  have hxH : x₀ ∈ H := mem_treeHull_root hT x₀ I
  have hcH : (T.induce (H : Set V)).Connected := connected_treeHull hT x₀ I
  have hIH : I ⊆ H := subset_treeHull hT x₀ I
  rw [sliceProjectiveFamily_eq_of_rootedSubtree hT hlam hz s₀ hxH hcH (hJI.trans hIH),
    sliceProjectiveFamily_eq_of_rootedSubtree hT hlam hz s₀ hxH hcH hIH,
    Measure.map_map (measurable_projSubtree hJI) (measurable_projSubtree hIH)]
  congr 1

private lemma isFiniteMeasure_sliceProjectiveFamily {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V} {lam : ℤ → ℝ}
    {z : V → ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hz : IsBoundaryLaw T x₀ lam z) (s₀ : ℤ)
    (J : Finset V) :
    IsFiniteMeasure (sliceProjectiveFamily hT x₀ lam z s₀ J) := by
  refine ⟨?_⟩
  rw [sliceProjectiveFamily,
    Measure.map_apply (measurable_projSubtree _) MeasurableSet.univ,
    Set.preimage_univ,
    rootSliceMeasure_univ hT hlam hz s₀ (mem_treeHull_root hT x₀ J) (connected_treeHull hT x₀ J)]
  exact finiteVolumeWeight_singleton_lt_top T x₀ lam z s₀

private theorem exists_isGibbsMeasureOfBoundaryLaw_of_isTree {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (x₀ : V)
    {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i) {z : V → ℤ → ℝ} (hz : IsBoundaryLaw T x₀ lam z) :
    ∃ μ : Measure (V → ℤ),
      IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ ∧
        ∀ s₀ : ℤ, μ (cylinder {x₀} {fun _ ↦ s₀}) =
          finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) := by
  classical
  let instFin : ∀ (s₀ : ℤ) (J : Finset V),
      IsFiniteMeasure (sliceProjectiveFamily hT x₀ lam z s₀ J) :=
    isFiniteMeasure_sliceProjectiveFamily hT hlam hz
  let μ_slice : ℤ → Measure (V → ℤ) := fun s₀ ↦
    projectiveLimitExtension (sliceProjectiveFamily hT x₀ lam z s₀)
      (isProjectiveMeasureFamily_slice hT hlam hz s₀)
  let μ : Measure (V → ℤ) := Measure.sum μ_slice
  have hcyl_eq : ∀ (Λ : Finset V) (hx₀ : x₀ ∈ Λ) (_ : (T.induce (Λ : Set V)).Connected)
      {S : Set (↥Λ → ℤ)}, MeasurableSet S →
      μ (cylinder Λ S) = rescaledSubtreeMeasure T x₀ lam z Λ S := by
    intro Λ hx₀ hc S hS
    rw [Measure.sum_apply _ (hS.cylinder)]
    have hslice_eq : ∀ s₀ : ℤ,
        μ_slice s₀ (cylinder Λ S) =
          rescaledSubtreeMeasure T x₀ lam z Λ (S ∩ {σ : ↥Λ → ℤ | σ ⟨x₀, hx₀⟩ = s₀}) := by
      intro s₀
      dsimp only [μ_slice]
      rw [projectiveLimit_cylinder _ _ Λ hS,
        sliceProjectiveFamily_eq_of_rootedSubtree hT hlam hz s₀ hx₀ hc (Finset.Subset.refl Λ)]
      have hid : projSubtree (Finset.Subset.refl Λ) = id := by
        ext σ x
        rfl
      rw [hid, Measure.map_id, rootSliceMeasure, Measure.restrict_apply hS]
    simp_rw [hslice_eq]
    have hdisj :
        Pairwise fun s₁ s₂ : ℤ ↦
          Disjoint (S ∩ {σ : ↥Λ → ℤ | σ ⟨x₀, hx₀⟩ = s₁})
            (S ∩ {σ : ↥Λ → ℤ | σ ⟨x₀, hx₀⟩ = s₂}) := by
      intro s₁ s₂ hne
      refine Set.disjoint_left.mpr fun σ h1 h2 ↦ hne ?_
      exact h1.2.symm.trans h2.2
    rw [← measure_iUnion hdisj (fun _ ↦ hS.inter (measurableSet_discrete_pi _))]
    congr 1
    ext σ
    simp
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  refine ⟨μ, ?_, ?_⟩
  · rw [isGibbsMeasureOfBoundaryLaw_def]
    refine ⟨hz, fun Λ hx₀ hc ↦ ⟨(subtreeScale z x₀ Λ)⁻¹, ?_, ?_, fun S hS ↦ ?_⟩⟩
    · exact ENNReal.inv_ne_zero.mpr (subtreeScale_ne_top z x₀ Λ)
    · exact ENNReal.inv_ne_top.mpr (subtreeScale_ne_zero hz_pos x₀ Λ)
    · rw [hcyl_eq Λ hx₀ hc hS, rescaledSubtreeMeasure, smul_apply, smul_eq_mul]
  · intro s₀
    have hc0 : (T.induce (({x₀} : Finset V) : Set V)).Connected := connected_singleton T x₀
    have hS : MeasurableSet ({fun _ : ↥({x₀} : Finset V) ↦ s₀} : Set (↥({x₀} : Finset V) → ℤ)) :=
      measurableSet_discrete_pi _
    rw [hcyl_eq {x₀} (Finset.mem_singleton_self x₀) hc0 hS, rescaledSubtreeMeasure,
      subtreeScale_singleton, inv_one, one_smul, finiteVolumeGibbsMeasure_singleton_singleton]

/-- On any Cayley tree `T` of order `k`, every normalized positive boundary law `z`
(`IsBoundaryLaw T x₀ lam z`) with positive activities `∀ i, 0 < lam i` induces a measure
`μ : Measure (V → ℤ)` satisfying `IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ` and matching
`finiteVolumeWeight` on `{x₀}`. -/
theorem exists_isGibbsMeasureOfBoundaryLaw {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i)
    {z : V → ℤ → ℝ} (hz : IsBoundaryLaw T x₀ lam z) :
    ∃ μ : Measure (V → ℤ),
      IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ ∧
        ∀ s₀ : ℤ, μ (cylinder {x₀} {fun _ ↦ s₀}) =
          finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) :=
  exists_isGibbsMeasureOfBoundaryLaw_of_isTree ((isCayleyTree_def T k).mp hT).1 x₀ hlam hz

/-! ### Uniqueness Up to Positive Finite Scalar and Normalized Uniqueness -/

private lemma finiteVolumeWeight_singleton_zero_eq {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] (x₀ : V) (lam : ℤ → ℝ)
    {z : V → ℤ → ℝ} (hz : ∀ x i, 0 < z x i) :
    finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) = ENNReal.ofReal (lam 0) := by
  rw [finiteVolumeWeight_singleton_apply]
  have hprod :
      (∏ y ∈ T.neighborFinset x₀,
        ENNReal.ofReal (wandBranchSum z y 0 / (z y (-1) + z y 1))) = 1 := by
    refine Finset.prod_eq_one fun y _ ↦ ?_
    have h0 : wandBranchSum z y 0 = z y (-1) + z y 1 := by
      simpa using wandBranchSum_two_mul z y 0
    have hden : z y (-1) + z y 1 ≠ 0 := ne_of_gt (by linarith [hz y (-1), hz y 1])
    rw [h0, div_self hden, ENNReal.ofReal_one]
  rw [hprod, mul_one]

private def natToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1)

private lemma surjective_natToInt : Function.Surjective natToInt := by
  intro z
  cases z with
  | ofNat m =>
    refine ⟨2 * m, ?_⟩
    simp [natToInt]
  | negSucc m =>
    refine ⟨2 * m + 1, ?_⟩
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [natToInt, hmod, hdiv, Int.negSucc_eq]

private theorem isGibbsMeasureOfBoundaryLaw_unique_up_to_scalar_of_isTree {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {x₀ : V}
    {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i) {z : V → ℤ → ℝ}
    {μ₁ μ₂ : Measure (V → ℤ)}
    (hμ₁ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ₁)
    (hμ₂ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ₂) :
    ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ⊤ ∧ μ₁ = r • μ₂ := by
  classical
  obtain ⟨hz, hcyl₁⟩ := (isGibbsMeasureOfBoundaryLaw_def T x₀ lam z μ₁).mp hμ₁
  obtain ⟨_, hcyl₂⟩ := (isGibbsMeasureOfBoundaryLaw_def T x₀ lam z μ₂).mp hμ₂
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  have hc0 : (T.induce (({x₀} : Finset V) : Set V)).Connected := connected_singleton T x₀
  obtain ⟨c₁₀, hc₁₀_ne0, hc₁₀_top, h₁₀⟩ := hcyl₁ {x₀} (Finset.mem_singleton_self x₀) hc0
  obtain ⟨c₂₀, hc₂₀_ne0, hc₂₀_top, h₂₀⟩ := hcyl₂ {x₀} (Finset.mem_singleton_self x₀) hc0
  let r : ℝ≥0∞ := c₁₀ * c₂₀⁻¹
  have hr_ne0 : r ≠ 0 := mul_ne_zero hc₁₀_ne0 (ENNReal.inv_ne_zero.mpr hc₂₀_top)
  have hr_top : r ≠ ⊤ :=
    ne_of_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc₁₀_top)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc₂₀_ne0)))
  have hc₁₀_eq : c₁₀ = r * c₂₀ := by
    dsimp only [r]
    rw [mul_assoc, ENNReal.inv_mul_cancel hc₂₀_ne0 hc₂₀_top, mul_one]
  refine ⟨r, hr_ne0, hr_top, ?_⟩
  have hsubtree_eq : ∀ (Λ : Finset V), x₀ ∈ Λ → (T.induce (Λ : Set V)).Connected →
      ∀ S : Set (↥Λ → ℤ), MeasurableSet S →
      μ₁ (cylinder Λ S) = (r • μ₂) (cylinder Λ S) := by
    intro Λ hx₀ hc S hS
    obtain ⟨c₁, _, _, h₁⟩ := hcyl₁ Λ hx₀ hc
    obtain ⟨c₂, _, _, h₂⟩ := hcyl₂ Λ hx₀ hc
    rw [smul_apply, smul_eq_mul, h₁ S hS, h₂ S hS, ← mul_assoc]
    suffices c₁ = r * c₂ by rw [this]
    let S0_root : Set (↥({x₀} : Finset V) → ℤ) := {fun _ ↦ 0}
    let S0_Λ : Set (↥Λ → ℤ) := {σ : ↥Λ → ℤ | σ ⟨x₀, hx₀⟩ = 0}
    have hcyl_same :
        cylinder (α := fun _ : V ↦ ℤ) ({x₀} : Finset V) S0_root =
          cylinder (α := fun _ : V ↦ ℤ) Λ S0_Λ := by
      ext ω
      simp only [cylinder, Set.mem_preimage, S0_root, S0_Λ, Set.mem_singleton_iff,
        Set.mem_ofPred, Finset.restrict_def]
      refine ⟨fun h ↦ ?_, fun h ↦ funext fun ⟨v, hv⟩ ↦ ?_⟩
      · exact congrFun h ⟨x₀, Finset.mem_singleton_self x₀⟩
      · have hv' : v = x₀ := Finset.mem_singleton.mp hv
        subst v
        exact h
    have hmeas_root : MeasurableSet S0_root := measurableSet_discrete_pi _
    have hmeas_Λ : MeasurableSet S0_Λ := measurableSet_discrete_pi _
    have hmass_Λ : finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ =
        subtreeScale z x₀ Λ * finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) := by
      have hru := rootSliceMeasure_univ hT hlam hz 0 hx₀ hc
      rw [rootSliceMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        rescaledSubtreeMeasure, smul_apply, smul_eq_mul] at hru
      have hscale0 := subtreeScale_ne_zero hz_pos x₀ Λ
      have hscaleT := subtreeScale_ne_top z x₀ Λ
      calc finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ
          = subtreeScale z x₀ Λ *
              ((subtreeScale z x₀ Λ)⁻¹ * finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hscale0 hscaleT, one_mul]
        _ = subtreeScale z x₀ Λ * finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) := by
            rw [hru]
    have hmass_root : finiteVolumeGibbsMeasure T x₀ lam z {x₀} S0_root =
        finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) :=
      finiteVolumeGibbsMeasure_singleton_singleton (T := T) x₀ lam z 0
    have hw0_ne0 := finiteVolumeWeight_singleton_ne_zero (T := T) x₀ hlam hz_pos 0
    have hw0_top := finiteVolumeWeight_singleton_lt_top T x₀ lam z 0
    have hmass_ne0 : finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ ≠ 0 := by
      rw [hmass_Λ]
      exact mul_ne_zero (subtreeScale_ne_zero hz_pos x₀ Λ) hw0_ne0
    have hmass_top : finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ ≠ ⊤ := by
      rw [hmass_Λ]
      exact ne_of_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (subtreeScale_ne_top z x₀ Λ))
        hw0_top)
    have heq1 : c₁ * finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ =
        c₁₀ * finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) := by
      rw [← h₁ S0_Λ hmeas_Λ, ← hcyl_same, h₁₀ S0_root hmeas_root, hmass_root]
    have heq2 : c₂ * finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ =
        c₂₀ * finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ 0) := by
      rw [← h₂ S0_Λ hmeas_Λ, ← hcyl_same, h₂₀ S0_root hmeas_root, hmass_root]
    have hcomb : c₁ * finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ =
        (r * c₂) * finiteVolumeGibbsMeasure T x₀ lam z Λ S0_Λ := by
      rw [heq1, hc₁₀_eq, mul_assoc, ← heq2]
      ring
    exact (ENNReal.mul_left_inj hmass_ne0 hmass_top).mp hcomb
  let B : ℕ → Set (V → ℤ) := fun n ↦
    cylinder ({x₀} : Finset V) {fun _ ↦ natToInt n}
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : V ↦ ℤ) B
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_ ?_ ?_
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, cylinder, Set.mem_preimage,
      Set.mem_singleton_iff]
    obtain ⟨n, hn⟩ := surjective_natToInt (ω x₀)
    refine ⟨n, funext fun ⟨v, hv⟩ ↦ ?_⟩
    have hv' : v = x₀ := Finset.mem_singleton.mp hv
    subst v
    simp [hn]
  · intro n
    exact cylinder_mem_measurableCylinders _ _ (measurableSet_discrete_pi _)
  · intro n
    rw [h₁₀ _ (measurableSet_discrete_pi _), finiteVolumeGibbsMeasure_singleton_singleton]
    exact ne_of_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc₁₀_top)
      (finiteVolumeWeight_singleton_lt_top T x₀ lam z (natToInt n)))
  · intro A hA
    rcases (mem_measurableCylinders A).mp hA with ⟨J, S, hS, rfl⟩
    let Λ := treeHull hT x₀ J
    have hsub : J ⊆ Λ := subset_treeHull hT x₀ J
    have hcyl_J :
        cylinder (α := fun _ : V ↦ ℤ) J S =
          cylinder (α := fun _ : V ↦ ℤ) Λ (projSubtree hsub ⁻¹' S) := by
      ext ω
      simp [cylinder, projSubtree, Finset.restrict_def, Finset.restrict₂_def]
    rw [hcyl_J]
    exact hsubtree_eq Λ (mem_treeHull_root hT x₀ J) (connected_treeHull hT x₀ J) _
      (measurable_projSubtree hsub hS)

/-- On a Cayley tree `T` of order `k`, any two measures `μ₁, μ₂ : Measure (V → ℤ)` associated with
the same boundary law `z` (`IsGibbsMeasureOfBoundaryLaw T x₀ lam z`) with positive activities
`∀ i, 0 < lam i` differ by a positive finite constant `r : ℝ≥0∞` (`r ≠ 0`, `r ≠ ⊤`, `μ₁ = r • μ₂`).
-/
theorem isGibbsMeasureOfBoundaryLaw_unique_up_to_scalar {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) {x₀ : V} {lam : ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) {z : V → ℤ → ℝ} {μ₁ μ₂ : Measure (V → ℤ)}
    (hμ₁ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ₁)
    (hμ₂ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ₂) :
    ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ⊤ ∧ μ₁ = r • μ₂ :=
  isGibbsMeasureOfBoundaryLaw_unique_up_to_scalar_of_isTree
    ((isCayleyTree_def T k).mp hT).1 hlam hμ₁ hμ₂

/-- On any Cayley tree `T` of order `k`, for every boundary law `IsBoundaryLaw T x₀ lam z` with
positive activities `∀ i, 0 < lam i`, there exists a unique measure `μ : Measure (V → ℤ)`
satisfying `IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ` and normalized at the root spin `0` by
`μ (cylinder {x₀} {fun _ ↦ 0}) = ENNReal.ofReal (lam 0)`. -/
theorem existsUnique_isGibbsMeasureOfBoundaryLaw {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {lam : ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) {z : V → ℤ → ℝ} (hz : IsBoundaryLaw T x₀ lam z) :
    ∃! μ : Measure (V → ℤ),
      IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ ∧
        μ (cylinder {x₀} {fun _ ↦ 0}) = ENNReal.ofReal (lam 0) := by
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  obtain ⟨μ, hμ, hroot⟩ := exists_isGibbsMeasureOfBoundaryLaw hT x₀ hlam hz
  have hroot0 : μ (cylinder {x₀} {fun _ ↦ 0}) = ENNReal.ofReal (lam 0) := by
    rw [hroot 0, finiteVolumeWeight_singleton_zero_eq x₀ lam hz_pos]
  refine ⟨μ, ⟨hμ, hroot0⟩, fun μ' ⟨hμ', hroot0'⟩ ↦ ?_⟩
  obtain ⟨r, _, _, hr_eq⟩ := isGibbsMeasureOfBoundaryLaw_unique_up_to_scalar hT hlam hμ' hμ
  have hval : ENNReal.ofReal (lam 0) = r * ENNReal.ofReal (lam 0) :=
    calc ENNReal.ofReal (lam 0)
        = μ' (cylinder {x₀} {fun _ ↦ 0}) := hroot0'.symm
      _ = r * ENNReal.ofReal (lam 0) := by rw [hr_eq, smul_apply, smul_eq_mul, hroot0]
  have hlam0_ne0 : ENNReal.ofReal (lam 0) ≠ 0 := (ENNReal.ofReal_pos.mpr (hlam 0)).ne'
  have hlam0_top : ENNReal.ofReal (lam 0) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr1 : r = 1 :=
    (ENNReal.mul_left_inj hlam0_ne0 hlam0_top).mp (by simpa [one_mul] using hval.symm)
  rw [hr_eq, hr1, one_smul]

/-! ### Non-Normalisability (`μ Set.univ = ⊤`) Criteria and Periodic Corollaries -/

/-- If the root single-site partition weight
`s ↦ lam s * ∏ y ∈ T.neighborFinset x₀, wandBranchSum z y s / (z y (-1) + z y 1)` is not summable
over `ℤ`, then any Gibbs measure `μ` of `(T, x₀, lam, z)` has infinite total mass
`μ Set.univ = ⊤` (non-probability Gibbs measure). -/
theorem IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_not_summable_rootWeight {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {x₀ : V} {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i)
    {z : V → ℤ → ℝ} {μ : Measure (V → ℤ)}
    (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ)
    (hnsum : ¬ Summable (fun s : ℤ ↦
      lam s * ∏ y ∈ T.neighborFinset x₀, wandBranchSum z y s / (z y (-1) + z y 1))) :
    μ Set.univ = ⊤ := by
  classical
  obtain ⟨hz, hcyl⟩ := (isGibbsMeasureOfBoundaryLaw_def T x₀ lam z μ).mp hμ
  have hz_pos : ∀ x i, 0 < z x i := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  have hc0 : (T.induce (({x₀} : Finset V) : Set V)).Connected := connected_singleton T x₀
  obtain ⟨c, hc_ne0, _, hc_eq⟩ := hcyl {x₀} (Finset.mem_singleton_self x₀) hc0
  have huniv_cyl :
      (Set.univ : Set (V → ℤ)) = cylinder (α := fun _ : V ↦ ℤ) ({x₀} : Finset V) Set.univ := by
    simp [cylinder]
  rw [huniv_cyl, hc_eq Set.univ MeasurableSet.univ,
    finiteVolumeGibbsMeasure_apply x₀ lam z {x₀} MeasurableSet.univ]
  simp only [Set.mem_univ, ↓reduceIte]
  let f : ℤ → ℝ := fun s ↦
    lam s * ∏ y ∈ T.neighborFinset x₀, wandBranchSum z y s / (z y (-1) + z y 1)
  have hf_nonneg : ∀ s : ℤ, 0 ≤ f s := fun s ↦
    mul_nonneg (le_of_lt (hlam s)) (Finset.prod_nonneg fun y _ ↦
      div_nonneg (le_of_lt (wandBranchSum_pos hz_pos y s))
        (by linarith [hz_pos y (-1), hz_pos y 1]))
  let e_sing : ℤ ≃ (↥({x₀} : Finset V) → ℤ) :=
    { toFun := fun s _ ↦ s
      invFun := fun σ ↦ σ ⟨x₀, Finset.mem_singleton_self x₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ funext fun ⟨v, hv⟩ ↦ by
        have hv' : v = x₀ := Finset.mem_singleton.mp hv
        subst v
        rfl }
  have hweight_eq : ∀ s : ℤ,
      finiteVolumeWeight T x₀ lam z {x₀} (e_sing s) = ENNReal.ofReal (f s) := by
    intro s
    have he_s : e_sing s ⟨x₀, Finset.mem_singleton_self x₀⟩ = s := rfl
    rw [finiteVolumeWeight_singleton_apply, he_s,
      ← ENNReal.ofReal_prod_of_nonneg (fun y _ ↦
        div_nonneg (le_of_lt (wandBranchSum_pos hz_pos y s))
          (by linarith [hz_pos y (-1), hz_pos y 1])),
      ← ENNReal.ofReal_mul (le_of_lt (hlam s))]
  rw [← e_sing.tsum_eq]
  simp_rw [hweight_eq]
  have htsum_top : (∑' s : ℤ, ENNReal.ofReal (f s)) = ⊤ := by
    by_contra hlt
    apply hnsum
    have hsum_toReal : Summable (fun s : ℤ ↦ (ENNReal.ofReal (f s)).toReal) :=
      ENNReal.summable_toReal hlt
    refine hsum_toReal.congr fun s ↦ ?_
    exact ENNReal.toReal_ofReal (hf_nonneg s)
  rw [htsum_top, ENNReal.mul_top hc_ne0]

private lemma periodic_shift_nat {α : Type*} {g : ℤ → α} {q : ℕ}
    (hg : ∀ i : ℤ, g (i + q) = g i) (i : ℤ) (m : ℕ) :
    g (i + (m : ℤ) * (q : ℤ)) = g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : i + ((m + 1 : ℕ) : ℤ) * (q : ℤ) = (i + (m : ℤ) * (q : ℤ)) + (q : ℤ) := by
      push_cast
      ring
    rw [heq, hg, ih]

private lemma not_summable_of_one_at_two_mul_period {f : ℤ → ℝ} {q : ℕ} (hq : 0 < q)
    (hf : ∀ m : ℕ, f (2 * (m : ℤ) * (q : ℤ)) = 1) : ¬ Summable f := by
  intro hsum
  have htend : Tendsto f cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ s : ℤ in cofinite, dist (f s) 0 < (1 / 2 : ℝ) :=
    Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)
  rw [Filter.eventually_cofinite] at hev
  have hsub : Set.range (fun m : ℕ ↦ 2 * (m : ℤ) * (q : ℤ)) ⊆
      {s : ℤ | ¬ dist (f s) 0 < 1 / 2} := by
    rintro _ ⟨m, rfl⟩
    simp [hf m]
    norm_num
  have hinf : (Set.range (fun m : ℕ ↦ 2 * (m : ℤ) * (q : ℤ))).Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have h2 : (2 : ℤ) * (m : ℤ) = 2 * (n : ℤ) := mul_right_cancel₀ hq_ne hmn
    have hm : (m : ℤ) = (n : ℤ) := by omega
    exact Nat.cast_injective hm
  exact hinf (hev.subset hsub)

/-- Every Gibbs measure `μ` associated with a $q$-periodic translation-invariant boundary law
`z` (`IsTIBoundaryLaw k lam z`, `IsSpinPeriodic q z`) has infinite total mass `μ Set.univ = ⊤`. -/
theorem IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_ti_periodic {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {x₀ : V} {k q : ℕ} {lam z : ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hti : IsTIBoundaryLaw k lam z) (hper : IsSpinPeriodic q z)
    {μ : Measure (V → ℤ)} (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun _ ↦ z) μ) :
    μ Set.univ = ⊤ := by
  refine hμ.measure_univ_eq_top_of_not_summable_rootWeight hlam ?_
  obtain ⟨hsol, hz0, _⟩ := (isTIBoundaryLaw_def k lam z).mp hti
  obtain ⟨hz_pos, hrec⟩ := (isTISolution_def k lam z).mp hsol
  obtain ⟨hq_pos, hper_z⟩ := (isSpinPeriodic_iff q z).mp hper
  refine not_summable_of_one_at_two_mul_period hq_pos fun m ↦ ?_
  let i : ℤ := (m : ℤ) * (q : ℤ)
  have hshift : ∀ a : ℤ, z (a + 2 * i) = z a := fun a ↦ by
    have heq : a + 2 * i = a + ((2 * m : ℕ) : ℤ) * (q : ℤ) := by dsimp only [i]; push_cast; ring
    rw [heq]; exact periodic_shift_nat hper_z a (2 * m)
  have hz_m1 : z (2 * i - 1) = z (-1) := by rw [show 2 * i - 1 = -1 + 2 * i by ring, hshift]
  have hz_p1 : z (2 * i + 1) = z 1 := by rw [show 2 * i + 1 = 1 + 2 * i by ring, hshift]
  have hz_0 : z (2 * i) = 1 := by rw [show 2 * i = 0 + 2 * i by ring, hshift, hz0]
  have hden : z (-1) + z 1 ≠ 0 := ne_of_gt (by linarith [hz_pos (-1), hz_pos 1])
  have hlam_eq : lam (2 * i) = 1 := by
    have heven := (hrec i).2; rw [hz_0, hz_m1, hz_p1, div_self hden, one_pow, mul_one] at heven
    exact heven.symm
  rw [show 2 * (m : ℤ) * (q : ℤ) = 2 * i by dsimp only [i]; ring, hlam_eq, one_mul]
  refine Finset.prod_eq_one fun y _ ↦ ?_
  rw [wandBranchSum_two_mul, hz_m1, hz_p1, div_self hden]

/-- Every Gibbs measure `μ` associated with a $q$-periodic $2$-periodic tree boundary law
`(z, zt)` (`IsTwoPeriodicTreeBoundaryLaw k lam z zt`, `IsPairSpinPeriodic q z zt`) on a Cayley
tree `T` has infinite total mass `μ Set.univ = ⊤`. -/
theorem IsGibbsMeasureOfBoundaryLaw.measure_univ_eq_top_of_twoPeriodicTree_periodic {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {k q : ℕ} (hT : IsCayleyTree T k) {x₀ : V}
    {lam z zt : ℤ → ℝ} (hlam : ∀ i, 0 < lam i)
    (htp : IsTwoPeriodicTreeBoundaryLaw k lam z zt) (hper : IsPairSpinPeriodic q z zt)
    {μ : Measure (V → ℤ)}
    (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) μ) :
    μ Set.univ = ⊤ := by
  refine hμ.measure_univ_eq_top_of_not_summable_rootWeight hlam ?_
  have hTree : T.IsTree := ((isCayleyTree_def T k).mp hT).1
  obtain ⟨hsol, hz0, _, _⟩ := (isTwoPeriodicTreeBoundaryLaw_def k lam z zt).mp htp
  obtain ⟨_, hzt_pos, hrec⟩ := (isTwoPeriodicTreeSolution_def k lam z zt).mp hsol
  obtain ⟨hq_pos, hper_pair⟩ := (isPairSpinPeriodic_iff q z zt).mp hper
  have hper_z : ∀ j : ℤ, z (j + q) = z j := fun j ↦ (hper_pair j).1
  have hper_zt : ∀ j : ℤ, zt (j + q) = zt j := fun j ↦ (hper_pair j).2
  refine not_summable_of_one_at_two_mul_period hq_pos fun m ↦ ?_
  let i : ℤ := (m : ℤ) * (q : ℤ)
  have hshift_z : ∀ a : ℤ, z (a + 2 * i) = z a := fun a ↦ by
    have heq : a + 2 * i = a + ((2 * m : ℕ) : ℤ) * (q : ℤ) := by dsimp only [i]; push_cast; ring
    rw [heq]; exact periodic_shift_nat hper_z a (2 * m)
  have hshift_zt : ∀ a : ℤ, zt (a + 2 * i) = zt a := fun a ↦ by
    have heq : a + 2 * i = a + ((2 * m : ℕ) : ℤ) * (q : ℤ) := by dsimp only [i]; push_cast; ring
    rw [heq]; exact periodic_shift_nat hper_zt a (2 * m)
  have hzt_m1 : zt (2 * i - 1) = zt (-1) := by rw [show 2 * i - 1 = -1 + 2 * i by ring, hshift_zt]
  have hzt_p1 : zt (2 * i + 1) = zt 1 := by rw [show 2 * i + 1 = 1 + 2 * i by ring, hshift_zt]
  have hz_0 : z (2 * i) = 1 := by rw [show 2 * i = 0 + 2 * i by ring, hshift_z, hz0]
  have hden : zt (-1) + zt 1 ≠ 0 := ne_of_gt (by linarith [hzt_pos (-1), hzt_pos 1])
  have hlam_eq : lam (2 * i) = 1 := by
    have h := (hrec i).2.2.1; rw [hz_0, hzt_m1, hzt_p1, div_self hden, one_pow, mul_one] at h
    exact h.symm
  rw [show 2 * (m : ℤ) * (q : ℤ) = 2 * i by dsimp only [i]; ring, hlam_eq, one_mul]
  refine Finset.prod_eq_one fun y hy ↦ ?_
  have hy_odd : ¬ Even (T.dist x₀ y) :=
    (tree_adj_dist_parity hTree x₀ ((T.mem_neighborFinset x₀ y).mp hy)).2.mp (by simp)
  rw [wandBranchSum_two_mul]
  simp only [hy_odd, ↓reduceIte, hzt_m1, hzt_p1, div_self hden]

/-- Every normalized translation-invariant boundary law `IsTIBoundaryLaw k lam z` with positive
activities `∀ i, 0 < lam i` on a Cayley tree `T` of order `k` induces a unique normalized Gibbs
measure `μ : Measure (V → ℤ)` (`μ (cylinder {x₀} {fun _ ↦ 0}) = 1`), which has infinite total
mass `μ Set.univ = ⊤` whenever `z` is $q$-periodic (`IsSpinPeriodic q z`). -/
theorem IsTIBoundaryLaw.exists_isGibbsMeasure {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {lam z : ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hz : IsTIBoundaryLaw k lam z) :
    ∃! μ : Measure (V → ℤ),
      IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun _ ↦ z) μ ∧
        μ (cylinder {x₀} {fun _ ↦ 0}) = 1 ∧
        (∀ q : ℕ, IsSpinPeriodic q z → μ Set.univ = ⊤) := by
  have hlam0 : lam 0 = 1 := ((isTIBoundaryLaw_def k lam z).mp hz).2.2
  obtain ⟨μ, ⟨hμ, hnorm⟩, huniq⟩ :=
    existsUnique_isGibbsMeasureOfBoundaryLaw hT x₀ hlam (hz.toBoundaryLaw hT x₀)
  rw [hlam0, ENNReal.ofReal_one] at hnorm huniq
  refine ⟨μ, ⟨hμ, hnorm, fun q hper ↦ hμ.measure_univ_eq_top_of_ti_periodic hlam hz hper⟩,
    fun μ' ⟨hμ', hnorm', _⟩ ↦ huniq μ' ⟨hμ', hnorm'⟩⟩

/-- Every normalized $2$-periodic tree boundary law `IsTwoPeriodicTreeBoundaryLaw k lam z zt`
with positive activities `∀ i, 0 < lam i` on a Cayley tree `T` of order `k` induces a unique
normalized Gibbs measure `μ : Measure (V → ℤ)` (`μ (cylinder {x₀} {fun _ ↦ 0}) = 1`), which has
infinite total mass `μ Set.univ = ⊤` whenever `(z, zt)` is $q$-periodic
(`IsPairSpinPeriodic q z zt`). -/
theorem IsTwoPeriodicTreeBoundaryLaw.exists_isGibbsMeasure {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {lam z zt : ℤ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) :
    ∃! μ : Measure (V → ℤ),
      IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) μ ∧
        μ (cylinder {x₀} {fun _ ↦ 0}) = 1 ∧
        (∀ q : ℕ, IsPairSpinPeriodic q z zt → μ Set.univ = ⊤) := by
  have hlam0 : lam 0 = 1 := ((isTwoPeriodicTreeBoundaryLaw_def k lam z zt).mp hz).2.2.2
  obtain ⟨μ, ⟨hμ, hnorm⟩, huniq⟩ :=
    existsUnique_isGibbsMeasureOfBoundaryLaw hT x₀ hlam (hz.toBoundaryLaw hT x₀)
  rw [hlam0, ENNReal.ofReal_one] at hnorm huniq
  refine ⟨μ, ⟨hμ, hnorm, fun q hper ↦
    hμ.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam hz hper⟩,
    fun μ' ⟨hμ', hnorm', _⟩ ↦ huniq μ' ⟨hμ', hnorm'⟩⟩

/-- Root single-site cylinder evaluation for a normalized Gibbs measure of a boundary law. -/
theorem IsGibbsMeasureOfBoundaryLaw.cylinder_singleton_eq_of_norm {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) {x₀ : V}
    {lam : ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hlam0 : lam 0 = 1) {z : V → ℤ → ℝ}
    {μ : Measure (V → ℤ)} (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ)
    (hnorm : μ (cylinder {x₀} {fun _ ↦ 0}) = 1) (s₀ : ℤ) :
    μ (cylinder {x₀} {fun _ ↦ s₀}) = finiteVolumeWeight T x₀ lam z {x₀} (fun _ ↦ s₀) := by
  have hz := ((isGibbsMeasureOfBoundaryLaw_def T x₀ lam z μ).mp hμ).1
  have hz_pos := ((isBoundaryLaw_def T x₀ lam z).mp hz).1
  obtain ⟨μ₀, hμ₀, hroot₀⟩ := exists_isGibbsMeasureOfBoundaryLaw hT x₀ hlam hz
  have hnorm₀ : μ₀ (cylinder {x₀} {fun _ ↦ 0}) = ENNReal.ofReal (lam 0) := by
    rw [hroot₀ 0, finiteVolumeWeight_singleton_zero_eq x₀ lam hz_pos]
  obtain ⟨_, _, huniq⟩ := existsUnique_isGibbsMeasureOfBoundaryLaw hT x₀ hlam hz
  have heq : μ = μ₀ :=
    (huniq μ ⟨hμ, by rw [hlam0, ENNReal.ofReal_one]; exact hnorm⟩).trans
      (huniq μ₀ ⟨hμ₀, hnorm₀⟩).symm
  rw [heq, hroot₀]

/-- Root single-site cylinder evaluation for a normalized Gibbs measure of a translation-invariant
boundary law `z`: at odd spin `2 * i + 1`, the root cylinder mass equals
`ENNReal.ofReal (z (2 * i + 1) * ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)))`.
-/
theorem IsGibbsMeasureOfBoundaryLaw.cylinder_singleton_odd_of_ti {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) {x₀ : V}
    {lam z : ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (hti : IsTIBoundaryLaw k lam z)
    {μ : Measure (V → ℤ)} (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun _ ↦ z) μ)
    (hnorm : μ (cylinder {x₀} {fun _ ↦ 0}) = 1) (i : ℤ) :
    μ (cylinder {x₀} {fun _ ↦ 2 * i + 1}) =
      ENNReal.ofReal
        (z (2 * i + 1) * ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1))) := by
  obtain ⟨hsol, _, hlam0⟩ := (isTIBoundaryLaw_def k lam z).mp hti
  obtain ⟨hz_pos, hrec⟩ := (isTISolution_def k lam z).mp hsol
  have hcard : (T.neighborFinset x₀).card = k + 1 := ((isCayleyTree_def T k).mp hT).2 x₀
  rw [hμ.cylinder_singleton_eq_of_norm hT hlam hlam0 hnorm, finiteVolumeWeight_singleton_apply]
  have hden_pos : 0 < z (-1) + z 1 := by linarith [hz_pos (-1), hz_pos 1]
  have hnum_pos : 0 < z (2 * i) + z (2 * i + 1) + z (2 * i + 2) := by
    linarith [hz_pos (2 * i), hz_pos (2 * i + 1), hz_pos (2 * i + 2)]
  have hprod : (∏ y ∈ T.neighborFinset x₀,
      ENNReal.ofReal
        (wandBranchSum (fun _ : V ↦ z) y (2 * i + 1) / (z (-1) + z 1))) =
      ENNReal.ofReal
        (((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ (k + 1)) := by
    simp only [wandBranchSum_two_mul_add_one, Finset.prod_const, hcard]
    rw [ENNReal.ofReal_pow (le_of_lt (div_pos hnum_pos hden_pos))]
  rw [hprod, ← ENNReal.ofReal_mul (le_of_lt (hlam _)), pow_succ, ← mul_assoc, ← (hrec i).1]

end Papers.arxiv_2307_03432
