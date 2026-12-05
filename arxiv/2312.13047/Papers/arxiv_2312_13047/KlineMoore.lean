module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.Defs

import PaperLib.Topology.Order.Nachbin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Kline--Moore Theorem Revisited (`arXiv:2312.13047`, Sections 1--2)

This module formalizes the topological and metric infrastructure from Sections 1--2 of
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`), culminating in the oriented Kline--Moore internal characterization of
compact subsets of $\mathbb{R}$.

## Main declarations (in `Papers.«arxiv-2312.13047»`)

- `connectedComponent_eq_sInter_isClopen`, `exists_isClopen_between_connectedComponent_isOpen`:
  clopen intersections and separation of connected components in compact Hausdorff spaces.
- `countable_nontrivial_components`, `countable_nontrivial_componentSpace`:
  countability of nontrivial components in compact metric spaces satisfying condition $(\star)$.
- `clopenBallFamily_antitone`, `isBaseForComponents_clopenBallFamily`,
  `isOpen_and_mem_clopenBallFamily_of_finite_components`,
  `mem_clopenBallFamily_of_infinite_components_of_diam_lt`, `sdiff_mem_clopenBallFamily`:
  properties of $\mathcal{B}_n$.
- `connectedComponent_eq_iInter_of_mem_isRefinement`,
  `isBaseForComponents_iUnion_of_isRefinement`, `exists_clopen_partition_refinement`,
  `exists_clopen_partition_subset_clopenBallFamily`, `exists_refining_clopen_partitions`,
  `exists_refining_clopenBallFamily_partitions`,
  `connectedComponent_eq_iInter_of_refining_partitions`: refining clopen covers, finite clopen
  partitions, and component intersection representations.
- `IsClopenCore.unique`: uniqueness of the clopen core of a clopen set.
- `exists_isEmbedding_real_strictMono_of_hasArcOpenComponents`,
  `exists_isEmbedding_real_of_endpoints_of_hasArcOpenComponents`,
  `exists_isEmbedding_real_of_hasArcOpenComponents`,
  `exists_homeomorph_real_subset_of_hasArcOpenComponents`: the oriented Kline--Moore embedding
  theorem into $\mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:2312.13047v1`):
  - Section 1, `\label{fac1}`: `connectedComponent_eq_sInter_isClopen`.
  - Section 1, `\label{fac2}`: `exists_isClopen_between_connectedComponent_isOpen`.
  - Section 2, lines 144--145: `countable_nontrivial_components`,
    `countable_nontrivial_componentSpace`.
  - Section 2, lines 147--163: `clopenBallFamily_antitone`,
    `clopenBallFamily_succ_subset`, `isBaseForComponents_clopenBallFamily`,
    `isOpen_and_mem_clopenBallFamily_of_finite_components`,
    `mem_clopenBallFamily_of_infinite_components_of_diam_lt`, `sdiff_mem_clopenBallFamily`.
  - Section 2, `\label{pro1}`: `connectedComponent_eq_iInter_of_mem_isRefinement`,
    `isBaseForComponents_iUnion_of_isRefinement`.
  - Section 2, `\label{lem6bis}`: `exists_clopen_partition_refinement`,
    `exists_clopen_partition_subset_clopenBallFamily`.
  - Section 2, `\label{lem3}`: `exists_refining_clopen_partitions`,
    `exists_refining_clopenBallFamily_partitions`.
  - Section 2, `\label{lem8}`: `connectedComponent_eq_iInter_of_refining_partitions`.
  - Section 2, lines 233--237: `IsClopenCore.unique`.
  - Section 2, `\label{thm:9}` and `\label{rem10}`:
    `exists_isEmbedding_real_strictMono_of_hasArcOpenComponents`,
    `exists_isEmbedding_real_of_endpoints_of_hasArcOpenComponents`,
    `exists_isEmbedding_real_of_hasArcOpenComponents`,
    `exists_homeomorph_real_subset_of_hasArcOpenComponents`.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Clopen separation and countable nontrivial components -/

section CompactHausdorffComponents

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- In a compact Hausdorff space, every connected component is the intersection of all clopen
subsets containing it. -/
theorem connectedComponent_eq_sInter_isClopen (x : X) :
    connectedComponent x = ⋂₀ {V : Set X | IsClopen V ∧ connectedComponent x ⊆ V} := by
  conv_lhs => rw [connectedComponent_eq_iInter_isClopen x]
  rw [sInter_eq_iInter]
  refine Subset.antisymm (subset_iInter fun ⟨V, hV⟩ ↦ ?_) (subset_iInter fun ⟨V, hV⟩ ↦ ?_)
  · exact iInter_subset (fun s : {s : Set X // IsClopen s ∧ x ∈ s} ↦ (s : Set X))
      ⟨V, hV.1, hV.2 mem_connectedComponent⟩
  · exact iInter_subset (fun s : {V : Set X | IsClopen V ∧ connectedComponent x ⊆ V} ↦
      (s : Set X)) ⟨V, hV.1, hV.1.connectedComponent_subset hV.2⟩

/-- In a compact Hausdorff space, any connected component contained in an open set $U$ is
contained in a clopen subset $V \subseteq U$. -/
theorem exists_isClopen_between_connectedComponent_isOpen {x : X} {U : Set X}
    (hU : IsOpen U) (hxU : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ connectedComponent x ⊆ V ∧ V ⊆ U := by
  obtain ⟨K_A, K_B, hKA, -, hdisj, -, hsubA, hsubB⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed
      (isClosed_connectedComponent (x := x)) hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hxU) fun _ hy ↦ by rw [connectedComponent_eq hy]
  exact ⟨K_A, hKA, hsubA, disjoint_compl_left_iff_subset.mp (hdisj.symm.mono_left hsubB)⟩

end CompactHausdorffComponents

section CountableNontrivialComponents

/-- In a compact metric space satisfying condition $(\star)$, there are at most countably many
nontrivial connected components. -/
theorem countable_nontrivial_components {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : HasArcOpenComponents X) :
    {S : Set X | (∃ x : X, S = connectedComponent x) ∧ S.Nontrivial}.Countable := by
  refine PairwiseDisjoint.countable_of_nonempty_interior (s := id)
    (by rintro S₁ ⟨⟨x₁, rfl⟩, -⟩ S₂ ⟨⟨x₂, rfl⟩, -⟩ hne; exact connectedComponent_disjoint hne)
    ?_
  rintro S ⟨⟨x, rfl⟩, hnt⟩
  obtain ⟨harc, hopen⟩ := hX x hnt
  obtain ⟨e⟩ := harc.nonempty_homeomorph_Ioo
  let p := e.symm ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨p.1, interior_maximal sdiff_subset hopen p.2⟩

/-- In a compact metric space satisfying condition $(\star)$, the set of nontrivial components in
`ComponentSpace X` is countable. -/
theorem countable_nontrivial_componentSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : HasArcOpenComponents X) :
    {C : ComponentSpace X | C.toSet.Nontrivial}.Countable := by
  refine PairwiseDisjoint.countable_of_nonempty_interior (s := ComponentSpace.toSet)
    (fun C₁ _ C₂ _ hne ↦ ?_) (fun C hnt ↦ ?_)
  · obtain ⟨x₁, hx₁⟩ := C₁.exists_eq_connectedComponent
    obtain ⟨x₂, hx₂⟩ := C₂.exists_eq_connectedComponent
    change Disjoint C₁.toSet C₂.toSet; rw [hx₁, hx₂]
    exact connectedComponent_disjoint fun h ↦
      hne (ComponentSpace.ext (hx₁.trans (h.trans hx₂.symm)))
  · obtain ⟨x, hx⟩ := C.exists_eq_connectedComponent
    obtain ⟨harc, hopen⟩ := hX x (hx ▸ hnt)
    obtain ⟨e⟩ := harc.nonempty_homeomorph_Ioo
    let p := e.symm ⟨1 / 2, by norm_num, by norm_num⟩
    exact ⟨p.1, hx.symm ▸ interior_maximal sdiff_subset hopen p.2⟩

end CountableNontrivialComponents

/-! ### Properties of $\mathcal{B}_n$ and component bases -/

section ClopenBallFamily

/-- Antitonicity of `clopenBallFamily X` on positive scales: for $0 < m \le n$,
$\mathcal{B}_n \subseteq \mathcal{B}_m$. -/
theorem clopenBallFamily_antitone {X : Type*} [PseudoMetricSpace X] {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    clopenBallFamily X n ⊆ clopenBallFamily X m := fun _ ⟨hV, x, hx_sub, hx_b⟩ ↦
  ⟨hV, x, hx_sub, hx_b.trans (bStar_mono _ (one_div_le_one_div_of_le
    (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)))⟩

/-- Successor inclusion $\mathcal{B}_{n + 1} \subseteq \mathcal{B}_n$ for $n > 0$. -/
theorem clopenBallFamily_succ_subset {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 0 < n) :
    clopenBallFamily X (n + 1) ⊆ clopenBallFamily X n :=
  clopenBallFamily_antitone hn n.le_succ

/-- In a compact metric space, $\mathcal{B}_n$ is a base for components for every $n > 0$. -/
theorem isBaseForComponents_clopenBallFamily {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (hn : 0 < n) : IsBaseForComponents (clopenBallFamily X n) := by
  refine ⟨fun _ hV ↦ hV.1, fun x ↦ ?_⟩
  let S := connectedComponent x
  let F := {U ∈ clopenBallFamily X n | S ⊆ U}
  refine ⟨F, fun _ hU ↦ hU.1, Subset.antisymm (subset_sInter fun _ hU ↦ hU.2) ?_⟩
  rw [connectedComponent_eq_sInter_isClopen x]
  refine subset_sInter fun V ⟨hV, hSV⟩ ↦ ?_
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨U, hU, hSU, hUV⟩ := exists_isClopen_between_connectedComponent_isOpen
    (hV.isOpen.inter (isOpen_bStar S _)) (subset_inter hSV (subset_bStar hpos))
  have hUF : U ∈ F := ⟨⟨hU, x, hSU, hUV.trans inter_subset_right⟩, hSU⟩
  exact (sInter_subset_of_mem hUF).trans (hUV.trans inter_subset_left)

/-- In a metric space, if a clopen set $V$ contains only finitely many connected components of
$X$, then each component $S \subseteq V$ is open in $X$ and belongs to $\mathcal{B}_n$. -/
theorem isOpen_and_mem_clopenBallFamily_of_finite_components {X : Type*} [MetricSpace X]
    {V : Set X} (hV : IsClopen V)
    (hfin : {C : ComponentSpace X | C.toSet ⊆ V}.Finite)
    {S : Set X} (hS : ∃ x : X, S = connectedComponent x) (hSV : S ⊆ V) (n : ℕ) :
    IsOpen S ∧ S ∈ clopenBallFamily X n := by
  obtain ⟨x, rfl⟩ := hS
  let Cs : Set (ComponentSpace X) := {C : ComponentSpace X | C.toSet ⊆ V}
  have hunion : (⋃ C ∈ Cs \ {ComponentSpace.ofPoint x}, C.toSet) = V \ connectedComponent x := by
    ext y; simp only [mem_iUnion, Set.mem_sdiff, exists_prop]
    refine ⟨fun ⟨C, ⟨hCV, hCne⟩, hyC⟩ ↦ ⟨hCV hyC, fun hyx ↦ hCne ?_⟩, fun ⟨hyV, hyx⟩ ↦ ?_⟩
    · obtain ⟨z, hz⟩ := C.exists_eq_connectedComponent
      ext w; rw [hz, ComponentSpace.toSet_ofPoint, connectedComponent_eq (hz ▸ hyC),
        connectedComponent_eq hyx]
    · refine ⟨ComponentSpace.ofPoint y, ⟨?_, fun heq ↦ hyx ?_⟩, ?_⟩
      · simpa [Cs, ComponentSpace.toSet_ofPoint] using hV.connectedComponent_subset hyV
      · have hy : y ∈ (ComponentSpace.ofPoint y).toSet := by simp [mem_connectedComponent]
        rwa [heq, ComponentSpace.toSet_ofPoint] at hy
      · simp [mem_connectedComponent]
  have hrest_closed : IsClosed (⋃ C ∈ Cs \ {ComponentSpace.ofPoint x}, C.toSet) :=
    (hfin.subset sdiff_subset).isClosed_biUnion fun C _ ↦
      let ⟨z, hz⟩ := C.exists_eq_connectedComponent; hz ▸ isClosed_connectedComponent
  have hsdiff : connectedComponent x = V \ (V \ connectedComponent x) := by
    ext y; exact ⟨fun hy ↦ ⟨hSV hy, fun h ↦ h.2 hy⟩, fun ⟨hyV, h⟩ ↦ by_contra fun hn ↦ h ⟨hyV, hn⟩⟩
  have hS_open : IsOpen (connectedComponent x) := by
    rw [hsdiff, ← hunion]; exact hV.isOpen.sdiff hrest_closed
  refine ⟨hS_open, ⟨isClosed_connectedComponent, hS_open⟩, x, Subset.rfl, ?_⟩
  rw [bStar_def, hS_open.interior_eq]; exact subset_union_left

/-- In a metric space, if a compact clopen set $V$ contains infinitely many connected components of
$X$ and has diameter strictly less than $1 / n$, then $V \in \mathcal{B}_n$. -/
theorem mem_clopenBallFamily_of_infinite_components_of_diam_lt {X : Type*} [MetricSpace X]
    {V : Set X} (hVc : IsCompact V) (hV : IsClopen V)
    (hinf : {C : ComponentSpace X | C.toSet ⊆ V}.Infinite)
    {n : ℕ} (hdiam : Metric.diam V < 1 / (n : ℝ)) :
    V ∈ clopenBallFamily X n := by
  have hnot_all_open : ∃ x ∈ V, ¬ IsOpen (connectedComponent x) := by
    by_contra hall; push Not at hall
    obtain ⟨t, htV, ht_fin, ht_cov⟩ := hVc.elim_finite_subcover_image
      (fun x hx ↦ hall x hx) fun x hx ↦ mem_iUnion₂_of_mem hx mem_connectedComponent
    refine hinf ((ht_fin.image ComponentSpace.ofPoint).subset fun C hCV ↦ ?_)
    obtain ⟨z, hz⟩ := C.exists_eq_connectedComponent
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht_cov (hCV (hz ▸ mem_connectedComponent)))
    exact ⟨w, hwt, ComponentSpace.ext (by rw [ComponentSpace.toSet_ofPoint, hz,
      connectedComponent_eq hzw])⟩
  obtain ⟨x₀, hx₀V, hnot_open⟩ := hnot_all_open
  have hS_sub : connectedComponent x₀ ⊆ V := hV.connectedComponent_subset hx₀V
  have hx_nint : ∃ x ∈ connectedComponent x₀, x ∉ interior (connectedComponent x₀) := by
    by_contra hsub; push Not at hsub
    exact hnot_open ((Subset.antisymm hsub interior_subset) ▸ isOpen_interior)
  obtain ⟨x, hxS, hx_nint⟩ := hx_nint
  refine ⟨hV, x₀, hS_sub, fun y hyV ↦
    Or.inr (Metric.mem_thickening_iff.mpr ⟨x, ⟨hxS, hx_nint⟩, ?_⟩)⟩
  exact (Metric.dist_le_diam_of_mem hVc.isBounded hyV (hS_sub hxS)).trans_lt hdiam

/-- Removing a clopen subset $W \subseteq S^c$ from $V \in \mathcal{B}_n$ containing the
component $S$ yields $S \subseteq V \setminus W \in \mathcal{B}_n$. -/
lemma sdiff_mem_clopenBallFamily {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {V W : Set X} (hV : IsClopen V) (hW : IsClopen W) {x : X}
    (hSV : connectedComponent x ⊆ V)
    (hVb : V ⊆ bStar (connectedComponent x) (1 / (n : ℝ)))
    (hWS : W ⊆ (connectedComponent x)ᶜ) :
    connectedComponent x ⊆ V \ W ∧ V \ W ∈ clopenBallFamily X n :=
  have hSVW : connectedComponent x ⊆ V \ W := fun _ hz ↦ ⟨hSV hz, fun hzW ↦ hWS hzW hz⟩
  ⟨hSVW, hV.diff hW, x, hSVW, sdiff_subset.trans hVb⟩

end ClopenBallFamily

/-! ### Refining clopen covers, finite clopen partitions, and core uniqueness -/

section RefiningCoversAndPartitions

private lemma disjoint_ball_half_dist {X : Type*} [PseudoMetricSpace X] {a b : X} :
    Disjoint (Metric.ball a (dist a b / 2)) (Metric.ball b (dist a b / 2)) := by
  rw [disjoint_left]; intro z hza hzb
  have h1 : dist a z < dist a b / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hza
  linarith [dist_triangle a z b, Metric.mem_ball.mp hzb]

private lemma arc_sdiff_interior_subset {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X}
    (hopen : IsOpen (S \ {a, b})) : S \ interior S ⊆ {a, b} := fun _ hz ↦ by
  by_contra hzab; exact hz.2 (interior_maximal sdiff_subset hopen ⟨hz.1, hzab⟩)

private lemma subset_union_balls_of_bStar_of_disjoint {X : Type*} [PseudoMetricSpace X]
    {A S : Set X} {a b : X} {r : ℝ} (hAb : A ⊆ bStar S r) (hdisj : Disjoint (interior S) A)
    (h_nint : S \ interior S ⊆ {a, b}) :
    A ⊆ Metric.ball a r ∪ Metric.ball b r := fun _ hzA ↦ by
  rcases hAb hzA with hzi | hzt
  · exact absurd hzA (disjoint_left.mp hdisj hzi)
  · obtain ⟨_, hw, hzw⟩ := Metric.mem_thickening_iff.mp hzt
    rcases h_nint hw with rfl | rfl <;> [exact Or.inl hzw; exact Or.inr hzw]

private lemma isClopen_inter_ball_of_subset_two_balls {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {c₁ c₂ : X} {r : ℝ} (hA : IsClopen A)
    (hdisj : Disjoint (Metric.ball c₁ r) (Metric.ball c₂ r))
    (hcov : A ⊆ Metric.ball c₁ r ∪ Metric.ball c₂ r) :
    IsClopen (A ∩ Metric.ball c₁ r) := by
  refine ⟨?_, hA.isOpen.inter Metric.isOpen_ball⟩
  have heq : A ∩ Metric.ball c₁ r = A \ Metric.ball c₂ r := by
    ext z; simp only [mem_inter_iff, Set.mem_sdiff, Metric.mem_ball]
    exact ⟨fun ⟨hz, h1⟩ ↦ ⟨hz, fun h2 ↦ disjoint_left.mp hdisj h1 h2⟩,
      fun ⟨hz, h2⟩ ↦ ⟨hz, (hcov hz).resolve_right h2⟩⟩
  rw [heq]; exact hA.isClosed.sdiff Metric.isOpen_ball

private lemma diam_inter_ball_lt {X : Type*} [PseudoMetricSpace X] {A : Set X} {c : X}
    {r : ℝ} (hr : 0 < r) {n : ℕ} (h2r : 2 * r < 1 / (n : ℝ)) :
    Metric.diam (A ∩ Metric.ball c r) < 1 / (n : ℝ) :=
  ((Metric.diam_mono inter_subset_right Metric.isBounded_ball).trans
    (Metric.diam_ball hr.le)).trans_lt h2r

/-- In a compact metric space, if each $\mathcal{P}_n$ ($n > 0$) refines $\mathcal{B}_n$, then any
component $S$ is the intersection of any sequence $V_n \in \mathcal{P}_n$ containing $S$. -/
theorem connectedComponent_eq_iInter_of_mem_isRefinement {X : Type*} [MetricSpace X]
    [CompactSpace X] {P : ℕ → Set (Set X)}
    (hP_ref : ∀ n, 0 < n → Topology.IsRefinement (P n) (clopenBallFamily X n))
    {x : X} {V : ℕ → Set X}
    (hV_mem : ∀ n, 0 < n → V n ∈ P n)
    (hV_sub : ∀ n, 0 < n → connectedComponent x ⊆ V n) :
    connectedComponent x = ⋂ (n : ℕ) (_ : 0 < n), V n := by
  refine Subset.antisymm (subset_iInter fun n ↦ subset_iInter fun hn ↦ hV_sub n hn) fun a ha ↦ ?_
  by_contra haS
  have hU_ex : ∃ U : Set X, IsClopen U ∧ connectedComponent x ⊆ U ∧ a ∉ U := by
    have hne : a ∉ ⋂₀ {U : Set X | IsClopen U ∧ connectedComponent x ⊆ U} := by
      rwa [← connectedComponent_eq_sInter_isClopen x]
    simpa [mem_sInter] using hne
  obtain ⟨U, hU, hSU, haU⟩ := hU_ex
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU.isClosed.isOpen_compl a haU
  obtain ⟨ε, hε, hthick⟩ :=
    isClosed_connectedComponent.isCompact.exists_thickening_subset_open hU.isOpen hSU
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (lt_min hr hε)
  have hN_pos : 0 < N + 1 := Nat.succ_pos N
  have h1N_lt_r : 1 / ((N + 1 : ℕ) : ℝ) < r := by simpa using hN_lt.trans_le (min_le_left r ε)
  have h1N_lt_eps : 1 / ((N + 1 : ℕ) : ℝ) < ε := by simpa using hN_lt.trans_le (min_le_right r ε)
  obtain ⟨W, ⟨-, y, -, hWb⟩, hVW⟩ :=
    Topology.isRefinement_iff.mp (hP_ref (N + 1) hN_pos) _ (hV_mem (N + 1) hN_pos)
  have hV_thick : V (N + 1) ⊆ Metric.thickening (1 / ((N + 1 : ℕ) : ℝ)) (connectedComponent y) :=
    hVW.trans (hWb.trans (bStar_subset_thickening (by positivity)))
  obtain ⟨b, hbS, hab⟩ := Metric.mem_thickening_iff.mp
    (hV_thick ((mem_iInter.mp ha (N + 1)) |> (mem_iInter.mp · hN_pos)))
  have hbUc : b ∈ Uᶜ := hball (by simpa [Metric.mem_ball, dist_comm] using hab.trans h1N_lt_r)
  have hSy_Uc : connectedComponent y ⊆ Uᶜ := by
    rw [connectedComponent_eq hbS]; exact hU.compl.connectedComponent_subset hbUc
  obtain ⟨w, hwS, hxw⟩ := Metric.mem_thickening_iff.mp
    (hV_thick (hV_sub (N + 1) hN_pos mem_connectedComponent))
  exact hSy_Uc hwS (hthick (Metric.mem_thickening_iff.mpr
    ⟨x, mem_connectedComponent, by simpa [dist_comm] using hxw.trans h1N_lt_eps⟩))

/-- If $(X, d)$ is a compact metric space and each $\mathcal{P}_n$ ($n > 0$) is a clopen cover
refining $\mathcal{B}_n$, then $\bigcup_{n > 0} \mathcal{P}_n$ is a base for components. -/
theorem isBaseForComponents_iUnion_of_isRefinement {X : Type*} [MetricSpace X] [CompactSpace X]
    {P : ℕ → Set (Set X)}
    (hP_cl : ∀ n, 0 < n → ∀ V ∈ P n, IsClopen V)
    (hP_cov : ∀ n, 0 < n → ⋃₀ (P n) = univ)
    (hP_ref : ∀ n, 0 < n → Topology.IsRefinement (P n) (clopenBallFamily X n)) :
    IsBaseForComponents (⋃ (n : ℕ) (_ : 0 < n), P n) := by
  refine ⟨by rintro V ⟨_, ⟨n, rfl⟩, _, ⟨hn, rfl⟩, hVn⟩; exact hP_cl n hn V hVn, fun x ↦ ?_⟩
  let F : Set (Set X) := {V ∈ ⋃ (n : ℕ) (_ : 0 < n), P n | connectedComponent x ⊆ V}
  refine ⟨F, fun _ hV ↦ hV.1, Subset.antisymm (subset_sInter fun _ hV ↦ hV.2) ?_⟩
  have hV_ex : ∀ n : ℕ, 0 < n → ∃ V ∈ P n, connectedComponent x ⊆ V := fun n hn ↦ by
    obtain ⟨V, hVP, hxV⟩ := mem_sUnion.mp ((hP_cov n hn).symm ▸ mem_univ x)
    exact ⟨V, hVP, (hP_cl n hn V hVP).connectedComponent_subset hxV⟩
  choose V hV_mem hV_sub using hV_ex
  let V0 : ℕ → Set X := fun n ↦ if hn : 0 < n then V n hn else ∅
  have hV0_eq : ∀ n (hn : 0 < n), V0 n = V n hn :=
    fun n hn ↦ by dsimp only [V0]; split_ifs; rfl
  rw [connectedComponent_eq_iInter_of_mem_isRefinement hP_ref (V := V0)
    (fun n hn ↦ hV0_eq n hn ▸ hV_mem n hn) (fun n hn ↦ hV0_eq n hn ▸ hV_sub n hn)]
  refine subset_iInter fun n ↦ subset_iInter fun hn ↦ sInter_subset_of_mem ?_
  exact ⟨mem_iUnion₂.mpr ⟨n, hn, hV0_eq n hn ▸ hV_mem n hn⟩, hV0_eq n hn ▸ hV_sub n hn⟩

private lemma exists_clopen_partition_of_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Set X} (hZ : IsClopen Z) {n : ℕ} (hdiam : Metric.diam Z < 1 / (n : ℝ)) :
    ∃ P : Set (Set X), P.Finite ∧ IsSetPartition P Z ∧ P ⊆ clopenBallFamily X n := by
  by_cases hfin : {C : ComponentSpace X | C.toSet ⊆ Z}.Finite
  · refine ⟨ComponentSpace.toSet '' {C : ComponentSpace X | C.toSet ⊆ Z},
      hfin.image _, ⟨?_, ?_, ?_⟩, ?_⟩
    · ext y; simp only [mem_sUnion, mem_image, mem_ofPred_eq, exists_exists_and_eq_and]
      refine ⟨fun ⟨C, hCZ, hyC⟩ ↦ hCZ hyC, fun hyZ ↦
        ⟨ComponentSpace.ofPoint y, by simpa using hZ.connectedComponent_subset hyZ, ?_⟩⟩
      rw [ComponentSpace.toSet_ofPoint]; exact mem_connectedComponent
    · rintro _ ⟨C, -, rfl⟩
      obtain ⟨z, hz⟩ := C.exists_eq_connectedComponent; exact ⟨z, hz ▸ mem_connectedComponent⟩
    · rintro _ ⟨C₁, -, rfl⟩ _ ⟨C₂, -, rfl⟩ hne
      obtain ⟨z₁, hz₁⟩ := C₁.exists_eq_connectedComponent
      obtain ⟨z₂, hz₂⟩ := C₂.exists_eq_connectedComponent
      rw [hz₁, hz₂] at hne ⊢; exact connectedComponent_disjoint hne
    · rintro _ ⟨C, hCZ, rfl⟩
      exact (isOpen_and_mem_clopenBallFamily_of_finite_components hZ hfin
        C.exists_eq_connectedComponent hCZ n).2
  · have hZne : Z.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; apply hfin
      refine (finite_empty (α := ComponentSpace X)).subset fun C hC ↦ ?_
      obtain ⟨z, hz⟩ := C.exists_eq_connectedComponent
      exact False.elim (show z ∈ (∅ : Set X) from hemp ▸ hC (hz ▸ mem_connectedComponent))
    exact ⟨{Z}, finite_singleton Z, ⟨sUnion_singleton Z, fun _ h ↦ h ▸ hZne,
      pairwiseDisjoint_singleton _ _⟩, singleton_subset_iff.mpr
      (mem_clopenBallFamily_of_infinite_components_of_diam_lt hZ.isClosed.isCompact hZ hfin hdiam)⟩

private lemma exists_clopen_disjointify_fin {X : Type*} [TopologicalSpace X]
    {m : ℕ} (U : Fin m → Set X) (hU : ∀ i, IsClopen (U i)) :
    ∃ W : Fin m → Set X, (∀ i, IsClopen (W i)) ∧ (∀ i, W i ⊆ U i) ∧
      Pairwise (Disjoint on W) ∧ (⋃ i, W i) = (⋃ i, U i) := by
  classical
  let W : Fin m → Set X := fun i ↦ U i \ ⋃ j ∈ Finset.univ.filter (· < i), U j
  refine ⟨W, fun i ↦ (hU i).diff (isClopen_biUnion_finset fun j _ ↦ hU j),
    fun _ ↦ sdiff_subset, ?_, ?_⟩
  · intro i j hij; change Disjoint (W i) (W j); rw [disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩)
  · refine Subset.antisymm (iUnion_subset fun i ↦ sdiff_subset.trans (subset_iUnion U i))
      fun x hx ↦ ?_
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ x ∈ U j
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let i : Fin m := S.min' hSne
    refine mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun hx_prev ↦ ?_⟩
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hx_prev
    exact (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)).not_gt
      (Finset.mem_filter.mp hj_lt).2

private lemma partition_of_pairwise_disjoint_fin {X : Type*} {m : ℕ} (W : Fin m → Set X)
    (hdisj : Pairwise (Disjoint on W)) {V : Set X} (huniv : (⋃ i, W i) = V) :
    let P : Set (Set X) := {A : Set X | ∃ i : Fin m, W i = A ∧ A.Nonempty}
    P.Finite ∧ IsSetPartition P V := by
  intro P
  refine ⟨(finite_range W).subset fun _ ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, ?_, fun _ hA ↦ hA.choose_spec.2,
    by rintro A ⟨i, rfl, _⟩ B ⟨j, rfl, _⟩ hne; exact hdisj (fun h ↦ hne (congrArg W h))⟩
  rw [← huniv]; ext x; simp only [mem_sUnion, mem_ofPred_eq, mem_iUnion, P]
  exact ⟨fun ⟨_, ⟨i, rfl, _⟩, hxA⟩ ↦ ⟨i, hxA⟩, fun ⟨i, hxi⟩ ↦ ⟨W i, ⟨i, rfl, ⟨x, hxi⟩⟩, hxi⟩⟩

private lemma exists_clopen_disjoint_cover_of_point {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {V : Set X} (hV : IsClopen V) {U : X → Set X}
    (hU_cl : ∀ x ∈ V, IsClopen (U x)) (hU_mem : ∀ x ∈ V, x ∈ U x) (hU_sub : ∀ x ∈ V, U x ⊆ V) :
    ∃ (m : ℕ) (pts : Fin m → X) (W : Fin m → Set X),
      (∀ i, pts i ∈ V) ∧ (∀ i, IsClopen (W i)) ∧ (∀ i, W i ⊆ U (pts i)) ∧
      Pairwise (Disjoint on W) ∧ (⋃ i, W i) = V := by
  classical
  have hcov : V ⊆ ⋃ x ∈ V, U x := fun x hxV ↦ mem_iUnion₂_of_mem hxV (hU_mem x hxV)
  obtain ⟨t, htV, ht_fin, ht_cov⟩ := hV.isClosed.isCompact.elim_finite_subcover_image
    (fun x hx ↦ (hU_cl x hx).isOpen) hcov
  let fs := ht_fin.toFinset; let m := fs.card; let e : fs ≃ Fin m := fs.equivFin
  let pts : Fin m → X := fun i ↦ (e.symm i).1
  have hptsV : ∀ i, pts i ∈ V := fun i ↦ htV (ht_fin.mem_toFinset.mp (e.symm i).2)
  have hUf_union : (⋃ i, U (pts i)) = V := by
    refine Subset.antisymm (iUnion_subset fun i ↦ hU_sub _ (hptsV i)) fun x hx ↦ ?_
    obtain ⟨y, hyt, hyx⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion.mpr ⟨e ⟨y, ht_fin.mem_toFinset.mpr hyt⟩, by simpa [pts] using hyx⟩
  obtain ⟨W, hW_cl, hWU, hW_disj, hW_union⟩ :=
    exists_clopen_disjointify_fin (fun i ↦ U (pts i)) (fun i ↦ hU_cl _ (hptsV i))
  exact ⟨m, pts, W, hptsV, hW_cl, hWU, hW_disj, hW_union.trans hUf_union⟩

/-- In a compact metric space, every clopen subset $V$ admits a finite clopen partition
refining $\mathcal{B}_n$ ($n > 0$). -/
theorem exists_clopen_partition_refinement {X : Type*} [MetricSpace X] [CompactSpace X]
    {V : Set X} (hV : IsClopen V) {n : ℕ} (hn : 0 < n) :
    ∃ P : Set (Set X), P.Finite ∧ (∀ W ∈ P, IsClopen W) ∧
      IsSetPartition P V ∧ Topology.IsRefinement P (clopenBallFamily X n) := by
  classical
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hcov_pt : ∀ x : X, ∃ U : Set X, x ∈ V →
      IsClopen U ∧ connectedComponent x ⊆ U ∧
        U ⊆ V ∩ bStar (connectedComponent x) (1 / (n : ℝ)) := fun x ↦ by
    by_cases hxV : x ∈ V
    · obtain ⟨U, hU_cl, hSU, hU_sub⟩ := exists_isClopen_between_connectedComponent_isOpen
        (hV.isOpen.inter (isOpen_bStar _ _))
        (subset_inter (hV.connectedComponent_subset hxV) (subset_bStar h1n_pos))
      exact ⟨U, fun _ ↦ ⟨hU_cl, hSU, hU_sub⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hxV h)⟩
  choose U hU_spec using hcov_pt
  obtain ⟨m, pts, W, hptsV, hW_cl, hWU, hW_disj, hW_union⟩ :=
    exists_clopen_disjoint_cover_of_point hV (fun x hx ↦ (hU_spec x hx).1)
      (fun x hx ↦ (hU_spec x hx).2.1 mem_connectedComponent)
      (fun x hx ↦ (hU_spec x hx).2.2.trans inter_subset_left)
  obtain ⟨hP_fin, hP_part⟩ := partition_of_pairwise_disjoint_fin W hW_disj hW_union
  refine ⟨{A : Set X | ∃ i : Fin m, W i = A ∧ A.Nonempty}, hP_fin,
    by rintro _ ⟨i, rfl, -⟩; exact hW_cl i, hP_part, Topology.isRefinement_iff.mpr ?_⟩
  rintro _ ⟨i, rfl, -⟩; have hsp := hU_spec _ (hptsV i)
  exact ⟨U (pts i), ⟨hsp.1, pts i, hsp.2.1, hsp.2.2.trans inter_subset_right⟩, hWU i⟩

/-- In a compact metric space satisfying condition $(\star)$, every clopen subset $V$ admits a
finite partition contained in $\mathcal{B}_n$ ($n > 0$). -/
theorem exists_clopen_partition_subset_clopenBallFamily {X : Type*} [MetricSpace X]
    [CompactSpace X] (hX : HasArcOpenComponents X)
    {V : Set X} (hV : IsClopen V) {n : ℕ} (hn : 0 < n) :
    ∃ P : Set (Set X), P.Finite ∧ IsSetPartition P V ∧ P ⊆ clopenBallFamily X n := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2_3n : 2 * (1 / (3 * (n : ℝ))) < 1 / (n : ℝ) := by field_simp [hn_pos.ne']; linarith
  have hcov_pt : ∀ x : X, ∃ U : Set X, x ∈ V →
      IsClopen U ∧ connectedComponent x ⊆ U ∧ U ⊆ V ∧
        ((¬ (connectedComponent x).Nontrivial ∧ U ⊆ Metric.ball x (1 / (3 * (n : ℝ)))) ∨
         (∃ a b : X, IsArcBetween (connectedComponent x) a b ∧
           IsOpen (connectedComponent x \ {a, b}) ∧
           U ⊆ bStar (connectedComponent x) (min (1 / (3 * (n : ℝ))) (dist a b / 3)))) := fun x ↦ by
    by_cases hxV : x ∈ V
    · by_cases hnt : (connectedComponent x).Nontrivial
      · obtain ⟨a, b, hab, hopen⟩ := (hasArcOpenComponents_iff_exists_isArcBetween.mp hX) x hnt
        have hε : 0 < min (1 / (3 * (n : ℝ))) (dist a b / 3) :=
          lt_min (by positivity) (div_pos (dist_pos.mpr hab.ne) (by norm_num))
        obtain ⟨U, hU_cl, hSU, hU_sub⟩ := exists_isClopen_between_connectedComponent_isOpen
          (hV.isOpen.inter (isOpen_bStar _ _))
          (subset_inter (hV.connectedComponent_subset hxV) (subset_bStar hε))
        exact ⟨U, fun _ ↦ ⟨hU_cl, hSU, hU_sub.trans inter_subset_left,
          Or.inr ⟨a, b, hab, hopen, hU_sub.trans inter_subset_right⟩⟩⟩
      · have hS_eq : connectedComponent x = {x} := by
          ext y; refine ⟨fun hy ↦ by_contra fun hyx ↦ hnt ⟨y, hy, x, mem_connectedComponent, hyx⟩,
            fun hy ↦ hy ▸ mem_connectedComponent⟩
        have hε : 0 < 1 / (3 * (n : ℝ)) := by positivity
        obtain ⟨U, hU_cl, hSU, hU_sub⟩ := exists_isClopen_between_connectedComponent_isOpen
          (hV.isOpen.inter Metric.isOpen_ball)
          (subset_inter (hV.connectedComponent_subset hxV)
            (by rw [hS_eq, singleton_subset_iff]; exact Metric.mem_ball_self hε))
        exact ⟨U, fun _ ↦ ⟨hU_cl, hSU, hU_sub.trans inter_subset_left,
          Or.inl ⟨hnt, hU_sub.trans inter_subset_right⟩⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (hxV h)⟩
  choose U hU_spec using hcov_pt
  obtain ⟨m, pts, W, hptsV, hW_cl, hWU, hW_disj, hW_union⟩ :=
    exists_clopen_disjoint_cover_of_point hV (fun x hx ↦ (hU_spec x hx).1)
      (fun x hx ↦ (hU_spec x hx).2.1 mem_connectedComponent)
      (fun x hx ↦ (hU_spec x hx).2.2.1)
  have hpiece : ∀ i : Fin m, ∃ Pi : Set (Set X),
      Pi.Finite ∧ IsSetPartition Pi (W i) ∧ Pi ⊆ clopenBallFamily X n := fun i ↦ by
    rcases (hU_spec (pts i) (hptsV i)).2.2.2 with ⟨-, hUball⟩ | ⟨a, b, hab, hopen, hUbStar⟩
    · have hdiam : Metric.diam (W i) < 1 / (n : ℝ) :=
        ((Metric.diam_mono ((hWU i).trans hUball) Metric.isBounded_ball).trans
          (Metric.diam_ball (by positivity))).trans_lt h2_3n
      exact exists_clopen_partition_of_diam_lt (hW_cl i) hdiam
    · rcases disjoint_or_subset_of_isClopen isPreconnected_connectedComponent (hW_cl i) with
          hdisj | hsub
      · let ε : ℝ := min (1 / (3 * (n : ℝ))) (dist a b / 3)
        have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (dist_pos.mpr hab.ne) (by norm_num))
        have hball_disj : Disjoint (Metric.ball a ε) (Metric.ball b ε) := by
          rw [disjoint_left]; intro z hza hzb
          have h1 : dist a z < dist a b / 3 := by
            rw [dist_comm]; exact (Metric.mem_ball.mp hza).trans_le (min_le_right _ _)
          linarith [dist_triangle a z b, (Metric.mem_ball.mp hzb).trans_le (min_le_right _ _),
            dist_nonneg (x := a) (y := b)]
        have hW_cov : W i ⊆ Metric.ball a ε ∪ Metric.ball b ε :=
          subset_union_balls_of_bStar_of_disjoint ((hWU i).trans hUbStar)
            (hdisj.mono_left interior_subset) (arc_sdiff_interior_subset hopen)
        have hdiam_le : ∀ c : X, Metric.diam (W i ∩ Metric.ball c ε) < 1 / (n : ℝ) := fun c ↦
          diam_inter_ball_lt hε_pos ((mul_le_mul_of_nonneg_left (min_le_left _ _)
            zero_le_two).trans_lt h2_3n)
        obtain ⟨Pa, hPa_fin, hPa_part, hPa_sub⟩ := exists_clopen_partition_of_diam_lt
          (isClopen_inter_ball_of_subset_two_balls (hW_cl i) hball_disj hW_cov) (hdiam_le a)
        obtain ⟨Pb, hPb_fin, hPb_part, hPb_sub⟩ := exists_clopen_partition_of_diam_lt
          (isClopen_inter_ball_of_subset_two_balls (hW_cl i) hball_disj.symm
            (union_comm _ _ ▸ hW_cov)) (hdiam_le b)
        refine ⟨Pa ∪ Pb, hPa_fin.union hPb_fin, ⟨?_, ?_, ?_⟩, union_subset hPa_sub hPb_sub⟩
        · rw [sUnion_union, hPa_part.1, hPb_part.1]; ext z; simp only [mem_union, mem_inter_iff]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hzW ↦
            (hW_cov hzW).elim (fun hza ↦ Or.inl ⟨hzW, hza⟩) (fun hzb ↦ Or.inr ⟨hzW, hzb⟩)⟩
        · rintro A (hA | hA) <;> [exact hPa_part.2.1 A hA; exact hPb_part.2.1 A hA]
        · rintro A (hAa | hAb) B (hBa | hBb) hne
          · exact hPa_part.2.2 hAa hBa hne
          · exact disjoint_left.mpr fun z hzA hzB ↦ disjoint_left.mp hball_disj
              (hPa_part.1 ▸ subset_sUnion_of_mem hAa <| hzA).2
              (hPb_part.1 ▸ subset_sUnion_of_mem hBb <| hzB).2
          · exact disjoint_left.mpr fun z hzA hzB ↦ disjoint_left.mp hball_disj.symm
              (hPb_part.1 ▸ subset_sUnion_of_mem hAb <| hzA).2
              (hPa_part.1 ▸ subset_sUnion_of_mem hBa <| hzB).2
          · exact hPb_part.2.2 hAb hBb hne
      · have hW_mem : W i ∈ clopenBallFamily X n := ⟨hW_cl i, pts i, hsub,
          (hWU i).trans (hUbStar.trans (bStar_mono _ ((min_le_left _ _).trans
            (one_div_le_one_div_of_le (by positivity) (by linarith)))))⟩
        exact ⟨{W i}, finite_singleton _, ⟨sUnion_singleton _, fun _ h ↦ h ▸ ⟨pts i,
          hsub mem_connectedComponent⟩, pairwiseDisjoint_singleton _ _⟩,
          singleton_subset_iff.mpr hW_mem⟩
  choose Pi hPi_fin hPi_part hPi_sub using hpiece
  refine ⟨⋃ i : Fin m, Pi i, finite_iUnion hPi_fin, ⟨?_, ?_, ?_⟩, iUnion_subset hPi_sub⟩
  · rw [sUnion_iUnion]; simp_rw [fun i ↦ (hPi_part i).1]; exact hW_union
  · rintro A hA; obtain ⟨i, hi⟩ := mem_iUnion.mp hA; exact (hPi_part i).2.1 A hi
  · rintro A hA B hB hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hA; obtain ⟨j, hj⟩ := mem_iUnion.mp hB
    by_cases hij : i = j
    · subst hij; exact (hPi_part i).2.2 hi hj hne
    · exact (hW_disj hij).mono ((hPi_part i).1 ▸ subset_sUnion_of_mem hi)
        ((hPi_part j).1 ▸ subset_sUnion_of_mem hj)

private lemma exists_refining_clopen_partitions_aux {X : Type*} [TopologicalSpace X]
    (Pred : ℕ → Set X → Prop) (hPred_cl : ∀ n, 0 < n → ∀ W, Pred n W → IsClopen W)
    (hstep : ∀ V : Set X, IsClopen V → ∀ n : ℕ, 0 < n →
      ∃ Q : Set (Set X), Q.Finite ∧ (∀ W ∈ Q, Pred n W) ∧ IsSetPartition Q V) :
    ∃ P : ℕ → Set (Set X),
      (∀ n, (P n).Finite) ∧ (∀ n, ∀ V ∈ P n, IsClopen V) ∧
      (∀ n, Setoid.IsPartition (P n)) ∧
      (∀ n, 0 < n → ∀ V ∈ P n, Pred n V) ∧ (∀ n, Topology.IsRefinement (P (n + 1)) (P n)) := by
  let S := {P : Set (Set X) // P.Finite ∧ (∀ W ∈ P, IsClopen W) ∧ IsSetPartition P univ}
  have hP0 : S := ⟨{V : Set X | V = univ ∧ V.Nonempty},
    (finite_singleton univ).subset fun _ h ↦ h.1, fun _ h ↦ h.1 ▸ isClopen_univ,
    ⟨ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨univ, ⟨rfl, ⟨x, trivial⟩⟩, trivial⟩⟩,
      fun _ h ↦ h.2, fun _ h₁ _ h₂ hne ↦ False.elim (hne (h₁.1.trans h₂.1.symm))⟩⟩
  have hrec : ∀ (n : ℕ) (cur : S),
      {Q : S // (∀ W ∈ Q.1, Pred (n + 1) W) ∧ Topology.IsRefinement Q.1 cur.1} := by
    intro n ⟨P, hP_fin, hP_cl, hP_part⟩
    have hV_ex : ∀ V : Set X, ∃ Q : Set (Set X), V ∈ P →
        Q.Finite ∧ (∀ W ∈ Q, Pred (n + 1) W) ∧ IsSetPartition Q V := fun V ↦ by
      by_cases hV : V ∈ P
      · obtain ⟨Q, hQ⟩ := hstep V (hP_cl V hV) (n + 1) (Nat.succ_pos n); exact ⟨Q, fun _ ↦ hQ⟩
      · exact ⟨∅, fun h ↦ False.elim (hV h)⟩
    choose Q hQ_spec using hV_ex
    let P' : Set (Set X) := ⋃ V ∈ P, Q V
    have hP'_pred : ∀ W ∈ P', Pred (n + 1) W := fun W hW ↦
      have ⟨V, hV, hWV⟩ := mem_iUnion₂.mp hW; (hQ_spec V hV).2.1 W hWV
    have hP'_part : IsSetPartition P' univ := ⟨by
      simp_rw [P', sUnion_iUnion]
      rw [iUnion₂_congr fun V hV ↦ (hQ_spec V hV).2.2.1, ← sUnion_eq_biUnion, hP_part.1],
      fun W hW ↦ have ⟨V, hV, hWV⟩ := mem_iUnion₂.mp hW; (hQ_spec V hV).2.2.2.1 W hWV,
      fun W₁ hW₁ W₂ hW₂ hne ↦ by
        obtain ⟨V₁, hV₁, hW₁V⟩ := mem_iUnion₂.mp hW₁
        obtain ⟨V₂, hV₂, hW₂V⟩ := mem_iUnion₂.mp hW₂
        by_cases hVeq : V₁ = V₂
        · subst hVeq; exact (hQ_spec V₁ hV₁).2.2.2.2 hW₁V hW₂V hne
        · exact (hP_part.2.2 hV₁ hV₂ hVeq).mono
            ((hQ_spec V₁ hV₁).2.2.1 ▸ subset_sUnion_of_mem hW₁V)
            ((hQ_spec V₂ hV₂).2.2.1 ▸ subset_sUnion_of_mem hW₂V)⟩
    refine ⟨⟨P', hP_fin.biUnion fun V hV ↦ (hQ_spec V hV).1,
      fun W hW ↦ hPred_cl (n + 1) (Nat.succ_pos n) W (hP'_pred W hW), hP'_part⟩, hP'_pred,
      Topology.isRefinement_iff.mpr fun W hW ↦ have ⟨V, hV, hWV⟩ := mem_iUnion₂.mp hW
        ⟨V, hV, (hQ_spec V hV).2.2.1 ▸ subset_sUnion_of_mem hWV⟩⟩
  let seq : ℕ → S := Nat.rec hP0 fun n cur ↦ (hrec n cur).1
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.1,
    fun n ↦ isSetPartition_univ_iff.mp (seq n).2.2.2,
    fun n hn ↦ Nat.casesOn n (fun h ↦ absurd h (lt_irrefl 0)) (fun k _ ↦ (hrec k (seq k)).2.1) hn,
    fun n ↦ (hrec n (seq n)).2.2⟩

/-- Existence of a sequence of refining finite clopen partitions $(\mathcal{P}_n)$ in a compact
metric space such that each $\mathcal{P}_n$ ($n > 0$) refines $\mathcal{B}_n$. -/
theorem exists_refining_clopen_partitions {X : Type*} [MetricSpace X] [CompactSpace X] :
    ∃ P : ℕ → Set (Set X),
      (∀ n, (P n).Finite) ∧ (∀ n, ∀ V ∈ P n, IsClopen V) ∧
      (∀ n, Setoid.IsPartition (P n)) ∧
      (∀ n, 0 < n → Topology.IsRefinement (P n) (clopenBallFamily X n)) ∧
      (∀ n, Topology.IsRefinement (P (n + 1)) (P n)) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := exists_refining_clopen_partitions_aux
    (fun n V ↦ IsClopen V ∧ ∃ B ∈ clopenBallFamily X n, V ⊆ B) (fun _ _ _ h ↦ h.1)
    fun V hV n hn ↦ by
      obtain ⟨Q, hQf, hQc, hQp, hQr⟩ := exists_clopen_partition_refinement hV hn
      exact ⟨Q, hQf, fun W hW ↦ ⟨hQc W hW, Topology.isRefinement_iff.mp hQr W hW⟩, hQp⟩
  exact ⟨P, h1, h2, h3, fun n hn ↦ Topology.isRefinement_iff.mpr fun W hW ↦ (h4 n hn W hW).2, h5⟩

/-- Existence of a sequence of refining finite clopen partitions $(\mathcal{P}_n)$ in a compact
metric space satisfying condition $(\star)$ such that $\mathcal{P}_n \subseteq \mathcal{B}_n$
for every $n > 0$. -/
theorem exists_refining_clopenBallFamily_partitions {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : HasArcOpenComponents X) :
    ∃ P : ℕ → Set (Set X),
      (∀ n, (P n).Finite) ∧ (∀ n, ∀ V ∈ P n, IsClopen V) ∧
      (∀ n, Setoid.IsPartition (P n)) ∧
      (∀ n, 0 < n → P n ⊆ clopenBallFamily X n) ∧
      (∀ n, Topology.IsRefinement (P (n + 1)) (P n)) :=
  exists_refining_clopen_partitions_aux (fun n V ↦ V ∈ clopenBallFamily X n) (fun _ _ _ h ↦ h.1)
    fun V hV n hn ↦ by
      obtain ⟨Q, hQf, hQp, hQs⟩ := exists_clopen_partition_subset_clopenBallFamily hX hV hn
      exact ⟨Q, hQf, fun _ hW ↦ hQs hW, hQp⟩

/-- For any component $S$ and sequence of clopen sets $V_n \in \mathcal{P}_n$ containing $S$,
where each $\mathcal{P}_n$ ($n > 0$) is a clopen partition refining $\mathcal{B}_n$, we have
$S = \bigcap_{n > 0} V_n$. -/
theorem connectedComponent_eq_iInter_of_refining_partitions {X : Type*} [MetricSpace X]
    [CompactSpace X] {P : ℕ → Set (Set X)}
    (hP_cl : ∀ n, 0 < n → ∀ V ∈ P n, IsClopen V)
    (hP_part : ∀ n, 0 < n → Setoid.IsPartition (P n))
    (hP_ref : ∀ n, 0 < n → Topology.IsRefinement (P n) (clopenBallFamily X n))
    {x : X} {V : ℕ → Set X}
    (hV_mem : ∀ n, 0 < n → V n ∈ P n)
    (hV_sub : ∀ n, 0 < n → connectedComponent x ⊆ V n) :
    connectedComponent x = ⋂ (n : ℕ) (_ : 0 < n), V n := by
  obtain ⟨-, hbase⟩ := isBaseForComponents_iUnion_of_isRefinement hP_cl
    (fun n hn ↦ (hP_part n hn).sUnion_eq_univ) hP_ref
  obtain ⟨F, hF_sub, hS_eq⟩ := hbase x
  refine Subset.antisymm (subset_iInter fun n ↦ subset_iInter fun hn ↦ hV_sub n hn) ?_
  rw [hS_eq]; refine subset_sInter fun W hW ↦ ?_
  obtain ⟨n, hn, hWP⟩ := mem_iUnion₂.mp (hF_sub hW)
  have heq : W = V n := by
    by_contra hne
    exact disjoint_left.mp ((hP_part n hn).pairwiseDisjoint hWP (hV_mem n hn) hne)
      ((hS_eq ▸ sInter_subset_of_mem hW) mem_connectedComponent)
      (hV_sub n hn mem_connectedComponent)
  exact heq ▸ iInter₂_subset n hn

/-- Every clopen subset $W$ of a metric space admits at most one clopen core. -/
theorem IsClopenCore.unique {X : Type*} [MetricSpace X] {W S₁ S₂ : Set X}
    (h₁ : IsClopenCore W S₁) (h₂ : IsClopenCore W S₂) : S₁ = S₂ := by
  by_contra hne
  have hle : ∀ {A B : Set X}, IsClopenCore W A → IsClopenCore W B → A ≠ B →
      ∀ a₁ b₁ a₂ b₂ : X, IsArcBetween A a₁ b₁ → IsOpen (A \ {a₁, b₁}) →
        IsArcBetween B a₂ b₂ → B ⊆ bStar A (dist a₁ b₁ / 2) → dist a₂ b₂ < dist a₁ b₁ := by
    rintro A B ⟨-, ⟨xA, rfl⟩, _⟩ ⟨-, ⟨xB, rfl⟩, _⟩ hAB a₁ b₁ a₂ b₂ harcA hopenA harcB hBb
    have hB_cov : connectedComponent xB ⊆
        Metric.ball a₁ (dist a₁ b₁ / 2) ∪ Metric.ball b₁ (dist a₁ b₁ / 2) :=
      subset_union_balls_of_bStar_of_disjoint hBb
        ((connectedComponent_disjoint hAB).mono_left interior_subset)
        (arc_sdiff_interior_subset hopenA)
    rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponent
        (Metric.ball a₁ (dist a₁ b₁ / 2)) (Metric.ball b₁ (dist a₁ b₁ / 2))
        Metric.isOpen_ball Metric.isOpen_ball hB_cov
        (by rw [disjoint_iff_inter_eq_empty.mp disjoint_ball_half_dist, inter_empty]) with
        hsub | hsub
    · have h1 : dist a₂ a₁ < dist a₁ b₁ / 2 := hsub harcB.fst_mem
      have h2 : dist a₁ b₂ < dist a₁ b₁ / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hsub harcB.snd_mem
      linarith [dist_triangle a₂ a₁ b₂]
    · have h1 : dist a₂ b₁ < dist a₁ b₁ / 2 := hsub harcB.fst_mem
      have h2 : dist b₁ b₂ < dist a₁ b₁ / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hsub harcB.snd_mem
      linarith [dist_triangle a₂ b₁ b₂]
  obtain ⟨-, -, a₁, b₁, harc₁, hopen₁, hS₁W, hWb₁⟩ := id h₁
  obtain ⟨-, -, a₂, b₂, harc₂, hopen₂, hS₂W, hWb₂⟩ := id h₂
  exact lt_asymm (hle h₁ h₂ hne a₁ b₁ a₂ b₂ harc₁ hopen₁ harc₂ (hS₂W.trans hWb₁))
    (hle h₂ h₁ (Ne.symm hne) a₂ b₂ a₁ b₁ harc₂ hopen₂ harc₁ (hS₁W.trans hWb₂))

end RefiningCoversAndPartitions

/-! ### Oriented clopen partitions and the Kline--Moore embedding theorem (`thm:9`, `rem10`) -/

section KlineMooreTheorem

private lemma isClopenCore_transfer_arc {X : Type*} [MetricSpace X] {W S : Set X}
    (hcore : IsClopenCore W S) {a b : X} (harc : IsArcBetween S a b) :
    IsClopen W ∧ IsOpen (S \ {a, b}) ∧ S ⊆ W ∧ W ⊆ bStar S (dist a b / 2) := by
  obtain ⟨hW, -, a', b', harc', hopen', hSW, hWb'⟩ := hcore
  have hpair : ({a', b'} : Set X) = {a, b} := by
    rw [← harc'.subEndPoints_eq, ← harc.subEndPoints_eq]
  have hdist : dist a' b' = dist a b := by
    have ha' : a' ∈ ({a, b} : Set X) := hpair ▸ Or.inl rfl
    have hb' : b' ∈ ({a, b} : Set X) := hpair ▸ Or.inr rfl
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      first | exact absurd rfl harc'.ne | exact rfl | exact dist_comm _ _
  exact ⟨hW, hpair ▸ hopen', hSW, hdist ▸ hWb'⟩

private noncomputable def pieceIdx {X : Type*} (x : X) : List (Set X) → ℕ
  | [] => 0
  | W :: l => by classical exact if x ∈ W then 0 else pieceIdx x l + 1

private lemma pieceIdx_cons_of_mem {X : Type*} {x : X} {W : Set X} {l : List (Set X)}
    (hx : x ∈ W) : pieceIdx x (W :: l) = 0 := by
  classical dsimp only [pieceIdx]; split_ifs; rfl

private lemma pieceIdx_cons_of_notMem {X : Type*} {x : X} {W : Set X} {l : List (Set X)}
    (hx : x ∉ W) : pieceIdx x (W :: l) = pieceIdx x l + 1 := by
  classical dsimp only [pieceIdx]; split_ifs; rfl

private lemma pieceIdx_lt_length {X : Type*} {x : X} :
    ∀ {l : List (Set X)}, (∃ W ∈ l, x ∈ W) → pieceIdx x l < l.length
  | [], ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | W :: _, ⟨V, hV, hxV⟩ => by
    by_cases hxW : x ∈ W
    · rw [pieceIdx_cons_of_mem hxW]; exact Nat.succ_pos _
    · rw [pieceIdx_cons_of_notMem hxW]; exact Nat.succ_lt_succ (pieceIdx_lt_length
        ⟨V, (List.mem_cons.mp hV).resolve_left fun h ↦ hxW (h ▸ hxV), hxV⟩)

private lemma getElem_pieceIdx {X : Type*} {x : X} :
    ∀ {l : List (Set X)} (h : ∃ W ∈ l, x ∈ W), x ∈ l[pieceIdx x l]'(pieceIdx_lt_length h)
  | [], ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | W :: _, ⟨V, hV, hxV⟩ => by
    by_cases hxW : x ∈ W
    · simp only [pieceIdx_cons_of_mem hxW, List.getElem_cons_zero]; exact hxW
    · simp only [pieceIdx_cons_of_notMem hxW, List.getElem_cons_succ]
      exact getElem_pieceIdx ⟨V, (List.mem_cons.mp hV).resolve_left fun h ↦ hxW (h ▸ hxV), hxV⟩

private lemma pieceIdx_eq_of_mem {X : Type*} {x : X} :
    ∀ {l : List (Set X)}, l.Pairwise Disjoint → ∀ {i : ℕ} (hi : i < l.length),
      x ∈ l[i] → pieceIdx x l = i
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, _, hx => pieceIdx_cons_of_mem hx
  | _ :: l, hdisj, k + 1, hi, hx => by
    rw [List.pairwise_cons] at hdisj; have hk : k < l.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hx
    rw [pieceIdx_cons_of_notMem fun h ↦ disjoint_left.mp
      (hdisj.1 l[k] (List.getElem_mem hk)) h hx]
    exact congrArg Nat.succ (pieceIdx_eq_of_mem hdisj.2 hk hx)

private lemma pieceIdx_append_of_mem {X : Type*} {x : X} :
    ∀ {l₁ l₂ : List (Set X)}, (∃ W ∈ l₁, x ∈ W) → pieceIdx x (l₁ ++ l₂) = pieceIdx x l₁
  | [], _, ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | W :: _, _, ⟨V, hV, hxV⟩ => by
    rw [List.cons_append]; by_cases hxW : x ∈ W
    · rw [pieceIdx_cons_of_mem hxW, pieceIdx_cons_of_mem hxW]
    · rw [pieceIdx_cons_of_notMem hxW, pieceIdx_cons_of_notMem hxW]
      exact congrArg Nat.succ (pieceIdx_append_of_mem
        ⟨V, (List.mem_cons.mp hV).resolve_left fun h ↦ hxW (h ▸ hxV), hxV⟩)

private lemma pieceIdx_append_of_notMem {X : Type*} {x : X} :
    ∀ {l₁ l₂ : List (Set X)}, (∀ W ∈ l₁, x ∉ W) →
      pieceIdx x (l₁ ++ l₂) = l₁.length + pieceIdx x l₂
  | [], _, _ => by simp
  | W :: l₁, l₂, hnot => by
    rw [List.cons_append, pieceIdx_cons_of_notMem (hnot W List.mem_cons_self), List.length_cons,
      pieceIdx_append_of_notMem fun V hV ↦ hnot V (List.mem_cons_of_mem W hV)]; omega

private lemma disjoint_of_pairwise_of_ne {X : Type*} :
    ∀ {l : List (Set X)}, l.Pairwise Disjoint →
      ∀ {A B : Set X}, A ∈ l → B ∈ l → A ≠ B → Disjoint A B
  | [], _, _, _, hA, _, _ => False.elim (List.not_mem_nil hA)
  | _ :: _, hl, _, _, hA, hB, hne => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hA with rfl | hAt <;> rcases List.mem_cons.mp hB with rfl | hBt <;>
      first | exact absurd rfl hne | exact hl.1 _ hBt | exact (hl.1 _ hAt).symm |
        exact disjoint_of_pairwise_of_ne hl.2 hAt hBt hne

private lemma pairwise_disjoint_flatMap {X : Type*} (ch : Set X → List (Set X)) :
    ∀ {l : List (Set X)}, (∀ W ∈ l, (ch W).Pairwise Disjoint) →
      (∀ W ∈ l, ∀ V ∈ ch W, V ⊆ W) → l.Pairwise Disjoint → (l.flatMap ch).Pairwise Disjoint
  | [], _, _, _ => List.Pairwise.nil
  | W :: _, hdisj, hsub, hl => by
    rw [List.pairwise_cons] at hl; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hdisj W List.mem_cons_self,
      pairwise_disjoint_flatMap ch (fun A hA ↦ hdisj A (List.mem_cons_of_mem W hA))
        (fun A hA ↦ hsub A (List.mem_cons_of_mem W hA)) hl.2, fun A hA B hB ↦ ?_⟩
    obtain ⟨W', hW't, hBW'⟩ := List.mem_flatMap.mp hB
    exact (hl.1 W' hW't).mono (hsub W List.mem_cons_self A hA)
      (hsub W' (List.mem_cons_of_mem W hW't) B hBW')

private lemma pieceIdx_flatMap_lt_of_lt {X : Type*} (ch : Set X → List (Set X)) :
    ∀ {l : List (Set X)} {x y : X},
      (∀ W ∈ l, ∀ z, z ∈ W → ∃ V ∈ ch W, z ∈ V) → (∀ W ∈ l, ∀ V ∈ ch W, V ⊆ W) →
      (∃ W ∈ l, x ∈ W) → (∃ W ∈ l, y ∈ W) →
      pieceIdx x l < pieceIdx y l → pieceIdx x (l.flatMap ch) < pieceIdx y (l.flatMap ch)
  | [], _, _, _, _, ⟨_, h, _⟩, _, _ => False.elim (List.not_mem_nil h)
  | W :: _, x, y, hcov, hsub, ⟨Vx, hVx, hxV⟩, ⟨Vy, hVy, hyV⟩, hlt => by
    rw [List.flatMap_cons]
    have hnot : ∀ z ∉ W, ∀ V ∈ ch W, z ∉ V := fun z hz V hV hzV ↦
      hz (hsub W List.mem_cons_self V hV hzV)
    by_cases hxW : x ∈ W
    · have hyW : y ∉ W := fun hyW ↦ by
        rw [pieceIdx_cons_of_mem hxW, pieceIdx_cons_of_mem hyW] at hlt; exact lt_irrefl 0 hlt
      have hch := hcov W List.mem_cons_self x hxW
      rw [pieceIdx_append_of_mem hch, pieceIdx_append_of_notMem (hnot y hyW)]
      exact Nat.lt_of_lt_of_le (pieceIdx_lt_length hch) (Nat.le_add_right _ _)
    · have hyW : y ∉ W := fun hyW ↦ by
        rw [pieceIdx_cons_of_notMem hxW, pieceIdx_cons_of_mem hyW] at hlt; omega
      rw [pieceIdx_cons_of_notMem hxW, pieceIdx_cons_of_notMem hyW] at hlt
      rw [pieceIdx_append_of_notMem (hnot x hxW), pieceIdx_append_of_notMem (hnot y hyW)]
      exact Nat.add_lt_add_left (pieceIdx_flatMap_lt_of_lt ch
        (fun A hA ↦ hcov A (List.mem_cons_of_mem W hA))
        (fun A hA ↦ hsub A (List.mem_cons_of_mem W hA))
        ⟨Vx, (List.mem_cons.mp hVx).resolve_left fun h ↦ hxW (h ▸ hxV), hxV⟩
        ⟨Vy, (List.mem_cons.mp hVy).resolve_left fun h ↦ hyW (h ▸ hyV), hyV⟩
        (Nat.lt_of_succ_lt_succ hlt)) _

private lemma pieceIdx_flatMap_lt_of_mem {X : Type*} (ch : Set X → List (Set X)) :
    ∀ {l : List (Set X)},
      (∀ W ∈ l, ∀ z, z ∈ W → ∃ V ∈ ch W, z ∈ V) → (∀ W ∈ l, ∀ V ∈ ch W, V ⊆ W) →
      l.Pairwise Disjoint → ∀ {W : Set X}, W ∈ l → ∀ {x y : X}, x ∈ W → y ∈ W →
      pieceIdx x (ch W) < pieceIdx y (ch W) →
        pieceIdx x (l.flatMap ch) < pieceIdx y (l.flatMap ch)
  | [], _, _, _, _, hW, _, _, _, _, _ => False.elim (List.not_mem_nil hW)
  | W' :: _, hcov, hsub, hl, W, hW, x, y, hxW, hyW, hlt => by
    rw [List.pairwise_cons] at hl; rw [List.flatMap_cons]
    rcases List.mem_cons.mp hW with rfl | hWt
    · rw [pieceIdx_append_of_mem (hcov W List.mem_cons_self x hxW),
        pieceIdx_append_of_mem (hcov W List.mem_cons_self y hyW)]; exact hlt
    · have hnot : ∀ z ∈ W, ∀ V ∈ ch W', z ∉ V := fun z hz V hV hzV ↦
        disjoint_left.mp (hl.1 W hWt) (hsub W' List.mem_cons_self V hV hzV) hz
      rw [pieceIdx_append_of_notMem (hnot x hxW), pieceIdx_append_of_notMem (hnot y hyW)]
      exact Nat.add_lt_add_left (pieceIdx_flatMap_lt_of_mem ch
        (fun A hA ↦ hcov A (List.mem_cons_of_mem W' hA))
        (fun A hA ↦ hsub A (List.mem_cons_of_mem W' hA)) hl.2 hWt hxW hyW hlt) _

private lemma exists_list_of_finite_partition {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {P : Set (Set X)} {Z : Set X} (hP_fin : P.Finite) (hP_part : IsSetPartition P Z)
    (hP_sub : P ⊆ clopenBallFamily X n) :
    ∃ l : List (Set X), l.Pairwise Disjoint ∧
      (∀ V ∈ l, IsClopen V ∧ V.Nonempty ∧ V ∈ clopenBallFamily X n) ∧
      (∀ z : X, z ∈ Z ↔ ∃ V ∈ l, z ∈ V) := by
  classical
  let l := hP_fin.toFinset.toList
  have hl : ∀ {V}, V ∈ l ↔ V ∈ P := by simp [l, hP_fin.mem_toFinset]
  exact ⟨l, (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
    fun {A B} hA hB hne ↦ hP_part.2.2 (hl.mp hA) (hl.mp hB) hne,
    fun V hV ↦ ⟨(hP_sub (hl.mp hV)).1, hP_part.2.1 V (hl.mp hV), hP_sub (hl.mp hV)⟩,
    fun z ↦ by simp only [← hP_part.1, mem_sUnion, hl]⟩

private lemma exists_children_list {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : HasArcOpenComponents X)
    (f : {C : ComponentSpace X // C.toSet.Nontrivial} → unitInterval → X)
    (hf_emb : ∀ C, Topology.IsEmbedding (f C)) (hf_rng : ∀ C, range (f C) = C.1.toSet)
    (n : ℕ) (W : Set X) (hW : IsClopen W) :
    ∃ l : List (Set X), l.Pairwise Disjoint ∧
      (∀ V ∈ l, IsClopen V ∧ V.Nonempty ∧ V ∈ clopenBallFamily X (n + 1)) ∧
      (∀ z : X, z ∈ W ↔ ∃ V ∈ l, z ∈ V) ∧
      (∀ C : {C : ComponentSpace X // C.toSet.Nontrivial}, IsClopenCore W C.1.toSet →
        ∃ U₀ ∈ l, U₀ ⊆ W ∧ C.1.toSet ⊆ U₀ ∧ ∀ V ∈ l, V ≠ U₀ →
          ((V ⊆ Metric.ball (f C 0) (dist (f C 0) (f C 1) / 2) ∧
            ∀ x ∈ V, ∀ y ∈ U₀, pieceIdx x l < pieceIdx y l) ∨
           (V ⊆ Metric.ball (f C 1) (dist (f C 0) (f C 1) / 2) ∧
            ∀ x ∈ U₀, ∀ y ∈ V, pieceIdx x l < pieceIdx y l))) := by
  by_cases hcore : ∃ S : Set X, IsClopenCore W S
  · let S := Classical.choose hcore
    have hS_core : IsClopenCore W S := Classical.choose_spec hcore
    obtain ⟨-, hxS, a', b', harc', _⟩ := id hS_core
    let x := Classical.choose hxS
    have hx_eq : S = connectedComponent x := Classical.choose_spec hxS
    let C₀ : {C : ComponentSpace X // C.toSet.Nontrivial} := ⟨ComponentSpace.ofPoint x, by
      rw [ComponentSpace.toSet_ofPoint, ← hx_eq]; exact harc'.isArcSubset.nontrivial⟩
    have hC₀S : C₀.1.toSet = S := by rw [ComponentSpace.toSet_ofPoint, ← hx_eq]
    let a := f C₀ 0; let b := f C₀ 1
    have harc : IsArcBetween S a b := ⟨f C₀, hf_emb C₀, (hf_rng C₀).trans hC₀S, rfl, rfl⟩
    obtain ⟨_, hopen, hSW, hWb⟩ := isClopenCore_transfer_arc hS_core harc
    let ε : ℝ := min (1 / (3 * ((n + 1 : ℕ) : ℝ))) (dist a b / 3)
    have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (dist_pos.mpr harc.ne) (by norm_num))
    obtain ⟨U₀, hU₀_cl, hSU₀_x, hU₀_sub_x⟩ := exists_isClopen_between_connectedComponent_isOpen
      (hW.isOpen.inter (isOpen_bStar (connectedComponent x) ε))
      (subset_inter (hx_eq ▸ hSW) (subset_bStar hε_pos))
    have hSU₀ : S ⊆ U₀ := hx_eq ▸ hSU₀_x; have hU₀_W : U₀ ⊆ W := hU₀_sub_x.trans inter_subset_left
    have hU₀_ball : U₀ ∈ clopenBallFamily X (n + 1) := ⟨hU₀_cl, x, hSU₀_x,
      (hU₀_sub_x.trans inter_subset_right).trans (bStar_mono _ ((min_le_left _ _).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))))⟩
    have hcov : W \ U₀ ⊆ Metric.ball a (dist a b / 2) ∪ Metric.ball b (dist a b / 2) :=
      subset_union_balls_of_bStar_of_disjoint (sdiff_subset.trans hWb)
        (disjoint_left.mpr fun _ hzi hz ↦ hz.2 (hSU₀ (interior_subset hzi)))
        (arc_sdiff_interior_subset hopen)
    have hside_part : ∀ c₁ c₂ : X,
        Disjoint (Metric.ball c₁ (dist a b / 2)) (Metric.ball c₂ (dist a b / 2)) →
        W \ U₀ ⊆ Metric.ball c₁ (dist a b / 2) ∪ Metric.ball c₂ (dist a b / 2) →
        ∃ l : List (Set X), l.Pairwise Disjoint ∧
          (∀ V ∈ l, IsClopen V ∧ V.Nonempty ∧ V ∈ clopenBallFamily X (n + 1)) ∧
          (∀ z : X, z ∈ (W \ U₀) ∩ Metric.ball c₁ (dist a b / 2) ↔ ∃ V ∈ l, z ∈ V) :=
      fun _ _ hdisj hc ↦ by
        obtain ⟨P, hP_fin, hP_part, hP_sub⟩ := exists_clopen_partition_subset_clopenBallFamily hX
          (isClopen_inter_ball_of_subset_two_balls (hW.diff hU₀_cl) hdisj hc) (Nat.succ_pos n)
        exact exists_list_of_finite_partition hP_fin hP_part hP_sub
    obtain ⟨L_L, hLL_disj, hLL_prop, hLL_cov⟩ := hside_part a b disjoint_ball_half_dist hcov
    obtain ⟨L_R, hLR_disj, hLR_prop, hLR_cov⟩ :=
      hside_part b a disjoint_ball_half_dist.symm (union_comm _ _ ▸ hcov)
    have hLL_sub : ∀ V ∈ L_L, V ⊆ (W \ U₀) ∩ Metric.ball a (dist a b / 2) :=
      fun V hV _ hz ↦ (hLL_cov _).mpr ⟨V, hV, hz⟩
    have hLR_sub : ∀ V ∈ L_R, V ⊆ (W \ U₀) ∩ Metric.ball b (dist a b / 2) :=
      fun V hV _ hz ↦ (hLR_cov _).mpr ⟨V, hV, hz⟩
    have hLU : ∀ V ∈ L_L, Disjoint V U₀ :=
      fun V hV ↦ disjoint_left.mpr fun _ hzV hzU ↦ (hLL_sub V hV hzV).1.2 hzU
    have hUR : ∀ V ∈ L_R, Disjoint U₀ V :=
      fun V hV ↦ disjoint_left.mpr fun _ hzU hzV ↦ (hLR_sub V hV hzV).1.2 hzU
    have hLR : ∀ V₁ ∈ L_L, ∀ V₂ ∈ L_R, Disjoint V₁ V₂ := fun V₁ hV₁ V₂ hV₂ ↦
      disjoint_ball_half_dist.mono ((hLL_sub V₁ hV₁).trans inter_subset_right)
        ((hLR_sub V₂ hV₂).trans inter_subset_right)
    let l : List (Set X) := L_L ++ [U₀] ++ L_R
    have hl_disj : l.Pairwise Disjoint := by
      dsimp only [l]; rw [List.append_assoc, List.pairwise_append]
      refine ⟨hLL_disj, List.pairwise_cons.mpr ⟨hUR, hLR_disj⟩, fun A hA B hB ↦ ?_⟩
      exact (List.mem_cons.mp hB).elim (· ▸ hLU A hA) (hLR A hA B)
    have hl_prop : ∀ V ∈ l, IsClopen V ∧ V.Nonempty ∧ V ∈ clopenBallFamily X (n + 1) := by
      intro V hV; simp only [l, List.mem_append, List.mem_singleton] at hV
      rcases hV with (hVL | rfl) | hVR <;>
        first | exact hLL_prop V hVL | exact ⟨hU₀_cl, ⟨a, hSU₀ harc.fst_mem⟩, hU₀_ball⟩ |
          exact hLR_prop V hVR
    have hl_cov : ∀ z : X, z ∈ W ↔ ∃ V ∈ l, z ∈ V := fun z ↦ ⟨fun hzW ↦ by
      by_cases hzU₀ : z ∈ U₀; · exact ⟨U₀, by simp [l], hzU₀⟩
      rcases hcov ⟨hzW, hzU₀⟩ with hza | hzb
      · obtain ⟨V, hV, hz⟩ := (hLL_cov z).mp ⟨⟨hzW, hzU₀⟩, hza⟩; exact ⟨V, by simp [l, hV], hz⟩
      · obtain ⟨V, hV, hz⟩ := (hLR_cov z).mp ⟨⟨hzW, hzU₀⟩, hzb⟩; exact ⟨V, by simp [l, hV], hz⟩,
      fun ⟨V, hV, hzV⟩ ↦ by
      simp only [l, List.mem_append, List.mem_singleton] at hV
      rcases hV with (hVL | rfl) | hVR <;>
        first | exact (hLL_sub V hVL hzV).1.1 | exact hU₀_W hzV | exact (hLR_sub V hVR hzV).1.1⟩
    refine ⟨l, hl_disj, hl_prop, hl_cov, fun C hC_core ↦ ?_⟩
    obtain rfl : C = C₀ :=
      Subtype.ext (ComponentSpace.ext ((IsClopenCore.unique hC_core hS_core).trans hC₀S.symm))
    refine ⟨U₀, by simp [l], hU₀_W, hC₀S ▸ hSU₀, fun V hV hVne ↦ ?_⟩
    simp only [l, List.mem_append, List.mem_singleton] at hV
    rcases hV with (hVL | rfl) | hVR
    · refine Or.inl ⟨(hLL_sub V hVL).trans inter_subset_right, fun x hxV y hyU₀ ↦ ?_⟩
      dsimp only [l]; rw [List.append_assoc, List.singleton_append,
        pieceIdx_append_of_mem ⟨V, hVL, hxV⟩,
        pieceIdx_append_of_notMem fun A hA hyA ↦ disjoint_left.mp (hLU A hA) hyA hyU₀,
        pieceIdx_cons_of_mem hyU₀, add_zero]; exact pieceIdx_lt_length ⟨V, hVL, hxV⟩
    · exact absurd rfl hVne
    · refine Or.inr ⟨(hLR_sub V hVR).trans inter_subset_right, fun x hxU₀ y hyV ↦ ?_⟩
      dsimp only [l]; rw [List.append_assoc, List.singleton_append,
        pieceIdx_append_of_notMem fun A hA hxA ↦ disjoint_left.mp (hLU A hA) hxA hxU₀,
        pieceIdx_cons_of_mem hxU₀, add_zero,
        pieceIdx_append_of_notMem fun A hA hyA ↦ disjoint_left.mp (hLR A hA V hVR) hyA hyV,
        pieceIdx_cons_of_notMem fun hyU₀ ↦ disjoint_left.mp (hUR V hVR) hyU₀ hyV]; omega
  · obtain ⟨P, hP_fin, hP_part, hP_sub⟩ :=
      exists_clopen_partition_subset_clopenBallFamily hX hW (Nat.succ_pos n)
    obtain ⟨l, hl_disj, hl_prop, hl_cov⟩ := exists_list_of_finite_partition hP_fin hP_part hP_sub
    exact ⟨l, hl_disj, hl_prop, hl_cov, fun C hC ↦ False.elim (hcore ⟨C.1.toSet, hC⟩)⟩

private lemma exists_oriented_clopen_tree {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (hX : HasArcOpenComponents X)
    (f : {C : ComponentSpace X // C.toSet.Nontrivial} → unitInterval → X)
    (hf_emb : ∀ C, Topology.IsEmbedding (f C)) (hf_rng : ∀ C, range (f C) = C.1.toSet) :
    ∃ L : ℕ → List (Set X),
      (∀ n, ∀ W ∈ L n, IsClopen W ∧ W.Nonempty) ∧ (∀ n, (L n).Pairwise Disjoint) ∧
      (∀ n, 0 < n → ∀ W ∈ L n, W ∈ clopenBallFamily X n) ∧ (∀ n (x : X), ∃ W ∈ L n, x ∈ W) ∧
      (∀ n (x y : X), pieceIdx x (L n) < pieceIdx y (L n) →
        pieceIdx x (L (n + 1)) < pieceIdx y (L (n + 1))) ∧
      (∀ n (W : Set X), W ∈ L (n + 1) → ∃ V ∈ L n, W ⊆ V) ∧
      (∀ n (C : {C : ComponentSpace X // C.toSet.Nontrivial}) (W : Set X),
        W ∈ L n → IsClopenCore W C.1.toSet →
        ∃ U₀ ∈ L (n + 1), U₀ ⊆ W ∧ C.1.toSet ⊆ U₀ ∧
          ∀ V ∈ L (n + 1), V ⊆ W → V ≠ U₀ →
            ((V ⊆ Metric.ball (f C 0) (dist (f C 0) (f C 1) / 2) ∧
              ∀ x ∈ V, ∀ y ∈ U₀, pieceIdx x (L (n + 1)) < pieceIdx y (L (n + 1))) ∨
             (V ⊆ Metric.ball (f C 1) (dist (f C 0) (f C 1) / 2) ∧
              ∀ x ∈ U₀, ∀ y ∈ V, pieceIdx x (L (n + 1)) < pieceIdx y (L (n + 1))))) := by
  classical
  let ch : ℕ → Set X → List (Set X) := fun n W ↦
    if hW : IsClopen W then Classical.choose (exists_children_list hX f hf_emb hf_rng n W hW)
    else []
  have ch_spec : ∀ n W (hW : IsClopen W), (ch n W).Pairwise Disjoint ∧
      (∀ V ∈ ch n W, IsClopen V ∧ V.Nonempty ∧ V ∈ clopenBallFamily X (n + 1)) ∧
      (∀ z : X, z ∈ W ↔ ∃ V ∈ ch n W, z ∈ V) ∧
      (∀ C : {C : ComponentSpace X // C.toSet.Nontrivial}, IsClopenCore W C.1.toSet →
        ∃ U₀ ∈ ch n W, U₀ ⊆ W ∧ C.1.toSet ⊆ U₀ ∧ ∀ V ∈ ch n W, V ≠ U₀ →
          ((V ⊆ Metric.ball (f C 0) (dist (f C 0) (f C 1) / 2) ∧
            ∀ x ∈ V, ∀ y ∈ U₀, pieceIdx x (ch n W) < pieceIdx y (ch n W)) ∨
           (V ⊆ Metric.ball (f C 1) (dist (f C 0) (f C 1) / 2) ∧
            ∀ x ∈ U₀, ∀ y ∈ V, pieceIdx x (ch n W) < pieceIdx y (ch n W)))) := fun n W hW ↦ by
    dsimp only [ch]; split_ifs
    exact Classical.choose_spec (exists_children_list hX f hf_emb hf_rng n W hW)
  let L : ℕ → List (Set X) := Nat.rec [univ] fun n cur ↦ cur.flatMap (ch n)
  have hbase : ∀ n : ℕ, (∀ W ∈ L n, IsClopen W ∧ W.Nonempty) ∧ (L n).Pairwise Disjoint ∧
      (0 < n → ∀ W ∈ L n, W ∈ clopenBallFamily X n) ∧ (∀ x : X, ∃ W ∈ L n, x ∈ W) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun W hW ↦ (List.mem_singleton.mp hW) ▸ ⟨isClopen_univ, univ_nonempty⟩,
        List.pairwise_singleton _ _, fun hn ↦ absurd hn (lt_irrefl 0),
        fun x ↦ ⟨univ, List.mem_singleton.mpr rfl, mem_univ x⟩⟩
    | succ k ih =>
      rcases ih with ⟨ih_cl, ih_disj, -, ih_cov⟩
      have hsub : ∀ W ∈ L k, ∀ V ∈ ch k W, V ⊆ W := fun W hW V hV z hz ↦
        ((ch_spec k W (ih_cl W hW).1).2.2.1 z).mpr ⟨V, hV, hz⟩
      refine ⟨fun V hV ↦ ?_, pairwise_disjoint_flatMap (ch k)
          (fun W hW ↦ (ch_spec k W (ih_cl W hW).1).1) hsub ih_disj, fun _ V hV ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨W, hWk, hVW⟩ := List.mem_flatMap.mp hV
        have hp := (ch_spec k W (ih_cl W hWk).1).2.1 V hVW; exact ⟨hp.1, hp.2.1⟩
      · obtain ⟨W, hWk, hVW⟩ := List.mem_flatMap.mp hV
        exact ((ch_spec k W (ih_cl W hWk).1).2.1 V hVW).2.2
      · obtain ⟨W, hWk, hxW⟩ := ih_cov x
        obtain ⟨V, hVW, hxV⟩ := ((ch_spec k W (ih_cl W hWk).1).2.2.1 x).mp hxW
        exact ⟨V, List.mem_flatMap.mpr ⟨W, hWk, hVW⟩, hxV⟩
  refine ⟨L, fun n ↦ (hbase n).1, fun n ↦ (hbase n).2.1, fun n ↦ (hbase n).2.2.1,
    fun n ↦ (hbase n).2.2.2, fun n x y hlt ↦ ?_, fun n W hW ↦ ?_, fun n C W hW hcore ↦ ?_⟩
  · exact pieceIdx_flatMap_lt_of_lt (ch n)
      (fun W hW z hz ↦ ((ch_spec n W ((hbase n).1 W hW).1).2.2.1 z).mp hz)
      (fun W hW V hV z hz ↦ ((ch_spec n W ((hbase n).1 W hW).1).2.2.1 z).mpr ⟨V, hV, hz⟩)
      ((hbase n).2.2.2 x) ((hbase n).2.2.2 y) hlt
  · obtain ⟨V, hVn, hWV⟩ := List.mem_flatMap.mp hW
    exact ⟨V, hVn, fun z hz ↦ ((ch_spec n V ((hbase n).1 V hVn).1).2.2.1 z).mpr ⟨W, hWV, hz⟩⟩
  · have hcl := (hbase n).1; have hdisj := (hbase n).2.1
    obtain ⟨U₀, hU₀_ch, hU₀W, hSU₀, hch⟩ := (ch_spec n W (hcl W hW).1).2.2.2 C hcore
    refine ⟨U₀, List.mem_flatMap.mpr ⟨W, hW, hU₀_ch⟩, hU₀W, hSU₀, fun V hV hVW hVne ↦ ?_⟩
    obtain ⟨W', hW'n, hVW'⟩ := List.mem_flatMap.mp hV
    have hW_eq : W' = W := by
      by_contra hne; obtain ⟨z, hzV⟩ := ((hbase (n + 1)).1 V hV).2
      exact disjoint_left.mp (disjoint_of_pairwise_of_ne hdisj hW'n hW hne)
        (((ch_spec n W' (hcl W' hW'n).1).2.2.1 z).mpr ⟨V, hVW', hzV⟩) (hVW hzV)
    rw [hW_eq] at hVW'
    have hcov_ch : ∀ A ∈ L n, ∀ z, z ∈ A → ∃ B ∈ ch n A, z ∈ B :=
      fun A hA z hz ↦ ((ch_spec n A (hcl A hA).1).2.2.1 z).mp hz
    have hsub_ch : ∀ A ∈ L n, ∀ B ∈ ch n A, B ⊆ A :=
      fun A hA B hB z hz ↦ ((ch_spec n A (hcl A hA).1).2.2.1 z).mpr ⟨B, hB, hz⟩
    rcases hch V hVW' hVne with ⟨hball, hlt⟩ | ⟨hball, hlt⟩
    · exact Or.inl ⟨hball, fun x hxV y hyU₀ ↦ pieceIdx_flatMap_lt_of_mem (ch n) hcov_ch hsub_ch
        hdisj hW (hsub_ch W hW V hVW' hxV) (hU₀W hyU₀) (hlt x hxV y hyU₀)⟩
    · exact Or.inr ⟨hball, fun x hxU₀ y hyV ↦ pieceIdx_flatMap_lt_of_mem (ch n) hcov_ch hsub_ch
        hdisj hW (hU₀W hxU₀) (hsub_ch W hW V hVW' hyV) (hlt x hxU₀ y hyV)⟩

private lemma exists_continuous_strictMono_real_of_compact_orderTopology (Z : Type*)
    [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z]
    [CompactSpace Z] [SecondCountableTopology Z] :
    ∃ g : Z → ℝ, Continuous g ∧ StrictMono g := by
  classical
  by_cases hne : IsEmpty Z
  · exact ⟨fun _ ↦ 0, continuous_const, fun x _ ↦ (IsEmpty.false x).elim⟩
  rw [not_isEmpty_iff] at hne; have : Nonempty Z := hne
  let J : Set Z := {u : Z | IsOpen (Iic u)}
  have hJ_count : J.Countable := by
    have hB_ex : ∀ u : Z, ∃ b ∈ countableBasis Z, u ∈ J → u ∈ b ∧ b ⊆ Iic u := fun u ↦ by
      by_cases hu : u ∈ J
      · obtain ⟨b, hbB, hub, hbu⟩ :=
          (isBasis_countableBasis Z).exists_subset_of_mem_open (mem_Iic.mpr le_rfl) hu
        exact ⟨b, hbB, fun _ ↦ ⟨hub, hbu⟩⟩
      · obtain ⟨b, hbB, _⟩ :=
          (isBasis_countableBasis Z).exists_subset_of_mem_open (mem_univ u) isOpen_univ
        exact ⟨b, hbB, fun h ↦ False.elim (hu h)⟩
    choose B hB_mem hB_spec using hB_ex
    refine MapsTo.countable_of_injOn (fun u _ ↦ hB_mem u) (fun u₁ hu₁ u₂ hu₂ heq ↦ le_antisymm
      ((hB_spec u₂ hu₂).2 (heq ▸ (hB_spec u₁ hu₁).1))
      ((hB_spec u₁ hu₁).2 (heq.symm ▸ (hB_spec u₂ hu₂).1))) (countable_countableBasis Z)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Z
  let ι := ↥J ⊕ {p : ↥D × ↥D // p.1.1 < p.2.1}
  have : Countable ↥J := hJ_count.to_subtype; have : Countable ↥D := hD_count.to_subtype
  have : Countable ι := inferInstance; obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  have hpair_ex : ∀ p : {p : ↥D × ↥D // p.1.1 < p.2.1}, ∃ f : Z → ℝ, Continuous f ∧ Monotone f ∧
      (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ Iic p.1.1.1, f z = 0) ∧
      (∀ z ∈ Ici p.1.2.1, f z = 1) := fun p ↦
    Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc isClosed_Iic
      (fun _ _ h ↦ h.trans) isClosed_Ici (fun _ _ h1 h2 ↦ h2.trans h1)
      (disjoint_left.mpr fun _ hz1 hz2 ↦ p.2.not_ge (hz2.trans hz1))
  choose fp hfp_cont hfp_mono hfp_rng hfp_zero hfp_one using hpair_ex
  let φ : ι → Z → ℝ := fun i ↦ match i with
    | Sum.inl u => fun z ↦ if z ≤ u.1 then 0 else 1
    | Sum.inr p => fp p
  have hφ_cont : ∀ i : ι, Continuous (φ i) := by
    rintro (u | p)
    · rw [continuous_def]; intro s _
      have heq : (fun z ↦ if z ≤ u.1 then (0 : ℝ) else 1) ⁻¹' s =
          (if (0 : ℝ) ∈ s then Iic u.1 else ∅) ∪ (if (1 : ℝ) ∈ s then (Iic u.1)ᶜ else ∅) := by
        ext z; by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
          by_cases hz : z ≤ u.1 <;> simp [h0, h1, hz, lt_iff_not_ge]
      rw [heq]; exact IsOpen.union (by split_ifs <;> first | exact u.2 | exact isOpen_empty)
        (by split_ifs <;> first | exact isClosed_Iic.isOpen_compl | exact isOpen_empty)
    · exact hfp_cont p
  have hφ_mono : ∀ i : ι, Monotone (φ i) := fun i x y hxy ↦ match i with
    | Sum.inl u => by dsimp only [φ]; split_ifs with hx hy hy <;>
        first | exact le_rfl | exact zero_le_one | exact absurd (hxy.trans hy) hx
    | Sum.inr p => hfp_mono p hxy
  have hφ_rng : ∀ i : ι, ∀ z : Z, φ i z ∈ Icc (0 : ℝ) 1 := fun i z ↦ match i with
    | Sum.inl u => by dsimp only [φ]; split_ifs <;> norm_num
    | Sum.inr p => hfp_rng p z
  let w : ι → ℝ := fun i ↦ (1 / 2 : ℝ) ^ enc i
  have hw_sum : Summable w := summable_geometric_two.comp_injective henc
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ pow_pos (by norm_num) _
  refine ⟨fun z ↦ ∑' i : ι, w i * φ i z, ?_, fun z₁ z₂ hz ↦ ?_⟩
  · refine continuous_tsum (fun i ↦ continuous_const.mul (hφ_cont i)) hw_sum fun i z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos i), abs_of_nonneg (hφ_rng i z).1]
    exact mul_le_of_le_one_right (hw_pos i).le (hφ_rng i z).2
  · have hsum : ∀ z : Z, Summable (fun i : ι ↦ w i * φ i z) := fun z ↦
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_pos i).le (hφ_rng i z).1)
        (fun i ↦ mul_le_of_le_one_right (hw_pos i).le (hφ_rng i z).2) hw_sum
    have hsep : ∃ i : ι, φ i z₁ < φ i z₂ := by
      by_cases hJ_ex : ∃ u ∈ J, z₁ ≤ u ∧ u < z₂
      · obtain ⟨u, huJ, h1, h2⟩ := hJ_ex
        exact ⟨Sum.inl ⟨u, huJ⟩, by simp only [φ, h1, ↓reduceIte, h2.not_ge]; exact zero_lt_one⟩
      · have hIoo_ne : ∀ a b : Z, a < b → z₁ ≤ a → b ≤ z₂ → (Ioo a b).Nonempty := by
          intro a b hab hza hbz; by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have heq : Iic a = Iio b := ext fun z ↦ ⟨fun h ↦ h.trans_lt hab,
            fun h ↦ not_lt.mp fun h' ↦ show z ∈ (∅ : Set Z) from hemp ▸ ⟨h', h⟩⟩
          exact hJ_ex ⟨a, show IsOpen (Iic a) by rw [heq]; exact isOpen_Iio, hza, hab.trans_le hbz⟩
        obtain ⟨d₁, hd₁, hd₁D⟩ :=
          hD_dense.inter_open_nonempty _ isOpen_Ioo (hIoo_ne z₁ z₂ hz le_rfl le_rfl)
        obtain ⟨d₂, hd₂, hd₂D⟩ :=
          hD_dense.inter_open_nonempty _ isOpen_Ioo (hIoo_ne d₁ z₂ hd₁.2 hd₁.1.le le_rfl)
        let p : {p : ↥D × ↥D // p.1.1 < p.2.1} := ⟨(⟨d₁, hd₁D⟩, ⟨d₂, hd₂D⟩), hd₂.1⟩
        refine ⟨Sum.inr p, ?_⟩
        dsimp only [φ]; rw [hfp_zero p z₁ hd₁.1.le, hfp_one p z₂ hd₂.2.le]; exact zero_lt_one
    obtain ⟨i₀, hi₀⟩ := hsep
    exact (hsum z₁).tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hφ_mono i hz.le) (hw_pos i).le)
      (mul_lt_mul_of_pos_left hi₀ (hw_pos i₀)) (hsum z₂)

private structure OrderedX (X : Type*) where
  val : X

/-- **Oriented Kline--Moore Embedding Theorem**: every compact metric space $X$ satisfying
condition $(\star)$ admits a topological embedding $\varphi : X \to \mathbb{R}$ whose restriction
to every prescribed arc parameterization $f_C : [0, 1] \to C$ of a nontrivial connected component
$C \subseteq X$ is strictly increasing. -/
theorem exists_isEmbedding_real_strictMono_of_hasArcOpenComponents {X : Type*}
    [MetricSpace X] [CompactSpace X] (hX : HasArcOpenComponents X)
    (f : {C : ComponentSpace X // C.toSet.Nontrivial} → unitInterval → X)
    (hf_emb : ∀ C, Topology.IsEmbedding (f C))
    (hf_rng : ∀ C, range (f C) = C.1.toSet) :
    ∃ φ : X → ℝ, Topology.IsEmbedding φ ∧ ∀ C, StrictMono (φ ∘ f C) := by
  classical
  by_cases hne : IsEmpty X
  · refine ⟨fun x ↦ (hne.false x).elim, ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ by
      rw [eq_univ_of_forall (s := s) fun x ↦ (hne.false x).elim]
      exact ⟨fun _ ↦ ⟨univ, isOpen_univ, rfl⟩, fun _ ↦ isOpen_univ⟩⟩,
      fun x _ _ ↦ (hne.false x).elim⟩, fun C ↦
      have ⟨x, _⟩ := C.1.exists_eq_connectedComponent; (hne.false x).elim⟩
  rw [not_isEmpty_iff] at hne; have : Nonempty X := hne
  obtain ⟨L, hL_cl, hL_disj, hL_ball, hL_cov, hL_mono, hL_ref, hL_core⟩ :=
    exists_oriented_clopen_tree hX f hf_emb hf_rng
  have hcomp_idx : ∀ {x y : X}, connectedComponent x = connectedComponent y →
      ∀ n, pieceIdx x (L n) = pieceIdx y (L n) := fun {x y} hcc n ↦
    (pieceIdx_eq_of_mem (hL_disj n) (pieceIdx_lt_length (hL_cov n x))
      ((hL_cl n _ (List.getElem_mem _)).1.connectedComponent_subset
        (getElem_pieceIdx (hL_cov n x)) (hcc.symm ▸ mem_connectedComponent))).symm
  have hmono_le : ∀ {n m : ℕ} {x y : X}, n ≤ m →
      pieceIdx x (L n) < pieceIdx y (L n) → pieceIdx x (L m) < pieceIdx y (L m) := by
    intro n m x y hnm hlt; induction m, hnm using Nat.le_induction with
    | base => exact hlt | succ k _ ih => exact hL_mono k x y ih
  have hsep_comp : ∀ {x y : X}, connectedComponent x ≠ connectedComponent y →
      ∃ n : ℕ, pieceIdx x (L n) ≠ pieceIdx y (L n) := fun {x y} hcc ↦ by
    by_contra hall; push Not at hall
    let V : ℕ → Set X := fun n ↦ (L n)[pieceIdx x (L n)]'(pieceIdx_lt_length (hL_cov n x))
    have hS_eq : connectedComponent x = ⋂ (n : ℕ) (_ : 0 < n), V n :=
      connectedComponent_eq_iInter_of_mem_isRefinement (P := fun n ↦ {W | W ∈ L n})
        (fun n hn ↦ Topology.IsRefinement.of_subset (hL_ball n hn)) (fun n _ ↦ List.getElem_mem _)
        fun n _ ↦ (hL_cl n _ (List.getElem_mem _)).1.connectedComponent_subset
          (getElem_pieceIdx (hL_cov n x))
    exact hcc (connectedComponent_eq (hS_eq ▸ mem_iInter.mpr fun n ↦ mem_iInter.mpr fun _ ↦
      by simpa [V, hall n] using getElem_pieceIdx (hL_cov n y)))
  let lt_raw : X → X → Prop := fun x y ↦
    (∃ n : ℕ, pieceIdx x (L n) < pieceIdx y (L n)) ∨ (connectedComponent x = connectedComponent y ∧
      ∃ (C : {C : ComponentSpace X // C.toSet.Nontrivial}) (tx ty : unitInterval),
        f C tx = x ∧ f C ty = y ∧ tx < ty)
  have hlt_irrefl : ∀ x : X, ¬ lt_raw x x := by
    rintro x (⟨n, hlt⟩ | ⟨_, C, tx, ty, hx, hy, htxy⟩)
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ (((hf_emb C).injective (hx.trans hy.symm)) ▸ htxy)
  have hlt_trans : ∀ {x y z : X}, lt_raw x y → lt_raw y z → lt_raw x z := by
    rintro x y z (⟨n, hxy⟩ | ⟨hcc₁, C₁, tx, ty, hx, hy1, htxy⟩)
        (⟨m, hyz⟩ | ⟨hcc₂, C₂, ty', tz, hy2, hz, htyz⟩)
    · exact Or.inl ⟨max n m,
        (hmono_le (le_max_left n m) hxy).trans (hmono_le (le_max_right n m) hyz)⟩
    · exact Or.inl ⟨n, by rwa [← hcomp_idx hcc₂ n]⟩
    · exact Or.inl ⟨m, by rwa [hcomp_idx hcc₁ m]⟩
    · have hC_eq : C₁ = C₂ := by
        obtain ⟨u₁, hu₁⟩ := C₁.1.exists_eq_connectedComponent
        obtain ⟨u₂, hu₂⟩ := C₂.1.exists_eq_connectedComponent
        exact Subtype.ext (ComponentSpace.ext (by
          rw [hu₁, connectedComponent_eq (hu₁ ▸ (hf_rng C₁ ▸ mem_range.mpr ⟨tx, hx⟩)), hcc₁,
            ← connectedComponent_eq (hu₂ ▸ (hf_rng C₂ ▸ mem_range.mpr ⟨ty', hy2⟩)), ← hu₂]))
      subst hC_eq; exact Or.inr ⟨hcc₁.trans hcc₂, C₁, tx, tz, hx, hz,
        htxy.trans (((hf_emb C₁).injective (hy1.trans hy2.symm)) ▸ htyz)⟩
  have hlt_trich : ∀ x y : X, lt_raw x y ∨ x = y ∨ lt_raw y x := fun x y ↦ by
    by_cases hcc : connectedComponent x = connectedComponent y
    · by_cases hnt : (connectedComponent x).Nontrivial
      · let C : {C : ComponentSpace X // C.toSet.Nontrivial} :=
          ⟨ComponentSpace.ofPoint x, by simpa using hnt⟩
        have hCS : C.1.toSet = connectedComponent x := ComponentSpace.toSet_ofPoint x
        obtain ⟨tx, htx⟩ := mem_range.mp ((hf_rng C).symm ▸ hCS.symm ▸ mem_connectedComponent)
        obtain ⟨ty, hty⟩ := mem_range.mp
          ((hf_rng C).symm ▸ hCS.symm ▸ (hcc.symm ▸ mem_connectedComponent))
        rcases lt_trichotomy tx ty with hlt | rfl | hgt
        · exact Or.inl (Or.inr ⟨hcc, C, tx, ty, htx, hty, hlt⟩)
        · exact Or.inr (Or.inl (htx.symm.trans hty))
        · exact Or.inr (Or.inr (Or.inr ⟨hcc.symm, C, ty, tx, hty, htx, hgt⟩))
      · exact Or.inr (Or.inl (by_contra fun hne ↦
          hnt ⟨x, mem_connectedComponent, y, hcc ▸ mem_connectedComponent, hne⟩))
    · obtain ⟨n, hne⟩ := hsep_comp hcc
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl (Or.inl ⟨n, h⟩))
        (fun h ↦ Or.inr (Or.inr (Or.inl ⟨n, h⟩)))
  let : LinearOrder (OrderedX X) :=
    { le := fun a b ↦ lt_raw a.val b.val ∨ a = b, lt := fun a b ↦ lt_raw a.val b.val
      le_refl := fun _ ↦ Or.inr rfl
      le_trans := by
        rintro a b c (hab | rfl) (hbc | rfl) <;>
          first | exact Or.inl (hlt_trans hab hbc) | exact Or.inl hab | exact Or.inl hbc |
            exact Or.inr rfl
      lt_iff_le_not_ge := fun a b ↦ ⟨fun hab ↦ ⟨Or.inl hab, by
          rintro (hba | rfl) <;>
            first | exact hlt_irrefl _ (hlt_trans hab hba) | exact hlt_irrefl _ hab⟩,
        fun ⟨hab, hnot⟩ ↦ hab.resolve_right fun heq ↦ hnot (heq ▸ Or.inr rfl)⟩
      le_antisymm := by
        rintro a b (hab | heq) (hba | heq') <;>
          first | exact False.elim (hlt_irrefl _ (hlt_trans hab hba)) |
            exact heq'.symm | exact heq
      le_total := fun a b ↦ (hlt_trich a.val b.val).elim (fun h ↦ Or.inl (Or.inl h))
        fun h ↦ h.elim (fun heq ↦ Or.inl (Or.inr (congrArg OrderedX.mk heq)))
          (fun h ↦ Or.inr (Or.inl h))
      toDecidableLE := Classical.decRel _ }
  let : TopologicalSpace (OrderedX X) := Preorder.topology (OrderedX X)
  have : OrderTopology (OrderedX X) := ⟨rfl⟩
  let toOrd : X → OrderedX X := OrderedX.mk
  have hopen_piece : ∀ cond : ℕ → ℕ → Prop,
      IsOpen {x : X | ∃ n : ℕ, cond n (pieceIdx x (L n))} := fun cond ↦ by
    have heq : {x : X | ∃ n : ℕ, cond n (pieceIdx x (L n))} =
        ⋃ (n : ℕ) (j : Fin (L n).length) (_ : cond n j.1), (L n)[j.1] := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, ⟨pieceIdx x (L n), pieceIdx_lt_length (hL_cov n x)⟩, hn,
          getElem_pieceIdx (hL_cov n x)⟩,
        fun ⟨n, j, hj, hxj⟩ ↦ ⟨n, by rwa [pieceIdx_eq_of_mem (hL_disj n) j.2 hxj]⟩⟩
    rw [heq]; exact isOpen_iUnion fun n ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
      (hL_cl n _ (List.getElem_mem j.2)).1.isOpen
  have hopen_gt : ∀ x₀ : X, IsOpen {x : X | ∃ n, pieceIdx x₀ (L n) < pieceIdx x (L n)} :=
    fun x₀ ↦ hopen_piece (fun n k ↦ pieceIdx x₀ (L n) < k)
  have hopen_lt : ∀ x₀ : X, IsOpen {x : X | ∃ n, pieceIdx x (L n) < pieceIdx x₀ (L n)} :=
    fun x₀ ↦ hopen_piece (fun n k ↦ k < pieceIdx x₀ (L n))
  have hcont : Continuous toOrd := by
    rw [OrderTopology.continuous_iff]; rintro ⟨x₀⟩
    change IsOpen {x : X | lt_raw x₀ x} ∧ IsOpen {x : X | lt_raw x x₀}
    by_cases hnt : (connectedComponent x₀).Nontrivial
    · let C : {C : ComponentSpace X // C.toSet.Nontrivial} :=
        ⟨ComponentSpace.ofPoint x₀, by simpa using hnt⟩
      have hCS : C.1.toSet = connectedComponent x₀ := ComponentSpace.toSet_ofPoint x₀
      obtain ⟨t₀, ht₀⟩ := mem_range.mp ((hf_rng C).symm ▸ hCS.symm ▸ mem_connectedComponent)
      have hC_uniq : ∀ {C' : {C : ComponentSpace X // C.toSet.Nontrivial}},
          x₀ ∈ C'.1.toSet → C' = C := fun {C'} hxC' ↦ by
        obtain ⟨u, hu⟩ := C'.1.exists_eq_connectedComponent
        exact Subtype.ext (ComponentSpace.ext
          (by rw [hu, connectedComponent_eq (hu ▸ hxC'), ← hCS]))
      have hopen_arc : IsOpen (C.1.toSet \ {f C 0, f C 1}) := by
        obtain ⟨_, hopen_int⟩ := hX x₀ hnt
        have harc_C : IsArcBetween C.1.toSet (f C 0) (f C 1) := ⟨f C, hf_emb C, hf_rng C, rfl, rfl⟩
        rw [← harc_C.subEndPoints_eq, ← arcOpenInterior_def, hCS]; exact hopen_int
      have hopen_Ioo_img : ∀ s t : unitInterval, IsOpen (f C '' Ioo s t) := fun s t ↦ by
        obtain ⟨U, hU_open, hU_pre⟩ := (hf_emb C).isOpen_iff.mp (isOpen_Ioo (a := s) (b := t))
        have heq : f C '' Ioo s t = U ∩ (C.1.toSet \ {f C 0, f C 1}) := by
          ext y; simp only [mem_image, mem_Ioo, mem_inter_iff, Set.mem_sdiff, mem_insert_iff,
            mem_singleton_iff, not_or]
          refine ⟨?_, fun ⟨hyU, hyC, _⟩ ↦ ?_⟩
          · rintro ⟨u, ⟨hsu, hut⟩, rfl⟩
            exact ⟨by change u ∈ f C ⁻¹' U; rw [hU_pre]; exact ⟨hsu, hut⟩,
              (hf_rng C) ▸ mem_range_self u,
              fun h ↦ (lt_of_le_of_lt unitInterval.nonneg' hsu).ne' ((hf_emb C).injective h),
              fun h ↦ (lt_of_lt_of_le hut unitInterval.le_one').ne ((hf_emb C).injective h)⟩
          · obtain ⟨u, rfl⟩ := (hf_rng C).symm ▸ hyC
            exact ⟨u, by change u ∈ Ioo s t; rw [← hU_pre]; exact hyU, rfl⟩
        rw [heq]; exact hU_open.inter hopen_arc
      let a₀ := f C 0; let b₀ := f C 1
      have harc_C : IsArcBetween C.1.toSet a₀ b₀ := ⟨f C, hf_emb C, hf_rng C, rfl, rfl⟩
      have hhalf : 0 < dist a₀ b₀ / 2 := div_pos (dist_pos.mpr harc_C.ne) (by norm_num)
      let W : ℕ → Set X := fun n ↦ (L n)[pieceIdx x₀ (L n)]'(pieceIdx_lt_length (hL_cov n x₀))
      have hW_mem : ∀ n, W n ∈ L n := fun _ ↦ List.getElem_mem _
      have hW_cl : ∀ n, IsClopen (W n) := fun n ↦ (hL_cl n _ (hW_mem n)).1
      have hW_sub : ∀ n, C.1.toSet ⊆ W n := fun n ↦ by
        rw [hCS]; exact (hW_cl n).connectedComponent_subset (getElem_pieceIdx (hL_cov n x₀))
      have hW_anti : ∀ n, W (n + 1) ⊆ W n := fun n ↦ by
        obtain ⟨V, hVn, hWV⟩ := hL_ref n (W (n + 1)) (hW_mem (n + 1))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hVn
        simpa [W, pieceIdx_eq_of_mem (hL_disj n) hi (hWV (getElem_pieceIdx (hL_cov (n + 1) x₀)))]
          using hWV
      have hW_anti_le : ∀ {m n : ℕ}, m ≤ n → W n ⊆ W m := fun {m n} hmn ↦ by
        induction n, hmn using Nat.le_induction with
        | base => exact Subset.rfl | succ k _ ih => exact (hW_anti k).trans ih
      have hS_iInter : C.1.toSet = ⋂ (n : ℕ) (_ : 0 < n), W n := hCS ▸
        connectedComponent_eq_iInter_of_mem_isRefinement (P := fun n ↦ {V | V ∈ L n})
          (fun n hn ↦ Topology.IsRefinement.of_subset (hL_ball n hn))
          (fun n _ ↦ hW_mem n) (fun n _ ↦ hCS ▸ hW_sub n)
      have hN_ex : ∃ N : ℕ, 0 < N ∧ W N ⊆ bStar C.1.toSet (dist a₀ b₀ / 2) := by
        obtain ⟨t, ht_cov⟩ := (isOpen_bStar _ _).isClosed_compl.isCompact.elim_finite_subcover
          (fun n : {n : ℕ // 0 < n} ↦ (W n.1)ᶜ) (fun n ↦ (hW_cl n.1).isClosed.isOpen_compl)
          fun z hzU ↦ by
            have hzS : z ∉ C.1.toSet := fun hz ↦ hzU (subset_bStar hhalf hz)
            simp only [hS_iInter, mem_iInter, not_forall] at hzS
            obtain ⟨n, hn, hzn⟩ := hzS; exact mem_iUnion.mpr ⟨⟨n, hn⟩, hzn⟩
        refine ⟨max 1 (t.sup fun n ↦ n.1), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
          fun z hzWN ↦ by_contra fun hzU ↦ ?_⟩
        obtain ⟨n, hn_t, hzn⟩ := mem_iUnion₂.mp (ht_cov hzU)
        exact hzn (hW_anti_le ((Finset.le_sup hn_t).trans (le_max_right _ _)) hzWN)
      obtain ⟨N, -, hWN_bStar⟩ := hN_ex
      have hW_core : ∀ n, N ≤ n → IsClopenCore (W n) C.1.toSet := fun n hn ↦
        ⟨hW_cl n, ⟨x₀, hCS⟩, a₀, b₀, harc_C, hopen_arc, hW_sub n, (hW_anti_le hn).trans hWN_bStar⟩
      have hU₀_eq : ∀ n, ∀ U₀ ∈ L (n + 1), C.1.toSet ⊆ U₀ → U₀ = W (n + 1) := by
        intro n U₀ hU₀_mem hSU₀; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU₀_mem
        simp [W, pieceIdx_eq_of_mem (hL_disj (n + 1)) hi (hSU₀ (hCS ▸ mem_connectedComponent))]
      have h_off_arc : ∀ {x : X}, x ∈ W N → x ∉ C.1.toSet → ∃ n : ℕ, ∃ V ∈ L (n + 1), x ∈ V ∧
          ((V ⊆ Metric.ball a₀ (dist a₀ b₀ / 2) ∧
              pieceIdx x (L (n + 1)) < pieceIdx x₀ (L (n + 1))) ∨
           (V ⊆ Metric.ball b₀ (dist a₀ b₀ / 2) ∧
              pieceIdx x₀ (L (n + 1)) < pieceIdx x (L (n + 1)))) := fun {x} hxWN hxS ↦ by
        have hxm_ex : ∃ m : ℕ, N ≤ m ∧ x ∉ W m := by
          by_contra hall; push Not at hall; apply hxS
          rw [hS_iInter, mem_iInter]; intro m; rw [mem_iInter]; intro _
          exact if hmN : N ≤ m then hall m hmN else hW_anti_le (Nat.le_of_not_ge hmN) hxWN
        set m := Nat.find hxm_ex; have hm_spec : N ≤ m ∧ x ∉ W m := Nat.find_spec hxm_ex
        have hm_gt : N < m := lt_of_le_of_ne hm_spec.1 (fun heq ↦ hm_spec.2 (by rwa [← heq]))
        obtain ⟨n, hn_eq⟩ :=
          Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le N) hm_gt))
        have hN_le_n : N ≤ n := Nat.lt_succ_iff.mp (hn_eq ▸ hm_gt)
        have hxWn : x ∈ W n := by
          by_contra hnot; have := Nat.find_min' hxm_ex ⟨hN_le_n, hnot⟩; omega
        obtain ⟨U₀, hU₀_mem, -, hSU₀, hch⟩ := hL_core n C (W n) (hW_mem n) (hW_core n hN_le_n)
        have hU₀_W : U₀ = W (n + 1) := hU₀_eq n U₀ hU₀_mem hSU₀
        let V := (L (n + 1))[pieceIdx x (L (n + 1))]'(pieceIdx_lt_length (hL_cov (n + 1) x))
        have hV_mem : V ∈ L (n + 1) := List.getElem_mem _
        have hxV : x ∈ V := getElem_pieceIdx (hL_cov (n + 1) x)
        have hV_sub : V ⊆ W n := by
          obtain ⟨W', hW'n, hVW'⟩ := hL_ref n V hV_mem
          have hW_eq : W' = W n := by
            by_contra hne'; exact disjoint_left.mp (disjoint_of_pairwise_of_ne (hL_disj n) hW'n
              (hW_mem n) hne') (hVW' hxV) hxWn
          exact hW_eq ▸ hVW'
        have hx_notW : x ∉ W (n + 1) := by rw [← Nat.succ_eq_add_one, ← hn_eq]; exact hm_spec.2
        rw [hU₀_W] at hch
        have hx₀W : x₀ ∈ W (n + 1) := hW_sub (n + 1) (hCS ▸ mem_connectedComponent)
        rcases hch V hV_mem hV_sub (fun heq ↦ hx_notW (heq ▸ hxV)) with ⟨hA, hlt⟩ | ⟨hB, hgt⟩
        · exact ⟨n, V, hV_mem, hxV, Or.inl ⟨hA, hlt x hxV x₀ hx₀W⟩⟩
        · exact ⟨n, V, hV_mem, hxV, Or.inr ⟨hB, hgt x₀ hx₀W x hxV⟩⟩
      have hgt_open : IsOpen {x : X | lt_raw x₀ x} := by
        by_cases ht1 : t₀ = 1
        · have heq : {x : X | lt_raw x₀ x} =
              {x : X | ∃ n, pieceIdx x₀ (L n) < pieceIdx x (L n)} := by
            ext x; refine ⟨?_, Or.inl⟩; rintro (h | ⟨_, C', tx, ty, hx, _, htxy⟩); · exact h
            obtain rfl := hC_uniq (hf_rng C' ▸ mem_range.mpr ⟨tx, hx⟩)
            have htx1 : tx = 1 := ((hf_emb C).injective (hx.trans ht₀.symm)).trans ht1
            exact absurd (htx1 ▸ htxy) (not_lt_of_ge unitInterval.le_one')
          rw [heq]; exact hopen_gt x₀
        · have ht₀_lt : t₀ < 1 := unitInterval.lt_one_iff_ne_one.mpr ht1
          let V_R : Set X := (W N ∩ Metric.ball b₀ (dist a₀ b₀ / 2)) \ f C '' Icc 0 t₀
          have hVR_open : IsOpen V_R := ((hW_cl N).isOpen.inter Metric.isOpen_ball).sdiff
            (isCompact_Icc.image (hf_emb C).continuous).isClosed
          have heq : {x : X | lt_raw x₀ x} =
              V_R ∪ f C '' Ioo t₀ 1 ∪ {x : X | ∃ n, pieceIdx x₀ (L n) < pieceIdx x (L n)} := by
            ext x; simp only [mem_ofPred_eq, mem_union]; constructor
            · rintro (h | ⟨_, C', tx, ty, hx, hy, htxy⟩); · exact Or.inr h
              obtain rfl := hC_uniq (hf_rng C' ▸ mem_range.mpr ⟨tx, hx⟩)
              obtain rfl : tx = t₀ := (hf_emb C).injective (hx.trans ht₀.symm)
              by_cases hty1 : ty = 1
              · refine Or.inl (Or.inl ⟨⟨hW_sub N (hf_rng C ▸ mem_range.mpr ⟨ty, hy⟩),
                  by rw [← hy, hty1]; exact Metric.mem_ball_self hhalf⟩,
                  fun ⟨t, ⟨_, htt₀⟩, ht_eq⟩ ↦ ht₀_lt.not_ge
                    ((((hf_emb C).injective (ht_eq.trans hy.symm)).trans hty1) ▸ htt₀)⟩)
              · exact Or.inl (Or.inr ⟨ty, ⟨htxy, unitInterval.lt_one_iff_ne_one.mpr hty1⟩, hy⟩)
            · rintro ((⟨⟨hxWN, hxb₀⟩, hx_not⟩ | ⟨t, ht, rfl⟩) | h)
              · by_cases hxS : x ∈ C.1.toSet
                · obtain ⟨t, ht⟩ := (hf_rng C).symm ▸ hxS
                  exact Or.inr ⟨connectedComponent_eq (hCS ▸ hf_rng C ▸ mem_range.mpr ⟨t, ht⟩),
                    C, t₀, t, ht₀, ht, by_contra fun hle ↦
                      hx_not ⟨t, ⟨unitInterval.nonneg', not_lt.mp hle⟩, ht⟩⟩
                · obtain ⟨n, V, -, hxV, ⟨hA, _⟩ | ⟨_, hgt⟩⟩ := h_off_arc hxWN hxS
                  · exact absurd hxb₀ (disjoint_left.mp disjoint_ball_half_dist (hA hxV))
                  · exact Or.inl ⟨n + 1, hgt⟩
              · exact Or.inr ⟨connectedComponent_eq (hCS ▸ hf_rng C ▸ mem_range_self t),
                  C, t₀, t, ht₀, rfl, ht.1⟩
              · exact Or.inl h
          rw [heq]; exact (hVR_open.union (hopen_Ioo_img t₀ 1)).union (hopen_gt x₀)
      have hlt_open : IsOpen {x : X | lt_raw x x₀} := by
        by_cases ht0 : t₀ = 0
        · have heq : {x : X | lt_raw x x₀} =
              {x : X | ∃ n, pieceIdx x (L n) < pieceIdx x₀ (L n)} := by
            ext x; refine ⟨?_, Or.inl⟩; rintro (h | ⟨_, C', tx, ty, _, hy, htxy⟩); · exact h
            obtain rfl := hC_uniq (hf_rng C' ▸ mem_range.mpr ⟨ty, hy⟩)
            have hty0 : ty = 0 := ((hf_emb C).injective (hy.trans ht₀.symm)).trans ht0
            exact absurd (hty0 ▸ htxy) (not_lt_of_ge unitInterval.nonneg')
          rw [heq]; exact hopen_lt x₀
        · have ht₀_pos : 0 < t₀ := unitInterval.pos_iff_ne_zero.mpr ht0
          let V_L : Set X := (W N ∩ Metric.ball a₀ (dist a₀ b₀ / 2)) \ f C '' Icc t₀ 1
          have hVL_open : IsOpen V_L := ((hW_cl N).isOpen.inter Metric.isOpen_ball).sdiff
            (isCompact_Icc.image (hf_emb C).continuous).isClosed
          have heq : {x : X | lt_raw x x₀} =
              V_L ∪ f C '' Ioo 0 t₀ ∪ {x : X | ∃ n, pieceIdx x (L n) < pieceIdx x₀ (L n)} := by
            ext x; simp only [mem_ofPred_eq, mem_union]; constructor
            · rintro (h | ⟨_, C', tx, ty, hx, hy, htxy⟩); · exact Or.inr h
              obtain rfl := hC_uniq (hf_rng C' ▸ mem_range.mpr ⟨ty, hy⟩)
              obtain rfl : ty = t₀ := (hf_emb C).injective (hy.trans ht₀.symm)
              by_cases htx0 : tx = 0
              · refine Or.inl (Or.inl ⟨⟨hW_sub N (hf_rng C ▸ mem_range.mpr ⟨tx, hx⟩),
                  by rw [← hx, htx0]; exact Metric.mem_ball_self hhalf⟩,
                  fun ⟨t, ⟨htt₀, _⟩, ht_eq⟩ ↦ ht₀_pos.not_ge
                    ((((hf_emb C).injective (ht_eq.trans hx.symm)).trans htx0) ▸ htt₀)⟩)
              · exact Or.inl (Or.inr ⟨tx, ⟨unitInterval.pos_iff_ne_zero.mpr htx0, htxy⟩, hx⟩)
            · rintro ((⟨⟨hxWN, hxa₀⟩, hx_not⟩ | ⟨t, ht, rfl⟩) | h)
              · by_cases hxS : x ∈ C.1.toSet
                · obtain ⟨t, ht⟩ := (hf_rng C).symm ▸ hxS
                  exact Or.inr ⟨(connectedComponent_eq
                    (hCS ▸ hf_rng C ▸ mem_range.mpr ⟨t, ht⟩)).symm, C, t, t₀, ht, ht₀,
                    by_contra fun hge ↦ hx_not ⟨t, ⟨not_lt.mp hge, unitInterval.le_one'⟩, ht⟩⟩
                · obtain ⟨n, V, -, hxV, ⟨_, hlt⟩ | ⟨hB, _⟩⟩ := h_off_arc hxWN hxS
                  · exact Or.inl ⟨n + 1, hlt⟩
                  · exact absurd (hB hxV) (disjoint_left.mp disjoint_ball_half_dist hxa₀)
              · exact Or.inr ⟨(connectedComponent_eq
                  (hCS ▸ hf_rng C ▸ mem_range_self t)).symm, C, t, t₀, rfl, ht₀, ht.2⟩
              · exact Or.inl h
          rw [heq]; exact (hVL_open.union (hopen_Ioo_img 0 t₀)).union (hopen_lt x₀)
      exact ⟨hgt_open, hlt_open⟩
    · have hno : ∀ {v : X}, connectedComponent x₀ = connectedComponent v →
          ∀ (C : {C : ComponentSpace X // C.toSet.Nontrivial}) (tx ty : unitInterval),
            f C tx = x₀ → f C ty = v → tx ≠ ty → False := fun hcc C tx ty hx hy hne ↦
        hnt ⟨f C tx, hx ▸ mem_connectedComponent, f C ty, hy ▸ hcc ▸ mem_connectedComponent,
          (hf_emb C).injective.ne hne⟩
      exact ⟨by
        rw [show {x : X | lt_raw x₀ x} = {x : X | ∃ n, pieceIdx x₀ (L n) < pieceIdx x (L n)} from
          ext fun x ↦ ⟨fun h ↦ h.elim id fun ⟨hcc, C, tx, ty, hx, hy, h⟩ ↦
            (hno hcc C tx ty hx hy h.ne).elim, Or.inl⟩]; exact hopen_gt x₀, by
        rw [show {x : X | lt_raw x x₀} = {x : X | ∃ n, pieceIdx x (L n) < pieceIdx x₀ (L n)} from
          ext fun x ↦ ⟨fun h ↦ h.elim id fun ⟨hcc, C, tx, ty, hx, hy, h⟩ ↦
            (hno hcc.symm C ty tx hy hx h.ne').elim, Or.inl⟩]; exact hopen_lt x₀⟩
  let e : X ≃ₜ OrderedX X := hcont.homeoOfEquivCompactToT2 (f :=
    { toFun := toOrd, invFun := OrderedX.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
  have : CompactSpace (OrderedX X) := e.compactSpace
  have : SecondCountableTopology (OrderedX X) := e.symm.secondCountableTopology
  obtain ⟨g, hg_cont, hg_mono⟩ :=
    exists_continuous_strictMono_real_of_compact_orderTopology (OrderedX X)
  refine ⟨g ∘ e, ((hg_cont.comp e.continuous).isClosedEmbedding
    (hg_mono.injective.comp e.injective)).isEmbedding, fun C s t hst ↦ ?_⟩
  refine hg_mono (Or.inr ⟨?_, C, s, t, rfl, rfl, hst⟩)
  obtain ⟨u, hu⟩ := C.1.exists_eq_connectedComponent
  exact (connectedComponent_eq (hu ▸ (hf_rng C ▸ mem_range_self s))).symm.trans
    (connectedComponent_eq (hu ▸ (hf_rng C ▸ mem_range_self t)))

/-- Endpoint-orientation embedding theorem: given any choice of endpoints $a_C, b_C$ for each
nontrivial component $C$ of $X$ with `IsArcBetween C a_C b_C`, there exists a topological embedding
$\varphi : X \to \mathbb{R}$ satisfying $\varphi(a_C) < \varphi(b_C)$ for all such $C$. -/
theorem exists_isEmbedding_real_of_endpoints_of_hasArcOpenComponents {X : Type*}
    [MetricSpace X] [CompactSpace X] (hX : HasArcOpenComponents X)
    (a b : {C : ComponentSpace X // C.toSet.Nontrivial} → X)
    (hab : ∀ C, IsArcBetween C.1.toSet (a C) (b C)) :
    ∃ φ : X → ℝ, Topology.IsEmbedding φ ∧ ∀ C, φ (a C) < φ (b C) := by
  choose f hf_emb hf_rng hf0 hf1 using hab
  obtain ⟨φ, hφ_emb, hφ_mono⟩ :=
    exists_isEmbedding_real_strictMono_of_hasArcOpenComponents hX f hf_emb hf_rng
  exact ⟨φ, hφ_emb, fun C ↦ by rw [← hf0 C, ← hf1 C]; exact hφ_mono C zero_lt_one⟩

/-- **Kline--Moore Embedding Theorem**: every compact metric space $X$ satisfying
condition $(\star)$ admits a topological embedding into $\mathbb{R}$. -/
theorem exists_isEmbedding_real_of_hasArcOpenComponents {X : Type*}
    [MetricSpace X] [CompactSpace X] (hX : HasArcOpenComponents X) :
    ∃ φ : X → ℝ, Topology.IsEmbedding φ := by
  have harc : ∀ C : {C : ComponentSpace X // C.toSet.Nontrivial},
      ∃ f : unitInterval → X, Topology.IsEmbedding f ∧ range f = C.1.toSet := fun C ↦ by
    obtain ⟨x, hx⟩ := C.1.exists_eq_connectedComponent
    obtain ⟨a, b, ⟨f, hf_emb, hf_rng, -, -⟩, -⟩ :=
      (hasArcOpenComponents_iff_exists_isArcBetween.mp hX) x (hx ▸ C.2)
    exact ⟨f, hf_emb, hx ▸ hf_rng⟩
  choose f hf_emb hf_rng using harc
  obtain ⟨φ, hφ_emb, -⟩ :=
    exists_isEmbedding_real_strictMono_of_hasArcOpenComponents hX f hf_emb hf_rng
  exact ⟨φ, hφ_emb⟩

/-- Every compact metric space $X$ satisfying condition $(\star)$ is homeomorphic to a compact
subset $Y \subseteq \mathbb{R}$. -/
theorem exists_homeomorph_real_subset_of_hasArcOpenComponents {X : Type*}
    [MetricSpace X] [CompactSpace X] (hX : HasArcOpenComponents X) :
    ∃ Y : Set ℝ, IsCompact Y ∧ Nonempty (X ≃ₜ ↥Y) := by
  obtain ⟨φ, hφ_emb⟩ := exists_isEmbedding_real_of_hasArcOpenComponents hX
  exact ⟨range φ, isCompact_range hφ_emb.continuous, ⟨hφ_emb.toHomeomorph⟩⟩

end KlineMooreTheorem

end Papers.arxiv_2312_13047

end
