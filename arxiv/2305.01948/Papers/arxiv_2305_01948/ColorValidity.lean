module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948, https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01948.BichromaticPaths

/-!
# Candidate Color Validity and Acyclic Recoloring Criteria

This module establishes the candidate-color validity characterization and local acyclic extension
and recoloring criteria for partial edge colorings on finite simple graphs under standard Lean
axioms:

- Candidate colors (`IsCandidateColor`), new bichromatic cycle formation
  (`CreatesNewBichromaticCycle`), and valid candidate colors (`IsValidCandidateColor`), together
  with the critical-path characterization (`createsNewBichromaticCycle_iff`,
  `not_isValidCandidateColor_iff`).
- Acyclic extension characterizations for `extendEdge` and `extendDelete`
  (`isAcyclicEdgeColoring_extendEdge_iff`, `isAcyclicEdgeColoring_extendDelete_iff`,
  `isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath`,
  `isAcyclicEdgeColoring_extendDelete_of_disjoint`).
- Single-edge recoloring acyclicity (`isAcyclicEdgeColoring_recolorEdge_iff_of_ne`,
  `isAcyclicEdgeColoring_recolorEdge_of_tailColors_disjoint`) and bichromatic component isolation
  helpers (`reachable_bichromatic_subset_pair`, `not_reachable_of_not_mem_tailColors`,
  `not_reachable_third_vertex_of_not_mem`).

## Main declarations

- `Papers.arxiv_2305_01948.IsCandidateColor`,
  `Papers.arxiv_2305_01948.CreatesNewBichromaticCycle`,
  `Papers.arxiv_2305_01948.IsValidCandidateColor`.
- `Papers.arxiv_2305_01948.createsNewBichromaticCycle_iff`,
  `Papers.arxiv_2305_01948.not_isValidCandidateColor_iff`.
- `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_extendEdge_iff`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_extendDelete_iff`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_recolorEdge_iff_of_ne`,
  `Papers.arxiv_2305_01948.not_reachable_of_not_mem_tailColors`,
  `Papers.arxiv_2305_01948.not_reachable_third_vertex_of_not_mem`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 2:
- Candidate and valid color definitions (lines 98–99): `IsCandidateColor`,
  `CreatesNewBichromaticCycle`, `IsValidCandidateColor`.
- `lem:ColorValidity` (lines 100–102): `createsNewBichromaticCycle_iff`,
  `not_isValidCandidateColor_iff`, `isAcyclicEdgeColoring_extendDelete_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section ColorValidity

variable {V α : Type*} {H : SimpleGraph V}

/-- Color `γ` is a *candidate color* for `s(u, v)` under `f` when neither endpoint sees `γ`. -/
def IsCandidateColor [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    (f : H.EdgeLabeling α) (u v : V) (γ : α) : Prop :=
  γ ∉ incidentColors f u ∧ γ ∉ incidentColors f v

/-- Definitional expansion of `IsCandidateColor`. -/
theorem isCandidateColor_def [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    (f : H.EdgeLabeling α) (u v : V) (γ : α) :
    IsCandidateColor f u v γ = (γ ∉ incidentColors f u ∧ γ ∉ incidentColors f v) := by
  rfl

@[simp, grind =]
theorem isCandidateColor_iff [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    {f : H.EdgeLabeling α} {u v : V} {γ : α} :
    IsCandidateColor f u v γ ↔ γ ∉ incidentColors f u ∧ γ ∉ incidentColors f v := by
  rfl

/-- Assigning color `γ` to `s(u, v)` creates a *new bichromatic cycle* if `extendEdge f u v γ`
contains a bichromatic cycle using `s(u, v)`. -/
def CreatesNewBichromaticCycle [DecidableEq V] (f : H.EdgeLabeling α) (u v : V) (γ : α) : Prop :=
  ∃ (a b : α) (w : V)
    (q : ((extendEdge f u v γ).labelGraph a ⊔ (extendEdge f u v γ).labelGraph b).Walk w w),
    q.IsCycle ∧ s(u, v) ∈ q.edges

/-- Definitional expansion of `CreatesNewBichromaticCycle`. -/
theorem createsNewBichromaticCycle_def [DecidableEq V] (f : H.EdgeLabeling α) (u v : V)
    (γ : α) :
    CreatesNewBichromaticCycle f u v γ =
      ∃ (a b : α) (w : V)
        (q : ((extendEdge f u v γ).labelGraph a ⊔ (extendEdge f u v γ).labelGraph b).Walk w w),
        q.IsCycle ∧ s(u, v) ∈ q.edges := by
  rfl

/-- Color `γ` is a *valid* color for `s(u, v)` with respect to `f` if `γ` is a candidate color and
assigning `γ` to `s(u, v)` creates no new bichromatic cycle. -/
def IsValidCandidateColor [Fintype V] [DecidableRel H.Adj] [DecidableEq V] [DecidableEq α]
    (f : H.EdgeLabeling α) (u v : V) (γ : α) : Prop :=
  IsCandidateColor f u v γ ∧ ¬ CreatesNewBichromaticCycle f u v γ

/-- Definitional expansion of `IsValidCandidateColor`. -/
theorem isValidCandidateColor_def [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] (f : H.EdgeLabeling α) (u v : V) (γ : α) :
    IsValidCandidateColor f u v γ =
      (IsCandidateColor f u v γ ∧ ¬ CreatesNewBichromaticCycle f u v γ) := by
  rfl

@[simp, grind =]
theorem isValidCandidateColor_iff [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} {u v : V} {γ : α} :
    IsValidCandidateColor f u v γ ↔
      IsCandidateColor f u v γ ∧ ¬ CreatesNewBichromaticCycle f u v γ := by
  rfl

private lemma mem_edgeSet_bichromatic_of_extendEdge_ne [DecidableEq V]
    {f : H.EdgeLabeling α} {u v : V} (γ a b : α) {x y : V}
    {r : ((extendEdge f u v γ).labelGraph a ⊔ (extendEdge f u v γ).labelGraph b).Walk x y}
    (hr_no : s(u, v) ∉ r.edges) :
    ∀ e ∈ r.edges, e ∈ (f.labelGraph a ⊔ f.labelGraph b).edgeSet := by
  intro e he
  induction e using Sym2.ind with | _ x₁ x₂ =>
  have hne : s(x₁, x₂) ≠ s(u, v) := fun heq ↦ by
    rw [heq] at he
    exact hr_no he
  rcases r.edges_subset_edgeSet he with ha | hb
  · obtain ⟨hx, hcol⟩ := (EdgeLabeling.labelGraph_adj x₁ x₂).mp ha
    left
    refine (EdgeLabeling.labelGraph_adj x₁ x₂).mpr ⟨adj_of_sup_fromEdgeSet_ne hx hne, ?_⟩
    change (extendEdge f u v γ).get x₁ x₂ hx = a at hcol
    rw [extendEdge_get_of_ne f γ hx hne] at hcol
    exact hcol
  · obtain ⟨hx, hcol⟩ := (EdgeLabeling.labelGraph_adj x₁ x₂).mp hb
    right
    refine (EdgeLabeling.labelGraph_adj x₁ x₂).mpr ⟨adj_of_sup_fromEdgeSet_ne hx hne, ?_⟩
    change (extendEdge f u v γ).get x₁ x₂ hx = b at hcol
    rw [extendEdge_get_of_ne f γ hx hne] at hcol
    exact hcol

/-- Under a proper partial coloring `f` with `¬ H.Adj u v`, a candidate color `γ` creates a new
bichromatic cycle iff there exists `η ∈ tailColors f v u ∩ tailColors f u v` admitting an
`(η, γ, uv)`-critical path. -/
theorem createsNewBichromaticCycle_iff [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V}
    (huv_ne : u ≠ v) (huv_not : ¬ H.Adj u v) {γ : α}
    (hcand : IsCandidateColor f u v γ) :
    CreatesNewBichromaticCycle f u v γ ↔
      ∃ η ∈ tailColors f v u ∩ tailColors f u v, HasCriticalPath f η γ u v := by
  rw [createsNewBichromaticCycle_def]
  obtain ⟨hcu, hcv⟩ := isCandidateColor_iff.mp hcand
  let H' := H ⊔ fromEdgeSet {s(u, v)}
  let f' := extendEdge f u v γ
  have hH'uv : H'.Adj u v := Or.inr ⟨rfl, huv_ne⟩
  constructor
  · rintro ⟨a, b, w, q, hq, hmem⟩
    have hadj_q : (f'.labelGraph a ⊔ f'.labelGraph b).Adj u v := q.edges_subset_edgeSet hmem
    have hγ_ab : γ = a ∨ γ = b := by
      rcases hadj_q with ha | hb
      · exact Or.inl ((extendEdge_get_self f γ hH'uv).symm.trans
          ((EdgeLabeling.labelGraph_adj u v).mp ha).2)
      · exact Or.inr ((extendEdge_get_self f γ hH'uv).symm.trans
          ((EdgeLabeling.labelGraph_adj u v).mp hb).2)
    have hex_swap : ∃ η : α, ∃ (w₀ : V) (q₀ : (f'.labelGraph η ⊔ f'.labelGraph γ).Walk w₀ w₀),
        q₀.IsCycle ∧ s(u, v) ∈ q₀.edges := by
      rcases hγ_ab with rfl | rfl
      · exact ⟨b, w, q.mapLe (le_of_eq (sup_comm _ _)),
          hq.mapLe _, by simpa [Walk.edges_mapLe_eq_edges] using hmem⟩
      · exact ⟨a, w, q, hq, hmem⟩
    obtain ⟨η, w₀, q₀, hq₀, hmem₀⟩ := hex_swap
    have hu_supp : u ∈ q₀.support := q₀.fst_mem_support_of_mem_edges hmem₀
    let q' := q₀.rotate u hu_supp
    have hq' : q'.IsCycle := hq₀.rotate hu_supp
    have hmem' : s(u, v) ∈ q'.edges := (q₀.rotate_edges u hu_supp).mem_iff.mpr hmem₀
    have hv_supp : v ∈ q'.support := q'.snd_mem_support_of_mem_edges hmem'
    let p₁ := q'.takeUntil v hv_supp
    let p₂ := q'.dropUntil v hv_supp
    have hp₁_path : p₁.IsPath := hq'.isPath_takeUntil hv_supp
    have hp₂_path : p₂.IsPath :=
      Walk.IsCycle.isPath_of_append_right (Walk.not_nil_of_ne huv_ne)
        (by rw [q'.take_spec hv_supp]; exact hq')
    have hed_append : q'.edges = p₁.edges ++ p₂.edges := by
      rw [← Walk.edges_append, q'.take_spec hv_supp]
    have hpath_no : ∃ r : (f'.labelGraph η ⊔ f'.labelGraph γ).Walk u v,
        r.IsPath ∧ s(u, v) ∉ r.edges := by
      by_cases h1 : s(u, v) ∈ p₁.edges
      · have hnd := hq'.edges_nodup
        rw [hed_append, List.nodup_append] at hnd
        have h2 : s(u, v) ∉ p₂.edges := fun hm ↦ hnd.2.2 _ h1 _ hm rfl
        exact ⟨p₂.reverse, hp₂_path.reverse, by simpa [Walk.edges_reverse] using h2⟩
      · exact ⟨p₁, hp₁_path, h1⟩
    obtain ⟨r', _, hr'_no⟩ := hpath_no
    let r : (f.labelGraph η ⊔ f.labelGraph γ).Walk u v :=
      r'.transfer (f.labelGraph η ⊔ f.labelGraph γ)
        (mem_edgeSet_bichromatic_of_extendEdge_ne γ η γ hr'_no)
    have hηu : η ∈ incidentColors f u := by
      cases hr_eq : r with
      | nil => exact (huv_ne rfl).elim
      | @cons _ z _ hrz _ =>
        rcases hrz with hη | hγ
        · obtain ⟨huz, hcol⟩ := (EdgeLabeling.labelGraph_adj u z).mp hη
          exact mem_incidentColors.mpr ⟨z, huz, hcol⟩
        · obtain ⟨huz, hcol⟩ := (EdgeLabeling.labelGraph_adj u z).mp hγ
          exact (hcu (mem_incidentColors.mpr ⟨z, huz, hcol⟩)).elim
    have hηv : η ∈ incidentColors f v := by
      cases hr_eq : r.reverse with
      | nil => exact (huv_ne rfl).elim
      | @cons _ z _ hrz _ =>
        rcases hrz with hη | hγ
        · obtain ⟨hvz, hcol⟩ := (EdgeLabeling.labelGraph_adj v z).mp hη
          exact mem_incidentColors.mpr ⟨z, hvz, hcol⟩
        · obtain ⟨hvz, hcol⟩ := (EdgeLabeling.labelGraph_adj v z).mp hγ
          exact (hcv (mem_incidentColors.mpr ⟨z, hvz, hcol⟩)).elim
    refine ⟨η, Finset.mem_inter.mpr ⟨?_, ?_⟩,
      (hasCriticalPath_iff_reachable hf huv_ne hcu hcv).mpr ⟨r⟩⟩
    · rwa [tailColors_eq_incidentColors_of_not_adj f (fun h ↦ huv_not h.symm)]
    · rwa [tailColors_eq_incidentColors_of_not_adj f huv_not]
  · rintro ⟨η, _, hcrit⟩
    obtain ⟨p, hp_crit⟩ := hasCriticalPath_iff.mp hcrit
    obtain ⟨hp_dir, _⟩ := isCriticalPath_iff.mp hp_crit
    obtain ⟨hp, _, halt, _, _⟩ := isMaxDirectedBichPath_iff.mp hp_dir
    let q := (toBichromaticWalk p halt).mapLe (sup_le f.labelGraph_le f.labelGraph_le)
    have hsub : ∀ e ∈ q.edges, e ∈ (f'.labelGraph η ⊔ f'.labelGraph γ).edgeSet := by
      intro e he
      have he_p : e ∈ p.edges := by
        simpa [q, toBichromaticWalk_edges] using he
      have hne : e ≠ s(u, v) := fun heq ↦ huv_not (by
        rw [heq] at he_p
        exact p.edges_subset_edgeSet he_p)
      induction e using Sym2.ind with | _ x₁ x₂ =>
      have hadj_H : H.Adj x₁ x₂ := p.edges_subset_edgeSet he_p
      have hedg : ⟨s(x₁, x₂), hadj_H⟩ ∈ p.edgeList := Walk.mem_edgeList_iff.mpr he_p
      rcases walkAltColors_edgeList halt _ hedg with hη | hγ
      · left
        refine (EdgeLabeling.labelGraph_adj x₁ x₂).mpr ⟨Or.inl hadj_H, ?_⟩
        change (extendEdge f u v γ).get x₁ x₂ (Or.inl hadj_H) = η
        rw [extendEdge_get_of_ne f γ (Or.inl hadj_H) hne]
        exact hη
      · right
        refine (EdgeLabeling.labelGraph_adj x₁ x₂).mpr ⟨Or.inl hadj_H, ?_⟩
        change (extendEdge f u v γ).get x₁ x₂ (Or.inl hadj_H) = γ
        rw [extendEdge_get_of_ne f γ (Or.inl hadj_H) hne]
        exact hγ
    let q' := q.transfer (f'.labelGraph η ⊔ f'.labelGraph γ) hsub
    have hq'_path : q'.IsPath := ((toBichromaticWalk_isPath hp halt).mapLe _).transfer hsub
    have hq'_not : s(u, v) ∉ q'.edges := by
      intro hmem
      have hmem_p : s(u, v) ∈ p.edges := by
        simpa [q', q, Walk.edges_transfer, toBichromaticWalk_edges] using hmem
      exact huv_not (p.edges_subset_edgeSet hmem_p)
    have huv_B' : (f'.labelGraph η ⊔ f'.labelGraph γ).Adj u v :=
      Or.inr ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hH'uv, extendEdge_get_self f γ hH'uv⟩)
    let cyc := Walk.cons huv_B' q'.reverse
    refine ⟨η, γ, u, cyc, ?_, by simp [cyc]⟩
    exact Path.cons_isCycle ⟨q'.reverse, hq'_path.reverse⟩ huv_B'
      (by simpa [Walk.edges_reverse] using hq'_not)

/-- Under a proper partial coloring `f` with `¬ H.Adj u v`, a candidate color `γ` is not valid for
`s(u, v)` if and only if there exists `η ∈ tailColors f v u ∩ tailColors f u v` such that there is
an `(η, γ, uv)`-critical path with respect to `f`. -/
theorem not_isValidCandidateColor_iff [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V}
    (huv_ne : u ≠ v) (huv_not : ¬ H.Adj u v) {γ : α}
    (hcand : IsCandidateColor f u v γ) :
    ¬ IsValidCandidateColor f u v γ ↔
      ∃ η ∈ tailColors f v u ∩ tailColors f u v, HasCriticalPath f η γ u v := by
  rw [isValidCandidateColor_def, not_and, Classical.not_not, ← createsNewBichromaticCycle_iff hf
    huv_ne huv_not hcand]
  exact ⟨fun h ↦ h hcand, fun h _ ↦ h⟩

/-- Extending an acyclic edge coloring `f` on `H` (`¬ H.Adj u v`) by assigning color `γ` to
`s(u, v)` yields an acyclic edge coloring iff `γ` is a candidate color and no `η ∈ F_u ∩ F_v`
reaches between `u` and `v` in `f.labelGraph η ⊔ f.labelGraph γ`. -/
theorem isAcyclicEdgeColoring_extendEdge_iff [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsAcyclicEdgeColoring f) {u v : V}
    (huv_ne : u ≠ v) (huv_not : ¬ H.Adj u v) (γ : α) :
    (H ⊔ fromEdgeSet {s(u, v)}).IsAcyclicEdgeColoring (extendEdge f u v γ) ↔
      IsCandidateColor f u v γ ∧
        ∀ η ∈ incidentColors f u ∩ incidentColors f v,
          ¬ (f.labelGraph η ⊔ f.labelGraph γ).Reachable u v := by
  let H' := H ⊔ fromEdgeSet {s(u, v)}
  constructor
  · intro hf'
    have hH'uv : H'.Adj u v := Or.inr ⟨rfl, huv_ne⟩
    have hcand : IsCandidateColor f u v γ := by
      rw [isCandidateColor_iff]
      refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
      · obtain ⟨w, huw, hcol⟩ := mem_incidentColors.mp hu
        have hne : s(u, w) ≠ s(u, v) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact huv_not (h ▸ huw)
          · exact huw.ne h.symm
        have hwe : w = v := get_injOn_neighborFinset hf'.isProperEdgeColoring
          (Or.inl huw) hH'uv
          ((extendEdge_get_of_ne f γ (Or.inl huw) hne).trans
            (hcol.trans (extendEdge_get_self f γ hH'uv).symm))
        exact huv_not (hwe ▸ huw)
      · obtain ⟨w, hvw, hcol⟩ := mem_incidentColors.mp hv
        have hne : s(v, w) ≠ s(u, v) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact hvw.ne h.symm
          · exact huv_not (h ▸ hvw).symm
        have hwe : w = u := get_injOn_neighborFinset hf'.isProperEdgeColoring
          (Or.inl hvw) hH'uv.symm
          ((extendEdge_get_of_ne f γ (Or.inl hvw) hne).trans
            (hcol.trans (extendEdge_get_symm f γ hH'uv.symm).symm))
        exact huv_not (hwe ▸ hvw.symm)
    obtain ⟨hcu, hcv⟩ := isCandidateColor_iff.mp hcand
    refine ⟨hcand, fun η _ hreach ↦ ?_⟩
    have hcrit := (hasCriticalPath_iff_reachable hf.isProperEdgeColoring huv_ne hcu hcv).mpr
      hreach
    have hmem_tail : η ∈ tailColors f v u ∩ tailColors f u v := by
      rwa [tailColors_eq_incidentColors_of_not_adj f (fun h ↦ huv_not h.symm),
        tailColors_eq_incidentColors_of_not_adj f huv_not]
    have hnew := (createsNewBichromaticCycle_iff hf.isProperEdgeColoring huv_ne huv_not hcand).mpr
      ⟨η, hmem_tail, hcrit⟩
    rw [createsNewBichromaticCycle_def] at hnew
    obtain ⟨a, b, w, cyc, hcyc, _⟩ := hnew
    exact hf'.isAcyclic_sup a b cyc hcyc
  · rintro ⟨hcand, hno⟩
    obtain ⟨hcu, hcv⟩ := isCandidateColor_iff.mp hcand
    rw [isAcyclicEdgeColoring_iff]
    refine ⟨isProperEdgeColoring_extendEdge hf.isProperEdgeColoring hcu hcv,
      fun a b w cyc hcyc ↦ ?_⟩
    by_cases hmem : s(u, v) ∈ cyc.edges
    · have hnew : CreatesNewBichromaticCycle f u v γ := by
        rw [createsNewBichromaticCycle_def]
        exact ⟨a, b, w, cyc, hcyc, hmem⟩
      obtain ⟨η, hη, hcrit⟩ :=
        (createsNewBichromaticCycle_iff hf.isProperEdgeColoring huv_ne huv_not hcand).mp hnew
      rw [tailColors_eq_incidentColors_of_not_adj f (fun h ↦ huv_not h.symm),
        tailColors_eq_incidentColors_of_not_adj f huv_not] at hη
      exact hno η hη hcrit.reachable
    · have hsub := mem_edgeSet_bichromatic_of_extendEdge_ne γ a b hmem
      exact hf.isAcyclic_sup a b (cyc.transfer _ hsub) (hcyc.transfer hsub)

/-- Specialization of `isAcyclicEdgeColoring_extendEdge_iff` to extending an acyclic edge coloring
of `G.deleteEdges {s(x, y)}` back to `G` via `extendDelete`. -/
theorem isAcyclicEdgeColoring_extendDelete_iff [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g) (c : α) :
    G.IsAcyclicEdgeColoring (extendDelete g c) ↔
      c ∉ incidentColors g x ∧ c ∉ incidentColors g y ∧
        ∀ η ∈ incidentColors g x ∩ incidentColors g y,
          ¬ (g.labelGraph η ⊔ g.labelGraph c).Reachable x y := by
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  have hsup : G' ⊔ fromEdgeSet {s(x, y)} = G := deleteEdges_singleton_sup_fromEdgeSet hxy
  have hiff : G.IsAcyclicEdgeColoring (extendDelete g c) ↔
      (G' ⊔ fromEdgeSet {s(x, y)}).IsAcyclicEdgeColoring (extendEdge g x y c) := by
    let hiso : G ≃g G' ⊔ fromEdgeSet {s(x, y)} :=
      { toEquiv := Equiv.refl V, map_rel_iff' := by rw [hsup]; simp }
    have hpb : (extendEdge g x y c).pullback hiso.toHom = extendDelete g c := by
      ext a b hab
      have hadj : (G.deleteEdges ({s(x, y)} : Set (Sym2 V)) ⊔ fromEdgeSet {s(x, y)}).Adj a b :=
        hsup.symm ▸ hab
      change (extendEdge g x y c).get a b hadj = (extendDelete g c).get a b hab
      by_cases hs : s(a, b) = s(x, y)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [extendEdge_get_of_ne g c hadj hs, extendDelete_get_of_ne g c hab hs]
    rw [← hpb]
    exact hiso.isAcyclicEdgeColoring_pullback_iff (extendEdge g x y c)
  rw [hiff, isAcyclicEdgeColoring_extendEdge_iff hg hxy.ne (by simp [deleteEdges_adj])]
  simp [and_assoc]

/-- Any candidate color for `s(x, y)` in `G.deleteEdges {s(x, y)}` either yields an acyclic
extension or witnesses a critical path in `G.deleteEdges {s(x, y)}`. -/
theorem isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g) {c : α}
    (hcx : c ∉ incidentColors g x) (hcy : c ∉ incidentColors g y) :
    G.IsAcyclicEdgeColoring (extendDelete g c) ∨
      ∃ η ∈ incidentColors g x ∩ incidentColors g y, HasCriticalPath g η c x y := by
  by_cases hac : G.IsAcyclicEdgeColoring (extendDelete g c)
  · exact Or.inl hac
  · right
    rw [isAcyclicEdgeColoring_extendDelete_iff hxy hg c] at hac
    push Not at hac
    obtain ⟨η, hη, hreach⟩ := hac hcx hcy
    exact ⟨η, hη, (hasCriticalPath_iff_reachable hg.isProperEdgeColoring hxy.ne hcx hcy).mpr
      hreach⟩

/-- If `incidentColors g x` and `incidentColors g y` are disjoint, any candidate color `c`
gives a valid acyclic extension `extendDelete g c`. -/
theorem isAcyclicEdgeColoring_extendDelete_of_disjoint [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g) {c : α}
    (hcx : c ∉ incidentColors g x) (hcy : c ∉ incidentColors g y)
    (hdisj : Disjoint (incidentColors g x) (incidentColors g y)) :
    G.IsAcyclicEdgeColoring (extendDelete g c) :=
  (isAcyclicEdgeColoring_extendDelete_iff hxy hg c).mpr
    ⟨hcx, hcy, fun _ hη ↦ False.elim (Finset.disjoint_left.mp hdisj
      (Finset.mem_inter.mp hη).1 (Finset.mem_inter.mp hη).2)⟩

/-- In a proper partial coloring `f`, if `u` sees `θ` on `s(u, w)` and avoids `c`, while `w`
avoids `c` outside `u`, then the component of `u` in `f.labelGraph θ ⊔ f.labelGraph c` is
contained in `{u, w}`. -/
theorem reachable_bichromatic_subset_pair [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f)
    {u w : V} (huw : H.Adj u w) {θ c : α} (hθ : f.get u w huw = θ)
    (hcu : c ∉ incidentColors f u) (hcw : c ∉ tailColors f u w) :
    ∀ {z : V}, (f.labelGraph θ ⊔ f.labelGraph c).Reachable u z → z = u ∨ z = w := by
  let B := f.labelGraph θ ⊔ f.labelGraph c
  have hclosed : ∀ ⦃a b : V⦄, (a = u ∨ a = w) → B.Adj a b → (b = u ∨ b = w) := by
    intro a b ha hab
    rcases ha with ha | ha
    · rw [ha] at hab
      right
      rcases hab with hθ' | hc'
      · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u b).mp hθ'
        exact get_injOn_neighborFinset hf hadj huw (hcol.trans hθ.symm)
      · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u b).mp hc'
        exact (hcu (mem_incidentColors.mpr ⟨b, hadj, hcol⟩)).elim
    · rw [ha] at hab
      left
      rcases hab with hθ' | hc'
      · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj w b).mp hθ'
        exact get_injOn_neighborFinset hf hadj huw.symm
          (hcol.trans ((f.get_comm w u huw).symm.trans hθ).symm)
      · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj w b).mp hc'
        by_contra hne
        exact hcw (mem_tailColors.mpr ⟨b, hadj, hne, hcol⟩)
  have hwalk : ∀ {a b : V} (q : B.Walk a b), (a = u ∨ a = w) → (b = u ∨ b = w) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hclosed ha hadj)
  exact fun _ ⟨q⟩ ↦ hwalk q (Or.inl rfl)

/-- If neither `θ` nor `c` is incident to `u`, then `u` is isolated in
`f.labelGraph θ ⊔ f.labelGraph c`. -/
theorem reachable_bichromatic_eq_self [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    {f : H.EdgeLabeling α} {u z : V} {θ c : α} (hθ : θ ∉ incidentColors f u)
    (hc : c ∉ incidentColors f u) (hr : (f.labelGraph θ ⊔ f.labelGraph c).Reachable u z) :
    z = u := by
  obtain ⟨q⟩ := hr
  cases q with
  | nil => rfl
  | @cons _ w _ huw _ =>
    rcases huw with h1 | h2
    · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u w).mp h1
      exact (hθ (mem_incidentColors.mpr ⟨w, hadj, hcol⟩)).elim
    · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u w).mp h2
      exact (hc (mem_incidentColors.mpr ⟨w, hadj, hcol⟩)).elim

/-- If `x ≠ y`, `c ∉ incidentColors f x`, and every neighbor `w` of `x` with `f(xw) = θ` avoids
`c` in `tailColors f x w`, then `(f.labelGraph θ ⊔ f.labelGraph c)` cannot connect `x` to any
`y` that is not a `θ`-neighbor of `x`. -/
theorem not_reachable_of_not_mem_tailColors [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {x y : V}
    (hxy_ne : x ≠ y) {θ c : α} (hcx : c ∉ incidentColors f x)
    (hno_adj : ∀ h : H.Adj x y, f.get x y h ≠ θ)
    (htail : ∀ w (h : H.Adj x w), f.get x w h = θ → c ∉ tailColors f x w) :
    ¬ (f.labelGraph θ ⊔ f.labelGraph c).Reachable x y := by
  intro hr
  by_cases hθ : θ ∈ incidentColors f x
  · obtain ⟨w, huw, hcol⟩ := mem_incidentColors.mp hθ
    rcases reachable_bichromatic_subset_pair hf huw hcol hcx (htail w huw hcol) hr with h | h
    · exact hxy_ne h.symm
    · exact hno_adj (h ▸ huw) (by subst h; exact hcol)
  · exact hxy_ne (reachable_bichromatic_eq_self hθ hcx hr).symm

/-- Recoloring an existing edge `s(u, v)` to a distinct color `c ≠ f.get u v huv` preserves
acyclicity iff `c ∉ tailColors f v u ∪ tailColors f u v` and no common tail color `η` connects
`u` and `v` in `f.labelGraph η ⊔ f.labelGraph c`. -/
theorem isAcyclicEdgeColoring_recolorEdge_iff_of_ne [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsAcyclicEdgeColoring f)
    {u v : V} (huv : H.Adj u v) {c : α} (hne : c ≠ f.get u v huv) :
    H.IsAcyclicEdgeColoring (recolorEdge f u v c) ↔
      c ∉ tailColors f v u ∧ c ∉ tailColors f u v ∧
        ∀ η ∈ tailColors f v u ∩ tailColors f u v,
          ¬ (f.labelGraph η ⊔ f.labelGraph c).Reachable u v := by
  let H' := H.deleteEdges ({s(u, v)} : Set (Sym2 V))
  let f' : H'.EdgeLabeling α := f.pullback (Hom.ofLE (H.deleteEdges_le _))
  have hf' : H'.IsAcyclicEdgeColoring f' := hf.mono (H.deleteEdges_le _)
  have hf'_get : ∀ a b (h : H'.Adj a b), f'.get a b h = f.get a b (H.deleteEdges_le _ h) :=
    fun _ _ _ ↦ rfl
  have heq : extendDelete f' c = recolorEdge f u v c := by
    ext a b hab
    by_cases hs : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [extendDelete_get_of_ne f' c hab hs, recolorEdge_get_of_ne f c hab hs, hf'_get]
  have hinc_u : incidentColors f' u = tailColors f v u := by
    ext col
    simp only [mem_incidentColors, mem_tailColors, H', deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨huw, hs⟩, hcol⟩
      refine ⟨w, huw, fun heq ↦ hs (by subst heq; rfl), ?_⟩
      simpa [hf'_get] using hcol
    · rintro ⟨w, huw, hwv, hcol⟩
      refine ⟨w, ⟨huw, fun heq ↦ ?_⟩, by simpa [hf'_get] using hcol⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact hwv h
      · exact huw.ne h.symm
  have hinc_v : incidentColors f' v = tailColors f u v := by
    ext col
    simp only [mem_incidentColors, mem_tailColors, H', deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hvw, hs⟩, hcol⟩
      refine ⟨w, hvw, fun heq ↦ hs (by subst heq; exact Sym2.eq_swap), ?_⟩
      simpa [hf'_get] using hcol
    · rintro ⟨w, hvw, hwu, hcol⟩
      refine ⟨w, ⟨hvw, fun heq ↦ ?_⟩, by simpa [hf'_get] using hcol⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact hvw.ne h.symm
      · exact hwu h
  have hbich : ∀ {η : α}, η ∈ tailColors f v u →
      (f'.labelGraph η ⊔ f'.labelGraph c) = (f.labelGraph η ⊔ f.labelGraph c) := by
    intro η hη
    have hη_ne : η ≠ f.get u v huv := by
      rw [tailColors_eq_incidentColors_erase hf.isProperEdgeColoring huv.symm] at hη
      have hne_fin := (Finset.mem_erase.mp hη).1
      rwa [f.get_comm u v huv.symm] at hne_fin
    ext a b
    simp only [sup_adj, EdgeLabeling.labelGraph_adj, H', deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨hab, _⟩, hcol⟩ | ⟨⟨hab, _⟩, hcol⟩)
      · exact Or.inl ⟨hab, hcol⟩
      · exact Or.inr ⟨hab, hcol⟩
    · rintro (⟨hab, hcol⟩ | ⟨hab, hcol⟩)
      · have hs : s(a, b) ≠ s(u, v) := by
          intro heq
          apply hη_ne
          rw [← hcol]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact f.get_comm _ _ hab
        exact Or.inl ⟨⟨hab, hs⟩, hcol⟩
      · have hs : s(a, b) ≠ s(u, v) := by
          intro heq
          apply hne
          rw [← hcol]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact f.get_comm _ _ hab
        exact Or.inr ⟨⟨hab, hs⟩, hcol⟩
  rw [← heq, isAcyclicEdgeColoring_extendDelete_iff huv hf' c, hinc_u, hinc_v]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun η hη ↦ ?_
  rw [hbich (Finset.mem_inter.mp hη).1]

/-- If `tailColors f v u` and `tailColors f u v` are disjoint, any candidate recoloring of
`s(u, v)` to `c ∉ tailColors f v u ∪ tailColors f u v` preserves acyclicity. -/
theorem isAcyclicEdgeColoring_recolorEdge_of_tailColors_disjoint [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsAcyclicEdgeColoring f)
    {u v : V} (huv : H.Adj u v) {c : α} (hcu : c ∉ tailColors f v u)
    (hcv : c ∉ tailColors f u v) (hdisj : Disjoint (tailColors f v u) (tailColors f u v)) :
    H.IsAcyclicEdgeColoring (recolorEdge f u v c) := by
  by_cases hc : c = f.get u v huv
  · rw [hc, recolorEdge_self]
    exact hf
  · refine (isAcyclicEdgeColoring_recolorEdge_iff_of_ne hf huv hc).mpr ⟨hcu, hcv, fun η hη ↦ ?_⟩
    exact False.elim (Finset.disjoint_left.mp hdisj
      (Finset.mem_inter.mp hη).1 (Finset.mem_inter.mp hη).2)

/-- If three distinct vertices `u, v, y` all avoid color `c` in `f` and `u` reaches `y` in
`f.labelGraph η ⊔ f.labelGraph c`, then `u` cannot reach `v`. -/
theorem not_reachable_third_vertex_of_not_mem [Fintype V] [DecidableRel H.Adj] [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v y : V}
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y) {η c : α}
    (hcu : c ∉ incidentColors f u) (hcv : c ∉ incidentColors f v) (hcy : c ∉ incidentColors f y)
    (hreach : (f.labelGraph η ⊔ f.labelGraph c).Reachable u y) :
    ¬ (f.labelGraph η ⊔ f.labelGraph c).Reachable u v := by
  rcases not_reachable_both_of_deg_le_two (bichromatic_deg_le_two hf η c) huy huv hvy.symm
      (deg_le_one_in_bichromatic_of_not_mem hf hcu)
      (deg_le_one_in_bichromatic_of_not_mem hf hcy)
      (deg_le_one_in_bichromatic_of_not_mem hf hcv) with h | h
  · exact (h hreach).elim
  · exact h

end ColorValidity

end Papers.arxiv_2305_01948
