module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06432.WeightCenter
import Mathlib.Tactic.Ring

/-!
# Root-Wedge Operation `*₁` and Observation 3.1 for `T_{w_k}`

Formalization of construction `*₁` (`T_{w_k}`) from Section 3 of Bantva and Vihol,
*Some techniques to find large lower bound trees for the radio number* (`arXiv:2303.06432`),
built directly on the canonical `PaperLib` iterated pointed wedge `SimpleGraph.multiWedge` over
`SimpleGraph.PointedWedgeVertex` identifying the distinguished roots `w i : V i` at `none`:

1. **Order (`card_pointedWedgeVertex`, `sum_card_sub_one_add_one_eq_card_pointedWedgeVertex`)**:
   `|V(T_{w_k})| = ∑ i, |V(T i)| - |ι| + 1`.
2. **Exact distances (`multiWedge_dist_map_root`, `multiWedge_dist_map_same`,
   `multiWedge_dist_map_diff`)**: exact geodesics to `none`, within a branch, and across distinct
   branches.
3. **Observation 3.1 (`diam_le_multiWedge_diam`, `weightCenterSet_multiWedge`,
   `centerParity_multiWedge`, `centroidDist_multiWedge_*`, `totalCentroidDist_multiWedge`,
   `graphWeight_multiWedge`)**: `diam(T i) ≤ diam(T_{w_k})`, unique weight center `{none}`,
   `ε(T_{w_k}) = 1`, centroid-distance preservation `L_{T_{w_k}}(u) = L_{T_i}(u)` for
   `u ∈ V(T_i)`, and `L(T_{w_k}) = ∑ i, L(T_i)`.

## Main declarations

- `Papers.arxiv_2303_06432.sum_card_sub_one_add_one_eq_card_pointedWedgeVertex`,
  `Papers.arxiv_2303_06432.card_pointedWedgeVertex`
- `Papers.arxiv_2303_06432.multiWedge_dist_map_root`,
  `Papers.arxiv_2303_06432.multiWedge_dist_map_same`,
  `Papers.arxiv_2303_06432.multiWedge_dist_map_diff`
- `Papers.arxiv_2303_06432.diam_le_multiWedge_diam`,
  `Papers.arxiv_2303_06432.distWeight_multiWedge_root`,
  `Papers.arxiv_2303_06432.distWeight_multiWedge_map`,
  `Papers.arxiv_2303_06432.weightCenterSet_multiWedge`,
  `Papers.arxiv_2303_06432.centerParity_multiWedge`,
  `Papers.arxiv_2303_06432.centroidDist_multiWedge_root`,
  `Papers.arxiv_2303_06432.centroidDist_multiWedge_map`,
  `Papers.arxiv_2303_06432.totalCentroidDist_multiWedge`,
  `Papers.arxiv_2303_06432.graphWeight_multiWedge`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3:
  construction `*₁` (`T_{w_k}`) and Observation 3.1 parts (a)–(c) for `T_{w_k}`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted `u ∈ V(T_i)` domain qualification in
Observation 3.1(c) (`:204`).
-/

public section

namespace SimpleGraph

section MultiWedge

/-- Vertex type of the iterated pointed wedge identifying the roots `w i : V i` at `none`. -/
abbrev PointedWedgeVertex {ι : Type*} {V : ι → Type*} (w : ∀ i, V i) :=
  Option (Σ i : ι, {v : V i // v ≠ w i})

/-- Canonical inclusion of the `i`-th summand `V i` into `PointedWedgeVertex w`, sending `w i` to
`none`. -/
@[expose] def multiWedgeVertexMap {ι : Type*} {V : ι → Type*} (w : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] (v : V i) : PointedWedgeVertex w :=
  if h : v = w i then none else some ⟨i, ⟨v, h⟩⟩

/-- `multiWedgeVertexMap w i` maps the basepoint `w i` to `none`. -/
@[simp]
theorem multiWedgeVertexMap_base {ι : Type*} {V : ι → Type*} (w : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] : multiWedgeVertexMap w i (w i) = none := by
  simp [multiWedgeVertexMap]

/-- `multiWedgeVertexMap w i` maps any non-basepoint `v ≠ w i` to `some ⟨i, ⟨v, hv⟩⟩`. -/
theorem multiWedgeVertexMap_of_ne {ι : Type*} {V : ι → Type*} (w : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] {v : V i} (hv : v ≠ w i) :
    multiWedgeVertexMap w i v = some ⟨i, ⟨v, hv⟩⟩ := by
  simp [multiWedgeVertexMap, hv]

/-- `multiWedgeVertexMap w i` is injective. -/
theorem multiWedgeVertexMap_injective {ι : Type*} {V : ι → Type*} (w : ∀ i, V i) (i : ι)
    [DecidableEq (V i)] : Function.Injective (multiWedgeVertexMap w i) := by
  intro u v huv
  by_cases hu : u = w i <;> by_cases hv : v = w i
  · exact hu.trans hv.symm
  · simp [multiWedgeVertexMap, hu, hv] at huv
  · simp [multiWedgeVertexMap, hu, hv] at huv
  · simp only [multiWedgeVertexMap, hu, hv, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, Subtype.mk.injEq, true_and] at huv
    exact huv

/-- Iterated pointed wedge of a family of graphs `T i` glued at the basepoints `w i`. -/
@[expose] def multiWedge {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i))
    (w : ∀ i, V i) : SimpleGraph (PointedWedgeVertex w) where
  Adj x y := match x, y with
    | none, none => False
    | none, some q => (T q.1).Adj (w q.1) q.2.1
    | some p, none => (T p.1).Adj p.2.1 (w p.1)
    | some p, some q => ∃ h : p.1 = q.1, (T q.1).Adj (h ▸ p.2.1) q.2.1
  symm := ⟨fun x y h ↦ by
    rcases x with _ | ⟨i, u⟩ <;> rcases y with _ | ⟨j, v⟩
    · exact h
    · exact h.symm
    · exact h.symm
    · dsimp only at h
      rcases h with ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨i, u⟩
    · exact h
    · rcases h with ⟨_, hadj⟩
      exact (T i).loopless.irrefl u.1 hadj⟩

/-- Definitional adjacency characterization of `multiWedge`. -/
theorem multiWedge_def {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i)) (w : ∀ i, V i)
    (x y : PointedWedgeVertex w) :
    (multiWedge T w).Adj x y ↔
      match x, y with
      | none, none => False
      | none, some q => (T q.1).Adj (w q.1) q.2.1
      | some p, none => (T p.1).Adj p.2.1 (w p.1)
      | some p, some q => ∃ h : p.1 = q.1, (T q.1).Adj (h ▸ p.2.1) q.2.1 := by
  rfl

/-- Adjacency between `none` and `some q` in `multiWedge`. -/
@[simp]
theorem multiWedge_adj_none_some {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i))
    (w : ∀ i, V i) (q : Σ i : ι, {v : V i // v ≠ w i}) :
    (multiWedge T w).Adj none (some q) ↔ (T q.1).Adj (w q.1) q.2.1 := by
  rfl

/-- Adjacency between two non-root vertices in `multiWedge`. -/
theorem multiWedge_adj_some_some {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i))
    (w : ∀ i, V i) {i j : ι} (u : {v : V i // v ≠ w i}) (v : {v : V j // v ≠ w j}) :
    (multiWedge T w).Adj (some ⟨i, u⟩) (some ⟨j, v⟩) ↔
      ∃ h : i = j, (T j).Adj (h ▸ u.1) v.1 := by
  rfl

/-- Adjacency on images of `multiWedgeVertexMap w i` agrees with adjacency in `T i`. -/
theorem multiWedge_adj_map_map {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i))
    (w : ∀ i, V i) (i : ι) [DecidableEq (V i)] (u v : V i) :
    (multiWedge T w).Adj (multiWedgeVertexMap w i u) (multiWedgeVertexMap w i v) ↔
      (T i).Adj u v := by
  by_cases hu : u = w i <;> by_cases hv : v = w i
  · subst hu; subst hv
    simp [multiWedge]
  · subst hu
    simp [multiWedge, multiWedgeVertexMap, hv]
  · subst hv
    simp [multiWedge, multiWedgeVertexMap, hu]
  · simp [multiWedge, multiWedgeVertexMap, hu, hv]

/-- Canonical graph embedding of `T i` into `multiWedge T w`. -/
@[expose] def Embedding.multiWedgeIn {ι : Type*} {V : ι → Type*} (T : ∀ i, SimpleGraph (V i))
    (w : ∀ i, V i) (i : ι) [DecidableEq (V i)] : T i ↪g multiWedge T w where
  toFun := multiWedgeVertexMap w i
  inj' := multiWedgeVertexMap_injective w i
  map_rel_iff' := multiWedge_adj_map_map T w i _ _

/-- If every `T i` is connected, then `multiWedge T w` is connected. -/
theorem connected_multiWedge {ι : Type*} {V : ι → Type*} {T : ∀ i, SimpleGraph (V i)}
    {w : ∀ i, V i} (hc : ∀ i, (T i).Connected) : (multiWedge T w).Connected := by
  classical
  have hto : ∀ x : PointedWedgeVertex w, (multiWedge T w).Reachable x none := by
    rintro (_ | ⟨i, ⟨u, hu⟩⟩)
    · exact Reachable.refl _
    · obtain ⟨p⟩ := hc i u (w i)
      have hmap := p.map (Embedding.multiWedgeIn T w i).toHom
      rw [← multiWedgeVertexMap_of_ne w i hu, ← multiWedgeVertexMap_base w i]
      exact ⟨hmap⟩
  refine ⟨fun x y ↦ (hto x).trans (hto y).symm⟩

private theorem multiWedge_walk_subset_of_nodup_to_none {ι : Type*} {V : ι → Type*}
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i} {i : ι} [DecidableEq (V i)]
    {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b) (hb : b = none)
    (hn : q.support.Nodup) (ha : ∃ u : {x : V i // x ≠ w i}, a = some ⟨i, u⟩) :
    ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
  induction q with
  | nil =>
    obtain ⟨u, h⟩ := ha
    simp [hb] at h
  | @cons a c b hadj r ih =>
    subst hb
    obtain ⟨u, rfl⟩ := ha
    simp only [Walk.support_cons, List.nodup_cons] at hn
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨u.1, multiWedgeVertexMap_of_ne w i u.2⟩
    · rcases c with _ | ⟨j, v⟩
      · cases r with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact ⟨w i, multiWedgeVertexMap_base w i⟩
        | cons hadj' r' =>
          exfalso
          simp only [Walk.support_cons, List.nodup_cons] at hn
          exact hn.2.1 r'.end_mem_support
      · rw [multiWedge_adj_some_some] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact ih rfl hn.2 ⟨v, rfl⟩ z hz

private theorem multiWedge_walk_subset_of_not_none {ι : Type*} {V : ι → Type*}
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i} {i : ι} [DecidableEq (V i)]
    {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b) (hnone : none ∉ q.support)
    (ha : ∃ u : {x : V i // x ≠ w i}, a = some ⟨i, u⟩) :
    ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    obtain ⟨u, rfl⟩ := ha
    exact ⟨u.1, multiWedgeVertexMap_of_ne w i u.2⟩
  | @cons a c b hadj r ih =>
    have hc_ne : c ≠ none := fun h ↦ by
      subst h
      exact hnone (List.mem_cons_of_mem _ r.start_mem_support)
    rcases c with _ | ⟨j, v⟩
    · exact absurd rfl hc_ne
    · obtain ⟨u, rfl⟩ := ha
      rw [multiWedge_adj_some_some] at hadj
      rcases hadj with ⟨rfl, _⟩
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨u.1, multiWedgeVertexMap_of_ne w i u.2⟩
      · exact ih (fun hr ↦ hnone (List.mem_cons_of_mem _ hr)) ⟨v, rfl⟩ z hz

private theorem multiWedge_lift_walk {ι : Type*} {V : ι → Type*}
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i} {i : ι} [DecidableEq (V i)]
    {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b)
    (hq : ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i)) :
    ∃ (u v : V i) (hu : multiWedgeVertexMap w i u = a) (hv : multiWedgeVertexMap w i v = b)
      (p : (T i).Walk u v), p.length = q.length ∧
        (p.map (Embedding.multiWedgeIn T w i).toHom).copy hu hv = q := by
  induction q with
  | nil =>
    obtain ⟨u, hu⟩ := hq _ (Walk.start_mem_support _)
    exact ⟨u, u, hu, hu, .nil, rfl, by subst hu; rfl⟩
  | @cons a c b hadj r ih =>
    obtain ⟨u, hu⟩ := hq _ (Walk.start_mem_support _)
    obtain ⟨v₀, v, hv₀, hv, p', hlen, hmap⟩ := ih (fun z hz ↦ hq z (by simp [hz]))
    have hadj' : (T i).Adj u v₀ :=
      (multiWedge_adj_map_map T w i u v₀).mp (by rw [hu, hv₀]; exact hadj)
    refine ⟨u, v, hu, hv, .cons hadj' p', by simp [hlen], ?_⟩
    subst hu hv₀ hv hmap
    rfl

/-- `multiWedge T w` is a tree if and only if every `T i` is a tree. -/
theorem multiWedge_isTree_iff {ι : Type*} {V : ι → Type*} {T : ∀ i, SimpleGraph (V i)}
    {w : ∀ i, V i} : (multiWedge T w).IsTree ↔ ∀ i : ι, (T i).IsTree := by
  classical
  constructor
  · intro hT i
    have : Nonempty (V i) := ⟨w i⟩
    have hconn : (T i).Connected := by
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨q, hq_path⟩ := (hT.connected (multiWedgeVertexMap w i u)
        (multiWedgeVertexMap w i v)).exists_isPath
      have hsub : ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
        by_cases hnone : none ∈ q.support
        · intro z hz
          rw [← Walk.take_spec q hnone, Walk.mem_support_append_iff] at hz
          have hto : ∀ {x : V i} (r : (multiWedge T w).Walk (multiWedgeVertexMap w i x) none),
              r.support.Nodup → ∀ y ∈ r.support, y ∈ Set.range (multiWedgeVertexMap w i) := by
            intro x r hr y hy
            by_cases hx : x = w i
            · subst hx
              generalize hstart : multiWedgeVertexMap w i (w i) = s at r hr hy
              have hs : s = none := hstart.symm.trans (multiWedgeVertexMap_base w i)
              subst hs
              cases r with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hy
                subst hy
                exact ⟨w i, multiWedgeVertexMap_base w i⟩
              | cons _ r' =>
                exfalso
                simp only [Walk.support_cons, List.nodup_cons] at hr
                exact hr.1 r'.end_mem_support
            · exact multiWedge_walk_subset_of_nodup_to_none r rfl hr
                ⟨⟨x, hx⟩, multiWedgeVertexMap_of_ne w i hx⟩ y hy
          rcases hz with hz | hz
          · exact hto (q.takeUntil none hnone) (hq_path.takeUntil hnone).support_nodup z hz
          · exact hto (q.dropUntil none hnone).reverse
              (hq_path.dropUntil hnone).reverse.support_nodup z
              (Walk.support_reverse _ ▸ List.mem_reverse.mpr hz)
        · have hu : u ≠ w i := fun h ↦ hnone
            (by rw [← multiWedgeVertexMap_base w i, ← h]; exact q.start_mem_support)
          exact multiWedge_walk_subset_of_not_none q hnone
            ⟨⟨u, hu⟩, multiWedgeVertexMap_of_ne w i hu⟩
      obtain ⟨u', v', hu', hv', p, _, _⟩ := multiWedge_lift_walk q hsub
      rcases multiWedgeVertexMap_injective w i hu' with rfl
      rcases multiWedgeVertexMap_injective w i hv' with rfl
      exact ⟨p⟩
    have hacyc : (T i).IsAcyclic := fun u c hc ↦
      hT.isAcyclic (c.map (Embedding.multiWedgeIn T w i).toHom)
        (hc.map (Embedding.multiWedgeIn T w i).injective)
    exact ⟨hconn, hacyc⟩
  · intro hT
    refine ⟨connected_multiWedge fun i ↦ (hT i).connected, ?_⟩
    intro a c hc
    by_cases hnone : none ∈ c.support
    · have hc' : (c.rotate none hnone).IsCycle := hc.rotate hnone
      generalize hc'_eq : c.rotate none hnone = c' at hc'
      cases c' with
      | nil => exact hc'.ne_nil rfl
      | @cons _ b _ hadj r =>
        rcases b with _ | ⟨i, u⟩
        · exact hadj
        · have hr_nodup : r.support.Nodup := by
            have htail := hc'.support_nodup
            simpa [Walk.support_cons] using htail
          have hsub : ∀ z ∈ (Walk.cons hadj r).support,
              z ∈ Set.range (multiWedgeVertexMap w i) := by
            intro z hz
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ⟨w i, multiWedgeVertexMap_base w i⟩
            · exact multiWedge_walk_subset_of_nodup_to_none r rfl hr_nodup ⟨u, rfl⟩ z hz
          obtain ⟨u₁, u₂, hu₁, hu₂, p, _, hmap⟩ := multiWedge_lift_walk (Walk.cons hadj r) hsub
          have hu_eq : u₁ = u₂ := multiWedgeVertexMap_injective w i (hu₁.trans hu₂.symm)
          subst hu_eq
          have hp_cyc : p.IsCycle := by
            have hpmap : (p.map (Embedding.multiWedgeIn T w i).toHom).IsCycle := by
              rw [← Walk.isCycle_copy (p := p.map (Embedding.multiWedgeIn T w i).toHom) hu₁,
                hmap]
              exact hc'
            exact hpmap.of_map
          exact (hT i).isAcyclic p hp_cyc
    · rcases a with _ | ⟨i, u⟩
      · exact hnone c.start_mem_support
      · have hsub := multiWedge_walk_subset_of_not_none c hnone ⟨u, rfl⟩
        obtain ⟨u₁, u₂, hu₁, hu₂, p, _, hmap⟩ := multiWedge_lift_walk c hsub
        have hu_eq : u₁ = u₂ := multiWedgeVertexMap_injective w i (hu₁.trans hu₂.symm)
        subst hu_eq
        have hp_cyc : p.IsCycle := by
          have hpmap : (p.map (Embedding.multiWedgeIn T w i).toHom).IsCycle := by
            rw [← Walk.isCycle_copy (p := p.map (Embedding.multiWedgeIn T w i).toHom) hu₁, hmap]
            exact hc
          exact hpmap.of_map
        exact (hT i).isAcyclic p hp_cyc

end MultiWedge

end SimpleGraph

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Cardinality and Sum Decomposition on `PointedWedgeVertex` -/

section Cardinality

private def vertexSplitEquiv {α : Type*} [DecidableEq α] (a : α) :
    α ≃ Unit ⊕ {v : α // v ≠ a} where
  toFun v := if hv : v = a then Sum.inl () else Sum.inr ⟨v, hv⟩
  invFun s := match s with | Sum.inl () => a | Sum.inr u => u.1
  left_inv v := by by_cases hv : v = a <;> simp [hv]
  right_inv s := by
    cases s with
    | inl u => simp
    | inr u => simp [u.2]

private theorem card_pointedBranch {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card {v : V // v ≠ w} = Fintype.card V - 1 := by
  have hc := Fintype.card_congr (vertexSplitEquiv w)
  rw [Fintype.card_sum, Fintype.card_unit] at hc
  omega

/-- Relation between `∑ i, (|V i| - 1) + 1` and `|PointedWedgeVertex w|`. -/
theorem sum_card_sub_one_add_one_eq_card_pointedWedgeVertex {ι : Type*} {V : ι → Type*}
    [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : ∀ i, V i) :
    (∑ i : ι, (Fintype.card (V i) - 1)) + 1 = Fintype.card (PointedWedgeVertex w) := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp_rw [card_pointedBranch]

/-- Observation 3.1(a) for `T_{w_k}`: `|V(T_{w_k})| = ∑ i, |V(T i)| - |ι| + 1`. -/
theorem card_pointedWedgeVertex {ι : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : ∀ i, V i) :
    Fintype.card (PointedWedgeVertex w) = (∑ i : ι, Fintype.card (V i)) - Fintype.card ι + 1 := by
  rw [← sum_card_sub_one_add_one_eq_card_pointedWedgeVertex w]
  have hadd : (∑ i : ι, (Fintype.card (V i) - 1)) + Fintype.card ι =
      ∑ i : ι, Fintype.card (V i) :=
    calc
      (∑ i : ι, (Fintype.card (V i) - 1)) + Fintype.card ι
          = (∑ i : ι, (Fintype.card (V i) - 1)) + ∑ _i : ι, 1 := by simp
      _ = ∑ i : ι, ((Fintype.card (V i) - 1) + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ i : ι, Fintype.card (V i) := Finset.sum_congr rfl fun i _ ↦ by
        have hpos : 1 ≤ Fintype.card (V i) := Fintype.card_pos_iff.mpr ⟨w i⟩
        omega
  omega

private theorem sum_pointedWedgeVertex {ι : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {M : Type*} [AddCommMonoid M]
    (w : ∀ i, V i) (f : PointedWedgeVertex w → M) :
    ∑ x : PointedWedgeVertex w, f x =
      f none + ∑ i : ι, ∑ u : {v : V i // v ≠ w i}, f (some ⟨i, u⟩) := by
  let e : PointedWedgeVertex w ≃ Unit ⊕ (Σ i : ι, {v : V i // v ≠ w i}) :=
    { toFun := fun x ↦ match x with | none => Sum.inl () | some p => Sum.inr p
      invFun := fun s ↦ match s with | Sum.inl () => none | Sum.inr p => some p
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨⟩ | p <;> rfl }
  rw [Fintype.sum_equiv e _
      (fun s ↦ match s with | Sum.inl () => f none | Sum.inr p => f (some p))
      (fun x ↦ by cases x <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]

private theorem sum_eq_add_sum_branch {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (a : α) (g : α → M) :
    ∑ v : α, g v = g a + ∑ u : {v : α // v ≠ a}, g u.1 := by
  rw [Fintype.sum_equiv (vertexSplitEquiv a) _
      (fun s ↦ match s with | Sum.inl () => g a | Sum.inr u => g u.1)
      (fun v ↦ by by_cases hv : v = a <;> simp [vertexSplitEquiv, hv]),
    Fintype.sum_sum_type, Fintype.sum_unique]

end Cardinality

/-! ### 2. Exact Geodesic Distances in `multiWedge` -/

section Distance

variable {ι : Type*} {V : ι → Type*}

private theorem range_multiWedgeVertexMap_eq {w : ∀ i, V i} (i : ι) [DecidableEq (V i)] :
    Set.range (multiWedgeVertexMap w i) =
      {x : PointedWedgeVertex w |
        x = none ∨ ∃ (v : V i) (hv : v ≠ w i), x = some ⟨i, ⟨v, hv⟩⟩} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨w i, multiWedgeVertexMap_base w i⟩)
    (fun ⟨v, hv, hx⟩ ↦ hx ▸ ⟨v, multiWedgeVertexMap_of_ne w i hv⟩)⟩
  rintro ⟨v, rfl⟩
  by_cases hv : v = w i
  · exact Or.inl (by simp [hv])
  · exact Or.inr ⟨v, hv, multiWedgeVertexMap_of_ne w i hv⟩

private theorem walk_mem_range_of_not_mem_none {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b)
    (hnone : none ∉ q.support) (ha : ∃ u : {x : V i // x ≠ w i}, a = some ⟨i, u⟩) :
    ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    obtain ⟨u, rfl⟩ := ha
    rw [range_multiWedgeVertexMap_eq]
    exact Or.inr ⟨u.1, u.2, rfl⟩
  | @cons a c b hadj r ih =>
    have hc_ne : c ≠ none := fun h ↦ by
      subst h
      exact hnone (List.mem_cons_of_mem _ r.start_mem_support)
    rcases c with _ | ⟨j, v⟩
    · exact absurd rfl hc_ne
    · obtain ⟨u, rfl⟩ := ha
      rw [multiWedge_adj_some_some] at hadj
      rcases hadj with ⟨hij, _⟩
      subst hij
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · rw [range_multiWedgeVertexMap_eq]
        exact Or.inr ⟨u.1, u.2, rfl⟩
      · exact ih (fun hr ↦ hnone (List.mem_cons_of_mem _ hr)) ⟨v, rfl⟩ z hz

private theorem walk_nil_of_eq_of_nodup {α : Type*} {G : SimpleGraph α} {a b : α}
    (q : G.Walk a b) (ha : a = b) (hn : q.support.Nodup) : q.Nil := by
  cases q with
  | nil => exact .nil
  | cons hadj r =>
    exfalso
    subst ha
    simp only [Walk.support_cons, List.nodup_cons] at hn
    exact hn.1 r.end_mem_support

private theorem walk_to_root_mem_range_aux {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b)
    (hb : b = none) (hnodup : q.support.Nodup)
    (ha : ∃ u : {x : V i // x ≠ w i}, a = some ⟨i, u⟩) :
    ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
  induction q with
  | nil =>
    obtain ⟨u, h⟩ := ha
    simp [hb] at h
  | @cons a c b hadj r ih =>
    subst hb
    obtain ⟨u, rfl⟩ := ha
    simp only [Walk.support_cons, List.nodup_cons] at hnodup
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [range_multiWedgeVertexMap_eq]
      exact Or.inr ⟨u.1, u.2, rfl⟩
    · rcases c with _ | ⟨j, v⟩
      · cases walk_nil_of_eq_of_nodup r rfl hnodup.2
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨w i, multiWedgeVertexMap_base w i⟩
      · rw [multiWedge_adj_some_some] at hadj
        rcases hadj with ⟨hij, _⟩
        subst hij
        exact ih rfl hnodup.2 ⟨v, rfl⟩ z hz

private theorem eq_end_of_mem_support_of_nil {α : Type*} {G : SimpleGraph α} {a b z : α}
    {q : G.Walk a b} (hq : q.Nil) (hz : z ∈ q.support) : z = b := by
  cases hq
  simpa using hz

private theorem walk_map_to_root_mem_range {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] {u : V i}
    (q : (multiWedge T w).Walk (multiWedgeVertexMap w i u) none)
    (hq : q.support.Nodup) : ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
  by_cases hu : u = w i
  · subst hu
    have hnil := walk_nil_of_eq_of_nodup q (multiWedgeVertexMap_base w i) hq
    intro z hz
    rw [eq_end_of_mem_support_of_nil hnil hz]
    exact ⟨w i, multiWedgeVertexMap_base w i⟩
  · exact walk_to_root_mem_range_aux q rfl hq ⟨⟨u, hu⟩, multiWedgeVertexMap_of_ne w i hu⟩

private theorem exists_walk_map_of_subset_range {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] {a b : PointedWedgeVertex w} (q : (multiWedge T w).Walk a b)
    (hq : ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i)) :
    ∃ (u v : V i) (hu : (Embedding.multiWedgeIn T w i).toHom u = a)
      (hv : (Embedding.multiWedgeIn T w i).toHom v = b) (p : (T i).Walk u v),
      p.length = q.length ∧ (p.map (Embedding.multiWedgeIn T w i).toHom).copy hu hv = q := by
  induction q with
  | nil =>
    obtain ⟨u, hu⟩ := hq _ (Walk.start_mem_support _)
    have hu' : (Embedding.multiWedgeIn T w i).toHom u = _ := hu
    exact ⟨u, u, hu', hu', .nil, rfl, by subst hu'; rfl⟩
  | @cons a c b hadj r ih =>
    obtain ⟨u, hu⟩ := hq _ (Walk.start_mem_support _)
    have hu' : (Embedding.multiWedgeIn T w i).toHom u = a := hu
    obtain ⟨v₀, v, hv₀, hv, p', hlen, hmap⟩ := ih (fun z hz ↦ hq z (by simp [hz]))
    have hadj' : (T i).Adj u v₀ := by
      rw [← hu', ← hv₀] at hadj
      exact (multiWedge_adj_map_map T w i u v₀).mp hadj
    refine ⟨u, v, hu', hv, .cons hadj' p', by simp [hlen], ?_⟩
    subst hu' hv₀ hv hmap
    rfl

private theorem reach_map_root {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] (hc : (T i).Connected) (u : V i) :
    (multiWedge T w).Reachable (multiWedgeVertexMap w i u) none := by
  obtain ⟨p⟩ := hc u (w i)
  rw [← multiWedgeVertexMap_base w i]
  exact ⟨p.map (Embedding.multiWedgeIn T w i).toHom⟩

/-- Distance from `multiWedgeVertexMap w i u` to the shared root `none` equals
`(T i).dist u (w i)`. -/
theorem multiWedge_dist_map_root {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] (hc : (T i).Connected) (u : V i) :
    (multiWedge T w).dist (multiWedgeVertexMap w i u) none = (T i).dist u (w i) := by
  apply le_antisymm
  · obtain ⟨p, _, hlen⟩ := hc.exists_path_of_dist u (w i)
    have h_end : (Embedding.multiWedgeIn T w i).toHom (w i) = none :=
      multiWedgeVertexMap_base w i
    have hlen_copy :
        ((p.map (Embedding.multiWedgeIn T w i).toHom).copy rfl h_end).length =
          (T i).dist u (w i) := by
      rw [Walk.length_copy, Walk.length_map]
      exact hlen
    rw [← hlen_copy]
    exact SimpleGraph.dist_le _
  · obtain ⟨q, hq_path, hlen⟩ := (reach_map_root hc u).exists_path_of_dist
    obtain ⟨u', v', hu', hv', p, hp_len, _⟩ := exists_walk_map_of_subset_range q
      (walk_map_to_root_mem_range q hq_path.support_nodup)
    rcases (Embedding.multiWedgeIn T w i).injective hu' with rfl
    rcases (Embedding.multiWedgeIn T w i).injective
      (hv'.trans (multiWedgeVertexMap_base w i).symm) with rfl
    calc
      (T i).dist u' (w i) ≤ p.length := SimpleGraph.dist_le p
      _ = q.length := hp_len
      _ = (multiWedge T w).dist (multiWedgeVertexMap w i u') none := hlen

private theorem none_mem_support_of_walk_diff {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i j : ι} [DecidableEq (V i)] [DecidableEq (V j)] (hij : i ≠ j) {u : V i} {v : V j}
    (hu : u ≠ w i) (hv : v ≠ w j)
    (q : (multiWedge T w).Walk (multiWedgeVertexMap w i u) (multiWedgeVertexMap w j v)) :
    none ∈ q.support := by
  by_contra hnone
  have hmem := walk_mem_range_of_not_mem_none q hnone
    ⟨⟨u, hu⟩, multiWedgeVertexMap_of_ne w i hu⟩ _ q.end_mem_support
  rw [multiWedgeVertexMap_of_ne w j hv, range_multiWedgeVertexMap_eq] at hmem
  simp only [Set.mem_ofPred_eq, Option.some.injEq, Sigma.mk.injEq, reduceCtorEq, false_or]
    at hmem
  exact hij hmem.choose_spec.choose_spec.1.symm

/-- Distance between vertices in the same branch `i` of `multiWedge T w` equals `(T i).dist u v`.
-/
theorem multiWedge_dist_map_same {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i : ι} [DecidableEq (V i)] (hc : (T i).Connected) (u v : V i) :
    (multiWedge T w).dist (multiWedgeVertexMap w i u) (multiWedgeVertexMap w i v) =
      (T i).dist u v := by
  apply le_antisymm
  · obtain ⟨p, _, hlen⟩ := hc.exists_path_of_dist u v
    calc
      (multiWedge T w).dist (multiWedgeVertexMap w i u) (multiWedgeVertexMap w i v)
          ≤ (p.map (Embedding.multiWedgeIn T w i).toHom).length := SimpleGraph.dist_le _
      _ = (T i).dist u v := by
        rw [Walk.length_map]
        exact hlen
  · obtain ⟨p⟩ := hc u v
    have hreach : (multiWedge T w).Reachable (multiWedgeVertexMap w i u)
        (multiWedgeVertexMap w i v) :=
      ⟨p.map (Embedding.multiWedgeIn T w i).toHom⟩
    obtain ⟨q, hq_path, hlen⟩ := hreach.exists_path_of_dist
    have hsub : ∀ z ∈ q.support, z ∈ Set.range (multiWedgeVertexMap w i) := by
      let _ : DecidableEq (PointedWedgeVertex w) := Classical.decEq _
      by_cases hnone : none ∈ q.support
      · intro z hz
        rw [← Walk.take_spec q hnone, Walk.mem_support_append_iff] at hz
        rcases hz with hz | hz
        · exact walk_map_to_root_mem_range (q.takeUntil none hnone)
            (hq_path.takeUntil hnone).support_nodup z hz
        · exact walk_map_to_root_mem_range (q.dropUntil none hnone).reverse
            (hq_path.dropUntil hnone).reverse.support_nodup z
            (Walk.support_reverse _ ▸ List.mem_reverse.mpr hz)
      · have hu : u ≠ w i := fun h ↦ hnone
          (by rw [← multiWedgeVertexMap_base w i, ← h]; exact q.start_mem_support)
        exact walk_mem_range_of_not_mem_none q hnone ⟨⟨u, hu⟩, multiWedgeVertexMap_of_ne w i hu⟩
    obtain ⟨u', v', hu', hv', r, hr_len, _⟩ := exists_walk_map_of_subset_range q hsub
    rcases (Embedding.multiWedgeIn T w i).injective hu' with rfl
    rcases (Embedding.multiWedgeIn T w i).injective hv' with rfl
    calc
      (T i).dist u' v' ≤ r.length := SimpleGraph.dist_le r
      _ = q.length := hr_len
      _ = (multiWedge T w).dist (multiWedgeVertexMap w i u') (multiWedgeVertexMap w i v') := hlen

/-- Distance between vertices in distinct branches `i ≠ j` equals
`(T i).dist u (w i) + (T j).dist v (w j)`. -/
theorem multiWedge_dist_map_diff {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    {i j : ι} [DecidableEq (V i)] [DecidableEq (V j)] (hci : (T i).Connected)
    (hcj : (T j).Connected) (hij : i ≠ j) (u : V i) (v : V j) :
    (multiWedge T w).dist (multiWedgeVertexMap w i u) (multiWedgeVertexMap w j v) =
      (T i).dist u (w i) + (T j).dist v (w j) := by
  apply le_antisymm
  · have htri := (reach_map_root hci u).dist_triangle_left (multiWedgeVertexMap w j v)
    rw [multiWedge_dist_map_root hci u, dist_comm (G := multiWedge T w) (u := none),
      multiWedge_dist_map_root hcj v] at htri
    exact htri
  · by_cases hu : u = w i
    · subst hu
      simp only [multiWedgeVertexMap_base, dist_self, zero_add]
      rw [dist_comm (G := multiWedge T w) (u := none), multiWedge_dist_map_root hcj v, dist_comm]
    · by_cases hv : v = w j
      · subst hv
        simp only [multiWedgeVertexMap_base, dist_self, add_zero]
        rw [multiWedge_dist_map_root hci u]
      · let _ : DecidableEq (PointedWedgeVertex w) := Classical.decEq _
        obtain ⟨q, _, hlen⟩ :=
          ((reach_map_root hci u).trans (reach_map_root hcj v).symm).exists_path_of_dist
        have hnone := none_mem_support_of_walk_diff hij hu hv q
        have h1 : (multiWedge T w).dist (multiWedgeVertexMap w i u) none ≤
            (q.takeUntil none hnone).length := SimpleGraph.dist_le _
        have h2 : (multiWedge T w).dist none (multiWedgeVertexMap w j v) ≤
            (q.dropUntil none hnone).length := SimpleGraph.dist_le _
        have hsum : (q.takeUntil none hnone).length + (q.dropUntil none hnone).length =
            q.length := by
          rw [← Walk.length_append, Walk.take_spec]
        rw [multiWedge_dist_map_root hci u] at h1
        rw [dist_comm (G := multiWedge T w) (u := none), multiWedge_dist_map_root hcj v] at h2
        omega

end Distance

/-! ### 3. Observation 3.1 for `T_{w_k}` -/

section Observation31

variable {ι : Type*} {V : ι → Type*}

/-- Observation 3.1(b) for `T_{w_k}`: `diam(T i) ≤ diam(multiWedge T w)` for every `i`. -/
theorem diam_le_multiWedge_diam [Finite ι] [∀ i, Finite (V i)] {T : ∀ i, SimpleGraph (V i)}
    {w : ∀ i, V i} (hc : ∀ i, (T i).Connected) (i : ι) :
    (T i).diam ≤ (multiWedge T w).diam := by
  classical
  have : Nonempty (V i) := ⟨w i⟩
  obtain ⟨u, v, huv⟩ := (T i).exists_dist_eq_diam
  have hediam : (multiWedge T w).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (connected_multiWedge hc)
  calc
    (T i).diam = (T i).dist u v := huv.symm
    _ = (multiWedge T w).dist (multiWedgeVertexMap w i u) (multiWedgeVertexMap w i v) :=
      (multiWedge_dist_map_same (hc i) u v).symm
    _ ≤ (multiWedge T w).diam := SimpleGraph.dist_le_diam hediam

/-- Distance weight of the shared root `none` in `multiWedge T w`. -/
theorem distWeight_multiWedge_root [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} (w : ∀ i, V i) (hc : ∀ i, (T i).Connected) :
    (multiWedge T w).distWeight none = ∑ i : ι, (T i).distWeight (w i) := by
  rw [SimpleGraph.distWeight_def, sum_pointedWedgeVertex]
  simp only [dist_self, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : ∑ u : {v : V j // v ≠ w j}, (multiWedge T w).dist none (some ⟨j, u⟩) =
      ∑ u : {v : V j // v ≠ w j}, (T j).dist (w j) u.1 := Finset.sum_congr rfl fun u _ ↦ by
    rw [← multiWedgeVertexMap_of_ne w j u.2, dist_comm, multiWedge_dist_map_root (hc j) u.1,
      dist_comm]
  rw [hs, SimpleGraph.distWeight_def, sum_eq_add_sum_branch (w j), dist_self, zero_add]

/-- Distance weight of `multiWedgeVertexMap w i v` in `multiWedge T w`. -/
theorem distWeight_multiWedge_map [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {T : ∀ i, SimpleGraph (V i)} (w : ∀ i, V i)
    (hc : ∀ j, (T j).Connected) (i : ι) (v : V i) :
    (multiWedge T w).distWeight (multiWedgeVertexMap w i v) + (T i).distWeight (w i) =
      (T i).distWeight v + (∑ j : ι, (T j).distWeight (w j)) +
        (∑ j ∈ Finset.univ.erase i, (Fintype.card (V j) - 1)) * (T i).dist v (w i) := by
  rw [SimpleGraph.distWeight_def, sum_pointedWedgeVertex]
  have hroot : (multiWedge T w).dist (multiWedgeVertexMap w i v) none = (T i).dist v (w i) :=
    multiWedge_dist_map_root (hc i) v
  have hi_branch : (T i).dist v (w i) +
      ∑ u : {x : V i // x ≠ w i},
        (multiWedge T w).dist (multiWedgeVertexMap w i v) (some ⟨i, u⟩) =
      (T i).distWeight v := by
    have hcongr : ∑ u : {x : V i // x ≠ w i},
        (multiWedge T w).dist (multiWedgeVertexMap w i v) (some ⟨i, u⟩) =
        ∑ u : {x : V i // x ≠ w i}, (T i).dist v u.1 := Finset.sum_congr rfl fun u _ ↦ by
      rw [← multiWedgeVertexMap_of_ne w i u.2, multiWedge_dist_map_same (hc i) v u.1]
    rw [hcongr, SimpleGraph.distWeight_def, sum_eq_add_sum_branch (w i)]
  have hj_branch : ∀ j ∈ Finset.univ.erase i,
      ∑ u : {x : V j // x ≠ w j},
        (multiWedge T w).dist (multiWedgeVertexMap w i v) (some ⟨j, u⟩) =
        (T j).distWeight (w j) + (Fintype.card (V j) - 1) * (T i).dist v (w i) := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcongr : ∑ u : {x : V j // x ≠ w j},
        (multiWedge T w).dist (multiWedgeVertexMap w i v) (some ⟨j, u⟩) =
        ∑ u : {x : V j // x ≠ w j}, ((T j).dist (w j) u.1 + (T i).dist v (w i)) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [← multiWedgeVertexMap_of_ne w j u.2,
          multiWedge_dist_map_diff (hc i) (hc j) hij v u.1, dist_comm (u := u.1)]
        omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_pointedBranch (w j), smul_eq_mul,
      show (T j).distWeight (w j) = ∑ u : {x : V j // x ≠ w j}, (T j).dist (w j) u.1 from by
        rw [SimpleGraph.distWeight_def, sum_eq_add_sum_branch (w j), dist_self, zero_add]]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ ∑ u : {x : V j // x ≠ w j},
      (multiWedge T w).dist (multiWedgeVertexMap w i v) (some ⟨j, u⟩)) (Finset.mem_univ i)).symm
  have herase : ∑ j ∈ Finset.univ.erase i,
      ((T j).distWeight (w j) + (Fintype.card (V j) - 1) * (T i).dist v (w i)) =
      (∑ j ∈ Finset.univ.erase i, (T j).distWeight (w j)) +
        (∑ j ∈ Finset.univ.erase i, (Fintype.card (V j) - 1)) * (T i).dist v (w i) := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hsum_full := Finset.add_sum_erase Finset.univ
    (fun j ↦ (T j).distWeight (w j)) (Finset.mem_univ i)
  rw [hroot, hsplit, Finset.sum_congr rfl hj_branch, herase]
  omega

/-- The unique weight center of `multiWedge T w` is `none` whenever each `T i` has unique weight
center `{w i}`. -/
theorem weightCenterSet_multiWedge [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hW : ∀ i, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).weightCenterSet = {none} := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hlt : ∀ x : PointedWedgeVertex w, x ≠ none →
      (multiWedge T w).distWeight none < (multiWedge T w).distWeight x := by
    intro x hx
    rcases x with _ | ⟨i, ⟨v, hv⟩⟩
    · exact absurd rfl hx
    · rw [← multiWedgeVertexMap_of_ne w i hv]
      have h1 := distWeight_multiWedge_root w hc (T := T)
      have h2 := distWeight_multiWedge_map w hc i v
      have hlt_i := distWeight_lt_of_weightCenterSet_eq_singleton (hW i) hv
      omega
  have hnone_gw : (multiWedge T w).distWeight none = (multiWedge T w).graphWeight := by
    obtain ⟨m, hm⟩ := (multiWedge T w).exists_distWeight_eq_graphWeight
    by_cases hm0 : m = none
    · rwa [← hm0]
    · have := hlt m hm0
      have hle := (multiWedge T w).graphWeight_le_distWeight none
      omega
  ext x
  rw [SimpleGraph.mem_weightCenterSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hx_ne ↦ ?_, fun hx ↦ hx ▸ hnone_gw⟩
  have hlt_x := hlt x hx_ne
  omega

/-- The center parity of `multiWedge T w` is `1`. -/
theorem centerParity_multiWedge [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hW : ∀ i, (T i).weightCenterSet = {w i}) :
    centerParity (multiWedge T w) = 1 :=
  centerParity_eq_one_of_weightCenterSet_eq_singleton (weightCenterSet_multiWedge hc hW)

/-- The centroid distance of the shared root `none` in `multiWedge T w` is `0`. -/
theorem centroidDist_multiWedge_root [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hW : ∀ i, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).centroidDist none = 0 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_multiWedge hc hW),
    dist_self]

/-- Observation 3.1(c) for `T_{w_k}`: for `u : V i`,
`(multiWedge T w).centroidDist (multiWedgeVertexMap w i u) = (T i).centroidDist u`. -/
theorem centroidDist_multiWedge_map [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ j, (T j).Connected) (hW : ∀ j, (T j).weightCenterSet = {w j}) (i : ι) (u : V i) :
    (multiWedge T w).centroidDist (multiWedgeVertexMap w i u) = (T i).centroidDist u := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_multiWedge hc hW),
    centroidDist_eq_dist_of_weightCenterSet_eq_singleton (hW i), multiWedge_dist_map_root (hc i) u]

/-- Total centroid-distance additivity for `T_{w_k}`:
`(multiWedge T w).totalCentroidDist = ∑ i, (T i).totalCentroidDist`. -/
theorem totalCentroidDist_multiWedge [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hW : ∀ i, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).totalCentroidDist = ∑ i : ι, (T i).totalCentroidDist := by
  rw [SimpleGraph.totalCentroidDist_def, sum_pointedWedgeVertex,
    centroidDist_multiWedge_root hc hW, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ u : {x : V i // x ≠ w i}, (multiWedge T w).centroidDist (some ⟨i, u⟩) =
      ∑ u : {x : V i // x ≠ w i}, (T i).centroidDist u.1 := Finset.sum_congr rfl fun u _ ↦ by
    rw [← multiWedgeVertexMap_of_ne w i u.2, centroidDist_multiWedge_map hc hW i u.1]
  have hroot_i : (T i).centroidDist (w i) = 0 := by
    rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (hW i), dist_self]
  rw [hcongr, SimpleGraph.totalCentroidDist_def, sum_eq_add_sum_branch (w i), hroot_i, zero_add]

/-- Graph weight additivity for `T_{w_k}`:
`(multiWedge T w).graphWeight = ∑ i, (T i).graphWeight`. -/
theorem graphWeight_multiWedge [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} {w : ∀ i, V i}
    (hc : ∀ i, (T i).Connected) (hW : ∀ i, (T i).weightCenterSet = {w i}) :
    (multiWedge T w).graphWeight = ∑ i : ι, (T i).graphWeight := by
  rw [← totalCentroidDist_eq_graphWeight_of_weightCenterSet_eq_singleton
      (weightCenterSet_multiWedge hc hW), totalCentroidDist_multiWedge hc hW]
  exact Finset.sum_congr rfl fun i _ ↦
    totalCentroidDist_eq_graphWeight_of_weightCenterSet_eq_singleton (hW i)

end Observation31

end Papers.arxiv_2303_06432
