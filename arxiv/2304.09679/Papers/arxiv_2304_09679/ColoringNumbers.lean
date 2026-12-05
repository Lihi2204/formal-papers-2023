module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09679.Construction
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card

/-!
# Linear Bounds on the Strong Coloring Numbers of $G_\ell$

This module formalizes Section 7 of Defrain–Raymond (`arXiv:2304.09679`),
proving that the ribbed graphs $G_\ell$ have strong $r$-coloring numbers bounded above by a linear
function of $r$ (`th:linecol`).

## Main declarations

- `Papers.arxiv_2304_09679.IsStrictStrongReachable`,
  `Papers.arxiv_2304_09679.strictStrongReachable`: strict strong $r$-reachability matching
  the paper's convention ($y <_\sigma x$, so $\mathrm{col}_1(G) = \mathrm{degeneracy}(G)$).
- `Papers.arxiv_2304_09679.mem_strongReachable_iff_strict`,
  `Papers.arxiv_2304_09679.ncard_strongReachable_le_ncard_strict`:
  equivalence and cardinality bridge to `SimpleGraph.strongReachable`.
- `Papers.arxiv_2304_09679.graphDepthOrder`,
  `Papers.arxiv_2304_09679.graphDepthOrder_lt_of_anc_ne`:
  depth-respecting total order $\sigma$ on $V(G_\ell)$.
- `Papers.arxiv_2304_09679.sablier_end_anc`,
  `Papers.arxiv_2304_09679.sablier_internal_anc`: hourglass ancestor property (`cl:sablier`).
- `Papers.arxiv_2304_09679.card_nonrib_strictStrongReachable_le_eight` (`cl:8`):
  at most $8$ non-rib $r$-reachable vertices from any $x$.
- `Papers.arxiv_2304_09679.card_rib_strictStrongReachable_le_two_mul` (`cl:2r`):
  at most $2r$ rib $r$-reachable vertices from any $x$.
- `Papers.arxiv_2304_09679.graph_strictStrongColoringNum_le`,
  `Papers.arxiv_2304_09679.graph_strongColoringNum_le`,
  `Papers.arxiv_2304_09679.graph_class_linear_strictColoringNumbers`,
  `Papers.arxiv_2304_09679.graph_class_linear_coloringNumbers`:
  linear bounds $\mathrm{col}_r(G_\ell) \le 2r + 8$ and $\mathrm{scol}_r(G_\ell) \le 2r + 9$
  (`th:linecol`).

## Source correspondence

- `\label{sec:colnum}`: `Papers.arxiv_2304_09679.IsStrictStrongReachable`.
- `\label{cl:sablier}`: `Papers.arxiv_2304_09679.sablier_end_anc`,
  `Papers.arxiv_2304_09679.sablier_internal_anc`.
- `\label{cl:8}`: `Papers.arxiv_2304_09679.card_nonrib_strictStrongReachable_le_eight`.
- `\label{cl:2r}`: `Papers.arxiv_2304_09679.card_rib_strictStrongReachable_le_two_mul`.
- `\label{th:linecol}`: `Papers.arxiv_2304_09679.graph_strictStrongColoringNum_le`,
  `Papers.arxiv_2304_09679.graph_strongColoringNum_le`,
  `Papers.arxiv_2304_09679.graph_class_linear_coloringNumbers`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

/-- The set of vertices strongly `r`-reachable from `x` in `G` with respect to a linear order `σ`:
vertices `y ≤_σ x` joined to `x` by a path of length `≤ r` whose internal vertices all lie strictly
above `x` in `σ`. -/
def strongReachable {V : Type*} (G : SimpleGraph V) (r : ℕ∞) (σ : LinearOrder V) (x : V) :
    Set V :=
  {y | σ.le y x ∧ ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
    ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w}

private theorem mem_strongReachable_iff {V : Type*} {G : SimpleGraph V} {r : ℕ∞}
    {σ : LinearOrder V} {x y : V} :
    y ∈ G.strongReachable r σ x ↔
      σ.le y x ∧ ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
        ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w :=
  Iff.rfl

private theorem self_mem_strongReachable {V : Type*} (G : SimpleGraph V) (r : ℕ∞)
    (σ : LinearOrder V) (x : V) :
    x ∈ G.strongReachable r σ x := by
  let _ := σ
  refine ⟨le_rfl, .nil, Walk.IsPath.nil, by simp, fun w hw hwx _ ↦ ?_⟩
  simp only [Walk.support_nil, List.mem_singleton] at hw
  exact absurd hw hwx

/-- The strong `r`-coloring number $\mathrm{scol}_r(G)$ of a simple graph `G`: the minimum over all
linear orderings `σ` of `V` of the maximum cardinality of `G.strongReachable r σ x`. -/
noncomputable def strongColoringNum {V : Type*} (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sInf {k : ℕ | ∃ σ : LinearOrder V, ∀ x : V, (G.strongReachable r σ x).ncard ≤ k}

private theorem strongColoringNum_le_iff_forall {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ∞} {k : ℕ} :
    G.strongColoringNum r ≤ k ↔
      ∃ σ : LinearOrder V, ∀ x : V, (G.strongReachable r σ x).ncard ≤ k := by
  constructor
  · intro hle
    classical
    have : Fintype V := Fintype.ofFinite V
    let σ₀ : LinearOrder V :=
      LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    have hne :
        {m : ℕ | ∃ σ : LinearOrder V, ∀ x : V, (G.strongReachable r σ x).ncard ≤ m}.Nonempty := by
      refine ⟨Fintype.card V, σ₀, fun x ↦ ?_⟩
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (G.strongReachable r σ₀ x)) (Set.toFinite _)
    obtain ⟨σ, hσ⟩ := Nat.sInf_mem hne
    exact ⟨σ, fun x ↦ (hσ x).trans hle⟩
  · intro h
    exact Nat.sInf_le h

end SimpleGraph

namespace Papers.arxiv_2304_09679

/-! ### 1. Strict Strong Reachability and Bridge to `PaperLib` -/

/-- Strict strong $r$-reachability in a graph `G` with respect to a linear order `σ`: `y` is
strictly $r$-reachable from `x` if `σ.lt y x` and there is an `x`-`y` path of length `≤ r` whose
internal vertices all lie strictly above `x` in `σ`. -/
def IsStrictStrongReachable {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x y : V) : Prop :=
  σ.lt y x ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ r ∧
    ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w

/-- Definitional expansion of `IsStrictStrongReachable`. -/
theorem isStrictStrongReachable_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x y : V) :
    IsStrictStrongReachable G r σ x y =
      (σ.lt y x ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ r ∧
        ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w) := by
  dsimp [IsStrictStrongReachable]

/-- Characterization of `IsStrictStrongReachable`. -/
theorem isStrictStrongReachable_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x y : V) :
    IsStrictStrongReachable G r σ x y ↔
      σ.lt y x ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ r ∧
        ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w := by
  rw [isStrictStrongReachable_def]

/-- Bridge between `SimpleGraph.strongReachable` and `IsStrictStrongReachable`: a vertex `y` is
non-strictly strongly `r`-reachable from `x` iff `y = x` or `y` is strictly strongly
`r`-reachable from `x`. -/
theorem mem_strongReachable_iff_strict {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (σ : LinearOrder V) (x y : V) :
    y ∈ G.strongReachable (r : ℕ∞) σ x ↔ y = x ∨ IsStrictStrongReachable G r σ x y := by
  let _ := σ
  rw [SimpleGraph.mem_strongReachable_iff, isStrictStrongReachable_iff]
  refine ⟨fun ⟨hle, p, hp, hlen, hint⟩ ↦ ?_, ?_⟩
  · by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨lt_of_le_of_ne hle hyx, p, hp, Nat.cast_le.mp hlen, hint⟩
  · rintro (rfl | ⟨hlt, p, hp, hlen, hint⟩)
    · have hself := G.self_mem_strongReachable (r : ℕ∞) σ y
      rw [SimpleGraph.mem_strongReachable_iff] at hself
      exact hself
    · exact ⟨hlt.le, p, hp, Nat.cast_le.mpr hlen, hint⟩

/-- The set of vertices strictly strongly `r`-reachable from `x` in `G` with respect to `σ`. -/
def strictStrongReachable {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x : V) : Set V :=
  {y | IsStrictStrongReachable G r σ x y}

/-- Definitional expansion of `strictStrongReachable`. -/
theorem strictStrongReachable_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x : V) :
    strictStrongReachable G r σ x = {y | IsStrictStrongReachable G r σ x y} := by
  dsimp [strictStrongReachable]

/-- Membership characterization of `strictStrongReachable`. -/
@[simp]
theorem mem_strictStrongReachable_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    (x y : V) :
    y ∈ strictStrongReachable G r σ x ↔ IsStrictStrongReachable G r σ x y := by
  rw [strictStrongReachable_def]; rfl

/-- Cardinality bound bridging `SimpleGraph.strongReachable` (`ncard`) and `strictStrongReachable`
(`ncard`). -/
theorem ncard_strongReachable_le_ncard_strict {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (σ : LinearOrder V) (x : V) :
    (G.strongReachable (r : ℕ∞) σ x).ncard ≤ (strictStrongReachable G r σ x).ncard + 1 := by
  have hset : G.strongReachable (r : ℕ∞) σ x = insert x (strictStrongReachable G r σ x) := by
    ext y
    simp only [Set.mem_insert_iff, mem_strictStrongReachable_iff]
    exact mem_strongReachable_iff_strict G r σ x y
  rw [hset]
  exact Set.ncard_insert_le x (strictStrongReachable G r σ x)

/-! ### 2. Depth-Respecting Linear Order on $V(G_\ell)$ -/

private def slotTPredRank (s : BagSlot) : ℕ :=
  if s.isTPred then 0 else 1

private noncomputable def graphDepthOrderKey (l : ℕ)
    (v : BlowUpVertex (intervalHeight l)) :
    ℕ ×ₗ ℕ ×ₗ Fin (Fintype.card (BlowUpVertex (intervalHeight l))) :=
  toLex (v.depth, toLex (slotTPredRank v.slot,
    Fintype.equivFin (BlowUpVertex (intervalHeight l)) v))

private lemma graphDepthOrderKey_injective (l : ℕ) :
    Function.Injective (graphDepthOrderKey l) := by
  intro u v huv
  have hpair := toLex.injective huv
  have hinner := toLex.injective (congrArg Prod.snd hpair)
  exact (Fintype.equivFin (BlowUpVertex (intervalHeight l))).injective (congrArg Prod.snd hinner)

/-- Total ordering $\sigma$ on $V(G_\ell)$ ordering vertices primarily by nondecreasing depth
`v.depth`, placing `tpred` vertices before all other slots within each bag, and breaking remaining
ties via `Fintype.equivFin`. -/
@[instance_reducible]
noncomputable def graphDepthOrder (l : ℕ) : LinearOrder (BlowUpVertex (intervalHeight l)) :=
  LinearOrder.lift' (graphDepthOrderKey l) (graphDepthOrderKey_injective l)

/-- Any vertex strictly shallower than another precedes it in `graphDepthOrder l`. -/
theorem graphDepthOrder_lt_of_depth_lt {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hlt : u.depth < v.depth) :
    (graphDepthOrder l).lt u v := by
  change graphDepthOrderKey l u < graphDepthOrderKey l v
  rw [Prod.Lex.lt_iff]
  exact Or.inl hlt

/-- If $\pi(u) \prec \pi(v)$ then $u <_\sigma v$ in `graphDepthOrder l`. -/
theorem graphDepthOrder_lt_of_anc_ne {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hanc : u.node.Anc v.node) (hne : u.node ≠ v.node) :
    (graphDepthOrder l).lt u v := by
  apply graphDepthOrder_lt_of_depth_lt
  rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
  exact BinNode.depth_lt_of_anc_ne hanc hne

private lemma graphDepthOrder_lt_of_depth_eq_tpred {l : ℕ}
    {u v : BlowUpVertex (intervalHeight l)}
    (hdep : u.depth = v.depth) (hu : u.slot.isTPred = true) (hv : v.slot.isTPred = false) :
    (graphDepthOrder l).lt u v := by
  change graphDepthOrderKey l u < graphDepthOrderKey l v
  rw [Prod.Lex.lt_iff]
  right
  refine ⟨hdep, ?_⟩
  rw [Prod.Lex.lt_iff]
  left
  dsimp [graphDepthOrderKey, slotTPredRank]
  rw [hu, hv]
  decide

/-! ### 3. Hourglass Ancestor Property (`cl:sablier`) -/

/-- Witness predicate stating that a walk `p : G.Walk x y` certifies
`IsStrictStrongReachable G r σ x y`. -/
def IsWitnessingWalk {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    {x y : V} (p : G.Walk x y) : Prop :=
  σ.lt y x ∧ p.IsPath ∧ p.length ≤ r ∧
    ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w

/-- Definitional expansion of `IsWitnessingWalk`. -/
theorem isWitnessingWalk_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    {x y : V} (p : G.Walk x y) :
    IsWitnessingWalk G r σ p =
      (σ.lt y x ∧ p.IsPath ∧ p.length ≤ r ∧
        ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w) := by
  dsimp [IsWitnessingWalk]

/-- Characterization of `IsWitnessingWalk`. -/
theorem isWitnessingWalk_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) (σ : LinearOrder V)
    {x y : V} (p : G.Walk x y) :
    IsWitnessingWalk G r σ p ↔
      σ.lt y x ∧ p.IsPath ∧ p.length ≤ r ∧
        ∀ w ∈ p.support, w ≠ x → w ≠ y → σ.lt x w := by
  rw [isWitnessingWalk_def]

private lemma ancAtDepth_self {p : ℕ} (s : BinNode p) (hs : s.depth ≤ s.depth := le_rfl) :
    s.ancAtDepth s.depth hs = s :=
  BinNode.eq_of_anc_of_depth_eq (BinNode.ancAtDepth_anc s s.depth hs) (BinNode.anc_refl s)
    (BinNode.depth_ancAtDepth s s.depth_bounds.1 hs)

private lemma walk_exists_common_anc_mem_support {l : ℕ}
    {u v : BlowUpVertex (intervalHeight l)} (q : (graph l).Walk u v) :
    ∃ w₀ ∈ q.support, w₀.node.Anc u.node ∧ w₀.node.Anc v.node := by
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    q.support.toFinset.exists_min_image (fun w : BlowUpVertex (intervalHeight l) ↦ w.depth)
      ⟨u, by simp⟩
  have hw₀ : w₀ ∈ q.support := List.mem_toFinset.mp hw₀_mem
  have hge : ∀ w ∈ q.support, w₀.node.depth ≤ w.node.depth := by
    intro w hw
    have h := hw₀_min w (List.mem_toFinset.mpr hw)
    rwa [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at h
  have hd1 : 1 ≤ w₀.node.depth := w₀.node.depth_bounds.1
  have hu : w₀.node.depth ≤ u.node.depth := hge u (by simp)
  have hv : w₀.node.depth ≤ v.node.depth := hge v q.end_mem_support
  let q₁ := q.takeUntil w₀ hw₀
  let q₂ := q.dropUntil w₀ hw₀
  have hq₁ : u.node.ancAtDepth w₀.node.depth hu = w₀.node.ancAtDepth w₀.node.depth le_rfl :=
    walk_ancAtDepth_eq_of_depth_ge BlowUpVertex.node (fun _ _ h ↦ anc_comparable_of_graph_adj h)
      hd1 q₁ (fun w hw ↦ hge w (q.support_takeUntil_subset_support hw₀ hw)) hu le_rfl
  have hq₂ : w₀.node.ancAtDepth w₀.node.depth le_rfl = v.node.ancAtDepth w₀.node.depth hv :=
    walk_ancAtDepth_eq_of_depth_ge BlowUpVertex.node (fun _ _ h ↦ anc_comparable_of_graph_adj h)
      hd1 q₂ (fun w hw ↦ hge w (q.support_dropUntil_subset_support hw₀ hw)) le_rfl hv
  rw [ancAtDepth_self] at hq₁ hq₂
  refine ⟨w₀, hw₀, ?_, ?_⟩
  · rw [← hq₁]
    exact BinNode.ancAtDepth_anc u.node w₀.node.depth hu
  · rw [hq₂]
    exact BinNode.ancAtDepth_anc v.node w₀.node.depth hv

/-- First conclusion of `cl:sablier`: if `p` witnesses strict strong reachability from `x` to `y`
in `graph l` under `graphDepthOrder l`, then $\pi(y) \preceq \pi(x)$. -/
theorem sablier_end_anc {l r : ℕ} {x y : BlowUpVertex (intervalHeight l)}
    {p : (graph l).Walk x y} (hp : IsWitnessingWalk (graph l) r (graphDepthOrder l) p) :
    y.node.Anc x.node := by
  let _ := graphDepthOrder l
  rw [isWitnessingWalk_iff] at hp
  by_contra hnot
  obtain ⟨w₀, hw₀, hwx, hwy⟩ := walk_exists_common_anc_mem_support p
  have hw₀_ne_y : w₀ ≠ y := by
    intro h
    subst h
    exact hnot hwx
  have hw₀_node_ne_x : w₀.node ≠ x.node := by
    intro h
    have hxy : x.node.Anc y.node := h ▸ hwy
    have hne : x.node ≠ y.node := fun h' ↦ hnot (h'.symm ▸ BinNode.anc_refl _)
    exact absurd hp.1 (lt_asymm (graphDepthOrder_lt_of_anc_ne hxy hne))
  have hw₀_ne_x : w₀ ≠ x := fun h ↦ hw₀_node_ne_x (congrArg BlowUpVertex.node h)
  have hlt1 : (graphDepthOrder l).lt x w₀ := hp.2.2.2 w₀ hw₀ hw₀_ne_x hw₀_ne_y
  have hlt2 : (graphDepthOrder l).lt w₀ x := graphDepthOrder_lt_of_anc_ne hwx hw₀_node_ne_x
  exact lt_asymm hlt1 hlt2

/-- Second conclusion of `cl:sablier`: every internal vertex `p.getVert i` (`0 < i < p.length`)
of a witnessing path `p` from `x` to `y` satisfies $\pi(x) \preceq \pi(x_i)$. -/
theorem sablier_internal_anc {l r : ℕ} {x y : BlowUpVertex (intervalHeight l)}
    {p : (graph l).Walk x y} (hp : IsWitnessingWalk (graph l) r (graphDepthOrder l) p)
    {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) :
    x.node.Anc (p.getVert i).node := by
  let _ := graphDepthOrder l
  rw [isWitnessingWalk_iff] at hp
  let z := p.getVert i
  have hz : z ∈ p.support := p.getVert_mem_support i
  have hzx : z ≠ x := by
    intro h
    have hinj := hp.2.1.getVert_injOn (by simp [hil.le] : i ∈ {j | j ≤ p.length})
      (by simp : 0 ∈ {j | j ≤ p.length}) (by simpa [z] using h)
    omega
  have hzy : z ≠ y := by
    intro h
    have hinj := hp.2.1.getVert_injOn (by simp [hil.le] : i ∈ {j | j ≤ p.length})
      (by simp : p.length ∈ {j | j ≤ p.length}) (by simpa [z] using h)
    omega
  let q := p.takeUntil z hz
  have hy_not_q : y ∉ q.support := by
    have hspec := p.take_spec hz
    have hsup : p.support = q.support ++ (p.dropUntil z hz).support.tail := by
      conv_lhs => rw [← hspec]
      exact SimpleGraph.Walk.support_append q (p.dropUntil z hz)
    have hnodup : p.support.Nodup := hp.2.1.support_nodup
    rw [hsup, List.nodup_append] at hnodup
    have hnnil : ¬ (p.dropUntil z hz).Nil := SimpleGraph.Walk.not_nil_of_ne hzy
    have hy_drop : y ∈ (p.dropUntil z hz).support.tail := by
      rw [← SimpleGraph.Walk.support_tail_of_not_nil _ hnnil]
      exact (p.dropUntil z hz).tail.end_mem_support
    intro hyq
    exact hnodup.2.2 y hyq y hy_drop rfl
  by_contra hnot
  obtain ⟨w₀, hw₀, hwx, hwz⟩ := walk_exists_common_anc_mem_support q
  have hw₀_p : w₀ ∈ p.support := p.support_takeUntil_subset_support hz hw₀
  have hw₀_ne_y : w₀ ≠ y := fun h ↦ hy_not_q (h ▸ hw₀)
  have hw₀_node_ne_x : w₀.node ≠ x.node := fun h ↦ hnot (h ▸ hwz)
  have hw₀_ne_x : w₀ ≠ x := fun h ↦ hw₀_node_ne_x (congrArg BlowUpVertex.node h)
  have hlt1 : (graphDepthOrder l).lt x w₀ := hp.2.2.2 w₀ hw₀_p hw₀_ne_x hw₀_ne_y
  have hlt2 : (graphDepthOrder l).lt w₀ x := graphDepthOrder_lt_of_anc_ne hwx hw₀_node_ne_x
  exact lt_asymm hlt1 hlt2

private lemma sablier_penultimate_anc {l r : ℕ} {x y : BlowUpVertex (intervalHeight l)}
    {p : (graph l).Walk x y} (hp : IsWitnessingWalk (graph l) r (graphDepthOrder l) p) :
    x.node.Anc p.penultimate.node := by
  let _ := graphDepthOrder l
  have hp' := hp
  rw [isWitnessingWalk_iff] at hp'
  have hyx : x ≠ y := ne_of_gt hp'.1
  have hlen : 1 ≤ p.length := by
    by_contra h
    have h0 : p.length = 0 := by omega
    rw [SimpleGraph.Walk.length_eq_zero_iff] at h0
    exact hyx h0.eq
  rcases eq_or_lt_of_le hlen with hp1 | hp1
  · change x.node.Anc (p.getVert (p.length - 1)).node
    rw [← hp1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
    exact BinNode.anc_refl _
  · exact sablier_internal_anc hp (by omega) (by omega)

/-! ### 4. Bounding Non-Rib $r$-Reachable Vertices (`cl:8`) -/

private lemma parent_eq_of_bits_cons {p : ℕ} {par child : BinNode p} {c : Bool}
    (hbits : child.bits = c :: par.bits) (hne : child.bits ≠ []) :
    par = child.parent hne := by
  refine BinNode.eq_of_anc_of_depth_eq ?_ (BinNode.parent_anc child hne) ?_
  · rw [BinNode.anc_def]
    exact ⟨[c], by simp [hbits]⟩
  · rw [BinNode.depth_parent, BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
    omega

/-- Claim `cl:8` (`main.tex:667-675`): at most `8` vertices `y` are strictly $r$-reachable from
`x` via a witnessing path whose edge incident to `y` is a blow-up edge (not a rib). -/
theorem card_nonrib_strictStrongReachable_le_eight (l r : ℕ)
    (x : BlowUpVertex (intervalHeight l)) :
    {y | ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
        (blowUpGraph (intervalHeight l)).Adj p.penultimate y}.ncard ≤ 8 := by
  classical
  let _ := graphDepthOrder l
  let nonrib : Finset (BlowUpVertex (intervalHeight l)) :=
    Finset.univ.filter (fun y ↦ ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
        (blowUpGraph (intervalHeight l)).Adj p.penultimate y)
  have hncard :
      {y | ∃ p : (graph l).Walk x y,
        IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
          (blowUpGraph (intervalHeight l)).Adj p.penultimate y}.ncard = nonrib.card := by
    rw [← Set.ncard_coe_finset nonrib]
    congr 1
    ext y
    simp [nonrib]
  rw [hncard]
  by_cases hx_tp : x.slot.isTPred = true
  · have hroot_false : x.node.isRoot = false := by
      cases hroot : x.node.isRoot
      · rfl
      · exfalso
        have hcl := x.root_clique hroot
        cases hs : x.slot <;> simp_all
    let selfTPred : Finset (BlowUpVertex (intervalHeight l)) :=
      {⟨x.node, .tpred false, fun hr ↦ by simp [hroot_false] at hr⟩,
        ⟨x.node, .tpred true, fun hr ↦ by simp [hroot_false] at hr⟩}
    let parentCliques : Finset (BlowUpVertex (intervalHeight l)) :=
      if h : x.node.bits = [] then ∅
      else
        let par := x.node.parent h
        {⟨par, .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩,
          ⟨par, .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩,
          ⟨par, .clique 2, fun _ ↦ BagSlot.isClique_clique 2⟩}
    have hself_card : selfTPred.card ≤ 2 := Finset.card_le_two
    have hpar_card : parentCliques.card ≤ 3 := by
      dsimp [parentCliques]
      split_ifs
      · simp
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    have hsub : nonrib ⊆ selfTPred ∪ parentCliques := by
      intro y hy
      simp only [nonrib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨p, hp, hadj⟩
      have hp' := hp
      rw [isWitnessingWalk_iff] at hp'
      have hyx : y.node.Anc x.node := sablier_end_anc hp
      have hxz : x.node.Anc p.penultimate.node := sablier_penultimate_anc hp
      have hyz : y.node.Anc p.penultimate.node := BinNode.anc_trans hyx hxz
      have hadj' := hadj
      rw [blowUpGraph_adj] at hadj'
      rcases hadj' with ⟨hzy_node, _⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
      · have hnode_eq : y.node = x.node := BinNode.anc_antisymm hyx (hzy_node ▸ hxz)
        have hdep_eq : y.depth = x.depth := by simp [BlowUpVertex.depth_def, hnode_eq]
        have hy_tp : y.slot.isTPred = true := by
          by_contra hy_not
          have hy_false : y.slot.isTPred = false := Bool.eq_false_iff.mpr hy_not
          have hlt := graphDepthOrder_lt_of_depth_eq_tpred hdep_eq.symm hx_tp hy_false
          exact lt_asymm hp'.1 hlt
        obtain ⟨b, hb⟩ := (BagSlot.isTPred_eq_true_iff y.slot).mp hy_tp
        refine Finset.mem_union_left _ ?_
        cases b <;> simp only [selfTPred, Finset.mem_insert, Finset.mem_singleton]
        · left; exact BlowUpVertex.ext hnode_eq hb
        · right; exact BlowUpVertex.ext hnode_eq hb
      · exfalso
        have hdep_lt : p.penultimate.node.depth < y.node.depth := by
          rw [BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
          omega
        have hdep_le : y.node.depth ≤ p.penultimate.node.depth := BinNode.depth_le_of_anc hyz
        omega
      · have hy_dep : y.node.depth ≤ x.node.depth := BinNode.depth_le_of_anc hyx
        have hx_dep : x.node.depth ≤ p.penultimate.node.depth := BinNode.depth_le_of_anc hxz
        have hz_dep : p.penultimate.node.depth = y.node.depth + 1 := by
          rw [BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
        have hcases : x.node.depth = y.node.depth ∨ x.node.depth = p.penultimate.node.depth := by
          omega
        rcases hcases with hxy_dep | hxz_dep
        · have hnode_eq : y.node = x.node :=
            BinNode.eq_of_anc_of_depth_eq hyx (BinNode.anc_refl _) hxy_dep.symm
          have hdep_eq : y.depth = x.depth := by simp [BlowUpVertex.depth_def, hnode_eq]
          have hy_tp : y.slot.isTPred = true := by
            by_contra hy_not
            have hy_false : y.slot.isTPred = false := Bool.eq_false_iff.mpr hy_not
            have hlt := graphDepthOrder_lt_of_depth_eq_tpred hdep_eq.symm hx_tp hy_false
            exact lt_asymm hp'.1 hlt
          obtain ⟨b, hb⟩ := (BagSlot.isTPred_eq_true_iff y.slot).mp hy_tp
          refine Finset.mem_union_left _ ?_
          cases b <;> simp only [selfTPred, Finset.mem_insert, Finset.mem_singleton]
          · left; exact BlowUpVertex.ext hnode_eq hb
          · right; exact BlowUpVertex.ext hnode_eq hb
        · have hnode_eq : x.node = p.penultimate.node :=
            BinNode.eq_of_anc_of_depth_eq hxz (BinNode.anc_refl _) hxz_dep
          have hxbits : x.node.bits = c :: y.node.bits := by rw [hnode_eq, hbits]
          have hxne : x.node.bits ≠ [] := by simp [hxbits]
          have hpar : y.node = x.node.parent hxne := parent_eq_of_bits_cons hxbits hxne
          have hy_lt_z : y.depth < p.penultimate.depth := by
            rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
            omega
          have hlt := blowUpGraph_adj_of_depth_lt hadj.symm hy_lt_z
          obtain ⟨i, hi⟩ := (BagSlot.isClique_eq_true_iff y.slot).mp hlt.2.2.1
          refine Finset.mem_union_right _ ?_
          dsimp [parentCliques]
          simp only [hxne, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i
          · left; exact BlowUpVertex.ext hpar hi
          · right; left; exact BlowUpVertex.ext hpar hi
          · right; right; exact BlowUpVertex.ext hpar hi
    calc
      nonrib.card ≤ (selfTPred ∪ parentCliques).card := Finset.card_le_card hsub
      _ ≤ selfTPred.card + parentCliques.card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := Nat.add_le_add hself_card hpar_card
      _ ≤ 8 := by decide
  · have hx_false : x.slot.isTPred = false := Bool.eq_false_iff.mpr hx_tp
    let bag : Finset (BlowUpVertex (intervalHeight l)) :=
      Finset.univ.filter (fun v : BlowUpVertex (intervalHeight l) ↦ v.node = x.node)
    let bagEx : Finset (BlowUpVertex (intervalHeight l)) := bag.erase x
    have hbagEx_card : bagEx.card ≤ 6 := by
      have hx_mem : x ∈ bag := by simp [bag]
      have hle : bag.card ≤ 7 := by convert card_bag_le x.node
      have hcard : bagEx.card + 1 = bag.card := Finset.card_erase_add_one hx_mem
      omega
    have hsub : nonrib ⊆ bagEx := by
      intro y hy
      simp only [nonrib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨p, hp, hadj⟩
      have hp' := hp
      rw [isWitnessingWalk_iff] at hp'
      have hy_ne_x : y ≠ x := ne_of_lt hp'.1
      have hyx : y.node.Anc x.node := sablier_end_anc hp
      have hxz : x.node.Anc p.penultimate.node := sablier_penultimate_anc hp
      have hyz : y.node.Anc p.penultimate.node := BinNode.anc_trans hyx hxz
      have hadj' := hadj
      rw [blowUpGraph_adj] at hadj'
      rcases hadj' with ⟨hzy_node, _⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
      · have hnode_eq : y.node = x.node := BinNode.anc_antisymm hyx (hzy_node ▸ hxz)
        refine Finset.mem_erase.mpr ⟨hy_ne_x, ?_⟩
        simp [bag, hnode_eq]
      · exfalso
        have hdep_lt : p.penultimate.node.depth < y.node.depth := by
          rw [BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
          omega
        have hdep_le : y.node.depth ≤ p.penultimate.node.depth := BinNode.depth_le_of_anc hyz
        omega
      · have hy_dep : y.node.depth ≤ x.node.depth := BinNode.depth_le_of_anc hyx
        have hx_dep : x.node.depth ≤ p.penultimate.node.depth := BinNode.depth_le_of_anc hxz
        have hz_dep : p.penultimate.node.depth = y.node.depth + 1 := by
          rw [BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
        have hcases : x.node.depth = y.node.depth ∨ x.node.depth = p.penultimate.node.depth := by
          omega
        rcases hcases with hxy_dep | hxz_dep
        · have hnode_eq : y.node = x.node :=
            BinNode.eq_of_anc_of_depth_eq hyx (BinNode.anc_refl _) hxy_dep.symm
          refine Finset.mem_erase.mpr ⟨hy_ne_x, ?_⟩
          simp [bag, hnode_eq]
        · exfalso
          have hnode_eq : x.node = p.penultimate.node :=
            BinNode.eq_of_anc_of_depth_eq hxz (BinNode.anc_refl _) hxz_dep
          have hy_lt_z : y.depth < p.penultimate.depth := by
            rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
            omega
          have hz_tp : p.penultimate.slot.isTPred = true :=
            (blowUpGraph_adj_of_depth_lt hadj.symm hy_lt_z).2.2.2
          have hx_ne_y : x ≠ y := hy_ne_x.symm
          have hlen : 1 ≤ p.length := by
            by_contra h
            have h0 : p.length = 0 := by omega
            rw [SimpleGraph.Walk.length_eq_zero_iff] at h0
            exact hx_ne_y h0.eq
          rcases eq_or_lt_of_le hlen with hp1 | hp1
          · have hzx : p.penultimate = x := by
              change p.getVert (p.length - 1) = x
              rw [← hp1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            rw [hzx, hx_false] at hz_tp
            cases hz_tp
          · have hz_mem : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
            have hz_ne_x : p.penultimate ≠ x := by
              intro h
              have hmem : p.length - 1 ∈ {j | j ≤ p.length} := by
                simp [show p.length - 1 ≤ p.length by omega]
              have hinj := hp'.2.1.getVert_injOn hmem (by simp : 0 ∈ {j | j ≤ p.length})
                (by simpa [SimpleGraph.Walk.penultimate] using h)
              omega
            have hz_ne_y : p.penultimate ≠ y := by
              intro h
              have hmem : p.length - 1 ∈ {j | j ≤ p.length} := by
                simp [show p.length - 1 ≤ p.length by omega]
              have hinj := hp'.2.1.getVert_injOn hmem
                (by simp : p.length ∈ {j | j ≤ p.length})
                (by simpa [SimpleGraph.Walk.penultimate] using h)
              omega
            have hlt1 : (graphDepthOrder l).lt x p.penultimate :=
              hp'.2.2.2 p.penultimate hz_mem hz_ne_x hz_ne_y
            have hdep_eq : p.penultimate.depth = x.depth := by
              simp [BlowUpVertex.depth_def, hnode_eq]
            have hlt2 : (graphDepthOrder l).lt p.penultimate x :=
              graphDepthOrder_lt_of_depth_eq_tpred hdep_eq hz_tp hx_false
            exact lt_asymm hlt1 hlt2
    exact (Finset.card_le_card hsub).trans (hbagEx_card.trans (by decide))

/-! ### 5. Bounding Rib $r$-Reachable Vertices (`cl:2r`) -/

private def intervalEnd (l d : ℕ) : ℕ :=
  ((nestedIntervals l).filter (fun p ↦ p.1 = d)).sup Prod.snd

private lemma intervalEnd_eq_of_mem {l d j : ℕ} (h : (d, j) ∈ nestedIntervals l) :
    intervalEnd l d = j := by
  have hset : (nestedIntervals l).filter (fun p ↦ p.1 = d) = {(d, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hab, ha⟩ ↦ ⟨ha, ?_⟩, ?_⟩
    · subst ha
      exact (nestedIntervals_distinct_endpoints hab h).2.1 rfl
    · rintro ⟨rfl, rfl⟩
      exact ⟨h, rfl⟩
  dsimp [intervalEnd]
  rw [hset, Finset.sup_singleton]

private lemma mem_ribFinset_props {l r : ℕ} {x y : BlowUpVertex (intervalHeight l)}
    {p : (graph l).Walk x y}
    (hp : IsWitnessingWalk (graph l) r (graphDepthOrder l) p)
    (hrib : isRibEdge l p.penultimate y) :
    y.node.Anc x.node ∧ x.node.Anc p.penultimate.node ∧
      isRibDirected l y p.penultimate ∧
      (y.depth, p.penultimate.depth) ∈ nestedIntervals l ∧
      y.depth ≤ x.depth ∧ x.depth ≤ p.penultimate.depth ∧
      (y.slot = .clique 0 ∨ y.slot = .clique 1) := by
  have hyx : y.node.Anc x.node := sablier_end_anc hp
  have hxz : x.node.Anc p.penultimate.node := sablier_penultimate_anc hp
  have hy_dep : y.depth ≤ x.depth := by
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
    exact BinNode.depth_le_of_anc hyx
  have hz_dep : x.depth ≤ p.penultimate.depth := by
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
    exact BinNode.depth_le_of_anc hxz
  rw [isRibEdge_def] at hrib
  have hdir : isRibDirected l y p.penultimate := by
    rcases hrib with hzy | hyz
    · exfalso
      have hle := isRibDirected_depth_le hzy
      omega
    · exact hyz
  have hdir' := hdir
  rw [isRibDirected_def] at hdir'
  have hslot : y.slot = .clique 0 ∨ y.slot = .clique 1 := by
    rcases hdir'.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl h0
    · exact Or.inr h1
  exact ⟨hyx, hxz, hdir, hdir'.2.2.1, hy_dep, hz_dep, hslot⟩

private lemma exists_eq_of_no_jump_above {f : ℕ → ℕ} {m j : ℕ}
    (h0 : f 0 ≤ j) (hm : j ≤ f m)
    (hstep : ∀ k < m, f k < j → f (k + 1) ≤ j) :
    ∃ k ≤ m, f k = j := by
  suffices h : (∃ k ≤ m, f k = j) ∨ f m < j by
    rcases h with hex | hlt
    · exact hex
    · omega
  clear hm
  induction m with
  | zero =>
    rcases eq_or_lt_of_le h0 with heq | hlt
    · exact Or.inl ⟨0, le_rfl, heq⟩
    · exact Or.inr hlt
  | succ n ih =>
    rcases ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)) with ⟨k, hk, hfk⟩ | hlt
    · exact Or.inl ⟨k, Nat.le_succ_of_le hk, hfk⟩
    · have hle := hstep n (Nat.lt_succ_self n) hlt
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl ⟨n + 1, le_rfl, heq⟩
      · exact Or.inr hlt'

/-- Claim `cl:2r` (`main.tex:679-696`): at most `2 * r` vertices `y` are strictly $r$-reachable
from `x` via a witnessing path whose edge incident to `y` is a rib. -/
theorem card_rib_strictStrongReachable_le_two_mul (l r : ℕ)
    (x : BlowUpVertex (intervalHeight l)) :
    {y | ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
        isRibEdge l p.penultimate y}.ncard ≤ 2 * r := by
  classical
  let _ := graphDepthOrder l
  let Y : Finset (BlowUpVertex (intervalHeight l)) :=
    Finset.univ.filter (fun y ↦ ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧ isRibEdge l p.penultimate y)
  have hncard :
      {y | ∃ p : (graph l).Walk x y,
        IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
          isRibEdge l p.penultimate y}.ncard = Y.card := by
    rw [← Set.ncard_coe_finset Y]
    congr 1
    ext y
    simp [Y]
  rw [hncard]
  by_cases hY : Y = ∅
  · simp [hY]
  have hY_ne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
  let I : Finset ℕ := Y.image BlowUpVertex.depth
  have hI_ne : I.Nonempty := hY_ne.image BlowUpVertex.depth
  have hY_le_2I : Y.card ≤ 2 * I.card := by
    have hfib : Y.card = ∑ d ∈ I, (Y.filter (fun y ↦ y.depth = d)).card :=
      Finset.card_eq_sum_card_fiberwise (fun y hy ↦ Finset.mem_image_of_mem _ hy)
    have hterm : ∀ d ∈ I, (Y.filter (fun y ↦ y.depth = d)).card ≤ 2 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨y₁, hy₁, rfl⟩
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁
      rcases hy₁ with ⟨p₁, hp₁, hrib₁⟩
      have h1 := mem_ribFinset_props hp₁ hrib₁
      have hd_le_x : y₁.depth ≤ x.node.depth := by
        simpa [BlowUpVertex.depth_def] using h1.2.2.2.2.1
      have hd1 : 1 ≤ y₁.depth := y₁.depth_bounds.1
      let ancNode := x.node.ancAtDepth y₁.depth hd_le_x
      let pair : Finset (BlowUpVertex (intervalHeight l)) :=
        {⟨ancNode, .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩,
          ⟨ancNode, .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩}
      have hsub : Y.filter (fun y ↦ y.depth = y₁.depth) ⊆ pair := by
        intro y hy
        simp only [Finset.mem_filter, Y, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨⟨p, hp, hrib⟩, hdep⟩
        have hprops := mem_ribFinset_props hp hrib
        have hnode : y.node = ancNode :=
          BinNode.eq_of_anc_of_depth_eq hprops.1 (BinNode.ancAtDepth_anc x.node y₁.depth hd_le_x)
            (by rw [← BlowUpVertex.depth_def, hdep, BinNode.depth_ancAtDepth x.node hd1 hd_le_x])
        rcases hprops.2.2.2.2.2.2 with hs0 | hs1
        · exact Finset.mem_insert.mpr (Or.inl (BlowUpVertex.ext hnode hs0))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (BlowUpVertex.ext hnode hs1)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc
      Y.card = ∑ d ∈ I, (Y.filter (fun y ↦ y.depth = d)).card := hfib
      _ ≤ ∑ _d ∈ I, 2 := Finset.sum_le_sum hterm
      _ = 2 * I.card := by simp [Nat.mul_comm]
  have hI_props : ∀ d ∈ I, (d, intervalEnd l d) ∈ nestedIntervals l ∧
      d ≤ x.depth ∧ x.depth ≤ intervalEnd l d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨p, hp, hrib⟩
    have hprops := mem_ribFinset_props hp hrib
    rw [intervalEnd_eq_of_mem hprops.2.2.2.1]
    exact ⟨hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2.1⟩
  let J : Finset ℕ := I.image (intervalEnd l)
  have hJ_card : J.card = I.card := by
    apply Finset.card_image_of_injOn
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (hI_props d₁ hd₁).1
    have h2 := (hI_props d₂ hd₂).1
    rw [heq] at h1
    exact (nestedIntervals_distinct_endpoints h1 h2).2.2 rfl
  let d₀ := I.min' hI_ne
  have hd₀_mem : d₀ ∈ I := Finset.min'_mem I hI_ne
  obtain ⟨y₀, hy₀_mem, hy₀_dep⟩ := Finset.mem_image.mp hd₀_mem
  have hy₀_mem' := hy₀_mem
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy₀_mem'
  rcases hy₀_mem' with ⟨P, hP, hP_rib⟩
  have hP' := hP
  rw [isWitnessingWalk_iff] at hP'
  have hP_props := mem_ribFinset_props hP hP_rib
  let z₀ := P.penultimate
  have hj₀_eq : intervalEnd l d₀ = z₀.depth := by
    rw [← hy₀_dep]
    exact intervalEnd_eq_of_mem hP_props.2.2.2.1
  have hy₀_ne_x : y₀ ≠ x := ne_of_lt hP'.1
  have hP_len_pos : 1 ≤ P.length := by
    by_contra h
    have h0 : P.length = 0 := by omega
    rw [SimpleGraph.Walk.length_eq_zero_iff] at h0
    exact hy₀_ne_x (SimpleGraph.Walk.Nil.eq h0).symm
  let m := P.length - 1
  have hm_add : m + 1 = P.length := Nat.sub_add_cancel hP_len_pos
  have hm_lt : m < P.length := by omega
  have hJ_sub : J ⊆ (Finset.range (m + 1)).image (fun k ↦ (P.getVert k).depth) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨d, hd, rfl⟩
    obtain ⟨hmem_d, hdx, hxj⟩ := hI_props d hd
    have hd₀_le_d : d₀ ≤ d := Finset.min'_le I d hd
    have hj_le_z₀ : intervalEnd l d ≤ z₀.depth := by
      by_contra hgt
      have hz₀_lt_j : z₀.depth < intervalEnd l d := by omega
      have hd_ne_d₀ : d ≠ d₀ := by
        intro h
        rw [h, hj₀_eq] at hz₀_lt_j
        exact lt_irrefl _ hz₀_lt_j
      have hd₀_lt_d : d₀ < d := lt_of_le_of_ne hd₀_le_d hd_ne_d₀.symm
      have hd_ne_z₀ : d ≠ z₀.depth := by
        have hmem_d₀ : (d₀, z₀.depth) ∈ nestedIntervals l :=
          hj₀_eq ▸ (hI_props d₀ hd₀_mem).1
        exact (nestedIntervals_distinct_endpoints hmem_d hmem_d₀).1
      have hz₀_ge_x : x.depth ≤ z₀.depth := hP_props.2.2.2.2.2.1
      have hd_lt_z₀ : d < z₀.depth := lt_of_le_of_ne (hdx.trans hz₀_ge_x) hd_ne_z₀
      have hmem_d₀ : (d₀, z₀.depth) ∈ nestedIntervals l :=
        hj₀_eq ▸ (hI_props d₀ hd₀_mem).1
      exact nestedIntervals_noncrossing hmem_d₀ hmem_d ⟨hd₀_lt_d, hd_lt_z₀, hz₀_lt_j⟩
    have h0 : (P.getVert 0).depth ≤ intervalEnd l d := by
      simpa [SimpleGraph.Walk.getVert_zero] using hxj
    have hm : intervalEnd l d ≤ (P.getVert m).depth := by
      change intervalEnd l d ≤ z₀.depth
      exact hj_le_z₀
    have hstep : ∀ k < m, (P.getVert k).depth < intervalEnd l d →
        (P.getVert (k + 1)).depth ≤ intervalEnd l d := by
      intro k hk hlt_k
      by_contra hgt_k1
      have hlt_k1 : intervalEnd l d < (P.getVert (k + 1)).depth := by omega
      let u := P.getVert k
      let v := P.getVert (k + 1)
      have hadj : (graph l).Adj u v := P.adj_getVert_succ (lt_trans hk hm_lt)
      have huv : u.depth < v.depth := hlt_k.trans hlt_k1
      have hxu : x.depth ≤ u.depth := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [u, SimpleGraph.Walk.getVert_zero]
        · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def]
          exact BinNode.depth_le_of_anc
            (sablier_internal_anc hP hk0 (lt_trans hk hm_lt))
      rcases graph_adj_of_depth_lt hadj huv with ⟨_, _, hv_eq, _⟩ | hdir
      · change u.depth < intervalEnd l d at hlt_k
        change intervalEnd l d < v.depth at hlt_k1
        omega
      · rw [isRibDirected_def] at hdir
        have hdu : d ≤ u.depth := hdx.trans hxu
        have hd_ne_u : d ≠ u.depth := by
          intro heq
          have heq_end := (nestedIntervals_distinct_endpoints hmem_d hdir.2.2.1).2.1 heq
          change intervalEnd l d < v.depth at hlt_k1
          omega
        exact nestedIntervals_noncrossing hmem_d hdir.2.2.1
          ⟨lt_of_le_of_ne hdu hd_ne_u, hlt_k, hlt_k1⟩
    obtain ⟨k, hk, hfk⟩ := exists_eq_of_no_jump_above h0 hm hstep
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hfk⟩
  have hI_le_r : I.card ≤ r := by
    calc
      I.card = J.card := hJ_card.symm
      _ ≤ ((Finset.range (m + 1)).image (fun k ↦ (P.getVert k).depth)).card :=
            Finset.card_le_card hJ_sub
      _ ≤ (Finset.range (m + 1)).card := Finset.card_image_le
      _ = m + 1 := Finset.card_range _
      _ = P.length := hm_add
      _ ≤ r := hP'.2.2.1
  calc
    Y.card ≤ 2 * I.card := hY_le_2I
    _ ≤ 2 * r := Nat.mul_le_mul_left 2 hI_le_r

/-! ### 6. Linear Coloring Number Bounds (`th:linecol`) -/

/-- Strict strong $r$-coloring number bound for $G_\ell$: $\mathrm{col}_r(G_\ell) \le 2r + 8$. -/
theorem graph_strictStrongColoringNum_le (l r : ℕ) (_hl : 1 ≤ l) (_hr : 1 ≤ r) :
    ∃ σ : LinearOrder (BlowUpVertex (intervalHeight l)), ∀ x,
      (strictStrongReachable (graph l) r σ x).ncard ≤ 2 * r + 8 := by
  classical
  refine ⟨graphDepthOrder l, fun x ↦ ?_⟩
  let _ := graphDepthOrder l
  let nonrib : Set (BlowUpVertex (intervalHeight l)) :=
    {y | ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧
        (blowUpGraph (intervalHeight l)).Adj p.penultimate y}
  let rib : Set (BlowUpVertex (intervalHeight l)) :=
    {y | ∃ p : (graph l).Walk x y,
      IsWitnessingWalk (graph l) r (graphDepthOrder l) p ∧ isRibEdge l p.penultimate y}
  have hsub : strictStrongReachable (graph l) r (graphDepthOrder l) x ⊆ nonrib ∪ rib := by
    intro y hy
    simp only [mem_strictStrongReachable_iff, isStrictStrongReachable_iff] at hy
    rcases hy with ⟨hlt, p, hp, hlen, hint⟩
    have hne : x ≠ y := ne_of_gt hlt
    have hnnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
    have hadj : (graph l).Adj p.penultimate y := p.adj_penultimate hnnil
    have hwit : IsWitnessingWalk (graph l) r (graphDepthOrder l) p := by
      rw [isWitnessingWalk_iff]
      exact ⟨hlt, hp, hlen, hint⟩
    rw [graph_adj] at hadj
    rcases hadj with hb | hr
    · exact Or.inl ⟨p, hwit, hb⟩
    · exact Or.inr ⟨p, hwit, hr⟩
  calc
    (strictStrongReachable (graph l) r (graphDepthOrder l) x).ncard
        ≤ (nonrib ∪ rib).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ nonrib.ncard + rib.ncard := Set.ncard_union_le _ _
    _ ≤ 8 + 2 * r := Nat.add_le_add
        (card_nonrib_strictStrongReachable_le_eight l r x)
        (card_rib_strictStrongReachable_le_two_mul l r x)
    _ = 2 * r + 8 := Nat.add_comm _ _

/-- Strong $r$-coloring number bound for $G_\ell$ in `PaperLib`'s convention:
`(graph l).strongColoringNum r ≤ 2 * r + 9`. -/
theorem graph_strongColoringNum_le (l r : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (graph l).strongColoringNum (r : ℕ∞) ≤ 2 * r + 9 := by
  obtain ⟨σ, hσ⟩ := graph_strictStrongColoringNum_le l r hl hr
  rw [SimpleGraph.strongColoringNum_le_iff_forall]
  refine ⟨σ, fun x ↦ ?_⟩
  exact (ncard_strongReachable_le_ncard_strict (graph l) r σ x).trans
    (Nat.add_le_add_right (hσ x) 1)

/-- The family $\{G_\ell : \ell \ge 1\}$ has strict strong coloring numbers bounded above by a
linear function of $r$. -/
theorem graph_class_linear_strictColoringNumbers :
    ∃ a b : ℕ, ∀ l : ℕ, 1 ≤ l → ∀ r : ℕ, 1 ≤ r →
      ∃ σ : LinearOrder (BlowUpVertex (intervalHeight l)), ∀ x,
        (strictStrongReachable (graph l) r σ x).ncard ≤ a * r + b :=
  ⟨2, 8, fun l hl r hr ↦ graph_strictStrongColoringNum_le l r hl hr⟩

/-- The family $\{G_\ell : \ell \ge 1\}$ has strong $r$-coloring numbers bounded above by a
linear function of $r$. -/
theorem graph_class_linear_coloringNumbers :
    ∃ a b : ℕ, ∀ l : ℕ, 1 ≤ l → ∀ r : ℕ, 1 ≤ r →
      (graph l).strongColoringNum (r : ℕ∞) ≤ a * r + b :=
  ⟨2, 9, fun l hl r hr ↦ graph_strongColoringNum_le l r hl hr⟩

end Papers.arxiv_2304_09679
