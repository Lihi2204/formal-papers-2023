module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

import Mathlib.Order.Interval.Finset.Nat

/-!
# Cycle and path lemmas for subdivision transversals

This file formalizes the path-and-cycle lemmas from Section 2 of Kierstead and Ren,
"Improved upper bounds on longest-path and maximal-subdivision transversals", together with the
cycle distance and four-part cycle-splitting estimates needed in the proof of the main theorem.

## Main declarations

* `Papers.arxiv_2305_05045.conpath_length_lt`: arithmetic four-path cycle inequality.
* `Papers.arxiv_2305_05045.conpath_walk`: walk form of the four-path cycle inequality.
* `Papers.arxiv_2305_05045.IsCycle.exists_two_paths`: decomposing a cycle at two distinct
  vertices into two internally disjoint paths whose subgraphs partition the cycle's edges.
* `Papers.arxiv_2305_05045.IsCycle.exists_long_short_paths`: long/short decomposition of a cycle
  at two distinct vertices, identifying the short path's length with the cycle-subgraph distance.
* `Papers.arxiv_2305_05045.short_cycle`: shortcutting a cycle along a path strictly shorter than
  the cycle distance between its endpoints yields a shorter cycle of length more than half the
  original length.
* `Papers.arxiv_2305_05045.IsCycle.dist_coe_toSubgraph_getVert`: exact distance in the subgraph
  traced by a cycle between two indexed vertices.
* `Papers.arxiv_2305_05045.IsCycle.exists_separated_subpaths`: partitioning a cycle of length at
  least `4 * k` (`k ≥ 1`) to extract two disjoint `(k + 1)`-vertex arcs at cycle distance at least
  `k`.

## Source correspondence

* `conpath_length_lt`, `conpath_walk`: Section 2, `conpath`.
* `short_cycle`: Section 2, `short`.
* `IsCycle.exists_separated_subpaths`: cycle-partition step used in Section 2, `small`.
-/

public section

namespace Papers.arxiv_2305_05045

open SimpleGraph Finset

section Conpath

/-- Arithmetic form of the four-path cycle inequality: given four path lengths `a₁, a₂, a₃, a₄`
with `1 ≤ a₂` and `1 ≤ a₄`, either `a₁ < a₂ + a₃ + a₄` or `a₃ < a₄ + a₁ + a₂`. -/
theorem conpath_length_lt {a₁ a₂ a₃ a₄ : ℕ} (ha₂ : 1 ≤ a₂) (ha₄ : 1 ≤ a₄) :
    a₁ < a₂ + a₃ + a₄ ∨ a₃ < a₄ + a₁ + a₂ := by
  omega

/-- Walk form of the four-path cycle inequality: for four walks around a cycle with `1 ≤ p₂.length`
and `1 ≤ p₄.length` (in particular, when each walk has length at least `1`), either the first walk
is shorter than the concatenation of the other three, or the third walk is shorter than the
concatenation of the other three. -/
theorem conpath_walk {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ v₄ : V}
    {p₁ : G.Walk v₁ v₂} {p₂ : G.Walk v₂ v₃} {p₃ : G.Walk v₃ v₄} {p₄ : G.Walk v₄ v₁}
    (hp₂ : 1 ≤ p₂.length) (hp₄ : 1 ≤ p₄.length) :
    p₁.length < p₂.length + p₃.length + p₄.length ∨
      p₃.length < p₄.length + p₁.length + p₂.length :=
  conpath_length_lt hp₂ hp₄

end Conpath

section CyclePaths

/-- Dropping the initial step `w ↦ w'` from two paths `cons _ p₂` and `cons _ a₂` preserves the
subgraph containment `p₂.toSubgraph ≤ a₂.toSubgraph ⊔ B` whenever `w ∉ p₂.support`. -/
private theorem tail_toSubgraph_le_sup {V : Type*} {G : SimpleGraph V} {w w' y : V}
    {hp_adj hadj : G.Adj w w'} {p₂ a₂ : G.Walk w' y} {B : G.Subgraph}
    (hw_not_p₂ : w ∉ p₂.support)
    (hle : (Walk.cons hp_adj p₂).toSubgraph ≤ (Walk.cons hadj a₂).toSubgraph ⊔ B) :
    p₂.toSubgraph ≤ a₂.toSubgraph ⊔ B := by
  constructor
  · intro v hv
    have hv' := hle.1 ((Walk.cons hp_adj p₂).mem_verts_toSubgraph.mpr
      (Walk.support_subset_support_cons p₂ hp_adj (p₂.mem_verts_toSubgraph.mp hv)))
    rcases hv' with hva | hvB
    · rw [Walk.mem_verts_toSubgraph, Walk.support_cons, List.mem_cons] at hva
      exact Or.inl (a₂.mem_verts_toSubgraph.mpr
        (hva.resolve_left fun hvw ↦ hw_not_p₂ (hvw ▸ p₂.mem_verts_toSubgraph.mp hv)))
    · exact Or.inr hvB
  · intro v₁ v₂ hv₁₂
    rcases hle.2 (Or.inr hv₁₂) with hva | hvB
    · rcases hva with hww' | ha₂_adj
      · exfalso
        have hw_mem : w ∈ s(v₁, v₂) := by
          rw [← hww']
          simp
        rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
        · exact hw_not_p₂ (p₂.mem_verts_toSubgraph.mp hv₁₂.fst_mem)
        · exact hw_not_p₂ (p₂.mem_verts_toSubgraph.mp hv₁₂.snd_mem)
      · exact Or.inl ha₂_adj
    · exact Or.inr hvB

/-- Inductive step showing that a path sharing no non-terminal vertices with a subgraph `B` and
staying inside `a₁.toSubgraph ⊔ B` must coincide with `a₁`. -/
private theorem eq_of_isPath_toSubgraph_le_sup_aux {V : Type*} {G : SimpleGraph V} {y : V} :
    ∀ {w : V} {a₁ p₁ : G.Walk w y} {B : G.Subgraph},
      a₁.IsPath → p₁.IsPath →
      (∀ v ∈ a₁.support, v ∈ B.verts → v = y) →
      p₁.toSubgraph ≤ a₁.toSubgraph ⊔ B →
      p₁ = a₁
  | w, Walk.nil, p₁, _, _, hp₁, _, _ =>
    Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp₁)
  | w, Walk.cons (v := w') hadj a₂, p₁, B, ha₁, hp₁, hdisj, hle => by
    have ha₂ : a₂.IsPath := ha₁.of_cons
    have hw_not_a₂ : w ∉ a₂.support := ((Walk.cons_isPath_iff hadj a₂).mp ha₁).2
    have hw_ne_y : w ≠ y := fun hwy ↦ hw_not_a₂ (hwy ▸ a₂.end_mem_support)
    cases p₁ with
    | nil => exact (hw_ne_y rfl).elim
    | @cons _ u _ hp₁_adj p₂ =>
      have hw_not_p₂ : w ∉ p₂.support := ((Walk.cons_isPath_iff hp₁_adj p₂).mp hp₁).2
      have hpu : (Walk.cons hp₁_adj p₂).toSubgraph.Adj w u := Or.inl rfl
      have hwu : (Walk.cons hadj a₂).toSubgraph.Adj w u ∨ B.Adj w u := hle.2 hpu
      have hau : (Walk.cons hadj a₂).toSubgraph.Adj w u := hwu.resolve_right fun hB ↦
        hw_ne_y (hdisj w (Walk.start_mem_support _) (B.edge_vert hB))
      have hu : u = w' := by simpa using (ha₁.snd_of_toSubgraph_adj hau).symm
      subst u
      have hdisj₂ : ∀ v ∈ a₂.support, v ∈ B.verts → v = y := fun v hv hvB ↦
        hdisj v (Walk.support_subset_support_cons a₂ hadj hv) hvB
      congr 1
      exact eq_of_isPath_toSubgraph_le_sup_aux ha₂ hp₁.of_cons hdisj₂
        (tail_toSubgraph_le_sup hw_not_p₂ hle)

/-- First-step branch for `eq_of_isPath_toSubgraph_le_sup`: if `p` starts along the first edge of
`a`, then `p = a`. -/
private theorem eq_of_first_adj {V : Type*} {G : SimpleGraph V} {x y v₀ : V}
    {hp_adj : G.Adj x v₀} {p₁ : G.Walk v₀ y} {a b : G.Walk x y}
    (ha : a.IsPath) (hdisj : a.InternallyDisjoint b) (hxy : x ≠ y)
    (hp : (Walk.cons hp_adj p₁).IsPath)
    (hle : (Walk.cons hp_adj p₁).toSubgraph ≤ a.toSubgraph ⊔ b.toSubgraph)
    (hax : a.toSubgraph.Adj x v₀) : Walk.cons hp_adj p₁ = a := by
  cases a with
  | nil => exact (hxy rfl).elim
  | @cons _ w _ ha_adj a₁ =>
    have hw : v₀ = w := by simpa using (ha.snd_of_toSubgraph_adj hax).symm
    subst v₀
    have hw_not_p₁ : x ∉ p₁.support := ((Walk.cons_isPath_iff hp_adj p₁).mp hp).2
    have hx_not_a₁ : x ∉ a₁.support := ((Walk.cons_isPath_iff ha_adj a₁).mp ha).2
    have hdisj₁ : ∀ v ∈ a₁.support, v ∈ b.toSubgraph.verts → v = y := fun v hv hvB ↦ by
      have hv_a : v ∈ (Walk.cons ha_adj a₁).support := Walk.support_subset_support_cons a₁ ha_adj hv
      have hv_b : v ∈ b.support := b.mem_verts_toSubgraph.mp hvB
      exact (Walk.internallyDisjoint_def.mp hdisj v hv_a hv_b).resolve_left fun hvx ↦
        hx_not_a₁ (hvx ▸ hv)
    congr 1
    exact eq_of_isPath_toSubgraph_le_sup_aux ha.of_cons hp.of_cons hdisj₁
      (tail_toSubgraph_le_sup hw_not_p₁ hle)

/-- Any `x`–`y` path inside the union of two internally disjoint `x`–`y` paths equals one of the
two paths. -/
private theorem eq_of_isPath_toSubgraph_le_sup {V : Type*} {G : SimpleGraph V} {x y : V}
    {a b p : G.Walk x y} (ha : a.IsPath) (hb : b.IsPath) (hdisj : a.InternallyDisjoint b)
    (hxy : x ≠ y) (hp : p.IsPath) (hle : p.toSubgraph ≤ a.toSubgraph ⊔ b.toSubgraph) :
    p = a ∨ p = b := by
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ v₀ _ hp_adj p₁ =>
    have hax_or_bx : a.toSubgraph.Adj x v₀ ∨ b.toSubgraph.Adj x v₀ := hle.2 (Or.inl rfl)
    rcases hax_or_bx with hax | hbx
    · exact Or.inl (eq_of_first_adj ha hdisj hxy hp hle hax)
    · rw [sup_comm] at hle
      exact Or.inr (eq_of_first_adj hb hdisj.symm hxy hp hle hbx)

/-- Any two internally disjoint `x`–`y` paths whose subgraph union equals `c.toSubgraph` realize
the graph distance between `x` and `y` in `c.toSubgraph.coe` as the minimum of their lengths. -/
private theorem dist_coe_toSubgraph_eq_min {V : Type*} {G : SimpleGraph V} {u x y : V}
    {c : G.Walk u u} {a b : G.Walk x y} (ha : a.IsPath) (hb : b.IsPath)
    (hdisj : a.InternallyDisjoint b) (hxy : x ≠ y)
    (hsub : a.toSubgraph ⊔ b.toSubgraph = c.toSubgraph)
    (hx : x ∈ c.toSubgraph.verts) (hy : y ∈ c.toSubgraph.verts) :
    c.toSubgraph.coe.dist ⟨x, hx⟩ ⟨y, hy⟩ = min a.length b.length := by
  have ha_le : a.toSubgraph ≤ c.toSubgraph := hsub ▸ le_sup_left
  have hb_le : b.toSubgraph ≤ c.toSubgraph := hsub ▸ le_sup_right
  let qa : c.toSubgraph.coe.Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
    a.mapToSubgraph.map (Subgraph.inclusion ha_le)
  let qb : c.toSubgraph.coe.Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
    b.mapToSubgraph.map (Subgraph.inclusion hb_le)
  have hle_a : c.toSubgraph.coe.dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ a.length := by
    have hlen : qa.length = a.length := by
      calc qa.length = a.mapToSubgraph.length := Walk.length_map _ _
        _ = (a.mapToSubgraph.map a.toSubgraph.hom).length := (Walk.length_map _ _).symm
        _ = a.length := congrArg Walk.length a.map_mapToSubgraph_hom
    exact hlen ▸ SimpleGraph.dist_le qa
  have hle_b : c.toSubgraph.coe.dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ b.length := by
    have hlen : qb.length = b.length := by
      calc qb.length = b.mapToSubgraph.length := Walk.length_map _ _
        _ = (b.mapToSubgraph.map b.toSubgraph.hom).length := (Walk.length_map _ _).symm
        _ = b.length := congrArg Walk.length b.map_mapToSubgraph_hom
    exact hlen ▸ SimpleGraph.dist_le qb
  refine le_antisymm (le_min hle_a hle_b) ?_
  obtain ⟨q, hq_path, hq_len⟩ := qa.reachable.exists_path_of_dist
  let p : G.Walk x y := q.map c.toSubgraph.hom
  have hp_path : p.IsPath := hq_path.map Subgraph.hom_injective
  have hp_le : p.toSubgraph ≤ a.toSubgraph ⊔ b.toSubgraph := by
    rw [hsub]
    calc
      p.toSubgraph = (q.map c.toSubgraph.hom).toSubgraph := rfl
      _ = Subgraph.coeSubgraph q.toSubgraph := Walk.toSubgraph_map _ _
      _ ≤ c.toSubgraph := Subgraph.coeSubgraph_le q.toSubgraph
  rcases eq_of_isPath_toSubgraph_le_sup ha hb hdisj hxy hp_path hp_le with hpa | hpb
  · have : p.length = a.length := congrArg Walk.length hpa
    have hpq : p.length = q.length := Walk.length_map _ _
    omega
  · have : p.length = b.length := congrArg Walk.length hpb
    have hpq : p.length = q.length := Walk.length_map _ _
    omega

/-- Splitting a cycle `c` at two distinct vertices `x, y ∈ c.support` produces two internally
disjoint `x`–`y` paths of length at least `1` whose lengths sum to `c.length` and whose subgraphs
partition the edges of `c`. -/
theorem IsCycle.exists_two_paths {V : Type*} {G : SimpleGraph V} {u x y : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ a b : G.Walk x y,
      a.IsPath ∧ b.IsPath ∧ a.InternallyDisjoint b ∧
      1 ≤ a.length ∧ 1 ≤ b.length ∧ a.length + b.length = c.length ∧
      a.toSubgraph ⊔ b.toSubgraph = c.toSubgraph ∧
      Disjoint a.toSubgraph.edgeSet b.toSubgraph.edgeSet ∧
      a.toSubgraph.verts ∪ b.toSubgraph.verts = c.toSubgraph.verts := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
  let a := c'.takeUntil y hy'
  let d := c'.dropUntil y hy'
  let b := d.reverse
  have hspec : a.append d = c' := c'.take_spec hy'
  have ha_path : a.IsPath := hc'.isPath_takeUntil hy'
  have ha_nil : ¬a.Nil := Walk.not_nil_of_ne hxy
  have hd_path : d.IsPath := (hspec ▸ hc').isPath_of_append_right ha_nil
  have hb_path : b.IsPath := hd_path.reverse
  have hdisj : a.InternallyDisjoint b := hc'.takeUntil_internallyDisjoint_dropUntil_reverse hy'
  have ha_len : 1 ≤ a.length := Walk.not_nil_iff_lt_length.mp ha_nil
  have hb_len : 1 ≤ b.length := by
    rw [Walk.length_reverse]
    exact Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy.symm)
  have hsum : a.length + b.length = c.length := by
    rw [Walk.length_reverse, ← Walk.length_append, hspec]
    exact c.length_rotate x hx
  have hsub : a.toSubgraph ⊔ b.toSubgraph = c.toSubgraph := by
    rw [Walk.toSubgraph_reverse, ← Walk.toSubgraph_append, hspec]
    exact c.toSubgraph_rotate hx
  have hedge : Disjoint a.toSubgraph.edgeSet b.toSubgraph.edgeSet := by
    have htrail : (a.append d).IsTrail := hspec ▸ hc'.isTrail
    have hedges := (Walk.isTrail_append a d).mp htrail |>.2.2
    rw [Set.disjoint_left]
    intro e hea heb
    rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hea heb
    rw [Walk.edges_reverse, List.mem_reverse] at heb
    exact hedges hea heb
  have hverts : a.toSubgraph.verts ∪ b.toSubgraph.verts = c.toSubgraph.verts := by
    rw [← Subgraph.verts_sup, hsub]
  exact ⟨a, b, ha_path, hb_path, hdisj, ha_len, hb_len, hsum, hsub, hedge, hverts⟩

/-- Long/short decomposition of a cycle `c` at two distinct vertices `x, y ∈ c.support`:
the cycle splits into two internally disjoint `x`–`y` paths `long` and `short` with
`short.length = c.toSubgraph.coe.dist ⟨x, _⟩ ⟨y, _⟩`, `c.length ≤ 2 * long.length`, and
`2 * short.length ≤ c.length`. -/
theorem IsCycle.exists_long_short_paths {V : Type*} {G : SimpleGraph V} {u x y : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ long short : G.Walk x y,
      long.IsPath ∧ short.IsPath ∧ long.InternallyDisjoint short ∧
      long.toSubgraph ⊔ short.toSubgraph = c.toSubgraph ∧
      Disjoint long.toSubgraph.edgeSet short.toSubgraph.edgeSet ∧
      long.length + short.length = c.length ∧
      c.length ≤ 2 * long.length ∧
      2 * short.length ≤ c.length ∧
      1 ≤ short.length ∧
      short.length =
        c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
          ⟨y, c.mem_verts_toSubgraph.mpr hy⟩ := by
  obtain ⟨a, b, ha, hb, hdisj, ha1, hb1, hsum, hsub, hedge, -⟩ :=
    IsCycle.exists_two_paths hc hx hy hxy
  have hdist := dist_coe_toSubgraph_eq_min ha hb hdisj hxy hsub
    (c.mem_verts_toSubgraph.mpr hx) (c.mem_verts_toSubgraph.mpr hy)
  by_cases hab : a.length ≤ b.length
  · refine ⟨b, a, hb, ha, hdisj.symm, by rw [sup_comm, hsub], hedge.symm, by omega, by omega,
      by omega, ha1, ?_⟩
    rw [hdist, min_eq_left hab]
  · refine ⟨a, b, ha, hb, hdisj, hsub, hedge, hsum, by omega, by omega, hb1, ?_⟩
    rw [hdist, min_eq_right (Nat.le_of_not_ge hab)]

end CyclePaths

section ShortCycle

/-- Inductive core for `short_cycle`, proved by strong induction on `p.length`. -/
private theorem short_cycle_aux {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∀ (n : ℕ) (x y : V) (hx : x ∈ c.support) (hy : y ∈ c.support)
      (p : G.Walk x y), p.length ≤ n → p.IsPath →
      p.length <
        c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
          ⟨y, c.mem_verts_toSubgraph.mpr hy⟩ →
      ∃ (v : V) (c' : G.Walk v v),
        c'.IsCycle ∧ c'.toSubgraph ≤ c.toSubgraph ⊔ p.toSubgraph ∧
        c.length < 2 * c'.length ∧ c'.length < c.length
  | n, x, y, hx, hy, p, hpn, hp, hlt => by
    classical
    have hxy : x ≠ y := by
      rintro rfl
      simp at hlt
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons _ w _ hadj p' =>
      let F : Finset V := c.support.toFinset
      have hyF : ∃ z ∈ p'.support, z ∈ F :=
        ⟨y, p'.end_mem_support, List.mem_toFinset.mpr hy⟩
      obtain ⟨z, B, p₂, hp'_eq, hzF, hBF, -⟩ :=
        Walk.exists_eq_append_of_exists_mem_support F p' hyF
      let p₁ : G.Walk x z := Walk.cons hadj B
      have hp_eq : Walk.cons hadj p' = p₁.append p₂ := by
        rw [hp'_eq]
        rfl
      have hp₁ : p₁.IsPath := (hp_eq ▸ hp).of_append_left
      have hp₂ : p₂.IsPath := (hp_eq ▸ hp).of_append_right
      have hp₁_len : 1 ≤ p₁.length := by simp [p₁]
      have hxz : x ≠ z := fun heq ↦
        (Walk.not_nil_iff_lt_length.mpr hp₁_len) (hp₁.nil_iff_eq.mpr heq)
      have hz : z ∈ c.support := List.mem_toFinset.mp hzF
      have hp_len : (Walk.cons hadj p').length = p₁.length + p₂.length := by
        rw [hp_eq, Walk.length_append]
      have htri :
          c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
            ⟨y, c.mem_verts_toSubgraph.mpr hy⟩ ≤
          c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
            ⟨z, c.mem_verts_toSubgraph.mpr hz⟩ +
          c.toSubgraph.coe.dist ⟨z, c.mem_verts_toSubgraph.mpr hz⟩
            ⟨y, c.mem_verts_toSubgraph.mpr hy⟩ :=
        c.toSubgraph_connected.coe.dist_triangle
      have hcases :
          p₁.length <
            c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
              ⟨z, c.mem_verts_toSubgraph.mpr hz⟩ ∨
          p₂.length <
            c.toSubgraph.coe.dist ⟨z, c.mem_verts_toSubgraph.mpr hz⟩
              ⟨y, c.mem_verts_toSubgraph.mpr hy⟩ := by
        omega
      rcases hcases with hlt₁ | hlt₂
      · obtain ⟨long, short, hlong, -, -, hlong_sub, -, hsum, h2long, -, -, hdist_short⟩ :=
          IsCycle.exists_long_short_paths hc hx hz hxz
        have hshort_le : short.length ≤ long.length := by omega
        have hp₁_lt_short : p₁.length < short.length := hdist_short ▸ hlt₁
        have hp₁_ne_long : p₁ ≠ long := fun heq ↦ by
          have := congrArg Walk.length heq
          omega
        have hdisj : p₁.InternallyDisjoint long := by
          rw [Walk.internallyDisjoint_def]
          intro v hvp₁ hvlong
          by_contra hv_ne
          push Not at hv_ne
          have hvc : v ∈ c.support := c.mem_verts_toSubgraph.mp
            ((hlong_sub ▸ le_sup_left : long.toSubgraph ≤ c.toSubgraph).1
              (long.mem_verts_toSubgraph.mpr hvlong))
          rw [Walk.support_cons, List.mem_cons] at hvp₁
          exact hBF v (hvp₁.resolve_left hv_ne.1) hv_ne.2 (List.mem_toFinset.mpr hvc)
        let c' : G.Walk x x := p₁.append long.reverse
        have hc' : c'.IsCycle := hdisj.isCycle_append_reverse hp₁ hlong hp₁_ne_long
        have hp₁_sub : p₁.toSubgraph ≤ (Walk.cons hadj p').toSubgraph := by
          rw [hp_eq, Walk.toSubgraph_append]
          exact le_sup_left
        have hc'_sub : c'.toSubgraph ≤ c.toSubgraph ⊔ (Walk.cons hadj p').toSubgraph := by
          dsimp [c']
          rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse]
          refine sup_le ?_ ?_
          · exact le_trans hp₁_sub le_sup_right
          · exact le_trans (hlong_sub ▸ le_sup_left) le_sup_left
        have hc'_len : c'.length = p₁.length + long.length := by
          simp [c']
        exact ⟨x, c', hc', hc'_sub, by omega, by omega⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hp₂_le : p₂.length ≤ m := by omega
        obtain ⟨v, c', hc', hc'_sub, hc'_low, hc'_high⟩ :=
          short_cycle_aux hc m z y hz hy p₂ hp₂_le hp₂ hlt₂
        refine ⟨v, c', hc', ?_, hc'_low, hc'_high⟩
        refine le_trans hc'_sub (sup_le le_sup_left ?_)
        have hp₂_sub : p₂.toSubgraph ≤ (Walk.cons hadj p').toSubgraph := by
          rw [hp_eq, Walk.toSubgraph_append]
          exact le_sup_right
        exact le_trans hp₂_sub le_sup_right

/-- Shortcutting a cycle `c` along a path `p` between two vertices `x, y ∈ c.support` whose length
is strictly less than the distance between `x` and `y` in `c.toSubgraph.coe` produces a cycle `c'`
within `c.toSubgraph ⊔ p.toSubgraph` satisfying `c.length < 2 * c'.length` and
`c'.length < c.length`. -/
theorem short_cycle {V : Type*} {G : SimpleGraph V} {u x y : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support)
    {p : G.Walk x y} (hp : p.IsPath)
    (hlt : p.length <
      c.toSubgraph.coe.dist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
        ⟨y, c.mem_verts_toSubgraph.mpr hy⟩) :
    ∃ (v : V) (c' : G.Walk v v),
      c'.IsCycle ∧ c'.toSubgraph ≤ c.toSubgraph ⊔ p.toSubgraph ∧
      c.length < 2 * c'.length ∧ c'.length < c.length :=
  short_cycle_aux hc p.length x y hx hy p le_rfl hp hlt

end ShortCycle

section CyclePartition

/-- Helper bound: the first occurrence index of `l[i]` in `l` is at most `i`. -/
private lemma idxOf_getElem_le {α : Type*} [DecidableEq α] {l : List α} {i : ℕ}
    (hi : i < l.length) : l.idxOf l[i] ≤ i := by
  have hmem : l[i] ∈ l.take (i + 1) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have hlt : (l.take (i + 1)).idxOf l[i] < (l.take (i + 1)).length :=
    List.idxOf_lt_length_of_mem hmem
  rw [(l.take_prefix (i + 1)).idxOf_eq_of_mem hmem, List.length_take] at hlt
  omega

/-- Exact cycle-subgraph distance between two vertices along a cycle `c` given by indices
`i < j < c.length`. -/
theorem IsCycle.dist_coe_toSubgraph_getVert {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ} (hij : i < j) (hj : j < c.length) :
    c.toSubgraph.coe.dist
        ⟨c.getVert i, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i)⟩
        ⟨c.getVert j, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support j)⟩ =
      min (j - i) (c.length - (j - i)) := by
  classical
  let x := c.getVert i
  let y := c.getVert j
  have hx : x ∈ c.support := c.getVert_mem_support i
  have hy : y ∈ c.support := c.getVert_mem_support j
  have hxy : x ≠ y := fun heq ↦ by
    have := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  let W₁ := c.takeUntil x hx
  let Wrest := c.dropUntil x hx
  have hspec₁ : W₁.append Wrest = c := c.take_spec hx
  have hW₁_len : W₁.length = i := by
    have hidx : c.support.idxOf x ≤ i := by
      have hi_supp : i < c.support.length := by rw [Walk.length_support]; omega
      have hget : c.support[i]'hi_supp = x := c.support_getElem_eq_getVert hi_supp
      rw [← hget]
      exact idxOf_getElem_le hi_supp
    have hle : W₁.length ≤ c.length - 1 := by
      rw [Walk.length_takeUntil]
      omega
    have hget : c.getVert W₁.length = c.getVert i := c.getVert_length_takeUntil hx
    exact hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; exact hle)
      (by rw [Set.mem_ofPred_eq]; omega) hget
  have hy_rest : y ∈ Wrest.support := by
    have hget : Wrest.getVert (j - i) = y := by
      have := congrArg (fun w : G.Walk u u ↦ w.getVert j) hspec₁
      rw [Walk.getVert_append] at this
      split_ifs at this with hlt
      · omega
      · rw [hW₁_len] at this
        exact this
    exact hget ▸ Wrest.getVert_mem_support (j - i)
  let a := Wrest.takeUntil y hy_rest
  let W₂ := Wrest.dropUntil y hy_rest
  have hspec₂ : a.append W₂ = Wrest := Wrest.take_spec hy_rest
  have hspec : W₁.append (a.append W₂) = c := by rw [hspec₂, hspec₁]
  have ha_len_le : a.length ≤ j - i := by
    have hWrest_len : Wrest.length = c.length - i := by
      have := congrArg Walk.length hspec₁
      rw [Walk.length_append, hW₁_len] at this
      omega
    have hj_i : j - i < Wrest.support.length := by
      rw [Walk.length_support]
      omega
    have hget : Wrest.support[j - i]'hj_i = y := by
      rw [Walk.support_getElem_eq_getVert]
      have := congrArg (fun w : G.Walk u u ↦ w.getVert j) hspec₁
      rw [Walk.getVert_append] at this
      split_ifs at this with hlt
      · omega
      · rw [hW₁_len] at this
        exact this
    rw [Walk.length_takeUntil, ← hget]
    exact idxOf_getElem_le hj_i
  have ha_len : a.length = j - i := by
    have hget : c.getVert (W₁.length + a.length) = c.getVert j := by
      have hstep := congrArg (fun w : G.Walk u u ↦ w.getVert (W₁.length + a.length)) hspec
      rw [← hstep, Walk.getVert_append]
      split_ifs with hlt
      · omega
      · simp only [Nat.add_sub_cancel_left]
        rw [Walk.getVert_append]
        split_ifs with hlt'
        · omega
        · simp [y]
    have hsum_eq := hc.getVert_injOn'
      (by rw [Set.mem_ofPred_eq]; rw [hW₁_len]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hget
    omega
  have hW₂_len : W₂.length = c.length - j := by
    have := congrArg Walk.length hspec
    rw [Walk.length_append, Walk.length_append, hW₁_len, ha_len] at this
    omega
  have ha_nil : ¬a.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hW₂_nil : ¬W₂.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hspec_assoc : (W₁.append a).append W₂ = c := by rw [← Walk.append_assoc, hspec]
  have ha_path : a.IsPath :=
    ((hspec_assoc ▸ hc).isPath_of_append_left hW₂_nil).of_append_right
  let b : G.Walk x y := (W₂.append W₁).reverse
  have hb_path : b.IsPath := ((hspec ▸ hc).isPath_append_of_append_append ha_nil).reverse
  have hdisj : a.InternallyDisjoint b := by
    rw [Walk.internallyDisjoint_def]
    intro v hva hvb
    by_contra hv_ne
    push Not at hv_ne
    have hva' : v ∈ a.support.tail := (a.mem_support_iff.mp hva).resolve_left hv_ne.1
    rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff] at hvb
    have hnd := hc.support_nodup
    rw [← hspec, Walk.tail_support_append, Walk.tail_support_append, List.nodup_append',
      List.nodup_append'] at hnd
    rcases hvb with hvW₂ | hvW₁
    · exact hnd.2.1.2.2 hva' ((W₂.mem_support_iff.mp hvW₂).resolve_left hv_ne.2)
    · rcases W₁.mem_support_iff.mp hvW₁ with rfl | hvW₁'
      · exact hnd.2.1.2.2 hva' (W₂.end_mem_tail_support hW₂_nil)
      · exact hnd.2.2 hvW₁' (List.mem_append_left _ hva')
  have hsub : a.toSubgraph ⊔ b.toSubgraph = c.toSubgraph := by
    rw [Walk.toSubgraph_reverse, Walk.toSubgraph_append, ← hspec, Walk.toSubgraph_append,
      Walk.toSubgraph_append]
    ac_rfl
  have hdist := dist_coe_toSubgraph_eq_min ha_path hb_path hdisj hxy hsub
    (c.mem_verts_toSubgraph.mpr hx) (c.mem_verts_toSubgraph.mpr hy)
  have hb_len : b.length = c.length - (j - i) := by
    simp only [b, Walk.length_reverse, Walk.length_append, hW₁_len, hW₂_len]
    omega
  rw [hdist, ha_len, hb_len]

/-- Partitioning a cycle `c` of length at least `4 * k` (`1 ≤ k`) yields two disjoint `(k + 1)`-
element vertex sets `P₁, P₃ ⊆ c.support` such that every vertex of `P₁` and every vertex of `P₃`
are at distance at least `k` in `c.toSubgraph.coe`. -/
theorem IsCycle.exists_separated_subpaths {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {k : ℕ} (hk : 1 ≤ k) (hl : 4 * k ≤ c.length) :
    ∃ P₁ P₃ : Finset V,
      ∃ (hP₁ : ∀ x ∈ P₁, x ∈ c.support) (hP₃ : ∀ y ∈ P₃, y ∈ c.support),
        Disjoint P₁ P₃ ∧ P₁.card = k + 1 ∧ P₃.card = k + 1 ∧
        ∀ (x : V) (hx : x ∈ P₁) (y : V) (hy : y ∈ P₃),
          k ≤ c.toSubgraph.coe.dist
            ⟨x, c.mem_verts_toSubgraph.mpr (hP₁ x hx)⟩
            ⟨y, c.mem_verts_toSubgraph.mpr (hP₃ y hy)⟩ := by
  classical
  let I₁ : Finset ℕ := Finset.Icc 0 k
  let I₃ : Finset ℕ := Finset.Icc (2 * k) (3 * k)
  let P₁ : Finset V := I₁.image c.getVert
  let P₃ : Finset V := I₃.image c.getVert
  have hP₁ : ∀ x ∈ P₁, x ∈ c.support := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact c.getVert_mem_support i
  have hP₃ : ∀ y ∈ P₃, y ∈ c.support := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact c.getVert_mem_support j
  have hinj₁ : Set.InjOn c.getVert (I₁ : Set ℕ) := fun a ha b hb hab ↦
    hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; simp [I₁] at ha; omega)
      (by rw [Set.mem_ofPred_eq]; simp [I₁] at hb; omega) hab
  have hinj₃ : Set.InjOn c.getVert (I₃ : Set ℕ) := fun a ha b hb hab ↦
    hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; simp [I₃] at ha; omega)
      (by rw [Set.mem_ofPred_eq]; simp [I₃] at hb; omega) hab
  have hcard₁ : P₁.card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj₁]
    simp [I₁]
  have hcard₃ : P₃.card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj₃]
    simp [I₃]
    omega
  have hdisj : Disjoint P₁ P₃ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₃
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hv₃
    simp [I₁] at hi
    simp [I₃] at hj
    have heq := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hij.symm
    omega
  refine ⟨P₁, P₃, hP₁, hP₃, hdisj, hcard₁, hcard₃, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  simp [I₁] at hi
  simp [I₃] at hj
  have hdist := IsCycle.dist_coe_toSubgraph_getVert hc (by omega : i < j) (by omega : j < c.length)
  have hle : k ≤ min (j - i) (c.length - (j - i)) := by
    refine le_min (by omega) (by omega)
  exact hle.trans_eq hdist.symm

end CyclePartition

end Papers.arxiv_2305_05045
