module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.FlexibleCyclesEnum

/-!
# Box-Product Walk Projections and Canonical Tanner Simple-Cycle Walks

Shared helper lemmas for box-product cycle decompositions on `tannerGraph A □ tannerGraph B`:

1. Factor-projection compatibility with `Walk.append`, `Walk.cons` (`ofBoxProdLeft_cons_left`,
   `ofBoxProdLeft_cons_right`, `ofBoxProdRight_cons_right`, `ofBoxProdRight_cons_left`),
   `Walk.boxProdLeft`, and `Walk.boxProdRight`.
2. Unoriented box-product edge-partition lengths (`boxLeftLength`, `boxRightLength`) and factor
   edge-set projections (`boxLeftEdges`, `boxRightEdges`).
3. Canonical VN-rooted walk representative `tannerVnWalk γ` for any simple cycle `γ` of
   `tannerGraph H`, preserving `walkAltSum2DMod`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section WalkHelpers

/-- A closed walk of length at least `3` with nodup tail support is a simple cycle. -/
theorem isCycle_of_three_le_length_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    rename_i v; rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_support : q.support.Nodup := by simpa using hnodup
    refine ⟨SimpleGraph.Walk.IsPath.mk' hq_support, ?_⟩
    cases q with
    | nil => simp at hlen
    | cons h₁ q₁ =>
      intro hmem; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h.ne rfl
        · have hnil : q₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
            (SimpleGraph.Walk.IsPath.mk' (List.nodup_cons.mp hq_support).2)
          cases hnil; simp at hlen
      · exact (List.nodup_cons.mp hq_support).1
          (SimpleGraph.Walk.mem_support_of_mem_edges hmem₁ (Sym2.mem_mk_right u v))

/-- `Walk.getVert` commutes with `Walk.copy`. -/
theorem walk_getVert_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') (k : ℕ) :
    (w.copy hu hv).getVert k = w.getVert k := by
  subst hu; subst hv; rfl

/-- Cyclically rotating nodup `a ++ b ++ c` gives nodup `c ++ a`. -/
theorem list_nodup_sublist_perm_right {α : Type*} {a b c : List α}
    (h : (a ++ b ++ c).Nodup) : (c ++ a).Nodup := by
  have hp : List.Perm (c ++ a ++ b) (a ++ b ++ c) := by
    rw [List.append_assoc]
    exact List.perm_append_comm
  exact (hp.nodup_iff.mpr h).sublist (List.sublist_append_left (c ++ a) b)

/-- `walkAltSum` of a walk equals the sum over `Finset.range w.length` via `getVert`. -/
theorem walkAltSum_eq_sum_range_getVert {r n m : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    ∀ {u v : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u v),
      walkAltSum P w =
        ∑ t ∈ Finset.range w.length, tannerEdgeWeight P (w.getVert t) (w.getVert (t + 1))
  | _, _, .nil => by simp
  | u, v, .cons (v := x) h rest => by
    rw [walkAltSum_cons, walkAltSum_eq_sum_range_getVert P rest, SimpleGraph.Walk.length_cons,
      Finset.sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
    rw [add_comm]

/-- Any closed walk of length `4` in a bipartite simple graph with `4` distinct edges is a
simple cycle. -/
theorem bipartite_isCycle_of_len4_edges_card {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin r ⊕ Fin n} (w : (tannerGraph H).Walk u u) (hlen : w.length = 4)
    (hcard : w.edges.toFinset.card = 4) : w.IsCycle := by
  classical
  rcases w with _ | ⟨h01, w1⟩; · simp at hlen
  rcases w1 with _ | ⟨h12, w2⟩; · simp at hlen
  rcases w2 with _ | ⟨h23, w3⟩; · simp at hlen
  rcases w3 with _ | ⟨h30, w4⟩; · simp at hlen
  cases w4 with
  | cons _ _ => simp at hlen
  | nil =>
    rename_i v₁ v₂ v₃
    have hedge :
        ({s(u, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, u)} : Finset (Sym2 (Fin r ⊕ Fin n))).card =
          4 := by
      simpa [List.toFinset_cons] using hcard
    have h02 : u ≠ v₂ := by
      intro h; subst h
      have hset : ({s(u, v₁), s(v₁, u), s(u, v₃), s(v₃, u)} :
          Finset (Sym2 (Fin r ⊕ Fin n))) = {s(u, v₁), s(u, v₃)} := by
        ext e; simp [Sym2.eq_swap, or_comm]
      rw [hset] at hedge
      have hle := Finset.card_le_two (a := s(u, v₁)) (b := s(u, v₃))
      omega
    have h13 : v₁ ≠ v₃ := by
      intro h; subst h
      have hset : ({s(u, v₁), s(v₁, v₂), s(v₂, v₁), s(v₁, u)} :
          Finset (Sym2 (Fin r ⊕ Fin n))) = {s(u, v₁), s(v₁, v₂)} := by
        ext e; simp [Sym2.eq_swap, or_comm]
      rw [hset] at hedge
      have hle := Finset.card_le_two (a := s(u, v₁)) (b := s(v₁, v₂))
      omega
    refine isCycle_of_three_le_length_nodup _ (by simp) ?_
    change ([v₁, v₂, v₃, u] : List _).Nodup
    simp [List.nodup_cons, h01.ne.symm, h12.ne, h23.ne, h30.ne, h02.symm, h13]

end WalkHelpers

section BoxEdgePartition

/-- Left projection of `cons` along a left-factor step. -/
theorem ofBoxProdLeft_cons_left {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {a₁ a₂ : V} {b : W} {z : V × W}
    (h : (G □ H).Adj (a₁, b) (a₂, b)) (hG : G.Adj a₁ a₂) (w : (G □ H).Walk (a₂, b) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdLeft = SimpleGraph.Walk.cons hG w.ofBoxProdLeft := by
  simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases, hG]

/-- Left projection of `cons` along a right-factor step. -/
theorem ofBoxProdLeft_cons_right {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {a : V} {b₁ b₂ : W} {z : V × W}
    (h : (G □ H).Adj (a, b₁) (a, b₂)) (w : (G □ H).Walk (a, b₂) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdLeft = w.ofBoxProdLeft := by
  simp [SimpleGraph.Walk.ofBoxProdLeft, Or.by_cases]

/-- Right projection of `cons` along a right-factor step. -/
theorem ofBoxProdRight_cons_right {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {a : V} {b₁ b₂ : W} {z : V × W}
    (h : (G □ H).Adj (a, b₁) (a, b₂)) (hH : H.Adj b₁ b₂) (w : (G □ H).Walk (a, b₂) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdRight = SimpleGraph.Walk.cons hH w.ofBoxProdRight := by
  simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases, hH]

/-- Right projection of `cons` along a left-factor step. -/
theorem ofBoxProdRight_cons_left {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {a₁ a₂ : V} {b : W} {z : V × W}
    (h : (G □ H).Adj (a₁, b) (a₂, b)) (w : (G □ H).Walk (a₂, b) z) :
    (SimpleGraph.Walk.cons h w).ofBoxProdRight = w.ofBoxProdRight := by
  simp [SimpleGraph.Walk.ofBoxProdRight, Or.by_cases]

/-- Left factor projection of a walk append is the append of projections. -/
theorem ofBoxProdLeft_append {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {p q r : V × W}
    (w₁ : (G □ H).Walk p q) (w₂ : (G □ H).Walk q r) :
    (w₁.append w₂).ofBoxProdLeft = w₁.ofBoxProdLeft.append w₂.ofBoxProdLeft := by
  induction w₁ with
  | nil => rfl
  | @cons x y z h rest ih =>
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [SimpleGraph.Walk.cons_append, ofBoxProdLeft_cons_left _ hG,
        ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.cons_append, ih w₂]
    · dsimp only at hH h1; subst h1
      rw [SimpleGraph.Walk.cons_append, ofBoxProdLeft_cons_right _,
        ofBoxProdLeft_cons_right h]
      exact ih w₂

/-- Right factor projection of a walk append is the append of projections. -/
theorem ofBoxProdRight_append {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {p q r : V × W}
    (w₁ : (G □ H).Walk p q) (w₂ : (G □ H).Walk q r) :
    (w₁.append w₂).ofBoxProdRight = w₁.ofBoxProdRight.append w₂.ofBoxProdRight := by
  induction w₁ with
  | nil => rfl
  | @cons x y z h rest ih =>
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [SimpleGraph.Walk.cons_append, ofBoxProdRight_cons_left _,
        ofBoxProdRight_cons_left h]
      exact ih w₂
    · dsimp only at hH h1; subst h1
      rw [SimpleGraph.Walk.cons_append, ofBoxProdRight_cons_right _ hH,
        ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.cons_append, ih w₂]

/-- Left projection of a pure right-factor box walk is `nil`. -/
theorem ofBoxProdLeft_boxProdRight {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] (a : V) {b₁ b₂ : W}
    (w : H.Walk b₁ b₂) : (w.boxProdRight G a).ofBoxProdLeft = .nil := by
  induction w with
  | nil => rfl
  | @cons x y z h rest ih =>
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
      (rest.boxProdRight G a)).ofBoxProdLeft = .nil
    rw [ofBoxProdLeft_cons_right]
    exact ih

/-- Right projection of a pure left-factor box walk is `nil`. -/
theorem ofBoxProdRight_boxProdLeft {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (b : W) {a₁ a₂ : V}
    (w : G.Walk a₁ a₂) : (w.boxProdLeft H b).ofBoxProdRight = .nil := by
  induction w with
  | nil => rfl
  | @cons x y z h rest ih =>
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr h)
      (rest.boxProdLeft H b)).ofBoxProdRight = .nil
    rw [ofBoxProdRight_cons_left]
    exact ih

/-- Number of left-factor (`G`-horizontal) edges in an unoriented simple cycle of `G □ H`. -/
def boxLeftLength {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) : ℕ :=
  (γ.edges.filter fun e ↦ (Sym2.map Prod.snd e).IsDiag).card

/-- Number of right-factor (`H`-vertical) edges in an unoriented simple cycle of `G □ H`. -/
def boxRightLength {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) : ℕ :=
  (γ.edges.filter fun e ↦ (Sym2.map Prod.fst e).IsDiag).card

/-- Left-factor projected edge finset of an unoriented simple cycle in `G □ H`. -/
def boxLeftEdges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    Finset (Sym2 V) :=
  (γ.edges.filter fun e ↦ (Sym2.map Prod.snd e).IsDiag).image (Sym2.map Prod.fst)

/-- Right-factor projected edge finset of an unoriented simple cycle in `G □ H`. -/
def boxRightEdges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    Finset (Sym2 W) :=
  (γ.edges.filter fun e ↦ (Sym2.map Prod.fst e).IsDiag).image (Sym2.map Prod.snd)

theorem boxLeftLength_def {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    boxLeftLength γ = (γ.edges.filter fun e ↦ (Sym2.map Prod.snd e).IsDiag).card := by rfl

theorem boxRightLength_def {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    boxRightLength γ = (γ.edges.filter fun e ↦ (Sym2.map Prod.fst e).IsDiag).card := by rfl

theorem boxLeftEdges_def {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    boxLeftEdges γ =
      (γ.edges.filter fun e ↦ (Sym2.map Prod.snd e).IsDiag).image (Sym2.map Prod.fst) := by rfl

theorem boxRightEdges_def {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    boxRightEdges γ =
      (γ.edges.filter fun e ↦ (Sym2.map Prod.fst e).IsDiag).image (Sym2.map Prod.snd) := by rfl

@[simp]
theorem mem_boxLeftEdges_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H))
    (e : Sym2 V) :
    e ∈ boxLeftEdges γ ↔
      ∃ e₀ ∈ γ.edges, (Sym2.map Prod.snd e₀).IsDiag ∧ Sym2.map Prod.fst e₀ = e := by
  simp [boxLeftEdges, and_assoc]

@[simp]
theorem mem_boxRightEdges_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H))
    (e : Sym2 W) :
    e ∈ boxRightEdges γ ↔
      ∃ e₀ ∈ γ.edges, (Sym2.map Prod.fst e₀).IsDiag ∧ Sym2.map Prod.snd e₀ = e := by
  simp [boxRightEdges, and_assoc]

private theorem list_filter_toFinset_card {α : Type*} [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, l.Nodup →
      (l.toFinset.filter p).card = (l.filter fun x ↦ decide (p x)).length
  | [], _ => rfl
  | a :: t, hnd => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ t.toFinset := by simpa using ha
    by_cases hp : p a
    · rw [List.toFinset_cons, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        Finset.card_insert_of_notMem (fun hmem ↦ ha' (Finset.mem_filter.mp hmem).1)]
      simp only [List.filter_cons, hp, decide_true, ↓reduceIte, List.length_cons]
      rw [list_filter_toFinset_card p t ht]
    · rw [List.toFinset_cons, Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      simp only [List.filter_cons, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact list_filter_toFinset_card p t ht

private theorem ofBoxProdLeft_length_eq_filter {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.ofBoxProdLeft.length =
        (w.edges.filter fun e ↦ decide (Sym2.map Prod.snd e).IsDiag).length
  | _, _, .nil => rfl
  | p, _, .cons (v := y) h rest => by
    have ih := ofBoxProdLeft_length_eq_filter rest
    rcases p with ⟨p1, p2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ih]
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdLeft_cons_right h, SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hH.ne, ih]

private theorem ofBoxProdRight_length_eq_filter {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.ofBoxProdRight.length =
        (w.edges.filter fun e ↦ decide (Sym2.map Prod.fst e).IsDiag).length
  | _, _, .nil => rfl
  | p, _, .cons (v := y) h rest => by
    have ih := ofBoxProdRight_length_eq_filter rest
    rcases p with ⟨p1, p2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdRight_cons_left h, SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hG.ne, ih]
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ih]

/-- `boxLeftLength` of `ofWalk w hw` equals `w.ofBoxProdLeft.length`. -/
theorem boxLeftLength_ofWalk {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    {p : V × W} (w : (G □ H).Walk p p) (hw : w.IsCycle) :
    boxLeftLength (SimpleGraph.SimpleCycle.ofWalk w hw) = w.ofBoxProdLeft.length := by
  classical
  rw [boxLeftLength, ofBoxProdLeft_length_eq_filter,
    SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset]
  exact list_filter_toFinset_card _ w.edges hw.isTrail.edges_nodup

/-- `boxRightLength` of `ofWalk w hw` equals `w.ofBoxProdRight.length`. -/
theorem boxRightLength_ofWalk {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {p : V × W} (w : (G □ H).Walk p p) (hw : w.IsCycle) :
    boxRightLength (SimpleGraph.SimpleCycle.ofWalk w hw) = w.ofBoxProdRight.length := by
  classical
  rw [boxRightLength, ofBoxProdRight_length_eq_filter,
    SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset]
  exact list_filter_toFinset_card _ w.edges hw.isTrail.edges_nodup

/-- `boxLeftLength γ + boxRightLength γ = γ.length`. -/
theorem boxLeftLength_add_boxRightLength {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (γ : SimpleGraph.SimpleCycle (G □ H)) :
    boxLeftLength γ + boxRightLength γ = γ.length := by
  classical
  obtain ⟨p, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [boxLeftLength_ofWalk, boxRightLength_ofWalk, SimpleGraph.SimpleCycle.length_ofWalk,
    SimpleGraph.Walk.length_boxProd]

private theorem ofBoxProdLeft_edges_map_eq_filter {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.ofBoxProdLeft.edges =
        (w.edges.filter fun e ↦ decide (Sym2.map Prod.snd e).IsDiag).map (Sym2.map Prod.fst)
  | _, _, .nil => rfl
  | p, _, .cons (v := y) h rest => by
    have ih := ofBoxProdLeft_edges_map_eq_filter rest
    rcases p with ⟨p1, p2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ih]
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdLeft_cons_right h, SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hH.ne, ih]

private theorem ofBoxProdRight_edges_map_eq_filter {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      w.ofBoxProdRight.edges =
        (w.edges.filter fun e ↦ decide (Sym2.map Prod.fst e).IsDiag).map (Sym2.map Prod.snd)
  | _, _, .nil => rfl
  | p, _, .cons (v := y) h rest => by
    have ih := ofBoxProdRight_edges_map_eq_filter rest
    rcases p with ⟨p1, p2⟩; rcases y with ⟨y1, y2⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨hH, h1⟩
    · dsimp only at hG h2; subst h2
      rw [ofBoxProdRight_cons_left h, SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hG.ne, ih]
    · dsimp only at hH h1; subst h1
      rw [ofBoxProdRight_cons_right h hH, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_cons]
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ih]

/-- `boxLeftEdges` of `ofWalk w hw` equals `w.ofBoxProdLeft.edges.toFinset`. -/
theorem boxLeftEdges_ofWalk {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    {p : V × W} (w : (G □ H).Walk p p) (hw : w.IsCycle) :
    boxLeftEdges (SimpleGraph.SimpleCycle.ofWalk w hw) = w.ofBoxProdLeft.edges.toFinset := by
  ext e
  simp [boxLeftEdges, ofBoxProdLeft_edges_map_eq_filter,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]

/-- `boxRightEdges` of `ofWalk w hw` equals `w.ofBoxProdRight.edges.toFinset`. -/
theorem boxRightEdges_ofWalk {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {p : V × W} (w : (G □ H).Walk p p) (hw : w.IsCycle) :
    boxRightEdges (SimpleGraph.SimpleCycle.ofWalk w hw) = w.ofBoxProdRight.edges.toFinset := by
  ext e
  simp [boxRightEdges, ofBoxProdRight_edges_map_eq_filter,
    SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]

/-- `boxLeftEdges` commutes with `simpleCycleMap (boxProdHom f g)`. -/
theorem boxLeftEdges_map_boxProdHom {V₁ V₂ W₁ W₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq W₁] [DecidableEq W₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : G₁ →g G₂) (g : H₁ →g H₂) (hf : Function.Injective f) (hg : Function.Injective g)
    (γ : SimpleGraph.SimpleCycle (G₁ □ H₁)) :
    boxLeftEdges (simpleCycleMap (boxProdHom f g) (boxProdHom_injective hf hg) γ) =
      (boxLeftEdges γ).image (Sym2.map f) := by
  ext e
  simp only [boxLeftEdges, simpleCycleMap_edges, Finset.mem_image, Finset.mem_filter,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨⟨e₀, he₀, rfl⟩, hdiag⟩, rfl⟩
    refine ⟨Sym2.map Prod.fst e₀, ⟨e₀, ⟨he₀, ?_⟩, rfl⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, boxProdHom_apply] at hdiag ⊢
        exact hg hdiag
    · induction e₀ using Sym2.ind with | _ a b => rfl
  · rintro ⟨_, ⟨e₀, ⟨he₀, hdiag⟩, rfl⟩, rfl⟩
    refine ⟨Sym2.map (boxProdHom f g) e₀, ⟨⟨e₀, he₀, rfl⟩, ?_⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, boxProdHom_apply] at hdiag ⊢
        exact congrArg g hdiag
    · induction e₀ using Sym2.ind with | _ a b => rfl

/-- `boxRightEdges` commutes with `simpleCycleMap (boxProdHom f g)`. -/
theorem boxRightEdges_map_boxProdHom {V₁ V₂ W₁ W₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq W₁] [DecidableEq W₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : G₁ →g G₂) (g : H₁ →g H₂) (hf : Function.Injective f) (hg : Function.Injective g)
    (γ : SimpleGraph.SimpleCycle (G₁ □ H₁)) :
    boxRightEdges (simpleCycleMap (boxProdHom f g) (boxProdHom_injective hf hg) γ) =
      (boxRightEdges γ).image (Sym2.map g) := by
  ext e
  simp only [boxRightEdges, simpleCycleMap_edges, Finset.mem_image, Finset.mem_filter,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨⟨e₀, he₀, rfl⟩, hdiag⟩, rfl⟩
    refine ⟨Sym2.map Prod.snd e₀, ⟨e₀, ⟨he₀, ?_⟩, rfl⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, boxProdHom_apply] at hdiag ⊢
        exact hf hdiag
    · induction e₀ using Sym2.ind with | _ a b => rfl
  · rintro ⟨_, ⟨e₀, ⟨he₀, hdiag⟩, rfl⟩, rfl⟩
    refine ⟨Sym2.map (boxProdHom f g) e₀, ⟨⟨e₀, he₀, rfl⟩, ?_⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, boxProdHom_apply] at hdiag ⊢
        exact congrArg f hdiag
    · induction e₀ using Sym2.ind with | _ a b => rfl

end BoxEdgePartition

section CanonicalTannerWalk

/-- Canonical VN-rooted closed cycle walk representing `γ : SimpleCycle (tannerGraph H)`. -/
noncomputable def tannerVnWalk {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    (tannerGraph H).Walk (Sum.inr (Classical.choose (exists_vn_walk_of_simpleCycle γ)))
      (Sum.inr (Classical.choose (exists_vn_walk_of_simpleCycle γ))) :=
  Classical.choose (Classical.choose_spec (exists_vn_walk_of_simpleCycle γ))

theorem tannerVnWalk_isCycle {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) : (tannerVnWalk γ).IsCycle :=
  (Classical.choose_spec (Classical.choose_spec (exists_vn_walk_of_simpleCycle γ))).1

@[simp]
theorem ofWalk_tannerVnWalk {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    SimpleGraph.SimpleCycle.ofWalk (tannerVnWalk γ) (tannerVnWalk_isCycle γ) = γ :=
  (Classical.choose_spec (Classical.choose_spec (exists_vn_walk_of_simpleCycle γ))).2

@[simp]
theorem tannerVnWalk_length {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    (tannerVnWalk γ).length = γ.length := by
  rw [← SimpleGraph.SimpleCycle.length_ofWalk (tannerVnWalk γ) (tannerVnWalk_isCycle γ),
    ofWalk_tannerVnWalk]

/-- `tannerVnWalk γ` realizes `walkAltSum2DMod L₁ L₂ P (tannerVnWalk γ)` for `γ`. -/
theorem hasAltSum2DMod_tannerVnWalk {r n m₁ m₂ : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (L₁ L₂ : ℕ) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (γ : SimpleGraph.SimpleCycle (tannerGraph H)) :
    SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (walkAltSum2DMod L₁ L₂ P (tannerVnWalk γ)) :=
  (SimpleCycle.hasAltSum2DMod_iff L₁ L₂ P γ _).mpr
    ⟨_, tannerVnWalk γ, tannerVnWalk_isCycle γ, ofWalk_tannerVnWalk γ, rfl⟩

end CanonicalTannerWalk

end Papers.arxiv_2305_00137
