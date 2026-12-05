module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs

import Papers.arxiv_2312_09999.Bridges
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Part 1: Good-Cut Maximality, Maximal Even Cycle Setup, and No-Even-Cycle Case

Formalizes the opening setup and no-even-cycle case of Claim 5 from Section 3
of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`):

* Good-cut maximality reductions (`eq_pair_of_isGoodCut_subset_G1`,
  `trivial_other_comp_and_not_adj_of_isTwoCut_subset_G1`), component neighborhoods
  (`compNeighbors`), and maximal-`B₁` even-cycle selection (`exists_evenCycle_maxB1`).
* The no-even-cycle case (`clGoodCut_noEvenCycle`): if $G_1 = G[V(D) \cup \{x, y\}]$ contains no
  even cycle, then $G_1$ has the construction $T_1(x, y)$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3 (lines 408–418):
  no-even-cycle reduction (lines 413–415) and maximal-$B_1$ even cycle setup (line 417).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Component Neighborhoods, Walk Extraction, and Maximality Helpers -/

section Helpers

/-- The neighborhood $N_S(c)$ inside a separator $S$ of a connected component $c$ of $G - S$. -/
def compNeighbors {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {u ∈ S | ∃ w ∈ compVerts G S c, G.Adj w u}

lemma compNeighbors_def {V : Type*} (G : SimpleGraph V) (S : Set V)
    (c : (G.induce Sᶜ).ConnectedComponent) :
    compNeighbors G S c = {u ∈ S | ∃ w ∈ compVerts G S c, G.Adj w u} := rfl

@[simp, grind =]
lemma mem_compNeighbors_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {u : V} :
    u ∈ compNeighbors G S c ↔ u ∈ S ∧ ∃ w ∈ compVerts G S c, G.Adj w u := Iff.rfl

/-- Every vertex on the image of a walk in `G.induce S` belongs to `S`. -/
lemma mem_of_mem_support_map_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : S}
    (p : (G.induce S).Walk u v) {z : V}
    (hz : z ∈ (p.map (Embedding.induce S).toHom).support) : z ∈ S := by
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2

/-- Every walk from a vertex satisfying `P` to one failing `P` crosses an edge from `P` to `¬ P`. -/
lemma exists_boundary_step {V : Type*} {G : SimpleGraph V} {P : V → Prop} {u v : V}
    (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, P a ∧ ¬ P b ∧ G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b _ hab r ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hxy, hxs, hys⟩ := ih hb hv
      exact ⟨x, y, hx, hy, hxy, List.mem_cons_of_mem a hxs, List.mem_cons_of_mem a hys⟩
    · exact ⟨a, b, hu, hb, hab, Walk.start_mem_support _,
        List.mem_cons_of_mem a (Walk.start_mem_support r)⟩

/-- For any two distinct components `B ≠ D` of a $2$-cut `{x, y}` in a minimal counterexample,
every component of `G - {x, y}` equals `B` or `D`. -/
lemma comp_eq_or_eq_of_isTwoCut {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsTwoCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    (c : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) : c = B ∨ c = D := by
  obtain ⟨c₁, c₂, _, hall⟩ := exists_unique_two_components_of_isTwoCut hG hcut
  rcases hall B with hB | hB <;> rcases hall D with hD | hD <;> rcases hall c with hc | hc
  all_goals first
    | exact (hBD (hB.trans hD.symm)).elim
    | exact Or.inl (hc.trans hB.symm)
    | exact Or.inr (hc.trans hD.symm)

/-- Every vertex outside `V(D) ∪ {x, y}` belongs to `V(B)`. -/
lemma mem_compVerts_other_of_isTwoCut {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) {x y : V} (hcut : IsTwoCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {v : V} (hv : v ∉ compVerts G {x, y} D ∪ {x, y}) : v ∈ compVerts G {x, y} B := by
  have hvxy : v ∉ ({x, y} : Set V) := fun h ↦ hv (Or.inr h)
  refine ⟨hvxy, (comp_eq_or_eq_of_isTwoCut hG hcut hBD
    ((G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hvxy⟩)).resolve_right
      fun h ↦ hv (Or.inl ⟨hvxy, h⟩)⟩

/-- Every nonempty connected vertex subset disjoint from $S$ is contained in a unique connected
component of $G - S$. -/
lemma exists_comp_subset_of_connected {V : Type*} {G : SimpleGraph V} {U S : Set V}
    (hUne : U.Nonempty) (hUconn : (G.induce U).Preconnected) (hdisj : Disjoint U S) :
    ∃ c : (G.induce Sᶜ).ConnectedComponent, U ⊆ compVerts G S c := by
  obtain ⟨u₀, hu₀⟩ := hUne
  let c := (G.induce Sᶜ).connectedComponentMk ⟨u₀, Set.disjoint_left.mp hdisj hu₀⟩
  let f : G.induce U →g G.induce Sᶜ :=
    ⟨fun z ↦ ⟨z.1, Set.disjoint_left.mp hdisj z.2⟩, fun h ↦ h⟩
  refine ⟨c, fun u hu ↦ ⟨Set.disjoint_left.mp hdisj hu, ?_⟩⟩
  obtain ⟨w⟩ := hUconn ⟨u, hu⟩ ⟨u₀, hu₀⟩
  exact ConnectedComponent.sound (w.map f).reachable

/-- If $U$ is nonempty, connected, disjoint from $S$, and every neighbor of $U$ outside $U$ lies
in $S$, then $U$ is the exact vertex set of a connected component of $G - S$. -/
lemma exists_comp_eq_of_adj_closed {V : Type*} {G : SimpleGraph V} {U S : Set V}
    (hUne : U.Nonempty) (hUconn : (G.induce U).Preconnected) (hdisj : Disjoint U S)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U ∨ v ∈ S) :
    ∃ c : (G.induce Sᶜ).ConnectedComponent, compVerts G S c = U := by
  obtain ⟨c, hsub⟩ := exists_comp_subset_of_connected hUne hUconn hdisj
  refine ⟨c, Set.Subset.antisymm (fun v hv ↦ ?_) hsub⟩
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨w⟩ := ConnectedComponent.exact ((hsub hu₀).2.trans hv.2.symm)
  have hwalk : ∀ {a b : (Sᶜ : Set V)} (p : (G.induce Sᶜ).Walk a b), a.1 ∈ U → b.1 ∈ U := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a' b' _ hab _ ih => intro ha'; exact ih ((hclosed a'.1 ha' b'.1 hab).resolve_right b'.2)
  exact hwalk w hu₀

/-- Extract a simple subwalk from `u` to the first hit in `T`. -/
lemma exists_path_first_mem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {T : Set V} (h : ∃ z ∈ p.support, z ∈ T) :
    ∃ (w : V) (q : G.Walk u w), q.IsPath ∧ w ∈ T ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∈ T → z = w) := by
  classical
  have haux : ∀ {a b : V} (r : G.Walk a b), (∃ z ∈ r.support, z ∈ T) →
      ∃ (w : V) (hw : w ∈ r.support), w ∈ T ∧
        ∀ z ∈ (r.takeUntil w hw).support, z ∈ T → z = w := by
    intro a b r
    induction r with
    | @nil a =>
      rintro ⟨z, hz, hzT⟩; simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz
      exact ⟨z, Walk.start_mem_support _, hzT, fun y hy _ ↦ by simpa using hy⟩
    | @cons a b d hab r' ih =>
      intro hr
      by_cases haT : a ∈ T
      · exact ⟨a, Walk.start_mem_support _, haT,
          fun y hy _ ↦ by simpa [Walk.takeUntil_first] using hy⟩
      · have hr' : ∃ z ∈ r'.support, z ∈ T := by
          obtain ⟨z, hz, hzT⟩ := hr
          exact (List.mem_cons.mp hz).elim (fun hza ↦ (haT (hza ▸ hzT)).elim) (⟨z, ·, hzT⟩)
        obtain ⟨w, hwr', hwT, hfirst⟩ := ih hr'
        have hne : a ≠ w := fun haw ↦ haT (haw ▸ hwT)
        refine ⟨w, List.mem_cons_of_mem a hwr', hwT, fun y hy hyT ↦ ?_⟩
        rw [Walk.takeUntil_cons hwr' hne] at hy
        exact (List.mem_cons.mp hy).elim (fun hya ↦ (haT (hya ▸ hyT)).elim) (hfirst y · hyT)
  obtain ⟨w, hw, hwT, hfirst⟩ := haux p h
  refine ⟨w, (p.takeUntil w hw).toPath.1, (p.takeUntil w hw).toPath.2, hwT,
    fun z hz ↦ Walk.support_takeUntil_subset_support p hw (Walk.support_toPath_subset_support _ hz),
    fun z hz hzT ↦ hfirst z (Walk.support_toPath_subset_support _ hz) hzT⟩

/-- Extract a simple subwalk from the last hit in `A` to the first subsequent hit in `B`. -/
lemma exists_path_last_to_first {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {A B : Set V} (hu : u ∈ A) (hv : v ∈ B) :
    ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ a ∈ A ∧ b ∈ B ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ∈ A → z = a) ∧ (∀ z ∈ q.support, z ∈ B → z = b) := by
  obtain ⟨a, p₁, _, haA, hp₁sub, hp₁A⟩ :=
    exists_path_first_mem p.reverse ⟨u, by simp, hu⟩
  obtain ⟨b, q, hq, hbB, hqsub, hqB⟩ :=
    exists_path_first_mem p₁.reverse ⟨v, by simp, hv⟩
  refine ⟨a, b, q, hq, haA, hbB,
    fun z hz ↦ by simpa using hp₁sub z (by simpa using hqsub z hz),
    fun z hz hzA ↦ hp₁A z (by simpa using hqsub z hz) hzA, hqB⟩

/-- Build a simple path of length $\ge 2$ between two distinct neighbors $u, v \in N_S(c)$ whose
internal vertices all lie in `compVerts G S c`. -/
lemma exists_path_through_compVerts {V : Type*} {G : SimpleGraph V} {S : Set V}
    {c : (G.induce Sᶜ).ConnectedComponent} {u v : V}
    (hu : u ∈ compNeighbors G S c) (hv : v ∈ compNeighbors G S c) (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ 2 ≤ p.length ∧
      (∀ z ∈ p.support, z ∈ compVerts G S c ∨ z = u ∨ z = v) ∧
      (∀ z ∈ p.support, z ∈ S → z = u ∨ z = v) := by
  obtain ⟨huS, w₁, hw₁, hadj₁⟩ := hu
  obtain ⟨hvS, w₂, hw₂, hadj₂⟩ := hv
  obtain ⟨p, hp, _, hlen, hint⟩ := exists_path_through_component c huS hvS huv
    ⟨⟨w₁, hw₁.1⟩, hw₁.2, hadj₁.symm⟩ ⟨⟨w₂, hw₂.1⟩, hw₂.2, hadj₂⟩
  have hmem : ∀ z ∈ p.support, z ∈ compVerts G S c ∨ z = u ∨ z = v := by
    intro z hz
    by_cases hzu : z = u; · exact Or.inr (Or.inl hzu)
    by_cases hzv : z = v; · exact Or.inr (Or.inr hzv)
    refine Or.inl (hint z ?_)
    cases p with
    | nil => simp at hlen
    | cons _ r =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      have hzr : z ∈ r.support := hz.resolve_left hzu
      simp only [Walk.support_cons, List.tail_cons]
      have hreq : r.support = r.support.dropLast ++ [v] := by
        conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil r)]
        rw [Walk.getLast_support]
      rw [hreq, List.mem_append, List.mem_singleton] at hzr
      exact hzr.resolve_right hzv
  exact ⟨p, hp, hlen, hmem, fun z hz hzS ↦ (hmem z hz).elim (fun hc ↦ (hc.1 hzS).elim) id⟩

/-- No vertex set $T$ of cardinality $\le 1$ separates two sets having vertices outside $T$ in a
$2$-connected finite graph. -/
lemma not_sep_of_ncard_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {A B T : Set V}
    (hA : (A \ T).Nonempty) (hB : (B \ T).Nonempty) (hT : T.ncard ≤ 1)
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ T) : False := by
  obtain ⟨a, haA, haT⟩ := hA; obtain ⟨b, hbB, hbT⟩ := hB
  have hlt : T.encard < 2 := by
    rw [← (Set.toFinite T).cast_ncard_eq]; exact_mod_cast (by omega : T.ncard < 2)
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hlt ⟨a, haT⟩ ⟨b, hbT⟩
  obtain ⟨z, hz, hzT⟩ := hsep haA hbB (p.map (Embedding.induce Tᶜ).toHom)
  exact mem_of_mem_support_map_induce p hz hzT

/-- In a $2$-vertex-connected finite graph, every component of $G - S$ has at least $2$ neighbors
in $S$ whenever $|S| \ge 2$. -/
lemma two_le_ncard_compNeighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {S : Set V} (hS : 2 ≤ S.ncard)
    (c : (G.induce Sᶜ).ConnectedComponent) : 2 ≤ (compNeighbors G S c).ncard := by
  by_contra hlt
  obtain ⟨v, hvS, hvN⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (by omega : (compNeighbors G S c).ncard < S.ncard) (Set.toFinite _)
  obtain ⟨u, huC⟩ := compVerts_nonempty G S c
  refine not_sep_of_ncard_le_one h2 (A := compVerts G S c) (B := S) (T := compNeighbors G S c)
    ⟨u, huC, fun h ↦ huC.1 h.1⟩ ⟨v, hvS, hvN⟩ (by omega) fun a b ha hb p ↦ ?_
  obtain ⟨x₁, x₂, hx₁, hx₂, hadj, _, hx₂p⟩ := exists_boundary_step p ha (fun h ↦ h.1 hb)
  exact ⟨x₂, hx₂p, (mem_compVerts_or_mem_of_adj hx₁ hadj).resolve_left hx₂, x₁, hx₁, hadj⟩

/-- Every good $2$-cut $\{u_1, u_2\} \subseteq V(D) \cup \{x, y\}$ in a maximal-good-cut setup
must coincide with $\{x, y\}$. -/
theorem eq_pair_of_isGoodCut_subset_G1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ compVerts G {x, y} D ∪ {x, y})
    (hu₂ : u₂ ∈ compVerts G {x, y} D ∪ {x, y}) (hgood' : IsGoodCut G u₁ u₂) :
    (u₁ = x ∧ u₂ = y) ∨ (u₁ = y ∧ u₂ = x) := by
  have hnotB : ∀ w ∈ compVerts G {x, y} D ∪ {x, y}, w ∉ compVerts G {x, y} B := fun w hw hB ↦
    hw.elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hB) hB.1
  have hdisj : Disjoint (compVerts G {x, y} B) ({u₁, u₂} : Set V) :=
    Set.disjoint_right.mpr fun w hw ↦
      (Set.mem_insert_iff.mp hw).elim (· ▸ hnotB u₁ hu₁) (fun h ↦ h ▸ hnotB u₂ hu₂)
  obtain ⟨B', hBsubB'⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisj
  have hBeq : compVerts G {x, y} B = compVerts G {u₁, u₂} B' :=
    Set.eq_of_subset_of_ncard_le hBsubB'
      (hmax u₁ u₂ hgood' (fun h ↦ hnotB u₁ hu₁ (hB₀sub h)) (fun h ↦ hnotB u₂ hu₂ (hB₀sub h)) B'
        (hB₀sub.trans hBsubB')) (Set.toFinite _)
  have h2 := clTwoConnected hG
  have hmem : ∀ w : V, w ∉ compVerts G {x, y} B → (∃ b ∈ compVerts G {x, y} B, G.Adj w b) →
      w = u₁ ∨ w = u₂ := fun w hwB ⟨b, hbB, hwb⟩ ↦
    (mem_compVerts_or_mem_of_adj (hBeq ▸ hbB) hwb.symm).resolve_left fun h ↦ hwB (hBeq.symm ▸ h)
  have hx := hmem x (fun h ↦ h.1 (Or.inl rfl)) (exists_adj_mem_compVerts_left h2 hcut.1.1 B)
  have hy := hmem y (fun h ↦ h.1 (Or.inr rfl)) (exists_adj_mem_compVerts_right h2 hcut.1.1 B)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hcut.1.1 rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hcut.1.1 rfl).elim]

/-- Any $2$-cut $\{u_1, u_2\} \subseteq V(D) \cup \{x, y\}$ distinct from $\{x, y\}$ has nonadjacent
cut vertices, strictly enlarges $B$ into a component $B'$ of $G - \{u_1, u_2\}$, and has a trivial
other component $D'$ whose closure $G[V(D') \cup \{u_1, u_2\}]$ contains no odd cycle. -/
theorem trivial_other_comp_and_not_adj_of_isTwoCut_subset_G1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ compVerts G {x, y} D ∪ {x, y})
    (hu₂ : u₂ ∈ compVerts G {x, y} D ∪ {x, y}) (hcut' : IsTwoCut G u₁ u₂)
    (hne : ¬ ((u₁ = x ∧ u₂ = y) ∨ (u₁ = y ∧ u₂ = x)))
    (B' : (G.induce ({u₁, u₂}ᶜ : Set V)).ConnectedComponent)
    (hBsubB' : compVerts G {x, y} B ⊆ compVerts G {u₁, u₂} B') :
    ¬ G.Adj u₁ u₂ ∧
    2 ≤ (compVerts G {u₁, u₂} B').ncard ∧
    ∀ D' : (G.induce ({u₁, u₂}ᶜ : Set V)).ConnectedComponent, D' ≠ B' →
      (compVerts G {u₁, u₂} D').ncard = 1 ∧
      ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
        ∀ z ∈ w.support, z ∈ compVerts G {u₁, u₂} D' ∨ z = u₁ ∨ z = u₂ := by
  have h2 := clTwoConnected hG
  have hnot_good : ¬ IsGoodCut G u₁ u₂ := fun hgood ↦
    hne (eq_pair_of_isGoodCut_subset_G1 hG B₀ hcut B D hBD hB₀sub hmax hu₁ hu₂ hgood)
  have hnot_adj : ¬ G.Adj u₁ u₂ := fun hadj ↦
    hnot_good ((isGoodCut_iff_adj_or_nontrivial hG hcut').mpr (Or.inl hadj))
  have hBstrict : ∃ w ∈ compVerts G {u₁, u₂} B', w ∉ compVerts G {x, y} B := by
    have hxy_not : ¬ (x ∈ ({u₁, u₂} : Set V) ∧ y ∈ ({u₁, u₂} : Set V)) := by
      rintro ⟨hx, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hcut.1.1 rfl, hne (Or.inl ⟨rfl, rfl⟩), hne (Or.inr ⟨rfl, rfl⟩), hcut.1.1 rfl]
    by_cases hx : x ∈ ({u₁, u₂} : Set V)
    · obtain ⟨b, hbB, hyb⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 B
      exact ⟨y, (mem_compVerts_or_mem_of_adj (hBsubB' hbB) hyb.symm).resolve_right
        fun hy ↦ hxy_not ⟨hx, hy⟩, fun h ↦ h.1 (Or.inr rfl)⟩
    · obtain ⟨b, hbB, hxb⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
      exact ⟨x, (mem_compVerts_or_mem_of_adj (hBsubB' hbB) hxb.symm).resolve_right hx,
        fun h ↦ h.1 (Or.inl rfl)⟩
  have hB'card : 2 ≤ (compVerts G {u₁, u₂} B').ncard := by
    obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
    obtain ⟨w, hwB', hwB⟩ := hBstrict
    have hne_bw : b₀ ≠ w := fun h ↦ hwB (h ▸ hb₀)
    have := Set.ncard_le_ncard (show ({b₀, w} : Set V) ⊆ compVerts G {u₁, u₂} B' from by
      rintro z (rfl | rfl); exacts [hBsubB' hb₀, hwB']) (Set.toFinite _)
    rwa [Set.ncard_pair hne_bw] at this
  refine ⟨hnot_adj, hB'card, fun D' hD'B' ↦ ?_⟩
  have hno_odd : ¬ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
      ∀ z ∈ w.support, z ∈ compVerts G {u₁, u₂} D' ∨ z = u₁ ∨ z = u₂ := by
    intro hodd
    refine hnot_good ⟨hcut', fun c ↦ ?_⟩
    rcases comp_eq_or_eq_of_isTwoCut hG hcut' hD'B'.symm c with hc | hc
    · rw [hc]; exact clOddCycle hG hcut' B' hB'card
    · rw [hc]; exact hodd
  have hD'card : (compVerts G {u₁, u₂} D').ncard = 1 := by
    have hpos : 0 < (compVerts G {u₁, u₂} D').ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (compVerts_nonempty G {u₁, u₂} D')
    by_contra hne1; exact hno_odd (clOddCycle hG hcut' D' (by omega))
  exact ⟨hD'card, hno_odd⟩

/-- Every cycle list of even length in a $(0 \bmod 4)$-cycle-free graph has length at least $6$. -/
lemma six_le_length_of_even_isCycleList {V : Type*} {G : SimpleGraph V}
    (hno4 : ¬ HasCycleDivFour G) {L : List V} (hL : IsCycleList G L) (heven : Even L.length) :
    6 ≤ L.length := by
  have h3 := hL.1
  have hndvd : ¬ (4 ∣ L.length) := fun hdvd ↦ by
    obtain ⟨v, c, hc, hlen, _⟩ := hL.exists_walk_isCycle
    exact hno4 ⟨v, c, hc, hlen.symm ▸ hdvd⟩
  rw [Nat.even_iff] at heven; omega

private lemma ncard_le_natCard {V : Type*} [Finite V] (S : Set V) : S.ncard ≤ Nat.card V := by
  calc S.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card V := Set.ncard_univ V

/-- If $G_1 = G[V(D) \cup \{x, y\}]$ contains an even cycle, then there exists an even cycle list
$C$ in $G_1$ maximizing $|V(B_1)|$, where $B_1$ is the component of $G - C$ containing $B$. -/
theorem exists_evenCycle_maxB1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (heven : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Even c.length ∧
      ∀ u ∈ c.support, u ∈ compVerts G {x, y} D ∪ {x, y}) :
    ∃ (C : List V), IsCycleList G C ∧ Even C.length ∧
      (∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y}) ∧
      ∃ (B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent),
      compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁ ∧
      ∀ (C' : List V), IsCycleList G C' → Even C'.length →
        (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
        ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
          compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
          (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (C : List V), IsCycleList G C ∧ Even C.length ∧
      (∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y}) ∧
      ∃ (B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁ ∧
        (compVerts G {v : V | v ∈ C} B₁).ncard = k
  have hPex : ∃ k ≤ Nat.card V, P k := by
    obtain ⟨v, c, hc, hceven, hcsupp⟩ := heven
    obtain ⟨hL, hlen, hmem⟩ := isCycleList_of_walk_isCycle hc
    have hLG1 : ∀ u ∈ c.support.dropLast, u ∈ compVerts G {x, y} D ∪ {x, y} :=
      fun u hu ↦ hcsupp u ((hmem u).mp hu)
    have hdisj : Disjoint (compVerts G {x, y} B) {u : V | u ∈ c.support.dropLast} :=
      Set.disjoint_right.mpr fun u hu hB ↦
        (hLG1 u hu).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hB) hB.1
    obtain ⟨B₁, hBsub⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
      (connected_induce_compVerts G {x, y} B).preconnected hdisj
    exact ⟨_, ncard_le_natCard _, c.support.dropLast, hL, hlen.symm ▸ hceven, hLG1, B₁, hBsub, rfl⟩
  obtain ⟨k₀, hk₀le, hk₀P⟩ := hPex
  obtain ⟨C, hC, hCeven, hCG1, B₁, hBsub, hcard⟩ := Nat.findGreatest_spec hk₀le hk₀P
  refine ⟨C, hC, hCeven, hCG1, B₁, hBsub, fun C' hC' hC'even hC'G1 B₁' hBsub' ↦ ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (ncard_le_natCard _) ⟨C', hC', hC'even, hC'G1, B₁', hBsub', rfl⟩

/-- No even cycle $C'$ in $G_1$ can be disjoint from $B_1$ while avoiding a neighbor of $B_1$ on
$C$, by the maximality of $|V(B_1)|$. -/
lemma not_exists_evenCycle_avoiding_neighbor_of_B1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C : List V} {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {v₀ : V} {c' : G.Walk v₀ v₀} (hc' : c'.IsCycle) (hc'even : Even c'.length)
    (hc'G1 : ∀ z ∈ c'.support, z ∈ compVerts G {x, y} D ∪ {x, y})
    (hc'disj : ∀ z ∈ c'.support, z ∉ compVerts G {v : V | v ∈ C} B₁)
    {w : V} (hwN : w ∈ compNeighbors G {v : V | v ∈ C} B₁) (hw_not : w ∉ c'.support) : False := by
  obtain ⟨hL', hlen', hmem'⟩ := isCycleList_of_walk_isCycle hc'
  have hdisj : Disjoint (compVerts G {v : V | v ∈ C} B₁) {z : V | z ∈ c'.support.dropLast} :=
    Set.disjoint_right.mpr fun z hz ↦ hc'disj z ((hmem' z).mp hz)
  obtain ⟨B₁', hB₁sub⟩ := exists_comp_subset_of_connected
    (compVerts_nonempty G {v : V | v ∈ C} B₁)
    (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected hdisj
  obtain ⟨hwC, b, hbB₁, hbw⟩ := hwN
  have hwB₁' : w ∈ compVerts G {z : V | z ∈ c'.support.dropLast} B₁' :=
    (mem_compVerts_or_mem_of_adj (hB₁sub hbB₁) hbw).resolve_right fun h ↦ hw_not ((hmem' w).mp h)
  have hlt : (compVerts G {v : V | v ∈ C} B₁).ncard <
      (compVerts G {z : V | z ∈ c'.support.dropLast} B₁').ncard :=
    Set.ncard_lt_ncard ⟨hB₁sub, fun h ↦ (h hwB₁').1 hwC⟩ (Set.toFinite _)
  have hle := hCmax c'.support.dropLast hL' (hlen'.symm ▸ hc'even)
    (fun z hz ↦ hc'G1 z ((hmem' z).mp hz)) B₁' (hBsubB₁.trans hB₁sub)
  omega

/-- Every component of $G - C$ other than $B_1$ is contained in $V(D)$. -/
lemma compVerts_subset_D_of_ne_B1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁ : D₁ ≠ B₁) :
    compVerts G {v : V | v ∈ C} D₁ ⊆ compVerts G {x, y} D := by
  have h2 := clTwoConnected hG
  intro v hv
  have hvnotB : v ∉ compVerts G {x, y} B := fun h ↦
    Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁) hv (hBsubB₁ h)
  have hnot_xy : v ∉ ({x, y} : Set V) := by
    rintro (rfl | rfl)
    · obtain ⟨b, hbB, hxb⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
      exact (mem_compVerts_or_mem_of_adj (hBsubB₁ hbB) hxb.symm).elim
        (Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁) hv) hv.1
    · obtain ⟨b, hbB, hyb⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 B
      exact (mem_compVerts_or_mem_of_adj (hBsubB₁ hbB) hyb.symm).elim
        (Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁) hv) hv.1
  exact ⟨hnot_xy, (comp_eq_or_eq_of_isTwoCut hG hcut.1 hBD
    ((G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hnot_xy⟩)).resolve_left
      fun h ↦ hvnotB ⟨hnot_xy, h⟩⟩

/-- If both $x$ and $y$ lie on $C$, then $B_1 = B$ and $N_C(B_1) = \{x, y\}$. -/
lemma compVerts_eq_B_of_pair_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hxC : x ∈ C) (hyC : y ∈ C) :
    compVerts G {v : V | v ∈ C} B₁ = compVerts G {x, y} B ∧
    compNeighbors G {v : V | v ∈ C} B₁ = {x, y} := by
  have hdisj : Disjoint (compVerts G {x, y} B) {v : V | v ∈ C} :=
    Set.disjoint_right.mpr fun v hv hB ↦
      (hCG1 v hv).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hB) hB.1
  obtain ⟨c, hceq⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisj
    fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
      fun hxy ↦ hxy.elim (· ▸ hxC) (· ▸ hyC)
  have hcB₁ : c = B₁ := by
    obtain ⟨b, hb⟩ := compVerts_nonempty G {x, y} B
    exact (hceq.symm ▸ hb : b ∈ compVerts G {v : V | v ∈ C} c).2.symm.trans (hBsubB₁ hb).2
  have heq : compVerts G {v : V | v ∈ C} B₁ = compVerts G {x, y} B := hcB₁ ▸ hceq
  refine ⟨heq, Set.Subset.antisymm ?_ ?_⟩
  · rintro u ⟨huC, w, hw, hwu⟩
    exact (mem_compVerts_or_mem_of_adj (heq ▸ hw) hwu).resolve_left fun huB ↦ (heq.symm ▸ huB).1 huC
  · have h2 := clTwoConnected hG
    rintro u (rfl | rfl)
    · obtain ⟨w, hw, hxw⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
      exact ⟨hxC, w, heq.symm ▸ hw, hxw.symm⟩
    · obtain ⟨w, hw, hyw⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 B
      exact ⟨hyC, w, heq.symm ▸ hw, hyw.symm⟩

/-- An odd cycle $c'$ in $G[V(B) \cup \{x, y\}]$ together with two disjoint paths to $C$ through
$B_1$ (when $\neg(x \in C \land y \in C)$) yields an `IsAdjustableBridge` of $C$. -/
lemma isAdjustableBridge_of_B1_tuple {V : Type*} {G : SimpleGraph V}
    {x y : V} {B : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C : List V} {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hnotboth : ¬ (x ∈ C ∧ y ∈ C))
    {r₁ r₂ a₁ a₂ : V} {c' : G.Walk a₁ a₁} {p₁ : G.Walk r₁ a₁} {p₂ : G.Walk a₂ r₂}
    (hr₁C : r₁ ∈ C) (hr₂C : r₂ ∈ C)
    (hc' : c'.IsCycle) (hc'odd : Odd c'.length) (ha₂ : a₂ ∈ c'.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hc'B : ∀ z ∈ c'.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y)
    (h1c : ∀ z ∈ p₁.support, z ∈ c'.support → z = a₁)
    (h2c : ∀ z ∈ p₂.support, z ∈ c'.support → z = a₂)
    (h12 : ∀ z ∈ p₁.support, z ∉ p₂.support)
    (hS : ∀ z ∈ ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V),
      z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₁ ∨ z = r₂) :
    IsAdjustableBridge G C r₁ r₂
      ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}) := by
  let S : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}
  have hS_C : ∀ z ∈ S, z ∈ C → z = r₁ ∨ z = r₂ := fun z hz hzC ↦
    (hS z hz).resolve_left fun hB₁ ↦ hB₁.1 hzC
  have hmem_edgeC : ∀ {u v : V}, s(u, v) ∈ cycleEdgeSet C → u ∈ C ∧ v ∈ C := by
    intro u v heC; obtain ⟨_, _, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp heC
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  have hno_c' : ∀ e ∈ c'.edges, e ∉ cycleEdgeSet C := fun e he heC ↦ by
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e
    obtain ⟨huC, hvC⟩ := hmem_edgeC heC
    have hu := (hc'B u (Walk.fst_mem_support_of_mem_edges c' he)).resolve_left
      fun hB ↦ (hBsubB₁ hB).1 huC
    have hv := (hc'B v (Walk.snd_mem_support_of_mem_edges c' he)).resolve_left
      fun hB ↦ (hBsubB₁ hB).1 hvC
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [(Walk.edges_subset_edgeSet c' he).ne rfl, hnotboth ⟨huC, hvC⟩,
      hnotboth ⟨hvC, huC⟩, (Walk.edges_subset_edgeSet c' he).ne rfl]
  have hno_p₁ : ∀ e ∈ p₁.edges, e ∉ cycleEdgeSet C := fun e he heC ↦ by
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e
    obtain ⟨huC, hvC⟩ := hmem_edgeC heC
    have hu1 := Walk.fst_mem_support_of_mem_edges p₁ he
    have hv1 := Walk.snd_mem_support_of_mem_edges p₁ he
    have hur := (hS_C u (.inl (.inr hu1)) huC).resolve_right fun h ↦
      h12 u hu1 (h ▸ Walk.end_mem_support p₂)
    have hvr := (hS_C v (.inl (.inr hv1)) hvC).resolve_right fun h ↦
      h12 v hv1 (h ▸ Walk.end_mem_support p₂)
    exact (Walk.edges_subset_edgeSet p₁ he).ne (hur.trans hvr.symm)
  have hno_p₂ : ∀ e ∈ p₂.edges, e ∉ cycleEdgeSet C := fun e he heC ↦ by
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e
    obtain ⟨huC, hvC⟩ := hmem_edgeC heC
    have hu2 := Walk.fst_mem_support_of_mem_edges p₂ he
    have hv2 := Walk.snd_mem_support_of_mem_edges p₂ he
    have hur := (hS_C u (.inr hu2) huC).resolve_left fun h ↦
      h12 r₁ (Walk.start_mem_support p₁) (h ▸ hu2)
    have hvr := (hS_C v (.inr hv2) hvC).resolve_left fun h ↦
      h12 r₁ (Walk.start_mem_support p₁) (h ▸ hv2)
    exact (Walk.edges_subset_edgeSet p₂ he).ne (hur.trans hvr.symm)
  obtain ⟨c'', hc''s, hc''l, _⟩ := exists_walk_deleteEdges_of_notMem c' hno_c'
  obtain ⟨p₁'', hp₁''s, _, hp₁''p⟩ := exists_walk_deleteEdges_of_notMem p₁ hno_p₁
  obtain ⟨p₂'', hp₂''s, _, hp₂''p⟩ := exists_walk_deleteEdges_of_notMem p₂ hno_p₂
  have hc''cyc : c''.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, hc''l]
    refine ⟨?_, hc'.three_le_length⟩
    cases c'' with
    | nil => simp [Walk.length_nil] at hc''l; have := hc'.three_le_length; omega
    | cons _ rest =>
      have htail : rest.support = c'.support.tail := by simpa using congrArg List.tail hc''s
      have hrest : rest.IsPath := by rw [Walk.isPath_def, htail]; exact hc'.support_nodup
      simpa [Walk.tail_cons] using hrest
  exact ⟨⟨a₁, a₂, c'', p₁'', p₂'', hc''cyc, hc''l.symm ▸ hc'odd, hc''s.symm ▸ ha₂,
    hp₁''p hp₁, hp₂''p hp₂,
    fun z h1 h2 ↦ h1c z (hp₁''s ▸ h1) (hc''s ▸ h2),
    fun z h1 h2 ↦ h2c z (hp₂''s ▸ h1) (hc''s ▸ h2),
    fun z h1 h2 ↦ h12 z (hp₁''s ▸ h1) (hp₂''s ▸ h2),
    fun z hz ↦ .inl (.inl (hc''s ▸ hz)), fun z hz ↦ .inl (.inr (hp₁''s ▸ hz)),
    fun z hz ↦ .inr (hp₂''s ▸ hz)⟩, hr₁C, hr₂C, hS_C⟩

/-- Whenever $\neg(x \in C \land y \in C)$, the odd cycle of $G[V(B) \cup \{x, y\}]$ extends
through $B_1$ to an adjustable bridge of $C$ with endpoints in $N_C(B_1)$. -/
theorem exists_adjBridge_data_of_not_both_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C : List V} (hC : IsCycleList G C)
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hnotboth : ¬ (x ∈ C ∧ y ∈ C)) :
    ∃ (r₁ r₂ a₁ a₂ : V) (c' : G.Walk a₁ a₁) (p₁ : G.Walk r₁ a₁) (p₂ : G.Walk a₂ r₂),
      r₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧ r₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
      r₁ ≠ r₂ ∧ c'.IsCycle ∧ Odd c'.length ∧ a₂ ∈ c'.support ∧ p₁.IsPath ∧ p₂.IsPath ∧
      (∀ z ∈ c'.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y) ∧
      (∀ z ∈ p₁.support, z ∈ c'.support → z = a₁) ∧
      (∀ z ∈ p₂.support, z ∈ c'.support → z = a₂) ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      (∀ z ∈ ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V),
        z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₁ ∨ z = r₂) := by
  classical
  have h2 := clTwoConnected hG
  obtain ⟨v₀, c₀, hc₀, hc₀odd, hc₀supp⟩ := hcut.2 B
  have hB₁_xy : ∀ z ∈ c₀.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z ∈ C := by
    intro z hz
    rcases hc₀supp z hz with hzB | hzx | hzy
    · exact Or.inl (hBsubB₁ hzB)
    · rw [hzx]
      by_cases hxC : x ∈ C
      · exact Or.inr hxC
      · obtain ⟨b, hbB, hxb⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
        exact Or.inl ((mem_compVerts_or_mem_of_adj (hBsubB₁ hbB) hxb.symm).resolve_right hxC)
    · rw [hzy]
      by_cases hyC : y ∈ C
      · exact Or.inr hyC
      · obtain ⟨b, hbB, hyb⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 B
        exact Or.inl ((mem_compVerts_or_mem_of_adj (hBsubB₁ hbB) hyb.symm).resolve_right hyC)
  have hc₀_le1 : ∀ u ∈ c₀.support, ∀ v ∈ c₀.support, u ∈ C → v ∈ C → u = v := by
    intro u hu v hv huC hvC
    have hu' := (hc₀supp u hu).resolve_left fun hB ↦ (hBsubB₁ hB).1 huC
    have hv' := (hc₀supp v hv).resolve_left fun hB ↦ (hBsubB₁ hB).1 hvC
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    exacts [rfl, (hnotboth ⟨huC, hvC⟩).elim, (hnotboth ⟨hvC, huC⟩).elim, rfl]
  have hc₀_card : 3 ≤ c₀.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc₀.support_nodup]
    have hlen : c₀.support.tail.length = c₀.length := by
      have := c₀.length_support; cases c₀ <;> simp_all
    rw [hlen]; exact hc₀.three_le_length
  have hC_card : 3 ≤ C.toFinset.card := by rw [List.toFinset_card_of_nodup hC.2.1]; exact hC.1
  have hstay_B1 : ∀ {a r : V} (q : G.Walk a r), q.IsPath → a ∈ compVerts G {v : V | v ∈ C} B₁ →
      r ∈ C → (∀ z ∈ q.support, z ∈ C → z = r) →
      r ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
        ∀ z ∈ q.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r := by
    intro a r q hq haB₁ hrC hqC
    have hlen : 1 ≤ q.length := by cases q with | nil => exact (haB₁.1 hrC).elim | cons _ _ => simp
    have hst : ∀ k < q.length, q.getVert k ∈ compVerts G {v : V | v ∈ C} B₁ := by
      intro k hk; induction k with
      | zero => simpa using haB₁
      | succ k ih =>
        refine (mem_compVerts_or_mem_of_adj (ih (by omega))
          (q.adj_getVert_succ (by omega))).resolve_right fun hzC ↦ (by omega : k + 1 ≠ q.length)
            (hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
              (by simp only [Set.mem_ofPred_eq]; omega)
              ((hqC _ (Walk.getVert_mem_support q (k + 1)) hzC).trans q.getVert_length.symm))
    have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
    rw [Nat.sub_add_cancel hlen, Walk.getVert_length] at hadj
    refine ⟨⟨hrC, _, hst (q.length - 1) (by omega), hadj⟩, fun z hz ↦ ?_⟩
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hlt : k < q.length
    · exact Or.inl (hst k hlt)
    · exact Or.inr (by rw [show k = q.length by omega, Walk.getVert_length])
  by_cases hhit : ∃ w ∈ c₀.support, w ∈ C
  · obtain ⟨w, hwc₀, hwC⟩ := hhit
    have hwN : w ∈ compNeighbors G {v : V | v ∈ C} B₁ := by
      rcases (hc₀supp w hwc₀).resolve_left (fun hB ↦ (hBsubB₁ hB).1 hwC) with rfl | rfl
      · obtain ⟨b, hbB, hxb⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 B
        exact ⟨hwC, b, hBsubB₁ hbB, hxb.symm⟩
      · obtain ⟨b, hbB, hyb⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 B
        exact ⟨hwC, b, hBsubB₁ hbB, hyb.symm⟩
    obtain ⟨u₀, hu₀, hu₀w⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simp only [Finset.card_singleton]; omega :
        ({w} : Finset V).card < c₀.support.tail.toFinset.card)
    obtain ⟨v₁, hv₁, hv₁w⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simp only [Finset.card_singleton]; omega : ({w} : Finset V).card < C.toFinset.card)
    have hu₀_s : u₀ ∈ c₀.support := List.mem_of_mem_tail (List.mem_toFinset.mp hu₀)
    have hpre : (G.induce ({w}ᶜ : Set V)).Preconnected := (isVertexConnected_iff.mp h2).2 (by simp)
    obtain ⟨p_sub⟩ :=
      hpre ⟨u₀, Finset.notMem_singleton.mp hu₀w⟩ ⟨v₁, Finset.notMem_singleton.mp hv₁w⟩
    obtain ⟨a₂, r₂, q, hq, ha₂, hr₂C, hqsub, hqA, hqB⟩ := exists_path_last_to_first
      (p_sub.map (Embedding.induce ({w}ᶜ : Set V)).toHom)
      (A := {z | z ∈ c₀.support}) (B := {z | z ∈ C}) hu₀_s (List.mem_toFinset.mp hv₁)
    have hp_nw : ∀ z ∈ q.support, z ≠ w :=
      fun z hz ↦ mem_of_mem_support_map_induce p_sub (hqsub z hz)
    have ha₂B₁ : a₂ ∈ compVerts G {v : V | v ∈ C} B₁ :=
      (hB₁_xy a₂ ha₂).resolve_right fun hC' ↦
        hp_nw a₂ (Walk.start_mem_support q) (hc₀_le1 a₂ ha₂ w hwc₀ hC' hwC)
    obtain ⟨hr₂N, hqB₁⟩ := hstay_B1 q hq ha₂B₁ hr₂C hqB
    refine ⟨w, r₂, w, a₂, c₀.rotate w hwc₀, Walk.nil, q, hwN, hr₂N,
      (hp_nw r₂ (Walk.end_mem_support q)).symm, hc₀.rotate hwc₀,
      by simpa [Walk.length_rotate] using hc₀odd,
      (Walk.mem_support_rotate_iff c₀ w hwc₀).mpr ha₂, Walk.IsPath.nil, hq,
      fun z hz ↦ hc₀supp z ((Walk.mem_support_rotate_iff c₀ w hwc₀).mp hz),
      fun z hz _ ↦ by simpa using hz,
      fun z hz hzc ↦ hqA z hz ((Walk.mem_support_rotate_iff c₀ w hwc₀).mp hzc),
      fun z hz1 hz2 ↦ hp_nw z hz2 (by simpa using hz1), ?_⟩
    rintro z ((hzc | hzp1) | hzq)
    · have hzc' := (Walk.mem_support_rotate_iff c₀ w hwc₀).mp hzc
      exact (hB₁_xy z hzc').imp_right fun hzC ↦ Or.inl (hc₀_le1 z hzc' w hwc₀ hzC hwC)
    · exact Or.inr (Or.inl (by simpa using hzp1))
    · exact (hqB₁ z hzq).imp_right Or.inr
  · push Not at hhit
    let U : Set V := compVerts G {v : V | v ∈ C} B₁ ∪ {v : V | v ∈ C}
    let H : SimpleGraph U := G.induce U
    have hc₀U : ∀ z ∈ c₀.support, z ∈ U :=
      fun z hz ↦ Or.inl ((hB₁_xy z hz).resolve_right (hhit z hz))
    have hsep : ∀ T : Set U, H.IsABSeparator {z : U | z.1 ∈ c₀.support} {z : U | z.1 ∈ C} T →
        2 ≤ T.ncard := by
      intro T hT; by_contra hlt
      let TV : Set V := Subtype.val '' T
      have hTV : TV.ncard ≤ 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; omega
      have hA_ne : ({z : V | z ∈ c₀.support} \ TV).Nonempty := by
        obtain ⟨z, hz, hzTV⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by have : TV.toFinset.card ≤ 1 := by rwa [← Set.ncard_eq_toFinset_card']
              omega : TV.toFinset.card < c₀.support.tail.toFinset.card)
        exact ⟨z, List.mem_of_mem_tail (List.mem_toFinset.mp hz), by simpa using hzTV⟩
      have hB_ne : ({z : V | z ∈ C} \ TV).Nonempty := by
        obtain ⟨z, hz, hzTV⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by have : TV.toFinset.card ≤ 1 := by rwa [← Set.ncard_eq_toFinset_card']
              omega : TV.toFinset.card < C.toFinset.card)
        exact ⟨z, List.mem_toFinset.mp hz, by simpa using hzTV⟩
      refine not_sep_of_ncard_le_one h2 hA_ne hB_ne hTV fun a b ha hb p ↦ ?_
      obtain ⟨w, q, hq, hwC, hqsub, hqfirst⟩ :=
        exists_path_first_mem p ⟨b, Walk.end_mem_support p, hb⟩
      have hqU : ∀ z ∈ q.support, z ∈ U := fun z hz ↦
        ((hstay_B1 q hq ((hB₁_xy a ha).resolve_right (hhit a ha)) hwC hqfirst).2 z hz).imp_right
          fun (h : z = w) ↦ h ▸ hwC
      obtain ⟨z, hz, hzT⟩ := hT ha hwC (q.induce U hqU)
      have hzq : z.1 ∈ q.support := by
        have h1 : ∀ {u₁ u₂ : V} (r : G.Walk u₁ u₂) (hr : ∀ z ∈ r.support, z ∈ U),
            ((r.induce U hr).map (Embedding.induce U).toHom).support = r.support := by
          intro u₁ u₂ r; induction r with
          | nil => intro _; rfl
          | cons _ r' ih =>
            intro hr
            change _ :: ((r'.induce U _).map (Embedding.induce U).toHom).support = _ :: r'.support
            rw [ih]; rfl
        rw [← h1 q hqU, Walk.support_map, List.mem_map]; exact ⟨z, hz, rfl⟩
      exact ⟨z.1, hqsub z.1 hzq, z, hzT, rfl⟩
    obtain ⟨a, b, p, ha, hb, _, hdisj⟩ :=
      exists_disjoint_paths_menger H {z : U | z.1 ∈ c₀.support} {z : U | z.1 ∈ C} 2 hsep
    let ι : H →g G := (Embedding.induce U).toHom
    have htrim : ∀ i : Fin 2, ∃ (ai ri : V) (qi : G.Walk ai ri),
        qi.IsPath ∧ ai ∈ c₀.support ∧ ri ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧
        (∀ z ∈ qi.support, z ∈ ((p i).map ι).support) ∧
        (∀ z ∈ qi.support, z ∈ c₀.support → z = ai) ∧
        (∀ z ∈ qi.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = ri) := by
      intro i
      obtain ⟨ai, ri, qi, hqi, hai, hriC, hqisub, hqiA, hqiB⟩ := exists_path_last_to_first
        ((p i).map ι) (A := {z | z ∈ c₀.support}) (B := {z | z ∈ C}) (ha i) (hb i)
      obtain ⟨hriN, hqiB₁⟩ :=
        hstay_B1 qi hqi ((hB₁_xy ai hai).resolve_right (hhit ai hai)) hriC hqiB
      exact ⟨ai, ri, qi, hqi, hai, hriN, hqisub, hqiA, hqiB₁⟩
    obtain ⟨a₁, r₁, q₁, hq₁, ha₁, hr₁N, hq₁sub, hq₁A, hq₁B₁⟩ := htrim 0
    obtain ⟨a₂, r₂, q₂, hq₂, ha₂, hr₂N, hq₂sub, hq₂A, hq₂B₁⟩ := htrim 1
    have hqdisj : ∀ z ∈ q₁.support, z ∉ q₂.support := fun z hz1 hz2 ↦ by
      have h1 := hq₁sub z hz1; have h2 := hq₂sub z hz2
      rw [Walk.support_map, List.mem_map] at h1 h2
      obtain ⟨u₁, hu₁, rfl⟩ := h1; obtain ⟨u₂, hu₂, heq⟩ := h2
      exact hdisj 0 1 (by decide) u₁ hu₁ (Subtype.ext heq.symm ▸ hu₂)
    refine ⟨r₁, r₂, a₁, a₂, c₀.rotate a₁ ha₁, q₁.reverse, q₂, hr₁N, hr₂N,
      fun h ↦ hqdisj r₁ (Walk.end_mem_support q₁) (h ▸ Walk.end_mem_support q₂),
      hc₀.rotate ha₁, by simpa [Walk.length_rotate] using hc₀odd,
      (Walk.mem_support_rotate_iff c₀ a₁ ha₁).mpr ha₂, hq₁.reverse, hq₂,
      fun z hz ↦ hc₀supp z ((Walk.mem_support_rotate_iff c₀ a₁ ha₁).mp hz),
      fun z hz hzc ↦ hq₁A z (by simpa using hz) ((Walk.mem_support_rotate_iff c₀ a₁ ha₁).mp hzc),
      fun z hz hzc ↦ hq₂A z hz ((Walk.mem_support_rotate_iff c₀ a₁ ha₁).mp hzc),
      fun z hz1 hz2 ↦ hqdisj z (by simpa using hz1) hz2, ?_⟩
    rintro z ((hzc | hzp1) | hzp2)
    · have hzc' := (Walk.mem_support_rotate_iff c₀ a₁ ha₁).mp hzc
      exact Or.inl ((hB₁_xy z hzc').resolve_right (hhit z hzc'))
    · exact (hq₁B₁ z (by simpa using hzp1)).imp_right Or.inl
    · exact (hq₂B₁ z hzp2).imp_right Or.inr

end Helpers

/-! ### 2. Claim 5 No-Even-Cycle Case (`G₁` has no even cycle → `T₁(x, y)`) -/

section NoEvenCycle

private lemma no_chord_of_no_even_cycle {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hnoEven : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Even c.length ∧
      ∀ u ∈ c.support, u ∈ S)
    {L : List V} (hL : IsCycleList G L) (hLS : ∀ u ∈ L, u ∈ S)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) (hadj : G.Adj u v) :
    s(u, v) ∈ cycleEdgeSet L := by
  by_contra hnot
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hij : i ≠ j := fun h ↦ hadj.ne (by subst h; rfl)
  let a₁ := cycleArc G hL i j hi hj
  let a₂ := (cycleArc G hL j i hj hi).reverse
  let e : G.Walk (L[i]'hi) (L[j]'hj) := Walk.cons hadj Walk.nil
  have ha₁_ge2 : 2 ≤ a₁.length := by
    have hpos := cyclicDist_pos_of_ne hi hj hij
    by_contra hlt
    have h1 : (j + L.length - i) % L.length = 1 := by
      simp only [a₁, cycleArc_length] at hlt; omega
    exact hnot ((mem_cycleEdgeSet_iff_exists_getElem L _).mpr ⟨i, hi, by
      simp [show (i + 1) % L.length = j by simpa [h1] using add_cyclicDist_mod hi hj]⟩)
  have ha₂_ge2 : 2 ≤ a₂.length := by
    have hpos := cyclicDist_pos_of_ne hj hi hij.symm
    by_contra hlt
    have h1 : (i + L.length - j) % L.length = 1 := by
      simp only [a₂, Walk.length_reverse, cycleArc_length] at hlt; omega
    exact hnot ((mem_cycleEdgeSet_iff_exists_getElem L _).mpr ⟨j, hj, by
      simp [show (j + 1) % L.length = i by simpa [h1] using add_cyclicDist_mod hj hi]⟩)
  have hd12 : ∀ z ∈ a₁.support, z ∈ a₂.support → z = L[i]'hi ∨ z = L[j]'hj :=
    fun z h1 h2 ↦ cycleArc_internallyDisjoint G hL hi hj hij h1 h2
  have hde : ∀ (p : G.Walk (L[i]'hi) (L[j]'hj)) z, z ∈ p.support → z ∈ e.support →
      z = L[i]'hi ∨ z = L[j]'hj := fun _ z _ hze ↦ by
    simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hze
    exact hze
  have hne_ae : ∀ (p : G.Walk (L[i]'hi) (L[j]'hj)), 2 ≤ p.length → p ≠ e := fun p hp h ↦ by
    have := congrArg Walk.length h; simp only [e, Walk.length_cons, Walk.length_nil] at this; omega
  obtain ⟨c, hc, hceven, hcsupp⟩ := exists_even_isCycle_of_theta hadj.ne
    (cycleArc_isPath G hL i j hi hj) (cycleArc_isPath G hL j i hj hi).reverse
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
    (ne_of_two_le_length_of_internallyDisjoint (cycleArc_isPath G hL i j hi hj) ha₁_ge2 hd12)
    (hne_ae a₂ ha₂_ge2) (hne_ae a₁ ha₁_ge2) hd12 (hde a₂) (hde a₁)
  refine hnoEven ⟨L[i]'hi, c, hc, hceven, fun z hz ↦ ?_⟩
  rcases hcsupp z hz with h1 | h2 | h3
  · exact hLS z (cycleArc_mem_list G hL hi hj h1)
  · exact hLS z (cycleArc_mem_list G hL hj hi (by simpa [a₂] using h2))
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h3
    rcases h3 with rfl | rfl <;> exact hLS _ (List.getElem_mem _)

/-- If every edge incident to `L[k]` in $G$ is a cycle edge of `L`, then `G.degree (L[k]) = 2`. -/
lemma degree_eq_two_of_no_chord_in_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List V} (hL : IsCycleList G L)
    {k : ℕ} (hk : k < L.length)
    (hnb : ∀ v, G.Adj (L[k]'hk) v → s(L[k]'hk, v) ∈ cycleEdgeSet L) :
    G.degree (L[k]'hk) = 2 := by
  classical
  have hpos := hL.pos_length
  let prev := L[(k + L.length - 1) % L.length]'(Nat.mod_lt _ hpos)
  let next := L[(k + 1) % L.length]'(Nat.mod_lt _ hpos)
  have hnext_adj : G.Adj (L[k]'hk) next := hL.2.2 k hk
  have hprev_adj : G.Adj (L[k]'hk) prev := by
    have hmod : ((k + L.length - 1) % L.length + 1) % L.length = k := by
      have : (k + L.length - 1 + 1) % L.length = k := by
        rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      simpa [Nat.add_mod, Nat.mod_mod] using this
    simpa [prev, hmod] using (hL.2.2 ((k + L.length - 1) % L.length) (Nat.mod_lt _ hpos)).symm
  have hne_pn : prev ≠ next := fun heq ↦ by
    have hidx := hL.getElem_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) heq
    have h3 := hL.1
    by_cases hk0 : k = 0
    · subst hk0; rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
      omega
    · have h1 : (k + L.length - 1) % L.length = k - 1 := by
        rw [show k + L.length - 1 = (k - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hidx
      by_cases hkl : k + 1 = L.length
      · rw [hkl, Nat.mod_self] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega
  rw [← card_neighborFinset_eq_degree]
  have hset : G.neighborFinset (L[k]'hk) = {prev, next} := by
    ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (· ▸ hprev_adj) (· ▸ hnext_adj)⟩
    obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem L _).mp (hnb v hadj)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · obtain rfl : k = i := hL.getElem_inj hk hi h1; exact Or.inr rfl
    · have hi1 : (i + 1) % L.length = k := (hL.getElem_inj hk (Nat.mod_lt _ hpos) h1).symm
      have hprev_eq : i = (k + L.length - 1) % L.length := by
        have h3 := hL.1
        by_cases hlast : i + 1 = L.length
        · rw [hlast, Nat.mod_self] at hi1; subst hi1
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hi1; subst hi1
          rw [show i + 1 + L.length - 1 = i + L.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      exact Or.inl (by simp only [prev, ← hprev_eq])
  rw [hset, Finset.card_pair hne_pn]

/-- **Claim 5 (no-even-cycle case)**: if $G_1 = G[V(D) \cup \{x, y\}]$ contains no even cycle,
then $G_1$ has the construction $T_1(x, y)$. -/
theorem clGoodCut_noEvenCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    (hnoEven : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Even c.length ∧
      ∀ u ∈ c.support, u ∈ compVerts G {x, y} D ∪ {x, y}) :
    IsT1Construction G x y (compVerts G {x, y} D) := by
  classical
  have h2 := clTwoConnected hG
  let G₁V : Set V := compVerts G {x, y} D ∪ {x, y}
  obtain ⟨v₀, c₀, hc₀, hc₀odd, hc₀supp⟩ := hcut.2 D
  obtain ⟨hL, hLlen, hLmem⟩ := isCycleList_of_walk_isCycle hc₀
  set L := c₀.support.dropLast
  have hLG1 : ∀ u ∈ L, u ∈ G₁V := fun u hu ↦
    (hc₀supp u ((hLmem u).mp hu)).elim Or.inl Or.inr
  have hLodd : Odd L.length := hLlen.symm ▸ hc₀odd
  have hLcard : 3 ≤ ({v : V | v ∈ L} : Set V).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have : Finset.univ.filter (· ∈ L) = L.toFinset := by ext z; simp
    rw [this, List.toFinset_card_of_nodup hL.2.1]; exact hL.1
  have hL_notB : ∀ v ∈ L, v ∉ compVerts G {x, y} B := fun v hv hB ↦
    (hLG1 v hv).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hB) hB.1
  let Rem : Set V := G₁V \ {v : V | v ∈ L}
  let Grem : SimpleGraph Rem := G.induce Rem
  -- Every component of G₁ - L has at most one neighbor on L.
  have hrem_le1 : ∀ (K : Grem.ConnectedComponent) {u₁ u₂ : V}, u₁ ∈ L → u₂ ∈ L →
      (∃ w₁ : Rem, Grem.connectedComponentMk w₁ = K ∧ G.Adj w₁.1 u₁) →
      (∃ w₂ : Rem, Grem.connectedComponentMk w₂ = K ∧ G.Adj w₂.1 u₂) → u₁ = u₂ := by
    intro K u₁ u₂ hu₁ hu₂ ⟨w₁, hw₁K, hadj₁⟩ ⟨w₂, hw₂K, hadj₂⟩
    by_contra hne
    obtain ⟨p_raw⟩ := ConnectedComponent.exact (hw₁K.trans hw₂K.symm)
    let p_ind := p_raw.toPath.1
    let p : G.Walk u₁ u₂ := Walk.cons hadj₁.symm ((liftInduceWalk p_ind).concat hadj₂)
    have hp_path : p.IsPath :=
      Walk.IsPath.cons (isPath_concat_of_not_mem (liftInduceWalk_isPath p_raw.toPath.2) hadj₂
        fun h ↦ (liftInduceWalk_mem p_ind h).2 hu₂)
        (by rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | rfl); exacts [(liftInduceWalk_mem p_ind h).2 hu₁, hne rfl])
    have hp_supp : ∀ z ∈ p.support, z ∈ Rem ∨ z = u₁ ∨ z = u₂ := fun z hz ↦ by
      simp only [p, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | h | rfl
      exacts [.inr (.inl rfl), .inl (liftInduceWalk_mem p_ind h), .inr (.inr rfl)]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu₂
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    let a₁ := cycleArc G hL i j hi hj
    let a₂ := (cycleArc G hL j i hj hi).reverse
    have hd12 : ∀ z ∈ a₁.support, z ∈ a₂.support → z = L[i]'hi ∨ z = L[j]'hj :=
      fun z h1 h2 ↦ cycleArc_internallyDisjoint G hL hi hj hij h1 h2
    have hdp : ∀ (q : G.Walk (L[i]'hi) (L[j]'hj)), (∀ z ∈ q.support, z ∈ L) →
        ∀ z ∈ q.support, z ∈ p.support → z = L[i]'hi ∨ z = L[j]'hj := fun q hqL z hzq hzp ↦
      (hp_supp z hzp).resolve_left fun hzR ↦ hzR.2 (hqL z hzq)
    have ha12_ne : a₁ ≠ a₂ := by
      have hsum := cycleArc_length_add_symm G hL hi hj hij; have h3 := hL.1
      by_cases h1 : 2 ≤ a₁.length
      · exact ne_of_two_le_length_of_internallyDisjoint (cycleArc_isPath G hL i j hi hj) h1 hd12
      · simp only [a₁] at h1
        exact (ne_of_two_le_length_of_internallyDisjoint (cycleArc_isPath G hL j i hj hi).reverse
          (by simp only [Walk.length_reverse]; omega) (fun z h2 h1 ↦ hd12 z h1 h2)).symm
    have hw₁_p : w₁.1 ∈ p.support := by
      simp [p, Walk.support_cons, Walk.support_concat, liftInduceWalk_support]
    obtain ⟨c, hc, hceven, hcsupp⟩ := exists_even_isCycle_of_theta hne
      (cycleArc_isPath G hL i j hi hj) (cycleArc_isPath G hL j i hj hi).reverse hp_path ha12_ne
      (fun h ↦ w₁.2.2 (cycleArc_mem_list G hL hj hi (by rw [← h] at hw₁_p; simpa using hw₁_p)))
      (fun h ↦ w₁.2.2 (cycleArc_mem_list G hL hi hj (h.symm ▸ hw₁_p)))
      hd12 (hdp a₂ fun z h ↦ cycleArc_mem_list G hL hj hi (by simpa [a₂] using h))
      (hdp a₁ fun z h ↦ cycleArc_mem_list G hL hi hj h)
    refine hnoEven ⟨L[i]'hi, c, hc, hceven, fun z hz ↦ ?_⟩
    rcases hcsupp z hz with h1 | h2 | h3
    · exact hLG1 z (cycleArc_mem_list G hL hi hj h1)
    · exact hLG1 z (cycleArc_mem_list G hL hj hi (by simpa [a₂] using h2))
    · exact (hp_supp z h3).elim (·.1) (fun h ↦ h.elim (· ▸ hLG1 _ hu₁) (· ▸ hLG1 _ hu₂))
  -- Step 2: Rem = ∅.
  have hrem_empty : Rem = ∅ := by
    by_contra hne_rem
    have hrem_ne : Rem.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_rem
    let KV : Grem.ConnectedComponent → Set V := fun K ↦
      {v : V | ∃ hv : v ∈ Rem, Grem.connectedComponentMk ⟨v, hv⟩ = K}
    have hKV_adj : ∀ (K : Grem.ConnectedComponent), ∀ u ∈ KV K, ∀ v, G.Adj u v →
        v ∈ KV K ∨ v ∈ L ∨ (v ∈ compVerts G {x, y} B ∧ (u = x ∨ u = y)) := by
      intro K u ⟨huR, huK⟩ v huv
      by_cases hvL : v ∈ L; · exact .inr (.inl hvL)
      by_cases hvG1 : v ∈ G₁V
      · exact .inl ⟨⟨hvG1, hvL⟩, (ConnectedComponent.sound
          (show Grem.Adj ⟨u, huR⟩ ⟨v, ⟨hvG1, hvL⟩⟩ from huv).symm.reachable).trans huK⟩
      · have hvB := mem_compVerts_other_of_isTwoCut hG hcut.1 hBD hvG1
        have huxy := (mem_compVerts_or_mem_of_adj hvB huv.symm).resolve_left fun huB ↦
          huR.1.elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) huB) huB.1
        exact .inr (.inr ⟨hvB, huxy⟩)
    have hN_le1 : ∀ K : Grem.ConnectedComponent,
        ({u ∈ L | ∃ w ∈ KV K, G.Adj w u} : Set V).ncard ≤ 1 := by
      intro K
      let N : Set V := {u ∈ L | ∃ w ∈ KV K, G.Adj w u}
      by_contra hgt
      have h1lt : 1 < N.ncard := by change ¬ N.ncard ≤ 1 at hgt; omega
      obtain ⟨u₁, ⟨hu₁L, w₁, ⟨hw₁R, hw₁K⟩, hadj₁⟩, u₂, ⟨hu₂L, w₂, ⟨hw₂R, hw₂K⟩, hadj₂⟩, hne⟩ :=
        (Set.one_lt_ncard (Set.toFinite N)).mp h1lt
      exact hne (hrem_le1 K hu₁L hu₂L ⟨⟨w₁, hw₁R⟩, hw₁K, hadj₁⟩ ⟨⟨w₂, hw₂R⟩, hw₂K, hadj₂⟩)
    have hL_diff_ne : ∀ T : Set V, T.ncard ≤ 1 → ({v : V | v ∈ L} \ T).Nonempty := fun T hT ↦
      let ⟨v, hvL, hvT⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
        (by omega : T.ncard < ({v : V | v ∈ L} : Set V).ncard) (Set.toFinite _)
      ⟨v, hvL, hvT⟩
    have hK_has_xy : ∀ K : Grem.ConnectedComponent, x ∈ KV K ∨ y ∈ KV K := by
      intro K; by_contra hno; push Not at hno
      obtain ⟨⟨w₀, hw₀R⟩, rfl⟩ := K.exists_rep
      let K₀ := Grem.connectedComponentMk ⟨w₀, hw₀R⟩
      let N : Set V := {u ∈ L | ∃ w ∈ KV K₀, G.Adj w u}
      refine not_sep_of_ncard_le_one h2 (A := KV K₀) (B := {v : V | v ∈ L}) (T := N)
        ⟨w₀, ⟨hw₀R, rfl⟩, fun h ↦ hw₀R.2 h.1⟩
        (hL_diff_ne N (hN_le1 K₀)) (hN_le1 K₀) fun a b ha hb p ↦ ?_
      obtain ⟨x₁, x₂, hx₁, hx₂, hadj, _, hx₂p⟩ := exists_boundary_step p ha (fun h ↦ h.1.2 hb)
      rcases hKV_adj K₀ x₁ hx₁ x₂ hadj with h1 | h2' | ⟨_, huxy⟩
      · exact (hx₂ h1).elim
      · exact ⟨x₂, hx₂p, h2', x₁, hx₁, hadj⟩
      · exact (huxy.elim (fun h ↦ hno.1 (h ▸ hx₁)) (fun h ↦ hno.2 (h ▸ hx₁))).elim
    have hK_not_both : ∀ K : Grem.ConnectedComponent, ¬ (x ∈ KV K ∧ y ∈ KV K) := by
      intro K ⟨hxK, hyK⟩
      have honly : ∀ K', K' = K := fun K' ↦
        (hK_has_xy K').elim (fun h ↦ h.2.symm.trans hxK.2) (fun h ↦ h.2.symm.trans hyK.2)
      let N : Set V := {u ∈ L | ∃ w ∈ KV K, G.Adj w u}
      obtain ⟨b₀, hb₀B⟩ := compVerts_nonempty G {x, y} B
      refine not_sep_of_ncard_le_one h2 (A := compVerts G {x, y} B) (B := {v : V | v ∈ L}) (T := N)
        ⟨b₀, hb₀B, fun h ↦ hL_notB b₀ h.1 hb₀B⟩
        (hL_diff_ne N (hN_le1 K)) (hN_le1 K) fun a b ha hb p ↦ ?_
      obtain ⟨x₁, x₂, hx₁, hx₂, hadj, _, hx₂p⟩ :=
        exists_boundary_step (P := fun z ↦ z ∉ L) p (fun h ↦ hL_notB a h ha) (not_not.mpr hb)
      have hx₂L : x₂ ∈ L := not_not.mp hx₂
      have hx₁G1 : x₁ ∈ G₁V := by
        by_contra hnotG1
        rcases mem_compVerts_or_mem_of_adj (mem_compVerts_other_of_isTwoCut hG hcut.1 hBD hnotG1)
            hadj with hB | rfl | rfl
        exacts [hL_notB x₂ hx₂L hB, hxK.1.2 hx₂L, hyK.1.2 hx₂L]
      exact ⟨x₂, hx₂p, hx₂L, x₁, ⟨⟨hx₁G1, hx₁⟩, honly _⟩, hadj⟩
    have hK_uniq_nb : ∀ K : Grem.ConnectedComponent, ∃ u ∈ L,
        (∃ w ∈ KV K, G.Adj w u) ∧ ∀ v ∈ L, (∃ w ∈ KV K, G.Adj w v) → v = u := by
      intro K
      have hex : ∃ u ∈ L, ∃ w ∈ KV K, G.Adj w u := by
        by_contra hno; push Not at hno
        have hcase : ∀ a b : V, (x = a ∧ y = b ∨ x = b ∧ y = a) → a ∈ KV K → b ∉ KV K → False := by
          intro a b hab haK hbK
          have ha_cut : ∀ w ∈ KV K, ∀ v, G.Adj w v → v ∈ KV K ∨ w = a := fun w hwK v hwv ↦
            (hKV_adj K w hwK v hwv).elim .inl fun h ↦ h.elim (fun hvL ↦ (hno v hvL w hwK hwv).elim)
              fun ⟨_, hxy⟩ ↦ .inr (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases hxy with rfl | rfl <;> first | rfl | exact (hbK hwK).elim)
          by_cases htriv : ∃ z ∈ KV K, z ≠ a
          · obtain ⟨z, hzK, hza⟩ := htriv
            refine not_sep_of_ncard_le_one h2 (A := KV K) (B := {v : V | v ∈ L}) (T := {a})
              ⟨z, hzK, hza⟩ (hL_diff_ne {a} (by simp)) (by simp) fun u₁ u₂ hu₁ hu₂ p ↦ ?_
            obtain ⟨x₁, x₂, hx₁, hx₂, hadj, hx₁p, _⟩ :=
              exists_boundary_step p hu₁ (fun h ↦ h.1.2 hu₂)
            exact ⟨x₁, hx₁p, (ha_cut x₁ hx₁ x₂ hadj).resolve_left hx₂⟩
          · push Not at htriv
            have hnoD : ∀ d ∈ compVerts G {x, y} D, ¬ G.Adj a d := fun d hdD had ↦ by
              rcases hKV_adj K a haK d had with hdK | hdL | ⟨hdB, _⟩
              · exact hdD.1 (by rw [htriv d hdK]; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
              · exact hno d hdL a haK had
              · exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hdB hdD
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · obtain ⟨d, hdD, hxd⟩ := exists_adj_mem_compVerts_left h2 hcut.1.1 D
              exact hnoD d hdD hxd
            · obtain ⟨d, hdD, hyd⟩ := exists_adj_mem_compVerts_right h2 hcut.1.1 D
              exact hnoD d hdD hyd
        rcases hK_has_xy K with hxK | hyK
        · exact hcase x y (.inl ⟨rfl, rfl⟩) hxK (fun hyK ↦ hK_not_both K ⟨hxK, hyK⟩)
        · exact hcase y x (.inr ⟨rfl, rfl⟩) hyK (fun hxK ↦ hK_not_both K ⟨hxK, hyK⟩)
      obtain ⟨u, huL, hexu⟩ := hex
      refine ⟨u, huL, hexu, fun v hvL ⟨w₂, ⟨hw₂R, hw₂K⟩, hadj₂⟩ ↦ ?_⟩
      obtain ⟨w₁, ⟨hw₁R, hw₁K⟩, hadj₁⟩ := hexu
      exact hrem_le1 K hvL huL ⟨⟨w₂, hw₂R⟩, hw₂K, hadj₂⟩ ⟨⟨w₁, hw₁R⟩, hw₁K, hadj₁⟩
    have hx'_ex : ∃ x' ∈ L, (x ∈ L ∧ x' = x) ∨ (∃ hxR : x ∈ Rem,
        ∀ v ∈ L, (∃ w ∈ KV (Grem.connectedComponentMk ⟨x, hxR⟩), G.Adj w v) → v = x') :=
      if hxL : x ∈ L then ⟨x, hxL, .inl ⟨hxL, rfl⟩⟩ else
        let hxR : x ∈ Rem := ⟨.inr (.inl rfl), hxL⟩
        let ⟨x', hx'L, _, hu⟩ := hK_uniq_nb (Grem.connectedComponentMk ⟨x, hxR⟩)
        ⟨x', hx'L, .inr ⟨hxR, hu⟩⟩
    have hy'_ex : ∃ y' ∈ L, (y ∈ L ∧ y' = y) ∨ (∃ hyR : y ∈ Rem,
        ∀ v ∈ L, (∃ w ∈ KV (Grem.connectedComponentMk ⟨y, hyR⟩), G.Adj w v) → v = y') :=
      if hyL : y ∈ L then ⟨y, hyL, .inl ⟨hyL, rfl⟩⟩ else
        let hyR : y ∈ Rem := ⟨.inr (.inr rfl), hyL⟩
        let ⟨y', hy'L, _, hu⟩ := hK_uniq_nb (Grem.connectedComponentMk ⟨y, hyR⟩)
        ⟨y', hy'L, .inr ⟨hyR, hu⟩⟩
    obtain ⟨x', hx'L, hx'sp⟩ := hx'_ex; obtain ⟨y', hy'L, hy'sp⟩ := hy'_ex
    have hedge_L : ∀ u ∉ L, ∀ v ∈ L, G.Adj u v → v = x' ∨ v = y' := by
      intro u huL v hvL huv
      by_cases huG1 : u ∈ G₁V
      · rcases hK_has_xy (Grem.connectedComponentMk ⟨u, ⟨huG1, huL⟩⟩) with ⟨hxR, hxK⟩ | ⟨hyR, hyK⟩
        · rcases hx'sp with ⟨hxL, _⟩ | ⟨_, hu⟩
          · exact (hxR.2 hxL).elim
          · exact .inl (hu v hvL ⟨u, ⟨⟨huG1, huL⟩, hxK.symm⟩, huv⟩)
        · rcases hy'sp with ⟨hyL, _⟩ | ⟨_, hu⟩
          · exact (hyR.2 hyL).elim
          · exact .inr (hu v hvL ⟨u, ⟨⟨huG1, huL⟩, hyK.symm⟩, huv⟩)
      · rcases mem_compVerts_or_mem_of_adj (mem_compVerts_other_of_isTwoCut hG hcut.1 hBD huG1)
            huv with hvB | rfl | rfl
        · exact (hL_notB v hvL hvB).elim
        · exact .inl (hx'sp.elim (·.2.symm) fun ⟨h, _⟩ ↦ (h.2 hvL).elim)
        · exact .inr (hy'sp.elim (·.2.symm) fun ⟨h, _⟩ ↦ (h.2 hvL).elim)
    obtain ⟨b₀, hb₀B⟩ := compVerts_nonempty G {x, y} B
    have hx'y' : x' ≠ y' := by
      rintro rfl
      refine not_sep_of_ncard_le_one h2 (A := compVerts G {x, y} B) (B := {v : V | v ∈ L})
        (T := {x'}) ⟨b₀, hb₀B, fun h ↦ hL_notB b₀ (Set.mem_singleton_iff.mp h ▸ hx'L) hb₀B⟩
        (hL_diff_ne {x'} (by simp)) (by simp) fun a b ha hb p ↦ ?_
      obtain ⟨x₁, x₂, hx₁, hx₂, hadj, _, hx₂p⟩ :=
        exists_boundary_step (P := fun z ↦ z ∉ L) p (fun h ↦ hL_notB a h ha) (not_not.mpr hb)
      exact ⟨x₂, hx₂p, (hedge_L x₁ hx₁ x₂ (not_not.mp hx₂) hadj).elim id id⟩
    have hL_minus_ne : ({v : V | v ∈ L} \ {x', y'}).Nonempty := by
      have hle2 : ({x', y'} : Set V).ncard ≤ 2 := by rw [Set.ncard_pair hx'y']
      obtain ⟨w, hwL, hwxy⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
        (by omega : ({x', y'} : Set V).ncard < ({v : V | v ∈ L} : Set V).ncard) (Set.toFinite _)
      exact ⟨w, hwL, hwxy⟩
    have hno_walk : ∀ z ∈ L, ∀ p : G.Walk b₀ z,
        (∀ w ∈ p.support, w ∉ ({x', y'} : Set V)) → False := by
      intro z hzL p hp
      obtain ⟨x₁, x₂, hx₁, hx₂, hadj, _, hx₂p⟩ :=
        exists_boundary_step (P := fun w ↦ w ∉ L) p (fun h ↦ hL_notB b₀ h hb₀B) (not_not.mpr hzL)
      exact hp x₂ hx₂p (hedge_L x₁ hx₁ x₂ (not_not.mp hx₂) hadj)
    have hcut' : IsTwoCut G x' y' := by
      refine ⟨hx'y', fun hconn ↦ ?_⟩
      obtain ⟨w, hwL, hwc⟩ := hL_minus_ne
      obtain ⟨p⟩ := hconn.preconnected
        ⟨b₀, fun h ↦ hL_notB b₀ (h.elim (· ▸ hx'L) (· ▸ hy'L)) hb₀B⟩ ⟨w, hwc⟩
      exact hno_walk w hwL (p.map (Embedding.induce ({x', y'}ᶜ : Set V)).toHom)
        fun u hu ↦ mem_of_mem_support_map_induce p hu
    have hne_pair : ¬ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
      obtain ⟨r₀, hr₀R⟩ := hrem_ne
      have hnb : ¬ (x ∈ L ∧ y ∈ L) := fun ⟨hxL, hyL⟩ ↦
        (hK_has_xy (Grem.connectedComponentMk ⟨r₀, hr₀R⟩)).elim (·.1.2 hxL) (·.1.2 hyL)
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hnb ⟨hx'L, hy'L⟩, hnb ⟨hy'L, hx'L⟩]
    have hdisjB : Disjoint (compVerts G {x, y} B) ({x', y'} : Set V) :=
      Set.disjoint_right.mpr fun v hv hB ↦ hL_notB v (hv.elim (· ▸ hx'L) (· ▸ hy'L)) hB
    obtain ⟨B', hBsubB'⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
      (connected_induce_compVerts G {x, y} B).preconnected hdisjB
    have hB'_notL : ∀ z ∈ compVerts G {x', y'} B', z ∉ L := fun z hz hzL ↦ by
      obtain ⟨p⟩ :=
        (connected_induce_compVerts G {x', y'} B').preconnected ⟨b₀, hBsubB' hb₀B⟩ ⟨z, hz⟩
      exact hno_walk z hzL (p.map (Embedding.induce (compVerts G {x', y'} B')).toHom)
        fun u hu ↦ (mem_of_mem_support_map_induce p hu).1
    obtain ⟨w₀, hw₀L, hw₀c⟩ := hL_minus_ne
    let D' := (G.induce ({x', y'}ᶜ : Set V)).connectedComponentMk ⟨w₀, hw₀c⟩
    have hD'B' : D' ≠ B' := fun h ↦ hB'_notL w₀ ⟨hw₀c, h⟩ hw₀L
    have ⟨_, _, hno_odd⟩ := trivial_other_comp_and_not_adj_of_isTwoCut_subset_G1 hG B₀ hcut B D hBD
      hB₀sub hmax (hLG1 x' hx'L) (hLG1 y' hy'L) hcut' hne_pair B' hBsubB'
    refine (hno_odd D' hD'B').2 ⟨v₀, c₀, hc₀, hc₀odd, fun u hu ↦ ?_⟩
    by_cases hux' : u = x'; · exact .inr (.inl hux')
    by_cases huy' : u = y'; · exact .inr (.inr huy')
    have huc : u ∉ ({x', y'} : Set V) := by simp [hux', huy']
    exact .inl ⟨huc, (comp_eq_or_eq_of_isTwoCut hG hcut' hD'B'.symm
      ((G.induce ({x', y'}ᶜ : Set V)).connectedComponentMk ⟨u, huc⟩)).resolve_left
        fun h ↦ hB'_notL u ⟨huc, h⟩ ((hLmem u).mpr hu)⟩
  -- Step 3: G₁V = L, every vertex in D = L \ {x, y} has degree 2, hence |L| = 3 → T₁(x, y).
  have hG1_eq_L : ∀ v, v ∈ G₁V ↔ v ∈ L := fun v ↦
    ⟨fun hv ↦ by by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hrem_empty v ⟨hv, h⟩, hLG1 v⟩
  have hxL : x ∈ L := (hG1_eq_L x).mp (.inr (.inl rfl))
  have hyL : y ∈ L := (hG1_eq_L y).mp (.inr (.inr rfl))
  have hD_eq : compVerts G {x, y} D = {v : V | v ∈ L} \ {x, y} := by
    ext v; exact ⟨fun hv ↦ ⟨(hG1_eq_L v).mp (.inl hv), hv.1⟩,
      fun ⟨hvL, hvxy⟩ ↦ ((hG1_eq_L v).mpr hvL).resolve_right hvxy⟩
  have hdeg2 : ∀ (k : ℕ) (hk : k < L.length), L[k]'hk ≠ x → L[k]'hk ≠ y →
      G.degree (L[k]'hk) = 2 := fun k hk hnx hny ↦
    degree_eq_two_of_no_chord_in_cycle hL hk fun v hadj ↦
      no_chord_of_no_even_cycle hnoEven hL hLG1 (List.getElem_mem hk)
        ((hG1_eq_L v).mp (mem_compVerts_or_mem_of_adj
          (hD_eq ▸ ⟨List.getElem_mem hk, by simp [hnx, hny]⟩) hadj)) hadj
  have hLlen3 : L.length = 3 := by
    by_contra hne3
    have hge5 : 5 ≤ L.length := by have := hL.1; rw [Nat.odd_iff] at hLodd; omega
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hxL
    obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hyL
    have hsum := cyclicDist_add_symm hix hiy (fun h ↦ hcut.1.1 (by subst h; rfl))
    have hconsec : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        3 ≤ (b + L.length - a) % L.length →
        (∀ m (hm : m < L.length), (L[m]'hm = L[ix]'hix ∨ L[m]'hm = L[iy]'hiy) → m = a ∨ m = b) →
        False := fun {a b} ha hb h3 hmem_ab ↦ by
      let k₁ := (a + 1) % L.length; let k₂ := (a + 2) % L.length
      have hk₁ := Nat.mod_lt (a + 1) hL.pos_length; have hk₂ := Nat.mod_lt (a + 2) hL.pos_length
      have hcd : ∀ m < L.length, ((a + m) % L.length + L.length - a) % L.length = m := fun m hm ↦ by
        by_cases hlt : a + m < L.length
        · rw [Nat.mod_eq_of_lt hlt, show a + m + L.length - a = m + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hmod : (a + m) % L.length = a + m - L.length := calc
            (a + m) % L.length = (a + m - L.length + L.length) % L.length := by congr 1; omega
            _ = a + m - L.length := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show a + m - L.length + L.length - a = m by omega, Nat.mod_eq_of_lt hm]
      have hd₁ : (k₁ + L.length - a) % L.length = 1 := hcd 1 (by omega)
      have hd₂ : (k₂ + L.length - a) % L.length = 2 := hcd 2 (by omega)
      have h1ne : k₁ ≠ a ∧ k₁ ≠ b := ⟨fun h ↦ by rw [h, cyclicDist_self] at hd₁; omega,
        fun h ↦ by rw [h] at hd₁; omega⟩
      have h2ne : k₂ ≠ a ∧ k₂ ≠ b := ⟨fun h ↦ by rw [h, cyclicDist_self] at hd₂; omega,
        fun h ↦ by rw [h] at hd₂; omega⟩
      have hadj : G.Adj (L[k₁]'hk₁) (L[k₂]'hk₂) := by
        have hmod : (k₁ + 1) % L.length = k₂ := by
          dsimp only [k₁, k₂]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [hmod] using hL.2.2 k₁ hk₁
      exact not_adj_of_degree_two hG
        (hdeg2 k₁ hk₁ (fun h ↦ (hmem_ab k₁ hk₁ (.inl h)).elim h1ne.1 h1ne.2)
          (fun h ↦ (hmem_ab k₁ hk₁ (.inr h)).elim h1ne.1 h1ne.2))
        (hdeg2 k₂ hk₂ (fun h ↦ (hmem_ab k₂ hk₂ (.inl h)).elim h2ne.1 h2ne.2)
          (fun h ↦ (hmem_ab k₂ hk₂ (.inr h)).elim h2ne.1 h2ne.2)) hadj
    by_cases h1 : 3 ≤ (iy + L.length - ix) % L.length
    · exact hconsec hix hiy h1 fun m hm h ↦ h.imp (hL.getElem_inj hm hix) (hL.getElem_inj hm hiy)
    · exact hconsec hiy hix (by omega) fun m hm h ↦
        (h.imp (hL.getElem_inj hm hix) (hL.getElem_inj hm hiy)).symm
  match L, hLlen3, hL, hxL, hyL, hD_eq with
  | [a, b, c], _, hL3, hx3, hy3, hD3 =>
    have hnd := nodup_three_iff.mp hL3.2.1
    have hab : G.Adj a b := hL3.2.2 0 (by simp)
    have hbc : G.Adj b c := hL3.2.2 1 (by simp)
    have hca : G.Adj c a := by simpa using hL3.2.2 2 (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3 hy3
    have hmk : ∀ w : V, [x, y, w].Nodup → (∀ z, z ∈ ([a, b, c] : List V) ↔ z = x ∨ z = y ∨ z = w) →
        G.Adj x y → G.Adj x w → G.Adj y w → IsT1Construction G x y (compVerts G {x, y} D) := by
      intro w hnod hiff hxy hxw hyw
      refine ⟨w, hnod, ?_, hxy, hxw, hyw⟩
      rw [hD3]; ext z
      obtain ⟨⟨_, hxw_ne⟩, hyw_ne⟩ := nodup_three_iff.mp hnod
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hiff]
      exact ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩
                exacts [(hnot (.inl rfl)).elim, (hnot (.inr rfl)).elim, rfl],
        by rintro rfl; exact ⟨.inr (.inr rfl), fun h ↦ h.elim hxw_ne.symm hyw_ne.symm⟩⟩
    rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
    · exact (hcut.1.1 rfl).elim
    · exact hmk c (nodup_three_iff.mpr hnd) (by simp) hab hca.symm hbc
    · exact hmk b (nodup_three_iff.mpr ⟨⟨hnd.1.2, hnd.1.1⟩, hnd.2.symm⟩) (by simp; tauto)
        hca.symm hab hbc.symm
    · exact hmk c (nodup_three_iff.mpr ⟨⟨hnd.1.1.symm, hnd.2⟩, hnd.1.2⟩) (by simp; tauto)
        hab.symm hbc hca.symm
    · exact (hcut.1.1 rfl).elim
    · exact hmk a (nodup_three_iff.mpr ⟨⟨hnd.2, hnd.1.1.symm⟩, hnd.1.2.symm⟩) (by simp; tauto)
        hbc hab.symm hca
    · exact hmk b (nodup_three_iff.mpr ⟨⟨hnd.1.2.symm, hnd.2.symm⟩, hnd.1.1⟩) (by simp; tauto)
        hca hbc.symm hab
    · exact hmk a (nodup_three_iff.mpr ⟨⟨hnd.2.symm, hnd.1.2.symm⟩, hnd.1.1.symm⟩) (by simp; tauto)
        hbc.symm hca hab.symm
    · exact (hcut.1.1 rfl).elim

end NoEvenCycle

end Papers.arxiv_2312_09999
