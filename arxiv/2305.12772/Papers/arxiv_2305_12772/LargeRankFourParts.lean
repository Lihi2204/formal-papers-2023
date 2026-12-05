module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12772.LargeRankConnected

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Four-Part Decomposition of a Disconnected Counterexample (`r ≥ 3`)

Fourth stage of the Section 2.2 counterexample analysis for `arXiv:2305.12772`
(`arXiv:2305.12772v1`), proved under standard Lean axioms:

1. **Unique-part neighbourhoods (`exists_unique_part_neighborSet_of_four_parts`,
   `union_neighborSet_two_subset_parts`)**: when `G 1` runs only between `(P 0, P 1)` and
   `(P 2, P 3)`, every vertex sends `G 1`- and `G 2`-edges to a unique part `P i`, and the
   `G 2`-neighbourhoods of `P 0` and `P 1` map into distinct paired parts.
2. **One-cut closure and connected four-part decomposition (`isOneCut_four_part_closure`,
   `exists_four_part_structure`)**: shows that `P 0 ∪ P 1 ∪ W₁ ∪ W₂` forms a $1$-cut of `G`,
   forcing all four induced bipartite graphs `(G 1)[P 0 ∪ P 1]`, `(G 1)[P 2 ∪ P 3]`,
   `(G 2)[P 0 ∪ P i]`, and `(G 2)[P 1 ∪ P j]` to be connected for `{i, j} = {2, 3}`.

## Main declarations

* `Papers.arxiv_2305_12772.exists_unique_part_neighborSet_of_four_parts`
* `Papers.arxiv_2305_12772.union_neighborSet_two_subset_parts`
* `Papers.arxiv_2305_12772.isOneCut_four_part_closure`
* `Papers.arxiv_2305_12772.exists_four_part_structure`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.2, lines 766–813):
  - Lemma :
    `exists_unique_part_neighborSet_of_four_parts`
    (Claim ),
    `union_neighborSet_two_subset_parts` (Claim ),
    `isOneCut_four_part_closure` ($X \sqcup Y$ is a $1$-cut), and
    `exists_four_part_structure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### Four-Part Decomposition of a Disconnected Counterexample -/

section FourPartStructure

private def liftWalkToComponent {V : Type u} {H : SimpleGraph V} (C : H.ConnectedComponent) :
    ∀ {u v : V} (_ : H.Walk u v) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
      (H.induce C.supp).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons huv p', hu, hv =>
      have hw := (C.mem_supp_congr_adj huv).mp hu
      .cons (show (H.induce C.supp).Adj ⟨_, hu⟩ ⟨_, hw⟩ from huv)
        (liftWalkToComponent C p' hw hv)

private lemma induce_connected_of_connectedComponent {V : Type u} {H : SimpleGraph V}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  exact ⟨fun x y ↦ let ⟨p⟩ := ConnectedComponent.exact (x.2.trans y.2.symm)
    ⟨liftWalkToComponent C p x.2 y.2⟩⟩

private lemma rel_of_even_walk_bipartite_induce {V : Type u} {H : SimpleGraph V} {U₀ U₁ : Set V}
    (hdisj : Disjoint U₀ U₁) (h01 : ∀ x ∈ U₀, ∀ z ∈ U₀ ∪ U₁, H.Adj x z → z ∈ U₁)
    (h10 : ∀ y ∈ U₁, ∀ z ∈ U₀ ∪ U₁, H.Adj y z → z ∈ U₀) (R : V → V → Prop)
    (hrefl : ∀ x ∈ U₀, R x x)
    (htrans : ∀ {x y z}, x ∈ U₀ → y ∈ U₀ → z ∈ U₀ → R x y → R y z → R x z)
    (hstep : ∀ {x y}, x ∈ U₀ → y ∈ U₀ → (∃ w, H.Adj x w ∧ H.Adj y w) → R x y) :
    ∀ (k : ℕ) {a b : ↥(U₀ ∪ U₁)} (p : (H.induce (U₀ ∪ U₁)).Walk a b),
      p.length = 2 * k → a.1 ∈ U₀ → b.1 ∈ U₀ → R a.1 b.1
  | 0, a, _, .nil, _, ha0, _ => hrefl a.1 ha0
  | 0, _, _, .cons _ _, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, .nil, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, .cons _ .nil, hlen, _, _ => by
      simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
  | k + 1, a, b, .cons (v := mid) ham (.cons (v := c) hmc p₂), hlen, ha0, hb0 => by
      have hlen₂ : p₂.length = 2 * k := by simp only [Walk.length_cons] at hlen; omega
      have hc0 : c.1 ∈ U₀ := h10 mid.1 (h01 a.1 ha0 mid.1 mid.2 ham) c.1 c.2 hmc
      exact htrans ha0 hc0 hb0 (hstep ha0 hc0 ⟨mid.1, ham, hmc.symm⟩)
        (rel_of_even_walk_bipartite_induce hdisj h01 h10 R hrefl htrans hstep k p₂ hlen₂ hc0 hb0)

private lemma rel_of_connected_bipartite_induce {V : Type u} {H : SimpleGraph V} {U₀ U₁ : Set V}
    (hdisj : Disjoint U₀ U₁) (h01 : ∀ x ∈ U₀, ∀ z ∈ U₀ ∪ U₁, H.Adj x z → z ∈ U₁)
    (h10 : ∀ y ∈ U₁, ∀ z ∈ U₀ ∪ U₁, H.Adj y z → z ∈ U₀)
    (hconn : (H.induce (U₀ ∪ U₁)).Connected) (R : V → V → Prop) (hrefl : ∀ x ∈ U₀, R x x)
    (htrans : ∀ {x y z}, x ∈ U₀ → y ∈ U₀ → z ∈ U₀ → R x y → R y z → R x z)
    (hstep : ∀ {x y}, x ∈ U₀ → y ∈ U₀ → (∃ w, H.Adj x w ∧ H.Adj y w) → R x y)
    {x y : V} (hx : x ∈ U₀) (hy : y ∈ U₀) : R x y := by
  have hbip_ind : (H.induce (U₀ ∪ U₁)).IsBipartiteWith
      {z : ↥(U₀ ∪ U₁) | z.1 ∈ U₀} {z : ↥(U₀ ∪ U₁) | z.1 ∈ U₁} :=
    ⟨Set.disjoint_left.mpr fun z hz0 hz1 ↦ Set.disjoint_left.mp hdisj hz0 hz1, fun a b hab ↦
      a.2.elim (fun ha0 ↦ Or.inl ⟨ha0, h01 a.1 ha0 b.1 b.2 hab⟩)
        (fun ha1 ↦ Or.inr ⟨ha1, h10 a.1 ha1 b.1 b.2 hab⟩)⟩
  obtain ⟨p⟩ := hconn ⟨x, Or.inl hx⟩ ⟨y, Or.inl hy⟩
  obtain ⟨k, hk⟩ := even_length_of_isBipartiteWith_same hbip_ind p (Or.inl ⟨hx, hy⟩)
  exact rel_of_even_walk_bipartite_induce hdisj h01 h10 R hrefl htrans hstep k p (by omega) hx hy

/-- Involutive pairing of the four parts `0 ↔ 1` and `2 ↔ 3`. -/
def partner01 (a : Fin 4) : Fin 4 :=
  match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

/-- Unapplied definitional equation for `partner01`. -/
lemma partner01_def :
    partner01 = fun a : Fin 4 ↦ match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 := by
  rfl

/-- Value of `partner01` at `0`. -/
@[simp, grind =]
lemma partner01_zero : partner01 0 = 1 := by rfl

/-- Value of `partner01` at `1`. -/
@[simp, grind =]
lemma partner01_one : partner01 1 = 0 := by rfl

/-- Value of `partner01` at `2`. -/
@[simp, grind =]
lemma partner01_two : partner01 2 = 3 := by rfl

/-- Value of `partner01` at `3`. -/
@[simp, grind =]
lemma partner01_three : partner01 3 = 2 := by rfl

/-- `partner01` is an involution on `Fin 4`. -/
lemma partner01_involutive (a : Fin 4) : partner01 (partner01 a) = a := by
  fin_cases a <;> rfl

private lemma eq_of_mem_four_parts {V : Type u} {P : Fin 4 → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) {a b : Fin 4} {x : V}
    (hxa : x ∈ P a) (hxb : x ∈ P b) : a = b := by
  by_contra hab; exact Set.disjoint_left.mp (hdisj hab) hxa hxb

/-- If `H` has all edges between `(P 0, P 1)` and `(P 2, P 3)`, then any `H`-neighbour of a
vertex in `P a` lies in `P (partner01 a)`. -/
lemma mem_partner01_of_adj {V : Type u} {P : Fin 4 → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) {H : SimpleGraph V}
    (hH : H ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3))
    {a : Fin 4} {x z : V} (hxa : x ∈ P a) (hxz : H.Adj x z) : z ∈ P (partner01 a) := by
  have hne : ∀ {b : Fin 4}, b ≠ a → x ∉ P b := fun hb hxb ↦
    Set.disjoint_left.mp (hdisj hb.symm) hxa hxb
  fin_cases a <;>
    rcases hH hxz with ⟨_, ⟨hx0, hz1⟩ | ⟨hx1, hz0⟩⟩ | ⟨_, ⟨hx2, hz3⟩ | ⟨hx3, hz2⟩⟩
  all_goals first | exact hz1 | exact hz0 | exact hz3 | exact hz2 |
    exact (hne (by decide) hx0).elim | exact (hne (by decide) hx1).elim |
    exact (hne (by decide) hx2).elim | exact (hne (by decide) hx3).elim

/-- Claim `\ref{claim: vertices send 2,3 edges to at most one Vi}`: for any partition `P` of `V`
into four pairwise disjoint sets such that `G 1 ≤ between (P 0) (P 1) ⊔ between (P 2) (P 3)`,
every vertex `v : V` sends edges in `G c` (`c = 1` or `c = 2`) to a unique part `P i` (with
`(G c).neighborSet v ⊆ P i`). -/
theorem exists_unique_part_neighborSet_of_four_parts {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {P : Fin 4 → Set V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ⋃ i : Fin 4, P i = Set.univ)
    (hG1 : G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3))
    {c : Fin 3} (hc : c = 1 ∨ c = 2) (v : V) :
    ∃! i : Fin 4, ((G c).neighborSet v ∩ P i).Nonempty ∧ (G c).neighborSet v ⊆ P i := by
  classical
  have hmem_ex : ∀ x : V, ∃ i : Fin 4, x ∈ P i := fun x ↦
    Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hcov x)
  have h1_sub : ∀ w : V, ∃ i : Fin 4, (G 1).neighborSet w ⊆ P i := fun w ↦
    let ⟨a, hwa⟩ := hmem_ex w
    ⟨partner01 a, fun _ hzw ↦ mem_partner01_of_adj hdisj hG1 hwa hzw⟩
  have hc_sub : ∃ i : Fin 4, ((G c).neighborSet v ∩ P i).Nonempty ∧ (G c).neighborSet v ⊆ P i := by
    rcases hc with rfl | rfl
    · obtain ⟨i, hsub⟩ := h1_sub v; obtain ⟨u, huv⟩ := exists_adj_of_pos h2_pos v
      exact ⟨i, ⟨u, huv, hsub huv⟩, hsub⟩
    · obtain ⟨u, huv⟩ := exists_adj_of_pos h3_pos v; obtain ⟨i, hui⟩ := hmem_ex u
      refine ⟨i, ⟨u, huv, hui⟩, fun u' hu'v ↦ ?_⟩
      obtain ⟨j, hu'j⟩ := hmem_ex u'
      obtain ⟨w, hwu, hwu'⟩ := exists_adj_of_inter
        (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (nonempty_inter_nb huv.symm hu'v.symm)).2.1
      obtain ⟨k, hwk_sub⟩ := h1_sub w
      exact (eq_of_mem_four_parts hdisj hui (hwk_sub hwu.symm)).trans
        (eq_of_mem_four_parts hdisj hu'j (hwk_sub hwu'.symm)).symm ▸ hu'j
  obtain ⟨i, hne_i, hsub_i⟩ := hc_sub
  exact ⟨i, ⟨hne_i, hsub_i⟩,
    fun j ⟨⟨x, hxv, hxj⟩, _⟩ ↦ eq_of_mem_four_parts hdisj hxj (hsub_i hxv)⟩

/-- Claim `\ref{claim: w1 in Vi}`: if `P 0` is non-empty and `(G 1).induce (P 0 ∪ P 1)` is
connected, then `W₁ = ⋃ v ∈ P 0, (G 2).neighborSet v` and `W₂ = ⋃ v ∈ P 1, (G 2).neighborSet v`
lie in distinct parts `P i` and `P j` with `{i, j} = {0, 1}` or `{i, j} = {2, 3}`. -/
theorem union_neighborSet_two_subset_parts {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {P : Fin 4 → Set V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ⋃ i : Fin 4, P i = Set.univ)
    (hG1 : G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3))
    (hne0 : (P 0).Nonempty) (hconn01 : ((G 1).induce (P 0 ∪ P 1)).Connected) :
    ∃ i j : Fin 4,
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧
      (⋃ v ∈ P 0, (G 2).neighborSet v) ⊆ P i ∧ (⋃ v ∈ P 1, (G 2).neighborSet v) ⊆ P j := by
  classical
  have huniq2 := fun v ↦ exists_unique_part_neighborSet_of_four_parts G hG hr h1 h2_pos h3_pos
    h23 hdisj hcov hG1 (Or.inr rfl) v
  let idx : V → Fin 4 := fun v ↦ Classical.choose (huniq2 v).exists
  have hidx : ∀ v, ((G 2).neighborSet v ∩ P (idx v)).Nonempty ∧
      (G 2).neighborSet v ⊆ P (idx v) :=
    fun v ↦ Classical.choose_spec (huniq2 v).exists
  have hstep_idx : ∀ {x y : V}, (∃ w, (G 1).Adj x w ∧ (G 1).Adj y w) → idx x = idx y := by
    rintro x y ⟨w, hxw, hyw⟩
    obtain ⟨z, hzx, hzy⟩ := exists_adj_of_inter
      (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonempty_inter_nb hxw hyw)).2.1
    exact eq_of_mem_four_parts hdisj ((hidx x).2 hzx) ((hidx y).2 hzy)
  obtain ⟨v₁, hv₁_0⟩ := hne0; obtain ⟨v₂, hv₁v₂_1⟩ := exists_adj_of_pos h2_pos v₁
  have hv₂_1 : v₂ ∈ P 1 := mem_partner01_of_adj hdisj hG1 (a := 0) hv₁_0 hv₁v₂_1
  let i := idx v₁; let j := idx v₂
  have hconst0 : ∀ x ∈ P 0, idx x = i := fun x hx0 ↦
    rel_of_connected_bipartite_induce (hdisj (by decide))
      (fun a ha0 _ _ hadj ↦ mem_partner01_of_adj hdisj hG1 (a := 0) ha0 hadj)
      (fun a ha1 _ _ hadj ↦ mem_partner01_of_adj hdisj hG1 (a := 1) ha1 hadj)
      hconn01 (fun a b ↦ idx a = idx b) (fun _ _ ↦ rfl) (fun _ _ _ h12 h23 ↦ h12.trans h23)
      (fun _ _ hex ↦ hstep_idx hex) hx0 hv₁_0
  have hconst1 : ∀ y ∈ P 1, idx y = j := fun y hy1 ↦
    rel_of_connected_bipartite_induce (hdisj (by decide))
      (fun a ha1 _ _ hadj ↦ mem_partner01_of_adj hdisj hG1 (a := 1) ha1 hadj)
      (fun a ha0 _ _ hadj ↦ mem_partner01_of_adj hdisj hG1 (a := 0) ha0 hadj)
      (Set.union_comm (P 0) (P 1) ▸ hconn01) (fun a b ↦ idx a = idx b) (fun _ _ ↦ rfl)
      (fun _ _ _ h12 h23 ↦ h12.trans h23) (fun _ _ hex ↦ hstep_idx hex) hy1 hv₂_1
  obtain ⟨w₂, hw₂_nb, hw₂_Pj⟩ := (hidx v₂).1
  obtain ⟨w₁, hw₁_v₁, hw₁_w₂⟩ := exists_adj_of_inter
    (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (nonempty_inter_nb hv₁v₂_1 hw₂_nb.symm)).2.1
  have hw₁_Pi : w₁ ∈ P i := (hidx v₁).2 hw₁_v₁
  refine ⟨i, j, ?_, Set.iUnion₂_subset fun v hv0 ↦ hconst0 v hv0 ▸ (hidx v).2,
    Set.iUnion₂_subset fun v hv1 ↦ hconst1 v hv1 ▸ (hidx v).2⟩
  rcases hG1 hw₁_w₂.symm with ⟨_, ⟨h0, h1'⟩ | ⟨h1', h0⟩⟩ | ⟨_, ⟨h2, h3⟩ | ⟨h3, h2⟩⟩
  · exact Or.inl ⟨eq_of_mem_four_parts hdisj hw₁_Pi h0, eq_of_mem_four_parts hdisj hw₂_Pj h1'⟩
  · exact Or.inr (Or.inl ⟨eq_of_mem_four_parts hdisj hw₁_Pi h1',
      eq_of_mem_four_parts hdisj hw₂_Pj h0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eq_of_mem_four_parts hdisj hw₁_Pi h2,
      eq_of_mem_four_parts hdisj hw₂_Pj h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eq_of_mem_four_parts hdisj hw₁_Pi h3,
      eq_of_mem_four_parts hdisj hw₂_Pj h2⟩))

/-- Third claim of Lemma `\ref{lemma: Four parts}`: setting
`W₁ = ⋃ v ∈ P 0, (G 2).neighborSet v`, `W₂ = ⋃ v ∈ P 1, (G 2).neighborSet v`, and
`X = P 0 ∪ P 1 ∪ W₁ ∪ W₂`, the partition `X ⊔ Xᶜ` is a $1$-cut of `G`. -/
theorem isOneCut_four_part_closure {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {P : Fin 4 → Set V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ⋃ i : Fin 4, P i = Set.univ)
    (hG1 : G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3)) :
    let W₁ := ⋃ v ∈ P 0, (G 2).neighborSet v
    let W₂ := ⋃ v ∈ P 1, (G 2).neighborSet v
    let X := P 0 ∪ P 1 ∪ W₁ ∪ W₂
    G.IsOneCut X Xᶜ := by
  classical
  intro W₁ W₂ X; rw [ColouringTemplate.isOneCut_iff]
  have hcross1 : ∀ {a : Fin 4}, ∀ v₁ ∈ P a, ∀ x y : V,
      (G 2).Adj v₁ x → (G 1).Adj x y → ∃ v₂ ∈ P (partner01 a), (G 2).Adj v₂ y := by
    intro a v₁ hv₁ x y hv₁x hxy1
    obtain ⟨v₂, hv₁v₂_1, hyv₂_2⟩ := exists_adj_of_inter
      (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
        (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (nonempty_inter_nb hv₁x hxy1.symm)).2.1
    exact ⟨v₂, mem_partner01_of_adj hdisj hG1 hv₁ hv₁v₂_1, hyv₂_2.symm⟩
  refine ⟨isCompl_compl, fun x hx y hy hxy1 ↦ hy ?_, fun x hx y hy hxy2 ↦ hy ?_⟩
  · rcases hx with (((hx0 | hx1) | hxW1) | hxW2)
    · exact Or.inl (Or.inl (Or.inr (mem_partner01_of_adj hdisj hG1 (a := 0) hx0 hxy1)))
    · exact Or.inl (Or.inl (Or.inl (mem_partner01_of_adj hdisj hG1 (a := 1) hx1 hxy1)))
    · obtain ⟨v₁, hv₁0, hv₁x2⟩ := Set.mem_iUnion₂.mp hxW1
      obtain ⟨v₂, hv₂1, hv₂y2⟩ := hcross1 (a := 0) v₁ hv₁0 x y hv₁x2 hxy1
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨v₂, hv₂1, hv₂y2⟩)
    · obtain ⟨v₂, hv₂1, hv₂x2⟩ := Set.mem_iUnion₂.mp hxW2
      obtain ⟨v₁, hv₁0, hv₁y2⟩ := hcross1 (a := 1) v₂ hv₂1 x y hv₂x2 hxy1
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v₁, hv₁0, hv₁y2⟩))
  · have huniq2 := fun v ↦ exists_unique_part_neighborSet_of_four_parts G hG hr h1 h2_pos h3_pos
      h23 hdisj hcov hG1 (Or.inr rfl) v
    rcases hx with (((hx0 | hx1) | hxW1) | hxW2)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx0, hxy2⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx1, hxy2⟩)
    · obtain ⟨v₁, hv₁0, hv₁x2⟩ := Set.mem_iUnion₂.mp hxW1
      obtain ⟨k, ⟨_, hk_sub⟩, _⟩ := huniq2 x
      exact Or.inl (Or.inl (Or.inl
        ((eq_of_mem_four_parts hdisj (hk_sub hv₁x2.symm) hv₁0) ▸ hk_sub hxy2)))
    · obtain ⟨v₂, hv₂1, hv₂x2⟩ := Set.mem_iUnion₂.mp hxW2
      obtain ⟨k, ⟨_, hk_sub⟩, _⟩ := huniq2 x
      exact Or.inl (Or.inl (Or.inr
        ((eq_of_mem_four_parts hdisj (hk_sub hv₂x2.symm) hv₂1) ▸ hk_sub hxy2)))

private lemma connected_other_of_bipartite_connected {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree) (h2_pos : 0 < (G 1).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {c d : Fin 3} (hcd : c = 1 ∧ d = 2 ∨ c = 2 ∧ d = 1) {U₀ U₁ W : Set V}
    (hdisj01 : Disjoint U₀ U₁) (h01 : ∀ x ∈ U₀, ∀ z ∈ U₀ ∪ U₁, (G c).Adj x z → z ∈ U₁)
    (h10 : ∀ y ∈ U₁, ∀ z ∈ U₀ ∪ U₁, (G c).Adj y z → z ∈ U₀)
    (hconn : ((G c).induce (U₀ ∪ U₁)).Connected)
    (hd_U0 : ∀ x ∈ U₀, (G d).neighborSet x ⊆ W) (hd_W : ∀ w ∈ W, (G d).neighborSet w ⊆ U₀)
    (hneU0 : U₀.Nonempty) : ((G d).induce (U₀ ∪ W)).Connected := by
  classical
  have : Nonempty ↥(U₀ ∪ W) := (hneU0.mono Set.subset_union_left).to_subtype
  have hd_pos : ∀ v : V, ∃ z : V, (G d).Adj v z := fun v ↦ by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact exists_adj_of_pos h3_pos v
    · exact exists_adj_of_pos h2_pos v
  have hreach_U0 : ∀ x (hx : x ∈ U₀) y (hy : y ∈ U₀),
      ((G d).induce (U₀ ∪ W)).Reachable ⟨x, Or.inl hx⟩ ⟨y, Or.inl hy⟩ := fun x hx y hy ↦ by
    refine (rel_of_connected_bipartite_induce hdisj01 h01 h10 hconn
      (fun a b ↦ ∃ (ha : a ∈ U₀) (hb : b ∈ U₀),
        ((G d).induce (U₀ ∪ W)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩)
      (fun a ha ↦ ⟨ha, ha, Reachable.rfl⟩)
      (fun _ _ _ ⟨ha, _, hab⟩ ⟨_, he, hbe⟩ ↦ ⟨ha, he, hab.trans hbe⟩)
      (fun {a b} ha hb ⟨m, ham, hbm⟩ ↦ ?_) hx hy).2.2
    obtain ⟨w, haw, hbw⟩ := exists_adj_of_inter
      (card_inter_neighborFinset_gt_of_nonempty G hG hr h1 h2_pos h3_pos h23
        hcd hcd (nonempty_inter_nb ham hbm)).2.1
    have hwW : w ∈ W := hd_U0 a ha haw
    exact ⟨ha, hb, (show ((G d).induce (U₀ ∪ W)).Adj ⟨a, Or.inl ha⟩ ⟨w, Or.inr hwW⟩ from
      haw).reachable.trans (show ((G d).induce (U₀ ∪ W)).Adj ⟨w, Or.inr hwW⟩ ⟨b, Or.inl hb⟩ from
      hbw.symm).reachable⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto_U0 : ∀ z : ↥(U₀ ∪ W), ∃ x : V, ∃ hx : x ∈ U₀,
      ((G d).induce (U₀ ∪ W)).Reachable z ⟨x, Or.inl hx⟩ := fun z ↦
    z.2.elim (fun hz0 ↦ ⟨z.1, hz0, Reachable.rfl⟩) fun hzW ↦
      let ⟨x, hzx⟩ := hd_pos z.1; let hx0 := hd_W z.1 hzW hzx
      ⟨x, hx0, (show ((G d).induce (U₀ ∪ W)).Adj z ⟨x, Or.inl hx0⟩ from hzx).reachable⟩
  obtain ⟨x, hx0, hux⟩ := hto_U0 u; obtain ⟨y, hy0, hvy⟩ := hto_U0 v
  exact (hux.trans (hreach_U0 x hx0 y hy0)).trans hvy.symm

/-- Lemma `\ref{lemma: Four parts}`: when `(G 1)` is bipartite on `A ⊔ B` (`IsCompl A B`) and
disconnected in a minimal counterexample with `3 ≤ r`, `V` decomposes into four pairwise disjoint
non-empty parts `P : Fin 4 → Set V` with `P 0 ∪ P 3 = A`, `P 1 ∪ P 2 = B`,
`G 1 ≤ between (P 0) (P 1) ⊔ between (P 2) (P 3)`, and some `{i, j} = {2, 3}` such that
`G 2 ≤ between (P 0) (P i) ⊔ between (P 1) (P j)` and all four induced bipartite subgraphs
`(G 1)[P 0 ∪ P 1]`, `(G 1)[P 2 ∪ P 3]`, `(G 2)[P 0 ∪ P i]`, and `(G 2)[P 1 ∪ P j]` are
connected. -/
theorem exists_four_part_structure {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hcompl : IsCompl A B) (hbip : (G 1).IsBipartiteWith A B)
    (hnot_conn : ¬ (G 1).Connected) :
    ∃ (P : Fin 4 → Set V) (i j : Fin 4),
      Pairwise (fun a b ↦ Disjoint (P a) (P b)) ∧
      (⋃ a : Fin 4, P a) = Set.univ ∧ (∀ a : Fin 4, (P a).Nonempty) ∧
      P 0 ∪ P 3 = A ∧ P 1 ∪ P 2 = B ∧
      G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔ (⊤ : SimpleGraph V).between (P 2) (P 3) ∧
      ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧
      G 2 ≤ (⊤ : SimpleGraph V).between (P 0) (P i) ⊔ (⊤ : SimpleGraph V).between (P 1) (P j) ∧
      ((G 1).induce (P 0 ∪ P 1)).Connected ∧ ((G 1).induce (P 2 ∪ P 3)).Connected ∧
      ((G 2).induce (P 0 ∪ P i)).Connected ∧ ((G 2).induce (P 1 ∪ P j)).Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos))
  let C₀ : (G 1).ConnectedComponent := (G 1).connectedComponentMk (Classical.arbitrary V)
  let K : Set V := C₀.supp
  have hKc_ne : Kᶜ.Nonempty := by
    by_contra hKc0; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKc0
    exact hnot_conn ⟨fun u w ↦ ConnectedComponent.exact
      ((hKc0 ▸ Set.mem_univ u : u ∈ K).trans (hKc0 ▸ Set.mem_univ w : w ∈ K).symm)⟩
  let P : Fin 4 → Set V | 0 => A ∩ K | 1 => B ∩ K | 2 => B ∩ Kᶜ | 3 => A ∩ Kᶜ
  have hP03 : P 0 ∪ P 3 = A := by ext x; simp only [P, Set.mem_union, Set.mem_inter_iff]; tauto
  have hP12 : P 1 ∪ P 2 = B := by ext x; simp only [P, Set.mem_union, Set.mem_inter_iff]; tauto
  have hP01_K : P 0 ∪ P 1 = K := by
    ext x; have hAB : x ∈ A ∨ x ∈ B := Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x
    simp only [P, Set.mem_union, Set.mem_inter_iff]; tauto
  have hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b) := by
    intro a b hab; have hAB := Set.disjoint_left.mp hcompl.disjoint
    fin_cases a <;> fin_cases b
    all_goals first | exact (hab rfl).elim |
      (rw [Set.disjoint_left]; intro x hxa hxb; dsimp [P] at hxa hxb;
        first | exact hAB hxa.1 hxb.1 | exact hAB hxb.1 hxa.1 | exact hxb.2 hxa.2 |
          exact hxa.2 hxb.2)
  have hcov : (⋃ a : Fin 4, P a) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (Set.eq_univ_iff_forall.mp hcompl.sup_eq_top x : x ∈ A ∨ x ∈ B) with hxA | hxB <;>
      by_cases hxK : x ∈ K
    · exact ⟨0, hxA, hxK⟩
    · exact ⟨3, hxA, hxK⟩
    · exact ⟨1, hxB, hxK⟩
    · exact ⟨2, hxB, hxK⟩
  have hP_ne : ∀ a : Fin 4, (P a).Nonempty := by
    obtain ⟨x₁, hx₀x₁⟩ := exists_adj_of_pos h2_pos (Classical.arbitrary V)
    have hx₀K : Classical.arbitrary V ∈ K := rfl
    have hx₁K : x₁ ∈ K := (C₀.mem_supp_congr_adj hx₀x₁).mp hx₀K
    obtain ⟨y₀, hy₀Kc⟩ := hKc_ne; obtain ⟨y₁, hy₀y₁⟩ := exists_adj_of_pos h2_pos y₀
    have hy₁Kc : y₁ ∈ Kᶜ := fun hy₁K ↦ hy₀Kc ((C₀.mem_supp_congr_adj hy₀y₁).mpr hy₁K)
    intro a; fin_cases a
    · exact (hbip.mem_of_adj hx₀x₁).elim (fun h ↦ ⟨_, h.1, hx₀K⟩) (fun h ↦ ⟨_, h.2, hx₁K⟩)
    · exact (hbip.mem_of_adj hx₀x₁).elim (fun h ↦ ⟨_, h.2, hx₁K⟩) (fun h ↦ ⟨_, h.1, hx₀K⟩)
    · exact (hbip.mem_of_adj hy₀y₁).elim (fun h ↦ ⟨_, h.2, hy₁Kc⟩) (fun h ↦ ⟨_, h.1, hy₀Kc⟩)
    · exact (hbip.mem_of_adj hy₀y₁).elim (fun h ↦ ⟨_, h.1, hy₀Kc⟩) (fun h ↦ ⟨_, h.2, hy₁Kc⟩)
  have hG1 : G 1 ≤ (⊤ : SimpleGraph V).between (P 0) (P 1) ⊔
      (⊤ : SimpleGraph V).between (P 2) (P 3) := by
    intro u v huv1; have hK_iff : u ∈ K ↔ v ∈ K := C₀.mem_supp_congr_adj huv1
    by_cases huK : u ∈ K
    · exact Or.inl ⟨(G 1).ne_of_adj huv1, (hbip.mem_of_adj huv1).elim
        (fun h ↦ Or.inl ⟨⟨h.1, huK⟩, ⟨h.2, hK_iff.mp huK⟩⟩)
        (fun h ↦ Or.inr ⟨⟨h.1, huK⟩, ⟨h.2, hK_iff.mp huK⟩⟩)⟩
    · have hvKc : v ∈ Kᶜ := fun hvK ↦ huK (hK_iff.mpr hvK)
      exact Or.inr ⟨(G 1).ne_of_adj huv1, (hbip.mem_of_adj huv1).elim
        (fun h ↦ Or.inr ⟨⟨h.1, huK⟩, ⟨h.2, hvKc⟩⟩)
        (fun h ↦ Or.inl ⟨⟨h.1, huK⟩, ⟨h.2, hvKc⟩⟩)⟩
  have hconn01 : ((G 1).induce (P 0 ∪ P 1)).Connected :=
    hP01_K.symm ▸ induce_connected_of_connectedComponent C₀
  obtain ⟨i, j, hij_cases, hW1_sub, hW2_sub⟩ :=
    union_neighborSet_two_subset_parts G hG hr h1 h2_pos h3_pos h23 hdisj hcov hG1
      (hP_ne 0) hconn01
  let W₁ := ⋃ v ∈ P 0, (G 2).neighborSet v; let W₂ := ⋃ v ∈ P 1, (G 2).neighborSet v
  let X := P 0 ∪ P 1 ∪ W₁ ∪ W₂
  have hX_univ : X = Set.univ := by
    rw [← Set.compl_empty_iff]; by_contra hXc_ne
    exact not_isNontrivialOneCut_of_counterexample G hG (by omega) hIH h1 h2_pos h3_pos h23
      ((ColouringTemplate.isNontrivialOneCut_iff G X Xᶜ).mpr
        ⟨isOneCut_four_part_closure G hG hr h1 h2_pos h3_pos h23 hdisj hcov hG1,
          (hP_ne 0).mono (fun _ hx ↦ Or.inl (Or.inl (Or.inl hx))),
          Set.nonempty_iff_ne_empty.mpr hXc_ne⟩)
  have hij23 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
    have hnot01 : ¬ (W₁ ⊆ P 0 ∪ P 1 ∧ W₂ ⊆ P 0 ∪ P 1) := by
      rintro ⟨h1_01, h2_01⟩; obtain ⟨z, hz2⟩ := hP_ne 2
      have hz01 : z ∈ P 0 ∪ P 1 := by
        rcases (hX_univ ▸ Set.mem_univ z : z ∈ X) with (((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact h1_01 h
        · exact h2_01 h
      exact hz01.elim (Set.disjoint_left.mp (hdisj (by decide : (2 : Fin 4) ≠ 0)) hz2)
        (Set.disjoint_left.mp (hdisj (by decide : (2 : Fin 4) ≠ 1)) hz2)
    rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h23_ok | h32_ok
    · exact (hnot01 ⟨hW1_sub.trans Set.subset_union_left,
        hW2_sub.trans Set.subset_union_right⟩).elim
    · exact (hnot01 ⟨hW1_sub.trans Set.subset_union_right,
        hW2_sub.trans Set.subset_union_left⟩).elim
    · exact Or.inl h23_ok
    · exact Or.inr h32_ok
  have huniq2 := fun z ↦ exists_unique_part_neighborSet_of_four_parts G hG hr h1 h2_pos h3_pos
    h23 hdisj hcov hG1 (Or.inr rfl) z
  have hij_ne : i ≠ j := by rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hi0 : i ≠ 0 := by rcases hij23 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hi1 : i ≠ 1 := by rcases hij23 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hj0 : j ≠ 0 := by rcases hij23 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hj1 : j ≠ 1 := by rcases hij23 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnb_from_W : ∀ {a c : Fin 4} {W : Set V}, (⋃ v ∈ P c, (G 2).neighborSet v) = W →
      (∀ z ∈ P a, z ∈ W) → ∀ z ∈ P a, (G 2).neighborSet z ⊆ P c := by
    intro a c W hW hsub z hza w hzw2
    obtain ⟨v, hvc, hvz2⟩ := Set.mem_iUnion₂.mp (hW ▸ hsub z hza)
    obtain ⟨k, ⟨_, hk_sub⟩, _⟩ := huniq2 z
    exact eq_of_mem_four_parts hdisj (hk_sub hvz2.symm) hvc ▸ hk_sub hzw2
  have hmem_W : ∀ {a : Fin 4}, a ≠ 0 → a ≠ 1 → ∀ z ∈ P a, z ∈ W₁ ∨ z ∈ W₂ := by
    intro a ha0 ha1 z hza
    rcases (hX_univ ▸ Set.mem_univ z : z ∈ X) with (((hz0 | hz1) | hzW1) | hzW2)
    · exact (Set.disjoint_left.mp (hdisj ha0) hza hz0).elim
    · exact (Set.disjoint_left.mp (hdisj ha1) hza hz1).elim
    · exact Or.inl hzW1
    · exact Or.inr hzW2
  have hnb2_Pi : ∀ z ∈ P i, (G 2).neighborSet z ⊆ P 0 :=
    hnb_from_W (c := 0) rfl fun z hzi ↦ (hmem_W hi0 hi1 z hzi).elim id fun hzW2 ↦
      (Set.disjoint_left.mp (hdisj hij_ne) hzi (hW2_sub hzW2)).elim
  have hnb2_Pj : ∀ z ∈ P j, (G 2).neighborSet z ⊆ P 1 :=
    hnb_from_W (c := 1) rfl fun z hzj ↦ (hmem_W hj0 hj1 z hzj).elim
      (fun hzW1 ↦ (Set.disjoint_left.mp (hdisj hij_ne.symm) hzj (hW1_sub hzW1)).elim) id
  have hnb2_P0 : ∀ v ∈ P 0, (G 2).neighborSet v ⊆ P i :=
    fun v hv0 _ hvw ↦ hW1_sub (Set.mem_iUnion₂.mpr ⟨v, hv0, hvw⟩)
  have hnb2_P1 : ∀ v ∈ P 1, (G 2).neighborSet v ⊆ P j :=
    fun v hv1 _ hvw ↦ hW2_sub (Set.mem_iUnion₂.mpr ⟨v, hv1, hvw⟩)
  have hG2 : G 2 ≤ (⊤ : SimpleGraph V).between (P 0) (P i) ⊔
      (⊤ : SimpleGraph V).between (P 1) (P j) := by
    intro u v huv2
    obtain ⟨a, hua⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hcov u)
    have hcase : a = 0 ∨ a = 1 ∨ a = i ∨ a = j := by
      rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> simp
    rcases hcase with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨(G 2).ne_of_adj huv2, Or.inl ⟨hua, hnb2_P0 u hua huv2⟩⟩
    · exact Or.inr ⟨(G 2).ne_of_adj huv2, Or.inl ⟨hua, hnb2_P1 u hua huv2⟩⟩
    · exact Or.inl ⟨(G 2).ne_of_adj huv2, Or.inr ⟨hua, hnb2_Pi u hua huv2⟩⟩
    · exact Or.inr ⟨(G 2).ne_of_adj huv2, Or.inr ⟨hua, hnb2_Pj u hua huv2⟩⟩
  have hconn2_0i := connected_other_of_bipartite_connected G hG hr h1 h2_pos h3_pos h23
    (Or.inl ⟨rfl, rfl⟩) (hdisj (by decide : (0 : Fin 4) ≠ 1))
    (fun x hx0 _ _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 0) hx0 hxz)
    (fun y hy1 _ _ hyz ↦ mem_partner01_of_adj hdisj hG1 (a := 1) hy1 hyz)
    hconn01 hnb2_P0 hnb2_Pi (hP_ne 0)
  have hconn2_1j := connected_other_of_bipartite_connected G hG hr h1 h2_pos h3_pos h23
    (Or.inl ⟨rfl, rfl⟩) (hdisj (by decide : (1 : Fin 4) ≠ 0))
    (fun y hy1 _ _ hyz ↦ mem_partner01_of_adj hdisj hG1 (a := 1) hy1 hyz)
    (fun x hx0 _ _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 0) hx0 hxz)
    (Set.union_comm (P 0) (P 1) ▸ hconn01) hnb2_P1 hnb2_Pj (hP_ne 1)
  have hconn1_23 : ((G 1).induce (P 2 ∪ P 3)).Connected := by
    rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact connected_other_of_bipartite_connected G hG hr h1 h2_pos h3_pos h23 (Or.inr ⟨rfl, rfl⟩)
        (hdisj hi0) (fun x hx2 _ _ hxz ↦ hnb2_Pi x hx2 hxz)
        (fun x hx0 _ _ hxz ↦ hnb2_P0 x hx0 hxz) (Set.union_comm (P 0) (P 2) ▸ hconn2_0i)
        (fun x hx2 _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 2) hx2 hxz)
        (fun x hx3 _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 3) hx3 hxz) (hP_ne 2)
    · exact Set.union_comm (P 3) (P 2) ▸
        connected_other_of_bipartite_connected G hG hr h1 h2_pos h3_pos h23 (Or.inr ⟨rfl, rfl⟩)
          (hdisj hi0) (fun x hx3 _ _ hxz ↦ hnb2_Pi x hx3 hxz)
          (fun x hx0 _ _ hxz ↦ hnb2_P0 x hx0 hxz) (Set.union_comm (P 0) (P 3) ▸ hconn2_0i)
          (fun x hx3 _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 3) hx3 hxz)
          (fun x hx2 _ hxz ↦ mem_partner01_of_adj hdisj hG1 (a := 2) hx2 hxz) (hP_ne 3)
  exact ⟨P, i, j, hdisj, hcov, hP_ne, hP03, hP12, hG1, hij23, hG2,
    hconn01, hconn1_23, hconn2_0i, hconn2_1j⟩

end FourPartStructure

end Papers.arxiv_2305_12772
