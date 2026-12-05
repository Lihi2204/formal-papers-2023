module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.AvoidanceBounds
public import Papers.arxiv_2304_11021.AvoidanceIndexBipartite
public import Papers.arxiv_2304_11021.AvoidanceIndexMultipartite
public import Papers.arxiv_2304_11021.AvoidanceSaturation
public import Papers.arxiv_2304_11021.AvoidanceCutVertex
public import Papers.arxiv_2304_11021.AvoidanceFourRegular
public import Papers.arxiv_2304_11021.Minimal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Avoidance Index Doubling (`thm:gendoub`) and Section 5/6 Synthesis (`arXiv:2304.11021`)

This module completes the formalization of Section 5 (`sec:index`) and the mathematical
assertions of Section 6 (`sec:summary`) of G. Erskine, T. Griggs, R. Lewis, and J. Tuite,
*Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`), re-exporting all Section 5 sub-modules
(`AvoidanceBounds`, `AvoidanceIndexBipartite`, `AvoidanceIndexMultipartite`,
`AvoidanceSaturation`, `AvoidanceCutVertex`, `AvoidanceFourRegular`) and proving:

1. **Doubling construction for Eulerian circulants (`thm:gendoub`, `Eulerian.tex:888-895`)**:
   - `not_isAvoidingPair_of_two_regular` and `not_isSaturatedEulerian_two`: no 2-regular graph with
     an edge is doubly Eulerian or 2-saturated.
   - `doubledCirculantGraph_spec` and `thm_gendoub`: doubling a `d`-regular (`0 < d`) Eulerian
     circulant graph admitting `k` mutually avoiding Eulerian circuits yields a `2 * d`-regular
     Eulerian graph of double the order admitting `k` mutually avoiding Eulerian circuits at every
     vertex.
2. **Degree/order bounds from `lem:avbounds` (`Eulerian.tex:883-905`)**:
   - 6-regular doubly Eulerian graphs have order `≥ 9`; order-9 (resp. order-10) 6-regular graphs
     have avoidance index `≤ 2` (resp. `≤ 3`); regular `(n - 3)`-graphs of odd order have
     avoidance index `≤ 2`; regular `(n - 4)`-graphs of even order have avoidance index `≤ 3`.
3. **Section 6 summary & open problems (`sec:summary`, `Eulerian.tex:910-935`)**:
   - `CrownAvoidanceConjecture` (`prob:Kstar`): `∀ r ≥ 2, (crownGraph (2 * r + 1)).avoidanceIndex =
     2 * r`, together with verified base cases `r = 2, 3`.
   - `odd_bipartite_isEulerian_even_card_edgeFinset`,
     `odd_bipartite_isEulerian_edgeExcess_ne_two`, and
     `odd_bipartite_isDoublyEulerian_three_le_edgeExcess`: any bipartite Eulerian graph of odd
     order has even edge count, cannot have `edgeExcess = 2`, and if doubly Eulerian (with an
     edge) satisfies `3 ≤ edgeExcess` (`Eulerian.tex:925`).
   - `lambdaGraph_isEulerianGraph` and `lambdaGraph_not_isDoublyEulerian_of_odd`
     (`Eulerian.tex:935`): `lambdaGraph a b c` is Eulerian for `a, b, c ≥ 1`, and is not doubly
     Eulerian whenever any of `a, b, c` is odd.

## Main declarations

- `Papers.arxiv_2304_11021.not_isAvoidingPair_of_two_regular`,
  `Papers.arxiv_2304_11021.not_isSaturatedEulerian_two`
- `Papers.arxiv_2304_11021.doubledCirculantGraph_isRegularOfDegree`,
  `Papers.arxiv_2304_11021.doubledCirculantCrossSubgraph_isEulerianGraph`,
  `Papers.arxiv_2304_11021.doubledCirculantGraph_isEulerianGraph`,
  `Papers.arxiv_2304_11021.doubledCirculantGraph_spec`,
  `Papers.arxiv_2304_11021.thm_gendoub`
- `Papers.arxiv_2304_11021.order_ge_nine_of_isRegularOfDegree_six_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_two_of_order_nine_isRegularOfDegree_six`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_three_of_order_ten_isRegularOfDegree_six`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_two_of_regular_sub_three`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_three_of_regular_sub_four`
- `Papers.arxiv_2304_11021.CrownAvoidanceConjecture`,
  `Papers.arxiv_2304_11021.crownAvoidanceConjecture_def`,
  `Papers.arxiv_2304_11021.crownAvoidanceConjecture_base_cases`
- `Papers.arxiv_2304_11021.odd_bipartite_isEulerian_even_card_edgeFinset`,
  `Papers.arxiv_2304_11021.odd_bipartite_isEulerian_edgeExcess_ne_two`,
  `Papers.arxiv_2304_11021.odd_bipartite_isDoublyEulerian_three_le_edgeExcess`
- `Papers.arxiv_2304_11021.lambdaGraph_shift_iso`,
  `Papers.arxiv_2304_11021.lambdaGraph_isEulerianGraph`,
  `Papers.arxiv_2304_11021.lambdaGraph_not_isDoublyEulerian_of_odd`,
  `Papers.arxiv_2304_11021.lambdaGraph_avoidanceIndex_eq_one`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`):
- `d = 2` non-saturation remark (`Eulerian.tex:828`), `thm:gendoub` (`Eulerian.tex:888-895`),
  and 6-regular remarks (`Eulerian.tex:883-885`).
- `sec:summary`, `prob:Kstar` (`Eulerian.tex:910-912`), odd-order bipartite edge excess bound
  (`Eulerian.tex:925`), and $\Lambda(a,b,c)$ parity remark (`Eulerian.tex:929-935`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Doubling Construction for Eulerian Circulant Graphs (`thm:gendoub`) -/

section CirculantDoubling

/-- No finite `2`-regular graph with at least one edge admits an avoiding Eulerian pair at any
vertex (in fact `C₂` reverses `C₁`, colliding or becoming adjacent at step `m / 2`). -/
theorem not_isAvoidingPair_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2)
    (hne : G.edgeFinset.Nonempty) {u : V} {C₁ C₂ : G.Walk u u} :
    ¬ G.IsAvoidingPair C₁ C₂ := by
  rintro ⟨h1, h2, hav⟩
  set m := C₁.length
  have hm_card : m = G.edgeFinset.card := h1.length_eq_card_edgeFinset
  have h2m : 2 * G.edgeFinset.card = 2 * Fintype.card V := by
    rw [← sum_degrees_eq_twice_card_edges]
    rw [Finset.sum_congr rfl (fun v _ ↦ hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hm_eq_V : m = Fintype.card V := by omega
  have hm_ge3 : 3 ≤ m := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ a b =>
      have ha : a ∉ G.neighborFinset a := by simp [mem_neighborFinset]
      have hsub : insert a (G.neighborFinset a) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha, card_neighborFinset_eq_degree, hreg a,
        Finset.card_univ] at hcard
      omega
  have hlen2 : C₂.length = m := hav.1.symm
  have hnbr_unique : ∀ v x y z : V,
      G.Adj v x → G.Adj v y → G.Adj v z → x ≠ y → x ≠ z → y = z := by
    intro v x y z hx hy hz hxy hxz
    by_contra hyz
    have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree, hreg v] at hle
    omega
  have hedge_ne : ∀ {p : G.Walk u u}, p.IsEulerian → ∀ {i j : ℕ}, i < j → j < p.length →
      s(p.getVert i, p.getVert (i + 1)) ≠ s(p.getVert j, p.getVert (j + 1)) := by
    intro p hp i j hij hj heq
    have hnd := List.nodup_iff_injective_getElem.mp hp.isTrail.edges_nodup
    have hi_e : i < p.edges.length := by rw [Walk.length_edges]; omega
    have hj_e : j < p.edges.length := by rw [Walk.length_edges]; omega
    have hget : p.edges[(⟨i, hi_e⟩ : Fin p.edges.length)] =
        p.edges[(⟨j, hj_e⟩ : Fin p.edges.length)] := by
      change p.edges[i]'hi_e = p.edges[j]'hj_e
      rw [Walk.getElem_edges hi_e, Walk.getElem_edges hj_e]
      exact heq
    have hinj := congrArg Fin.val (hnd hget)
    dsimp at hinj
    omega
  have hrev : ∀ t : ℕ, t ≤ m → C₂.getVert t = C₁.getVert (m - t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htm
      rcases t with _ | t'
      · simp [m]
      · rcases t' with _ | s
        · have hC1_1 : G.Adj u (C₁.getVert 1) := by
            simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
          have hC2_1 : G.Adj u (C₂.getVert 1) := by
            simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
          have hC1_m1 : G.Adj u (C₁.getVert (m - 1)) := by
            have hadj := C₁.adj_getVert_succ (i := m - 1) (by omega)
            rw [show m - 1 + 1 = m by omega, show C₁.getVert m = u from Walk.getVert_length C₁]
              at hadj
            exact hadj.symm
          have hne_12 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav.2 1 le_rfl (by omega)).1
          have hne_1m : C₁.getVert 1 ≠ C₁.getVert (m - 1) := by
            intro heq
            have hedge := hedge_ne h1 (i := 0) (j := m - 1) (by omega) (by omega)
            rw [Walk.getVert_zero, show m - 1 + 1 = m by omega,
              show C₁.getVert m = u from Walk.getVert_length C₁, heq, Sym2.eq_swap] at hedge
            exact hedge rfl
          exact hnbr_unique u (C₁.getVert 1) (C₂.getVert 1) (C₁.getVert (m - 1))
            hC1_1 hC2_1 hC1_m1 hne_12 hne_1m
        · have hs_le : s + 1 ≤ m := by omega
          have hprev : C₂.getVert s = C₁.getVert (m - s) := ih s (by omega) (by omega)
          have hcur : C₂.getVert (s + 1) = C₁.getVert (m - (s + 1)) :=
            ih (s + 1) (by omega) (by omega)
          let v := C₂.getVert (s + 1)
          have hC2_prev : G.Adj v (C₂.getVert s) :=
            (C₂.adj_getVert_succ (i := s) (by omega)).symm
          have hC2_next : G.Adj v (C₂.getVert (s + 2)) :=
            C₂.adj_getVert_succ (i := s + 1) (by omega)
          have hC1_next : G.Adj v (C₁.getVert (m - (s + 2))) := by
            have hadj := C₁.adj_getVert_succ (i := m - (s + 2)) (by omega)
            rw [show m - (s + 2) + 1 = m - (s + 1) by omega, ← hcur] at hadj
            exact hadj.symm
          have hne_2 : C₂.getVert s ≠ C₂.getVert (s + 2) := by
            intro heq
            have hedge := hedge_ne h2 (i := s) (j := s + 1) (by omega) (by omega)
            rw [heq, Sym2.eq_swap] at hedge
            exact hedge rfl
          have hne_1 : C₂.getVert s ≠ C₁.getVert (m - (s + 2)) := by
            intro heq
            have hedge := hedge_ne h1 (i := m - (s + 2)) (j := m - (s + 1)) (by omega) (by omega)
            rw [show m - (s + 2) + 1 = m - (s + 1) by omega,
              show m - (s + 1) + 1 = m - s by omega, ← hprev, heq, Sym2.eq_swap] at hedge
            exact hedge rfl
          exact hnbr_unique v (C₂.getVert s) (C₂.getVert (s + 2)) (C₁.getVert (m - (s + 2)))
            hC2_prev hC2_next hC1_next hne_2 hne_1
  have hmid := hrev (m / 2) (Nat.div_le_self m 2)
  have hav_mid := hav.2 (m / 2) (by omega) (by omega)
  by_cases hev : m % 2 = 0
  · rw [show m - m / 2 = m / 2 by omega] at hmid
    exact hav_mid.1 hmid.symm
  · rw [show m - m / 2 = m / 2 + 1 by omega] at hmid
    have hadj : G.Adj (C₁.getVert (m / 2)) (C₁.getVert (m / 2 + 1)) :=
      C₁.adj_getVert_succ (by omega)
    rw [← hmid] at hadj
    exact hav_mid.2 hadj

/-- No graph is `2`-saturated Eulerian (`Eulerian.tex:828`). -/
theorem not_isSaturatedEulerian_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ G.IsSaturatedEulerian 2 := by
  rintro ⟨hreg, heul, hne, hav⟩
  have : Nonempty V := heul.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  have h2 : 2 ≤ G.avoidanceIndex := by omega
  obtain ⟨C, hC⟩ := (le_avoidanceIndex_iff_forall_exists heul hne).mp h2 v
  exact not_isAvoidingPair_of_two_regular hreg hne
    ⟨hC.1 0, hC.1 1, hC.2 (by decide : (0 : Fin 2) ≠ 1)⟩

private lemma circulantGraph_degree_eq_zero {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] (s : Set A) [DecidablePred (· ∈ s)] (v : A) :
    (circulantGraph s).degree v = (circulantGraph s).degree 0 := by
  let φ : circulantGraph s ≃g circulantGraph s :=
    ⟨Equiv.addRight (-v), fun {x y} ↦ by simp [circulantGraph_adj]⟩
  have hφv : φ v = 0 := by simp [φ]
  rw [← (circulantGraph s).ncard_neighborSet, ← (circulantGraph s).ncard_neighborSet,
    ← hφv, ← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]

/-- When `0 ∉ s`, `doubledCirculantGraph s` is adjacent at `(a, x) ~ (b, y)` iff
`(circulantGraph s).Adj x y`. -/
theorem doubledCirculantGraph_adj_iff_circulant {A : Type*} [AddGroup A] {s : Set A}
    (hs0 : (0 : A) ∉ s) {u v : Fin 2 × A} :
    (doubledCirculantGraph s).Adj u v ↔ (circulantGraph s).Adj u.2 v.2 := by
  rw [doubledCirculantGraph_adj, circulantGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · refine ⟨fun heq ↦ hs0 (by simpa [heq] using h), Or.inr h⟩
    · refine ⟨fun heq ↦ hs0 (by simpa [heq] using h), Or.inl h⟩
  · rintro ⟨hxy, h | h⟩
    · exact ⟨fun h' ↦ hxy (congrArg Prod.snd h'), Or.inr h⟩
    · exact ⟨fun h' ↦ hxy (congrArg Prod.snd h'), Or.inl h⟩

/-- When `0 ∉ s` and `circulantGraph s` is `d`-regular, `doubledCirculantGraph s` is
`2 * d`-regular. -/
theorem doubledCirculantGraph_isRegularOfDegree {A : Type*} [Fintype A] [DecidableEq A]
    [AddGroup A] {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s) {d : ℕ}
    (hreg : (circulantGraph s).IsRegularOfDegree d) :
    (doubledCirculantGraph s).IsRegularOfDegree (2 * d) := by
  intro u
  have hnb : (doubledCirculantGraph s).neighborFinset u =
      (Finset.univ : Finset (Fin 2)) ×ˢ (circulantGraph s).neighborFinset u.2 := by
    ext v
    rw [mem_neighborFinset, Finset.mem_product, mem_neighborFinset,
      doubledCirculantGraph_adj_iff_circulant hs0]
    simp [Finset.mem_univ]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, card_neighborFinset_eq_degree, hreg u.2]

/-- Vertex transitivity of `doubledCirculantGraph s` over any `AddCommGroup`. -/
theorem doubledCirculantGraph_vertex_transitive {A : Type*} [AddCommGroup A] (s : Set A) :
    ∀ u v : Fin 2 × A,
      ∃ φ : doubledCirculantGraph s ≃g doubledCirculantGraph s, φ u = v := by
  intro u v
  refine ⟨⟨Equiv.prodCongr (Equiv.addRight (v.1 - u.1)) (Equiv.addRight (v.2 - u.2)), ?_⟩, ?_⟩
  · intro x y
    change (doubledCirculantGraph s).Adj (x.1 + (v.1 - u.1), x.2 + (v.2 - u.2))
        (y.1 + (v.1 - u.1), y.2 + (v.2 - u.2)) ↔
      (doubledCirculantGraph s).Adj x y
    simp only [doubledCirculantGraph_adj, ne_eq, Prod.ext_iff]
    have hadd₁ : x.1 + (v.1 - u.1) = y.1 + (v.1 - u.1) ↔ x.1 = y.1 :=
      ⟨add_right_cancel, fun h ↦ by rw [h]⟩
    have hadd₂ : x.2 + (v.2 - u.2) = y.2 + (v.2 - u.2) ↔ x.2 = y.2 :=
      ⟨add_right_cancel, fun h ↦ by rw [h]⟩
    have hsub : (y.2 + (v.2 - u.2)) - (x.2 + (v.2 - u.2)) = y.2 - x.2 := by abel
    have hsub' : (x.2 + (v.2 - u.2)) - (y.2 + (v.2 - u.2)) = x.2 - y.2 := by abel
    rw [hadd₁, hadd₂, hsub, hsub']
  · simp [Prod.ext_iff, add_sub_cancel]

/-- Degree profile of the spanning cross-and-primed subgraph `H' = doubledCirculantCrossSubgraph s`
when `0 ∉ s`: vertices `(0, x)` have degree `deg_G(x)` and vertices `(1, x)` have degree
`2 * deg_G(x)`. -/
theorem doubledCirculantCrossSubgraph_degrees {A : Type*} [Fintype A] [DecidableEq A]
    [AddGroup A] {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s) (u : Fin 2 × A) :
    (doubledCirculantCrossSubgraph s).degree u =
      if u.1 = 0 then (circulantGraph s).degree u.2 else 2 * (circulantGraph s).degree u.2 := by
  have hadj_iff : ∀ u v : Fin 2 × A,
      (doubledCirculantCrossSubgraph s).Adj u v ↔
        (u.1 = 1 ∨ v.1 = 1) ∧ (circulantGraph s).Adj u.2 v.2 := by
    intro u v
    rw [doubledCirculantCrossSubgraph_adj]
    have := doubledCirculantGraph_adj_iff_circulant hs0 (u := u) (v := v)
    rw [doubledCirculantGraph_adj] at this
    tauto
  rcases u with ⟨a, x⟩
  fin_cases a
  · change (doubledCirculantCrossSubgraph s).degree (0, x) = (circulantGraph s).degree x
    let emb : A ↪ Fin 2 × A := ⟨fun y ↦ (1, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hemb : ∀ y : A, emb y = (1, y) := fun _ ↦ rfl
    have hnb : (doubledCirculantCrossSubgraph s).neighborFinset (0, x) =
        ((circulantGraph s).neighborFinset x).map emb := by
      ext ⟨b, y⟩
      rw [mem_neighborFinset, Finset.mem_map, hadj_iff]
      simp only [mem_neighborFinset, hemb, Prod.ext_iff]
      constructor
      · rintro ⟨h0 | hb, hadj⟩
        · exact absurd h0 (by decide)
        · exact ⟨y, hadj, hb.symm, rfl⟩
      · rintro ⟨w, hadj, hb, rfl⟩
        exact ⟨Or.inr hb.symm, hadj⟩
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, card_neighborFinset_eq_degree]
  · change (doubledCirculantCrossSubgraph s).degree (1, x) = 2 * (circulantGraph s).degree x
    have hnb : (doubledCirculantCrossSubgraph s).neighborFinset (1, x) =
        (Finset.univ : Finset (Fin 2)) ×ˢ (circulantGraph s).neighborFinset x := by
      ext ⟨b, y⟩
      rw [mem_neighborFinset, Finset.mem_product, mem_neighborFinset, hadj_iff]
      simp [Finset.mem_univ]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, card_neighborFinset_eq_degree]

/-- When `0 ∉ s` and `circulantGraph s` is Eulerian with at least one edge, `H' =
doubledCirculantCrossSubgraph s` is Eulerian and has at least one edge. -/
theorem doubledCirculantCrossSubgraph_isEulerianGraph {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s)
    (hG : (circulantGraph s).IsEulerianGraph) (hne : (circulantGraph s).edgeFinset.Nonempty) :
    (doubledCirculantCrossSubgraph s).IsEulerianGraph ∧
      (doubledCirculantCrossSubgraph s).edgeFinset.Nonempty := by
  let G := circulantGraph s
  let H' := doubledCirculantCrossSubgraph s
  have hdeg0_pos : 0 < G.degree 0 := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      dsimp only [G]
      rw [← circulantGraph_degree_eq_zero s a]
      exact (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
  obtain ⟨t, ht⟩ := (G.degree_pos_iff_exists_adj 0).mp hdeg0_pos
  have hadj_t : ∀ x : A, G.Adj x (x + t) := fun x ↦ by
    have htr := (circulantGraph_adj_translate (s := s) (u := 0) (v := t) (d := x)).mpr ht
    simpa only [zero_add, add_comm t x] using htr
  have hcross_t : ∀ x : A, H'.Adj (0, x) (1, x + t) := fun x ↦ by
    have ht' := (doubledCirculantGraph_adj_iff_circulant hs0 (u := (0, x))
      (v := (1, x + t))).mpr (hadj_t x)
    rw [doubledCirculantGraph_adj] at ht'
    exact ⟨ht'.1, Or.inr rfl, ht'.2⟩
  let h1_hom : G →g H' :=
    { toFun := fun x ↦ (1, x)
      map_rel' := by
        intro x y hxy
        have h' := (doubledCirculantGraph_adj_iff_circulant hs0 (u := (1, x)) (v := (1, y))).mpr hxy
        rw [doubledCirculantGraph_adj] at h'
        exact ⟨h'.1, Or.inl rfl, h'.2⟩ }
  have hconn : H'.Connected := by
    have : Nonempty (Fin 2 × A) := ⟨(0, 0)⟩
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 2 × A, H'.Reachable (1, 0) w from (h0 u).symm.trans (h0 v)
    rintro ⟨a, x⟩
    fin_cases a
    · change H'.Reachable (1, 0) (0, x)
      have p1 : H'.Reachable (1, 0) (1, x + t) := (hG.connected.preconnected 0 (x + t)).map h1_hom
      exact p1.trans (hcross_t x).reachable.symm
    · change H'.Reachable (1, 0) (1, x)
      exact (hG.connected.preconnected 0 x).map h1_hom
  have heven : ∀ v : Fin 2 × A, Even (H'.degree v) := fun v ↦ by
    rw [doubledCirculantCrossSubgraph_degrees hs0 v]
    obtain ⟨m, hm⟩ := hG.even_degree v.2
    split_ifs
    · exact ⟨m, hm⟩
    · exact ⟨2 * m, by omega⟩
  have hne_H : H'.edgeFinset.Nonempty :=
    ⟨s((0, 0), (1, 0 + t)), mem_edgeFinset.mpr (H'.mem_edgeSet.mpr (hcross_t 0))⟩
  exact ⟨isEulerianGraph_iff.mpr ⟨hconn, heven⟩, hne_H⟩

/-- When `0 ∉ s` and `circulantGraph s` is Eulerian with at least one edge,
`doubledCirculantGraph s` is Eulerian and has at least one edge. -/
theorem doubledCirculantGraph_isEulerianGraph {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s)
    (hG : (circulantGraph s).IsEulerianGraph) (hne : (circulantGraph s).edgeFinset.Nonempty) :
    (doubledCirculantGraph s).IsEulerianGraph ∧ (doubledCirculantGraph s).edgeFinset.Nonempty := by
  have ⟨hH_eul, hH_ne⟩ := doubledCirculantCrossSubgraph_isEulerianGraph hs0 hG hne
  let hom : doubledCirculantCrossSubgraph s →g doubledCirculantGraph s :=
    ⟨id, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hconn : (doubledCirculantGraph s).Connected := by
    have : Nonempty (Fin 2 × A) := ⟨(0, 0)⟩
    exact Connected.mk fun u v ↦ (hH_eul.connected.preconnected u v).map hom
  have heven : ∀ v : Fin 2 × A, Even ((doubledCirculantGraph s).degree v) := fun v ↦ by
    have hreg : (circulantGraph s).IsRegularOfDegree ((circulantGraph s).degree 0) :=
      fun w ↦ circulantGraph_degree_eq_zero s w
    rw [doubledCirculantGraph_isRegularOfDegree hs0 hreg v]
    exact ⟨(circulantGraph s).degree 0, by ring⟩
  obtain ⟨e, he⟩ := hH_ne
  induction e using Sym2.ind with | _ a b =>
    have hab : (doubledCirculantGraph s).Adj a b :=
      hom.map_rel ((doubledCirculantCrossSubgraph s).mem_edgeSet.mp (mem_edgeFinset.mp he))
    exact ⟨isEulerianGraph_iff.mpr ⟨hconn, heven⟩,
      ⟨s(a, b), mem_edgeFinset.mpr ((doubledCirculantGraph s).mem_edgeSet.mpr hab)⟩⟩

private lemma isEulerian_copy {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsEulerian) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsEulerian := by
  subst hu; subst hv; exact hp

private lemma areAvoidingWalks_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p q : G.Walk u v} (hpq : G.AreAvoidingWalks p q) (hu : u = u') (hv : v = v') :
    G.AreAvoidingWalks (p.copy hu hv) (q.copy hu hv) := by
  subst hu; subst hv; exact hpq

/-- Key doubling lower bound (`thm:gendoub`, `Eulerian.tex:888-895`): over any finite
`AddCommGroup A`, if `0 ∉ s`, `circulantGraph s` is Eulerian with at least one edge, and `0` admits
`k` mutually avoiding Eulerian circuits, then `k ≤ (doubledCirculantGraph s).avoidanceIndex`. -/
theorem doubledCirculantGraph_avoidanceIndex_ge {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s)
    (hG : (circulantGraph s).IsEulerianGraph) (hne : (circulantGraph s).edgeFinset.Nonempty)
    {k : ℕ} (hC : ∃ C : Fin k → (circulantGraph s).Walk 0 0,
      (circulantGraph s).MutuallyAvoidingEulerian C) :
    k ≤ (doubledCirculantGraph s).avoidanceIndex := by
  let G := circulantGraph s
  let G' := doubledCirculantGraph s
  let H' := doubledCirculantCrossSubgraph s
  have ⟨hG'_eul, hG'_ne⟩ := doubledCirculantGraph_isEulerianGraph hs0 hG hne
  have hvt := avoidanceIndex_eq_vertexAvoidanceIndex_of_iso
    (doubledCirculantGraph_vertex_transitive s) (0, 0)
  rw [hvt]
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  by_cases hk1 : k = 1
  · subst hk1; exact one_le_vertexAvoidanceIndex hG'_eul hG'_ne (0, 0)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨C, hCeul, hCav⟩ := hC
  have hreg_G : G.IsRegularOfDegree (G.degree 0) := fun v ↦ circulantGraph_degree_eq_zero s v
  have hdeg4 : 4 ≤ G.degree 0 := by
    by_contra hlt4
    have hdeg_pos : 0 < G.degree 0 := by
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
        dsimp only [G]
        rw [← circulantGraph_degree_eq_zero s a]
        exact (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
    obtain ⟨m, hm⟩ := hG.even_degree 0
    have hm' : G.degree 0 = m + m := by convert hm
    have h1 : 0 < m + m := hm' ▸ hdeg_pos
    have h2 : ¬ 4 ≤ m + m := hm' ▸ hlt4
    have hdeg2 : G.degree 0 = 2 := by rw [hm']; omega
    have hreg2 : G.IsRegularOfDegree 2 := fun v ↦ by rw [hreg_G v, hdeg2]
    exact not_isAvoidingPair_of_two_regular hreg2 hne
      ⟨hCeul ⟨0, by omega⟩, hCeul ⟨1, by omega⟩,
        hCav (Fin.ext_iff.not.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩)⟩
  obtain ⟨t₀, ht0_1, ht0_lt, ht0_eq⟩ :=
    exists_interior_getVert_eq_self (hCeul ⟨0, by omega⟩) hdeg4
  have ⟨hH_eul, hH_ne⟩ := doubledCirculantCrossSubgraph_isEulerianGraph hs0 hG hne
  have hH_niso : ¬ H'.IsIsolated (0, 0) := by
    intro hiso
    obtain ⟨e, he⟩ := hH_ne
    induction e using Sym2.ind with | _ a b =>
      have hab : H'.Adj a b := H'.mem_edgeSet.mp (mem_edgeFinset.mp he)
      obtain ⟨q⟩ := hH_eul.connected.preconnected (0, 0) a
      cases q with
      | nil => exact hiso b hab
      | cons hadj _ => exact hiso _ hadj
  obtain ⟨B₀, hB₀⟩ := (exists_closed_isEulerian_iff (u := (0, 0))).mpr
    ⟨hH_eul.connected.isActiveConnected, hH_eul.even_degree, .inr hH_niso⟩
  have hB₀_pos : 0 < B₀.length := by
    rw [hB₀.length_eq_card_edgeFinset]
    exact Finset.card_pos.mpr hH_ne
  let incl : G →g G' :=
    { toFun := fun x ↦ (0, x)
      map_rel' := fun {x y} hxy ↦
        (doubledCirculantGraph_adj_iff_circulant hs0 (u := (0, x)) (v := (0, y))).mpr hxy }
  let crossHom : H' →g G' := ⟨id, fun h ↦ ⟨h.1, h.2.2⟩⟩
  let τH (z : A) : H' ≃g H' :=
    { toFun := fun p ↦ (p.1, p.2 + z)
      invFun := fun p ↦ (p.1, p.2 - z)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_rel_iff' := by
        intro x y
        change H'.Adj (x.1, x.2 + z) (y.1, y.2 + z) ↔ H'.Adj x y
        simp only [H', doubledCirculantCrossSubgraph_adj, ne_eq, Prod.ext_iff]
        have hadd₂ : x.2 + z = y.2 + z ↔ x.2 = y.2 :=
          ⟨add_right_cancel, fun h ↦ by rw [h]⟩
        have hs1 : (y.2 + z) - (x.2 + z) = y.2 - x.2 := by abel
        have hs2 : (x.2 + z) - (y.2 + z) = x.2 - y.2 := by abel
        rw [hadd₂, hs1, hs2] }
  let z : Fin k → A := fun j ↦ (C j).getVert t₀
  let w : Fin k → G'.Walk (0, 0) (0, 0) := fun j ↦ (C j).map incl
  let B₁ : ∀ j : Fin k, H'.Walk (0, z j) (0, z j) := fun j ↦
    (B₀.map (τH (z j)).toHom).copy (by simp [τH]) (by simp [τH])
  let B : ∀ j : Fin k, G'.Walk ((w j).getVert t₀) ((w j).getVert t₀) := fun j ↦
    ((B₁ j).map crossHom).copy
      (by simp only [w, Walk.getVert_map]; rfl)
      (by simp only [w, Walk.getVert_map]; rfl)
  let C' : Fin k → G'.Walk (0, 0) (0, 0) := fun j ↦ spliceWalk (w j) t₀ (B j)
  have hC'_eul : ∀ j : Fin k, (C' j).IsEulerian := fun j ↦ by
    have hperm := spliceWalk_edges_perm (w j) t₀ (B j)
    have hB1_eul : (B₁ j).IsEulerian :=
      isEulerian_copy (hB₀.map_iso (τH (z j))) _ _
    have hB_edges : (B j).edges = (B₁ j).edges := by
      simp only [B, Walk.edges_copy, Walk.edges_map]
      have hid : Sym2.map crossHom = id :=
        funext fun e ↦ by induction e using Sym2.ind with | _ a b => rfl
      rw [hid, List.map_id]
    have hB_nd : (B j).edges.Nodup := by
      rw [hB_edges]; exact hB1_eul.isTrail.edges_nodup
    have hw_nd : (w j).edges.Nodup := by
      rw [Walk.edges_map]
      exact (hCeul j).isTrail.edges_nodup.map
        (Sym2.map.injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    have hdisj : List.Disjoint (B j).edges (w j).edges := by
      intro e heB hew
      have heH : e ∈ H'.edgeSet := by
        rw [hB_edges] at heB
        exact (B₁ j).edges_subset_edgeSet heB
      rw [Walk.edges_map, List.mem_map] at hew
      obtain ⟨e₀, _, rfl⟩ := hew
      induction e₀ using Sym2.ind with | _ x y =>
        have hincl : ∀ a : A, incl a = (0, a) := fun _ ↦ rfl
        simp only [Sym2.map_mk, hincl, mem_edgeSet, H',
          doubledCirculantCrossSubgraph_adj] at heH
        rcases heH.2.1 with h | h <;> simp at h
    have hnd_app : ((B j).edges ++ (w j).edges).Nodup :=
      List.nodup_append.mpr ⟨hB_nd, hw_nd, fun _ ha _ hb heq ↦ hdisj ha (heq ▸ hb)⟩
    have hnd_C' : (C' j).edges.Nodup := hperm.nodup_iff.mpr hnd_app
    rw [Walk.isEulerian_iff]
    refine ⟨⟨hnd_C'⟩, fun e heG' ↦ ?_⟩
    rw [hperm.mem_iff, List.mem_append]
    induction e using Sym2.ind with | _ p q =>
      have hpq : G'.Adj p q := G'.mem_edgeSet.mp heG'
      rw [doubledCirculantGraph_adj] at hpq
      by_cases h1 : p.1 = 1 ∨ q.1 = 1
      · left
        rw [hB_edges]
        exact hB1_eul.mem_edges_iff.mpr (H'.mem_edgeSet.mpr ⟨hpq.1, h1, hpq.2⟩)
      · right
        push Not at h1
        have hp0 : p.1 = 0 := by omega
        have hq0 : q.1 = 0 := by omega
        have hG_adj : G.Adj p.2 q.2 :=
          (doubledCirculantGraph_adj_iff_circulant hs0 (u := p) (v := q)).mp
            (G'.mem_edgeSet.mp heG')
        have he_C : s(p.2, q.2) ∈ (C j).edges :=
          (hCeul j).mem_edges_iff.mpr (G.mem_edgeSet.mpr hG_adj)
        rw [Walk.edges_map, List.mem_map]
        refine ⟨s(p.2, q.2), he_C, ?_⟩
        rcases p with ⟨pa, px⟩; rcases q with ⟨qa, qy⟩
        dsimp at hp0 hq0
        subst hp0; subst hq0
        rfl
  have hC'_av : ∀ ⦃i j : Fin k⦄, i ≠ j → G'.AreAvoidingWalks (C' i) (C' j) := fun i j hij ↦ by
    have hw_av : G'.AreAvoidingWalks (w i) (w j) := by
      have hij_av := hCav hij
      refine ⟨by simpa [w] using hij_av.1, fun r hr1 hr2 ↦ ?_⟩
      rw [Walk.length_map] at hr2
      have hstep := hij_av.2 r hr1 hr2
      have hget_w : ∀ (m : Fin k), (w m).getVert r = (0, (C m).getVert r) := fun m ↦ by
        simp [w, Walk.getVert_map, incl]
      rw [hget_w i, hget_w j]
      refine ⟨fun heq ↦ hstep.1 (Prod.ext_iff.mp heq).2, fun hadj ↦
        hstep.2 ((doubledCirculantGraph_adj_iff_circulant hs0).mp hadj)⟩
    have ht0_lt_i : t₀ < (w i).length := by
      have hlen_eq : (C i).length = (C ⟨0, by omega⟩).length :=
        (hCeul i).length_eq (hCeul ⟨0, by omega⟩)
      rw [Walk.length_map, hlen_eq]
      exact ht0_lt
    have hB_len : ∀ m : Fin k, (B m).length = B₀.length := fun m ↦ by
      simp only [B, B₁, Walk.length_copy, Walk.length_map]
    have ht0_lt_G : t₀ < (C ⟨0, by omega⟩).length := ht0_lt
    have hlen_i : (C i).length = (C ⟨0, by omega⟩).length :=
      (hCeul i).length_eq (hCeul ⟨0, by omega⟩)
    have hzij := (hCav hij).2 t₀ ht0_1 (by rw [hlen_i]; exact ht0_lt_G)
    have hB_av : G'.AreAvoidingWalks (B i) (B j) := by
      refine ⟨by rw [hB_len i, hB_len j], fun r hr1 hr2 ↦ ?_⟩
      have hget : ∀ (m : Fin k) (_ : r < (B m).length),
          (B m).getVert r = ((B₀.getVert r).1, (B₀.getVert r).2 + z m) := fun m _ ↦ by
        simp only [B, B₁, Walk.getVert_copy, Walk.getVert_map]
        rfl
      rw [hget i hr2, hget j (by rw [hB_len j, ← hB_len i]; exact hr2)]
      refine ⟨fun heq ↦ hzij.1 (by have := (Prod.ext_iff.mp heq).2; exact add_left_cancel this),
        fun hadj ↦ hzij.2 ?_⟩
      rw [doubledCirculantGraph_adj_iff_circulant hs0] at hadj
      dsimp only at hadj
      have hadd : (B₀.getVert r).2 + z j - ((B₀.getVert r).2 + z i) = z j - z i := by abel
      have hadd' : (B₀.getVert r).2 + z i - ((B₀.getVert r).2 + z j) = z i - z j := by abel
      rw [circulantGraph_adj] at hadj ⊢
      rw [hadd, hadd'] at hadj
      exact ⟨hzij.1, hadj.2⟩
    have hBi_pos : 0 < (B i).length := by rw [hB_len i]; exact hB₀_pos
    exact spliceWalk_areAvoidingWalks hw_av ht0_1 ht0_lt_i hB_av hBi_pos
  exact MutuallyAvoidingEulerian.card_le_vertexAvoidanceIndex hG'_ne ⟨hC'_eul, hC'_av⟩

/-- Complete doubling specification for `doubledCirculantGraph s` over any finite `AddCommGroup A`
when `0 ∉ s`. -/
theorem doubledCirculantGraph_spec {A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    {s : Set A} [DecidablePred (· ∈ s)] (hs0 : (0 : A) ∉ s) {d k : ℕ}
    (hreg : (circulantGraph s).IsRegularOfDegree d)
    (hG : (circulantGraph s).IsEulerianGraph) (hne : (circulantGraph s).edgeFinset.Nonempty)
    (hC : ∃ (u : A) (C : Fin k → (circulantGraph s).Walk u u),
      (circulantGraph s).MutuallyAvoidingEulerian C) :
    Fintype.card (Fin 2 × A) = 2 * Fintype.card A ∧
    (doubledCirculantGraph s).IsRegularOfDegree (2 * d) ∧
    (doubledCirculantGraph s).IsEulerianGraph ∧
    (∀ w : Fin 2 × A,
      ∃ C' : Fin k → (doubledCirculantGraph s).Walk w w,
        (doubledCirculantGraph s).MutuallyAvoidingEulerian C') := by
  have hC0 : ∃ C : Fin k → (circulantGraph s).Walk 0 0,
      (circulantGraph s).MutuallyAvoidingEulerian C := by
    obtain ⟨u, C, hCeul, hCav⟩ := hC
    let φ : circulantGraph s ≃g circulantGraph s :=
      ⟨Equiv.addRight (-u), fun {x y} ↦ by simp [circulantGraph_adj]⟩
    have hφu : φ u = 0 := by simp [φ]
    refine ⟨fun i ↦ ((C i).map φ.toHom).copy hφu hφu, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact isEulerian_copy ((hCeul i).map_iso φ) hφu hφu
    · exact areAvoidingWalks_copy ((hCav hij).map_iso φ) hφu hφu
  have hge := doubledCirculantGraph_avoidanceIndex_ge hs0 hG hne hC0
  have ⟨hG'_eul, hG'_ne⟩ := doubledCirculantGraph_isEulerianGraph hs0 hG hne
  refine ⟨by simp, doubledCirculantGraph_isRegularOfDegree hs0 hreg, hG'_eul, ?_⟩
  have : Nonempty (Fin 2 × A) := ⟨(0, 0)⟩
  exact (le_avoidanceIndex_iff_forall_exists hG'_eul hG'_ne).mp hge

/-- **Theorem `thm:gendoub`** (`Eulerian.tex:888-895`): let `G = circulantGraph s` on `ZMod n` be
a `d`-regular (`0 < d`) Eulerian circulant graph admitting `k` mutually avoiding Eulerian circuits.
Then there exists a `2 * d`-regular Eulerian graph `G'` of order `2 * n` admitting `k` mutually
avoiding Eulerian circuits at every vertex. -/
theorem thm_gendoub {n d k : ℕ} [NeZero n] {s : Set (ZMod n)}
    [DecidableRel (circulantGraph s).Adj]
    (hreg : (circulantGraph s).IsRegularOfDegree d) (hd : 0 < d)
    (heul : (circulantGraph s).IsEulerianGraph)
    (hk : ∃ (u : ZMod n) (C : Fin k → (circulantGraph s).Walk u u),
      (circulantGraph s).MutuallyAvoidingEulerian C) :
    ∃ (G' : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G'.Adj),
      G'.IsRegularOfDegree (2 * d) ∧ G'.IsEulerianGraph ∧
      ∀ w : Fin (2 * n), ∃ C' : Fin k → G'.Walk w w, G'.MutuallyAvoidingEulerian C' := by
  let s' : Set (ZMod n) := {x : ZMod n | (circulantGraph s).Adj 0 x}
  let : DecidablePred (· ∈ s') := fun x ↦ inferInstanceAs (Decidable ((circulantGraph s).Adj 0 x))
  have hs'0 : (0 : ZMod n) ∉ s' := fun h ↦ (circulantGraph s).loopless.irrefl 0 h
  have hcirc_eq : circulantGraph s' = circulantGraph s := by
    ext u v
    simp only [circulantGraph_adj, s', Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hne, ⟨_, huvs⟩ | ⟨_, hvus⟩⟩
      · refine ⟨hne, ?_⟩
        rcases huvs with h | h
        · right; simpa using h
        · left; simpa using h
      · refine ⟨hne, ?_⟩
        rcases hvus with h | h
        · left; simpa using h
        · right; simpa using h
    · rintro ⟨hne, h | h⟩
      · refine ⟨hne, Or.inr ⟨fun h0 ↦ hne (sub_eq_zero.mp h0.symm).symm, Or.inl ?_⟩⟩
        simpa using h
      · refine ⟨hne, Or.inl ⟨fun h0 ↦ hne (sub_eq_zero.mp h0.symm), Or.inl ?_⟩⟩
        simpa using h
  have hne_G : (circulantGraph s).edgeFinset.Nonempty := by
    have hpos : 0 < (circulantGraph s).degree 0 := by rw [hreg 0]; exact hd
    obtain ⟨w, hw⟩ := ((circulantGraph s).degree_pos_iff_exists_adj 0).mp hpos
    exact ⟨s(0, w), mem_edgeFinset.mpr ((circulantGraph s).mem_edgeSet.mpr hw)⟩
  let eZ : Fin 2 × ZMod n ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨p.1.1 * n + p.2.val, by
        have h1 := p.1.2
        have h2 := p.2.val_lt
        nlinarith⟩
      invFun := fun i ↦ (⟨i.1 / n, Nat.div_lt_of_lt_mul (by omega : i.1 < n * 2)⟩,
        (i.1 % n : ℕ))
      left_inv := fun ⟨a, x⟩ ↦ by
        have hn : 0 < n := NeZero.pos n
        apply Prod.ext
        · apply Fin.ext
          change (a.1 * n + x.val) / n = a.1
          rw [mul_comm a.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt x.val_lt, add_zero]
        · apply ZMod.val_injective n
          have hx : (a.1 * n + x.val) % n = x.val := by
            rw [mul_comm a.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt x.val_lt]
          change ((a.1 * n + x.val) % n : ZMod n).val = x.val
          rw [ZMod.val_natCast, Nat.mod_mod, hx]
      right_inv := fun i ↦ by
        apply Fin.ext
        have hn : 0 < n := NeZero.pos n
        change (i.1 / n) * n + ((i.1 % n : ℕ) : ZMod n).val = i.1
        rw [ZMod.val_natCast, Nat.mod_mod, mul_comm, Nat.div_add_mod] }
  let φ_G : circulantGraph s ≃g circulantGraph s' := ⟨Equiv.refl _, fun {u v} ↦ by
    have := SimpleGraph.ext_iff.mp hcirc_eq
    exact (congrFun (congrFun this u) v).to_iff⟩
  have hreg' : (circulantGraph s').IsRegularOfDegree d := fun v ↦ by
    rw [← (circulantGraph s').ncard_neighborSet]
    have hnb : (circulantGraph s').neighborSet v = (circulantGraph s).neighborSet v := by
      ext w; simp [mem_neighborSet, hcirc_eq]
    rw [hnb, (circulantGraph s).ncard_neighborSet]
    exact hreg v
  have heul' : (circulantGraph s').IsEulerianGraph := φ_G.isEulerianGraph_iff.mp heul
  have hne' : (circulantGraph s').edgeFinset.Nonempty := by
    obtain ⟨e, he⟩ := hne_G
    refine ⟨e, mem_edgeFinset.mpr ?_⟩
    rw [hcirc_eq]
    exact mem_edgeFinset.mp he
  have hk' : ∃ (u : ZMod n) (C : Fin k → (circulantGraph s').Walk u u),
      (circulantGraph s').MutuallyAvoidingEulerian C := by
    obtain ⟨u, C, hCeul, hCav⟩ := hk
    exact ⟨u, fun i ↦ (C i).map φ_G.toHom, fun i ↦ (hCeul i).map_iso φ_G,
      fun i j hij ↦ (hCav hij).map_iso φ_G⟩
  obtain ⟨_, hreg_dbl, heul_dbl, hmut_dbl⟩ :=
    doubledCirculantGraph_spec hs'0 hreg' heul' hne' hk'
  let G' : SimpleGraph (Fin (2 * n)) := (doubledCirculantGraph s').comap eZ.symm
  let φ' : doubledCirculantGraph s' ≃g G' :=
    ⟨eZ, fun {u v} ↦ by simp [G', SimpleGraph.comap_adj]⟩
  refine ⟨G', inferInstance, fun w ↦ ?_, φ'.isEulerianGraph_iff.mp heul_dbl, fun w ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ'.surjective w
    have hdeg : G'.degree (φ' u) = (doubledCirculantGraph s').degree u := by
      rw [← (doubledCirculantGraph s').ncard_neighborSet, ← G'.ncard_neighborSet,
        ← φ'.image_neighborSet, Set.ncard_image_of_injective _ φ'.injective]
    rw [hdeg]
    exact hreg_dbl u
  · obtain ⟨u, rfl⟩ := φ'.surjective w
    obtain ⟨C', hCeul', hCav'⟩ := hmut_dbl u
    exact ⟨fun i ↦ (C' i).map φ'.toHom, fun i ↦ (hCeul' i).map_iso φ',
      fun i j hij ↦ (hCav' hij).map_iso φ'⟩

end CirculantDoubling

/-! ### 6-Regular and Degree `(n - 3)`/`(n - 4)` Bounds (`Eulerian.tex:883-905`) -/

section DegreeOrderCorollaries

/-- Every 6-regular doubly Eulerian graph has order at least `9` (`Eulerian.tex:883`). -/
theorem order_ge_nine_of_isRegularOfDegree_six_isDoublyEulerian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 6)
    (hdoub : G.IsDoublyEulerian) : 9 ≤ Fintype.card V := by
  have : Nonempty V := hdoub.1.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  rw [hreg v] at hlt
  have hne : G.edgeFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
    exact ⟨s(v, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
  have h2 : 2 ≤ G.avoidanceIndex := hdoub.two_le_avoidanceIndex hne
  by_cases h7 : Fintype.card V = 7
  · have hmax : G.maxDegree = Fintype.card V - 1 := by rw [hreg.maxDegree_eq, h7]
    have h1 := avoidanceIndex_eq_one_of_maxDegree_eq_card_sub_one hdoub.1 hne hmax
    omega
  · by_cases h8 : Fintype.card V = 8
    · have hmax : G.maxDegree ≤ Fintype.card V - 2 := by rw [hreg.maxDegree_eq, h8]
      have hle := avoidanceIndex_le_card_sub_maxDegree_sub_one hdoub.1 hne hmax
      rw [hreg.maxDegree_eq, h8] at hle
      omega
    · omega

/-- Every 6-regular Eulerian graph of order `9` has avoidance index at most `2`
(`Eulerian.tex:883`). -/
theorem avoidanceIndex_le_two_of_order_nine_isRegularOfDegree_six {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 9)
    (hreg : G.IsRegularOfDegree 6) (heul : G.IsEulerianGraph) : G.avoidanceIndex ≤ 2 := by
  have : Nonempty V := heul.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
  have hne : G.edgeFinset.Nonempty := ⟨s(v, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
  have hmax : G.maxDegree ≤ Fintype.card V - 2 := by rw [hreg.maxDegree_eq, hcard]; omega
  have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
  rw [hreg.maxDegree_eq, hcard] at h
  omega

/-- Every 6-regular Eulerian graph of order `10` has avoidance index at most `3`
(`Eulerian.tex:885`). -/
theorem avoidanceIndex_le_three_of_order_ten_isRegularOfDegree_six {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 10)
    (hreg : G.IsRegularOfDegree 6) (heul : G.IsEulerianGraph) : G.avoidanceIndex ≤ 3 := by
  have : Nonempty V := heul.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
  have hne : G.edgeFinset.Nonempty := ⟨s(v, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
  have hmax : G.maxDegree ≤ Fintype.card V - 2 := by rw [hreg.maxDegree_eq, hcard]; omega
  have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
  rw [hreg.maxDegree_eq, hcard] at h
  omega

/-- Every `(n - 3)`-regular Eulerian graph of odd order `n ≥ 5` has avoidance index at most `2`
(`Eulerian.tex:901`). -/
theorem avoidanceIndex_le_two_of_regular_sub_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree (Fintype.card V - 3)) (heul : G.IsEulerianGraph) :
    G.avoidanceIndex ≤ 2 := by
  have : Nonempty V := heul.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
  have hne : G.edgeFinset.Nonempty := ⟨s(v, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
  have hmax : G.maxDegree ≤ Fintype.card V - 2 := by rw [hreg.maxDegree_eq]; omega
  have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
  rw [hreg.maxDegree_eq] at h
  omega

/-- Every `(n - 4)`-regular Eulerian graph of even order `n ≥ 6` has avoidance index at most `3`
(`Eulerian.tex:905`). -/
theorem avoidanceIndex_le_three_of_regular_sub_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h6 : 6 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree (Fintype.card V - 4)) (heul : G.IsEulerianGraph) :
    G.avoidanceIndex ≤ 3 := by
  have : Nonempty V := heul.connected.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
  have hne : G.edgeFinset.Nonempty := ⟨s(v, w), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
  have hmax : G.maxDegree ≤ Fintype.card V - 2 := by rw [hreg.maxDegree_eq]; omega
  have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
  rw [hreg.maxDegree_eq] at h
  omega

end DegreeOrderCorollaries

/-! ### Section 6: Open Conjecture `prob:Kstar` and $\Lambda(a, b, c)$ Parity -/

section SectionSix

/-- **Problem `prob:Kstar` (`Eulerian.tex:910-912`)**: conjecture that the crown graph
$K^*_{2r+1,2r+1}$ (`crownGraph (2 * r + 1)`) has avoidance index `2 * r` for all `r ≥ 2`. -/
@[expose] def CrownAvoidanceConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → (crownGraph (2 * r + 1)).avoidanceIndex = 2 * r

theorem crownAvoidanceConjecture_def :
    CrownAvoidanceConjecture =
      (∀ r : ℕ, 2 ≤ r → (crownGraph (2 * r + 1)).avoidanceIndex = 2 * r) :=
  rfl

/-- Verified base cases `r = 2` ($K^*_{5,5}$) and `r = 3` ($K^*_{7,7}$) of
`CrownAvoidanceConjecture` (`Eulerian.tex:801-825`). -/
theorem crownAvoidanceConjecture_base_cases :
    (crownGraph (2 * 2 + 1)).avoidanceIndex = 2 * 2 ∧
    (crownGraph (2 * 3 + 1)).avoidanceIndex = 2 * 3 :=
  ⟨avoidanceIndex_crownGraph_five, avoidanceIndex_crownGraph_seven⟩

/-- Every finite bipartite Eulerian graph has an even number of edges (`Eulerian.tex:925`). -/
theorem odd_bipartite_isEulerian_even_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (heul : G.IsEulerianGraph) : Even G.edgeFinset.card := by
  classical
  obtain ⟨col⟩ := hbip
  let A : Finset V := Finset.univ.filter fun v ↦ col v = 0
  have hsum : G.edgeFinset.card = ∑ v ∈ A, G.degree v := by
    have hdeg_sum : ∑ v ∈ A, G.degree v =
        ∑ v ∈ A, ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, Finset.card_filter]
    rw [hdeg_sum, Finset.sum_comm]
    calc G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 := by simp
      _ = ∑ e ∈ G.edgeFinset, ∑ v ∈ A, if v ∈ e then 1 else 0 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with | _ x y =>
            have hadj : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
            have hcol : col x ≠ col y := col.valid hadj
            have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
            let w : V := if col x = 0 then x else y
            have hwA : w ∈ A := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, w]
              rcases h2 (col x) with hx0 | hx1 <;> rcases h2 (col y) with hy0 | hy1
              · exact absurd (hx0.trans hy0.symm) hcol
              · simp [hx0]
              · simp [hx1, hy0]
              · exact absurd (hx1.trans hy1.symm) hcol
            have hw_e : w ∈ s(x, y) := by
              dsimp only [w]
              split_ifs
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
            have hfilt : A.filter (fun v ↦ v ∈ s(x, y)) = {w} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hvA, hve⟩
                have hv0 : col v = 0 := (Finset.mem_filter.mp hvA).2
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · simp [w, hv0]
                · by_cases hx0 : col x = 0
                  · exact absurd (hx0.trans hv0.symm) hcol
                  · simp [w, hx0]
              · rintro rfl
                exact ⟨hwA, hw_e⟩
            rw [← Finset.card_filter, hfilt, Finset.card_singleton]
  rw [hsum]
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (heul.even_degree a).add ih

/-- No finite bipartite Eulerian graph of odd order can have edge excess `2`
(`Eulerian.tex:925`). -/
theorem odd_bipartite_isEulerian_edgeExcess_ne_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (heul : G.IsEulerianGraph) (hodd : Odd (Fintype.card V)) : G.edgeExcess ≠ 2 := by
  intro h2
  have hcardE : G.edgeFinset.card = Fintype.card V + 2 := by
    rw [edgeExcess_def] at h2; omega
  obtain ⟨k, hk⟩ := odd_bipartite_isEulerian_even_card_edgeFinset hbip heul
  obtain ⟨m, hm⟩ := hodd
  omega

/-- Any finite bipartite doubly Eulerian graph of odd order (with at least one edge) must have edge
excess at least `3` (`Eulerian.tex:925`, attained at order `9` by `fig:n9e12`). -/
theorem odd_bipartite_isDoublyEulerian_three_le_edgeExcess {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hdoub : G.IsDoublyEulerian) (hne : G.edgeFinset.Nonempty) (hodd : Odd (Fintype.card V)) :
    3 ≤ G.edgeExcess := by
  have heul := hdoub.1
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    have hiso : ¬ G.IsIsolated v := by
      intro hiso
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
        obtain ⟨q⟩ := heul.connected.preconnected v a
        cases q with
        | nil => exact hiso b hadj
        | cons h _ => exact hiso _ h
    have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr
      (exists_adj_iff_not_isIsolated.mpr hiso)
    obtain ⟨k, hk⟩ := heul.even_degree v
    omega
  have hsum2 : 2 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg2 v
  have h0_le : 0 ≤ G.edgeExcess := by rw [edgeExcess_def]; omega
  have hne0 : G.edgeExcess ≠ 0 := fun h0 ↦
    (excess_zero_eulerian_structure heul h0).2.2.2 hdoub
  have hne1 : G.edgeExcess ≠ 1 := fun h1 ↦
    (excess_one_eulerian_structure heul h1).2 hdoub
  have hne2 : G.edgeExcess ≠ 2 :=
    odd_bipartite_isEulerian_edgeExcess_ne_two hbip heul hodd
  omega

theorem lambdaGraph_adj {a b c : ℕ} {x y : Fin (a + b + c + 3)} :
    (lambdaGraph a b c).Adj x y ↔
      (cycleGraph (a + b + c + 3)).Adj x y ∨
        ((s(x, y) = s((⟨0, by omega⟩ : Fin (a + b + c + 3)), ⟨a + 1, by omega⟩) ∨
          s(x, y) = s((⟨a + 1, by omega⟩ : Fin (a + b + c + 3)), ⟨a + b + 2, by omega⟩) ∨
          s(x, y) = s((⟨a + b + 2, by omega⟩ : Fin (a + b + c + 3)), ⟨0, by omega⟩)) ∧
          x ≠ y) := by
  rw [lambdaGraph_def]
  simp only [sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Scoped decidability instance for `(lambdaGraph a b c).Adj`. -/
scoped instance instDecidableRelLambdaGraphAdj (a b c : ℕ) :
    DecidableRel (lambdaGraph a b c).Adj :=
  fun _ _ ↦ decidable_of_iff' _ lambdaGraph_adj

private lemma cycleGraph_adj_val_iff {m : ℕ} (hm : 3 ≤ m) (p q : Fin m) :
    (cycleGraph m).Adj p q ↔
      p.1 + 1 = q.1 ∨ q.1 + 1 = p.1 ∨
        (p.1 = 0 ∧ q.1 = m - 1) ∨ (q.1 = 0 ∧ p.1 = m - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  subst hk
  rw [cycleGraph_adj]
  have hsub : ∀ r s : Fin (k + 2),
      r - s = 1 ↔ s.1 + 1 = r.1 ∨ (s.1 = k + 1 ∧ r.1 = 0) := by
    intro r s
    rw [Fin.ext_iff, Fin.val_sub, Fin.val_one]
    have hr : r.1 < k + 2 := r.2
    have hs : s.1 < k + 2 := s.2
    by_cases hsr : s.1 ≤ r.1
    · have hsum : k + 2 - s.1 + r.1 = (r.1 - s.1) + (k + 2) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : r.1 < s.1 := Nat.lt_of_not_le hsr
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hsub p q, hsub q p]
  have : k + 2 - 1 = k + 1 := by omega
  rw [this]
  tauto

/-- Cyclic shift isomorphism `lambdaGraph a b c ≃g lambdaGraph b c a`, shifting vertex indices by
`-(a + 1)` modulo `a + b + c + 3`. -/
def lambdaGraph_shift_iso (a b c : ℕ) : lambdaGraph a b c ≃g lambdaGraph b c a :=
  let n := a + b + c + 3
  let n' := b + c + a + 3
  let e : Fin n ≃ Fin n' :=
    { toFun := fun x ↦ ⟨(x.1 + (b + c + 2)) % n', Nat.mod_lt _ (by omega)⟩
      invFun := fun y ↦ ⟨(y.1 + (a + 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x ↦ by
        apply Fin.ext
        change ((x.1 + (b + c + 2)) % n' + (a + 1)) % n = x.1
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨1, by omega⟩, ← Nat.add_mod,
          show x.1 + (b + c + 2) + (a + 1) = x.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt x.2]
      right_inv := fun y ↦ by
        apply Fin.ext
        change ((y.1 + (a + 1)) % n + (b + c + 2)) % n' = y.1
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨1, by omega⟩, ← Nat.add_mod,
          show y.1 + (a + 1) + (b + c + 2) = y.1 + n' by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt y.2] }
  have hc_adj : ∀ {x y : Fin n},
      (cycleGraph n).Adj x y ↔ (cycleGraph n').Adj (e x) (e y) := fun {x y} ↦ by
    have hn3 : 3 ≤ n := by omega
    have hn'3 : 3 ≤ n' := by omega
    have hcyc : ∀ (m : ℕ) (hm : 3 ≤ m) (p q : Fin m),
        (cycleGraph m).Adj p q ↔ (p.1 + 1) % m = q.1 ∨ (q.1 + 1) % m = p.1 := by
      intro m hm p q
      rw [cycleGraph_adj_val_iff hm]
      have hp : p.1 < m := p.2
      have hq : q.1 < m := q.2
      by_cases hp1 : p.1 + 1 < m <;> by_cases hq1 : q.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1]; omega
      · rw [Nat.mod_eq_of_lt hp1, show q.1 + 1 = m by omega, Nat.mod_self]; omega
      · rw [show p.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hq1]; omega
      · rw [show p.1 + 1 = m by omega, show q.1 + 1 = m by omega, Nat.mod_self]; omega
    rw [hcyc n hn3 x y, hcyc n' hn'3 (e x) (e y)]
    have hshift : ∀ z : Fin n,
        ((e z).1 + 1) % n' = (e ⟨(z.1 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 := fun z ↦ by
      dsimp [e]
      have hne : n = n' := by omega
      rw [← hne, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    have he_inj : ∀ p q : Fin n, (e p).1 = (e q).1 ↔ p.1 = q.1 := fun p q ↦ by
      rw [← Fin.ext_iff, e.injective.eq_iff, Fin.ext_iff]
    rw [hshift x, hshift y, he_inj, he_inj]
  { toEquiv := e
    map_rel_iff' := by
      intro x y
      rw [lambdaGraph_adj, lambdaGraph_adj]
      have hne_iff : x ≠ y ↔ e x ≠ e y := e.injective.ne_iff.symm
      have he0 : e ⟨0, by omega⟩ = ⟨b + c + 2, by omega⟩ := by
        apply Fin.ext; dsimp [e]; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hea : e ⟨a + 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp [e]
        rw [show a + 1 + (b + c + 2) = n' by omega, Nat.mod_self]
      have heb : e ⟨a + b + 2, by omega⟩ = ⟨b + 1, by omega⟩ := by
        apply Fin.ext; dsimp [e]
        rw [show a + b + 2 + (b + c + 2) = (b + 1) + n' by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have htri : (s(x, y) = s((⟨0, by omega⟩ : Fin n), ⟨a + 1, by omega⟩) ∨
            s(x, y) = s((⟨a + 1, by omega⟩ : Fin n), ⟨a + b + 2, by omega⟩) ∨
            s(x, y) = s((⟨a + b + 2, by omega⟩ : Fin n), ⟨0, by omega⟩)) ↔
          (s(e x, e y) = s((⟨0, by omega⟩ : Fin n'), ⟨b + 1, by omega⟩) ∨
            s(e x, e y) = s((⟨b + 1, by omega⟩ : Fin n'), ⟨b + c + 2, by omega⟩) ∨
            s(e x, e y) = s((⟨b + c + 2, by omega⟩ : Fin n'), ⟨0, by omega⟩)) := by
        have hmap_pair : ∀ p q : Fin n, s(x, y) = s(p, q) ↔ s(e x, e y) = s(e p, e q) := by
          intro p q
          rw [Sym2.eq_iff, Sym2.eq_iff, e.injective.eq_iff, e.injective.eq_iff,
            e.injective.eq_iff, e.injective.eq_iff]
        rw [hmap_pair ⟨0, by omega⟩ ⟨a + 1, by omega⟩,
          hmap_pair ⟨a + 1, by omega⟩ ⟨a + b + 2, by omega⟩,
          hmap_pair ⟨a + b + 2, by omega⟩ ⟨0, by omega⟩,
          he0, hea, heb]
        tauto
      rw [← hc_adj, htri, hne_iff] }

/-- When `1 ≤ a`, `1 ≤ b`, and `1 ≤ c`, `lambdaGraph a b c` is Eulerian (connected, with degree `4`
at `{0, a + 1, a + b + 2}` and degree `2` elsewhere). -/
theorem lambdaGraph_isEulerianGraph {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (lambdaGraph a b c).IsEulerianGraph := by
  let n := a + b + c + 3
  let G := lambdaGraph a b c
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨a + 1, by omega⟩
  let w : Fin n := ⟨a + b + 2, by omega⟩
  let tri : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(u, v), s(v, w), s(w, u)}
  have htri_adj : ∀ x y : Fin n, tri.Adj x y ↔
      (s(x, y) = s(u, v) ∨ s(x, y) = s(v, w) ∨ s(x, y) = s(w, u)) ∧ x ≠ y := by
    intro x y
    simp only [tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  let : DecidableRel tri.Adj := fun _ _ ↦ decidable_of_iff' _ (htri_adj _ _)
  have hle : cycleGraph n ≤ G := fun _ _ h ↦ lambdaGraph_adj.mpr (Or.inl h)
  have hconn : G.Connected := by
    have hcyc_conn : (cycleGraph n).Connected := by
      change (cycleGraph (a + b + c + 2 + 1)).Connected
      exact connected_cycleGraph_add_one
    exact Connected.mk fun x y ↦ (hcyc_conn.preconnected x y).mono hle
  have hdisj : ∀ x : Fin n, Disjoint ((cycleGraph n).neighborFinset x) (tri.neighborFinset x) := by
    intro x
    rw [Finset.disjoint_left]
    intro y hyc hyt
    rw [mem_neighborFinset, cycleGraph_adj_val_iff (by omega)] at hyc
    rw [mem_neighborFinset, htri_adj] at hyt
    rcases hyt with ⟨h | h | h, _⟩
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [u, v] at hyc <;> omega
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [v, w] at hyc <;> omega
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [w, u] at hyc <;> omega
  have hnb_union : ∀ x : Fin n,
      G.neighborFinset x = (cycleGraph n).neighborFinset x ∪ tri.neighborFinset x := by
    intro x
    ext y
    simp only [mem_neighborFinset, Finset.mem_union, G, lambdaGraph_adj]
    rw [htri_adj x y]
  have hcyc_deg : ∀ x : Fin n, (cycleGraph n).degree x = 2 := fun x ↦ by
    change (cycleGraph (a + b + c + 3)).degree x = 2
    exact cycleGraph_degree_three_le
  have huv : u ≠ v := Fin.ext_iff.not.mpr (by dsimp [u, v]; omega)
  have hvw : v ≠ w := Fin.ext_iff.not.mpr (by dsimp [v, w]; omega)
  have hwu : w ≠ u := Fin.ext_iff.not.mpr (by dsimp [w, u]; omega)
  have htri_deg : ∀ x : Fin n, Even (tri.degree x) := fun x ↦ by
    have hcard_eq : ∀ {p q : Fin n} (hpq : p ≠ q),
        tri.neighborFinset x = {p, q} → tri.degree x = 2 := fun hpq heq ↦ by
      rw [← card_neighborFinset_eq_degree, heq, Finset.card_pair hpq]
    by_cases hxu : x = u
    · subst hxu
      refine ⟨1, hcard_eq hvw ?_⟩
      ext y
      rw [mem_neighborFinset, htri_adj, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h2 | h3, hne⟩
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inl rfl
          · exact absurd h' huv
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h', _⟩ | ⟨h', _⟩
          · exact absurd h' huv
          · exact absurd h' hwu.symm
        · rw [Sym2.eq_iff] at h3
          rcases h3 with ⟨h', _⟩ | ⟨_, rfl⟩
          · exact absurd h' hwu.symm
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, huv⟩
        · exact ⟨Or.inr (Or.inr Sym2.eq_swap), hwu.symm⟩
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨1, hcard_eq hwu ?_⟩
        ext y
        rw [mem_neighborFinset, htri_adj, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h2 | h3, hne⟩
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h', _⟩ | ⟨_, rfl⟩
            · exact absurd h' huv.symm
            · exact Or.inr rfl
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨_, rfl⟩ | ⟨h', _⟩
            · exact Or.inl rfl
            · exact absurd h' hvw
          · rw [Sym2.eq_iff] at h3
            rcases h3 with ⟨h', _⟩ | ⟨h', _⟩
            · exact absurd h' hvw
            · exact absurd h' huv.symm
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hvw⟩
          · exact ⟨Or.inl Sym2.eq_swap, huv.symm⟩
      · by_cases hxw : x = w
        · subst hxw
          refine ⟨1, hcard_eq huv ?_⟩
          ext y
          rw [mem_neighborFinset, htri_adj, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h2 | h3, hne⟩
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd h' hwu
              · exact absurd h' hvw.symm
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h', _⟩ | ⟨_, rfl⟩
              · exact absurd h' hvw.symm
              · exact Or.inr rfl
            · rw [Sym2.eq_iff] at h3
              rcases h3 with ⟨_, rfl⟩ | ⟨h', _⟩
              · exact Or.inl rfl
              · exact absurd h' hwu
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), hwu⟩
            · exact ⟨Or.inr (Or.inl Sym2.eq_swap), hvw.symm⟩
        · refine ⟨0, ?_⟩
          have hemp : tri.neighborFinset x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            rw [mem_neighborFinset, htri_adj] at hy
            rcases hy.1 with h1 | h2 | h3
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxu h'; exact hxv h']
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxv h'; exact hxw h']
            · rw [Sym2.eq_iff] at h3
              rcases h3 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxw h'; exact hxu h']
          rw [← card_neighborFinset_eq_degree, hemp, Finset.card_empty]
  refine isEulerianGraph_iff.mpr ⟨hconn, fun x ↦ ?_⟩
  rw [← card_neighborFinset_eq_degree, hnb_union x, Finset.card_union_of_disjoint (hdisj x),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hcyc_deg x]
  obtain ⟨m, hm⟩ := htri_deg x
  exact ⟨m + 1, by omega⟩

private lemma lambdaGraph_not_isDoublyEulerian_of_odd_fst {a b c : ℕ} (ha : Odd a) :
    ¬ (lambdaGraph a b c).IsDoublyEulerian := by
  obtain ⟨k, hk⟩ := ha
  let n := a + b + c + 3
  let G := lambdaGraph a b c
  let m : Fin n := ⟨k + 1, by omega⟩
  have hpath_nb : ∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ a → ∀ y : Fin n,
      G.Adj i y ↔ y.1 + 1 = i.1 ∨ i.1 + 1 = y.1 := by
    intro i hi1 hia y
    dsimp only [G]
    rw [lambdaGraph_adj]
    constructor
    · rintro (hc | ⟨h | h | h, _⟩)
      · rw [cycleGraph_adj_val_iff (by omega)] at hc
        rcases hc with h1 | h2 | ⟨h0, _⟩ | ⟨_, h0⟩ <;>
          [exact Or.inr h1; exact Or.inl h2; omega; omega]
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [exact absurd (congrArg Fin.val h0) (by dsimp; omega);
           exact absurd (congrArg Fin.val h0) (by dsimp; omega)]
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [exact absurd (congrArg Fin.val h0) (by dsimp; omega);
           exact absurd (congrArg Fin.val h0) (by dsimp; omega)]
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [exact absurd (congrArg Fin.val h0) (by dsimp; omega);
           exact absurd (congrArg Fin.val h0) (by dsimp; omega)]
    · intro hy
      left
      rw [cycleGraph_adj_val_iff (by omega)]
      rcases hy with hy1 | hy2
      · exact Or.inr (Or.inl hy1)
      · exact Or.inl hy2
  intro hdoub
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 m
  have hlen_ge : n ≤ G.edgeFinset.card := by
    have hsub : (cycleGraph n).edgeFinset ⊆ G.edgeFinset := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact lambdaGraph_adj.mpr (Or.inl he)
    have hcard_cyc : 2 * (cycleGraph n).edgeFinset.card = 2 * n := by
      rw [← sum_degrees_eq_twice_card_edges]
      have hdeg : ∀ x : Fin n, (cycleGraph n).degree x = 2 := fun x ↦ by
        change (cycleGraph (a + b + c + 3)).degree x = 2
        exact cycleGraph_degree_three_le
      rw [Finset.sum_congr rfl (fun x _ ↦ hdeg x), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    have hle := Finset.card_le_card hsub
    omega
  have hC1_len : k + 1 < C₁.length := by
    rw [h1.length_eq_card_edgeFinset]
    change k + 1 < G.edgeFinset.card
    omega
  have hC2_len : k + 1 < C₂.length := by rw [← hav.1]; exact hC1_len
  have hwalk_down : ∀ {C : G.Walk m m}, C.IsEulerian → k + 1 < C.length →
      C.getVert 1 = ⟨k, by omega⟩ →
      ∀ (t : ℕ) (ht : t ≤ k + 1), C.getVert t = ⟨k + 1 - t, by omega⟩ := by
    intro C hC hlen hstep1 t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases t with _ | t'
      · simp [m]
      · rcases t' with _ | t''
        · exact hstep1
        · have hprev : C.getVert t'' = ⟨k + 1 - t'', by omega⟩ := ih t'' (by omega) (by omega)
          have hcur : C.getVert (t'' + 1) = ⟨k + 1 - (t'' + 1), by omega⟩ :=
            ih (t'' + 1) (by omega) (by omega)
          have hprev_val : (C.getVert t'').1 = k + 1 - t'' := by rw [hprev]
          have hcur_val : (C.getVert (t'' + 1)).1 = k + 1 - (t'' + 1) := by rw [hcur]
          have hadj_next : G.Adj (C.getVert (t'' + 1)) (C.getVert (t'' + 2)) :=
            C.adj_getVert_succ (i := t'' + 1) (by omega)
          have hcur1 : 1 ≤ (C.getVert (t'' + 1)).1 := by omega
          have hcur_a : (C.getVert (t'' + 1)).1 ≤ a := by omega
          rcases (hpath_nb _ hcur1 hcur_a _).mp hadj_next with hlt | hgt
          · apply Fin.ext
            change (C.getVert (t'' + 2)).1 = k + 1 - (t'' + 2)
            omega
          · exfalso
            have hnext_eq : C.getVert (t'' + 2) = C.getVert t'' := by
              apply Fin.ext
              omega
            have hnd := List.nodup_iff_injective_getElem.mp hC.isTrail.edges_nodup
            have hi_e : t'' < C.edges.length := by rw [Walk.length_edges]; omega
            have hj_e : t'' + 1 < C.edges.length := by rw [Walk.length_edges]; omega
            have hget : C.edges[(⟨t'', hi_e⟩ : Fin C.edges.length)] =
                C.edges[(⟨t'' + 1, hj_e⟩ : Fin C.edges.length)] := by
              change C.edges[t'']'hi_e = C.edges[t'' + 1]'hj_e
              rw [Walk.getElem_edges hi_e, Walk.getElem_edges hj_e, hnext_eq, Sym2.eq_swap]
            have hinj := congrArg Fin.val (hnd hget)
            dsimp at hinj
            omega
  have hwalk_up : ∀ {C : G.Walk m m}, C.IsEulerian → k + 1 < C.length →
      C.getVert 1 = ⟨k + 2, by omega⟩ →
      ∀ (t : ℕ) (ht : t ≤ k + 1), C.getVert t = ⟨k + 1 + t, by omega⟩ := by
    intro C hC hlen hstep1 t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases t with _ | t'
      · simp [m]
      · rcases t' with _ | t''
        · exact hstep1
        · have hprev : C.getVert t'' = ⟨k + 1 + t'', by omega⟩ := ih t'' (by omega) (by omega)
          have hcur : C.getVert (t'' + 1) = ⟨k + 1 + (t'' + 1), by omega⟩ :=
            ih (t'' + 1) (by omega) (by omega)
          have hprev_val : (C.getVert t'').1 = k + 1 + t'' := by rw [hprev]
          have hcur_val : (C.getVert (t'' + 1)).1 = k + 1 + (t'' + 1) := by rw [hcur]
          have hadj_next : G.Adj (C.getVert (t'' + 1)) (C.getVert (t'' + 2)) :=
            C.adj_getVert_succ (i := t'' + 1) (by omega)
          have hcur1 : 1 ≤ (C.getVert (t'' + 1)).1 := by omega
          have hcur_a : (C.getVert (t'' + 1)).1 ≤ a := by omega
          rcases (hpath_nb _ hcur1 hcur_a _).mp hadj_next with hlt | hgt
          · exfalso
            have hnext_eq : C.getVert (t'' + 2) = C.getVert t'' := by
              apply Fin.ext
              omega
            have hnd := List.nodup_iff_injective_getElem.mp hC.isTrail.edges_nodup
            have hi_e : t'' < C.edges.length := by rw [Walk.length_edges]; omega
            have hj_e : t'' + 1 < C.edges.length := by rw [Walk.length_edges]; omega
            have hget : C.edges[(⟨t'', hi_e⟩ : Fin C.edges.length)] =
                C.edges[(⟨t'' + 1, hj_e⟩ : Fin C.edges.length)] := by
              change C.edges[t'']'hi_e = C.edges[t'' + 1]'hj_e
              rw [Walk.getElem_edges hi_e, Walk.getElem_edges hj_e, hnext_eq, Sym2.eq_swap]
            have hinj := congrArg Fin.val (hnd hget)
            dsimp at hinj
            omega
          · apply Fin.ext
            change (C.getVert (t'' + 2)).1 = k + 1 + (t'' + 2)
            omega
  have hm1 : 1 ≤ m.1 := by dsimp [m]; omega
  have hma : m.1 ≤ a := by dsimp [m]; omega
  have h1_adj : G.Adj m (C₁.getVert 1) := by
    simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
  have h2_adj : G.Adj m (C₂.getVert 1) := by
    simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
  have h1_nb : C₁.getVert 1 = ⟨k, by omega⟩ ∨ C₁.getVert 1 = ⟨k + 2, by omega⟩ := by
    rcases (hpath_nb m hm1 hma _).mp h1_adj with hlt | hgt
    · left; apply Fin.ext; dsimp [m] at hlt ⊢; omega
    · right; apply Fin.ext; dsimp [m] at hgt ⊢; omega
  have h2_nb : C₂.getVert 1 = ⟨k, by omega⟩ ∨ C₂.getVert 1 = ⟨k + 2, by omega⟩ := by
    rcases (hpath_nb m hm1 hma _).mp h2_adj with hlt | hgt
    · left; apply Fin.ext; dsimp [m] at hlt ⊢; omega
    · right; apply Fin.ext; dsimp [m] at hgt ⊢; omega
  have hne_1 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav.2 1 le_rfl (by omega)).1
  have huv_adj : G.Adj ⟨0, by omega⟩ ⟨a + 1, by omega⟩ :=
    lambdaGraph_adj.mpr (Or.inr ⟨Or.inl rfl, Fin.ext_iff.not.mpr (by dsimp; omega)⟩)
  have hav_end := (hav.2 (k + 1) (by omega) (by omega)).2
  rcases h1_nb with h1k | h1k2 <;> rcases h2_nb with h2k | h2k2
  · exact hne_1 (h1k.trans h2k.symm)
  · have hc1 := hwalk_down h1 hC1_len h1k (k + 1) le_rfl
    have hc2 := hwalk_up h2 hC2_len h2k2 (k + 1) le_rfl
    have h0_eq : (⟨k + 1 - (k + 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp
    have ha1_eq : (⟨k + 1 + (k + 1), by omega⟩ : Fin n) = ⟨a + 1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hc1, hc2, h0_eq, ha1_eq] at hav_end
    exact hav_end huv_adj
  · have hc1 := hwalk_up h1 hC1_len h1k2 (k + 1) le_rfl
    have hc2 := hwalk_down h2 hC2_len h2k (k + 1) le_rfl
    have h0_eq : (⟨k + 1 - (k + 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp
    have ha1_eq : (⟨k + 1 + (k + 1), by omega⟩ : Fin n) = ⟨a + 1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hc1, hc2, h0_eq, ha1_eq] at hav_end
    exact hav_end huv_adj.symm
  · exact hne_1 (h1k2.trans h2k2.symm)

/-- **Section 6 (`Eulerian.tex:935`)**: `lambdaGraph a b c` is not doubly Eulerian whenever any of
`a`, `b`, or `c` is odd. -/
theorem lambdaGraph_not_isDoublyEulerian_of_odd {a b c : ℕ} (hodd : Odd a ∨ Odd b ∨ Odd c) :
    ¬ (lambdaGraph a b c).IsDoublyEulerian := by
  rcases hodd with ha | hb | hc
  · exact lambdaGraph_not_isDoublyEulerian_of_odd_fst ha
  · intro hd
    exact lambdaGraph_not_isDoublyEulerian_of_odd_fst hb
      ((lambdaGraph_shift_iso a b c).isDoublyEulerian_iff.mp hd)
  · intro hd
    let φ : lambdaGraph a b c ≃g lambdaGraph c a b :=
      (lambdaGraph_shift_iso a b c).trans (lambdaGraph_shift_iso b c a)
    exact lambdaGraph_not_isDoublyEulerian_of_odd_fst hc (φ.isDoublyEulerian_iff.mp hd)

/-- When `1 ≤ a`, `1 ≤ b`, `1 ≤ c`, and at least one of `a, b, c` is odd, `lambdaGraph a b c` has
avoidance index `1`. -/
theorem lambdaGraph_avoidanceIndex_eq_one {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hodd : Odd a ∨ Odd b ∨ Odd c) : (lambdaGraph a b c).avoidanceIndex = 1 := by
  have heul := lambdaGraph_isEulerianGraph ha hb hc
  have hne : (lambdaGraph a b c).edgeFinset.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨a + 1, by omega⟩), mem_edgeFinset.mpr
      ((lambdaGraph a b c).mem_edgeSet.mpr
        (lambdaGraph_adj.mpr (Or.inr ⟨Or.inl rfl, Fin.ext_iff.not.mpr (by dsimp; omega)⟩)))⟩
  have h1 := one_le_avoidanceIndex heul hne
  have hnot := lambdaGraph_not_isDoublyEulerian_of_odd hodd
  have hlt2 : ¬ 2 ≤ (lambdaGraph a b c).avoidanceIndex := fun h2 ↦
    hnot ((isDoublyEulerian_iff_two_le_avoidanceIndex hne).mpr ⟨heul, h2⟩)
  omega

end SectionSix

end Papers.arxiv_2304_11021
