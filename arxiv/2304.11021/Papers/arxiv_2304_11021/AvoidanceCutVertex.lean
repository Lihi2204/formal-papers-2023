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
public import Papers.arxiv_2304_11021.AvoidanceSaturation
public import Papers.arxiv_2304_11021.MaximalBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut-Vertex 4-Regular Lemma, `fig:n12ind1`, and Small Witnesses (`arXiv:2304.11021`)

This module formalizes the cut-vertex 4-regular splitting criterion, the order-12 non-doubly-
Eulerian exception `order12FourRegInd1` (`fig:n12ind1`), and the small 4-regular non-doubly-
Eulerian graphs (`6 ≤ n ≤ 10`) from Section 5 (`sec:index`) of G. Erskine, T. Griggs, R. Lewis,
and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`):

1. **Cut-vertex 4-regular splitting lemma and `fig:n12ind1`**:
   - `cut_vertex_four_reg_split`, `cut_vertex_not_doubly_eq`, and `cut_vertex_not_doubly_adj_two`
     formalize the cut-vertex block-traversal argument for 4-regular graphs, together with the
     degree-sum formula `two_mul_card_edgeSide_eq_sum_degree_add_cut`.
   - `order12FourRegInd1_not_isDoublyEulerian` and `order12FourRegInd1_avoidanceIndex_eq_one`
     verify that `order12FourRegInd1` (`fig:n12ind1`) has avoidance index `1`.
2. **Small 4-regular Eulerian graphs not doubly Eulerian (`n = 6, 7, 9, 10`)**:
   - `fourRegSix` ($K_{2,2,2}$), `fourRegSeven`, `fourRegNine`, and `fourRegTen`, proved regular of
     degree `4`, Eulerian, and not doubly Eulerian (`fourRegSix_spec`..`fourRegTen_spec`).

## Main declarations

- `Papers.arxiv_2304_11021.edgeSide`,
  `Papers.arxiv_2304_11021.two_mul_card_edgeSide_eq_sum_degree_add_cut`,
  `Papers.arxiv_2304_11021.cut_vertex_four_reg_split`,
  `Papers.arxiv_2304_11021.cut_vertex_not_doubly_eq`,
  `Papers.arxiv_2304_11021.cut_vertex_not_doubly_adj_two`
- `Papers.arxiv_2304_11021.order12FourRegInd1_not_isDoublyEulerian`,
  `Papers.arxiv_2304_11021.order12FourRegInd1_avoidanceIndex_eq_one`
- `Papers.arxiv_2304_11021.fourRegSix`, `Papers.arxiv_2304_11021.fourRegSeven`,
  `Papers.arxiv_2304_11021.fourRegNine`, `Papers.arxiv_2304_11021.fourRegTen`
- `Papers.arxiv_2304_11021.fourRegSix_spec`, `Papers.arxiv_2304_11021.fourRegSeven_spec`,
  `Papers.arxiv_2304_11021.fourRegNine_spec`, `Papers.arxiv_2304_11021.fourRegTen_spec`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `fig:n12ind1` (`Eulerian.tex:863-870`), `thm:4regind1` (`Eulerian.tex:872-879`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Cut-Vertex 4-Regular Splitting Lemma and `fig:n12ind1` -/

section CutVertexFourRegular

/-- Edges of `G` having at least one endpoint in `S`. -/
@[expose] def edgeSide {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∃ a ∈ S, a ∈ e)

private lemma edgeSide_partition {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {A B : Finset V} (hdisj : Disjoint A B)
    (hcover : ∀ x : V, x = v₀ ∨ x ∈ A ∨ x ∈ B) (hnadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    Disjoint (edgeSide G A) (edgeSide G B) ∧
      edgeSide G A ∪ edgeSide G B = G.edgeFinset := by
  refine ⟨Finset.disjoint_left.mpr fun e heA heB ↦ ?_, ?_⟩
  · obtain ⟨heE, a, haA, hae⟩ := Finset.mem_filter.mp heA
    obtain ⟨_, b, hbB, hbe⟩ := Finset.mem_filter.mp heB
    have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)
    induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp heE)
      rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hbe with rfl | rfl
      · exact hab rfl
      · exact hnadj a haA b hbB hadj
      · exact hnadj a haA b hbB hadj.symm
      · exact hab rfl
  · ext e
    simp only [edgeSide, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h]
    · intro heE
      induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := G.ne_of_adj (G.mem_edgeSet.mp (mem_edgeFinset.mp heE))
        rcases hcover x with rfl | hxA | hxB
        · rcases hcover y with rfl | hyA | hyB
          · exact absurd rfl hxy
          · exact Or.inl ⟨heE, y, hyA, Sym2.mem_mk_right _ _⟩
          · exact Or.inr ⟨heE, y, hyB, Sym2.mem_mk_right _ _⟩
        · exact Or.inl ⟨heE, x, hxA, Sym2.mem_mk_left _ _⟩
        · exact Or.inr ⟨heE, x, hxB, Sym2.mem_mk_left _ _⟩

/-- Double-counting edge incidences on a cut-separated side `S` (`v₀ ∉ S`, no edges between `S`
and `(insert v₀ S)ᶜ`): `2 * (edgeSide G S).card = (∑ s ∈ S, G.degree s) + #{s ∈ S | G.Adj v₀ s}`.
-/
theorem two_mul_card_edgeSide_eq_sum_degree_add_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {S : Finset V} (hv₀ : v₀ ∉ S)
    (hsep : ∀ s ∈ S, ∀ w : V, G.Adj s w → w = v₀ ∨ w ∈ S) :
    2 * (edgeSide G S).card =
      (∑ s ∈ S, G.degree s) + (S.filter (G.Adj v₀ ·)).card := by
  let E_in := (edgeSide G S).filter (fun e ↦ v₀ ∉ e)
  let E_cut := (edgeSide G S).filter (fun e ↦ v₀ ∈ e)
  have hpart_e : (edgeSide G S).card = E_in.card + E_cut.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun e ↦ v₀ ∈ e) (s := edgeSide G S)]
    ring
  have hcut_card : E_cut.card = (S.filter (G.Adj v₀ ·)).card := by
    symm
    refine Finset.card_bij (fun s _ ↦ s(v₀, s)) (fun s hs ↦ ?_)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun e he ↦ ?_)
    · obtain ⟨hsS, hadj⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), s, hsS, Sym2.mem_mk_right _ _⟩,
         Sym2.mem_mk_left _ _⟩
    · obtain ⟨hs₁_mem, _⟩ := Finset.mem_filter.mp hs₁
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
      · rfl
      · exact absurd (h2 ▸ hs₁_mem) hv₀
    · obtain ⟨heS, hv₀e⟩ := Finset.mem_filter.mp he
      obtain ⟨heG, s, hsS, hse⟩ := Finset.mem_filter.mp heS
      have hne : v₀ ≠ s := fun h ↦ hv₀ (h ▸ hsS)
      have heq : s(v₀, s) = e := by
        induction e using Sym2.ind with | _ x y =>
          rcases Sym2.mem_iff.mp hv₀e with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hse with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      have hadj : G.Adj v₀ s := by
        rw [← G.mem_edgeSet, ← mem_edgeFinset]
        exact heq ▸ heG
      exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hadj⟩, heq⟩
  let pairs := (S ×ˢ edgeSide G S).filter (fun p ↦ p.1 ∈ p.2)
  have hcnt1 : pairs.card = ∑ s ∈ S, G.degree s := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
    have hsub : G.edgeFinset.filter (s ∈ ·) = (edgeSide G S).filter (s ∈ ·) := by
      ext e
      simp only [edgeSide, Finset.mem_filter]
      exact ⟨fun ⟨he, hse⟩ ↦ ⟨⟨he, s, hs, hse⟩, hse⟩, fun ⟨⟨he, _⟩, hse⟩ ↦ ⟨he, hse⟩⟩
    rw [hsub, Finset.card_filter]
  have hcnt2 : pairs.card = 2 * E_in.card + E_cut.card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hsplit_e : ∀ e ∈ edgeSide G S,
        (∑ s ∈ S, if s ∈ e then 1 else 0) = if v₀ ∈ e then 1 else 2 := fun e he ↦ by
      obtain ⟨heG, a, haS, hae⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ x y =>
        have hadj : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp heG)
        have hxy : x ≠ y := hadj.ne
        have ha_eq : a = x ∨ a = y := Sym2.mem_iff.mp hae
        have hx_mem : x ∈ S ∨ x = v₀ := by
          rcases ha_eq with rfl | rfl
          · exact Or.inl haS
          · exact (hsep a haS x hadj.symm).symm
        have hy_mem : y ∈ S ∨ y = v₀ := by
          rcases ha_eq with rfl | rfl
          · exact (hsep a haS y hadj).symm
          · exact Or.inl haS
        have hsum_eq : (∑ s ∈ S, if s ∈ s(x, y) then 1 else 0) =
            (S.filter (· ∈ s(x, y))).card := by
          rw [Finset.card_filter]
        rw [hsum_eq]
        split_ifs with hv₀e
        · have hs_eq : S.filter (· ∈ s(x, y)) = {a} := by
            rcases Sym2.mem_iff.mp hv₀e with rfl | rfl
            · have hay : a = y := ha_eq.resolve_left fun h ↦ hv₀ (h ▸ haS)
              subst hay
              ext s
              simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
              exact ⟨fun ⟨hsS, h⟩ ↦ h.resolve_left (fun h' ↦ hv₀ (h' ▸ hsS)),
                fun h ↦ by subst h; exact ⟨haS, Or.inr rfl⟩⟩
            · have hax : a = x := ha_eq.resolve_right fun h ↦ hv₀ (h ▸ haS)
              subst hax
              ext s
              simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
              exact ⟨fun ⟨hsS, h⟩ ↦ h.resolve_right (fun h' ↦ hv₀ (h' ▸ hsS)),
                fun h ↦ by subst h; exact ⟨haS, Or.inl rfl⟩⟩
          rw [hs_eq, Finset.card_singleton]
        · have hxS : x ∈ S := hx_mem.resolve_right fun h ↦ hv₀e (h ▸ Sym2.mem_mk_left _ _)
          have hyS : y ∈ S := hy_mem.resolve_right fun h ↦ hv₀e (h ▸ Sym2.mem_mk_right _ _)
          have hs_eq : S.filter (· ∈ s(x, y)) = {x, y} := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (· ▸ hxS) (· ▸ hyS), h⟩⟩
          rw [hs_eq, Finset.card_pair hxy]
    rw [Finset.sum_congr rfl hsplit_e, Finset.sum_ite]
    simp [E_in, E_cut]
    ring
  omega

/-- **Cut-vertex 4-regular splitting lemma**: if `v₀` has degree `4` and separates nonempty edge
sides `A` and `B`, then any Eulerian circuit `C : G.Walk v₀ v₀` returns to `v₀` at a unique
interior step `t_v ∈ Finset.Ico 1 C.length`, staying wholly inside one side before `t_v` and wholly
inside the other side after `t_v`, so `t_v = (edgeSide G A).card` or `t_v = (edgeSide G B).card`.
-/
theorem cut_vertex_four_reg_split {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {A B : Finset V} (hv₀A : v₀ ∉ A) (hv₀B : v₀ ∉ B)
    (hdisj : Disjoint A B) (hcover : ∀ x : V, x = v₀ ∨ x ∈ A ∨ x ∈ B)
    (hnadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hdeg : G.degree v₀ = 4)
    (hmA : 0 < (edgeSide G A).card) (hmB : 0 < (edgeSide G B).card)
    {C : G.Walk v₀ v₀} (hC : C.IsEulerian) :
    ∃ t_v : ℕ, 1 < t_v ∧ t_v + 1 < C.length ∧ C.getVert t_v = v₀ ∧
      ((t_v = (edgeSide G A).card ∧
          (∀ k, 1 ≤ k → k < t_v → C.getVert k ∈ A) ∧
          (∀ k, t_v < k → k < C.length → C.getVert k ∈ B)) ∨
        (t_v = (edgeSide G B).card ∧
          (∀ k, 1 ≤ k → k < t_v → C.getVert k ∈ B) ∧
          (∀ k, t_v < k → k < C.length → C.getVert k ∈ A))) := by
  obtain ⟨hdisjE, hunionE⟩ := edgeSide_partition hdisj hcover hnadj
  have hcard_sum : (edgeSide G A).card + (edgeSide G B).card = G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisjE, hunionE]
  have hlen_eq : C.length = G.edgeFinset.card := hC.length_eq_card_edgeFinset
  have hpos : 0 < C.length := by omega
  have hcnt := two_mul_card_interior_getVert_add_two_eq_degree hC hpos
  rw [hdeg] at hcnt
  have hcard1 : ((Finset.Ico 1 C.length).filter (fun i ↦ C.getVert i = v₀)).card = 1 := by omega
  obtain ⟨t_v, htv_uniq⟩ := Finset.card_eq_one.mp hcard1
  have htv_mem : t_v ∈ (Finset.Ico 1 C.length).filter (fun i ↦ C.getVert i = v₀) := by
    rw [htv_uniq]; exact Finset.mem_singleton_self _
  obtain ⟨htv_ico, htv_eq⟩ := Finset.mem_filter.mp htv_mem
  obtain ⟨htv1, htv_lt⟩ := Finset.mem_Ico.mp htv_ico
  have hne_v0 : ∀ k, 1 ≤ k → k < C.length → C.getVert k = v₀ → k = t_v := fun k hk1 hk2 hk0 ↦ by
    have hm : k ∈ (Finset.Ico 1 C.length).filter (fun i ↦ C.getVert i = v₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hk2⟩, hk0⟩
    rw [htv_uniq, Finset.mem_singleton] at hm
    exact hm
  have htv_gt1 : 1 < t_v := by
    by_contra hle
    have ht1 : t_v = 1 := by omega
    have hadj := C.adj_getVert_succ (i := 0) hpos
    rw [Walk.getVert_zero, show 0 + 1 = t_v by omega, htv_eq] at hadj
    exact G.loopless.irrefl v₀ hadj
  have htv_succ_lt : t_v + 1 < C.length := by
    by_contra hge
    have hlast : t_v = C.length - 1 := by omega
    have hadj := C.adj_getVert_succ (i := t_v) htv_lt
    rw [htv_eq, show t_v + 1 = C.length by omega, Walk.getVert_length] at hadj
    exact G.loopless.irrefl v₀ hadj
  have side_stay : ∀ (S T : Finset V), Disjoint S T → v₀ ∉ S →
      (∀ x : V, x = v₀ ∨ x ∈ S ∨ x ∈ T) → (∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) →
      ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      (∀ k, a ≤ k → k ≤ b → k < C.length ∧ C.getVert k ≠ v₀) →
      C.getVert a ∈ S → ∀ k, a ≤ k → k ≤ b → C.getVert k ∈ S := by
    intro S T _ hv₀S hcov hno a b ha hab hvalid haS k hka hkb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hka
    subst hd
    induction d with
    | zero => simpa using haS
    | succ d ih =>
      have hk_le : a + d ≤ b := by omega
      have hprev := ih (by omega) hk_le
      have hlt_len : a + d < C.length := (hvalid (a + d) (by omega) hk_le).1
      have hne0 : C.getVert (a + d + 1) ≠ v₀ := (hvalid (a + d + 1) (by omega) hkb).2
      have hadj := C.adj_getVert_succ hlt_len
      rcases hcov (C.getVert (a + d + 1)) with hv | hS | hT
      · exact absurd hv hne0
      · exact hS
      · exact absurd hadj (hno _ hprev _ hT)
  have h1_lt : 1 < C.length := by omega
  have h1_ne : C.getVert 1 ≠ v₀ := fun h ↦ absurd (hne_v0 1 le_rfl h1_lt h) (by omega)
  have ht1_ne : C.getVert (t_v + 1) ≠ v₀ :=
    fun h ↦ absurd (hne_v0 (t_v + 1) (by omega) htv_succ_lt h) (by omega)
  have side_left : (∀ k, 1 ≤ k → k < t_v → C.getVert k ∈ A) ∨
      (∀ k, 1 ≤ k → k < t_v → C.getVert k ∈ B) := by
    rcases (hcover (C.getVert 1)).resolve_left h1_ne with hA1 | hB1
    · left
      intro k hk1 hkt
      exact side_stay A B hdisj hv₀A hcover hnadj 1 (t_v - 1) le_rfl (by omega)
        (fun j hj1 hj2 ↦ ⟨by omega, fun hv ↦ absurd (hne_v0 j hj1 (by omega) hv) (by omega)⟩)
        hA1 k hk1 (by omega)
    · right
      intro k hk1 hkt
      exact side_stay B A hdisj.symm hv₀B (fun x ↦ by rcases hcover x with h | h | h <;> tauto)
        (fun b hb a ha hadj ↦ hnadj a ha b hb hadj.symm) 1 (t_v - 1) le_rfl (by omega)
        (fun j hj1 hj2 ↦ ⟨by omega, fun hv ↦ absurd (hne_v0 j hj1 (by omega) hv) (by omega)⟩)
        hB1 k hk1 (by omega)
  have side_right : (∀ k, t_v < k → k < C.length → C.getVert k ∈ A) ∨
      (∀ k, t_v < k → k < C.length → C.getVert k ∈ B) := by
    rcases (hcover (C.getVert (t_v + 1))).resolve_left ht1_ne with hA2 | hB2
    · left
      intro k hk1 hk2
      exact side_stay A B hdisj hv₀A hcover hnadj (t_v + 1) (C.length - 1) (by omega) (by omega)
        (fun j hj1 hj2 ↦ ⟨by omega, fun hv ↦ absurd (hne_v0 j (by omega) (by omega) hv)
          (by omega)⟩)
        hA2 k hk1 (by omega)
    · right
      intro k hk1 hk2
      exact side_stay B A hdisj.symm hv₀B (fun x ↦ by rcases hcover x with h | h | h <;> tauto)
        (fun b hb a ha hadj ↦ hnadj a ha b hb hadj.symm) (t_v + 1) (C.length - 1) (by omega)
        (by omega)
        (fun j hj1 hj2 ↦ ⟨by omega, fun hv ↦ absurd (hne_v0 j (by omega) (by omega) hv)
          (by omega)⟩)
        hB2 k hk1 (by omega)
  have edge_in_side : ∀ (S : Finset V), v₀ ∉ S → ∀ (k : ℕ) (hk : k < C.length),
      (C.getVert k ∈ S ∨ C.getVert (k + 1) ∈ S) →
      C.edges[k]'(by rw [Walk.length_edges]; exact hk) ∈ edgeSide G S := by
    intro S _ k hk hs
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (C.edges_subset_edgeSet (List.getElem_mem _)),
      ?_⟩
    rw [Walk.getElem_edges]
    rcases hs with h | h
    · exact ⟨C.getVert k, h, Sym2.mem_mk_left _ _⟩
    · exact ⟨C.getVert (k + 1), h, Sym2.mem_mk_right _ _⟩
  have count_side : ∀ (S : Finset V),
      (∀ k (hkt : k < t_v), C.edges[k]'(by rw [Walk.length_edges]; exact lt_trans hkt htv_lt) ∈
        edgeSide G S) →
      (∀ k, t_v ≤ k → ∀ (hk : k < C.length),
        C.edges[k]'(by rw [Walk.length_edges]; exact hk) ∉ edgeSide G S) →
      t_v = (edgeSide G S).card := by
    intro S hlow hhigh
    have hbij : (Finset.range t_v).card = (edgeSide G S).card := by
      refine Finset.card_bij
        (fun k hk ↦ C.edges[k]'(by
          rw [Walk.length_edges]; exact lt_trans (Finset.mem_range.mp hk) htv_lt))
        (fun k hk ↦ hlow k (Finset.mem_range.mp hk))
        (fun k₁ hk₁ k₂ hk₂ hij ↦ ?_) (fun e he ↦ ?_)
      · have h1 : k₁ < C.edges.length := by
          rw [Walk.length_edges]; exact lt_trans (Finset.mem_range.mp hk₁) htv_lt
        have h2 : k₂ < C.edges.length := by
          rw [Walk.length_edges]; exact lt_trans (Finset.mem_range.mp hk₂) htv_lt
        have hfin : (⟨k₁, h1⟩ : Fin C.edges.length) = ⟨k₂, h2⟩ :=
          (List.nodup_iff_injective_getElem.mp hC.isTrail.edges_nodup) hij
        exact congrArg Fin.val hfin
      · have he_mem : e ∈ C.edges := hC.mem_edges_iff.mpr (mem_edgeFinset.mp (Finset.mem_filter.mp
          he).1)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
        rw [Walk.length_edges] at hk
        by_cases hlt : k < t_v
        · exact ⟨k, Finset.mem_range.mpr hlt, rfl⟩
        · exact absurd he (hhigh k (by omega) hk)
    simpa [Finset.card_range] using hbij
  rcases side_left with hLA | hLB <;> rcases side_right with hRA | hRB
  · exfalso
    obtain ⟨eB, heB⟩ := Finset.card_pos.mp hmB
    have he_mem : eB ∈ C.edges := hC.mem_edges_iff.mpr (mem_edgeFinset.mp (Finset.mem_filter.mp
      heB).1)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
    rw [Walk.length_edges] at hk
    have heA : C.edges[k]'(by rw [Walk.length_edges]; exact hk) ∈ edgeSide G A := by
      rcases lt_trichotomy k t_v with hlt | heq | hgt
      · apply edge_in_side A hv₀A k hk
        by_cases hk0 : k = 0
        · subst hk0; exact Or.inr (hLA 1 le_rfl htv_gt1)
        · exact Or.inl (hLA k (by omega) hlt)
      · exact edge_in_side A hv₀A k hk
          (Or.inr (heq ▸ hRA (t_v + 1) (by omega) htv_succ_lt))
      · exact edge_in_side A hv₀A k hk (Or.inl (hRA k hgt hk))
    exact Finset.disjoint_left.mp hdisjE heA heB
  · refine ⟨t_v, htv_gt1, htv_succ_lt, htv_eq, Or.inl ⟨?_, hLA, hRB⟩⟩
    refine count_side A (fun k hkt ↦ ?_) (fun k hkt hklen heA ↦ ?_)
    · refine edge_in_side A hv₀A k (by omega) ?_
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inr (hLA 1 le_rfl htv_gt1)
      · exact Or.inl (hLA k (by omega) hkt)
    · have heB : C.edges[k]'(by rw [Walk.length_edges]; exact hklen) ∈ edgeSide G B := by
        refine edge_in_side B hv₀B k hklen ?_
        rcases eq_or_lt_of_le hkt with rfl | hgt
        · exact Or.inr (hRB (t_v + 1) (by omega) htv_succ_lt)
        · exact Or.inl (hRB k hgt hklen)
      exact Finset.disjoint_left.mp hdisjE heA heB
  · refine ⟨t_v, htv_gt1, htv_succ_lt, htv_eq, Or.inr ⟨?_, hLB, hRA⟩⟩
    refine count_side B (fun k hkt ↦ ?_) (fun k hkt hklen heB ↦ ?_)
    · refine edge_in_side B hv₀B k (by omega) ?_
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inr (hLB 1 le_rfl htv_gt1)
      · exact Or.inl (hLB k (by omega) hkt)
    · have heA : C.edges[k]'(by rw [Walk.length_edges]; exact hklen) ∈ edgeSide G A := by
        refine edge_in_side A hv₀A k hklen ?_
        rcases eq_or_lt_of_le hkt with rfl | hgt
        · exact Or.inr (hRA (t_v + 1) (by omega) htv_succ_lt)
        · exact Or.inl (hRA k hgt hklen)
      exact Finset.disjoint_left.mp hdisjE heA heB
  · exfalso
    obtain ⟨eA, heA⟩ := Finset.card_pos.mp hmA
    have he_mem : eA ∈ C.edges := hC.mem_edges_iff.mpr (mem_edgeFinset.mp (Finset.mem_filter.mp
      heA).1)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_mem
    rw [Walk.length_edges] at hk
    have heB : C.edges[k]'(by rw [Walk.length_edges]; exact hk) ∈ edgeSide G B := by
      rcases lt_trichotomy k t_v with hlt | heq | hgt
      · apply edge_in_side B hv₀B k hk
        by_cases hk0 : k = 0
        · subst hk0; exact Or.inr (hLB 1 le_rfl htv_gt1)
        · exact Or.inl (hLB k (by omega) hlt)
      · exact edge_in_side B hv₀B k hk
          (Or.inr (heq ▸ hRB (t_v + 1) (by omega) htv_succ_lt))
      · exact edge_in_side B hv₀B k hk (Or.inl (hRB k hgt hk))
    exact Finset.disjoint_left.mp hdisjE heA heB

/-- Cut-vertex non-doubly-Eulerian criterion (equal edge counts): when `v₀` has degree `4` and
separates equal-sized nonempty blocks `A` and `B`, every Eulerian circuit from `v₀` returns to
`v₀` at step `(edgeSide G A).card`, so `G` is not doubly Eulerian. -/
theorem cut_vertex_not_doubly_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {A B : Finset V} (hv₀A : v₀ ∉ A) (hv₀B : v₀ ∉ B)
    (hdisj : Disjoint A B) (hcover : ∀ x : V, x = v₀ ∨ x ∈ A ∨ x ∈ B)
    (hnadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hdeg : G.degree v₀ = 4)
    (hmA : 0 < (edgeSide G A).card) (heq : (edgeSide G A).card = (edgeSide G B).card) :
    ¬ G.IsDoublyEulerian := by
  intro hdoub
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 v₀
  have hmB : 0 < (edgeSide G B).card := heq ▸ hmA
  obtain ⟨t₁, ht1, ht1_lt, htv1, hsp1⟩ :=
    cut_vertex_four_reg_split hv₀A hv₀B hdisj hcover hnadj hdeg hmA hmB h1
  obtain ⟨t₂, _, _, htv2, hsp2⟩ :=
    cut_vertex_four_reg_split hv₀A hv₀B hdisj hcover hnadj hdeg hmA hmB h2
  have ht1_eq : t₁ = (edgeSide G A).card := by
    rcases hsp1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h.trans heq.symm
  have ht2_eq : t₂ = (edgeSide G A).card := by
    rcases hsp2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h.trans heq.symm
  have hret : C₁.getVert (edgeSide G A).card = C₂.getVert (edgeSide G A).card := by
    calc C₁.getVert (edgeSide G A).card = C₁.getVert t₁ := by rw [ht1_eq]
      _ = v₀ := htv1
      _ = C₂.getVert t₂ := htv2.symm
      _ = C₂.getVert (edgeSide G A).card := by rw [ht2_eq]
  exact (hav.2 (edgeSide G A).card (by omega) (by omega)).1 hret

/-- Cut-vertex non-doubly-Eulerian criterion (`|E_B| = |E_A| + 2` with adjacent `v₀`-neighbors in
`B`): any two Eulerian circuits avoiding at `v₀` would meet `B` at step `|E_A| + 1` in adjacent
or equal vertices `{b₁, b₂}`, a contradiction. -/
theorem cut_vertex_not_doubly_adj_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {A B : Finset V} (hv₀A : v₀ ∉ A) (hv₀B : v₀ ∉ B)
    (hdisj : Disjoint A B) (hcover : ∀ x : V, x = v₀ ∨ x ∈ A ∨ x ∈ B)
    (hnadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hdeg : G.degree v₀ = 4)
    (hmA : 0 < (edgeSide G A).card) (hdiff : (edgeSide G B).card = (edgeSide G A).card + 2)
    {b₁ b₂ : V} (hadjb : G.Adj b₁ b₂) (hnbrB : ∀ b ∈ B, G.Adj v₀ b → b = b₁ ∨ b = b₂) :
    ¬ G.IsDoublyEulerian := by
  intro hdoub
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 v₀
  have hmB : 0 < (edgeSide G B).card := by omega
  obtain ⟨t₁, ht1, ht1_lt, htv1, hsp1⟩ :=
    cut_vertex_four_reg_split hv₀A hv₀B hdisj hcover hnadj hdeg hmA hmB h1
  obtain ⟨t₂, ht2, ht2_lt, htv2, hsp2⟩ :=
    cut_vertex_four_reg_split hv₀A hv₀B hdisj hcover hnadj hdeg hmA hmB h2
  have hlen12 : C₁.length = C₂.length := hav.1
  let m := (edgeSide G A).card
  have hm_lt : m + 1 < C₁.length := by
    rcases hsp1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have aux : ∀ {X₁ X₂ : G.Walk v₀ v₀} {s₁ s₂ : ℕ},
      X₁.IsEulerian → X₂.IsEulerian → G.AreAvoidingWalks X₁ X₂ →
      (s₁ = m ∧ (∀ k, s₁ < k → k < X₁.length → X₁.getVert k ∈ B)) →
      (s₂ = m + 2 ∧ (∀ k, 1 ≤ k → k < s₂ → X₂.getVert k ∈ B)) →
      X₁.getVert s₁ = v₀ → X₂.getVert s₂ = v₀ → s₁ + 1 < X₁.length → False :=
    fun {X₁ X₂ s₁ s₂} _ _ havX hs1 hs2 hv1 hv2 hslt ↦ by
      have hm1 : m + 1 < s₂ := by omega
      have h1B : X₁.getVert (m + 1) ∈ B := hs1.2 (m + 1) (by omega) (by rw [← hs1.1]; exact hslt)
      have h2B : X₂.getVert (m + 1) ∈ B := hs2.2 (m + 1) (by omega) hm1
      have hadj1 : G.Adj v₀ (X₁.getVert (m + 1)) := by
        have h := Walk.adj_getVert_succ X₁ (i := s₁) (by omega)
        rw [hv1, hs1.1] at h
        exact h
      have hadj2 : G.Adj v₀ (X₂.getVert (m + 1)) := by
        have h := Walk.adj_getVert_succ X₂ (i := m + 1) (by rw [← havX.1, ← hs1.1]; omega)
        rw [show m + 1 + 1 = s₂ by omega, hv2] at h
        exact h.symm
      have hb1 : X₁.getVert (m + 1) ∈ ({b₁, b₂} : Set V) := hnbrB _ h1B hadj1
      have hb2 : X₂.getVert (m + 1) ∈ ({b₁, b₂} : Set V) := hnbrB _ h2B hadj2
      have hstep := havX.2 (m + 1) (by omega) (by rw [← hs1.1]; exact hslt)
      rcases hb1 with h1eq | h1eq <;> rcases hb2 with h2eq | h2eq
      · exact hstep.1 (h1eq.trans h2eq.symm)
      · exact hstep.2 (h1eq ▸ h2eq ▸ hadjb)
      · exact hstep.2 (h1eq ▸ h2eq ▸ hadjb.symm)
      · exact hstep.1 (h1eq.trans h2eq.symm)
  rcases hsp1 with ⟨hs1, hA1, hB1⟩ | ⟨hs1, hB1, hA1⟩ <;>
    rcases hsp2 with ⟨hs2, hA2, hB2⟩ | ⟨hs2, hB2, hA2⟩
  · have hret : C₁.getVert m = C₂.getVert m := by
      calc C₁.getVert m = C₁.getVert t₁ := by rw [hs1]
        _ = v₀ := htv1
        _ = C₂.getVert t₂ := htv2.symm
        _ = C₂.getVert m := by rw [hs2]
    exact (hav.2 m (by omega) (by omega)).1 hret
  · exact aux h1 h2 hav ⟨hs1, hB1⟩ ⟨hs2.trans hdiff, hB2⟩ htv1 htv2 (by omega)
  · exact aux h2 h1 hav.symm ⟨hs2, hB2⟩ ⟨hs1.trans hdiff, hB1⟩ htv2 htv1 (by omega)
  · have hret : C₁.getVert (m + 2) = C₂.getVert (m + 2) := by
      calc C₁.getVert (m + 2) = C₁.getVert t₁ := by rw [hs1, hdiff]
        _ = v₀ := htv1
        _ = C₂.getVert t₂ := htv2.symm
        _ = C₂.getVert (m + 2) := by rw [hs2, hdiff]
    exact (hav.2 (m + 2) (by omega) (by omega)).1 hret

/-- Local decidability instance for `order12FourRegInd1.Adj`. -/
local instance instDecOrder12Ind1AdjCut : DecidableRel order12FourRegInd1.Adj := by
  change DecidableRel (graphFromPairs 12 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Figure `fig:n12ind1` (`Eulerian.tex:863-870`): `order12FourRegInd1` is not doubly Eulerian,
using `cut_vertex_not_doubly_adj_two` at the cut vertex `5`. -/
theorem order12FourRegInd1_not_isDoublyEulerian : ¬ order12FourRegInd1.IsDoublyEulerian := by
  let A : Finset (Fin 12) := {0, 3, 6, 8, 9}
  let B : Finset (Fin 12) := {1, 2, 4, 7, 10, 11}
  have hv₀A : (5 : Fin 12) ∉ A := by decide
  have hv₀B : (5 : Fin 12) ∉ B := by decide
  have hdisj : Disjoint A B := by decide
  have hcover : ∀ x : Fin 12, x = 5 ∨ x ∈ A ∨ x ∈ B := by decide
  have hnadj : ∀ a ∈ A, ∀ b ∈ B, ¬ order12FourRegInd1.Adj a b := by decide
  have hdeg : order12FourRegInd1.degree 5 = 4 :=
    order12FourRegInd1_isEulerianGraph.1 5
  have hmA : 0 < (edgeSide order12FourRegInd1 A).card := by decide
  have hdiff : (edgeSide order12FourRegInd1 B).card =
      (edgeSide order12FourRegInd1 A).card + 2 := by decide
  have hadj210 : order12FourRegInd1.Adj 2 10 := by decide
  have hnbr : ∀ b ∈ B, order12FourRegInd1.Adj 5 b → b = 2 ∨ b = 10 := by decide
  exact cut_vertex_not_doubly_adj_two hv₀A hv₀B hdisj hcover hnadj hdeg hmA hdiff hadj210 hnbr

/-- `order12FourRegInd1` (`fig:n12ind1`) has avoidance index `1`. -/
theorem order12FourRegInd1_avoidanceIndex_eq_one : order12FourRegInd1.avoidanceIndex = 1 := by
  have heul := order12FourRegInd1_isEulerianGraph.2.1
  have hne := order12FourRegInd1_isEulerianGraph.2.2
  have h1 := one_le_avoidanceIndex heul hne
  have hlt2 : ¬ 2 ≤ order12FourRegInd1.avoidanceIndex := by
    intro h2
    exact order12FourRegInd1_not_isDoublyEulerian
      ((isDoublyEulerian_iff_two_le_avoidanceIndex hne).mpr ⟨heul, h2⟩)
  omega

end CutVertexFourRegular

/-! ### Small 4-Regular Non-Doubly-Eulerian Witnesses (`5 ≤ n ≤ 10`) -/

section SmallFourReg

/-- Order-6 4-regular Eulerian graph $K_{2,2,2}$ (`K_6` minus a perfect matching). -/
@[expose] def fourRegSix : SimpleGraph (Fin 6) :=
  graphFromPairs 6 [(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

instance instDecidableRelFourRegSixAdj : DecidableRel fourRegSix.Adj := by
  change DecidableRel (graphFromPairs 6 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Order-7 4-regular Eulerian graph (`K_7` minus a `3`-cycle and a `4`-cycle). -/
@[expose] def fourRegSeven : SimpleGraph (Fin 7) :=
  graphFromPairs 7 [(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,6),
    (2,3),(2,4),(2,5),(2,6),(3,5),(4,6)]

instance instDecidableRelFourRegSevenAdj : DecidableRel fourRegSeven.Adj := by
  change DecidableRel (graphFromPairs 7 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Order-9 4-regular Eulerian graph (`(K_5 - e)` joined to `K_4` via a 4-edge matching). -/
@[expose] def fourRegNine : SimpleGraph (Fin 9) :=
  graphFromPairs 9 [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),
    (1,5),(2,6),(3,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]

instance instDecidableRelFourRegNineAdj : DecidableRel fourRegNine.Adj := by
  change DecidableRel (graphFromPairs 9 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Order-10 4-regular Eulerian graph (two copies of `K_5 - e` joined by two bridge edges). -/
@[expose] def fourRegTen : SimpleGraph (Fin 10) :=
  graphFromPairs 10 [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),
    (5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(0,5),(1,6)]

instance instDecidableRelFourRegTenAdj : DecidableRel fourRegTen.Adj := by
  change DecidableRel (graphFromPairs 10 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

theorem fourRegSix_spec :
    fourRegSix.IsRegularOfDegree 4 ∧ fourRegSix.IsEulerianGraph ∧
      ¬ fourRegSix.IsDoublyEulerian := by
  have hreg : fourRegSix.IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide
  have hconn : fourRegSix.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 6, fourRegSix.Reachable 0 w from (h0 u).symm.trans (h0 v)
    intro w
    fin_cases w
    · exact .rfl
    · exact (by decide : fourRegSix.Adj 0 1).reachable
    · exact (by decide : fourRegSix.Adj 0 2).reachable
    · exact (by decide : fourRegSix.Adj 0 1).reachable.trans
        (by decide : fourRegSix.Adj 1 3).reachable
    · exact (by decide : fourRegSix.Adj 0 4).reachable
    · exact (by decide : fourRegSix.Adj 0 5).reachable
  have heul : fourRegSix.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by
    rw [hreg v]; exact ⟨2, rfl⟩⟩
  have hne : fourRegSix.edgeFinset.Nonempty := ⟨s(0, 1), by decide⟩
  have hmax : fourRegSix.maxDegree ≤ Fintype.card (Fin 6) - 2 := by
    rw [hreg.maxDegree_eq, Fintype.card_fin]
  have hav := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
  rw [hreg.maxDegree_eq, Fintype.card_fin] at hav
  refine ⟨hreg, heul, fun hdoub ↦ ?_⟩
  have h2 := hdoub.two_le_avoidanceIndex hne
  omega

theorem fourRegSeven_spec :
    fourRegSeven.IsRegularOfDegree 4 ∧ fourRegSeven.IsEulerianGraph ∧
      ¬ fourRegSeven.IsDoublyEulerian := by
  have hreg : fourRegSeven.IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide
  have hconn : fourRegSeven.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 7, fourRegSeven.Reachable 0 w from (h0 u).symm.trans (h0 v)
    intro w
    fin_cases w
    · exact .rfl
    · exact (by decide : fourRegSeven.Adj 0 3).reachable.trans
        (by decide : fourRegSeven.Adj 3 1).reachable
    · exact (by decide : fourRegSeven.Adj 0 3).reachable.trans
        (by decide : fourRegSeven.Adj 3 2).reachable
    · exact (by decide : fourRegSeven.Adj 0 3).reachable
    · exact (by decide : fourRegSeven.Adj 0 4).reachable
    · exact (by decide : fourRegSeven.Adj 0 5).reachable
    · exact (by decide : fourRegSeven.Adj 0 6).reachable
  have heul : fourRegSeven.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by
    rw [hreg v]; exact ⟨2, rfl⟩⟩
  refine ⟨hreg, heul, fun hdoub ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 3
  have hcard : fourRegSeven.edgeFinset.card = 14 := by decide
  have hlen1 : C₁.length = 14 := h1.length_eq_card_edgeFinset.trans hcard
  have hlen2 : C₂.length = 14 := h2.length_eq_card_edgeFinset.trans hcard
  let A : Finset (Fin 7) := {3, 5}
  let B : Finset (Fin 7) := {4, 6}
  have havoid_B : ∀ b ∈ B, ∀ x : Fin 7, b ≠ x → ¬ fourRegSeven.Adj b x → x ∈ A := by decide
  let S₁ := (Finset.Ico 1 14).filter (fun t ↦ C₁.getVert t ∈ B)
  let S₂ := (Finset.Ico 1 14).filter (fun t ↦ C₂.getVert t ∈ A)
  have hS1_sub_S2 : S₁ ⊆ S₂ := fun t ht ↦ by
    obtain ⟨htI, htB⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, ht14⟩ := Finset.mem_Ico.mp htI
    have hstep := hav.2 t ht1 (by omega)
    exact Finset.mem_filter.mpr ⟨htI, havoid_B _ htB _ hstep.1 hstep.2⟩
  have hS1_card : S₁.card = 4 := by
    have hpart : S₁ =
        (Finset.Ico 1 C₁.length).filter (fun t ↦ C₁.getVert t = 4) ∪
          (Finset.Ico 1 C₁.length).filter (fun t ↦ C₁.getVert t = 6) := by
      ext t
      simp only [S₁, B, hlen1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hdisj : Disjoint
        ((Finset.Ico 1 C₁.length).filter (fun t ↦ C₁.getVert t = 4))
        ((Finset.Ico 1 C₁.length).filter (fun t ↦ C₁.getVert t = 6)) :=
      Finset.disjoint_left.mpr fun t h4 h6 ↦ by
        have h4' := (Finset.mem_filter.mp h4).2
        have h6' := (Finset.mem_filter.mp h6).2
        exact absurd (h4'.symm.trans h6') (by decide)
    have c4 := two_mul_card_interior_getVert_eq_degree_of_ne h1 (by decide : (4 : Fin 7) ≠ 3)
    have c6 := two_mul_card_interior_getVert_eq_degree_of_ne h1 (by decide : (6 : Fin 7) ≠ 3)
    have d4 := hreg 4
    have d6 := hreg 6
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  have hS2_card : S₂.card = 3 := by
    have hpart : S₂ =
        (Finset.Ico 1 C₂.length).filter (fun t ↦ C₂.getVert t = 3) ∪
          (Finset.Ico 1 C₂.length).filter (fun t ↦ C₂.getVert t = 5) := by
      ext t
      simp only [S₂, A, hlen2, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hdisj : Disjoint
        ((Finset.Ico 1 C₂.length).filter (fun t ↦ C₂.getVert t = 3))
        ((Finset.Ico 1 C₂.length).filter (fun t ↦ C₂.getVert t = 5)) :=
      Finset.disjoint_left.mpr fun t h3 h5 ↦ by
        have h3' := (Finset.mem_filter.mp h3).2
        have h5' := (Finset.mem_filter.mp h5).2
        exact absurd (h3'.symm.trans h5') (by decide)
    have c3 := two_mul_card_interior_getVert_add_two_eq_degree h2 (by omega)
    have c5 := two_mul_card_interior_getVert_eq_degree_of_ne h2 (by decide : (5 : Fin 7) ≠ 3)
    have d3 := hreg 3
    have d5 := hreg 5
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  have hle := Finset.card_le_card hS1_sub_S2
  omega

theorem fourRegNine_spec :
    fourRegNine.IsRegularOfDegree 4 ∧ fourRegNine.IsEulerianGraph ∧
      ¬ fourRegNine.IsDoublyEulerian := by
  have hreg : fourRegNine.IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide
  have hconn : fourRegNine.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 9, fourRegNine.Reachable 0 w from (h0 u).symm.trans (h0 v)
    intro w
    fin_cases w
    · exact .rfl
    · exact (by decide : fourRegNine.Adj 0 1).reachable
    · exact (by decide : fourRegNine.Adj 0 2).reachable
    · exact (by decide : fourRegNine.Adj 0 3).reachable
    · exact (by decide : fourRegNine.Adj 0 4).reachable
    · exact (by decide : fourRegNine.Adj 0 1).reachable.trans
        (by decide : fourRegNine.Adj 1 5).reachable
    · exact (by decide : fourRegNine.Adj 0 2).reachable.trans
        (by decide : fourRegNine.Adj 2 6).reachable
    · exact (by decide : fourRegNine.Adj 0 3).reachable.trans
        (by decide : fourRegNine.Adj 3 7).reachable
    · exact (by decide : fourRegNine.Adj 0 4).reachable.trans
        (by decide : fourRegNine.Adj 4 8).reachable
  have heul : fourRegNine.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by
    rw [hreg v]; exact ⟨2, rfl⟩⟩
  refine ⟨hreg, heul, fun hdoub ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 0
  have hcard : fourRegNine.edgeFinset.card = 18 := by decide
  have hlen1 : C₁.length = 18 := h1.length_eq_card_edgeFinset.trans hcard
  have hlen2 : C₂.length = 18 := h2.length_eq_card_edgeFinset.trans hcard
  let K : Finset (Fin 9) := {5, 6, 7, 8}
  have hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → fourRegNine.Adj x y := by decide
  have h0_nK : ∀ x ∈ K, ¬ fourRegNine.Adj 0 x := by decide
  have hcount : ∀ {C : fourRegNine.Walk 0 0}, C.IsEulerian → C.length = 18 →
      ((Finset.Ico 2 17).filter fun t ↦ C.getVert t ∈ K).card = 8 := by
    intro C hC hlen
    have hsub : (Finset.Ico 2 17).filter (fun t ↦ C.getVert t ∈ K) =
        (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t ∈ K) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨ht, hK⟩; exact ⟨by omega, hK⟩
      · rintro ⟨ht, hK⟩
        refine ⟨⟨?_, ?_⟩, hK⟩
        · by_contra hle
          have ht1 : t = 1 := by omega
          subst ht1
          have hadj := C.adj_getVert_succ (i := 0) (by omega)
          rw [Walk.getVert_zero] at hadj
          exact h0_nK _ hK hadj
        · by_contra hge
          have ht17 : t = 17 := by omega
          subst ht17
          have hadj := C.adj_getVert_succ (i := 17) (by omega)
          rw [show 17 + 1 = C.length by omega, Walk.getVert_length] at hadj
          exact h0_nK _ hK hadj.symm
    rw [hsub]
    have hpart : (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t ∈ K) =
        K.biUnion fun a ↦ (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = a) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨C.getVert t, h, ht, rfl⟩, fun ⟨a, ha, ht, heq⟩ ↦ ⟨ht, heq ▸ ha⟩⟩
    have hdisj : Set.PairwiseDisjoint (K : Set (Fin 9))
        (fun a ↦ (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = a)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ a ∈ K, ((Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = a)).card =
        ∑ _a ∈ K, 2 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 := by
        intro h; subst h; revert ha; decide
      have hc := two_mul_card_interior_getVert_eq_degree_of_ne hC ha0
      have hd := hreg a
      omega
    rw [hsum, Finset.sum_const, smul_eq_mul]
    have hKc : K.card = 4 := by decide
    rw [hKc]
  let S₁ := (Finset.Ico 2 17).filter fun t ↦ C₁.getVert t ∈ K
  let S₂ := (Finset.Ico 2 17).filter fun t ↦ C₂.getVert t ∈ K
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    obtain ⟨htI, hK1⟩ := Finset.mem_filter.mp ht1
    have hK2 := (Finset.mem_filter.mp ht2).2
    obtain ⟨ht2, ht17⟩ := Finset.mem_Ico.mp htI
    have hstep := hav.2 t (by omega) (by omega)
    exact hstep.2 (hK_clique _ hK1 _ hK2 hstep.1)
  have huni_sub : S₁ ∪ S₂ ⊆ Finset.Ico 2 17 := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card huni_sub
  rw [Finset.card_union_of_disjoint hdisj, hcount h1 hlen1, hcount h2 hlen2] at hle
  have hico : (Finset.Ico 2 17).card = 15 := by decide
  omega

theorem fourRegTen_spec :
    fourRegTen.IsRegularOfDegree 4 ∧ fourRegTen.IsEulerianGraph ∧
      ¬ fourRegTen.IsDoublyEulerian := by
  have hreg : fourRegTen.IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide
  have hconn : fourRegTen.Connected := by
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 10, fourRegTen.Reachable 0 w from (h0 u).symm.trans (h0 v)
    intro w
    fin_cases w
    · exact .rfl
    · exact (by decide : fourRegTen.Adj 0 2).reachable.trans
        (by decide : fourRegTen.Adj 2 1).reachable
    · exact (by decide : fourRegTen.Adj 0 2).reachable
    · exact (by decide : fourRegTen.Adj 0 3).reachable
    · exact (by decide : fourRegTen.Adj 0 4).reachable
    · exact (by decide : fourRegTen.Adj 0 5).reachable
    · exact (by decide : fourRegTen.Adj 0 2).reachable.trans
        ((by decide : fourRegTen.Adj 2 1).reachable.trans
          (by decide : fourRegTen.Adj 1 6).reachable)
    · exact (by decide : fourRegTen.Adj 0 5).reachable.trans
        (by decide : fourRegTen.Adj 5 7).reachable
    · exact (by decide : fourRegTen.Adj 0 5).reachable.trans
        (by decide : fourRegTen.Adj 5 8).reachable
    · exact (by decide : fourRegTen.Adj 0 5).reachable.trans
        (by decide : fourRegTen.Adj 5 9).reachable
  have heul : fourRegTen.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by
    rw [hreg v]; exact ⟨2, rfl⟩⟩
  refine ⟨hreg, heul, fun hdoub ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 2
  have hcard : fourRegTen.edgeFinset.card = 20 := by decide
  have hlen1 : C₁.length = 20 := h1.length_eq_card_edgeFinset.trans hcard
  have hlen2 : C₂.length = 20 := h2.length_eq_card_edgeFinset.trans hcard
  let A : Finset (Fin 10) := {0, 1, 2, 3, 4}
  let B : Finset (Fin 10) := {5, 6, 7, 8, 9}
  have hAB : ∀ x : Fin 10, x ∈ A ↔ x ∉ B := by decide
  have h2nB : ∀ x : Fin 10, fourRegTen.Adj 2 x → x ∉ B := by decide
  have hcross_edges : ∀ x ∈ A, ∀ y ∈ B, fourRegTen.Adj x y →
      s(x, y) = s((0 : Fin 10), 5) ∨ s(x, y) = s((1 : Fin 10), 6) := by decide
  have hinterval : ∀ {C : fourRegTen.Walk 2 2}, C.IsEulerian → C.length = 20 →
      ∃ a : ℕ, 2 ≤ a ∧ a ≤ 9 ∧ ∀ t, a ≤ t → t ≤ a + 9 → C.getVert t ∈ B := by
    intro C hC hlen
    let cross := (Finset.Ico 0 20).filter
      (fun t ↦ decide ((C.getVert t ∈ B) ≠ (C.getVert (t + 1) ∈ B)))
    have hcross_le : cross.card ≤ 2 := by
      let f : Fin 20 → Sym2 (Fin 10) := fun t ↦
        C.edges[t.1]'(by rw [Walk.length_edges, hlen]; exact t.2)
      let crossF := Finset.univ.filter
        (fun t : Fin 20 ↦ decide ((C.getVert t.1 ∈ B) ≠ (C.getVert (t.1 + 1) ∈ B)))
      have hcard_eq : cross.card = crossF.card := by
        refine Finset.card_bij (fun t ht ↦ ⟨t, (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2⟩)
          (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          fun t ht ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.2⟩,
            (Finset.mem_filter.mp ht).2⟩, Fin.ext rfl⟩
      have hsub : crossF.image f ⊆ ({s((0 : Fin 10), 5), s(1, 6)} : Finset (Sym2 (Fin 10))) := by
        intro e he
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        have hdiff : (C.getVert t.1 ∈ B) ≠ (C.getVert (t.1 + 1) ∈ B) := by
          simpa [crossF] using (Finset.mem_filter.mp ht).2
        have hadj := C.adj_getVert_succ (i := t.1) (by rw [hlen]; exact t.2)
        have hget : f t = s(C.getVert t.1, C.getVert (t.1 + 1)) := by
          dsimp [f]; rw [Walk.getElem_edges]
        rw [hget]
        by_cases htB : C.getVert t.1 ∈ B
        · have ht1A : C.getVert (t.1 + 1) ∈ A := (hAB _).mpr (by simpa [htB] using hdiff)
          rcases hcross_edges _ ht1A _ htB hadj.symm with h | h
          · rw [Sym2.eq_swap] at h; rw [h]; exact Finset.mem_insert_self _ _
          · rw [Sym2.eq_swap] at h
            rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have htA : C.getVert t.1 ∈ A := (hAB _).mpr htB
          have ht1B : C.getVert (t.1 + 1) ∈ B := by
            by_contra hnb; exact hdiff (propext (iff_of_false htB hnb))
          rcases hcross_edges _ htA _ ht1B hadj with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hinj_f : Set.InjOn f crossF := fun t₁ _ t₂ _ heq ↦ by
        dsimp [f] at heq
        have hnd := List.nodup_iff_injective_getElem.mp hC.isTrail.edges_nodup
        have h1 : t₁.1 < C.edges.length := by rw [Walk.length_edges, hlen]; exact t₁.2
        have h2 : t₂.1 < C.edges.length := by rw [Walk.length_edges, hlen]; exact t₂.2
        have hfin : (⟨t₁.1, h1⟩ : Fin C.edges.length) = ⟨t₂.1, h2⟩ := hnd heq
        have hv : t₁.1 = t₂.1 := congrArg (fun x : Fin C.edges.length ↦ x.1) hfin
        exact Fin.ext hv
      rw [hcard_eq, ← Finset.card_image_of_injOn hinj_f]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    let SB := (Finset.Ico 1 20).filter (fun t ↦ C.getVert t ∈ B)
    have hSB_card : SB.card = 10 := by
      have hpart : SB =
          B.biUnion fun x ↦ (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = x) := by
        ext t
        simp only [SB, hlen, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨ht, hB⟩ ↦ ⟨C.getVert t, hB, ht, rfl⟩, fun ⟨x, hx, ht, heq⟩ ↦ ⟨ht, heq ▸ hx⟩⟩
      have hdisj : Set.PairwiseDisjoint (B : Set (Fin 10))
          (fun x ↦ (Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = x)) := by
        intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t hx hy
        exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
      rw [hpart, Finset.card_biUnion hdisj]
      have hsum : ∑ x ∈ B, ((Finset.Ico 1 C.length).filter (fun t ↦ C.getVert t = x)).card =
          ∑ _x ∈ B, 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 : x ≠ 2 := by intro h; subst h; revert hx; decide
        have hc := two_mul_card_interior_getVert_eq_degree_of_ne hC hx2
        have hd := hreg x
        omega
      rw [hsum, Finset.sum_const, smul_eq_mul]
      have hBc : B.card = 5 := by decide
      rw [hBc]
    have hSB_ne : SB.Nonempty := Finset.card_pos.mp (by omega)
    let a := SB.min' hSB_ne
    let b := SB.max' hSB_ne
    have ha_mem := Finset.min'_mem SB hSB_ne
    have hb_mem := Finset.max'_mem SB hSB_ne
    have ha_ico : a ∈ Finset.Ico 1 20 := (Finset.mem_filter.mp ha_mem).1
    have ha_B : C.getVert a ∈ B := (Finset.mem_filter.mp ha_mem).2
    have hb_ico : b ∈ Finset.Ico 1 20 := (Finset.mem_filter.mp hb_mem).1
    have hb_B : C.getVert b ∈ B := (Finset.mem_filter.mp hb_mem).2
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by simp only [Finset.mem_Ico] at ha_ico; omega
      have hadj := C.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero, show 0 + 1 = a by omega] at hadj
      exact h2nB _ hadj ha_B
    have hb_le18 : b ≤ 18 := by
      by_contra hgt
      have hb19 : b = 19 := by simp only [Finset.mem_Ico] at hb_ico; omega
      have hadj := C.adj_getVert_succ (i := 19) (by omega)
      rw [show 19 + 1 = C.length by omega, Walk.getVert_length, ← hb19] at hadj
      exact h2nB _ hadj.symm hb_B
    have ha_lt20 : a < 20 := (Finset.mem_Ico.mp ha_ico).2
    have hb_ge1 : 1 ≤ b := (Finset.mem_Ico.mp hb_ico).1
    have ha1_cross : a - 1 ∈ cross := by
      have ha_nB : C.getVert (a - 1) ∉ B := by
        by_cases ha2 : a - 1 = 0
        · rw [ha2, Walk.getVert_zero]; decide
        · intro hB
          have hmem : a - 1 ∈ SB :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hB⟩
          have hle := Finset.min'_le SB _ hmem
          omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [show a - 1 + 1 = a by omega, ha_B, ha_nB]
    have hb_cross : b ∈ cross := by
      have hb1_nB : C.getVert (b + 1) ∉ B := by
        intro hB
        have hmem : b + 1 ∈ SB :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hB⟩
        have hle := Finset.le_max' SB _ hmem
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [hb_B, hb1_nB]
    have hcontig : ∀ t, a ≤ t → t ≤ b → C.getVert t ∈ B := by
      intro t hat htb
      by_contra hnotB
      let mid := (Finset.Ico a (b + 1)).filter (fun k ↦ C.getVert k ∉ B)
      have hmid_ne : mid.Nonempty := ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hat, by omega⟩, hnotB⟩⟩
      let t' := mid.min' hmid_ne
      have ht'_mem := Finset.min'_mem mid hmid_ne
      have ht'_ico := (Finset.mem_filter.mp ht'_mem).1
      have ht'_nB : C.getVert t' ∉ B := (Finset.mem_filter.mp ht'_mem).2
      have ha_lt_t' : a < t' := by
        have hge := (Finset.mem_Ico.mp ht'_ico).1
        rcases eq_or_lt_of_le hge with heq | hlt
        · have ht'_eq_a : t' = a := heq.symm
          exact absurd (ht'_eq_a ▸ ha_B) ht'_nB
        · exact hlt
      have ht'_le_b : t' ≤ b := by have := (Finset.mem_Ico.mp ht'_ico).2; omega
      have ht'1_B : C.getVert (t' - 1) ∈ B := by
        by_contra h
        have hmem : t' - 1 ∈ mid := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
        have hle := Finset.min'_le mid _ hmem
        omega
      have ht'1_cross : t' - 1 ∈ cross := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simp [show t' - 1 + 1 = t' by omega, ht'1_B, ht'_nB]
      have h3_sub : ({a - 1, t' - 1, b} : Finset ℕ) ⊆ cross := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [ha1_cross, ht'1_cross, hb_cross]
      have hne1 : a - 1 ∉ ({t' - 1, b} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega
      have hne2 : t' - 1 ≠ b := by omega
      have hcard3 : ({a - 1, t' - 1, b} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2]
      have hc : 3 ≤ cross.card := hcard3 ▸ Finset.card_le_card h3_sub
      omega
    have hSB_eq : SB = Finset.Ico a (b + 1) := by
      ext t
      simp only [SB, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨ht, hB⟩
        exact ⟨Finset.min'_le SB t (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ht, hB⟩),
          Nat.lt_succ_of_le (Finset.le_max' SB t (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ht, hB⟩))⟩
      · rintro ⟨hat, htb⟩
        exact ⟨⟨by omega, by omega⟩, hcontig t hat (by omega)⟩
    rw [hSB_eq, Nat.card_Ico] at hSB_card
    have hba : b = a + 9 := by omega
    refine ⟨a, ha_ge2, by omega, fun t hat htb ↦ hcontig t hat (by omega)⟩
  obtain ⟨a₁, ha₁_2, ha₁_9, hB₁⟩ := hinterval h1 hlen1
  obtain ⟨a₂, ha₂_2, ha₂_9, hB₂⟩ := hinterval h2 hlen2
  let t₀ := max a₁ a₂
  have ht0_1 : C₁.getVert t₀ ∈ B := hB₁ t₀ (le_max_left _ _) (by omega)
  have ht0_2 : C₂.getVert t₀ ∈ B := hB₂ t₀ (le_max_right _ _) (by omega)
  have ht1_1 : C₁.getVert (t₀ + 1) ∈ B := hB₁ (t₀ + 1) (by omega) (by omega)
  have ht1_2 : C₂.getVert (t₀ + 1) ∈ B := hB₂ (t₀ + 1) (by omega) (by omega)
  have hB_pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ fourRegTen.Adj x y → x = 5 ∨ x = 6 := by decide
  have h56_nadj : ∀ x : Fin 10, x = 5 ∨ x = 6 → ∀ y : Fin 10, y = 5 ∨ y = 6 →
      ¬ fourRegTen.Adj x y := by decide
  have hstep0 := hav.2 t₀ (by omega) (by omega)
  have hstep1 := hav.2 (t₀ + 1) (by omega) (by omega)
  have hx0 : C₁.getVert t₀ = 5 ∨ C₁.getVert t₀ = 6 :=
    hB_pair _ ht0_1 _ ht0_2 hstep0.1 hstep0.2
  have hx1 : C₁.getVert (t₀ + 1) = 5 ∨ C₁.getVert (t₀ + 1) = 6 :=
    hB_pair _ ht1_1 _ ht1_2 hstep1.1 hstep1.2
  exact h56_nadj _ hx0 _ hx1 (C₁.adj_getVert_succ (by omega))

end SmallFourReg

end Papers.arxiv_2304_11021
