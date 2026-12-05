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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2312_09999.PlanarFaces

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Edge Bound for Bipartite Graphs Without $(0 \bmod 4)$-Cycles

Formalizes Lemma 9 of `arXiv:2312.09999v1`: every finite bipartite simple
graph on $n \ge 4$ vertices containing no cycle of length divisible by $4$ has at most
$\lfloor \frac{3}{2}(n - 2) \rfloor$ edges.

## Main declarations

* `floor_three_halves_sub_two_eq`, `le_floor_three_halves_sub_two_iff`: exact equivalence between
  the integer floor $\lfloor \frac{3}{2}(n - 2) \rfloor$ and the natural-number division
  $3 (n - 2) / 2$ for $n \ge 2$.
* `leBipartite_nat`: natural-number form $e(G) \le 3 (|V| - 2) / 2$ for finite bipartite
  $(0 \bmod 4)$-cycle-free graphs on $|V| \ge 4$ vertices.
* `leBipartite`: rational-floor form
  $(e(G) : \mathbb{Z}) \le \lfloor \frac{3}{2}(|V| - 2) \rfloor$.
* `leBipartite_sharp_cycleGraph_six`: sharpness witness on the $6$-cycle $C_6$ attaining
  $e(C_6) = 6 = \lfloor \frac{3}{2}(6 - 2) \rfloor$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 2,
  `\label{LeBipartite}` (lines 313–323): `leBipartite`, `leBipartite_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Floor-Division Equivalence -/

section FloorEquiv

/-- For every natural number $n \ge 2$, the rational floor $\lfloor \frac{3}{2}(n - 2) \rfloor$
equals the natural-number quotient $3 (n - 2) / 2$. -/
theorem floor_three_halves_sub_two_eq {n : ℕ} (hn : 2 ≤ n) :
    ⌊(3 : ℚ) / 2 * ((n : ℚ) - 2)⌋ = ((3 * (n - 2) / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hm : ((n : ℚ) - 2) = ((n - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hn]; norm_num
  rw [hm]
  set k : ℕ := 3 * (n - 2)
  have hq : (3 : ℚ) / 2 * ((n - 2 : ℕ) : ℚ) = (k : ℚ) / 2 := by
    simp only [k, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hq]
  have h1 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have h2 : k < 2 * (k / 2 + 1) := by omega
  have h1q : (2 : ℚ) * ((k / 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
  have h2q : (k : ℚ) < (2 : ℚ) * (((k / 2 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
  rw [Int.cast_natCast]
  constructor <;> linarith

/-- Equivalence between the natural-number division bound $e \le 3 (n - 2) / 2$ and the rational
floor bound $(e : \mathbb{Z}) \le \lfloor \frac{3}{2}(n - 2) \rfloor$ for $n \ge 2$. -/
theorem le_floor_three_halves_sub_two_iff {e n : ℕ} (hn : 2 ≤ n) :
    e ≤ 3 * (n - 2) / 2 ↔ (e : ℤ) ≤ ⌊(3 : ℚ) / 2 * ((n : ℚ) - 2)⌋ := by
  rw [floor_three_halves_sub_two_eq hn, Int.ofNat_le]

end FloorEquiv

/-! ### 2. Structural Helpers for Induction -/

section Helpers

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Any bipartite $(0 \bmod 4)$-cycle-free graph on $4$ vertices has at most $3$ edges. -/
private lemma card_edgeFinset_le_three_of_card_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hbip : G.Colorable 2) (hcyc : ¬ HasCycleDivFour G) : G.edgeFinset.card ≤ 3 := by
  classical
  obtain ⟨c⟩ := hbip
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro v _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (c v)
  have hsum_card : A.card + B.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hbipW : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun u v huv ↦ ?_⟩
    have hne : c u ≠ c v := c.valid huv
    simp only [A, B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rcases fin2_eq_zero_or_one (c u) with hu | hu <;>
      rcases fin2_eq_zero_or_one (c v) with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (hne (hu.trans hv.symm)).elim
  have hsum_deg : ∑ v ∈ A, G.degree v = G.edgeFinset.card :=
    isBipartiteWith_sum_degrees_eq_card_edges hbipW
  have hdeg_le : ∀ v ∈ A, G.degree v ≤ B.card := fun v hv ↦ isBipartiteWith_degree_le hbipW hv
  have hedge_le : G.edgeFinset.card ≤ A.card * B.card := by
    rw [← hsum_deg]
    calc ∑ v ∈ A, G.degree v ≤ ∑ _ ∈ A, B.card := Finset.sum_le_sum hdeg_le
      _ = A.card * B.card := by simp
  by_cases hA2 : A.card = 2
  · have hB2 : B.card = 2 := by omega
    by_contra hgt; push Not at hgt
    obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.mp hA2
    obtain ⟨b₁, b₂, hb12, hBeq⟩ := Finset.card_eq_two.mp hB2
    have hda : G.degree a₁ + G.degree a₂ = G.edgeFinset.card := by
      rw [← hsum_deg, hAeq, Finset.sum_pair ha12]
    have ha₁_mem : a₁ ∈ A := hAeq ▸ Finset.mem_insert_self a₁ {a₂}
    have ha₂_mem : a₂ ∈ A := hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have hda1_le : G.degree a₁ ≤ 2 := hB2 ▸ hdeg_le a₁ ha₁_mem
    have hda2_le : G.degree a₂ ≤ 2 := hB2 ▸ hdeg_le a₂ ha₂_mem
    have hda1 : G.degree a₁ = 2 := by omega
    have hda2 : G.degree a₂ = 2 := by omega
    have hnb1 : G.neighborFinset a₁ = B :=
      Finset.eq_of_subset_of_card_le (isBipartiteWith_neighborFinset_subset hbipW ha₁_mem)
        (by rw [card_neighborFinset_eq_degree, hda1, hB2])
    have hnb2 : G.neighborFinset a₂ = B :=
      Finset.eq_of_subset_of_card_le (isBipartiteWith_neighborFinset_subset hbipW ha₂_mem)
        (by rw [card_neighborFinset_eq_degree, hda2, hB2])
    have hb₁_mem : b₁ ∈ B := hBeq ▸ Finset.mem_insert_self b₁ {b₂}
    have hb₂_mem : b₂ ∈ B := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have h1 : G.Adj a₁ b₁ := (mem_neighborFinset G a₁ b₁).mp (hnb1 ▸ hb₁_mem)
    have h2 : G.Adj b₁ a₂ := ((mem_neighborFinset G a₂ b₁).mp (hnb2 ▸ hb₁_mem)).symm
    have h3 : G.Adj a₂ b₂ := (mem_neighborFinset G a₂ b₂).mp (hnb2 ▸ hb₂_mem)
    have h4 : G.Adj b₂ a₁ := ((mem_neighborFinset G a₁ b₂).mp (hnb1 ▸ hb₂_mem)).symm
    let w : G.Walk a₁ a₁ := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
    have hne_ab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h ↦
      Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have hw_cyc : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨Walk.IsPath.mk' ?_, ?_⟩
      · simp [ha12.symm, hb12, hne_ab a₂ ha₂_mem b₂ hb₂_mem,
          (hne_ab a₁ ha₁_mem b₁ hb₁_mem).symm, (hne_ab a₁ ha₁_mem b₂ hb₂_mem).symm,
          (hne_ab a₂ ha₂_mem b₁ hb₁_mem).symm]
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          Sym2.eq_iff, not_or]
        refine ⟨⟨fun h ↦ hne_ab a₁ ha₁_mem b₁ hb₁_mem h.1, fun h ↦ ha12 h.1⟩,
          ⟨fun h ↦ ha12 h.1, fun h ↦ hne_ab a₁ ha₁_mem b₂ hb₂_mem h.1⟩,
          ⟨fun h ↦ hne_ab a₁ ha₁_mem b₂ hb₂_mem h.1, fun h ↦ hb12 h.2⟩⟩
    exact hcyc ⟨a₁, w, hw_cyc, by simp [w]⟩
  · have : A.card * B.card ≤ 3 := by
      rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 3 ∨ A.card = 4) with
        h | h | h | h <;> (rw [h]; omega)
    omega

/-- In any finite bipartite graph $H$ having a vertex $x$, some vertex $w \ne x$, and every vertex
distinct from $x$ of degree at least $2$, the graph has at least $4$ vertices. -/
private lemma four_le_card_of_bipartite_of_deg_ge_two_compl {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hbip : H.Colorable 2) (x : W)
    (hne : ∃ w : W, w ≠ x) (hdeg : ∀ w : W, w ≠ x → 2 ≤ H.degree w) : 4 ≤ Fintype.card W := by
  classical
  obtain ⟨c⟩ := hbip
  let A : Finset W := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset W := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro v _ h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (c v)
  have hsum : A.card + B.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdegA : ∀ v, c v = 0 → H.degree v ≤ B.card := fun v hv ↦ by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [mem_neighborFinset] at hu
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne' : c v ≠ c u := c.valid hu
    rcases fin2_eq_zero_or_one (c u) with hcu | hcu
    · exact (hne' (hv.trans hcu.symm)).elim
    · exact hcu
  have hdegB : ∀ v, c v = 1 → H.degree v ≤ A.card := fun v hv ↦ by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [mem_neighborFinset] at hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne' : c v ≠ c u := c.valid hu
    rcases fin2_eq_zero_or_one (c u) with hcu | hcu
    · exact hcu
    · exact (hne' (hv.trans hcu.symm)).elim
  obtain ⟨w₀, hw₀⟩ := hne
  have h2w₀ : 2 ≤ H.degree w₀ := hdeg w₀ hw₀
  rcases fin2_eq_zero_or_one (c w₀) with hc0 | hc0
  · have hB2 : 2 ≤ B.card := h2w₀.trans (hdegA w₀ hc0)
    have hexB : ∃ b ∈ B, b ≠ x := by
      by_contra hall; push Not at hall
      have hsub : B ⊆ {x} := fun b hb ↦ Finset.mem_singleton.mpr (hall b hb)
      have := Finset.card_le_card hsub; simp at this; omega
    obtain ⟨b, hbB, hbx⟩ := hexB
    have hcb : c b = 1 := (Finset.mem_filter.mp hbB).2
    have hA2 : 2 ≤ A.card := (hdeg b hbx).trans (hdegB b hcb)
    omega
  · have hA2 : 2 ≤ A.card := h2w₀.trans (hdegB w₀ hc0)
    have hexA : ∃ a ∈ A, a ≠ x := by
      by_contra hall; push Not at hall
      have hsub : A ⊆ {x} := fun a ha ↦ Finset.mem_singleton.mpr (hall a ha)
      have := Finset.card_le_card hsub; simp at this; omega
    obtain ⟨a, haA, hax⟩ := hexA
    have hca : c a = 0 := (Finset.mem_filter.mp haA).2
    have hB2 : 2 ≤ B.card := (hdeg a hax).trans (hdegA a hca)
    omega

/-- If every edge of $G$ lies inside $S_1$ or inside $S_2$ and no edge has both endpoints in
$S_1 \cap S_2$, then $|E(G)| = |E(G[S_1])| + |E(G[S_2])|$. -/
private lemma card_edgeFinset_union_of_no_cross {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S₁ S₂ : Set V}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂))
    (hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b) :
    G.edgeFinset.card = (G.induce S₁).edgeFinset.card + (G.induce S₂).edgeFinset.card := by
  classical
  let E₁ : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S₁
  let E₂ : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S₂
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_filter]
    intro e he h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at he
      exact hinter a b (h1 a (Sym2.mem_mk_left a b)) (h1 b (Sym2.mem_mk_right a b))
        (h2 a (Sym2.mem_mk_left a b)) (h2 b (Sym2.mem_mk_right a b)) he
  have hunion : E₁ ∪ E₂ = G.edgeFinset := by
    ext e
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset] at he
        rcases hcover a b he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨mem_edgeFinset.mpr he, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
        · exact Or.inr ⟨mem_edgeFinset.mpr he, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
  have hcard_part : ∀ (S : Set V) [DecidablePred (· ∈ S)],
      (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card = (G.induce S).edgeFinset.card := by
    intro S _
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset] at he
        change s(a.1, b.1) ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)
        simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨he, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact a.2
          · exact b.2⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩), ?_,
          rfl⟩
        exact mem_edgeFinset.mpr he.1
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_part S₁, hcard_part S₂]

private lemma degree_induce_eq_of_neighbors_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]
    {w : S} (hnb : ∀ u : V, G.Adj w.1 u → u ∈ S) :
    (G.induce S).degree w = G.degree w.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu; rw [mem_neighborFinset] at hu ⊢; exact hu
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro u hu; rw [mem_neighborFinset] at hu
    exact ⟨⟨u, hnb u hu⟩, (mem_neighborFinset _ _ _).mpr hu, rfl⟩

private lemma card_edgeFinset_congr {W : Type*} {H : SimpleGraph W}
    (f₁ f₂ : Fintype H.edgeSet) :
    @Finset.card _ (@SimpleGraph.edgeFinset _ H f₁) =
      @Finset.card _ (@SimpleGraph.edgeFinset _ H f₂) := by
  rw [Subsingleton.elim f₁ f₂]

private lemma degree_congr {W : Type*} {H : SimpleGraph W} {w : W}
    (f₁ f₂ : Fintype (H.neighborSet w)) :
    @SimpleGraph.degree _ H w f₁ = @SimpleGraph.degree _ H w f₂ := by
  rw [Subsingleton.elim f₁ f₂]

end Helpers

/-! ### 3. Main Bipartite Edge Bound -/

section MainBound

universe u

private theorem leBipartite_nat_aux : ∀ n : ℕ, 4 ≤ n →
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.Colorable 2 → ¬ HasCycleDivFour G →
      G.edgeFinset.card ≤ 3 * (n - 2) / 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn4 V _ G _ hcard hbip hcyc
    classical
    by_cases hn_eq4 : n = 4
    · subst hn_eq4
      exact card_edgeFinset_le_three_of_card_four hcard hbip hcyc
    have hn5 : 5 ≤ n := by omega
    by_cases hlow : ∃ x : V, G.degree x ≤ 1
    · obtain ⟨x, hdx⟩ := hlow
      let H := G.induce ({x}ᶜ : Set V)
      have hcardH : Fintype.card ({x}ᶜ : Set V) = n - 1 := by
        rw [Fintype.card_compl_set, Set.card_singleton, hcard]
      have hbipH : H.Colorable 2 := hbip.elim fun c ↦ ⟨c.comp (Embedding.induce _).toHom⟩
      have hcycH : ¬ HasCycleDivFour H := fun h ↦ hcyc h.of_induce
      have hIH := ih (n - 1) (by omega) (by omega) hcardH hbipH hcycH
      have hdel : H.edgeFinset.card = G.edgeFinset.card - G.degree x := by
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
      omega
    · push Not at hlow
      by_cases h2 : G.IsVertexConnected 2
      · obtain ⟨R, hP⟩ :=
          exists_isPlanarMap_of_not_hasCycleDivFour_of_isVertexConnected_two hcyc h2
        have hsum : ∑ f : FaceOrbit R, faceOrbitLen R f = 2 * G.edgeFinset.card :=
          sum_faceOrbitLen_eq_two_mul_card_edgeFinset G R
        have h6 : 6 * Fintype.card (FaceOrbit R) ≤ 2 * G.edgeFinset.card := by
          rw [← hsum]
          calc 6 * Fintype.card (FaceOrbit R)
              = ∑ _ : FaceOrbit R, 6 := by simp [mul_comm]
            _ ≤ ∑ f : FaceOrbit R, faceOrbitLen R f :=
                Finset.sum_le_sum fun f _ ↦
                  six_le_faceOrbitLen_of_colorable_two hP h2 hbip hcyc f
        have heuler := euler_formula_twoConnected hP h2
        omega
      · rw [isVertexConnected_iff] at h2
        have hcardE : (2 : ℕ∞) + 1 ≤ ENat.card V := by
          rw [ENat.card_eq_coe_fintype_card, hcard]
          exact_mod_cast (by omega : 3 ≤ n)
        have hnot_pre : ¬ ∀ ⦃s : Set V⦄, s.encard < 2 → (G.induce sᶜ).Preconnected :=
          fun h ↦ h2 ⟨hcardE, h⟩
        push Not at hnot_pre
        obtain ⟨s, hs_lt, hs_not⟩ := hnot_pre
        have hs_sub : s = ∅ ∨ ∃ x : V, s = {x} := by
          have hs_le1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs_lt
          rcases Set.encard_le_one_iff_eq.mp hs_le1 with rfl | ⟨x, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl⟩
        rcases hs_sub with rfl | ⟨x, rfl⟩
        · have hnotG : ¬ G.Preconnected := fun hp ↦ hs_not fun ⟨u, _⟩ ⟨v, _⟩ ↦ by
            obtain ⟨w⟩ := hp u v
            exact ⟨w.induce (∅ᶜ : Set V) fun z _ ↦ by simp⟩
          rw [Preconnected] at hnotG; push Not at hnotG
          obtain ⟨u, v, huv⟩ := hnotG
          let S₁ : Set V := {w | G.Reachable u w}
          let S₂ : Set V := S₁ᶜ
          have hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
            intro a b hab
            by_cases ha : G.Reachable u a
            · exact Or.inl ⟨ha, ha.trans hab.reachable⟩
            · exact Or.inr ⟨ha, fun hb ↦ ha (hb.trans hab.symm.reachable)⟩
          have hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b :=
            fun _ _ ha _ ha2 _ _ ↦ ha2 ha
          have hdeg₁ : ∀ w : S₁, 2 ≤ (G.induce S₁).degree w := fun w ↦ by
            rw [degree_induce_eq_of_neighbors_mem (fun z h ↦ w.2.trans h.reachable)]
            exact hlow w.1
          have hdeg₂ : ∀ w : S₂, 2 ≤ (G.induce S₂).degree w := fun w ↦ by
            rw [degree_induce_eq_of_neighbors_mem (fun z h hz ↦ w.2 (hz.trans h.symm.reachable))]
            exact hlow w.1
          have hne₁ : ∃ w : S₁, w ≠ ⟨u, .rfl⟩ := by
            have hd := hdeg₁ ⟨u, .rfl⟩
            have hpos : 0 < ((G.induce S₁).neighborFinset ⟨u, .rfl⟩).card := by
              rw [card_neighborFinset_eq_degree]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            exact ⟨w, ((mem_neighborFinset _ _ _).mp hw).ne'⟩
          have hne₂ : ∃ w : S₂, w ≠ ⟨v, huv⟩ := by
            have hd := hdeg₂ ⟨v, huv⟩
            have hpos : 0 < ((G.induce S₂).neighborFinset ⟨v, huv⟩).card := by
              rw [card_neighborFinset_eq_degree]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            exact ⟨w, ((mem_neighborFinset _ _ _).mp hw).ne'⟩
          have hbip₁ : (G.induce S₁).Colorable 2 :=
            hbip.elim fun c ↦ ⟨c.comp (Embedding.induce _).toHom⟩
          have hbip₂ : (G.induce S₂).Colorable 2 :=
            hbip.elim fun c ↦ ⟨c.comp (Embedding.induce _).toHom⟩
          have hn1_ge : 4 ≤ Fintype.card S₁ :=
            four_le_card_of_bipartite_of_deg_ge_two_compl hbip₁ ⟨u, .rfl⟩ hne₁ (fun w _ ↦ hdeg₁ w)
          have hn2_ge : 4 ≤ Fintype.card S₂ :=
            four_le_card_of_bipartite_of_deg_ge_two_compl hbip₂ ⟨v, huv⟩ hne₂ (fun w _ ↦ hdeg₂ w)
          have hsum_n : Fintype.card S₁ + Fintype.card S₂ = n := by
            have h1 := Fintype.card_subtype_compl (· ∈ S₁)
            have h2 := Fintype.card_subtype_le (· ∈ S₁)
            change Fintype.card S₂ = Fintype.card V - Fintype.card S₁ at h1
            omega
          have hIH1 := ih (Fintype.card S₁) (by omega) hn1_ge rfl hbip₁ (fun h ↦ hcyc h.of_induce)
          have hIH2 := ih (Fintype.card S₂) (by omega) hn2_ge rfl hbip₂ (fun h ↦ hcyc h.of_induce)
          have heqE := card_edgeFinset_union_of_no_cross hcover hinter
          calc G.edgeFinset.card
              = (G.induce S₁).edgeFinset.card + (G.induce S₂).edgeFinset.card := heqE
            _ ≤ 3 * (Fintype.card S₁ - 2) / 2 + 3 * (Fintype.card S₂ - 2) / 2 :=
                Nat.add_le_add ((card_edgeFinset_congr _ _).trans_le hIH1)
                  ((card_edgeFinset_congr _ _).trans_le hIH2)
            _ ≤ 3 * (n - 2) / 2 := by omega
        · rw [Preconnected] at hs_not; push Not at hs_not
          obtain ⟨u, v, huv⟩ := hs_not
          let C : Set V :=
            {w | ∃ hw : w ∈ ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Reachable u ⟨w, hw⟩}
          let S₁ : Set V := insert x C
          let S₂ : Set V := Cᶜ
          have hx_notC : x ∉ C := fun ⟨h, _⟩ ↦ h rfl
          have hno_cross : ∀ a b, a ∈ C → b ∈ S₂ → b ≠ x → ¬ G.Adj a b := by
            intro a b ⟨ha, hra⟩ hb hbx hab
            have hbx' : b ∈ ({x}ᶜ : Set V) := hbx
            exact hb ⟨hbx', hra.trans (show (G.induce ({x}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hbx'⟩ from
              hab).reachable⟩
          have hcover : ∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
            intro a b hab
            by_cases ha : a ∈ C
            · refine Or.inl ⟨Or.inr ha, ?_⟩
              by_cases hbx : b = x
              · exact Or.inl hbx
              · by_contra hb
                exact hno_cross a b ha (fun hc ↦ hb (Or.inr hc)) hbx hab
            · by_cases hb : b ∈ C
              · refine Or.inl ⟨?_, Or.inr hb⟩
                by_cases hax : a = x
                · exact Or.inl hax
                · exact (hno_cross b a hb ha hax hab.symm).elim
              · exact Or.inr ⟨ha, hb⟩
          have hinter : ∀ a b, a ∈ S₁ → b ∈ S₁ → a ∈ S₂ → b ∈ S₂ → ¬ G.Adj a b := by
            rintro a b (rfl | ha) (rfl | hb) ha2 hb2 hab
            · exact G.irrefl hab
            · exact hb2 hb
            · exact ha2 ha
            · exact ha2 ha
          have hdeg₁ : ∀ w : S₁, w ≠ ⟨x, Or.inl rfl⟩ → 2 ≤ (G.induce S₁).degree w := by
            intro w hwx
            have hwC : w.1 ∈ C := by
              rcases w.2 with h | h
              · exact (hwx (Subtype.ext h)).elim
              · exact h
            have hnb : ∀ z : V, G.Adj w.1 z → z ∈ S₁ := fun z h ↦ by
              by_cases hzx : z = x
              · exact Or.inl hzx
              · by_contra hz; exact hno_cross w.1 z hwC (fun hc ↦ hz (Or.inr hc)) hzx h
            have hdeg_eq : (G.induce S₁).degree w = G.degree w.1 :=
              (degree_congr _ _).trans (degree_induce_eq_of_neighbors_mem (S := S₁) (w := w) hnb)
            rw [hdeg_eq]
            exact hlow w.1
          have hdeg₂ : ∀ w : S₂, w ≠ ⟨x, hx_notC⟩ → 2 ≤ (G.induce S₂).degree w := by
            intro w hwx
            have hwx' : w.1 ≠ x := fun h ↦ hwx (Subtype.ext h)
            rw [degree_induce_eq_of_neighbors_mem (fun z h hz ↦
              hno_cross z w.1 hz w.2 hwx' h.symm)]
            exact hlow w.1
          have hu_mem : u.1 ∈ C := ⟨u.2, .rfl⟩
          have hv_notC : v.1 ∉ C := fun ⟨_, hr⟩ ↦ huv hr
          have hbip₁ : (G.induce S₁).Colorable 2 :=
            hbip.elim fun c ↦ ⟨c.comp (Embedding.induce _).toHom⟩
          have hbip₂ : (G.induce S₂).Colorable 2 :=
            hbip.elim fun c ↦ ⟨c.comp (Embedding.induce _).toHom⟩
          have hn1_ge : 4 ≤ Fintype.card S₁ :=
            four_le_card_of_bipartite_of_deg_ge_two_compl hbip₁ ⟨x, Or.inl rfl⟩
              ⟨⟨u.1, Or.inr hu_mem⟩, fun h ↦ u.2 (congrArg Subtype.val h)⟩ hdeg₁
          have hn2_ge : 4 ≤ Fintype.card S₂ :=
            four_le_card_of_bipartite_of_deg_ge_two_compl hbip₂ ⟨x, hx_notC⟩
              ⟨⟨v.1, hv_notC⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩ hdeg₂
          have hcardS₁ : Fintype.card S₁ = Fintype.card C + 1 := by
            rw [← Set.toFinset_card, show S₁.toFinset = insert x C.toFinset from by
              ext y; simp [S₁], Finset.card_insert_of_notMem (by simpa using hx_notC),
              Set.toFinset_card]
          have hsum_n : Fintype.card S₁ + Fintype.card S₂ = n + 1 := by
            have h1 := Fintype.card_subtype_compl (· ∈ C)
            have h2 := Fintype.card_subtype_le (· ∈ C)
            change Fintype.card S₂ = Fintype.card V - Fintype.card C at h1
            omega
          have hIH1 := ih (Fintype.card S₁) (by omega) hn1_ge rfl hbip₁ (fun h ↦ hcyc h.of_induce)
          have hIH2 := ih (Fintype.card S₂) (by omega) hn2_ge rfl hbip₂ (fun h ↦ hcyc h.of_induce)
          have heqE := card_edgeFinset_union_of_no_cross hcover hinter
          exact (heqE.trans_le (Nat.add_le_add
            ((card_edgeFinset_congr _ _).trans_le hIH1)
            ((card_edgeFinset_congr _ _).trans_le hIH2))).trans (by omega)

/-- Natural-number form of the bipartite edge bound: every finite bipartite graph on $n \ge 4$
vertices containing no $(0 \bmod 4)$-cycle has at most $3 (n - 2) / 2$ edges. -/
theorem leBipartite_nat {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hbip : G.Colorable 2) (hcyc : ¬ HasCycleDivFour G) :
    G.edgeFinset.card ≤ 3 * (Fintype.card V - 2) / 2 :=
  leBipartite_nat_aux (Fintype.card V) hn rfl hbip hcyc

/-- Every finite bipartite graph $G$ of order $n \ge 4$ containing no cycle of length divisible by
$4$ has at most $\lfloor \frac{3}{2}(n - 2) \rfloor$ edges. -/
theorem leBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hbip : G.Colorable 2) (hcyc : ¬ HasCycleDivFour G) :
    (G.edgeFinset.card : ℤ) ≤ ⌊(3 : ℚ) / 2 * ((Fintype.card V : ℚ) - 2)⌋ :=
  (le_floor_three_halves_sub_two_iff (by omega)).mp (leBipartite_nat hn hbip hcyc)

/-- Sharpness and non-vacuity witness: the $6$-cycle `cycleGraph 6` is bipartite, has no
$(0 \bmod 4)$-cycle, and attains equality
$e(C_6) = 6 = \lfloor \frac{3}{2}(6 - 2) \rfloor$. -/
theorem leBipartite_sharp_cycleGraph_six :
    (cycleGraph 6).Colorable 2 ∧ ¬ HasCycleDivFour (cycleGraph 6) ∧
      ((cycleGraph 6).edgeFinset.card : ℤ) =
        ⌊(3 : ℚ) / 2 * ((Fintype.card (Fin 6) : ℚ) - 2)⌋ := by
  have hbip : (cycleGraph 6).Colorable 2 := by
    refine ⟨Coloring.mk (fun v : Fin 6 ↦ ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    have hvalid : ∀ u v : Fin 6, (cycleGraph 6).Adj u v →
        (⟨u.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠ ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
      decide
    exact fun {u v} huv ↦ hvalid u v huv
  have hno4 : ¬ HasCycleDivFour (cycleGraph 6) := by
    rintro ⟨v, c, hc, hdvd⟩
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hle : c.length ≤ 6 := by
      have hlt := hc.isPath_tail.length_lt
      have hlen := c.length_tail_add_one hc.not_nil
      simp only [Fintype.card_fin] at hlt; omega
    have h4 : c.length = 4 := by omega
    rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4', _ | _⟩⟩⟩⟩
    · simp at h4
    · simp at h4
    · simp at h4
    · simp at h4
    · rename_i v₂ v₃ v₄
      have hnd := hc.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hstep : ∀ x y : Fin 6, (cycleGraph 6).Adj x y → y = x + 1 ∨ y = x - 1 := by decide
      rcases hstep v v₂ h1 with rfl | rfl
      · rcases hstep (v + 1) v₃ h2 with rfl | h3eq
        · rcases hstep (v + 1 + 1) v₄ h3' with rfl | h4eq
          · rcases hstep (v + 1 + 1 + 1) v h4' with h | h
            · exact (by decide : ∀ x : Fin 6, x ≠ x + 1 + 1 + 1 + 1) v h
            · exact (by decide : ∀ x : Fin 6, x ≠ x + 1 + 1 + 1 - 1) v h
          · exact hnd.1.2.1 ((by decide : ∀ x : Fin 6, x + 1 = x + 1 + 1 - 1) v |>.trans h4eq.symm)
        · exact hnd.2.1.2 (h3eq.trans ((by decide : ∀ x : Fin 6, x + 1 - 1 = x) v))
      · rcases hstep (v - 1) v₃ h2 with h3eq | rfl
        · exact hnd.2.1.2 (h3eq.trans ((by decide : ∀ x : Fin 6, x - 1 + 1 = x) v))
        · rcases hstep (v - 1 - 1) v₄ h3' with h4eq | rfl
          · exact hnd.1.2.1 ((by decide : ∀ x : Fin 6, x - 1 = x - 1 - 1 + 1) v |>.trans h4eq.symm)
          · rcases hstep (v - 1 - 1 - 1) v h4' with h | h
            · exact (by decide : ∀ x : Fin 6, x ≠ x - 1 - 1 - 1 + 1) v h
            · exact (by decide : ∀ x : Fin 6, x ≠ x - 1 - 1 - 1 - 1) v h
    · simp only [Walk.length_cons] at h4; omega
  refine ⟨hbip, hno4, ?_⟩
  rw [Fintype.card_fin, floor_three_halves_sub_two_eq (by decide)]
  norm_cast

end MainBound

end Papers.arxiv_2312_09999
