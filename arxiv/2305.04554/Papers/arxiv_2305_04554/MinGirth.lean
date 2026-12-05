module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs
public import Papers.arxiv_2305_04554.PendantShift
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

/-!
# Minimum Sombor Index with Given Girth and Unicyclic Lower Bound (arXiv:2305.04554)

This module formalizes Theorems 2.3 and 2.4 (`main.tex:212-231`) of Batmend Horoldagva and
Chunlei Xu, *"On Sombor Index of Graphs"* (`arXiv:2305.04554`), including the boundary-case
counterexample and sharp repair at $g = n - 1$:

- Exact formulas and graph-theoretic properties of `tadpoleGraph` ($T_{g,l}$) and `unicyclicStar`
  ($C_{n,1}$): `tadpoleGraph_isUnicyclic`, `tadpoleGraph_girth`, `somborIndex_tadpoleGraph`,
  `somborIndex_unicyclicStar_one`, and `somborIndex_tadpole_lt_unicyclicStar_one`.
- **Repaired Theorem 2.3 (`th11` & `eq010`, `main.tex:213-221`)**:
  `min_somborIndex_girth_characterization` and `somborIndex_ge_of_girth_lt`.
- **Boundary-case counterexample (`main.tex:213`)**: `thm23_literal_counterexample`, showing that at
  $n = 4, g = 3$, the unique minimizer $C_{4,1}$ has no pendent path of length $\ge 2$.
- **Theorem 2.4 (`main.tex:224-231`)**: `somborIndex_cycleGraph_lt_of_unicyclic_not_iso`, showing
  $SO(C_n) < SO(G)$ for every unicyclic graph $G \not\cong C_n$.
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

/-! ### 1. Exact properties and Sombor indices of `cycleGraph`, `tadpoleGraph`, and `C_{n,1}` -/

section ExactFormulas

private lemma fin_sub_one_ne_add_one {g' : ℕ} (hg' : 1 ≤ g') (v : Fin (g' + 2)) :
    v - 1 ≠ v + 1 := by
  intro heq
  have h2 : (1 : Fin (g' + 2)) + 1 = 0 := by
    have h1 : (v + 1) - (v - 1) = 0 := sub_eq_zero.mpr heq.symm
    have h3 : (v + 1) - (v - 1) = (1 : Fin (g' + 2)) + 1 := by abel
    exact h3.symm.trans h1
  have hval : ((1 : Fin (g' + 2)) + 1).val = 0 := congrArg Fin.val h2
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < g' + 2)] at hval

private lemma cycleGraph_degree (g : ℕ) (hg : 3 ≤ g) (v : Fin g) :
    (cycleGraph g).degree v = 2 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hnb : (cycleGraph (g' + 2)).neighborFinset v = {v - 1, v + 1} := by
    ext u
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · left; rw [eq_add_of_sub_eq h]; abel_nf
      · right; exact eq_add_of_sub_eq' h
    · rintro (rfl | rfl)
      · left; abel_nf
      · right; abel_nf
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_pair (fin_sub_one_ne_add_one (by omega) v)]

private lemma somborIndex_cycleGraph_eq (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).somborIndex = 2 * (n : ℝ) * Real.sqrt 2 := by
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := cycleGraph_degree n hn
  rw [hreg.somborIndex_eq, SimpleGraph.card_edgeFinset_cycleGraph hn]
  push_cast
  ring

private lemma isUnicyclic_girth_eq_length_of_isCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) : G.girth = c.length := by
  obtain ⟨a, w, hw, hgw⟩ := SimpleGraph.exists_girth_eq_length.mpr hG.not_isAcyclic
  have huniq : SimpleCycle.ofWalk w hw = SimpleCycle.ofWalk c hc :=
    hG.existsUnique_simpleCycle.unique trivial trivial
  have hlen := congrArg SimpleCycle.length huniq
  rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk] at hlen
  exact hgw.trans hlen

private lemma tadpoleGraph_connected (g l : ℕ) (hg : 3 ≤ g) :
    (tadpoleGraph g l).Connected := by
  let v₀ : Fin g ⊕ Fin l := Sum.inl ⟨0, by omega⟩
  have hreach : ∀ x : Fin g ⊕ Fin l, (tadpoleGraph g l).Reachable v₀ x := by
    rintro (i | j)
    · rcases SimpleGraph.preconnected_cycleGraph ⟨0, by omega⟩ i with ⟨w⟩
      exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
    · have htail : ∀ k : ℕ, ∀ hk : k < l, (tadpoleGraph g l).Reachable v₀ (Sum.inr ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero =>
          intro hk
          exact SimpleGraph.Adj.reachable (show (tadpoleGraph g l).Adj v₀ (Sum.inr ⟨0, hk⟩) from
            ⟨rfl, rfl⟩)
        | succ k ih =>
          intro hk
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
      exact htail j.val j.isLt
  have : Nonempty (Fin g ⊕ Fin l) := ⟨v₀⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma tadpoleGraph_degree_inl_zero (g l : ℕ) (hg : 3 ≤ g) (hl : 1 ≤ l) :
    (tadpoleGraph g l).degree (Sum.inl ⟨0, by omega⟩) = 3 := by
  let z0 : Fin g := ⟨0, by omega⟩
  let f : Fin g ↪ Fin g ⊕ Fin l := ⟨Sum.inl, Sum.inl_injective⟩
  have hnb : (tadpoleGraph g l).neighborFinset (Sum.inl z0) =
      insert (Sum.inr ⟨0, by omega⟩) (((cycleGraph g).neighborFinset z0).map f) := by
    ext x; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    rcases x with i | j
    · simp only [tadpoleGraph_adj_inl_inl, Sum.inl_ne_inr, false_or, f,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, mem_neighborFinset]
    · simp only [tadpoleGraph_adj_inl_inr, Sum.inr.injEq, Fin.ext_iff, f,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_notMem (by simp [f]), Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree g hg z0]

private lemma tadpoleGraph_degree_inl_ne_zero (g l : ℕ) (hg : 3 ≤ g) (i : Fin g)
    (hi : i.val ≠ 0) :
    (tadpoleGraph g l).degree (Sum.inl i) = 2 := by
  let f : Fin g ↪ Fin g ⊕ Fin l := ⟨Sum.inl, Sum.inl_injective⟩
  have hnb : (tadpoleGraph g l).neighborFinset (Sum.inl i) =
      ((cycleGraph g).neighborFinset i).map f := by
    ext x; rw [mem_neighborFinset, Finset.mem_map]
    rcases x with j | j
    · simp [tadpoleGraph_adj_inl_inl, f, mem_neighborFinset]
    · simp [tadpoleGraph_adj_inl_inr, hi, f]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree g hg i]

private lemma tadpoleGraph_degree_inr_of_eq_one (g : ℕ) (hg : 3 ≤ g) (j : Fin 1) :
    (tadpoleGraph g 1).degree (Sum.inr j) = 1 := by
  have hg0 : 0 < g := by omega
  have hnb : (tadpoleGraph g 1).neighborFinset (Sum.inr j) = {Sum.inl ⟨0, hg0⟩} := by
    ext x; rw [mem_neighborFinset, Finset.mem_singleton]
    rcases x with i | k
    · exact ⟨fun h ↦ congrArg Sum.inl (Fin.ext h.2), fun h ↦ by
        have hi : i = ⟨0, hg0⟩ := Sum.inl.inj h; subst hi; exact ⟨by omega, rfl⟩⟩
    · simp only [tadpoleGraph_adj_inr_inr, reduceCtorEq, iff_false]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma tadpoleGraph_degree_inr_zero_of_two_le (g l : ℕ) (hg : 3 ≤ g) (hl : 2 ≤ l) :
    (tadpoleGraph g l).degree (Sum.inr ⟨0, by omega⟩) = 2 := by
  have hg0 : 0 < g := by omega
  have hnb : (tadpoleGraph g l).neighborFinset (Sum.inr ⟨0, by omega⟩) =
      {Sum.inl ⟨0, hg0⟩, Sum.inr ⟨1, by omega⟩} := by
    ext x; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases x with i | k
    · simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    · simp only [tadpoleGraph_adj_inr_inr, reduceCtorEq, false_or, or_false, Sum.inr.injEq,
        Fin.ext_iff]; constructor <;> omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]

private lemma tadpoleGraph_degree_inr_last_of_two_le (g l : ℕ) (hl : 2 ≤ l) :
    (tadpoleGraph g l).degree (Sum.inr ⟨l - 1, by omega⟩) = 1 := by
  have hnb : (tadpoleGraph g l).neighborFinset (Sum.inr ⟨l - 1, by omega⟩) =
      {Sum.inr ⟨l - 2, by omega⟩} := by
    ext x; rw [mem_neighborFinset, Finset.mem_singleton]
    rcases x with i | k
    · simp only [reduceCtorEq, iff_false]; intro h; have := h.1; dsimp at this; omega
    · simp only [tadpoleGraph_adj_inr_inr, Sum.inr.injEq, Fin.ext_iff]
      have hk := k.isLt
      change (l - 1) + 1 = k.val ∨ k.val + 1 = l - 1 ↔ k.val = l - 2; constructor <;> omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma tadpoleGraph_degree_inr_mid (g l : ℕ) (j : Fin l) (hj0 : 0 < j.val)
    (hj1 : j.val + 1 < l) :
    (tadpoleGraph g l).degree (Sum.inr j) = 2 := by
  have hnb : (tadpoleGraph g l).neighborFinset (Sum.inr j) =
      {Sum.inr ⟨j.val - 1, by omega⟩, Sum.inr ⟨j.val + 1, by omega⟩} := by
    ext x; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases x with i | k
    · simp only [reduceCtorEq, or_self, iff_false]; intro h; have := h.1; omega
    · simp only [tadpoleGraph_adj_inr_inr, Sum.inr.injEq, Fin.ext_iff]; omega
  have hne : (Sum.inr ⟨j.val - 1, by omega⟩ : Fin g ⊕ Fin l) ≠ Sum.inr ⟨j.val + 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private lemma tadpoleGraph_card_edgeFinset (g l : ℕ) (hg : 3 ≤ g) :
    (tadpoleGraph g l).edgeFinset.card = g + l := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (tadpoleGraph g l)
  rw [Fintype.sum_sum_type] at hhand
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hdeg : ∀ i : Fin g, (tadpoleGraph g 0).degree (Sum.inl i) = 2 := fun i ↦ by
      let f : Fin g ↪ Fin g ⊕ Fin 0 := ⟨Sum.inl, Sum.inl_injective⟩
      have hnb : (tadpoleGraph g 0).neighborFinset (Sum.inl i) =
          ((cycleGraph g).neighborFinset i).map f := by
        ext x; rcases x with j | j
        · simp [mem_neighborFinset, tadpoleGraph_adj_inl_inl, f]
        · exact Fin.elim0 j
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map,
        SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree g hg i]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hhand; omega
  · have hsum_inl : ∑ i : Fin g, (tadpoleGraph g l).degree (Sum.inl i) = 2 * g + 1 := by
      let z0 : Fin g := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
        tadpoleGraph_degree_inl_zero g l hg hl1]
      have hrest : ∀ i ∈ Finset.univ.erase z0, (tadpoleGraph g l).degree (Sum.inl i) = 2 :=
        fun i hi ↦ tadpoleGraph_degree_inl_ne_zero g l hg i
          (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; omega
    have hsum_inr : ∑ j : Fin l, (tadpoleGraph g l).degree (Sum.inr j) = 2 * l - 1 := by
      by_cases hl : l = 1
      · subst hl; simp [tadpoleGraph_degree_inr_of_eq_one g hg]
      · have hl2 : 2 ≤ l := by omega
        let jl : Fin l := ⟨l - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jl),
          tadpoleGraph_degree_inr_last_of_two_le g l hl2]
        have hrest : ∀ j ∈ Finset.univ.erase jl, (tadpoleGraph g l).degree (Sum.inr j) = 2 := by
          intro j hj
          have hj_ne : j.val ≠ l - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hj0 : j.val = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
            exact tadpoleGraph_degree_inr_zero_of_two_le g l hg hl2
          · exact tadpoleGraph_degree_inr_mid g l j (by omega) (by omega)
        rw [Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ jl), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; omega
    rw [hsum_inl, hsum_inr] at hhand; omega

/-- The tadpole graph $T_{g,l}$ is unicyclic for all $g \ge 3$ and $l \ge 0$. -/
theorem tadpoleGraph_isUnicyclic (g l : ℕ) (hg : 3 ≤ g) :
    (tadpoleGraph g l).IsUnicyclic := by
  rw [SimpleGraph.isUnicyclic_iff]
  refine ⟨tadpoleGraph_connected g l hg, ?_⟩
  rw [tadpoleGraph_card_edgeFinset g l hg, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- The tadpole graph $T_{g,l}$ has girth $g$ for all $g \ge 3$ and $l \ge 0$. -/
theorem tadpoleGraph_girth (g l : ℕ) (hg : 3 ≤ g) :
    (tadpoleGraph g l).girth = g := by
  obtain ⟨u, w, hw, hglen⟩ :=
    SimpleGraph.exists_girth_eq_length.mpr (SimpleGraph.not_isAcyclic_cycleGraph hg)
  rw [SimpleGraph.girth_cycleGraph_of_three_le hg] at hglen
  let f : cycleGraph g ↪g tadpoleGraph g l := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  rw [isUnicyclic_girth_eq_length_of_isCycle (tadpoleGraph_isUnicyclic g l hg)
    (hw.map (f := f.toHom) f.injective)]
  simp [hglen]

/-- Exact Sombor index of the tadpole graph $T_{g,l}$ for $g \ge 3$ and $l \ge 2$
(`main.tex:218`). -/
theorem somborIndex_tadpoleGraph (g l : ℕ) (hg : 3 ≤ g) (hl : 2 ≤ l) :
    (tadpoleGraph g l).somborIndex =
      Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((g + l : ℝ) - 4) := by
  let G := tadpoleGraph g l
  let v3 : Fin g ⊕ Fin l := Sum.inl ⟨0, by omega⟩
  let v1 : Fin g ⊕ Fin l := Sum.inr ⟨l - 1, by omega⟩
  have hv31 : v3 ≠ v1 := by simp [v3, v1]
  have hdeg3 : G.degree v3 = 3 := tadpoleGraph_degree_inl_zero g l hg (by omega)
  have hdeg1 : G.degree v1 = 1 := tadpoleGraph_degree_inr_last_of_two_le g l hl
  have hdeg_other : ∀ x : Fin g ⊕ Fin l, x ≠ v3 → x ≠ v1 → G.degree x = 2 := by
    rintro (i | j) hx3 hx1
    · exact tadpoleGraph_degree_inl_ne_zero g l hg i (fun h ↦ hx3 (congrArg Sum.inl (Fin.ext h)))
    · have hj : j.val ≠ l - 1 := fun h ↦ hx1 (congrArg Sum.inr (Fin.ext h))
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
        exact tadpoleGraph_degree_inr_zero_of_two_le g l hg hl
      · exact tadpoleGraph_degree_inr_mid g l j (by omega) (by omega)
  have hnadj : ¬ G.Adj v3 v1 := fun h ↦ by have := h.2; dsimp [v1] at this; omega
  let I3 := G.incidenceFinset v3; let I1 := G.incidenceFinset v1
  let R := G.edgeFinset \ (I3 ∪ I1)
  have hsub : I3 ∪ I1 ⊆ G.edgeFinset := Finset.union_subset
    (fun e he ↦ G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp he).1)
    (fun e he ↦ G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp he).1)
  have hdisj_I : Disjoint I3 I1 := Finset.disjoint_left.mpr fun e he3 he1 ↦ by
    have h3 := G.mem_incidenceFinset.mp he3; have h1 := G.mem_incidenceFinset.mp he1
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := h3.1
      rcases Sym2.mem_iff.mp h3.2 with ha3 | hb3 <;> rcases Sym2.mem_iff.mp h1.2 with ha1 | hb1
      · exact hv31 (ha3.trans ha1.symm)
      · exact hnadj (ha3 ▸ hb1 ▸ hab)
      · exact hnadj (hb3 ▸ ha1 ▸ hab.symm)
      · exact hv31 (hb3.trans hb1.symm)
  have hI3_card : I3.card = 3 := by rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg3]
  have hI1_card : I1.card = 1 := by rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg1]
  have hR_card : R.card = g + l - 4 := by
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_union_of_disjoint hdisj_I, hI3_card, hI1_card,
      tadpoleGraph_card_edgeFinset g l hg] at hcard; omega
  rw [somborIndex_eq_sum_edgeFinset G]
  let w : Sym2 (Fin g ⊕ Fin l) → ℝ :=
    Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v), fun _ _ ↦ somborTerm_comm _ _⟩
  have hsplit : ∑ e ∈ G.edgeFinset, w e =
      (∑ e ∈ I3, w e) + (∑ e ∈ I1, w e) + (∑ e ∈ R, w e) := by
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj_I]; ring
  have hsum_I3 : ∑ e ∈ I3, w e = 3 * Real.sqrt 13 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ Real.sqrt 13) fun e he ↦ by
      have h3 := G.mem_incidenceFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := h3.1
        change somborTerm (G.degree a) (G.degree b) = Real.sqrt 13
        rcases Sym2.mem_iff.mp h3.2 with ha3 | hb3
        · rw [← ha3, hdeg3, hdeg_other b (ha3 ▸ hab.ne.symm) (fun h ↦ hnadj (ha3 ▸ h ▸ hab)),
            somborTerm_def]; norm_num
        · rw [← hb3, hdeg_other a (hb3 ▸ hab.ne) (fun h ↦ hnadj (hb3 ▸ h ▸ hab.symm)),
            hdeg3, somborTerm_def]; norm_num,
      Finset.sum_const, hI3_card, nsmul_eq_mul]; norm_num
  have hsum_I1 : ∑ e ∈ I1, w e = Real.sqrt 5 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ Real.sqrt 5) fun e he ↦ by
      have h1 := G.mem_incidenceFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := h1.1
        change somborTerm (G.degree a) (G.degree b) = Real.sqrt 5
        rcases Sym2.mem_iff.mp h1.2 with ha1 | hb1
        · rw [← ha1, hdeg1, hdeg_other b (fun h ↦ hnadj (h ▸ ha1 ▸ hab.symm)) (ha1 ▸ hab.ne.symm),
            somborTerm_def]; norm_num
        · rw [← hb1, hdeg_other a (fun h ↦ hnadj (h ▸ hb1 ▸ hab)) (hb1 ▸ hab.ne),
            hdeg1, somborTerm_def]; norm_num,
      Finset.sum_const, hI1_card, nsmul_eq_mul]; norm_num
  have hsum_R : ∑ e ∈ R, w e = 2 * Real.sqrt 2 * ((g + l : ℝ) - 4) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2 * Real.sqrt 2) fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heE, heU⟩
      have he3 : e ∉ I3 := fun h ↦ heU (Finset.mem_union_left _ h)
      have he1 : e ∉ I1 := fun h ↦ heU (Finset.mem_union_right _ h)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp heE
        change somborTerm (G.degree a) (G.degree b) = 2 * Real.sqrt 2
        rw [hdeg_other a (fun h ↦ he3 (G.mem_incidenceFinset.mpr ⟨hab, by simp [h]⟩))
            (fun h ↦ he1 (G.mem_incidenceFinset.mpr ⟨hab, by simp [h]⟩)),
          hdeg_other b (fun h ↦ he3 (G.mem_incidenceFinset.mpr ⟨hab, by simp [h]⟩))
            (fun h ↦ he1 (G.mem_incidenceFinset.mpr ⟨hab, by simp [h]⟩)), somborTerm_def]
        have h8 : ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 2 ^ 2 * 2 := by norm_num
        rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
      Finset.sum_const, hR_card, nsmul_eq_mul]
    have hcast : ((g + l - 4 : ℕ) : ℝ) = (g + l : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast]; ring
  change ∑ e ∈ G.edgeFinset, w e = _
  rw [hsplit, hsum_I3, hsum_I1, hsum_R]; ring

private def tadpoleGraphOneIsoUnicyclicStar (g : ℕ) (hg : 0 < g) :
    tadpoleGraph g 1 ≃g unicyclicStar g 1 hg where
  toFun := Sum.elim Sum.inl fun j ↦ Sum.inr ⟨⟨0, hg⟩, by simpa using j⟩
  invFun := Sum.elim Sum.inl fun _ ↦ Sum.inr ⟨0, Nat.zero_lt_one⟩
  left_inv := Sum.rec (fun _ ↦ rfl) fun j ↦
    congrArg Sum.inr (Fin.ext (by have := j.isLt; omega))
  right_inv := by
    rintro (i | ⟨w, j⟩)
    · rfl
    · have hw : w = ⟨0, hg⟩ := by
        by_contra hne
        have h0 : (if w = ⟨0, hg⟩ then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim
        exact Fin.elim0 (h0 ▸ j)
      subst hw
      refine congrArg Sum.inr (Sigma.ext rfl ?_)
      have hj0 : j.val = 0 := by have hlt := j.isLt; simp only [↓reduceIte] at hlt; omega
      exact (Fin.heq_ext_iff (by simp)).mpr (by simpa using hj0.symm)
  map_rel_iff' := by
    rintro (i | j) (k | m)
    · rfl
    · change (i = ⟨0, hg⟩) ↔ (i.val = 0 ∧ m.val = 0)
      have hm : m.val = 0 := by have := m.isLt; omega
      rw [hm]; simp [Fin.ext_iff]
    · change (k = ⟨0, hg⟩) ↔ (j.val = 0 ∧ k.val = 0)
      have hj : j.val = 0 := by have := j.isLt; omega
      rw [hj]; simp [Fin.ext_iff]
    · change False ↔ (j.val + 1 = m.val ∨ m.val + 1 = j.val)
      exact ⟨False.elim, fun h ↦ by have := j.isLt; have := m.isLt; omega⟩

/-- Exact Sombor index of $C_{n,1}$ (`unicyclicStar (n - 1) 1 _`) for $n \ge 4$
(`main.tex:220`). -/
theorem somborIndex_unicyclicStar_one (n : ℕ) (hn : 4 ≤ n) :
    (unicyclicStar (n - 1) 1 (by omega)).somborIndex =
      2 * Real.sqrt 2 * ((n : ℝ) - 3) + 2 * Real.sqrt 13 + Real.sqrt 10 := by
  rw [somborIndex_unicyclicStar (n - 1) 1 (by omega)]
  have hcast : ((n - 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]; norm_num; ring

/-- Strict inequality showing that the tadpole lower bound is strictly below $SO(C_{n,1})$
(`main.tex:220`). -/
theorem somborIndex_tadpole_lt_unicyclicStar_one (n : ℕ) (hn : 4 ≤ n) :
    Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((n : ℝ) - 4) <
      (unicyclicStar (n - 1) 1 (by omega)).somborIndex := by
  rw [somborIndex_unicyclicStar_one n hn]
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h10 : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hmul1 : Real.sqrt 5 * Real.sqrt 13 = Real.sqrt 65 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hmul2 : (2 * Real.sqrt 2) * Real.sqrt 10 = Real.sqrt 80 := by
    have h8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [h8, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hlt : Real.sqrt 65 < Real.sqrt 80 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_lt : (Real.sqrt 5 + Real.sqrt 13) ^ 2 < (2 * Real.sqrt 2 + Real.sqrt 10) ^ 2 := by
    nlinarith
  nlinarith

end ExactFormulas

/-! ### 2. Structural lemmas for minimizers with given girth -/

section WalkHelpers

variable {V : Type*}

private lemma connected_deleteEdges_of_not_isBridge {G : SimpleGraph V}
    (hG : G.Connected) {a b : V} (hnb : ¬ G.IsBridge s(a, b)) :
    (G.deleteEdges {s(a, b)}).Connected := by
  classical
  have hab : (G.deleteEdges {s(a, b)}).Reachable a b := by
    simpa [SimpleGraph.isBridge_iff] using hnb
  have : Nonempty V := hG.nonempty
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv q ih =>
    by_cases he : s(u, v) = s(a, b)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab.trans ih
      · exact hab.symm.trans ih
    · exact (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
        ⟨huv, by simpa using he⟩)).trans ih

private lemma walk_isCycle_transfer {G H : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hsub : ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    (c.transfer H hsub).IsCycle := by
  refine ⟨⟨⟨by rw [SimpleGraph.Walk.edges_transfer]; exact hc.edges_nodup⟩, ?_⟩,
    by rw [SimpleGraph.Walk.support_transfer]; exact hc.support_nodup⟩
  intro hnil
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons _ _ => cases hnil

private lemma getVert_inj_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  have hidx := (List.nodup_iff_injective_getElem.mp hp.support_nodup)
    (a₁ := ⟨i, by rw [p.length_support]; omega⟩)
    (a₂ := ⟨j, by rw [p.length_support]; omega⟩) heq
  exact congrArg Fin.val hidx

private lemma cycle_getVert_inj {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {g : ℕ} (hg : c.length = g) :
    Function.Injective (fun i : Fin g ↦ c.getVert i.val) := by
  have hg3 : 3 ≤ g := hg ▸ hc.three_le_length
  have hlen_tail : c.support.tail.length = g := by
    rw [List.length_tail, c.length_support, hg]; omega
  have hget : ∀ i : Fin g, c.getVert i.val =
      c.support.tail[if i.val = 0 then g - 1 else i.val - 1]'(by split_ifs <;> omega) := by
    intro i
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      have h0 : c.getVert 0 = c.getVert g := by
        rw [SimpleGraph.Walk.getVert_zero, ← hg, SimpleGraph.Walk.getVert_length]
      rw [h0, c.getVert_eq_support_getElem (by omega), List.getElem_tail]
      congr 1; omega
    · simp only [hi0, ↓reduceIte]
      rw [c.getVert_eq_support_getElem (by omega), List.getElem_tail]
      congr 1; omega
  intro i j hij
  dsimp only at hij
  rw [hget i, hget j] at hij
  have hidx := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
    (a₁ := ⟨if i.val = 0 then g - 1 else i.val - 1, by split_ifs <;> omega⟩)
    (a₂ := ⟨if j.val = 0 then g - 1 else j.val - 1, by split_ifs <;> omega⟩) hij
  have hval := congrArg Fin.val hidx
  dsimp only at hval
  apply Fin.ext
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte] at hval <;>
    omega

private lemma cycle_getVert_adj {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {g : ℕ} (hg : c.length = g) (i j : Fin g) (hij : (cycleGraph g).Adj i j) :
    G.Adj (c.getVert i.val) (c.getVert j.val) := by
  have hg3 : 3 ≤ g := hg ▸ hc.three_le_length
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hstep : ∀ k : Fin (g' + 2), G.Adj (c.getVert k.val) (c.getVert (k + 1).val) := by
    intro k
    have hval : (k + 1).val = (k.val + 1) % (g' + 2) := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < g' + 2)]
    rw [hval]
    by_cases hlt : k.val + 1 < g' + 2
    · rw [Nat.mod_eq_of_lt hlt]; exact c.adj_getVert_succ (by omega)
    · have heq : k.val + 1 = g' + 2 := by omega
      rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      have hadj := c.adj_getVert_succ (i := k.val) (by omega)
      have hlen : k.val + 1 = c.length := by omega
      rwa [hlen, SimpleGraph.Walk.getVert_length] at hadj
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with h1 | h2
  · have : i = j + 1 := eq_add_of_sub_eq' h1
    rw [this]; exact (hstep j).symm
  · have : j = i + 1 := eq_add_of_sub_eq' h2
    rw [this]; exact hstep i

private lemma mem_cycle_support_iff_exists_getVert {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    {g : ℕ} (hg : c.length = g) (hg0 : 0 < g) (v : V) :
    v ∈ c.support ↔ ∃ i : Fin g, c.getVert i.val = v := by
  constructor
  · intro hv
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
    rw [c.length_support, hg] at hk
    by_cases hkg : k = g
    · refine ⟨⟨0, hg0⟩, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero, ← SimpleGraph.Walk.getVert_length c,
        c.getVert_eq_support_getElem le_rfl]
      simpa [hg, hkg] using hkv
    · refine ⟨⟨k, by omega⟩, ?_⟩
      rw [c.getVert_eq_support_getElem (by omega)]; exact hkv
  · rintro ⟨i, rfl⟩; exact SimpleGraph.Walk.getVert_mem_support c i.val

private lemma exists_two_neighbors_in_cycle {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ G.Adj v a ∧ G.Adj v b := by
  have hg3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨g', hg'⟩ : ∃ g', c.length = g' + 2 := ⟨c.length - 2, by omega⟩
  obtain ⟨i, rfl⟩ := (mem_cycle_support_iff_exists_getVert hg' (by omega) v).mp hv
  exact ⟨c.getVert (i - 1).val, c.getVert (i + 1).val,
    fun h ↦ fin_sub_one_ne_add_one (by omega) i (cycle_getVert_inj hc hg' h),
    SimpleGraph.Walk.getVert_mem_support c _, SimpleGraph.Walk.getVert_mem_support c _,
    cycle_getVert_adj hc hg' i (i - 1) (by rw [SimpleGraph.cycleGraph_adj]; left; abel_nf),
    cycle_getVert_adj hc hg' i (i + 1) (by rw [SimpleGraph.cycleGraph_adj]; right; abel_nf)⟩

private lemma card_cycle_support_toFinset [DecidableEq V] {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have hg3 : 3 ≤ c.length := hc.three_le_length
  have himg : c.support.toFinset = Finset.univ.image (fun i : Fin c.length ↦ c.getVert i.val) := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact mem_cycle_support_iff_exists_getVert rfl (by omega) v
  rw [himg, Finset.card_image_of_injective _ (cycle_getVert_inj hc rfl), Finset.card_univ,
    Fintype.card_fin]

end WalkHelpers

section MinGirthStructure

variable {V : Type*} [Fintype V]

private lemma eq_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {a w b : V} (hd : G.degree a = 1) (haw : G.Adj a w) (hab : G.Adj a b) : b = w := by
  classical
  have hnb : ({w} : Finset V) = G.neighborFinset a := Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by
      rw [Finset.mem_singleton] at hz; subst z; exact (G.mem_neighborFinset a w).mpr haw)
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_singleton])
  exact Finset.mem_singleton.mp (by rw [hnb]; exact (G.mem_neighborFinset a b).mpr hab)

private lemma mem_of_degree_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {a w₁ w₂ b : V} (hd : G.degree a = 2) (hne : w₁ ≠ w₂)
    (h1 : G.Adj a w₁) (h2 : G.Adj a w₂) (hab : G.Adj a b) : b = w₁ ∨ b = w₂ := by
  classical
  have hnb : ({w₁, w₂} : Finset V) = G.neighborFinset a := Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by
      rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_pair hne])
  have hbm : b ∈ ({w₁, w₂} : Finset V) := by rw [hnb]; exact (G.mem_neighborFinset a b).mpr hab
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hbm

private lemma three_le_degree_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b₁ b₂ : V} (hab₁ : a ≠ b₁) (hab₂ : a ≠ b₂) (hbne : b₁ ≠ b₂)
    (ha : G.Adj v a) (hb₁ : G.Adj v b₁) (hb₂ : G.Adj v b₂) : 3 ≤ G.degree v := by
  classical
  have hsub : ({a, b₁, b₂} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b₁, b₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab₁, hab₂]), Finset.card_pair hbne]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard]
  exact Finset.card_le_card hsub

private lemma isUnicyclic_of_isMinSomborIn_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : ℕ} (hMin : IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = g) G) (hg : 3 ≤ g) :
    G.IsUnicyclic := by
  classical
  rw [isMinSomborIn_def] at hMin
  have hConn : G.Connected := hMin.1.1; have hGirth : G.girth = g := hMin.1.2
  have hCyc : ¬ G.IsAcyclic := fun hA ↦ by have := hA.girth_eq_zero; omega
  obtain ⟨u₀, c, hc, hclen⟩ := SimpleGraph.exists_girth_eq_length.mpr hCyc
  have hclen_g : c.length = g := hclen.symm.trans hGirth
  let γ₀ : SimpleCycle G := SimpleCycle.ofWalk c hc
  have hall : ∀ γ : SimpleCycle G, γ = γ₀ := fun γ ↦ by
    by_contra hne
    have hnot_sub : ¬ γ.edges ⊆ γ₀.edges := fun hsub ↦ by
      obtain ⟨w₀, p, hp, hp_eq⟩ := γ.exists_ofWalk_eq
      have hglen : g ≤ γ.length := by
        rw [← hGirth, ← hp_eq, SimpleCycle.length_ofWalk]; exact hp.girth_le_length
      have hcard : γ₀.edges.card ≤ γ.edges.card := by
        change γ₀.length ≤ γ.length; rw [SimpleCycle.length_ofWalk, hclen_g]; exact hglen
      exact hne (SimpleCycle.ext (Finset.eq_of_subset_of_card_le hsub hcard))
    obtain ⟨e, heγ, he0⟩ := Finset.not_subset.mp hnot_sub
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := γ.edges_subset_edgeSet heγ
      have hnb : ¬ G.IsBridge s(a, b) := by
        rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hab]; push Not
        obtain ⟨w₀, p, hp, hp_eq⟩ := γ.exists_ofWalk_eq
        exact ⟨w₀, p, hp, by rw [← SimpleCycle.mem_edges_ofWalk_iff p hp, hp_eq]; exact heγ⟩
      let G' := G.deleteEdges {s(a, b)}
      have hConn' : G'.Connected := connected_deleteEdges_of_not_isBridge hConn hnb
      have hc_notmem : s(a, b) ∉ c.edges := by
        simpa [γ₀, SimpleCycle.mem_edges_ofWalk_iff] using he0
      have hc_sub : ∀ e' ∈ c.edges, e' ∈ G'.edgeSet := fun e' he' ↦ by
        have hne' : e' ≠ s(a, b) := fun h ↦ hc_notmem (h ▸ he')
        simpa [G', SimpleGraph.edgeSet_deleteEdges] using
          And.intro (c.edges_subset_edgeSet he') hne'
      let c' : G'.Walk u₀ u₀ := c.transfer G' hc_sub
      have hc' : c'.IsCycle := walk_isCycle_transfer hc hc_sub
      have hG'girth : G'.girth = g := by
        refine le_antisymm (by simpa [c', hclen_g] using hc'.girth_le_length) ?_
        rw [← hGirth]
        exact SimpleGraph.girth_anti (SimpleGraph.deleteEdges_le _) (fun hA ↦ hA c' hc')
      have hle : G.somborIndex ≤ G'.somborIndex := hMin.2 G' ⟨hConn', hG'girth⟩
      have hlt : G'.somborIndex < G.somborIndex := somborIndex_deleteEdge_lt G hab
      linarith
  rw [SimpleGraph.isUnicyclic_iff_connected_and_card_allSimpleCycles_eq_one]
  refine ⟨hConn, ?_⟩
  have heq : G.allSimpleCycles = {γ₀} := by ext γ; simp [SimpleGraph.mem_allSimpleCycles, hall γ]
  rw [heq, Finset.card_singleton]

private lemma exists_iso_of_equiv_of_adj_of_card_eq {W : Type*} [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (e : W ≃ V) (hadj : ∀ a b : W, H.Adj a b → G.Adj (e a) (e b))
    (hcard : H.edgeFinset.card = G.edgeFinset.card) :
    Nonempty (H ≃g G) := by
  let f : Sym2 W ↪ Sym2 V := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hsub : H.edgeFinset.map f ⊆ G.edgeFinset := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    induction x' using Sym2.ind with
    | _ a b => exact G.mem_edgeFinset.mpr (hadj a b (H.mem_edgeFinset.mp hx'))
  have heq : H.edgeFinset.map f = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hcard])
  refine ⟨⟨e, fun {a b} ↦ ⟨fun h ↦ ?_, hadj a b⟩⟩⟩
  have hmem : s(e a, e b) ∈ H.edgeFinset.map f := by rw [heq]; exact G.mem_edgeFinset.mpr h
  rcases Finset.mem_map.mp hmem with ⟨x', hx', hfx'⟩
  have hx'eq : x' = s(a, b) := f.injective (hfx'.trans rfl)
  exact H.mem_edgeFinset.mp (hx'eq ▸ hx')

private lemma exists_iso_cycleGraph_of_isUnicyclic_of_girth_eq_card
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hcard : G.girth = Fintype.card V) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  obtain ⟨u₀, c, hc, hglen⟩ := SimpleGraph.exists_girth_eq_length.mpr hG.not_isAcyclic
  have hclen : c.length = Fintype.card V := hglen.symm.trans hcard
  have hn3 : 3 ≤ Fintype.card V := hclen ▸ hc.three_le_length
  let f : Fin (Fintype.card V) → V := fun i ↦ c.getVert i.val
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨cycle_getVert_inj hc hclen, Fintype.card_fin _⟩)
  exact (exists_iso_of_equiv_of_adj_of_card_eq (H := cycleGraph (Fintype.card V)) (G := G) e
    (fun i j hij ↦ cycle_getVert_adj hc hclen i j hij)
    (by rw [SimpleGraph.card_edgeFinset_cycleGraph hn3, (SimpleGraph.isUnicyclic_iff.mp hG).2])).map
    SimpleGraph.Iso.symm

private lemma exists_mem_cycle_three_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hlt : c.length < Fintype.card V) :
    ∃ w₀ ∈ c.support, 3 ≤ G.degree w₀ := by
  classical
  have hnot_univ : c.support.toFinset ≠ Finset.univ := fun heq ↦ by
    have := congrArg Finset.card heq
    rw [card_cycle_support_toFinset hc, Finset.card_univ] at this; omega
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ c.support := by
    by_contra hall; push Not at hall; exact hnot_univ (by ext v; simp [hall v])
  obtain ⟨p⟩ := hG.1 z u₀
  have hstep : ∀ {x y : V} (q : G.Walk x y), x ∉ c.support → y ∈ c.support →
      ∃ a b : V, a ∉ c.support ∧ b ∈ c.support ∧ G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact (hx hy).elim
    | @cons x₁ x₂ y₁ hx q' ih =>
      intro hx1 hy1
      by_cases hx2 : x₂ ∈ c.support
      · exact ⟨x₁, x₂, hx1, hx2, hx⟩
      · exact ih hx2 hy1
  obtain ⟨a, w₀, ha, hw₀, haw⟩ := hstep p hz (SimpleGraph.Walk.start_mem_support c)
  obtain ⟨b₁, b₂, hbne, hb1, hb2, hwb1, hwb2⟩ := exists_two_neighbors_in_cycle hc hw₀
  exact ⟨w₀, hw₀, three_le_degree_of_adj (a := a) (b₁ := b₁) (b₂ := b₂)
    (fun h ↦ ha (h ▸ hb1)) (fun h ↦ ha (h ▸ hb2)) hbne haw.symm hwb1 hwb2⟩

private lemma one_le_degree_of_connected_of_three_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hn : 3 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  have hne : ∃ w : V, w ≠ v := by
    by_contra h; push Not at h
    have hsub : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
  obtain ⟨w, hne⟩ := hne
  obtain ⟨p⟩ := hConn v w
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hvz _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset v z).mpr hvz⟩

private lemma exists_pendant_of_isUnicyclic_of_exists_three_le_degree
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {w₀ : V} (hw₀ : 3 ≤ G.degree w₀) :
    ∃ y : V, G.degree y = 1 := by
  classical
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [(SimpleGraph.isUnicyclic_iff.mp hG).2] at hhand
  have hn := SimpleGraph.three_le_card_of_not_isAcyclic hG.not_isAcyclic
  by_contra hno; push Not at hno
  have hge2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    have := one_le_degree_of_connected_of_three_le_card hG.1 hn v
    have := hno v; omega
  have hsum_ge : 2 * Fintype.card V + 1 ≤ ∑ v : V, G.degree v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
    have hrest : ∑ _v ∈ Finset.univ.erase w₀, 2 ≤ ∑ v ∈ Finset.univ.erase w₀, G.degree v :=
      Finset.sum_le_sum fun v _ ↦ hge2 v
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
      smul_eq_mul] at hrest
    omega
  omega

private lemma exists_pendantPath_of_isPendant {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {y w₀ : V} (hy : G.degree y = 1) (hw₀ : 3 ≤ G.degree w₀) :
    ∃ (u x : V) (hux : G.Adj u x) (P' : G.Walk x y),
      IsPendantPath G (SimpleGraph.Walk.cons hux P') := by
  classical
  let P_len : ℕ → Prop := fun k ↦
    ∃ (u : V) (p : G.Walk y u), p.IsPath ∧ 3 ≤ G.degree u ∧ p.length = k
  have hex : ∃ k, P_len k := by
    obtain ⟨q⟩ := hConn y w₀
    exact ⟨q.toPath.1.length, w₀, q.toPath.1, q.toPath.2, hw₀, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨u, p, hp, hdu, hplen⟩ := Nat.find_spec hex
  have hlen1 : 1 ≤ p.length := by cases p with | nil => omega | cons _ _ => simp
  have hdeg_int : ∀ v ∈ p.support, v ≠ y → v ≠ u → G.degree v = 2 := by
    intro v hv hvy hvu
    have hle2 : G.degree v ≤ 2 := by
      by_contra hgt
      have hdrop_pos : 1 ≤ (p.dropUntil v hv).length := by
        cases hd : p.dropUntil v hv with
        | nil => exact (hvu rfl).elim
        | cons _ _ => simp
      have hadd := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hv)
      rw [SimpleGraph.Walk.length_append] at hadd
      have hlt : (p.takeUntil v hv).length < Nat.find hex := by omega
      exact Nat.find_min hex hlt ⟨v, p.takeUntil v hv, hp.takeUntil hv, by omega, rfl⟩
    have hge2 : 2 ≤ G.degree v := by
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
      rw [p.length_support] at hi
      have hv_eq : p.getVert i = v := by rw [p.getVert_eq_support_getElem (by omega)]; exact hiv
      have hi0 : 0 < i := by
        by_contra h0; have hi0' : i = 0 := by omega
        rw [hi0', SimpleGraph.Walk.getVert_zero] at hv_eq; exact hvy hv_eq.symm
      have hil : i < p.length := by
        by_contra hge; have hil' : i = p.length := by omega
        rw [hil', SimpleGraph.Walk.getVert_length] at hv_eq; exact hvu hv_eq.symm
      have ha : G.Adj (p.getVert (i - 1)) v := by
        rw [← hv_eq]; have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
        rwa [Nat.sub_add_cancel hi0] at h1
      have hb : G.Adj v (p.getVert (i + 1)) := by rw [← hv_eq]; exact p.adj_getVert_succ hil
      have hab : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
        have := getVert_inj_of_isPath hp (i := i - 1) (j := i + 1) (by omega) (by omega) h; omega
      have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz; rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ha.symm
        · exact hb
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
      exact Finset.card_le_card hsub
    omega
  have hrev_len : 1 ≤ p.reverse.length := by simpa using hlen1
  cases hrev : p.reverse with
  | nil => have : p.reverse.length = 0 := by rw [hrev]; rfl
           omega
  | @cons _ x _ hux P' =>
    refine ⟨u, x, hux, P', ?_⟩
    rw [isPendantPath_def]
    refine ⟨by rw [← hrev]; exact hp.reverse, by simp, hdu, hy, fun v hv hvu hvy ↦ ?_⟩
    have hv' : v ∈ p.support := by
      have : v ∈ p.reverse.support := by rwa [hrev]
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    exact hdeg_int v hv' hvy hvu

private lemma walk_notMem_cycle_of_deg_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {x y : V} (q : G.Walk x y) (hq_deg : ∀ v ∈ q.support, G.degree v ≤ 2)
    (hy : G.degree y = 1) :
    ∀ v ∈ q.support, v ∉ c.support := by
  induction q with
  | @nil a =>
    intro v hv hvc
    have hvy : v = a := by simpa using hv
    subst hvy
    have := SimpleGraph.two_le_degree_of_mem_cycle_support hc hvc; omega
  | @cons a b y' hab q' ih =>
    have hih := ih (fun v hv ↦ hq_deg v (List.mem_cons_of_mem a hv)) hy
    have hb_not : b ∉ c.support := hih b (SimpleGraph.Walk.start_mem_support q')
    intro v hv hvc
    rcases List.mem_cons.mp hv with rfl | hv'
    · obtain ⟨w₁, w₂, hwne, hw1, hw2, hvw1, hvw2⟩ := exists_two_neighbors_in_cycle hc hvc
      have hdeg3 : 3 ≤ G.degree v := three_le_degree_of_adj (a := b) (b₁ := w₁) (b₂ := w₂)
        (fun h ↦ hb_not (h ▸ hw1)) (fun h ↦ hb_not (h ▸ hw2)) hwne hab hvw1 hvw2
      have hdeg2 : G.degree v ≤ 2 := hq_deg v List.mem_cons_self
      omega
    · exact hih v hv' hvc

private lemma pendantPath_tail_boundary {G : SimpleGraph V} [DecidableRel G.Adj]
    {u x y : V} {hux : G.Adj u x} {P' : G.Walk x y}
    (hP : IsPendantPath G (SimpleGraph.Walk.cons hux P')) :
    ∀ a ∈ P'.support, ∀ b ∉ P'.support, G.Adj a b → a = x ∧ b = u := by
  rw [isPendantPath_def] at hP
  obtain ⟨hpath, _, _, hy, hint⟩ := hP
  have hu_not : u ∉ P'.support := (List.nodup_cons.mp hpath.support_nodup).1
  have hP'_path : P'.IsPath := hpath.of_cons
  intro a ha b hb hab
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
  rw [P'.length_support] at hi
  have ha_eq : P'.getVert i = a := by rw [P'.getVert_eq_support_getElem (by omega)]; exact hia
  by_cases hi0 : i = 0
  · subst hi0
    have hax : a = x := ha_eq.symm.trans (SimpleGraph.Walk.getVert_zero P')
    refine ⟨hax, ?_⟩
    rw [hax] at hab
    by_cases hlen : P'.length = 0
    · have hxy : x = y := SimpleGraph.Walk.eq_of_length_eq_zero hlen
      exact eq_of_degree_eq_one (hxy ▸ hy) hux.symm hab
    · have hxy : x ≠ y := fun hxy ↦ by
        have := getVert_inj_of_isPath hP'_path (i := 0) (j := P'.length) (Nat.zero_le _) le_rfl
          (by rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length, hxy]); omega
      have hdegx : G.degree x = 2 :=
        hint x (List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support P')) hux.ne.symm hxy
      have h1 : G.Adj x (P'.getVert 1) := by
        simpa [SimpleGraph.Walk.getVert_zero] using P'.adj_getVert_succ (i := 0) (by omega)
      have hmem1 : P'.getVert 1 ∈ P'.support := SimpleGraph.Walk.getVert_mem_support P' 1
      rcases mem_of_degree_eq_two (w₁ := u) (w₂ := P'.getVert 1) hdegx
        (fun h ↦ hu_not (h ▸ hmem1)) hux.symm h1 hab with rfl | rfl
      · rfl
      · exact (hb hmem1).elim
  · exfalso
    have hi_pos : 0 < i := by omega
    have hau : a ≠ u := fun h ↦ hu_not (h ▸ ha)
    by_cases hil : i = P'.length
    · subst hil
      have hay : a = y := ha_eq.symm.trans (SimpleGraph.Walk.getVert_length P')
      rw [hay] at hab
      have hprev : G.Adj (P'.getVert (P'.length - 1)) y := by
        have := P'.adj_getVert_succ (i := P'.length - 1) (by omega)
        rwa [Nat.sub_add_cancel hi_pos, SimpleGraph.Walk.getVert_length] at this
      have hbm := eq_of_degree_eq_one hy hprev.symm hab
      exact hb (hbm ▸ SimpleGraph.Walk.getVert_mem_support P' _)
    · have hil' : i < P'.length := by omega
      have hay : a ≠ y := fun hay ↦ by
        have := getVert_inj_of_isPath hP'_path (i := i) (j := P'.length) (by omega) le_rfl
          (by rw [ha_eq, SimpleGraph.Walk.getVert_length, hay]); omega
      have hdega : G.degree a = 2 := hint a (List.mem_cons_of_mem u ha) hau hay
      have hprev : G.Adj (P'.getVert (i - 1)) a := by
        rw [← ha_eq]; have := P'.adj_getVert_succ (i := i - 1) (by omega)
        rwa [Nat.sub_add_cancel hi_pos] at this
      have hnext : G.Adj a (P'.getVert (i + 1)) := by rw [← ha_eq]; exact P'.adj_getVert_succ hil'
      have hne_pn : P'.getVert (i - 1) ≠ P'.getVert (i + 1) := fun h ↦ by
        have := getVert_inj_of_isPath hP'_path (i := i - 1) (j := i + 1) (by omega) (by omega) h
        omega
      rcases mem_of_degree_eq_two hdega hne_pn hprev.symm hnext hab with rfl | rfl <;>
        exact hb (SimpleGraph.Walk.getVert_mem_support P' _)

private lemma moveEdge_preserves_connected_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {u x y₁ y₂ : V} {hux : G.Adj u x} {P' : G.Walk x y₁}
    (hP : IsPendantPath G (SimpleGraph.Walk.cons hux P'))
    (hy₂_not : y₂ ∉ P'.support) (hxy_ne : x ≠ y₂) (hxy_nadj : ¬ G.Adj x y₂) :
    (moveEdge G u x y₂).Connected ∧ (moveEdge G u x y₂).girth = c.length := by
  classical
  let G' := moveEdge G u x y₂
  have hP_def := (isPendantPath_def G (SimpleGraph.Walk.cons hux P')).mp hP
  have hu_not : u ∉ P'.support := (List.nodup_cons.mp hP_def.1.support_nodup).1
  have hbdry := pendantPath_tail_boundary hP
  have hreach_in : ∀ a ∈ P'.support, G'.Reachable x a := by
    intro a ha
    let q := P'.takeUntil a ha
    have hq_sub : ∀ e ∈ q.edges, e ∈ G'.edgeSet := fun e he ↦ by
      have hne_ux : e ≠ s(u, x) := fun heq ↦ hu_not
        (SimpleGraph.Walk.support_takeUntil_subset_support P' ha
          (SimpleGraph.Walk.fst_mem_support_of_mem_edges q (heq ▸ he)))
      induction e using Sym2.ind with
      | _ v₁ v₂ =>
        exact (moveEdge_adj G u x y₂ v₁ v₂).mpr (Or.inl ⟨q.edges_subset_edgeSet he, hne_ux⟩)
    exact ⟨q.transfer G' hq_sub⟩
  have hreach_out : ∀ b ∉ P'.support, G'.Reachable b y₂ := by
    intro b hb
    obtain ⟨q₀⟩ := hG.1 b y₂
    let q := q₀.toPath.1
    have hq_path : q.IsPath := q₀.toPath.2
    have hq_disj : ∀ v ∈ q.support, v ∉ P'.support := by
      intro v hv hvP
      let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun m ↦ q.getVert m ∈ P'.support
      have hS_ne : S.Nonempty := by
        obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
        rw [q.length_support] at hk
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩
        rw [q.getVert_eq_support_getElem (by omega), hkv]; exact hvP
      let m₀ := S.min' hS_ne
      let m₁ := S.max' hS_ne
      have hm₀_mem : m₀ ∈ Finset.range (q.length + 1) ∧ q.getVert m₀ ∈ P'.support :=
        Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      have hm₁_mem : m₁ ∈ Finset.range (q.length + 1) ∧ q.getVert m₁ ∈ P'.support :=
        Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
      have hm₀_lt : m₀ < q.length + 1 := Finset.mem_range.mp hm₀_mem.1
      have hm₁_lt : m₁ < q.length + 1 := Finset.mem_range.mp hm₁_mem.1
      have hm₀_pos : 0 < m₀ := by
        by_contra h0; have h0' : m₀ = 0 := by omega
        have hmem := hm₀_mem.2; rw [h0', SimpleGraph.Walk.getVert_zero] at hmem; exact hb hmem
      have hm₁_ltn : m₁ < q.length := by
        by_contra hge; have hge' : m₁ = q.length := by omega
        have hmem := hm₁_mem.2; rw [hge', SimpleGraph.Walk.getVert_length] at hmem
        exact hy₂_not hmem
      have hm₀_prev_not : q.getVert (m₀ - 1) ∉ P'.support := fun hmem ↦ by
        have := Finset.min'_le S (m₀ - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
        omega
      have hm₁_next_not : q.getVert (m₁ + 1) ∉ P'.support := fun hmem ↦ by
        have := Finset.le_max' S (m₁ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
        omega
      have hadj₀ : G.Adj (q.getVert m₀) (q.getVert (m₀ - 1)) := by
        have := q.adj_getVert_succ (i := m₀ - 1) (by omega)
        rw [Nat.sub_add_cancel hm₀_pos] at this; exact this.symm
      have hu₀ : q.getVert (m₀ - 1) = u := (hbdry _ hm₀_mem.2 _ hm₀_prev_not hadj₀).2
      have hu₁ : q.getVert (m₁ + 1) = u :=
        (hbdry _ hm₁_mem.2 _ hm₁_next_not (q.adj_getVert_succ hm₁_ltn)).2
      have hm₀_le_m₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.max'_mem S hS_ne)
      have := getVert_inj_of_isPath hq_path (i := m₀ - 1) (j := m₁ + 1) (by omega) (by omega)
        (hu₀.trans hu₁.symm)
      omega
    have hq_sub : ∀ e ∈ q.edges, e ∈ G'.edgeSet := fun e he ↦ by
      have hne_ux : e ≠ s(u, x) := fun heq ↦ hq_disj x
        (SimpleGraph.Walk.snd_mem_support_of_mem_edges q (heq ▸ he))
        (SimpleGraph.Walk.start_mem_support P')
      induction e using Sym2.ind with
      | _ v₁ v₂ =>
        exact (moveEdge_adj G u x y₂ v₁ v₂).mpr (Or.inl ⟨q.edges_subset_edgeSet he, hne_ux⟩)
    exact ⟨q.transfer G' hq_sub⟩
  have hxy' : G'.Adj x y₂ := (moveEdge_adj G u x y₂ x y₂).mpr (Or.inr ⟨rfl, hxy_ne⟩)
  have hreach_all : ∀ v : V, G'.Reachable v y₂ := fun v ↦ by
    by_cases hv : v ∈ P'.support
    · exact (hreach_in v hv).symm.trans hxy'.reachable
    · exact hreach_out v hv
  have : Nonempty V := hG.1.nonempty
  have hConn' : G'.Connected := ⟨fun a b ↦ (hreach_all a).trans (hreach_all b).symm⟩
  have hedge_G' : G'.edgeFinset = insert s(x, y₂) (G.edgeFinset.erase s(u, x)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase, G', moveEdge_adj]
      constructor
      · rintro (⟨hab, hne⟩ | ⟨heq, _⟩)
        · exact Or.inr ⟨hne, hab⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hne, hab⟩)
        · right; refine ⟨heq, fun hab_eq ↦ ?_⟩; subst hab_eq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy_ne rfl
        · exact Or.inl ⟨hab, hne⟩
  have hcard' : G'.edgeFinset.card = Fintype.card V := by
    have hux_mem : s(u, x) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hux
    have hxy_nmem : s(x, y₂) ∉ G.edgeFinset.erase s(u, x) := fun h ↦
      hxy_nadj (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
    rw [hedge_G', Finset.card_insert_of_notMem hxy_nmem, Finset.card_erase_of_mem hux_mem]
    have hcardG := (SimpleGraph.isUnicyclic_iff.mp hG).2
    have hpos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, x), hux_mem⟩
    omega
  have hUni' : G'.IsUnicyclic := (SimpleGraph.isUnicyclic_iff).mpr ⟨hConn', hcard'⟩
  have hP'_deg : ∀ v ∈ P'.support, G.degree v ≤ 2 := fun v hv ↦ by
    by_cases hvy : v = y₁
    · subst hvy; rw [hP_def.2.2.2.1]; omega
    · have := hP_def.2.2.2.2 v (List.mem_cons_of_mem u hv) (fun h ↦ hu_not (h ▸ hv)) hvy; omega
  have hx_not_c : x ∉ c.support :=
    walk_notMem_cycle_of_deg_le_two hc P' hP'_deg hP_def.2.2.2.1 x
      (SimpleGraph.Walk.start_mem_support P')
  have hc_sub : ∀ e ∈ c.edges, e ∈ G'.edgeSet := fun e he ↦ by
    have hne_ux : e ≠ s(u, x) := fun heq ↦
      hx_not_c (SimpleGraph.Walk.snd_mem_support_of_mem_edges c (heq ▸ he))
    induction e using Sym2.ind with
    | _ a b => exact (moveEdge_adj G u x y₂ a b).mpr (Or.inl ⟨c.edges_subset_edgeSet he, hne_ux⟩)
  exact ⟨hConn', by
    rw [isUnicyclic_girth_eq_length_of_isCycle hUni' (walk_isCycle_transfer hc hc_sub)]
    simp⟩

private lemma pendant_unique_of_isMinSomborIn_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : ℕ} (hMin : IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = g) G)
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hclen : c.length = g)
    {w₀ : V} (hw₀ : 3 ≤ G.degree w₀) :
    ∀ y₁ y₂ : V, G.degree y₁ = 1 → G.degree y₂ = 1 → y₁ = y₂ := by
  classical
  rw [isMinSomborIn_def] at hMin
  intro y₁ y₂ hy₁ hy₂
  by_contra hne
  obtain ⟨u₁, x₁, hux₁, P', hP⟩ := exists_pendantPath_of_isPendant hG.1 hy₁ hw₀
  obtain ⟨u₂, x₂, hux₂, Q', hQ⟩ := exists_pendantPath_of_isPendant hG.1 hy₂ hw₀
  have hP_def := (isPendantPath_def G (SimpleGraph.Walk.cons hux₁ P')).mp hP
  have huy_ne : u₁ ≠ y₂ := fun h ↦ by subst h; have := hP_def.2.2.1; omega
  have hy₂_not : y₂ ∉ P'.support := fun hy₂P ↦ by
    by_cases hy₂1 : y₂ = y₁
    · exact hne hy₂1.symm
    · have := hP_def.2.2.2.2 y₂ (List.mem_cons_of_mem u₁ hy₂P) huy_ne.symm hy₂1; omega
  have hxy_ne : x₁ ≠ y₂ := fun h ↦ hy₂_not (h ▸ SimpleGraph.Walk.start_mem_support P')
  have hxy_nadj : ¬ G.Adj x₁ y₂ := fun hadj ↦
    huy_ne (pendantPath_tail_boundary hP x₁ (SimpleGraph.Walk.start_mem_support P')
      y₂ hy₂_not hadj).2.symm
  obtain ⟨hConn', hGirth'⟩ :=
    moveEdge_preserves_connected_girth hG hc hP hy₂_not hxy_ne hxy_nadj
  rw [hclen] at hGirth'
  have hle : G.somborIndex ≤ (moveEdge G u₁ x₁ y₂).somborIndex := hMin.2 _ ⟨hConn', hGirth'⟩
  have hlt : (moveEdge G u₁ x₁ y₂).somborIndex < G.somborIndex :=
    somborIndex_moveEdge_lt G hP hQ ⟨hxy_ne, hxy_nadj⟩
  linarith

private lemma exists_iso_tadpoleGraph_of_unique_deg3_deg1
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {w₀ y : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hw₀ : G.degree w₀ = 3) (hy : G.degree y = 1)
    (hdeg2 : ∀ v : V, v ≠ w₀ → v ≠ y → G.degree v = 2) :
    Nonempty (G ≃g tadpoleGraph c.length (Fintype.card V - c.length)) := by
  classical
  let g := c.length
  let l := Fintype.card V - g
  have hg3 : 3 ≤ g := hc.three_le_length
  have hy_not_c : y ∉ c.support := fun h ↦ by
    have := SimpleGraph.two_le_degree_of_mem_cycle_support hc h; omega
  have hg_lt : g < Fintype.card V := by
    have hssub : c.support.toFinset ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ hy_not_c
        (List.mem_toFinset.mp (by rw [heq]; exact Finset.mem_univ y))⟩
    have hlt := Finset.card_lt_card hssub
    rwa [card_cycle_support_toFinset hc, Finset.card_univ] at hlt
  obtain ⟨p₀⟩ := hG.1 w₀ y
  let p := p₀.toPath.1
  have hp_path : p.IsPath := p₀.toPath.2
  have hp_inter_c : ∀ v ∈ p.support, v ∈ c.support → v = w₀ := by
    intro v hv hvc
    by_contra hvw
    let q := p.dropUntil v hv
    have hq_deg : ∀ z ∈ q.support, G.degree z ≤ 2 := by
      intro z hz
      have hzw : z ≠ w₀ := by
        intro hzw
        have htake := SimpleGraph.Walk.take_spec p hv
        have hnodup := hp_path.support_nodup
        rw [← htake, SimpleGraph.Walk.support_append] at hnodup
        have htail_mem : w₀ ∈ q.support.tail := by
          cases hq : q with
          | nil => exact (hy_not_c hvc).elim
          | @cons a b _ _ q' =>
            rw [hq] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact (hvw hzw).elim
            · simpa [hzw] using hz'
        exact (List.nodup_append.mp hnodup).2.2 w₀ (SimpleGraph.Walk.start_mem_support _)
          w₀ htail_mem rfl
      by_cases hzy : z = y
      · subst hzy; omega
      · have := hdeg2 z hzw hzy; omega
    exact walk_notMem_cycle_of_deg_le_two hc q hq_deg hy v
      (SimpleGraph.Walk.start_mem_support q) hvc
  cases hp_eq : p with
  | nil => exact (hy_not_c (SimpleGraph.Walk.start_mem_support c)).elim
  | @cons _ x₀ _ hw₀x₀ q =>
    have hq_nodup : (w₀ :: q.support).Nodup := by
      have := hp_path.support_nodup; rwa [hp_eq] at this
    have hw₀_not_q : w₀ ∉ q.support := (List.nodup_cons.mp hq_nodup).1
    have hq_path : q.IsPath := by have := hp_path; rw [hp_eq] at this; exact this.of_cons
    have hdisj_cq : ∀ v : V, v ∈ c.support → v ∉ q.support := fun v hvc hvq ↦
      hw₀_not_q (hp_inter_c v (by rw [hp_eq]; exact List.mem_cons_of_mem w₀ hvq) hvc ▸ hvq)
    have hcover : ∀ v : V, v ∈ c.support ∨ v ∈ q.support := fun z ↦ by
      by_contra hz; push Not at hz
      obtain ⟨r⟩ := hG.1 w₀ z
      have hstep : ∀ {a b : V} (s : G.Walk a b), (a ∈ c.support ∨ a ∈ q.support) →
          (b ∉ c.support ∧ b ∉ q.support) →
          ∃ v w : V, (v ∈ c.support ∨ v ∈ q.support) ∧
            (w ∉ c.support ∧ w ∉ q.support) ∧ G.Adj v w := fun s ↦ by
        induction s with
        | nil => intro ha hb; rcases ha with h | h <;> [exact (hb.1 h).elim; exact (hb.2 h).elim]
        | @cons a₁ a₂ b₁ ha s' ih =>
          intro ha1 hb1
          by_cases ha2 : a₂ ∈ c.support ∨ a₂ ∈ q.support
          · exact ih ha2 hb1
          · push Not at ha2; exact ⟨a₁, a₂, ha1, ha2, ha⟩
      obtain ⟨v, w, hv, hw, hvw⟩ :=
        hstep r (Or.inl (SimpleGraph.Walk.start_mem_support c)) hz
      rcases hv with hvc | hvq
      · obtain ⟨b₁, b₂, hbne, hb1, hb2, hvb1, hvb2⟩ := exists_two_neighbors_in_cycle hc hvc
        by_cases hvw₀ : v = w₀
        · rw [hvw₀] at hvw hvb1 hvb2
          have hx₀_q : x₀ ∈ q.support := SimpleGraph.Walk.start_mem_support q
          have hsub : ({w, x₀, b₁, b₂} : Finset V) ⊆ G.neighborFinset w₀ := fun t ht ↦ by
            rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> assumption
          have hcard4 : ({w, x₀, b₁, b₂} : Finset V).card = 4 := by
            have hwx : w ≠ x₀ := fun h ↦ hw.2 (h ▸ hx₀_q)
            have hwb1 : w ≠ b₁ := fun h ↦ hw.1 (h ▸ hb1)
            have hwb2 : w ≠ b₂ := fun h ↦ hw.1 (h ▸ hb2)
            have hxb1 : x₀ ≠ b₁ := fun h ↦ hdisj_cq b₁ hb1 (h ▸ hx₀_q)
            have hxb2 : x₀ ≠ b₂ := fun h ↦ hdisj_cq b₂ hb2 (h ▸ hx₀_q)
            rw [Finset.card_insert_of_notMem (by simp [hwx, hwb1, hwb2]),
              Finset.card_insert_of_notMem (by simp [hxb1, hxb2]), Finset.card_pair hbne]
          have h4 : 4 ≤ G.degree w₀ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard4]
            exact Finset.card_le_card hsub
          omega
        · have hdegv : G.degree v = 2 := hdeg2 v hvw₀ (fun h ↦ hy_not_c (h ▸ hvc))
          have h3 : 3 ≤ G.degree v := three_le_degree_of_adj (a := w) (b₁ := b₁) (b₂ := b₂)
            (fun h ↦ hw.1 (h ▸ hb1)) (fun h ↦ hw.1 (h ▸ hb2)) hbne hvw hvb1 hvb2
          omega
      · have hP_pend : IsPendantPath G (SimpleGraph.Walk.cons hw₀x₀ q) := by
          rw [isPendantPath_def]
          exact ⟨by rw [← hp_eq]; exact hp_path, by simp, by omega, hy,
            fun t _ htw hty ↦ hdeg2 t htw hty⟩
        exact hw.1 ((pendantPath_tail_boundary hP_pend v hvq w hw.2 hvw).2 ▸
          SimpleGraph.Walk.start_mem_support c)
    have hcard_union : c.support.toFinset.card + q.support.toFinset.card = Fintype.card V := by
      have hdisjF : Disjoint c.support.toFinset q.support.toFinset :=
        Finset.disjoint_left.mpr fun v hvc hvq ↦
          hdisj_cq v (List.mem_toFinset.mp hvc) (List.mem_toFinset.mp hvq)
      have hunion : c.support.toFinset ∪ q.support.toFinset = Finset.univ := by
        ext v; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
        exact hcover v
      rw [← Finset.card_union_of_disjoint hdisjF, hunion, Finset.card_univ]
    have hq_len : q.length + 1 = l := by
      rw [card_cycle_support_toFinset hc, List.toFinset_card_of_nodup hq_path.support_nodup,
        q.length_support] at hcard_union; omega
    let f : Fin g ⊕ Fin l → V := Sum.elim (fun i ↦ c.getVert i.val) (fun j ↦ q.getVert j.val)
    have hfinj : Function.Injective f := by
      rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (cycle_getVert_inj hc rfl hij)
      · change c.getVert i.val = q.getVert j.val at hij
        exact (hdisj_cq (c.getVert i.val) (SimpleGraph.Walk.getVert_mem_support c _)
          (hij ▸ SimpleGraph.Walk.getVert_mem_support q _)).elim
      · change q.getVert i.val = c.getVert j.val at hij
        exact (hdisj_cq (c.getVert j.val) (SimpleGraph.Walk.getVert_mem_support c _)
          (hij.symm ▸ SimpleGraph.Walk.getVert_mem_support q _)).elim
      · exact congrArg Sum.inr (Fin.ext (getVert_inj_of_isPath hq_path (by omega) (by omega) hij))
    let e : Fin g ⊕ Fin l ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega⟩)
    have hadj : ∀ a b : Fin g ⊕ Fin l, (tadpoleGraph g l).Adj a b → G.Adj (e a) (e b) := by
      rintro (i | i) (j | j) h
      · exact cycle_getVert_adj hc rfl i j h
      · rcases h with ⟨hi0, hj0⟩; change G.Adj (c.getVert i.val) (q.getVert j.val)
        rw [hi0, hj0, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero]; exact hw₀x₀
      · rcases h with ⟨hi0, hj0⟩; change G.Adj (q.getVert i.val) (c.getVert j.val)
        rw [hi0, hj0, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero]
        exact hw₀x₀.symm
      · change G.Adj (q.getVert i.val) (q.getVert j.val)
        rcases h with hij | hji
        · rw [← hij]; exact q.adj_getVert_succ (by omega)
        · rw [← hji]; exact (q.adj_getVert_succ (by omega)).symm
    exact (exists_iso_of_equiv_of_adj_of_card_eq e hadj (by
      rw [tadpoleGraph_card_edgeFinset g l hg3, (SimpleGraph.isUnicyclic_iff.mp hG).2]; omega)).map
      SimpleGraph.Iso.symm

private lemma somborIndex_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.somborIndex V _ G d₁ = @SimpleGraph.somborIndex V _ G d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂; subst h; rfl

private lemma exists_min_somborIndex_girth {G : SimpleGraph V}
    {g : ℕ} (hConn : G.Connected) (hg : G.girth = g) :
    ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj),
      IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = g) M := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H.Connected ∧ H.girth = g
  have hG_mem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hConn, hg⟩
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image S (fun H ↦ H.somborIndex) ⟨G, hG_mem⟩
  refine ⟨M, inferInstance, ?_⟩
  rw [isMinSomborIn_def]
  refine ⟨(Finset.mem_filter.mp hM_mem).2, fun H dH hH ↦ ?_⟩
  have hle := hM_min H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)
  rwa [somborIndex_congr_decidable H _ dH] at hle

end MinGirthStructure

/-! ### 3. Repaired Theorem 2.3, Boundary Counterexample, and Theorem 2.4 -/

section MainTheorems

variable {V : Type*} [Fintype V]

/-- **Repaired and sharp Theorem 2.3 (`th11` & `eq010`, `main.tex:213-221`)**:
If `G` minimizes the Sombor index among connected graphs on `V` (`n = Fintype.card V`) of girth
`g ≥ 3` and is not isomorphic to `C_n`, then `G` is unicyclic with `g < n`, and:
- for `g ≤ n - 2`, `G ≃g T_{g, n-g}` with `SO(G) = √5 + 3√13 + 2√2 (n - 4)`;
- for `g = n - 1`, `G ≃g C_{n,1}` with `SO(G) = 2√2 (n - 3) + 2√13 + √10`. -/
theorem min_somborIndex_girth_characterization
    (G : SimpleGraph V) [DecidableRel G.Adj] {g : ℕ}
    (hMin : IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = g) G)
    (hg : 3 ≤ g) (hnotCyc : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V))) :
    G.IsUnicyclic ∧ g < Fintype.card V ∧
    (g ≤ Fintype.card V - 2 →
      Nonempty (G ≃g tadpoleGraph g (Fintype.card V - g)) ∧
      G.somborIndex =
        Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((Fintype.card V : ℝ) - 4)) ∧
    (∀ (_ : g = Fintype.card V - 1),
      Nonempty (G ≃g unicyclicStar (Fintype.card V - 1) 1 (by omega)) ∧
      G.somborIndex =
        2 * Real.sqrt 2 * ((Fintype.card V : ℝ) - 3) + 2 * Real.sqrt 13 + Real.sqrt 10) := by
  classical
  have hUni : G.IsUnicyclic := isUnicyclic_of_isMinSomborIn_girth hMin hg
  have hGirth : G.girth = g := ((isMinSomborIn_def _ _).mp hMin).1.2
  obtain ⟨u₀, c₀, hc₀, hglen⟩ := SimpleGraph.exists_girth_eq_length.mpr hUni.not_isAcyclic
  have hclen : c₀.length = g := hglen.symm.trans hGirth
  have hgle : g ≤ Fintype.card V := by
    rw [← hclen, ← SimpleCycle.length_ofWalk c₀ hc₀]
    exact (SimpleCycle.ofWalk c₀ hc₀).length_le_card
  have hglt : g < Fintype.card V := by
    rcases eq_or_lt_of_le hgle with heq | hlt
    · exact (hnotCyc (exists_iso_cycleGraph_of_isUnicyclic_of_girth_eq_card hUni
        (hGirth.trans heq))).elim
    · exact hlt
  obtain ⟨w₀, hw₀_mem, hw₀_ge3⟩ := exists_mem_cycle_three_le_degree hUni hc₀ (hclen.symm ▸ hglt)
  obtain ⟨y, hy⟩ := exists_pendant_of_isUnicyclic_of_exists_three_le_degree hUni hw₀_ge3
  have hy_uniq : ∀ v : V, G.degree v = 1 → v = y := fun v hv ↦
    pendant_unique_of_isMinSomborIn_girth hMin hUni hc₀ hclen hw₀_ge3 v y hv hy
  have hge2_ne_y : ∀ v : V, v ≠ y → 2 ≤ G.degree v := fun v hvy ↦ by
    have hp := one_le_degree_of_connected_of_three_le_card hUni.1 (by omega) v
    have h1 : G.degree v ≠ 1 := fun h ↦ hvy (hy_uniq v h); omega
  have hw₀_ne_y : w₀ ≠ y := fun h ↦ by subst h; omega
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [(SimpleGraph.isUnicyclic_iff.mp hUni).2] at hhand
  let R : Finset V := (Finset.univ.erase y).erase w₀
  have hR_card : R.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₀_ne_y, Finset.mem_univ w₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
  have hsum_split : ∑ v : V, G.degree v = G.degree y + G.degree w₀ + ∑ v ∈ R, G.degree v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hw₀_ne_y, Finset.mem_univ w₀⟩)]; ring
  have hR_ge : 2 * R.card ≤ ∑ v ∈ R, G.degree v := by
    calc 2 * R.card = ∑ _v ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ R, G.degree v := Finset.sum_le_sum fun v hv ↦
        hge2_ne_y v (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
  have hw₀_eq3 : G.degree w₀ = 3 := by omega
  have hR_eq : ∑ v ∈ R, G.degree v = ∑ _v ∈ R, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]; omega
  have hdeg2 : ∀ v : V, v ≠ w₀ → v ≠ y → G.degree v = 2 := fun v hvw hvy ↦ by
    have hvR : v ∈ R := Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩⟩
    have hge2 : ∀ u ∈ R, 2 ≤ G.degree u := fun u hu ↦
      hge2_ne_y u (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
    by_contra hne2
    have hlt := Finset.sum_lt_sum hge2 ⟨v, hvR, by have := hge2 v hvR; omega⟩; omega
  let c : G.Walk w₀ w₀ := c₀.rotate w₀ hw₀_mem
  have hc_len : c.length = g := by simpa [c] using hclen
  have hiso_tad : Nonempty (G ≃g tadpoleGraph g (Fintype.card V - g)) := by
    have h := exists_iso_tadpoleGraph_of_unique_deg3_deg1 hUni (hc₀.rotate hw₀_mem) hw₀_eq3 hy hdeg2
    rwa [hc_len] at h
  refine ⟨hUni, hglt, ?_, ?_⟩
  · intro hgle2; refine ⟨hiso_tad, ?_⟩
    obtain ⟨e⟩ := hiso_tad
    rw [e.somborIndex_eq, somborIndex_tadpoleGraph g (Fintype.card V - g) hg (by omega)]
    have hcast : (g + (Fintype.card V - g : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hglt)]; ring
    rw [hcast]
  · intro hg1
    have hn4 : 4 ≤ Fintype.card V := by omega
    have hsub1 : Fintype.card V - g = 1 := by omega
    obtain ⟨e⟩ := hiso_tad
    have hiso_star : Nonempty (G ≃g unicyclicStar (Fintype.card V - 1) 1 (by omega)) := by
      have e1 : tadpoleGraph g (Fintype.card V - g) ≃g tadpoleGraph (Fintype.card V - 1) 1 := by
        rw [hsub1, hg1]
      exact ⟨(e.trans e1).trans (tadpoleGraphOneIsoUnicyclicStar (Fintype.card V - 1) (by omega))⟩
    refine ⟨hiso_star, ?_⟩
    obtain ⟨e'⟩ := hiso_star
    rw [e'.somborIndex_eq, somborIndex_unicyclicStar_one (Fintype.card V) hn4]

/-- **Equation (`eq010`, `main.tex:218`)**: For any connected graph `G` on `V` (`n = #V`) with
`3 ≤ G.girth < n`, `SO(G) ≥ √5 + 3√13 + 2√2 (n - 4)`, with equality if and only if
`G.girth ≤ n - 2` and `G ≃g tadpoleGraph G.girth (n - G.girth)`. -/
theorem somborIndex_ge_of_girth_lt
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hg3 : 3 ≤ G.girth) (hglt : G.girth < Fintype.card V) :
    Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((Fintype.card V : ℝ) - 4) ≤
      G.somborIndex ∧
    (G.somborIndex =
        Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((Fintype.card V : ℝ) - 4) ↔
      G.girth ≤ Fintype.card V - 2 ∧
      Nonempty (G ≃g tadpoleGraph G.girth (Fintype.card V - G.girth))) := by
  let g := G.girth
  obtain ⟨M, _, hM_isMin⟩ := exists_min_somborIndex_girth (G := G) (g := g) hConn rfl
  have hM_def := (isMinSomborIn_def _ _).mp hM_isMin
  have hnotCyc : ∀ (H : SimpleGraph V), H.girth = g →
      ¬ Nonempty (H ≃g cycleGraph (Fintype.card V)) := fun H hHg ⟨e⟩ ↦ by
    have h1 := e.girth_eq
    rw [hHg, SimpleGraph.girth_cycleGraph_of_three_le (by omega)] at h1; omega
  have hchar := min_somborIndex_girth_characterization M hM_isMin hg3 (hnotCyc M hM_def.1.2)
  have hMG : M.somborIndex ≤ G.somborIndex := hM_def.2 G ⟨hConn, rfl⟩
  have hbound : Real.sqrt 5 + 3 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((Fintype.card V : ℝ) - 4) ≤
      G.somborIndex := by
    by_cases hg2 : g ≤ Fintype.card V - 2
    · rw [← (hchar.2.2.1 hg2).2]; exact hMG
    · have hg1 : g = Fintype.card V - 1 := by omega
      have hlt := somborIndex_tadpole_lt_unicyclicStar_one (Fintype.card V) (by omega)
      rw [somborIndex_unicyclicStar_one (Fintype.card V) (by omega),
        ← (hchar.2.2.2 hg1).2] at hlt
      exact le_of_lt (lt_of_lt_of_le hlt hMG)
  refine ⟨hbound, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hg2 : g ≤ Fintype.card V - 2 := by
      by_contra hnot
      have hg1 : g = Fintype.card V - 1 := by omega
      have hlt := somborIndex_tadpole_lt_unicyclicStar_one (Fintype.card V) (by omega)
      rw [somborIndex_unicyclicStar_one (Fintype.card V) (by omega),
        ← (hchar.2.2.2 hg1).2] at hlt; linarith
    have hG_isMin : IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = g) G := by
      rw [isMinSomborIn_def]
      exact ⟨⟨hConn, rfl⟩, fun H _ hH ↦ by
        have h1 := hM_def.2 H hH; have h2 := (hchar.2.2.1 hg2).2; linarith⟩
    exact ⟨hg2,
      ((min_somborIndex_girth_characterization G hG_isMin hg3 (hnotCyc G rfl)).2.2.1 hg2).1⟩
  · rintro ⟨hg2, ⟨e⟩⟩
    rw [e.somborIndex_eq, somborIndex_tadpoleGraph g (Fintype.card V - g) hg3 (by omega)]
    have hcast : (g + (Fintype.card V - g : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hglt)]; ring
    rw [hcast]

/-- **Public boundary-case counterexample to literal Theorem 2.3 (`main.tex:213`)**:
For `n = 4` and `g = 3`, the graph `G = C_{4,1} = unicyclicStar 3 1 _` has order `4`, is connected
of girth `3`, is not isomorphic to `C_4`, minimizes `SO` among connected graphs of order `4` and
girth `3`, yet has **no** pendent path of length at least `2`. -/
theorem thm23_literal_counterexample :
    let G := unicyclicStar 3 1 (by omega)
    Fintype.card (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = ⟨0, by omega⟩ then 1 else 0)) = 4 ∧
    (G.Connected ∧ G.girth = 3) ∧
    ¬ Nonempty (G ≃g cycleGraph 4) ∧
    IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = 3) G ∧
    ∀ {u y : Fin 3 ⊕ Σ w : Fin 3, Fin (if w = ⟨0, by omega⟩ then 1 else 0)}
      (p : G.Walk u y), IsPendantPath G p → p.length < 2 := by
  intro G
  let V4 := Fin 3 ⊕ Σ w : Fin 3, Fin (if w = ⟨0, by omega⟩ then 1 else 0)
  let e0 : tadpoleGraph 3 1 ≃g G := tadpoleGraphOneIsoUnicyclicStar 3 (by omega)
  have hcard : Fintype.card V4 = 4 := by
    rw [← Fintype.card_congr e0.toEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hUni : G.IsUnicyclic := (e0.isUnicyclic_iff).mp (tadpoleGraph_isUnicyclic 3 1 (by omega))
  have hConn : G.Connected := hUni.1
  have hGirth : G.girth = 3 := by rw [← e0.girth_eq, tadpoleGraph_girth 3 1 (by omega)]
  have hnotCyc : ¬ Nonempty (G ≃g cycleGraph 4) := fun ⟨e⟩ ↦ by
    have h1 := e.girth_eq
    rw [hGirth, SimpleGraph.girth_cycleGraph_of_three_le (by omega)] at h1; omega
  have hMin : IsMinSomborIn (fun H ↦ H.Connected ∧ H.girth = 3) G := by
    obtain ⟨M, _, hM_isMin⟩ := exists_min_somborIndex_girth (G := G) (g := 3) hConn hGirth
    have hM_def := (isMinSomborIn_def _ _).mp hM_isMin
    have hM_notCyc : ¬ Nonempty (M ≃g cycleGraph (Fintype.card V4)) := fun ⟨e⟩ ↦ by
      have h1 := e.girth_eq
      rw [hM_def.1.2, hcard, SimpleGraph.girth_cycleGraph_of_three_le (by omega)] at h1; omega
    have hchar := min_somborIndex_girth_characterization M hM_isMin (by omega) hM_notCyc
    have hM_so := (hchar.2.2.2 (by omega : 3 = Fintype.card V4 - 1)).2
    rw [hcard] at hM_so; push_cast at hM_so
    have hG_so : G.somborIndex =
        2 * Real.sqrt 2 * ((4 : ℝ) - 3) + 2 * Real.sqrt 13 + Real.sqrt 10 := by
      simpa using somborIndex_unicyclicStar_one 4 (by omega)
    rw [isMinSomborIn_def]
    exact ⟨⟨hConn, hGirth⟩, fun H _ hH ↦ by have hle := hM_def.2 H hH; linarith⟩
  have hno_long : ∀ {u y : V4} (p : G.Walk u y), IsPendantPath G p → p.length < 2 := by
    intro u y p hP; rw [isPendantPath_def] at hP
    obtain ⟨hpath, hlen1, hdu, hdy, _⟩ := hP
    have hdeg_inl : ∀ i : Fin 3, G.degree (Sum.inl i) =
        2 + if i = ⟨0, by omega⟩ then 1 else 0 := fun i ↦ by
      have h := SimpleGraph.degree_attachPendants_inl (cycleGraph 3)
        (fun w ↦ if w = ⟨0, by omega⟩ then 1 else 0) i
      change G.degree (Sum.inl i) = _ at h; rwa [cycleGraph_degree 3 (by omega) i] at h
    have hy_inr : ∃ q, y = Sum.inr q := by
      rcases y with i | q
      · have := hdeg_inl i; omega
      · exact ⟨q, rfl⟩
    obtain ⟨⟨w, j⟩, rfl⟩ := hy_inr
    have hw0 : w = ⟨0, by omega⟩ := by
      by_contra hne
      have h0 : (if w = ⟨0, by omega⟩ then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim
      exact Fin.elim0 (h0 ▸ j)
    have hu0 : u = Sum.inl ⟨0, by omega⟩ := by
      rcases u with i | q
      · have := hdeg_inl i; by_contra hne
        have h0 : (if i = ⟨0, by omega⟩ then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hne (congrArg Sum.inl h)).elim
        omega
      · have : G.degree (Sum.inr q) = 1 :=
          SimpleGraph.degree_attachPendants_inr (cycleGraph 3) _ q
        omega
    cases hrev : p.reverse with
    | nil =>
      have : p.length = 0 := by have := congrArg SimpleGraph.Walk.length hrev; simpa using this
      omega
    | @cons _ z _ hyz q' =>
      have hz0 : z = Sum.inl ⟨0, by omega⟩ := by
        rcases z with i | q
        · exact congrArg Sum.inl (((SimpleGraph.attachPendants_adj_inr_inl (cycleGraph 3)
            (fun w ↦ if w = ⟨0, by omega⟩ then 1 else 0) ⟨w, j⟩ i).mp hyz).trans hw0)
        · exact ((SimpleGraph.attachPendants_adj_inr_inr (cycleGraph 3) _ _ _).mp hyz).elim
      have hzu : z = u := hz0.trans hu0.symm; subst hzu
      have hrev_path : (SimpleGraph.Walk.cons hyz q').IsPath := by rw [← hrev]; exact hpath.reverse
      cases q' with
      | nil =>
        have : p.length = 1 := by have := congrArg SimpleGraph.Walk.length hrev; simpa using this
        omega
      | @cons _ z' _ hzz' q'' =>
        exact ((List.nodup_cons.mp (List.nodup_cons.mp hrev_path.support_nodup).2).1
          (SimpleGraph.Walk.end_mem_support q'')).elim
  exact ⟨hcard, ⟨hConn, hGirth⟩, hnotCyc, hMin, hno_long⟩

/-- **Theorem 2.4 (`main.tex:224-231`)**: Every unicyclic graph `G` of order `n` not isomorphic
to `C_n` satisfies `SO(C_n) < SO(G)`. -/
theorem somborIndex_cycleGraph_lt_of_unicyclic_not_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hnotCyc : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V))) :
    (cycleGraph (Fintype.card V)).somborIndex < G.somborIndex := by
  have hg3 : 3 ≤ G.girth := SimpleGraph.three_le_girth hG.not_isAcyclic
  obtain ⟨u₀, c, hc, hglen⟩ := SimpleGraph.exists_girth_eq_length.mpr hG.not_isAcyclic
  have hgle : G.girth ≤ Fintype.card V := by
    rw [hglen, ← SimpleCycle.length_ofWalk c hc]
    exact (SimpleCycle.ofWalk c hc).length_le_card
  have hglt : G.girth < Fintype.card V := by
    rcases eq_or_lt_of_le hgle with heq | hlt
    · exact (hnotCyc (exists_iso_cycleGraph_of_isUnicyclic_of_girth_eq_card hG heq)).elim
    · exact hlt
  have hge := (somborIndex_ge_of_girth_lt G hG.1 hg3 hglt).1
  rw [somborIndex_cycleGraph_eq (Fintype.card V) (by omega)]
  have h2 : 8 * Real.sqrt 2 < 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h13 : (10 : ℝ) < 3 * Real.sqrt 13 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg 13]
  linarith

end MainTheorems

end Papers.arxiv_2305_04554

end
