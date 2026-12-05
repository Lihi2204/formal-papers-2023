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
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Basic Properties of $G_\ell$: Hamiltonicity, Order, and $2$-Degeneracy

This module formalizes Section 4 of Defrain–Raymond
(`arXiv:2304.09679`), establishing the three structural properties of the ribbed graphs $G_\ell$
under standard Lean axioms:

1. Existence of a Hamiltonian path in $F_p$ connecting the endpoints of the root edge, and hence in
   $G_\ell$ for all $\ell \ge 1$.
2. Exact vertex count and exponential lower bound $|V(G_\ell)| \ge 2^{2^{\ell + 1}}$.
3. Exact degeneracy $\mathrm{d}(G_\ell) = 2$ via $2$-subgraph-degeneracy.

## Main declarations

- `Papers.arxiv_2304_09679.subBlowUpHom`,
  `Papers.arxiv_2304_09679.blowUpGraph_exists_hamiltonian_walk_rootEdge`,
  `Papers.arxiv_2304_09679.blowUpGraph_hasHamiltonianPath`,
  `Papers.arxiv_2304_09679.graph_hasHamiltonianPath`,
  `Papers.arxiv_2304_09679.graph_exists_path_card`:
  Hamiltonian path between the root-edge endpoints of $F_p$ and in $G_\ell$.
- `Papers.arxiv_2304_09679.card_blowUpVertex_eq`,
  `Papers.arxiv_2304_09679.card_blowUpVertex_ge`:
  vertex count formula and lower bound $2^{2^{\ell+1}} \le |V(G_\ell)|$.
- `Papers.arxiv_2304_09679.graph_isSubgraphDegenerate`,
  `Papers.arxiv_2304_09679.graph_isDegenerate`,
  `Papers.arxiv_2304_09679.graph_isDegenerate_of_ge`,
  `Papers.arxiv_2304_09679.graph_degeneracy_le`,
  `Papers.arxiv_2304_09679.graph_degeneracy_eq`:
  $2$-degeneracy and exact degeneracy $2$ of $G_\ell$.

## Source correspondence

- `\label{lem:ham}`: `Papers.arxiv_2304_09679.blowUpGraph_exists_hamiltonian_walk_rootEdge`,
  `Papers.arxiv_2304_09679.blowUpGraph_hasHamiltonianPath`,
  `Papers.arxiv_2304_09679.graph_hasHamiltonianPath`,
  `Papers.arxiv_2304_09679.graph_exists_path_card`.
- `\label{lem:taillede}`: `Papers.arxiv_2304_09679.card_blowUpVertex_eq`,
  `Papers.arxiv_2304_09679.card_blowUpVertex_ge`.
- `\label{lem:2deg}`: `Papers.arxiv_2304_09679.graph_isSubgraphDegenerate`,
  `Papers.arxiv_2304_09679.graph_isDegenerate`,
  `Papers.arxiv_2304_09679.graph_isDegenerate_of_ge`,
  `Papers.arxiv_2304_09679.graph_degeneracy_le`,
  `Papers.arxiv_2304_09679.graph_degeneracy_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### 1. Hamiltonian Paths in $F_p$ and $G_\ell$ -/

/-- Canonical embedding of the depth-`k` tree blow-up into the branch `c` subtree of the
depth-`k + 1` tree blow-up. -/
def subBlowUpHom (k : ℕ) (c : Bool) : blowUpGraph k →g blowUpGraph (k + 1) where
  toFun v :=
    ⟨⟨v.node.bits ++ [c], by
        rw [List.length_append, List.length_singleton]
        exact Nat.add_lt_add_right v.node.length_lt 1⟩,
      v.slot,
      fun hr ↦ by
        rw [BinNode.isRoot_eq_true] at hr
        exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) hr)⟩
  map_rel' {u v} huv := by
    rw [blowUpGraph_adj] at huv ⊢
    rcases huv with ⟨hnode, hsame⟩ | ⟨b, hbits, hdown⟩ | ⟨b, hbits, hdown⟩
    · left
      refine ⟨BinNode.ext ?_, hsame⟩
      dsimp
      rw [hnode]
    · right; left
      refine ⟨b, ?_, hdown⟩
      dsimp
      rw [hbits, List.cons_append]
    · right; right
      refine ⟨b, ?_, hdown⟩
      dsimp
      rw [hbits, List.cons_append]

/-- Definitional expansion of `subBlowUpHom`. -/
theorem subBlowUpHom_def (k : ℕ) (c : Bool) (v : BlowUpVertex k) :
    subBlowUpHom k c v =
      ⟨⟨v.node.bits ++ [c], by
          rw [List.length_append, List.length_singleton]
          exact Nat.add_lt_add_right v.node.length_lt 1⟩,
        v.slot,
        fun hr ↦ by
          rw [BinNode.isRoot_eq_true] at hr
          exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) hr)⟩ := by
  dsimp [subBlowUpHom]

/-- The binary word of `subBlowUpHom k c v` appends `[c]` to `v.node.bits`. -/
@[simp]
theorem subBlowUpHom_apply_bits (k : ℕ) (c : Bool) (v : BlowUpVertex k) :
    (subBlowUpHom k c v).node.bits = v.node.bits ++ [c] := by
  dsimp [subBlowUpHom]

/-- `subBlowUpHom` preserves bag slots. -/
@[simp]
theorem subBlowUpHom_apply_slot (k : ℕ) (c : Bool) (v : BlowUpVertex k) :
    (subBlowUpHom k c v).slot = v.slot := by
  dsimp [subBlowUpHom]

/-- `subBlowUpHom k c` is injective on vertices. -/
theorem subBlowUpHom_injective (k : ℕ) (c : Bool) :
    Function.Injective (subBlowUpHom k c) := by
  intro u v huv
  have hbits := congrArg (fun x : BlowUpVertex (k + 1) ↦ x.node.bits) huv
  simp only [subBlowUpHom_apply_bits, List.append_cancel_right_eq] at hbits
  have hslot := congrArg (fun x : BlowUpVertex (k + 1) ↦ x.slot) huv
  simp only [subBlowUpHom_apply_slot] at hslot
  exact BlowUpVertex.ext (BinNode.ext hbits) hslot

private def childVertex {k : ℕ} (hk : 1 ≤ k) (c : Bool) (s : BagSlot) :
    BlowUpVertex (k + 1) :=
  ⟨⟨[c], by simp; omega⟩, s, fun hr ↦ by rw [BinNode.isRoot_eq_true] at hr; simp at hr⟩

private lemma subBlowUpHom_root_clique {k : ℕ} (hk : 1 ≤ k) (c : Bool) (i : Fin 3) :
    subBlowUpHom k c ⟨BinNode.root hk, .clique i, fun _ ↦ BagSlot.isClique_clique i⟩ =
      childVertex hk c (.clique i) := by
  apply BlowUpVertex.ext
  · apply BinNode.ext
    have hbits : (BinNode.root hk).bits = [] :=
      (BinNode.depth_eq_one_iff (BinNode.root hk)).mp (BinNode.depth_root hk)
    simp [childVertex, hbits]
  · rfl

private lemma list_nodup_append_mid_of_perm {α : Type*} {L₁ L₂ L₃ A B : List α}
    (h123 : (L₁ ++ L₂ ++ L₃).Nodup) (hA : A.Nodup) (hB : B.Nodup)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (h123AB : ∀ x ∈ L₁ ++ L₂ ++ L₃, ∀ y ∈ A ++ B, x ≠ y) :
    (L₁ ++ (A ++ (L₂ ++ (B ++ L₃)))).Nodup := by
  have hperm : (L₁ ++ (A ++ (L₂ ++ (B ++ L₃)))).Perm ((L₁ ++ L₂ ++ L₃) ++ (A ++ B)) := by
    have h1 : (L₁ ++ (A ++ (L₂ ++ (B ++ L₃)))).Perm (L₁ ++ (L₂ ++ (A ++ (B ++ L₃)))) :=
      List.Perm.append_left L₁ (List.perm_append_comm_assoc A L₂ (B ++ L₃))
    have h2 : (L₁ ++ (L₂ ++ (A ++ (B ++ L₃)))).Perm (L₁ ++ (L₂ ++ (L₃ ++ (A ++ B)))) := by
      refine List.Perm.append_left L₁ (List.Perm.append_left L₂ ?_)
      simpa [List.append_assoc] using List.perm_append_comm (l₁ := A ++ B) (l₂ := L₃)
    simpa [List.append_assoc] using h1.trans h2
  rw [hperm.nodup_iff, List.nodup_append]
  exact ⟨h123, List.nodup_append.mpr ⟨hA, hB, hAB⟩, h123AB⟩

/-- For every `p ≥ 1`, `blowUpGraph p` contains a Hamiltonian path between the two endpoints of
its root edge. -/
theorem blowUpGraph_exists_hamiltonian_walk_rootEdge {p : ℕ} (hp : 1 ≤ p) :
    ∃ q : (blowUpGraph p).Walk ⟨BinNode.root hp, .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩
      ⟨BinNode.root hp, .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩, q.IsHamiltonian := by
  induction p, hp using Nat.le_induction with
  | base =>
    let r₀ : BlowUpVertex 1 := ⟨BinNode.root le_rfl, .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩
    let r₁ : BlowUpVertex 1 := ⟨BinNode.root le_rfl, .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩
    let r₂ : BlowUpVertex 1 := ⟨BinNode.root le_rfl, .clique 2, fun _ ↦ BagSlot.isClique_clique 2⟩
    have h02 : (blowUpGraph 1).Adj r₀ r₂ := by
      rw [blowUpGraph_adj]
      exact Or.inl ⟨rfl, by dsimp only [r₀, r₂]; simp⟩
    have h21 : (blowUpGraph 1).Adj r₂ r₁ := by
      rw [blowUpGraph_adj]
      exact Or.inl ⟨rfl, by dsimp only [r₂, r₁]; simp⟩
    let q : (blowUpGraph 1).Walk r₀ r₁ := .cons h02 (.cons h21 .nil)
    have hnd : q.support.Nodup := by
      refine List.Nodup.of_map (fun v : BlowUpVertex 1 ↦ v.slot) ?_
      change [BagSlot.clique 0, .clique 2, .clique 1].Nodup
      simp [List.nodup_cons, Fin.ext_iff]
    refine ⟨q, (SimpleGraph.Walk.IsPath.mk' hnd).isHamiltonian_of_mem fun v ↦ ?_⟩
    have hbits : v.node.bits = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp v.node.length_lt)
    have hroot_bits : (BinNode.root le_rfl (p := 1)).bits = [] :=
      (BinNode.depth_eq_one_iff _).mp (BinNode.depth_root le_rfl)
    have hnode : v.node = BinNode.root le_rfl := BinNode.ext (hbits.trans hroot_bits.symm)
    have hcl : v.slot.isClique = true := v.root_clique ((BinNode.isRoot_eq_true _).mpr hbits)
    obtain ⟨i, his⟩ := (BagSlot.isClique_eq_true_iff v.slot).mp hcl
    fin_cases i
    · have hv : v = r₀ := BlowUpVertex.ext hnode his
      rw [hv]; exact q.start_mem_support
    · have hv : v = r₁ := BlowUpVertex.ext hnode his
      rw [hv]; exact q.end_mem_support
    · have hv : v = r₂ := BlowUpVertex.ext hnode his
      rw [hv]; simp [q, r₂]
  | succ k hk ih =>
    obtain ⟨q, hq⟩ := ih
    have hk' : 1 ≤ k + 1 := by omega
    have hroot_bits : (BinNode.root hk').bits = [] :=
      (BinNode.depth_eq_one_iff _).mp (BinNode.depth_root hk')
    let r₀ : BlowUpVertex (k + 1) :=
      ⟨BinNode.root hk', .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩
    let r₁ : BlowUpVertex (k + 1) :=
      ⟨BinNode.root hk', .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩
    let r₂ : BlowUpVertex (k + 1) :=
      ⟨BinNode.root hk', .clique 2, fun _ ↦ BagSlot.isClique_clique 2⟩
    let qL : (blowUpGraph (k + 1)).Walk
        (childVertex hk false (.clique 0)) (childVertex hk false (.clique 1)) :=
      (q.map (subBlowUpHom k false)).copy
        (subBlowUpHom_root_clique hk false 0) (subBlowUpHom_root_clique hk false 1)
    let qR : (blowUpGraph (k + 1)).Walk
        (childVertex hk true (.clique 0)) (childVertex hk true (.clique 1)) :=
      (q.map (subBlowUpHom k true)).copy
        (subBlowUpHom_root_clique hk true 0) (subBlowUpHom_root_clique hk true 1)
    have child_same : ∀ (c : Bool) (s₁ s₂ : BagSlot),
        s₁.sameBagAdj s₂ = true →
        (blowUpGraph (k + 1)).Adj (childVertex hk c s₁) (childVertex hk c s₂) := by
      intro c s₁ s₂ h
      rw [blowUpGraph_adj]
      exact Or.inl ⟨rfl, h⟩
    have root_to_child : ∀ (i : Fin 3) (c b : Bool),
        (BagSlot.clique i).treeDownAdj c (.tpred b) = true →
        (blowUpGraph (k + 1)).Adj
          ⟨BinNode.root hk', .clique i, fun _ ↦ BagSlot.isClique_clique i⟩
          (childVertex hk c (.tpred b)) := by
      intro i c b h
      rw [blowUpGraph_adj]
      exact Or.inr (Or.inl ⟨c, by simp [childVertex, hroot_bits], h⟩)
    have child_to_root : ∀ (i : Fin 3) (c b : Bool),
        (BagSlot.clique i).treeDownAdj c (.tpred b) = true →
        (blowUpGraph (k + 1)).Adj (childVertex hk c (.tpred b))
          ⟨BinNode.root hk', .clique i, fun _ ↦ BagSlot.isClique_clique i⟩ := by
      intro i c b h
      rw [blowUpGraph_adj]
      exact Or.inr (Or.inr ⟨c, by simp [childVertex, hroot_bits], h⟩)
    let tailR : (blowUpGraph (k + 1)).Walk (childVertex hk true (.clique 1)) r₁ :=
      .cons (child_same true (.clique 1) (.bpred true) (by simp)) <|
      .cons (child_same true (.bpred true) (.tpred true) (by simp)) <|
      .cons (child_to_root 1 true true (by simp)) .nil
    let mid : (blowUpGraph (k + 1)).Walk (childVertex hk false (.clique 1)) r₁ :=
      .cons (child_same false (.clique 1) (.bpred true) (by simp)) <|
      .cons (child_same false (.bpred true) (.tpred true) (by simp)) <|
      .cons (child_to_root 2 false true (by simp)) <|
      .cons (root_to_child 2 true false (by simp)) <|
      .cons (child_same true (.tpred false) (.bpred false) (by simp)) <|
      .cons (child_same true (.bpred false) (.clique 0) (by simp)) <|
      qR.append tailR
    let Q : (blowUpGraph (k + 1)).Walk r₀ r₁ :=
      .cons (root_to_child 0 false false (by simp)) <|
      .cons (child_same false (.tpred false) (.bpred false) (by simp)) <|
      .cons (child_same false (.bpred false) (.clique 0) (by simp)) <|
      qL.append mid
    let L₁ : List (BlowUpVertex (k + 1)) :=
      [r₀, childVertex hk false (.tpred false), childVertex hk false (.bpred false)]
    let L₂ : List (BlowUpVertex (k + 1)) :=
      [childVertex hk false (.bpred true), childVertex hk false (.tpred true), r₂,
        childVertex hk true (.tpred false), childVertex hk true (.bpred false)]
    let L₃ : List (BlowUpVertex (k + 1)) :=
      [childVertex hk true (.bpred true), childVertex hk true (.tpred true), r₁]
    have hqL_supp : qL.support = q.support.map (subBlowUpHom k false) := by
      simp [qL]
    have hqR_supp : qR.support = q.support.map (subBlowUpHom k true) := by
      simp [qR]
    have hQ_supp : Q.support = L₁ ++ (qL.support ++ (L₂ ++ (qR.support ++ L₃))) := by
      simp [Q, mid, tailR, L₁, L₂, L₃, r₀, r₁, r₂, SimpleGraph.Walk.support_append]
    have h123 : (L₁ ++ L₂ ++ L₃).Nodup := by
      refine List.Nodup.of_map (fun v : BlowUpVertex (k + 1) ↦ (v.node.bits, v.slot)) ?_
      have hmap :
          (L₁ ++ L₂ ++ L₃).map (fun v : BlowUpVertex (k + 1) ↦ (v.node.bits, v.slot)) =
            [([], BagSlot.clique 0), ([false], .tpred false), ([false], .bpred false),
              ([false], .bpred true), ([false], .tpred true), ([], .clique 2),
              ([true], .tpred false), ([true], .bpred false),
              ([true], .bpred true), ([true], .tpred true), ([], .clique 1)] := by
        simp [L₁, L₂, L₃, r₀, r₁, r₂, childVertex, hroot_bits]
      rw [hmap]
      simp [List.nodup_cons, Fin.ext_iff]
    have hqL_nd : qL.support.Nodup := by
      rw [hqL_supp]
      exact hq.isPath.support_nodup.map (subBlowUpHom_injective k false)
    have hqR_nd : qR.support.Nodup := by
      rw [hqR_supp]
      exact hq.isPath.support_nodup.map (subBlowUpHom_injective k true)
    have hLR_disj : ∀ x ∈ qL.support, ∀ y ∈ qR.support, x ≠ y := by
      intro x hx y hy hxy
      rw [hqL_supp, List.mem_map] at hx
      rw [hqR_supp, List.mem_map] at hy
      obtain ⟨u, _, rfl⟩ := hx
      obtain ⟨v, _, rfl⟩ := hy
      have hbits := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) hxy
      simp only [subBlowUpHom_apply_bits] at hbits
      have hlast := congrArg (fun l : List Bool ↦ l.getLast?) hbits
      simp at hlast
    have h123_disj : ∀ x ∈ L₁ ++ L₂ ++ L₃, ∀ y ∈ qL.support ++ qR.support, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      have hy_sub : ∃ c : Bool, ∃ w : BlowUpVertex k, subBlowUpHom k c w = x := by
        rw [List.mem_append, hqL_supp, hqR_supp, List.mem_map, List.mem_map] at hy
        rcases hy with ⟨w, _, hw⟩ | ⟨w, _, hw⟩
        · exact ⟨false, w, hw⟩
        · exact ⟨true, w, hw⟩
      obtain ⟨c, w, rfl⟩ := hy_sub
      have hbits_eq : ∀ b : Bool, w.node.bits ++ [c] = [b] → w.slot.isClique = true := by
        intro b hb
        have hnil : w.node.bits = [] := by
          have hlen := congrArg List.length hb
          simpa using hlen
        exact w.root_clique ((BinNode.isRoot_eq_true _).mpr hnil)
      simp only [L₁, L₂, L₃, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h | h | h | h | h | h
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        simp [r₀, hroot_bits] at hb
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq false hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq false hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq false hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq false hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        simp [r₂, hroot_bits] at hb
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq true hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq true hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq true hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        have hs := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.slot) h
        simp only [subBlowUpHom_apply_bits, childVertex, subBlowUpHom_apply_slot] at hb hs
        have hcl := hbits_eq true hb
        simp [hs] at hcl
      · have hb := congrArg (fun z : BlowUpVertex (k + 1) ↦ z.node.bits) h
        simp [r₁, hroot_bits] at hb
    have hQ_nd : Q.support.Nodup := by
      rw [hQ_supp]
      exact list_nodup_append_mid_of_perm h123 hqL_nd hqR_nd hLR_disj h123_disj
    refine ⟨Q, (SimpleGraph.Walk.IsPath.mk' hQ_nd).isHamiltonian_of_mem fun v ↦ ?_⟩
    rw [hQ_supp]
    by_cases hnil : v.node.bits = []
    · have hnode : v.node = BinNode.root hk' := BinNode.ext (hnil.trans hroot_bits.symm)
      have hcl : v.slot.isClique = true := v.root_clique ((BinNode.isRoot_eq_true _).mpr hnil)
      obtain ⟨i, his⟩ := (BagSlot.isClique_eq_true_iff v.slot).mp hcl
      fin_cases i
      · have hv : v = r₀ := BlowUpVertex.ext hnode his
        rw [hv]; simp [L₁]
      · have hv : v = r₁ := BlowUpVertex.ext hnode his
        rw [hv]; simp [L₃]
      · have hv : v = r₂ := BlowUpVertex.ext hnode his
        rw [hv]; simp [L₂]
    · have hdrop_lt : v.node.bits.dropLast.length < k := by
        have h1 : 1 ≤ v.node.bits.length := List.length_pos_iff.mpr hnil
        have h2 := v.node.length_lt
        simp only [List.length_dropLast]
        omega
      let u : BinNode k := ⟨v.node.bits.dropLast, hdrop_lt⟩
      let c : Bool := v.node.bits.getLast hnil
      have hnode_eq : v.node = ⟨u.bits ++ [c], by
          rw [List.length_append, List.length_singleton]
          exact Nat.add_lt_add_right u.length_lt 1⟩ :=
        BinNode.ext (List.dropLast_append_getLast hnil).symm
      by_cases hdrop_nil : v.node.bits.dropLast = []
      · have hbits_single : v.node.bits = [c] := by
          have hdl := List.dropLast_append_getLast hnil
          rw [hdrop_nil, List.nil_append] at hdl
          exact hdl.symm
        have hv_child : ∀ s, v.slot = s → v = childVertex hk c s := fun s hs ↦
          BlowUpVertex.ext (BinNode.ext (hbits_single.trans rfl)) hs
        cases hs : v.slot with
        | clique i =>
          let w : BlowUpVertex k := ⟨u, .clique i, fun _ ↦ BagSlot.isClique_clique i⟩
          have hw_eq : subBlowUpHom k c w = v := BlowUpVertex.ext hnode_eq.symm hs.symm
          have hw_mem : w ∈ q.support := hq.mem_support w
          by_cases hc : c = false
          · simp only [List.mem_append, hqL_supp, List.mem_map]
            right; left; exact ⟨w, hw_mem, by simpa [hc] using hw_eq⟩
          · have hc' : c = true := Bool.eq_true_of_not_eq_false hc
            simp only [List.mem_append, hqR_supp, List.mem_map]
            right; right; right; left; exact ⟨w, hw_mem, by simpa [hc'] using hw_eq⟩
        | tpred b =>
          by_cases hc : c = false
          · cases b <;> simp [L₁, L₂, L₃, hv_child _ hs, hc]
          · have hc' : c = true := Bool.eq_true_of_not_eq_false hc
            cases b <;> simp [L₁, L₂, L₃, hv_child _ hs, hc']
        | bpred b =>
          by_cases hc : c = false
          · cases b <;> simp [L₁, L₂, L₃, hv_child _ hs, hc]
          · have hc' : c = true := Bool.eq_true_of_not_eq_false hc
            cases b <;> simp [L₁, L₂, L₃, hv_child _ hs, hc']
      · have hu_root : u.isRoot = false := (BinNode.isRoot_eq_false u).mpr hdrop_nil
        let w : BlowUpVertex k := ⟨u, v.slot, fun hr ↦ by simp [hu_root] at hr⟩
        have hw_eq : subBlowUpHom k c w = v := BlowUpVertex.ext hnode_eq.symm rfl
        have hw_mem : w ∈ q.support := hq.mem_support w
        by_cases hc : c = false
        · simp only [List.mem_append, hqL_supp, List.mem_map]
          right; left; exact ⟨w, hw_mem, by simpa [hc] using hw_eq⟩
        · have hc' : c = true := Bool.eq_true_of_not_eq_false hc
          simp only [List.mem_append, hqR_supp, List.mem_map]
          right; right; right; left; exact ⟨w, hw_mem, by simpa [hc'] using hw_eq⟩

/-- For every `p ≥ 1`, `blowUpGraph p` has a Hamiltonian path. -/
theorem blowUpGraph_hasHamiltonianPath {p : ℕ} (hp : 1 ≤ p) :
    (blowUpGraph p).HasHamiltonianPath :=
  let ⟨q, hq⟩ := blowUpGraph_exists_hamiltonian_walk_rootEdge hp
  ⟨_, _, q, hq⟩

/-- For every `l ≥ 1`, `graph l` has a Hamiltonian path. -/
theorem graph_hasHamiltonianPath {l : ℕ} (hl : 1 ≤ l) :
    (graph l).HasHamiltonianPath :=
  (blowUpGraph_hasHamiltonianPath (by have := three_le_intervalHeight hl; omega)).mono
    (blowUpGraph_le_graph l)

/-- For every `l ≥ 1`, `graph l` contains a path visiting all vertices. -/
theorem graph_exists_path_card {l : ℕ} (hl : 1 ≤ l) :
    ∃ u v, ∃ q : (graph l).Walk u v,
      q.IsPath ∧ q.support.length = Fintype.card (BlowUpVertex (intervalHeight l)) := by
  obtain ⟨u, v, q, hq⟩ := graph_hasHamiltonianPath hl
  exact ⟨u, v, q, hq.isPath, hq.length_support⟩

/-! ### 2. Vertex Count Formula and Lower Bound -/

/-- Exact vertex count of `graph l` for `l ≥ 1`:
`|V(G_l)| = 7 * 2^(5 * 2^(l - 1) - 2) - 11`. -/
theorem card_blowUpVertex_eq {l : ℕ} (hl : 1 ≤ l) :
    Fintype.card (BlowUpVertex (intervalHeight l)) = 7 * 2 ^ (5 * 2 ^ (l - 1) - 2) - 11 := by
  have hp : 1 ≤ intervalHeight l := by have := three_le_intervalHeight hl; omega
  rw [card_blowUpVertex hp, card_binNode, intervalHeight_eq hl]
  have hpow : 1 ≤ 2 ^ (5 * 2 ^ (l - 1) - 2) := Nat.one_le_two_pow
  omega

/-- Exponential lower bound on the vertex count of `graph l` for `l ≥ 1`:
`2 ^ (2 ^ (l + 1)) ≤ |V(G_l)|`. -/
theorem card_blowUpVertex_ge {l : ℕ} (hl : 1 ≤ l) :
    2 ^ (2 ^ (l + 1)) ≤ Fintype.card (BlowUpVertex (intervalHeight l)) := by
  rw [card_blowUpVertex_eq hl]
  set m : ℕ := 2 ^ (l - 1)
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have hexp : 2 ^ (l + 1) = 4 * m := by
    have hl_eq : l + 1 = (l - 1) + 2 := by omega
    rw [hl_eq, pow_add]
    change m * 4 = 4 * m
    omega
  have hpow_le : 2 ^ (4 * m - 1) ≤ 2 ^ (5 * m - 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_double : 2 ^ (4 * m) = 2 * 2 ^ (4 * m - 1) := by
    have h4m : 4 * m = (4 * m - 1) + 1 := by omega
    conv_lhs => rw [h4m, pow_succ']
  have hpow8 : 8 ≤ 2 ^ (4 * m - 1) := by
    change 2 ^ 3 ≤ 2 ^ (4 * m - 1)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [hexp, hpow_double]
  omega

/-! ### 3. Two-Degeneracy of $G_\ell$ -/

private def slotOrder : BagSlot → ℕ
  | .clique 2 => 3
  | .clique 0 => 2
  | .clique 1 => 2
  | .bpred _ => 1
  | .tpred _ => 0

private lemma slotOrder_le_three (s : BagSlot) : slotOrder s ≤ 3 := by
  cases s with
  | clique i => fin_cases i <;> decide
  | tpred b => cases b <;> decide
  | bpred b => cases b <;> decide

private def degKey {p : ℕ} (v : BlowUpVertex p) : ℕ :=
  4 * v.depth + slotOrder v.slot

private lemma depth_le_of_degKey_le {p : ℕ} {u v : BlowUpVertex p}
    (h : degKey u ≤ degKey v) : u.depth ≤ v.depth := by
  dsimp [degKey] at h
  have := slotOrder_le_three v.slot
  omega

private lemma slotOrder_le_of_degKey_le_of_depth_eq {p : ℕ} {u v : BlowUpVertex p}
    (h : degKey u ≤ degKey v) (hd : u.depth = v.depth) :
    slotOrder u.slot ≤ slotOrder v.slot := by
  dsimp [degKey] at h
  omega

private lemma treeDownAdj_tpred_inj {c b : Bool} {s₁ s₂ : BagSlot}
    (h₁ : s₁.treeDownAdj c (.tpred b) = true)
    (h₂ : s₂.treeDownAdj c (.tpred b) = true) : s₁ = s₂ := by
  rw [BagSlot.treeDownAdj_eq_true_iff] at h₁ h₂
  cases c <;> cases b <;> simp at h₁ h₂
  all_goals exact h₁.trans h₂.symm

private lemma graph_adj_of_slot_clique_top_of_depth_le {l : ℕ}
    {v w : BlowUpVertex (intervalHeight l)} {i : Fin 3}
    (hi : i = 0 ∨ i = 1) (hv : v.slot = .clique i)
    (hadj : (graph l).Adj v w) (hdep : w.depth ≤ v.depth) :
    w.node = v.node ∧ v.slot.sameBagAdj w.slot = true := by
  rw [graph_adj, isRibEdge_def] at hadj
  rcases hadj with hb | (hr | hr)
  · rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, hsame⟩ | ⟨_, hbits, _⟩ | ⟨_, _, hdown⟩
    · exact ⟨hnode.symm, hsame⟩
    · exfalso
      rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
        hbits, List.length_cons] at hdep
      omega
    · exfalso
      rcases hi with rfl | rfl <;> cases hws : w.slot <;>
        rw [hv, hws] at hdown <;> simp at hdown
  · exfalso
    have := isRibDirected_depth_le hr
    omega
  · exfalso
    rw [isRibDirected_def] at hr
    rcases hr.2.2.2 with ⟨_, htp⟩ | ⟨_, hbp⟩
    · rw [hv] at htp; simp at htp
    · rw [hv] at hbp; simp at hbp

private lemma ncard_le_two_of_subset_union_subsingleton {α : Type*} [Finite α]
    {T T₁ T₂ : Set α} (hsub : T ⊆ T₁ ∪ T₂)
    (h₁ : ∀ {a b : α}, a ∈ T₁ → b ∈ T₁ → a = b)
    (h₂ : ∀ {a b : α}, a ∈ T₂ → b ∈ T₂ → a = b) :
    T.ncard ≤ 2 := by
  have hc₁ : T₁.ncard ≤ 1 := (Set.ncard_le_one_iff (Set.toFinite T₁)).mpr h₁
  have hc₂ : T₂.ncard ≤ 1 := (Set.ncard_le_one_iff (Set.toFinite T₂)).mpr h₂
  calc T.ncard ≤ (T₁ ∪ T₂).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ T₁.ncard + T₂.ncard := Set.ncard_union_le T₁ T₂
    _ ≤ 2 := by omega

/-- `graph l` is `2`-subgraph-degenerate for every `l : ℕ`. -/
theorem graph_isSubgraphDegenerate (l : ℕ) : (graph l).IsSubgraphDegenerate 2 := by
  intro S hSfin hSne
  classical
  let F : Finset (BlowUpVertex (intervalHeight l)) := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  obtain ⟨v, hvF, hv_max⟩ := F.exists_max_image degKey hFne
  have hvS : v ∈ S := hSfin.mem_toFinset.mp hvF
  have hmax : ∀ w ∈ S,
      w.depth ≤ v.depth ∧ (w.depth = v.depth → slotOrder w.slot ≤ slotOrder v.slot) := by
    intro w hwS
    have hw_le : degKey w ≤ degKey v := hv_max w (hSfin.mem_toFinset.mpr hwS)
    exact ⟨depth_le_of_degKey_le hw_le, slotOrder_le_of_degKey_le_of_depth_eq hw_le⟩
  refine ⟨v, hvS, ?_⟩
  let T : Set (BlowUpVertex (intervalHeight l)) := {w ∈ S | (graph l).Adj v w}
  change T.ncard ≤ 2
  cases hv : v.slot with
  | clique i =>
    fin_cases i
    · refine ncard_le_two_of_subset_union_subsingleton
        (T₁ := {w | w.node = v.node ∧ w.slot = .clique 1})
        (T₂ := {w | w.node = v.node ∧ w.slot = .bpred false}) ?_ ?_ ?_
      · intro w ⟨hwS, hadj⟩
        obtain ⟨hnode, hsame⟩ :=
          graph_adj_of_slot_clique_top_of_depth_le (Or.inl rfl) hv hadj (hmax w hwS).1
        rw [hv] at hsame
        have hw_ord : slotOrder w.slot ≤ 2 := by
          have := (hmax w hwS).2 (by simp [BlowUpVertex.depth_def, hnode])
          simpa [hv, slotOrder] using this
        cases hw : w.slot with
        | clique j =>
          rw [hw] at hsame hw_ord
          fin_cases j
          · simp at hsame
          · exact Or.inl ⟨hnode, by simpa using hw⟩
          · simp [slotOrder] at hw_ord
        | tpred _ => rw [hw] at hsame; simp at hsame
        | bpred b =>
          rw [hw] at hsame
          cases b
          · exact Or.inr ⟨hnode, by simpa using hw⟩
          · simp at hsame
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    · refine ncard_le_two_of_subset_union_subsingleton
        (T₁ := {w | w.node = v.node ∧ w.slot = .clique 0})
        (T₂ := {w | w.node = v.node ∧ w.slot = .bpred true}) ?_ ?_ ?_
      · intro w ⟨hwS, hadj⟩
        obtain ⟨hnode, hsame⟩ :=
          graph_adj_of_slot_clique_top_of_depth_le (Or.inr rfl) hv hadj (hmax w hwS).1
        rw [hv] at hsame
        have hw_ord : slotOrder w.slot ≤ 2 := by
          have := (hmax w hwS).2 (by simp [BlowUpVertex.depth_def, hnode])
          simpa [hv, slotOrder] using this
        cases hw : w.slot with
        | clique j =>
          rw [hw] at hsame hw_ord
          fin_cases j
          · exact Or.inl ⟨hnode, by simpa using hw⟩
          · simp at hsame
          · simp [slotOrder] at hw_ord
        | tpred _ => rw [hw] at hsame; simp at hsame
        | bpred b =>
          rw [hw] at hsame
          cases b
          · simp at hsame
          · exact Or.inr ⟨hnode, by simpa using hw⟩
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    · refine ncard_le_two_of_subset_union_subsingleton
        (T₁ := {w | w.node = v.node ∧ w.slot = .clique 0})
        (T₂ := {w | w.node = v.node ∧ w.slot = .clique 1}) ?_ ?_ ?_
      · intro w ⟨hwS, hadj⟩
        rcases graph_adj_of_slot_clique_two hv hadj with ⟨hnode, htop⟩ | ⟨hlt, _⟩
        · rcases (BagSlot.isTopEdge_eq_true_iff w.slot).mp htop with hw0 | hw1
          · exact Or.inl ⟨hnode, hw0⟩
          · exact Or.inr ⟨hnode, hw1⟩
        · exfalso
          have := (hmax w hwS).1
          omega
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
      · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
  | tpred b =>
    refine ncard_le_two_of_subset_union_subsingleton
      (T₁ := {w | ∃ c : Bool, v.node.bits = c :: w.node.bits ∧
        w.slot.treeDownAdj c (.tpred b) = true})
      (T₂ := {w | isRibDirected l w v}) ?_ ?_ ?_
    · intro w ⟨hwS, hadj⟩
      rcases graph_adj_of_slot_tpred hv hadj with ⟨hnode, hwb⟩ | hdown | hrib
      · exfalso
        have hord := (hmax w hwS).2 (by simp [BlowUpVertex.depth_def, hnode])
        rw [hv, hwb] at hord
        simp [slotOrder] at hord
      · exact Or.inl hdown
      · exact Or.inr hrib
    · rintro a b ⟨ca, hba, hda⟩ ⟨cb, hbb, hdb⟩
      have hcons : ca :: a.node.bits = cb :: b.node.bits := hba.symm.trans hbb
      obtain ⟨rfl, hbits⟩ := List.cons.inj hcons
      exact BlowUpVertex.ext (BinNode.ext hbits) (treeDownAdj_tpred_inj hda hdb)
    · rintro a b ha hb
      change isRibDirected l a v at ha
      change isRibDirected l b v at hb
      have hnode := rib_source_node_unique ha hb
      rw [isRibDirected_def] at ha hb
      have has : a.slot = .clique 0 := by
        rcases ha.2.2.2 with ⟨hs, _⟩ | ⟨_, hbp⟩
        · exact hs
        · rw [hv] at hbp; simp at hbp
      have hbs : b.slot = .clique 0 := by
        rcases hb.2.2.2 with ⟨hs, _⟩ | ⟨_, hbp⟩
        · exact hs
        · rw [hv] at hbp; simp at hbp
      exact BlowUpVertex.ext hnode (has.trans hbs.symm)
  | bpred b =>
    refine ncard_le_two_of_subset_union_subsingleton
      (T₁ := {w | w.node = v.node ∧ w.slot = .tpred b})
      (T₂ := {w | isRibDirected l w v}) ?_ ?_ ?_
    · intro w ⟨hwS, hadj⟩
      rcases graph_adj_of_slot_bpred hv hadj with ⟨hnode, hwt⟩ | ⟨hnode, htop⟩ | hrib
      · exact Or.inl ⟨hnode, hwt⟩
      · exfalso
        have hord := (hmax w hwS).2 (by simp [BlowUpVertex.depth_def, hnode])
        rcases (BagSlot.isTopEdge_eq_true_iff w.slot).mp htop with hw0 | hw1
        · rw [hv, hw0] at hord; simp [slotOrder] at hord
        · rw [hv, hw1] at hord; simp [slotOrder] at hord
      · exact Or.inr hrib
    · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact BlowUpVertex.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    · rintro a b ha hb
      change isRibDirected l a v at ha
      change isRibDirected l b v at hb
      have hnode := rib_source_node_unique ha hb
      rw [isRibDirected_def] at ha hb
      have has : a.slot = .clique 1 := by
        rcases ha.2.2.2 with ⟨_, htp⟩ | ⟨hs, _⟩
        · rw [hv] at htp; simp at htp
        · exact hs
      have hbs : b.slot = .clique 1 := by
        rcases hb.2.2.2 with ⟨_, htp⟩ | ⟨hs, _⟩
        · rw [hv] at htp; simp at htp
        · exact hs
      exact BlowUpVertex.ext hnode (has.trans hbs.symm)

/-- `graph l` is `2`-degenerate for every `l : ℕ`. -/
theorem graph_isDegenerate (l : ℕ) : (graph l).IsDegenerate 2 :=
  (graph_isSubgraphDegenerate l).isDegenerate

/-- `graph l` is `k`-degenerate for every `k ≥ 2`. -/
theorem graph_isDegenerate_of_ge {l k : ℕ} (hk : 2 ≤ k) : (graph l).IsDegenerate k :=
  (graph_isDegenerate l).mono hk

/-- The degeneracy of `graph l` is at most `2`. -/
theorem graph_degeneracy_le (l : ℕ) : (graph l).degeneracy ≤ 2 :=
  (graph_isSubgraphDegenerate l).degeneracy_le

/-- For every `l ≥ 1`, the degeneracy of `graph l` equals `2`. -/
theorem graph_degeneracy_eq {l : ℕ} (hl : 1 ≤ l) : (graph l).degeneracy = 2 := by
  refine le_antisymm (graph_degeneracy_le l) ?_
  by_contra hlt
  have hle1 : (graph l).degeneracy ≤ 1 := by omega
  have h1 : (graph l).IsSubgraphDegenerate 1 :=
    (graph l).isSubgraphDegenerate_degeneracy_of_finite.mono hle1
  have hp : 1 ≤ intervalHeight l := by have := three_le_intervalHeight hl; omega
  let r₀ : BlowUpVertex (intervalHeight l) :=
    ⟨BinNode.root hp, .clique 0, fun _ ↦ BagSlot.isClique_clique 0⟩
  let r₁ : BlowUpVertex (intervalHeight l) :=
    ⟨BinNode.root hp, .clique 1, fun _ ↦ BagSlot.isClique_clique 1⟩
  let r₂ : BlowUpVertex (intervalHeight l) :=
    ⟨BinNode.root hp, .clique 2, fun _ ↦ BagSlot.isClique_clique 2⟩
  let S : Set (BlowUpVertex (intervalHeight l)) := {r₀, r₁, r₂}
  have h01 : (graph l).Adj r₀ r₁ := by
    rw [graph_adj, blowUpGraph_adj]
    exact Or.inl (Or.inl ⟨rfl, by dsimp only [r₀, r₁]; simp⟩)
  have h02 : (graph l).Adj r₀ r₂ := by
    rw [graph_adj, blowUpGraph_adj]
    exact Or.inl (Or.inl ⟨rfl, by dsimp only [r₀, r₂]; simp⟩)
  have h12 : (graph l).Adj r₁ r₂ := by
    rw [graph_adj, blowUpGraph_adj]
    exact Or.inl (Or.inl ⟨rfl, by dsimp only [r₁, r₂]; simp⟩)
  have hne01 : r₀ ≠ r₁ := fun h ↦ by cases congrArg BlowUpVertex.slot h
  have hne02 : r₀ ≠ r₂ := fun h ↦ by cases congrArg BlowUpVertex.slot h
  have hne12 : r₁ ≠ r₂ := fun h ↦ by cases congrArg BlowUpVertex.slot h
  obtain ⟨v, hvS, hcard⟩ := h1 S (Set.toFinite S) ⟨r₀, Set.mem_insert _ _⟩
  have htwo : 2 ≤ {w ∈ S | (graph l).Adj v w}.ncard → False := fun h ↦ by omega
  rcases Set.mem_insert_iff.mp hvS with rfl | hvS'
  · refine htwo ?_
    have hsub : ({r₁, r₂} : Set (BlowUpVertex (intervalHeight l))) ⊆
        {w ∈ S | (graph l).Adj r₀ w} := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), h01⟩
      · rw [Set.mem_singleton_iff.mp hw']
        exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), h02⟩
    simpa [Set.ncard_pair hne12] using Set.ncard_le_ncard hsub (Set.toFinite _)
  · rcases Set.mem_insert_iff.mp hvS' with rfl | hvS''
    · refine htwo ?_
      have hsub : ({r₀, r₂} : Set (BlowUpVertex (intervalHeight l))) ⊆
          {w ∈ S | (graph l).Adj r₁ w} := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · exact ⟨Set.mem_insert _ _, h01.symm⟩
        · rw [Set.mem_singleton_iff.mp hw']
          exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), h12⟩
      simpa [Set.ncard_pair hne02] using Set.ncard_le_ncard hsub (Set.toFinite _)
    · rw [Set.mem_singleton_iff.mp hvS''] at hcard
      have htwo' : 2 ≤ {w ∈ S | (graph l).Adj r₂ w}.ncard := by
        have hsub : ({r₀, r₁} : Set (BlowUpVertex (intervalHeight l))) ⊆
            {w ∈ S | (graph l).Adj r₂ w} := by
          intro w hw
          rcases Set.mem_insert_iff.mp hw with rfl | hw'
          · exact ⟨Set.mem_insert _ _, h02.symm⟩
          · rw [Set.mem_singleton_iff.mp hw']
            exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), h12.symm⟩
        simpa [Set.ncard_pair hne01] using Set.ncard_le_ncard hsub (Set.toFinite _)
      omega

end Papers.arxiv_2304_09679
