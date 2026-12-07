module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v2), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ConnectedDegree
public import Papers.arxiv_2305_01909.ConnectedLocalAndCut
public import Papers.arxiv_2305_01909.ConnectedLocalIndep

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# General-Graph Characterizations of Bounded Vertex-Parameter Counts

Extends the connected forbidden-subgraph characterizations of `arXiv:2305.01909v2` to general
(possibly disconnected) finite simple graphs by bounding both the number of active connected
components via disjoint copies of $P_3$ and $K_3$ and the per-component vertex count via the
connected characterizations at parameter $4n$.

## Main declarations

- **General-graph forbidden-subgraph characterizations**:
  `bounded_deg_ge_two_iff`, `bounded_localIndep_ge_two_iff`,
  `bounded_neighborComp_ge_two_iff`, `bounded_vertexAdhesion_ge_two_iff`.
- **Disconnected vs. connected separation witness**:
  `disconnected_adhesion_two_separation_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v2`):
- `main.tex:490-508`: general-graph characterization of uniformly bounded
  $\#\{v \in V(G) : \deg(v) \ge 2\}$ (`bounded_deg_ge_two_iff`), including component-wise
  extraction of induced $P_3$ or $K_3$ and reduction to parameter $4n$.
- `main.tex:511-517`: general-graph characterization of uniformly bounded
  $\#\{v \in V(G) : \alpha(N(v)) \ge 2\}$ (`bounded_localIndep_ge_two_iff`).
- `main.tex:519-523`: general-graph characterization of uniformly bounded
  $\#\{v \in V(G) : c(N(v)) \ge 2\}$ (`bounded_neighborComp_ge_two_iff`).
- `main.tex:525-529`: general-graph characterization of uniformly bounded
  $\#\{v \in V(G) : \mathrm{adh}(v) \ge 2\}$ (`bounded_vertexAdhesion_ge_two_iff`) and separation
  from the connected condition on $m P_3$ (`disconnected_adhesion_two_separation_witness`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Component-Wise Counting and Disjoint-Copy Parameter Counts -/

private lemma ncard_setOf_two_le_le_mul_of_component_ncard {V : Type*} [Finite V]
    (G : SimpleGraph V) (p : V → ℕ) (M B : ℕ)
    (hM : {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ p v.1}.ncard ≤ M)
    (hB : ∀ C : G.ConnectedComponent, {v : C.supp | 2 ≤ p v.1}.ncard ≤ B) :
    {v : V | 2 ≤ p v}.ncard ≤ M * B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let S : Finset V := Finset.univ.filter fun v ↦ 2 ≤ p v
  let A : Finset G.ConnectedComponent :=
    Finset.univ.filter fun C ↦ ∃ v : C.supp, 2 ≤ p v.1
  have hS_eq : {v : V | 2 ≤ p v} = (S : Set V) := by
    ext v; simp [S]
  have hA_eq : {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ p v.1} =
      (A : Set G.ConnectedComponent) := by
    ext C; simp [A]
  have hA_card : A.card ≤ M := by
    rwa [hA_eq, Set.ncard_coe_finset] at hM
  have hsub : S ⊆ A.biUnion fun C ↦ S.filter fun v ↦ G.connectedComponentMk v = C := by
    intro v hv
    have hpv : 2 ≤ p v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩, hpv⟩⟩
    · exact Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hfiber : ∀ C : G.ConnectedComponent,
      (S.filter fun v ↦ G.connectedComponentMk v = C).card ≤ B := fun C ↦ by
    have himg : Subtype.val '' {u : C.supp | 2 ≤ p u.1} =
        ((S.filter fun v ↦ G.connectedComponentMk v = C) : Set V) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨y, hxC, hpx, rfl⟩
        exact ⟨hpx, (ConnectedComponent.mem_supp_iff C y).mp hxC⟩
      · rintro ⟨hpx, hxC⟩
        exact ⟨x, (ConnectedComponent.mem_supp_iff C x).mpr hxC, hpx, rfl⟩
    have hcard : (S.filter fun v ↦ G.connectedComponentMk v = C).card =
        {u : C.supp | 2 ≤ p u.1}.ncard := by
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hcard ▸ hB C
  rw [hS_eq, Set.ncard_coe_finset]
  calc S.card
    _ ≤ (A.biUnion fun C ↦ S.filter fun v ↦ G.connectedComponentMk v = C).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ C ∈ A, (S.filter fun v ↦ G.connectedComponentMk v = C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ A, B := Finset.sum_le_sum fun C _ ↦ hfiber C
    _ = A.card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * B := Nat.mul_le_mul_right B hA_card

private lemma ncard_active_components_le_of_not_injective {V : Type*} [Finite V]
    (G : SimpleGraph V) (p : V → ℕ) (M : ℕ)
    (hno : ¬ ∃ C : Fin (M + 1) → G.ConnectedComponent,
      Function.Injective C ∧ ∀ i, ∃ v : (C i).supp, 2 ≤ p v.1) :
    {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ p v.1}.ncard ≤ M := by
  classical
  by_contra hgt
  push Not at hgt
  let S := {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ p v.1}
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : M + 1 ≤ Fintype.card S := by
    have heq : {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ p v.1}.ncard = Fintype.card S := by
      change S.ncard = Fintype.card S
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  let emb : Fin (M + 1) ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  exact hno ⟨fun i ↦ (emb i).1, fun i j h ↦ emb.injective (Subtype.ext h), fun i ↦ (emb i).2⟩

private lemma walk_fst_eq_of_boxProd_bot {m : ℕ} {W : Type*} {H : SimpleGraph W}
    {p q : Fin m × W} (w : ((⊥ : SimpleGraph (Fin m)) □ H).Walk p q) :
    p.1 = q.1 := by
  induction w with
  | nil => rfl
  | @cons _ _ _ hab _ ih =>
    rcases boxProd_adj.mp hab with ⟨hbot, _⟩ | ⟨_, hfst⟩
    · exact False.elim hbot
    · exact hfst.trans ih

private def componentIsoBoxProdBot (m : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (w₀ : W) (i : Fin m) :
    H ≃g (((⊥ : SimpleGraph (Fin m)) □ H).induce
      (((⊥ : SimpleGraph (Fin m)) □ H).connectedComponentMk (i, w₀)).supp) := by
  let M := (⊥ : SimpleGraph (Fin m)) □ H
  let C := M.connectedComponentMk (i, w₀)
  let φ : H →g M :=
    { toFun := fun w ↦ (i, w)
      map_rel' := fun hadj ↦ boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩) }
  have hmem : ∀ w : W, (i, w) ∈ C.supp := fun w ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    obtain ⟨u⟩ := hH.preconnected w w₀
    exact ⟨u.map φ⟩
  have hfst : ∀ x : C.supp, x.1.1 = i := fun x ↦ by
    have hr : M.Reachable x.1 (i, w₀) :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C x.1).mp x.2)
    obtain ⟨u⟩ := hr
    exact walk_fst_eq_of_boxProd_bot u
  exact
    { toEquiv :=
        { toFun := fun w ↦ ⟨(i, w), hmem w⟩
          invFun := fun x ↦ x.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ Subtype.ext (Prod.ext (hfst x).symm rfl) }
      map_rel_iff' := fun {w₁ w₂} ↦ by
        change M.Adj (i, w₁) (i, w₂) ↔ H.Adj w₁ w₂
        simp [M, boxProd_adj] }

private lemma pathGraph_three_vertexAdhesion_eq (j : Fin 3) :
    (pathGraph 3).vertexAdhesion j = if j = 1 then 2 else 1 := by
  fin_cases j
  · exact pathGraph_three_endpoint_witness.2.2.1
  · obtain ⟨_, hadh, _⟩ := pathGraph_three_center_witness
    exact hadh
  · have hdeg : (pathGraph 3).degree 2 = 1 := by decide
    have hniso : ¬ (pathGraph 3).IsIsolated 2 :=
      ((pathGraph 3).degree_pos 2).mp (by rw [hdeg]; decide)
    have hncut : ¬ (pathGraph 3).IsCutVertex 2 :=
      vertexAdhesion_le_one_iff_not_isCutVertex.mp
        (((pathGraph 3).vertexAdhesion_le_degree 2).trans hdeg.le)
    exact vertexAdhesion_eq_one_iff.mpr ⟨hniso, hncut⟩

private lemma vertexAdhesion_disjointCopies_pathGraph_three (m : ℕ) (p : Fin m × Fin 3) :
    ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p =
      if p.2 = 1 then 2 else 1 := by
  rcases p with ⟨i, j⟩
  let M := (⊥ : SimpleGraph (Fin m)) □ pathGraph 3
  let C := M.connectedComponentMk (i, 0)
  let e := componentIsoBoxProdBot m (connected_pathGraph.mpr (by decide)) (0 : Fin 3) i
  have hej : (e j).1 = (i, j) := rfl
  calc M.vertexAdhesion (i, j)
    _ = M.vertexAdhesion (e j).1 := by rw [hej]
    _ = (M.induce C.supp).vertexAdhesion (e j) :=
        (vertexAdhesion_induce_connectedComponent_supp M C (e j)).symm
    _ = (pathGraph 3).vertexAdhesion j := e.vertexAdhesion_eq j
    _ = if j = 1 then 2 else 1 := pathGraph_three_vertexAdhesion_eq j

private lemma ncard_vertexAdhesion_eq_two_disjointCopies_pathGraph_three (m : ℕ) :
    {p : Fin m × Fin 3 |
      ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p = 2}.ncard = m := by
  have hset : {p : Fin m × Fin 3 |
      ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p = 2} =
      Set.range (fun i : Fin m ↦ (i, (1 : Fin 3))) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, vertexAdhesion_disjointCopies_pathGraph_three, Set.mem_range,
      Prod.mk.injEq]
    by_cases hj : j = 1
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [hset, Set.ncard_range_of_injective (fun i₁ i₂ h ↦ (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_vertexAdhesion_ge_two_disjointCopies_pathGraph_three (m : ℕ) :
    {p : Fin m × Fin 3 |
      2 ≤ ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p}.ncard = m := by
  have hset : {p : Fin m × Fin 3 |
      2 ≤ ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p} =
      {p : Fin m × Fin 3 |
        ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion p = 2} := by
    ext p
    simp only [Set.mem_ofPred_eq, vertexAdhesion_disjointCopies_pathGraph_three]
    split_ifs <;> omega
  rw [hset, ncard_vertexAdhesion_eq_two_disjointCopies_pathGraph_three]

private lemma ncard_deg_ge_two_disjointCopies_top_three (m : ℕ) :
    {p : Fin m × Fin 3 |
      2 ≤ ((⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 3))).degree p}.ncard = 3 * m := by
  let K := (⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 3))
  have hall : ∀ p : Fin m × Fin 3, 2 ≤ K.degree p := by
    rintro ⟨i, j⟩
    rw [← card_neighborFinset_eq_degree]
    refine Finset.one_lt_card.mpr ⟨(i, j + 1), ?_, (i, j + 2), ?_, ?_⟩
    · rw [mem_neighborFinset]
      refine boxProd_adj.mpr (Or.inr ⟨?_, rfl⟩)
      change j ≠ j + 1
      fin_cases j <;> decide
    · rw [mem_neighborFinset]
      refine boxProd_adj.mpr (Or.inr ⟨?_, rfl⟩)
      change j ≠ j + 2
      fin_cases j <;> decide
    · intro h
      have hj : j + 1 = j + 2 := (Prod.mk.inj h).2
      revert hj; fin_cases j <;> decide
  have huniv : {p : Fin m × Fin 3 | 2 ≤ K.degree p} = Set.univ :=
    Set.eq_univ_of_forall hall
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-! ### 2. Component Induced $P_3$ / $K_3$ Extraction and Active-Component Bounds -/

private lemma finThreeTriple_injective {W : Type*} {u v w : W}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Function.Injective (fun k : Fin 3 ↦ match k with | 0 => u | 1 => v | 2 => w) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h huv | exact absurd h huw | exact absurd h hvw |
      exact absurd h.symm huv | exact absurd h.symm huw | exact absurd h.symm hvw

private lemma isIndContained_pathGraph_three_of_two_nonadj_neighbors {W : Type*}
    {H : SimpleGraph W} {v u w : W} (hvu : H.Adj v u) (hvw : H.Adj v w)
    (huw_ne : u ≠ w) (huw_nadj : ¬ H.Adj u w) :
    pathGraph 3 ⊴ H := by
  let φ : Fin 3 → W := fun k ↦ match k with | 0 => u | 1 => v | 2 => w
  refine ⟨{
    toFun := φ
    inj' := finThreeTriple_injective (H.ne_of_adj hvu).symm huw_ne (H.ne_of_adj hvw)
    map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change H.Adj (φ a) (φ b) ↔ (pathGraph 3).Adj a b
  fin_cases a <;> fin_cases b
  · simp [φ]
  · simp [φ, hvu.symm, pathGraph_adj]
  · simp [φ, huw_nadj, pathGraph_adj]
  · simp [φ, hvu, pathGraph_adj]
  · simp [φ]
  · simp [φ, hvw, pathGraph_adj]
  · have hwu : ¬ H.Adj w u := fun h ↦ huw_nadj h.symm
    simp [φ, hwu, pathGraph_adj]
  · simp [φ, hvw.symm, pathGraph_adj]
  · simp [φ]

private lemma isIndContained_pathGraph_three_or_top_of_two_le_degree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v : W} (hv : 2 ≤ H.degree v) :
    pathGraph 3 ⊴ H ∨ (⊤ : SimpleGraph (Fin 3)) ⊴ H := by
  rw [← card_neighborFinset_eq_degree] at hv
  obtain ⟨u, hu, w, hw, huw_ne⟩ := Finset.one_lt_card.mp hv
  have hvu : H.Adj v u := (mem_neighborFinset H v u).mp hu
  have hvw : H.Adj v w := (mem_neighborFinset H v w).mp hw
  by_cases huw : H.Adj u w
  · refine Or.inr ⟨{
      toFun := fun k ↦ match k with | 0 => u | 1 => v | 2 => w
      inj' := finThreeTriple_injective (H.ne_of_adj hvu).symm huw_ne (H.ne_of_adj hvw)
      map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;>
      simp [hvu, hvu.symm, hvw, hvw.symm, huw, huw.symm]
  · exact Or.inl (isIndContained_pathGraph_three_of_two_nonadj_neighbors hvu hvw huw_ne huw)

private lemma isIndContained_pathGraph_three_of_two_le_localIndep {W : Type*} [Finite W]
    {H : SimpleGraph W} {v : W} (hv : 2 ≤ (H.induce (H.neighborSet v)).indepNum) :
    pathGraph 3 ⊴ H := by
  have hnot : ¬ H.IsClique (H.neighborSet v) := by
    rw [← indepNum_induce_neighborSet_le_one_iff_isClique]
    omega
  have hex : ∃ u w : W, H.Adj v u ∧ H.Adj v w ∧ u ≠ w ∧ ¬ H.Adj u w := by
    by_contra! hall
    exact hnot fun u hu w hw hne ↦ hall u w hu hw hne
  obtain ⟨u, w, hvu, hvw, huw_ne, huw_nadj⟩ := hex
  exact isIndContained_pathGraph_three_of_two_nonadj_neighbors hvu hvw huw_ne huw_nadj

private lemma ncard_active_components_deg_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hP : G.IsInducedSubgraphFree ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3))
    (hK : G.IsInducedSubgraphFree ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 3)))) :
    {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ G.degree v.1}.ncard ≤ 2 * n - 2 := by
  classical
  refine ncard_active_components_le_of_not_injective G (fun v ↦ G.degree v) (2 * n - 2) ?_
  rintro ⟨C, hC_inj, hC_deg⟩
  let M := 2 * n - 2 + 1
  have hM : M = 2 * n - 1 := by omega
  have hor : ∀ i : Fin M,
      pathGraph 3 ⊴ G.induce (C i).supp ∨ (⊤ : SimpleGraph (Fin 3)) ⊴ G.induce (C i).supp := by
    intro i
    obtain ⟨v, hv⟩ := hC_deg i
    rw [← degree_induce_connectedComponent_supp G (C i) v] at hv
    exact isIndContained_pathGraph_three_or_top_of_two_le_degree hv
  let S₁ : Finset (Fin M) := Finset.univ.filter fun i ↦ pathGraph 3 ⊴ G.induce (C i).supp
  let S₂ : Finset (Fin M) := Finset.univ.filter fun i ↦ ¬ pathGraph 3 ⊴ G.induce (C i).supp
  have hsum : S₁.card + S₂.card = 2 * n - 1 := by
    have hcard := Finset.card_filter_add_card_filter_not
      (fun i : Fin M ↦ pathGraph 3 ⊴ G.induce (C i).supp) (s := Finset.univ)
    simpa [S₁, S₂, hM] using hcard
  by_cases hS₁ : n ≤ S₁.card
  · have heq : Fintype.card S₁ = S₁.card := Fintype.card_coe S₁
    let f : Fin n ↪ Fin M :=
      (Fin.castLEEmb hS₁).trans
        ((Fintype.equivFinOfCardEq heq).symm.toEmbedding.trans (Function.Embedding.subtype _))
    have hf_mem : ∀ k : Fin n, f k ∈ S₁ := fun k ↦
      ((Fintype.equivFinOfCardEq heq).symm (Fin.castLEEmb hS₁ k)).2
    exact hP (isIndContained_disjointCopies_of_components (hC_inj.comp f.injective)
      fun k ↦ (Finset.mem_filter.mp (hf_mem k)).2)
  · have hS₂ : n ≤ S₂.card := by omega
    have heq : Fintype.card S₂ = S₂.card := Fintype.card_coe S₂
    let f : Fin n ↪ Fin M :=
      (Fin.castLEEmb hS₂).trans
        ((Fintype.equivFinOfCardEq heq).symm.toEmbedding.trans (Function.Embedding.subtype _))
    have hf_mem : ∀ k : Fin n, f k ∈ S₂ := fun k ↦
      ((Fintype.equivFinOfCardEq heq).symm (Fin.castLEEmb hS₂ k)).2
    exact hK (isIndContained_disjointCopies_of_components (hC_inj.comp f.injective) fun k ↦
      (hor (f k)).resolve_left (Finset.mem_filter.mp (hf_mem k)).2)

private lemma ncard_active_components_localIndep_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {n : ℕ} (hn : 1 ≤ n)
    (hP : G.IsInducedSubgraphFree ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)) :
    {C : G.ConnectedComponent |
      ∃ v : C.supp, 2 ≤ (G.induce (G.neighborSet v.1)).indepNum}.ncard ≤ n - 1 := by
  refine ncard_active_components_le_of_not_injective G
    (fun v ↦ (G.induce (G.neighborSet v)).indepNum) (n - 1) ?_
  rintro ⟨C, hC_inj, hC_ind⟩
  let e : Fin n ≃ Fin (n - 1 + 1) := Fin.castOrderIso (by omega) |>.toEquiv
  refine hP (isIndContained_disjointCopies_of_components (C := fun k ↦ C (e k))
    (hC_inj.comp e.injective) fun k ↦ ?_)
  obtain ⟨v, hv⟩ := hC_ind (e k)
  rw [← indepNum_neighborSet_induce_connectedComponent_supp G (C (e k)) v] at hv
  exact isIndContained_pathGraph_three_of_two_le_localIndep hv

/-! ### 3. Preorder Reductions Between General ($n$) and Connected ($4n$) Families -/

private lemma exists_mem_indContained_of_familyLe_mono {ℋ 𝒮 : FinGraphFamily}
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (hle : FamilyLe ℋ 𝒮) (hmem : packFinGraph F₁ ∈ 𝒮) (hsub : F₁ ⊴ F₂) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F₂).2 := by
  obtain ⟨H, hH, hHF₁⟩ := familyLe_iff.mp hle (packFinGraph F₁) hmem
  exact ⟨H, hH, (isIndContained_packFinGraph_right H.2 F₂).mpr
    (((isIndContained_packFinGraph_right H.2 F₁).mp hHF₁).trans hsub)⟩

private lemma exists_packFinGraph_indContained {𝒮 : FinGraphFamily}
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (hmem : packFinGraph F₁ ∈ 𝒮) (hsub : F₁ ⊴ F₂) :
    ∃ H ∈ 𝒮, H.2 ⊴ (packFinGraph F₂).2 :=
  exists_mem_indContained_of_familyLe_mono (FamilyLe.refl 𝒮) hmem hsub

private lemma familyLe_degTwo_connectedDegTwo (n : ℕ) :
    FamilyLe (degTwoForbiddenFamily n) (connectedDegTwoForbiddenFamily (4 * n)) := by
  have hn4 : n ≤ 4 * n := by omega
  rw [connectedDegTwoForbiddenFamily_def]
  simp only [familyLe_insert_right, familyLe_singleton_right]
  exact ⟨exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (top_fin_mono hn4),
    exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (isIndContained_disjointCopies_pathGraph_three n),
    exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (pendantStarGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (completeBipartiteGraph_mono le_rfl hn4),
    exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (join_mono (IsIndContained.refl _) (boxProd_mono (bot_fin_mono hn4) (IsIndContained.refl _))),
    exists_packFinGraph_indContained (by simp [degTwoForbiddenFamily_def])
      (join_mono (IsIndContained.refl _)
        (boxProd_mono (bot_fin_mono hn4) (IsIndContained.refl _)))⟩

private lemma familyLe_localIndepTwo_connectedLocalIndepTwo (n : ℕ) :
    FamilyLe (localIndepTwoForbiddenFamily n) (connectedLocalIndepTwoForbiddenFamily (4 * n)) := by
  have hn4 : n ≤ 4 * n := by omega
  rw [connectedLocalIndepTwoForbiddenFamily_def]
  simp only [familyLe_insert_right, familyLe_singleton_right]
  exact ⟨exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (pendantCliqueGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (isIndContained_disjointCopies_pathGraph_three n),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (pendantStarGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (completeBipartiteGraph_mono le_rfl hn4),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (join_mono (IsIndContained.refl _) (top_fin_mono hn4)),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      ((boxProd_mono (bot_fin_mono hn4) (IsIndContained.refl _)).trans ⟨Embedding.joinInr⟩),
    exists_packFinGraph_indContained (by simp [localIndepTwoForbiddenFamily_def])
      (boxProd_mono (top_fin_mono hn4) (IsIndContained.refl _))⟩

private lemma familyLe_neighborCompTwo_connectedNeighborCompTwo (n : ℕ) :
    FamilyLe (neighborCompTwoForbiddenFamily n)
      (connectedNeighborCompTwoForbiddenFamily (4 * n)) := by
  have hn4 : n ≤ 4 * n := by omega
  rw [connectedNeighborCompTwoForbiddenFamily_def]
  simp only [familyLe_insert_right, familyLe_singleton_right]
  exact ⟨exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (pendantCliqueGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (isIndContained_disjointCopies_pathGraph_three n),
    exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (pendantStarGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (completeBipartiteGraph_mono le_rfl hn4),
    exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (boxProd_mono (top_fin_mono hn4) (IsIndContained.refl _)),
    exists_packFinGraph_indContained (by simp [neighborCompTwoForbiddenFamily_def])
      (splitApexGraph_mono hn4)⟩

private lemma familyLe_adhesionTwo_connectedAdhesionTwo (n : ℕ) :
    FamilyLe (adhesionTwoForbiddenFamily n) (connectedAdhesionTwoForbiddenFamily (4 * n)) := by
  have hn4 : n ≤ 4 * n := by omega
  rw [connectedAdhesionTwoForbiddenFamily_def]
  simp only [familyLe_insert_right, familyLe_singleton_right]
  exact ⟨exists_packFinGraph_indContained (by simp [adhesionTwoForbiddenFamily_def])
      (pendantCliqueGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [adhesionTwoForbiddenFamily_def])
      (pendantStarGraph_mono hn4),
    exists_packFinGraph_indContained (by simp [adhesionTwoForbiddenFamily_def])
      (isIndContained_disjointCopies_pathGraph_three n)⟩

/-! ### 4. General-Graph Characterizations of Bounded Vertex-Parameter Counts -/

private lemma exists_mem_indContained_disjointCopies_top_three.{u} {ℋ : FinGraphFamily} {c n : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → {v : V | 2 ≤ G.degree v}.ncard ≤ c)
    (hcn : c < 3 * n) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 3)))).2 := by
  classical
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let F := (⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 3))
  let G := uliftGraph.{u} F
  let e : G ≃g F := uliftGraphIso.{u} F
  have hle := hc G ((isFamilyFree_congr e).mpr hfree)
  have heq := ncard_setOf_le_congr (p := fun v ↦ G.degree v) (q := fun w ↦ F.degree w)
    e.toEquiv (fun v ↦ e.degree_eq v) 2
  rw [← heq, ncard_deg_ge_two_disjointCopies_top_three] at hle
  omega

private lemma exists_mem_indContained_disjointCopies_pathGraph_three_of_adhesion.{u}
    {ℋ : FinGraphFamily} {c n : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c)
    (hcn : c < n) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let F := (⊥ : SimpleGraph (Fin n)) □ pathGraph 3
  let G := uliftGraph.{u} F
  let e : G ≃g F := uliftGraphIso.{u} F
  have hle := hc G ((isFamilyFree_congr e).mpr hfree)
  rw [← ncard_setOf_le_congr e.toEquiv e.vertexAdhesion_eq 2,
    ncard_vertexAdhesion_ge_two_disjointCopies_pathGraph_three] at hle
  omega

/-- A finite graph family $\mathcal{H}$ has uniformly bounded count of degree-$\ge 2$ vertices
across all finite $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_n, nP_3, nK_3, K_{1,n}^*, K_{2,n}, K_2 + nK_1, K_1 + nK_2\}$ for some
positive integer `n`. -/
theorem bounded_deg_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → {v : V | 2 ≤ G.degree v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (degTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n₁, _, hle₁⟩ :=
      (bounded_connected_deg_ge_two_iff.{u} ℋ).mp ⟨c, fun {V} _ G _ _ hfree ↦ hc G hfree⟩
    let n := max n₁ (c + 3)
    have hn₁ : n₁ ≤ n := le_max_left _ _
    have hnc : c + 3 ≤ n := le_max_right _ _
    have hadh_bound : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c := by
      intro V _ G hfree
      classical
      exact (Set.ncard_le_ncard (s := {v : V | 2 ≤ G.vertexAdhesion v})
        (t := {v : V | 2 ≤ G.degree v})
        fun v hv ↦ hv.trans (G.vertexAdhesion_le_degree v)).trans (hc G hfree)
    refine ⟨n, by omega, ?_⟩
    rw [degTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedDegTwoForbiddenFamily_def]) (top_fin_mono hn₁),
      exists_mem_indContained_disjointCopies_pathGraph_three_of_adhesion hadh_bound (by omega),
      exists_mem_indContained_disjointCopies_top_three hc (by omega),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedDegTwoForbiddenFamily_def]) (pendantStarGraph_mono hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedDegTwoForbiddenFamily_def]) (completeBipartiteGraph_mono le_rfl hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedDegTwoForbiddenFamily_def])
        (join_mono (IsIndContained.refl _)
          (boxProd_mono (bot_fin_mono hn₁) (IsIndContained.refl _))),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedDegTwoForbiddenFamily_def])
        (join_mono (IsIndContained.refl _)
          (boxProd_mono (bot_fin_mono hn₁) (IsIndContained.refl _)))⟩
  · rintro ⟨n, hn, hle⟩
    obtain ⟨B, hB⟩ := (bounded_connected_deg_ge_two_iff.{u}
      (connectedDegTwoForbiddenFamily (4 * n))).mpr ⟨4 * n, by omega, FamilyLe.refl _⟩
    refine ⟨(2 * n - 2) * B, fun {V} _ G _ hfree ↦ ?_⟩
    classical
    have hfreeD : IsFamilyFree (degTwoForbiddenFamily n) G := hle.isFamilyFree hfree
    have hfreeC : IsFamilyFree (connectedDegTwoForbiddenFamily (4 * n)) G :=
      (familyLe_degTwo_connectedDegTwo n).isFamilyFree hfreeD
    refine ncard_setOf_two_le_le_mul_of_component_ncard G (fun v ↦ G.degree v) (2 * n - 2) B
      (ncard_active_components_deg_le G hn
        (hfreeD.free_of_mem_pack (by simp [degTwoForbiddenFamily_def]))
        (hfreeD.free_of_mem_pack (by simp [degTwoForbiddenFamily_def])))
      fun C ↦ ?_
    have hset : {v : C.supp | 2 ≤ G.degree v.1} =
        {v : C.supp | 2 ≤ (G.induce C.supp).degree v} := by
      ext v; simp [degree_induce_connectedComponent_supp]
    rw [hset]
    exact hB (G.induce C.supp) (connected_induce_connectedComponent_supp C) (hfreeC.induce C.supp)

/-- A finite graph family $\mathcal{H}$ has uniformly bounded count of vertices with local
independence number $\alpha(N(v)) \ge 2$ across all finite $\mathcal{H}$-free graphs if and only
if $\mathcal{H} \le \{K_n^*, nP_3, K_{1,n}^*, K_{2,n}, E_2 + K_n, CK_n\}$ for some positive
integer `n`. -/
theorem bounded_localIndep_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G →
        {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (localIndepTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n₁, _, hle₁⟩ :=
      (bounded_connected_localIndep_ge_two_iff.{u} ℋ).mp ⟨c, fun G _ hfree ↦ hc G hfree⟩
    let n := max n₁ (c + 3)
    have hn₁ : n₁ ≤ n := le_max_left _ _
    have hnc : c + 3 ≤ n := le_max_right _ _
    have hadh_bound : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c :=
      fun {V} _ G hfree ↦
        (Set.ncard_le_ncard (s := {v : V | 2 ≤ G.vertexAdhesion v})
          (t := {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum})
          fun v hv ↦
            hv.trans ((G.vertexAdhesion_le_neighborComponentCount v).trans
              (G.neighborComponentCount_le_indepNum_induce_neighborSet v))).trans (hc G hfree)
    refine ⟨n, by omega, ?_⟩
    rw [localIndepTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedLocalIndepTwoForbiddenFamily_def]) (pendantCliqueGraph_mono hn₁),
      exists_mem_indContained_disjointCopies_pathGraph_three_of_adhesion hadh_bound (by omega),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedLocalIndepTwoForbiddenFamily_def]) (pendantStarGraph_mono hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedLocalIndepTwoForbiddenFamily_def])
        (completeBipartiteGraph_mono le_rfl hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedLocalIndepTwoForbiddenFamily_def])
        (join_mono (IsIndContained.refl _) (top_fin_mono hn₁)),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedLocalIndepTwoForbiddenFamily_def])
        (boxProd_mono (top_fin_mono hn₁) (IsIndContained.refl _))⟩
  · rintro ⟨n, hn, hle⟩
    obtain ⟨B, hB⟩ := (bounded_connected_localIndep_ge_two_iff.{u}
      (connectedLocalIndepTwoForbiddenFamily (4 * n))).mpr ⟨4 * n, by omega, FamilyLe.refl _⟩
    refine ⟨(n - 1) * B, fun {V} _ G hfree ↦ ?_⟩
    classical
    have hfreeL : IsFamilyFree (localIndepTwoForbiddenFamily n) G := hle.isFamilyFree hfree
    have hfreeC : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily (4 * n)) G :=
      (familyLe_localIndepTwo_connectedLocalIndepTwo n).isFamilyFree hfreeL
    refine ncard_setOf_two_le_le_mul_of_component_ncard G
      (fun v ↦ (G.induce (G.neighborSet v)).indepNum) (n - 1) B
      (ncard_active_components_localIndep_le G hn
        (hfreeL.free_of_mem_pack (by simp [localIndepTwoForbiddenFamily_def])))
      fun C ↦ ?_
    have hset : {v : C.supp | 2 ≤ (G.induce (G.neighborSet v.1)).indepNum} =
        {v : C.supp |
          2 ≤ ((G.induce C.supp).induce ((G.induce C.supp).neighborSet v)).indepNum} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        indepNum_neighborSet_induce_connectedComponent_supp]
    rw [hset]
    exact hB (G.induce C.supp) (connected_induce_connectedComponent_supp C) (hfreeC.induce C.supp)

/-- A finite graph family $\mathcal{H}$ has uniformly bounded count of vertices with neighborhood
component count $c(N(v)) \ge 2$ across all finite $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_n^*, nP_3, K_{1,n}^*, K_{2,n}, CK_n, T_n\}$ for some positive integer `n`. -/
theorem bounded_neighborComp_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | 2 ≤ G.neighborComponentCount v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (neighborCompTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n₁, _, hle₁⟩ :=
      (bounded_connected_neighborComp_ge_two_iff.{u} ℋ).mp ⟨c, fun G _ hfree ↦ hc G hfree⟩
    let n := max n₁ (c + 3)
    have hn₁ : n₁ ≤ n := le_max_left _ _
    have hnc : c + 3 ≤ n := le_max_right _ _
    have hadh_bound : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c :=
      fun {V} _ G hfree ↦
        (Set.ncard_le_ncard (s := {v : V | 2 ≤ G.vertexAdhesion v})
          (t := {v : V | 2 ≤ G.neighborComponentCount v})
          fun v hv ↦
            hv.trans (G.vertexAdhesion_le_neighborComponentCount v)).trans (hc G hfree)
    refine ⟨n, by omega, ?_⟩
    rw [neighborCompTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedNeighborCompTwoForbiddenFamily_def]) (pendantCliqueGraph_mono hn₁),
      exists_mem_indContained_disjointCopies_pathGraph_three_of_adhesion hadh_bound (by omega),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedNeighborCompTwoForbiddenFamily_def]) (pendantStarGraph_mono hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedNeighborCompTwoForbiddenFamily_def])
        (completeBipartiteGraph_mono le_rfl hn₁),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedNeighborCompTwoForbiddenFamily_def])
        (boxProd_mono (top_fin_mono hn₁) (IsIndContained.refl _)),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedNeighborCompTwoForbiddenFamily_def]) (splitApexGraph_mono hn₁)⟩
  · rintro ⟨n, hn, hle⟩
    obtain ⟨B, hB⟩ := (bounded_connected_neighborComp_ge_two_iff.{u}
      (connectedNeighborCompTwoForbiddenFamily (4 * n))).mpr ⟨4 * n, by omega, FamilyLe.refl _⟩
    refine ⟨(n - 1) * B, fun {V} _ G hfree ↦ ?_⟩
    classical
    have hfreeN : IsFamilyFree (neighborCompTwoForbiddenFamily n) G := hle.isFamilyFree hfree
    have hfreeC : IsFamilyFree (connectedNeighborCompTwoForbiddenFamily (4 * n)) G :=
      (familyLe_neighborCompTwo_connectedNeighborCompTwo n).isFamilyFree hfreeN
    have hcomp : {C : G.ConnectedComponent |
        ∃ v : C.supp, 2 ≤ G.neighborComponentCount v.1}.ncard ≤ n - 1 := by
      refine (Set.ncard_le_ncard
        (s := {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ G.neighborComponentCount v.1})
        (t := {C : G.ConnectedComponent |
          ∃ v : C.supp, 2 ≤ (G.induce (G.neighborSet v.1)).indepNum})
        fun C ⟨v, hv⟩ ↦
          ⟨v, hv.trans (G.neighborComponentCount_le_indepNum_induce_neighborSet v.1)⟩).trans ?_
      exact ncard_active_components_localIndep_le G hn
        (hfreeN.free_of_mem_pack (by simp [neighborCompTwoForbiddenFamily_def]))
    refine ncard_setOf_two_le_le_mul_of_component_ncard G G.neighborComponentCount (n - 1) B
      hcomp fun C ↦ ?_
    have hset : {v : C.supp | 2 ≤ G.neighborComponentCount v.1} =
        {v : C.supp | 2 ≤ (G.induce C.supp).neighborComponentCount v} := by
      ext v; simp [neighborComponentCount_induce_connectedComponent_supp]
    rw [hset]
    exact hB (G.induce C.supp) (connected_induce_connectedComponent_supp C) (hfreeC.induce C.supp)

/-- A finite graph family $\mathcal{H}$ has uniformly bounded count of vertices with vertex
adhesion $\mathrm{adh}(v) \ge 2$ across all finite $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_n^*, nP_3, K_{1,n}^*\}$ for some positive integer `n`. -/
theorem bounded_vertexAdhesion_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (adhesionTwoForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n₁, _, hle₁⟩ :=
      (bounded_connected_vertexAdhesion_ge_two_iff.{u} ℋ).mp ⟨c, fun G _ hfree ↦ hc G hfree⟩
    let n := max n₁ (c + 3)
    have hn₁ : n₁ ≤ n := le_max_left _ _
    have hnc : c + 3 ≤ n := le_max_right _ _
    refine ⟨n, by omega, ?_⟩
    rw [adhesionTwoForbiddenFamily_def]
    simp only [familyLe_insert_right, familyLe_singleton_right]
    exact ⟨exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedAdhesionTwoForbiddenFamily_def]) (pendantCliqueGraph_mono hn₁),
      exists_mem_indContained_disjointCopies_pathGraph_three_of_adhesion hc (by omega),
      exists_mem_indContained_of_familyLe_mono hle₁
        (by simp [connectedAdhesionTwoForbiddenFamily_def]) (pendantStarGraph_mono hn₁)⟩
  · rintro ⟨n, hn, hle⟩
    obtain ⟨B, hB⟩ := (bounded_connected_vertexAdhesion_ge_two_iff.{u}
      (connectedAdhesionTwoForbiddenFamily (4 * n))).mpr ⟨4 * n, by omega, FamilyLe.refl _⟩
    refine ⟨(n - 1) * B, fun {V} _ G hfree ↦ ?_⟩
    classical
    have hfreeA : IsFamilyFree (adhesionTwoForbiddenFamily n) G := hle.isFamilyFree hfree
    have hfreeC : IsFamilyFree (connectedAdhesionTwoForbiddenFamily (4 * n)) G :=
      (familyLe_adhesionTwo_connectedAdhesionTwo n).isFamilyFree hfreeA
    have hcomp : {C : G.ConnectedComponent |
        ∃ v : C.supp, 2 ≤ G.vertexAdhesion v.1}.ncard ≤ n - 1 := by
      refine (Set.ncard_le_ncard
        (s := {C : G.ConnectedComponent | ∃ v : C.supp, 2 ≤ G.vertexAdhesion v.1})
        (t := {C : G.ConnectedComponent |
          ∃ v : C.supp, 2 ≤ (G.induce (G.neighborSet v.1)).indepNum})
        fun C ⟨v, hv⟩ ↦
          ⟨v, hv.trans ((G.vertexAdhesion_le_neighborComponentCount v.1).trans
            (G.neighborComponentCount_le_indepNum_induce_neighborSet v.1))⟩).trans ?_
      exact ncard_active_components_localIndep_le G hn
        (hfreeA.free_of_mem_pack (by simp [adhesionTwoForbiddenFamily_def]))
    refine ncard_setOf_two_le_le_mul_of_component_ncard G G.vertexAdhesion (n - 1) B
      hcomp fun C ↦ ?_
    have hset : {v : C.supp | 2 ≤ G.vertexAdhesion v.1} =
        {v : C.supp | 2 ≤ (G.induce C.supp).vertexAdhesion v} := by
      ext v; simp [vertexAdhesion_induce_connectedComponent_supp]
    rw [hset]
    exact hB (G.induce C.supp) (connected_induce_connectedComponent_supp C) (hfreeC.induce C.supp)

/-! ### 5. Disconnected vs. Connected Separation Witness -/

private lemma isInducedSubgraphFree_disjointCopies_of_connected_card_gt
    {W U : Type*} [Fintype W] [Fintype U] {F : SimpleGraph W} {H : SimpleGraph U}
    (hF : F.Connected) (hcard : Fintype.card U < Fintype.card W) (m : ℕ) :
    ((⊥ : SimpleGraph (Fin m)) □ H).IsInducedSubgraphFree F := by
  rintro ⟨φ⟩
  obtain ⟨w₀⟩ := hF.nonempty
  have hfst : ∀ w : W, (φ w).1 = (φ w₀).1 := fun w ↦ by
    obtain ⟨p⟩ := hF.preconnected w w₀
    exact walk_fst_eq_of_boxProd_bot (p.map φ.toHom)
  have hinj : Function.Injective (fun w : W ↦ (φ w).2) := fun w₁ w₂ h ↦
    φ.injective (Prod.ext ((hfst w₁).trans (hfst w₂).symm) h)
  have hle := Fintype.card_le_of_injective _ hinj
  omega

/-- Separation between the connected and general vertex-adhesion characterizations: the family
`connectedAdhesionTwoForbiddenFamily 4` (`{K_4^*, K_{1,4}^*, P_4}`) admits a uniform bound on
`{v | 2 ≤ G.vertexAdhesion v}.ncard` across all finite connected graphs, whereas for every `m : ℕ`
the disconnected graph `(⊥ : SimpleGraph (Fin m)) □ pathGraph 3` ($m P_3$) is
`connectedAdhesionTwoForbiddenFamily 4`-free yet has `m` vertices of vertex adhesion `2` (so no
uniform bound holds across general finite `connectedAdhesionTwoForbiddenFamily 4`-free graphs). -/
theorem disconnected_adhesion_two_separation_witness.{u} :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4) G →
        {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c) ∧
      (∀ m : ℕ,
        IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4)
          ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3) ∧
        {v : Fin m × Fin 3 |
          ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion v = 2}.ncard = m ∧
        {v : Fin m × Fin 3 |
          2 ≤ ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion v}.ncard = m) ∧
      ¬ ∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4) G →
          {v : V | 2 ≤ G.vertexAdhesion v}.ncard ≤ c := by
  have hm : ∀ m : ℕ,
      IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4)
        ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3) ∧
      {v : Fin m × Fin 3 |
        ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion v = 2}.ncard = m ∧
      {v : Fin m × Fin 3 |
        2 ≤ ((⊥ : SimpleGraph (Fin m)) □ pathGraph 3).vertexAdhesion v}.ncard = m := by
    intro m
    refine ⟨?_, ncard_vertexAdhesion_eq_two_disjointCopies_pathGraph_three m,
      ncard_vertexAdhesion_ge_two_disjointCopies_pathGraph_three m⟩
    rw [connectedAdhesionTwoForbiddenFamily_def]
    simp only [isFamilyFree_insert, isFamilyFree_singleton, isInducedSubgraphFree_packFinGraph]
    exact ⟨isInducedSubgraphFree_disjointCopies_of_connected_card_gt
        (connected_pendantCliqueGraph (by decide)) (by decide) m,
      isInducedSubgraphFree_disjointCopies_of_connected_card_gt
        (connected_pendantStarGraph 4) (by decide) m,
      isInducedSubgraphFree_disjointCopies_of_connected_card_gt
        (connected_pathGraph.mpr (by decide)) (by decide) m⟩
  refine ⟨(bounded_connected_vertexAdhesion_ge_two_iff.{u}
      (connectedAdhesionTwoForbiddenFamily 4)).mpr ⟨4, by decide, FamilyLe.refl _⟩, hm, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨hfree, _, hcard⟩ := hm (c + 1)
  let G₀ := (⊥ : SimpleGraph (Fin (c + 1))) □ pathGraph 3
  let e := uliftGraphIso.{u} G₀
  have hfree' : IsFamilyFree (connectedAdhesionTwoForbiddenFamily 4) (uliftGraph.{u} G₀) :=
    (isFamilyFree_congr e).mpr hfree
  have hle := hc (uliftGraph.{u} G₀) hfree'
  have hcard' : {v : ULift.{u} (Fin (c + 1) × Fin 3) |
      2 ≤ (uliftGraph.{u} G₀).vertexAdhesion v}.ncard = c + 1 := by
    have himg : {v : ULift.{u} (Fin (c + 1) × Fin 3) |
        2 ≤ (uliftGraph.{u} G₀).vertexAdhesion v} =
        e.symm '' {v : Fin (c + 1) × Fin 3 | 2 ≤ G₀.vertexAdhesion v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩, ?_⟩
      · rwa [e.vertexAdhesion_eq x]
      · rintro ⟨y, hy, rfl⟩
        rwa [e.symm.vertexAdhesion_eq y]
    rw [himg, Set.ncard_image_of_injective _ e.symm.injective, hcard]
  omega

end Papers.arxiv_2305_01909
