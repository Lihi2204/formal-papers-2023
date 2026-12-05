module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, Benjamin Gunby, Bhargav
   Narayanan, Sam Spiro, "Clique Supersaturation", arXiv:2312.08265,
   https://arxiv.org/abs/2312.08265, DOI: https://doi.org/10.1137/24m1642172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08265.Defs
public import Papers.arxiv_2312_08265.Preliminaries
public import Papers.arxiv_2312_08265.Supersaturation

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Clique Supersaturation Lower Bound for `K_{2, t}` (`arXiv:2312.08265`)

This module formalizes the `K_{2, t}` supersaturation lower bound in Section 2 of
Dubroff–Gunby–Narayanan–Spiro, *Clique Supersaturation*
(`Temp_Clique_Supersaturation.tex`, `arXiv:2312.08265`,
SIAM J. Discrete Math. 2025) under standard Lean axioms inside
`namespace Papers.arxiv_2312_08265`:

- `k2t_copyCount_of_sparse_edges` (`\eqref{eq:expandTriangles}`, lines 293–311): for sparse graphs
  with `e(G) ≤ max C (k ^ (1 / 2)) * n ^ (3 / 2)`, counting common neighbors of edges via
  `common_neighbors_lower_bound` and convexity yields
  `Ω(k ^ (t / (r - 2)) * n ^ (3 t / (2 (r - 2))) * e(G) ^ ((r - 2 - t) / (r - 2)))` copies of
  `K_{2, t}`.
- `k2t_clique_supersaturation_lower` (`\label{thm:graphK2t}`, lines 234–236 and 287–321): for
  `t ≥ 2` and `2 < r < 2 + t`, sufficiently large `n`-vertex graphs with `k * n ^ (3 / 2)`
  copies of `K_r` (`k ≥ k₀`) contain `Ω(min (k ^ (t / (r - 2)) * n ^ (3 / 2))
  (k ^ (2 t² / ((2 t - 1)(r - 2) + t)) * n ^ (((3 t - 2)(r - 2) + 2 t) / ((2 t - 1)(r - 2) + t))))`
  copies of `K_{2, t}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics

private lemma rpow_natCast_rpow_inv {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    (x ^ d) ^ ((1 : ℝ) / (d : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

/-! ### 3. Clique Supersaturation Lower Bound for `K_{2, t}` -/

section K2tSupersaturation

private def edgeVerts {V : Type*} [Fintype V] [DecidableEq V] (e : Sym2 V) : Finset V :=
  Finset.univ.filter (· ∈ e)

private lemma edgeVerts_sym2 {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    edgeVerts s(u, v) = {u, v} := by
  ext x; simp [edgeVerts]

private lemma card_edgeVerts_of_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (edgeVerts e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet] at he
      rw [edgeVerts_sym2, Finset.card_pair he.ne]

private lemma injOn_edgeVerts_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.InjOn (edgeVerts (V := V)) (G.edgeFinset : Set (Sym2 V)) := by
  intro e₁ he₁ e₂ he₂ heq
  rw [Finset.mem_coe, mem_edgeFinset] at he₁ he₂
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
          rw [edgeVerts_sym2, edgeVerts_sym2] at heq
          have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ (by simp)
          have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
          have hne₁ : u₁ ≠ v₁ := he₁.ne
          rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
          · exact absurd rfl hne₁
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne₁

private def commonNeighborsEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Finset V :=
  Finset.univ.filter fun w : V ↦ ∀ u ∈ edgeVerts e, G.Adj u w

private lemma sum_edgeCliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    ∑ e ∈ G.edgeFinset, ((G.cliqueFinset r).filter fun T ↦ edgeVerts e ⊆ T).card =
      cliqueCount G r * r.choose 2 := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have hterm : ∀ T ∈ G.cliqueFinset r,
      ∑ e ∈ G.edgeFinset, (if edgeVerts e ⊆ T then 1 else 0) = r.choose 2 := by
    intro T hT
    rw [← Finset.card_filter]
    have hTN := G.mem_cliqueFinset_iff.mp hT
    let ℱ := G.edgeFinset.filter fun e ↦ edgeVerts e ⊆ T
    have himg : ℱ.image (edgeVerts (V := V)) = T.powersetCard 2 := by
      ext P; simp only [ℱ, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨e, ⟨heE, heT⟩, rfl⟩; exact ⟨heT, card_edgeVerts_of_mem_edgeFinset G heE⟩
      · rintro ⟨hPT, hP2⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP2
        have hadj : G.Adj u v := hTN.1 (hPT (by simp)) (hPT (by simp)) huv
        refine ⟨s(u, v), ⟨mem_edgeFinset.mpr hadj, ?_⟩, edgeVerts_sym2 u v⟩
        rw [edgeVerts_sym2]; exact hPT
    have hinj : Set.InjOn (edgeVerts (V := V)) (ℱ : Set (Sym2 V)) :=
      (injOn_edgeVerts_edgeFinset G).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc ℱ.card = (ℱ.image (edgeVerts (V := V))).card := (Finset.card_image_of_injOn hinj).symm
      _ = (T.powersetCard 2).card := by rw [himg]
      _ = T.card.choose 2 := Finset.card_powersetCard 2 T
      _ = r.choose 2 := by rw [hTN.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, cliqueCount_eq_card_cliqueFinset]

private def bipSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : G.Subgraph where
  verts := (A ∪ B : Finset V)
  Adj u v := (u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert h := by
    rw [Finset.mem_coe, Finset.mem_union]
    rcases h.1 with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact Or.inl hu
    · exact Or.inr hu
  symm := ⟨fun _ _ h ↦
    ⟨h.1.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩), h.2.symm⟩⟩

private lemma bipSubgraph_iso_kst {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {s t : ℕ} {A B : Finset V}
    (hA : A.card = s) (hB : B.card = t) (hdisj : Disjoint A B)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g (bipSubgraph G A B).coe) := by
  classical
  let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let f : Fin s ⊕ Fin t → (bipSubgraph G A B).verts :=
    Sum.elim
      (fun i ↦ ⟨(eA i).1, Finset.mem_coe.mpr (Finset.mem_union_left _ (eA i).2)⟩)
      (fun j ↦ ⟨(eB j).1, Finset.mem_coe.mpr (Finset.mem_union_right _ (eB j).2)⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl (eA.injective (Subtype.ext
        (congrArg (Subtype.val : (bipSubgraph G A B).verts → V) hxy)))
    · exact absurd (congrArg Subtype.val hxy ▸ (eB j').2)
        (Finset.disjoint_left.mp hdisj (eA i).2)
    · exact absurd (congrArg Subtype.val hxy ▸ (eB j).2)
        (Finset.disjoint_left.mp hdisj (eA i').2)
    · exact congrArg Sum.inr (eB.injective (Subtype.ext
        (congrArg (Subtype.val : (bipSubgraph G A B).verts → V) hxy)))
  let instFinVerts : Fintype (bipSubgraph G A B).verts := Finset.fintypeCoeSort (A ∪ B)
  have hcard_eq : Fintype.card (Fin s ⊕ Fin t) =
      @Fintype.card (bipSubgraph G A B).verts instFinVerts := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    change s + t = @Fintype.card (A ∪ B : Finset V) (Finset.fintypeCoeSort (A ∪ B))
    rw [Fintype.card_coe (A ∪ B), Finset.card_union_of_disjoint hdisj, hA, hB]
  let eqv : Fin s ⊕ Fin t ≃ (bipSubgraph G A B).verts :=
    Equiv.ofBijective f
      ((@Fintype.bijective_iff_injective_and_card _ _ _ instFinVerts f).mpr ⟨hinj, hcard_eq⟩)
  refine ⟨⟨eqv, ?_⟩⟩
  intro x y
  rcases x with i | j <;> rcases y with i' | j'
  · simp only [eqv, Equiv.ofBijective_apply, f, Sum.elim_inl, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self,
      iff_false]
    rintro ⟨⟨_, hi'⟩ | ⟨hi, _⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj (eA i').2 hi'
    · exact Finset.disjoint_left.mp hdisj (eA i).2 hi
  · simp only [eqv, Equiv.ofBijective_apply, f, Sum.elim_inl, Sum.elim_inr, Subgraph.coe_adj,
      completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl,
      Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
    exact ⟨Or.inl ⟨(eA i).2, (eB j').2⟩, hadj _ (eA i).2 _ (eB j').2⟩
  · simp only [eqv, Equiv.ofBijective_apply, f, Sum.elim_inl, Sum.elim_inr, Subgraph.coe_adj,
      completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true, Sum.isRight_inl, and_self,
      Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
    exact ⟨Or.inr ⟨(eB j).2, (eA i').2⟩, (hadj _ (eA i').2 _ (eB j).2).symm⟩
  · simp only [eqv, Equiv.ofBijective_apply, f, Sum.elim_inr, completeBipartiteGraph_adj,
      Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, false_and, and_false, or_self,
      iff_false]
    rintro ⟨⟨hj, _⟩ | ⟨_, hj'⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj hj (eB j).2
    · exact Finset.disjoint_left.mp hdisj hj' (eB j').2

private lemma bipSubgraph_eq_imp_pair_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    {A B A' B' : Finset V}
    (hA : A.card = 2) (hB : B.card = t) (hdisj : Disjoint A B)
    (hA' : A'.card = 2) (hB' : B'.card = t) (hadj' : ∀ u ∈ A', ∀ v ∈ B', G.Adj u v)
    (heq : bipSubgraph G A' B' = bipSubgraph G A B) :
    (A', B') ∈ ({(A, B), (B, A)} : Finset (Finset V × Finset V)) := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
  have hverts : (A' ∪ B' : Finset V) = A ∪ B := Finset.coe_inj.mp (congrArg Subgraph.verts heq)
  have hadj_in_AB : ∀ u ∈ A', ∀ v ∈ B', u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
    intro u hu v hv; have h1 : (bipSubgraph G A' B').Adj u v := ⟨Or.inl ⟨hu, hv⟩, hadj' u hu v hv⟩
    rw [heq] at h1; exact h1.1
  have hside : ∀ {X Y : Finset V}, Disjoint X Y → X.card = 2 → Y.card = t →
      (∀ u ∈ A', ∀ v ∈ B', u ∈ X ∧ v ∈ Y ∨ u ∈ Y ∧ v ∈ X) → a₀ ∈ X → A' = X ∧ B' = Y := by
    intro X Y hXY hX hY hor ha₀X
    have hB'Y : B' = Y := Finset.eq_of_subset_of_card_le (fun v hv ↦
      (hor a₀ ha₀ v hv).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (Finset.disjoint_left.mp hXY ha₀X)))
      (by omega)
    have hb₀Y : b₀ ∈ Y := hB'Y ▸ hb₀
    have hA'X : A' = X := Finset.eq_of_subset_of_card_le (fun u hu ↦
      (hor u hu b₀ hb₀).elim (fun h ↦ h.1) (fun h ↦ absurd hb₀Y (Finset.disjoint_left.mp hXY h.2)))
      (by omega)
    exact ⟨hA'X, hB'Y⟩
  rcases Finset.mem_union.mp (hverts ▸ Finset.mem_union_left _ ha₀) with ha₀A | ha₀B
  · obtain ⟨rfl, rfl⟩ := hside hdisj hA hB hadj_in_AB ha₀A; simp
  · have hts : t ≤ 2 := by
      have hsub : B' ⊆ A := fun v hv ↦ (hadj_in_AB a₀ ha₀ v hv).elim
        (fun h ↦ absurd ha₀B (Finset.disjoint_left.mp hdisj h.1)) (fun h ↦ h.2)
      have := Finset.card_le_card hsub; omega
    obtain ⟨rfl, rfl⟩ := hside hdisj.symm (by omega) (by omega)
      (fun u hu v hv ↦ (hadj_in_AB u hu v hv).symm) ha₀B
    simp

private lemma sum_choose_commonNeighborsEdge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ e ∈ G.edgeFinset, ((commonNeighborsEdge G e).card).choose t ≤
      2 * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := by
  classical
  let pairs := G.edgeFinset.sigma fun e ↦ (commonNeighborsEdge G e).powersetCard t
  let S_ord := Finset.univ.filter fun P : Finset V × Finset V ↦
    P.1.card = 2 ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧ ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v
  let toPair : (Σ _e : Sym2 V, Finset V) → Finset V × Finset V := fun p ↦ (edgeVerts p.1, p.2)
  have hsub_ord : pairs.image toPair ⊆ S_ord := by
    intro P hP
    obtain ⟨⟨e, B⟩, hp, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨heE, hBpow⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hBpow
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, card_edgeVerts_of_mem_edgeFinset G heE, hBcard, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun w hwe hwB ↦
        G.loopless.irrefl w ((Finset.mem_filter.mp (hBsub hwB)).2 w hwe)
    · exact fun u hu v hv ↦ (Finset.mem_filter.mp (hBsub hv)).2 u hu
  have hinj_pair : Set.InjOn toPair (pairs : Set (Σ _e : Sym2 V, Finset V)) := by
    rintro ⟨e₁, B₁⟩ hp₁ ⟨e₂, B₂⟩ hp₂ heq
    have he_eq : e₁ = e₂ := injOn_edgeVerts_edgeFinset G
      (Finset.mem_sigma.mp hp₁).1 (Finset.mem_sigma.mp hp₂).1 (congrArg Prod.fst heq)
    have hB_eq : B₁ = B₂ := congrArg Prod.snd heq
    subst he_eq; subst hB_eq; rfl
  let π : Finset V × Finset V → G.Subgraph := fun P ↦ bipSubgraph G P.1 P.2
  have hfib :
      ∀ H ∈ S_ord.image π, (S_ord.filter fun P : Finset V × Finset V ↦ π P = H).card ≤ 2 := by
    intro H hH
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hH
    have hP₀_spec := (Finset.mem_filter.mp hP₀).2
    have hsub : (S_ord.filter fun P : Finset V × Finset V ↦ π P = π P₀) ⊆
        ({(P₀.1, P₀.2), (P₀.2, P₀.1)} : Finset _) := by
      intro P hP
      obtain ⟨hPS, hPeq⟩ := Finset.mem_filter.mp hP
      have hP_spec := (Finset.mem_filter.mp hPS).2
      exact bipSubgraph_eq_imp_pair_mem ht hP₀_spec.1 hP₀_spec.2.1 hP₀_spec.2.2.1
        hP_spec.1 hP_spec.2.1 hP_spec.2.2.2 hPeq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have himg_le :
      (S_ord.image π).card ≤ G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := by
    have hsub : S_ord.image π ⊆ Finset.univ.filter
        fun G' : G.Subgraph ↦ Nonempty (completeBipartiteGraph (Fin 2) (Fin t) ≃g G'.coe) := by
      intro H hH
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hH
      have hP_spec := (Finset.mem_filter.mp hP).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        bipSubgraph_iso_kst G hP_spec.1 hP_spec.2.1 hP_spec.2.2.1 hP_spec.2.2.2⟩
    refine (Finset.card_le_card hsub).trans ?_
    unfold copyCount
    convert le_rfl
  calc ∑ e ∈ G.edgeFinset, ((commonNeighborsEdge G e).card).choose t
      = pairs.card := by
          rw [Finset.card_sigma]
          exact Finset.sum_congr rfl fun e _ ↦ (Finset.card_powersetCard t _).symm
    _ = (pairs.image toPair).card := (Finset.card_image_of_injOn hinj_pair).symm
    _ ≤ S_ord.card := Finset.card_le_card hsub_ord
    _ ≤ 2 * (S_ord.image π).card := Finset.card_le_mul_card_image S_ord 2 hfib
    _ ≤ 2 * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := Nat.mul_le_mul_left 2 himg_le

private lemma rpow_div_sub_one_le_choose {d m t r : ℕ} (ht : 1 ≤ t) (hr : 2 < r)
    (hdm : (d : ℝ) ^ ((1 : ℝ) / ((r - 2 : ℕ) : ℝ)) ≤ (m : ℝ)) :
    (d : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) / (t : ℝ) ^ t - 1 ≤ (m.choose t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 2)
  have hd_pow : (d : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ t := by
    calc (d : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ))
        = ((d : ℝ) ^ ((1 : ℝ) / ((r - 2 : ℕ) : ℝ))) ^ (t : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg d)]; congr 1; ring
      _ ≤ (m : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow (by positivity) hdm (Nat.cast_nonneg t)
      _ = (m : ℝ) ^ t := Real.rpow_natCast _ _
  by_cases hmt : m < t
  · have hm_le_t : (m : ℝ) ^ t ≤ (t : ℝ) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmt.le) t
    have hdiv_le1 : (d : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) / (t : ℝ) ^ t ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hd_pow.trans hm_le_t
    linarith [show (0 : ℝ) ≤ (m.choose t : ℝ) from Nat.cast_nonneg _]
  · push Not at hmt
    have hnat : m ^ t ≤ t ^ t * m.choose t := by
      have hprod : m ^ t * t.factorial ≤ m.descFactorial t * t ^ t := by
        rw [Nat.descFactorial_eq_prod_range]
        have hfac_prod : ∀ k : ℕ, k.factorial = ∏ j ∈ Finset.range k, (k - j) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
              rw [Nat.factorial_succ, Finset.prod_range_succ']
              simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; rw [mul_comm, ih]
        have hm_pow : m ^ t = ∏ _j ∈ Finset.range t, m := by
          rw [Finset.prod_const, Finset.card_range]
        have ht_pow : t ^ t = ∏ _j ∈ Finset.range t, t := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hfac_prod t, hm_pow, ht_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j hj ↦ ?_
        have hjlt : j < t := Finset.mem_range.mp hj
        have hsub1 : m - j + j = m := Nat.sub_add_cancel (by omega)
        have hsub2 : t - j + j = t := Nat.sub_add_cancel (by omega)
        nlinarith
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
      exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.factorial_pos t)
    have hcast : (m : ℝ) ^ t ≤ (t : ℝ) ^ t * (m.choose t : ℝ) := by exact_mod_cast hnat
    have hdiv_le : (d : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) / (t : ℝ) ^ t ≤ (m.choose t : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- **Sparse-edge `K_{2, t}` lower bound** (`\eqref{eq:expandTriangles}`): if `G` has
`k * n ^ (3 / 2)` copies of `K_r` and at most `max C (k ^ (1 / 2)) * n ^ (3 / 2)` edges, then
`G` contains `Ω(k ^ (t / (r - 2)) * n ^ (3 t / (2 (r - 2))) * e(G) ^ ((r - 2 - t) / (r - 2)))`
unlabelled copies of `K_{2, t}`. -/
theorem k2t_copyCount_of_sparse_edges {t r n : ℕ} (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t)
    {C : ℝ} (hC : 0 < C) (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {k : ℝ} (hk_large : max (C ^ 2) ((2 * (t : ℝ) ^ t) ^ 2) ≤ k)
    (hclq : (cliqueCount G r : ℝ) = k * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hedge_le : (G.edgeSet.ncard : ℝ) ≤ max C (k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    0 < G.edgeSet.ncard ∧
      ((r.choose 2 : ℝ) ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) / (4 * (t : ℝ) ^ t)) *
          k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) *
          (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
          (G.edgeSet.ncard : ℝ) ^ ((((r - 2 : ℕ) : ℝ) - (t : ℝ)) / ((r - 2 : ℕ) : ℝ)) ≤
        (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hedge_le ⊢
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hrch_pos : (0 : ℝ) < (r.choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ r))
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk_large
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hE_pos : 0 < G.edgeFinset.card := by
    by_contra hE0
    have hE_empty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    have hG_bot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; intro hadj
      have : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
      rw [hE_empty] at this; exact Finset.notMem_empty _ this
    rw [hG_bot, cliqueCount_bot (by omega : 2 ≤ r), Nat.cast_zero] at hclq
    linarith [show (0 : ℝ) < k * (n : ℝ) ^ ((3 : ℝ) / 2) by positivity]
  refine ⟨hE_pos, ?_⟩
  have hER_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE_pos
  have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 2)
  let p : ℝ := (t : ℝ) / ((r - 2 : ℕ) : ℝ)
  have hp_ge1 : 1 ≤ p := (one_le_div hr2_pos).mpr (by exact_mod_cast (by omega : r - 2 ≤ t))
  let degE (e : Sym2 (Fin n)) : ℕ := ((G.cliqueFinset r).filter fun T ↦ edgeVerts e ⊆ T).card
  have hterm_le : ∀ e ∈ G.edgeFinset,
      (degE e : ℝ) ^ p / (t : ℝ) ^ t - 1 ≤ (((commonNeighborsEdge G e).card).choose t : ℝ) := by
    intro e he
    have hcn := common_neighbors_lower_bound G (edgeVerts e)
      (by rw [card_edgeVerts_of_mem_edgeFinset G he]; omega) le_rfl
    rw [card_edgeVerts_of_mem_edgeFinset G he] at hcn
    change (degE e : ℝ) ^ _ ≤ (commonNeighborsEdge G e).card at hcn
    exact rpow_div_sub_one_le_choose (by omega) hr hcn
  have hsum_deg :
      ∑ e ∈ G.edgeFinset, (degE e : ℝ) = (r.choose 2 : ℝ) * k * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hnat : (∑ e ∈ G.edgeFinset, (degE e : ℝ)) =
        ((cliqueCount G r * r.choose 2 : ℕ) : ℝ) := by exact_mod_cast sum_edgeCliqueDeg G r
    rw [hnat, Nat.cast_mul, hclq]; ring
  have hjensen :
      (G.edgeFinset.card : ℝ) *
          (((r.choose 2 : ℝ) * k * (n : ℝ) ^ ((3 : ℝ) / 2)) / (G.edgeFinset.card : ℝ)) ^ p ≤
        ∑ e ∈ G.edgeFinset, (degE e : ℝ) ^ p := by
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow G.edgeFinset
      (fun _ ↦ (G.edgeFinset.card : ℝ)⁻¹) (fun e ↦ (degE e : ℝ))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hER_pos.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _) hp_ge1
    simp_rw [← Finset.mul_sum, inv_mul_eq_div] at hmean
    rw [hsum_deg] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean hER_pos.le
    rwa [mul_div_cancel₀ _ hER_pos.ne'] at hmul
  let ℓ : ℝ := ((r.choose 2 : ℝ) * k * (n : ℝ) ^ ((3 : ℝ) / 2)) / (G.edgeFinset.card : ℝ)
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓ_ge : 2 * (t : ℝ) ^ t ≤ ℓ := by
    have hC_le_sqrt : C ≤ k ^ ((1 : ℝ) / 2) :=
      (rpow_natCast_rpow_inv hC.le (by norm_num : 0 < 2)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hk_large) (by positivity))
    have ht_le_sqrt : 2 * (t : ℝ) ^ t ≤ k ^ ((1 : ℝ) / 2) :=
      (rpow_natCast_rpow_inv (by positivity) (by norm_num : 0 < 2)).symm.trans_le
        (Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hk_large) (by positivity))
    have hE_le' : (G.edgeFinset.card : ℝ) ≤ k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rwa [max_eq_right hC_le_sqrt] at hedge_le
    have hch_ge1 : (1 : ℝ) ≤ (r.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ r)
    have hk_split : k = k ^ ((1 : ℝ) / 2) * k ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hnum_ge : (k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (t : ℝ) ^ t) ≤
        (r.choose 2 : ℝ) * k * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (t : ℝ) ^ t)
          ≤ (k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) * k ^ ((1 : ℝ) / 2) := by gcongr
        _ = 1 * (k ^ ((1 : ℝ) / 2) * k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by ring
        _ ≤ (r.choose 2 : ℝ) * k * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hk_split]; gcongr
    have hE_mul := (mul_le_mul_of_nonneg_right hE_le' (by positivity)).trans hnum_ge
    dsimp only [ℓ]; rw [le_div_iff₀ hER_pos]; linarith
  have hℓp_sub : ℓ ^ p / (2 * (t : ℝ) ^ t) ≤ ℓ ^ p / (t : ℝ) ^ t - 1 := by
    have hℓ_ge2 : 2 ≤ ℓ := by
      have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ t))
      linarith
    have hℓp_ge : ℓ ≤ ℓ ^ p := (Real.rpow_one ℓ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_ge1)
    rw [le_sub_iff_add_le, div_add_one (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (t : ℝ) ^ t by positivity]
  have hcopy_ge_Eℓ :
      (G.edgeFinset.card : ℝ) * (ℓ ^ p / (2 * (t : ℝ) ^ t)) ≤
        2 * (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
    have hcast :
        ((∑ e ∈ G.edgeFinset, ((commonNeighborsEdge G e).card).choose t : ℕ) : ℝ) ≤
          ((2 * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_choose_commonNeighborsEdge_le G ht)
    push_cast at hcast
    calc (G.edgeFinset.card : ℝ) * (ℓ ^ p / (2 * (t : ℝ) ^ t))
        ≤ (G.edgeFinset.card : ℝ) * (ℓ ^ p / (t : ℝ) ^ t - 1) :=
            mul_le_mul_of_nonneg_left hℓp_sub hER_pos.le
      _ = ((G.edgeFinset.card : ℝ) * ℓ ^ p) / (t : ℝ) ^ t - (G.edgeFinset.card : ℝ) := by ring
      _ ≤ (∑ e ∈ G.edgeFinset, (degE e : ℝ) ^ p) / (t : ℝ) ^ t - (G.edgeFinset.card : ℝ) := by
            gcongr
      _ = ∑ e ∈ G.edgeFinset, ((degE e : ℝ) ^ p / (t : ℝ) ^ t - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) :=
            (Finset.sum_le_sum hterm_le).trans hcast
  have hexp_n : ((3 : ℝ) / 2) * p = (3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ)) := by
    dsimp only [p]; ring
  have hexp_E : 1 - p = (((r - 2 : ℕ) : ℝ) - (t : ℝ)) / ((r - 2 : ℕ) : ℝ) := by
    dsimp only [p]; have hr2_ne : ((r - 2 : ℕ) : ℝ) ≠ 0 := hr2_pos.ne'; field_simp
  have hE1 : (G.edgeFinset.card : ℝ) * (G.edgeFinset.card : ℝ) ^ (-p) =
      (G.edgeFinset.card : ℝ) ^ (1 - p) := by
    rw [mul_comm, ← Real.rpow_add_one hER_pos.ne', add_comm, ← sub_eq_add_neg]
  have hℓp_expand :
      (G.edgeFinset.card : ℝ) * ℓ ^ p =
        (r.choose 2 : ℝ) ^ p * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
          (G.edgeFinset.card : ℝ) ^ ((((r - 2 : ℕ) : ℝ) - (t : ℝ)) / ((r - 2 : ℕ) : ℝ)) := by
    dsimp only [ℓ]
    rw [Real.div_rpow (by positivity) hER_pos.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hER_pos.le,
      ← Real.rpow_mul hn_pos.le, hexp_n]
    calc (G.edgeFinset.card : ℝ) *
            ((r.choose 2 : ℝ) ^ p * k ^ p *
              (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
              (G.edgeFinset.card : ℝ) ^ (-p))
        = (r.choose 2 : ℝ) ^ p * k ^ p *
            (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
            ((G.edgeFinset.card : ℝ) * (G.edgeFinset.card : ℝ) ^ (-p)) := by ring
      _ = (r.choose 2 : ℝ) ^ p * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
            (G.edgeFinset.card : ℝ) ^ ((((r - 2 : ℕ) : ℝ) - (t : ℝ)) / ((r - 2 : ℕ) : ℝ)) := by
          rw [hE1, hexp_E]
  calc ((r.choose 2 : ℝ) ^ p / (4 * (t : ℝ) ^ t)) * k ^ p *
          (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * ((r - 2 : ℕ) : ℝ))) *
          (G.edgeFinset.card : ℝ) ^ ((((r - 2 : ℕ) : ℝ) - (t : ℝ)) / ((r - 2 : ℕ) : ℝ))
      = ((G.edgeFinset.card : ℝ) * ℓ ^ p) / (4 * (t : ℝ) ^ t) := by rw [hℓp_expand]; ring
    _ = ((G.edgeFinset.card : ℝ) * (ℓ ^ p / (2 * (t : ℝ) ^ t))) / 2 := by ring
    _ ≤ (2 * (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) / 2 := by gcongr
    _ = (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by ring

private lemma erdos_simonovits_k2t_bound (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          C * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ) →
          c * (G.edgeFinset.card : ℝ) ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ)) ≤
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
  obtain ⟨C, hC, c, hc, hsup⟩ := erdos_simonovits_kst_supersat 2 t (by omega) ht
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [hsup, Filter.eventually_ge_atTop 1] with n hn hn1 G _ hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let k_e : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hedge : (G.edgeSet.ncard : ℝ) = k_e * (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
      show (2 : ℝ) - 1 / (2 : ℝ) = (3 : ℝ) / 2 by norm_num]
    dsimp only [k_e]; exact (div_mul_cancel₀ _ (by positivity)).symm
  have hbound := hn G k_e ((le_div_iff₀ (by positivity)).mpr hE) hedge
  have hpow_eq : k_e ^ (2 * t) * (n : ℝ) ^ (2 : ℕ) =
      (G.edgeFinset.card : ℝ) ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ)) := by
    dsimp only [k_e]
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) (2 * t),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]
    congr 2; push_cast; ring
  exact (show c * (G.edgeFinset.card : ℝ) ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ)) =
    c * k_e ^ (2 * t) * (n : ℝ) ^ (2 : ℕ) by rw [mul_assoc c, ← hpow_eq, ← mul_assoc]).trans_le
      hbound

private lemma cast_sub_mul_add {c d e m a : ℕ} (hd : d ≤ c * m) :
    (((c * m - d) * a + e : ℕ) : ℝ) = ((c : ℝ) * (m : ℝ) - (d : ℝ)) * (a : ℝ) + (e : ℝ) := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_mul]

/-- **Clique supersaturation lower bound for `K_{2, t}`** (`\label{thm:graphK2t}`, lower bound):
for all integers `t ≥ 2` and `2 < r < 2 + t`, there exist `k₀ > 0` and `c > 0` such that every
sufficiently large `n`-vertex graph `G` with `k * n ^ (3 / 2)` copies of `K_r` (`k ≥ k₀`)
contains at least
`c * min (k ^ (t / (r - 2)) * n ^ (3 / 2)) (k ^ (2 t² / ((2 t - 1)(r - 2) + t)) *
n ^ (((3 t - 2)(r - 2) + 2 t) / ((2 t - 1)(r - 2) + t)))` unlabelled copies of `K_{2, t}`. -/
theorem k2t_clique_supersaturation_lower {t r : ℕ} (ht : 2 ≤ t) (hr : 2 < r) (hr2 : r < 2 + t) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (G : SimpleGraph (Fin n)) (k : ℝ),
          k₀ ≤ k →
          (cliqueCount G r : ℝ) = k * (n : ℝ) ^ ((3 : ℝ) / 2) →
          c * min
              (k ^ ((t : ℝ) / ((r - 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2))
              (k ^ ((2 * (t : ℝ) ^ 2) / (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)) *
                (n : ℝ) ^ ((((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ) /
                  (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ))) ≤
            (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
  obtain ⟨C, hC, c_es, hc_es, h_es⟩ := erdos_simonovits_k2t_bound t ht
  let a : ℝ := ((r - 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega : 0 < r - 2)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let D : ℝ := (((2 * t - 1) * (r - 2) + t : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega : 0 < (2 * t - 1) * (r - 2) + t)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let N_exp : ℝ := (((3 * t - 2) * (r - 2) + 2 * t : ℕ) : ℝ)
  let M_exp : ℝ := (((6 * t - 4) * (r - 2) + 3 * t : ℕ) : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hrch_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ r))
  have hD_eq : D = (2 * (t : ℝ) - 1) * a + (t : ℝ) := by
    simpa [D, a] using cast_sub_mul_add (c := 2) (d := 1) (e := t) (m := t) (a := r - 2) (by omega)
  have hN_eq : N_exp = (3 * (t : ℝ) - 2) * a + 2 * (t : ℝ) := by
    simpa [N_exp, a] using
      cast_sub_mul_add (c := 3) (d := 2) (e := 2 * t) (m := t) (a := r - 2) (by omega)
  have hM_eq : M_exp = (6 * (t : ℝ) - 4) * a + 3 * (t : ℝ) := by
    simpa [M_exp, a] using
      cast_sub_mul_add (c := 6) (d := 4) (e := 3 * t) (m := t) (a := r - 2) (by omega)
  let p : ℝ := (t : ℝ) / a
  let q : ℝ := (2 * (t : ℝ) ^ 2) / D
  have hq_pos : 0 < q := by positivity
  let c_sp : ℝ := (r.choose 2 : ℝ) ^ p / (4 * (t : ℝ) ^ t)
  have hc_sp : 0 < c_sp := by dsimp only [c_sp]; positivity
  let k₀ : ℝ := max (max (C ^ 2) ((2 * (t : ℝ) ^ t) ^ 2)) 1
  let c : ℝ := min c_es (min c_sp (c_sp * C ^ ((a - (t : ℝ)) / a)))
  refine ⟨k₀, by positivity, c, by positivity, ?_⟩
  filter_upwards [h_es, Filter.eventually_ge_atTop 1] with n hn_es hn1 G k hk hclq
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hk_large : max (C ^ 2) ((2 * (t : ℝ) ^ t) ^ 2) ≤ k := (le_max_left _ _).trans hk
  have hk_ge1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : 0 < k := zero_lt_one.trans_le hk_ge1
  let E : ℝ := (G.edgeFinset.card : ℝ)
  have hE_nc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  let term₁ : ℝ := k ^ p * (n : ℝ) ^ ((3 : ℝ) / 2)
  let term₂ : ℝ := k ^ q * (n : ℝ) ^ (N_exp / D)
  change c * min term₁ term₂ ≤ (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)
  have hat_le0 : (a - (t : ℝ)) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Nat.cast_le.mpr (by omega : r - 2 ≤ t))) ha_pos.le
  by_cases hk_thresh : k ≤ C ^ (D / (t : ℝ)) * (n : ℝ) ^ (a / (2 * (t : ℝ)))
  · by_cases hE_thresh : C * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ E
    · have hexp_k : (D / (t : ℝ)) * q = (2 * t : ℕ) := by dsimp only [q]; push_cast; field_simp
      have hexp_n : (a / (2 * (t : ℝ))) * q + N_exp / D = 2 := by
        dsimp only [q]; field_simp; rw [hD_eq, hN_eq]; ring
      have hk_pow : k ^ q ≤ C ^ (2 * t) * (n : ℝ) ^ ((a / (2 * (t : ℝ))) * q) :=
        (Real.rpow_le_rpow hk_pos.le hk_thresh hq_pos.le).trans_eq <| by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
            ← Real.rpow_mul hn_pos.le, hexp_k, Real.rpow_natCast]
      have hCn_pow : (C * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * t) ≤ E ^ (2 * t) :=
        pow_le_pow_left₀ (by positivity) hE_thresh (2 * t)
      have hn_exp2 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ)) =
          (n : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      calc c * min term₁ term₂ ≤ c_es * term₂ :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) hc_es.le
        _ ≤ c_es * (C ^ (2 * t) * (n : ℝ) ^ ((a / (2 * (t : ℝ))) * q) * (n : ℝ) ^ (N_exp / D)) := by
            dsimp only [term₂]; gcongr
        _ = c_es *
              ((C * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ))) := by
            rw [mul_assoc (C ^ (2 * t)), ← Real.rpow_add hn_pos, hexp_n, mul_pow,
              mul_assoc, hn_exp2]
        _ ≤ c_es * (E ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ))) := by gcongr
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
            simpa only [mul_assoc] using hn_es G hE_thresh
    · push Not at hE_thresh
      have hedge_le : E ≤ max C (k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
        hE_thresh.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      obtain ⟨hE_pos, hsp⟩ := by
        simpa only [hE_nc] using
          k2t_copyCount_of_sparse_edges ht hr hr2 hC hn1 G hk_large hclq (by simpa only [hE_nc])
      have hE_rpow :
          (C * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ ((a - (t : ℝ)) / a) ≤ E ^ ((a - (t : ℝ)) / a) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hE_pos) hE_thresh.le hat_le0
      have hn_split : (n : ℝ) ^ ((3 : ℝ) / 2) =
          (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * a)) *
            (n : ℝ) ^ (((3 : ℝ) / 2) * ((a - (t : ℝ)) / a)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; field_simp; ring
      calc c * min term₁ term₂ ≤ (c_sp * C ^ ((a - (t : ℝ)) / a)) * term₁ :=
            mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
              (by positivity) (by positivity)
        _ = c_sp * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * a)) *
              (C * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ ((a - (t : ℝ)) / a) := by
            dsimp only [term₁]
            rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hn_pos.le, hn_split]; ring
        _ ≤ c_sp * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * a)) *
              E ^ ((a - (t : ℝ)) / a) := by gcongr
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := hsp
  · push Not at hk_thresh
    let E₂ : ℝ := k ^ ((t : ℝ) / D) * (n : ℝ) ^ (M_exp / (2 * D))
    have hCE₂ : C * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ E₂ := by
      have hexp_k : (D / (t : ℝ)) * ((t : ℝ) / D) = 1 := by field_simp
      have hexp_n : (a / (2 * (t : ℝ))) * ((t : ℝ) / D) + M_exp / (2 * D) = (3 : ℝ) / 2 := by
        field_simp; rw [hD_eq, hM_eq]; ring
      calc C * (n : ℝ) ^ ((3 : ℝ) / 2)
          = (C ^ (D / (t : ℝ)) * (n : ℝ) ^ (a / (2 * (t : ℝ)))) ^ ((t : ℝ) / D) *
              (n : ℝ) ^ (M_exp / (2 * D)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
              ← Real.rpow_mul hn_pos.le, hexp_k, Real.rpow_one, mul_assoc, ← Real.rpow_add hn_pos,
              hexp_n]
        _ ≤ E₂ := by dsimp only [E₂]; gcongr
    have hE₂k : E₂ ≤ max C (k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (by omega : 1 ≤ r - 2)
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hk_exp : (t : ℝ) / D ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num), hD_eq]; nlinarith
      have hn_exp : M_exp / (2 * D) ≤ (3 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), hD_eq, hM_eq]; nlinarith
      calc E₂ ≤ k ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp)
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 hn_exp) (by positivity) (by positivity)
        _ ≤ max C (k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr; exact le_max_right _ _
    by_cases hE_thresh : E₂ ≤ E
    · have hexp_k : ((t : ℝ) / D) * (2 * t : ℕ) = q := by dsimp only [q]; push_cast; ring
      have hexp_n : (M_exp / (2 * D)) * (2 * t : ℕ) + ((2 : ℝ) - 3 * (t : ℝ)) = N_exp / D := by
        push_cast; field_simp; rw [hD_eq, hN_eq, hM_eq]; ring
      have hE₂_pow : E₂ ^ (2 * t) ≤ E ^ (2 * t) :=
        pow_le_pow_left₀ (by positivity) hE_thresh (2 * t)
      calc c * min term₁ term₂ ≤ c_es * term₂ :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) hc_es.le
        _ = c_es * (E₂ ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ))) := by
            dsimp only [term₂, E₂]
            rw [mul_pow, ← Real.rpow_natCast (k ^ _), ← Real.rpow_natCast ((n : ℝ) ^ _),
              ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hn_pos.le, hexp_k,
              mul_assoc (k ^ q), ← Real.rpow_add hn_pos, hexp_n]
        _ ≤ c_es * (E ^ (2 * t) * (n : ℝ) ^ ((2 : ℝ) - 3 * (t : ℝ))) := by gcongr
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
            simpa only [mul_assoc] using hn_es G (hCE₂.trans hE_thresh)
    · push Not at hE_thresh
      have hedge_le2 : E ≤ max C (k ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
        hE_thresh.le.trans hE₂k
      obtain ⟨hE_pos, hsp⟩ := by
        simpa only [hE_nc] using
          k2t_copyCount_of_sparse_edges ht hr hr2 hC hn1 G hk_large hclq (by simpa only [hE_nc])
      have hE_rpow : E₂ ^ ((a - (t : ℝ)) / a) ≤ E ^ ((a - (t : ℝ)) / a) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hE_pos) hE_thresh.le hat_le0
      have hexp_k : p + ((t : ℝ) / D) * ((a - (t : ℝ)) / a) = q := by
        dsimp only [p, q]; field_simp; rw [hD_eq]; ring
      have hexp_n :
          (3 * (t : ℝ)) / (2 * a) + (M_exp / (2 * D)) * ((a - (t : ℝ)) / a) = N_exp / D := by
        field_simp; rw [hD_eq, hN_eq, hM_eq]; ring
      calc c * min term₁ term₂ ≤ c_sp * term₂ :=
            mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) (min_le_right _ _)
              (by positivity) hc_sp.le
        _ = c_sp * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * a)) * E₂ ^ ((a - (t : ℝ)) / a) := by
            dsimp only [term₂, E₂]
            rw [Real.mul_rpow (by positivity : 0 ≤ k ^ ((t : ℝ) / D))
                  (by positivity : 0 ≤ (n : ℝ) ^ (M_exp / (2 * D))),
              ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hn_pos.le, ← hexp_k, ← hexp_n,
              Real.rpow_add hk_pos, Real.rpow_add hn_pos]
            ring
        _ ≤ c_sp * k ^ p * (n : ℝ) ^ ((3 * (t : ℝ)) / (2 * a)) *
              E ^ ((a - (t : ℝ)) / a) := by gcongr
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := hsp

end K2tSupersaturation

end Papers.arxiv_2312_08265
