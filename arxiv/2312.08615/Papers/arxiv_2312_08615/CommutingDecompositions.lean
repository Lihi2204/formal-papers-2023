module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615v1,
   https://arxiv.org/abs/2312.08615v1, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2023–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Commuting Simple Graphs and Commuting Factor Decompositions

This module formalizes commuting simple graphs and the classical commuting factor decomposition
theorems for complete graphs and balanced complete bipartite graphs presented in Section 1 of
Farzad Maghsoudi, Babak Miraftab, and Sho Suda, *On Matrix Product Factorization of Graphs*,
Journal of Algebraic Combinatorics (2024), `arXiv:2312.08615v1`.

Two simple graphs `G₁` and `G₂` on a common finite vertex type `V` commute
(`Papers.arxiv_2312_08615.CommuteAdj`) when their adjacency matrices commute. All results
in this module, including the cited theorems of Akbari–Herman on complete graphs and
Akbari–Moazami–Mohammadian on balanced complete bipartite graphs, are proved unconditionally in
Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_08615.CommuteAdj`: commutativity of adjacency matrices of two simple graphs
  on a finite vertex type, with definitional and scalar-ring characterizations
  `Papers.arxiv_2312_08615.commuteAdj_def`,
  `Papers.arxiv_2312_08615.commuteAdj_iff_adjMatrix_nat`,
  `Papers.arxiv_2312_08615.commuteAdj_iff_adjMatrix_int`,
  `Papers.arxiv_2312_08615.commuteAdj_iff_adjMatrix_real`, and
  `Papers.arxiv_2312_08615.commuteAdj_iff_ncard`.
- `Papers.arxiv_2312_08615.CommuteAdj.refl`, `Papers.arxiv_2312_08615.CommuteAdj.symm`,
  `Papers.arxiv_2312_08615.commuteAdj_comm`, `Papers.arxiv_2312_08615.CommuteAdj.comap`,
  `Papers.arxiv_2312_08615.commuteAdj_comap_iff`,
  `Papers.arxiv_2312_08615.commuteAdj_toSimpleGraph_iff_of_isOneFactor`: structural properties,
  transport along vertex equivalences, and involution commutation for `1`-factors.
- `Papers.arxiv_2312_08615.commuteAdj_circulantGraph`: any two circulant graphs on a finite
  additive commutative group commute.
- `Papers.arxiv_2312_08615.exists_commuting_one_or_two_regular_decomposition_completeGraph`:
  for every `n ≥ 2`, the complete graph on `Fin n` decomposes into pairwise edge-disjoint
  commuting `1`-factors (perfect matchings) and `2`-factors (`2`-regular spanning subgraphs).
- `Papers.arxiv_2312_08615.exists_commuting_one_factor_decomposition_completeBipartiteGraph_iff`
  and `Papers.arxiv_2312_08615.exists_commuting_one_factor_completeBipartiteGraph_iff_of_pos`:
  for `n ≥ 2` (and more generally `n ≥ 1`), `completeBipartiteGraph (Fin n) (Fin n)` decomposes
  into pairwise edge-disjoint commuting `1`-factors if and only if `n` is a power of `2`.
- `Papers.arxiv_2312_08615.not_exists_commuting_one_factor_completeBipartiteGraph_three`,
  `Papers.arxiv_2312_08615.exists_commuting_one_factor_completeBipartiteGraph_four`,
  `Papers.arxiv_2312_08615.exists_commuting_one_or_two_regular_completeGraph_six`: concrete
  negative, positive, and mixed `1`-factor and `2`-factor benchmarks on `K_{3,3}`, `K_{4,4}`,
  and `K_6`.

## Source correspondence

Corresponds to `Matrix_multiplication.tex`, Section 1, lines
150–159:
- Commuting graphs definition (line 150): `Papers.arxiv_2312_08615.CommuteAdj`.
- Introductory decomposition theorem, first item (lines 153–155, citing Akbari and Herman, 2007):
  `Papers.arxiv_2312_08615.exists_commuting_one_or_two_regular_decomposition_completeGraph`.
- Introductory decomposition theorem, second item (lines 153, 156, citing Akbari, Moazami, and
  Mohammadian, 2009):
  `Papers.arxiv_2312_08615.exists_commuting_one_factor_decomposition_completeBipartiteGraph_iff`.
-/

public section

namespace Papers.arxiv_2312_08615

open SimpleGraph

/-! ### 1. Commuting Simple Graphs -/

section CommuteAdj

variable {V : Type*} [Fintype V]

/-- Two simple graphs `G₁` and `G₂` on a finite vertex type `V` **commute** if their `ℕ`-valued
adjacency matrices commute. -/
def CommuteAdj (G₁ G₂ : SimpleGraph V) : Prop :=
  Commute (@SimpleGraph.adjMatrix ℕ V G₁ (Classical.decRel G₁.Adj) _ _)
    (@SimpleGraph.adjMatrix ℕ V G₂ (Classical.decRel G₂.Adj) _ _)

/-- Definitional expansion of `Papers.arxiv_2312_08615.CommuteAdj`. -/
theorem commuteAdj_def (G₁ G₂ : SimpleGraph V) :
    CommuteAdj G₁ G₂ =
      Commute (@SimpleGraph.adjMatrix ℕ V G₁ (Classical.decRel G₁.Adj) _ _)
        (@SimpleGraph.adjMatrix ℕ V G₂ (Classical.decRel G₂.Adj) _ _) := by
  rfl

/-- Two graphs on a finite vertex type commute if and only if their `ℕ`-valued adjacency matrices
commute with respect to any decidable adjacency instances. -/
@[simp, grind =]
theorem commuteAdj_iff_adjMatrix_nat {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    CommuteAdj G₁ G₂ ↔ Commute (G₁.adjMatrix ℕ) (G₂.adjMatrix ℕ) := by
  have h₁ : Classical.decRel G₁.Adj = ‹DecidableRel G₁.Adj› := Subsingleton.elim _ _
  have h₂ : Classical.decRel G₂.Adj = ‹DecidableRel G₂.Adj› := Subsingleton.elim _ _
  rw [commuteAdj_def, h₁, h₂]

private lemma adjMatrix_mul_adjMatrix_apply (R : Type*) [NonAssocSemiring R]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u w : V) :
    (G₁.adjMatrix R * G₂.adjMatrix R) u w =
      ((Finset.univ.filter fun v : V ↦ G₁.Adj u v ∧ G₂.Adj v w).card : R) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ v : V, G₁.adjMatrix R u v * G₂.adjMatrix R v w =
      if G₁.Adj u v ∧ G₂.Adj v w then (1 : R) else 0 := by
    intro v
    by_cases h₁ : G₁.Adj u v <;> by_cases h₂ : G₂.Adj v w <;> simp [h₁, h₂]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp

private lemma commute_adjMatrix_iff_card_filter (R : Type*) [Semiring R] [CharZero R]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    Commute (G₁.adjMatrix R) (G₂.adjMatrix R) ↔
      ∀ u w : V,
        (Finset.univ.filter fun v : V ↦ G₁.Adj u v ∧ G₂.Adj v w).card =
          (Finset.univ.filter fun v : V ↦ G₂.Adj u v ∧ G₁.Adj v w).card := by
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  refine forall₂_congr fun u w ↦ ?_
  rw [adjMatrix_mul_adjMatrix_apply, adjMatrix_mul_adjMatrix_apply, Nat.cast_inj]

/-- Two graphs on a finite vertex type commute if and only if their adjacency matrices over `ℤ`
commute. -/
theorem commuteAdj_iff_adjMatrix_int {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    CommuteAdj G₁ G₂ ↔ Commute (G₁.adjMatrix ℤ) (G₂.adjMatrix ℤ) := by
  rw [commuteAdj_iff_adjMatrix_nat, commute_adjMatrix_iff_card_filter ℕ,
    commute_adjMatrix_iff_card_filter ℤ]

/-- Two graphs on a finite vertex type commute if and only if their adjacency matrices over `ℝ`
commute. -/
theorem commuteAdj_iff_adjMatrix_real {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    CommuteAdj G₁ G₂ ↔ Commute (G₁.adjMatrix ℝ) (G₂.adjMatrix ℝ) := by
  rw [commuteAdj_iff_adjMatrix_nat, commute_adjMatrix_iff_card_filter ℕ,
    commute_adjMatrix_iff_card_filter ℝ]

/-- Combinatorial characterization of commuting graphs via two-step walk counts: `G₁` and `G₂`
commute if and only if, for every ordered pair of vertices `(u, w)`, as many intermediate vertices
satisfy `G₁.Adj u v ∧ G₂.Adj v w` as satisfy `G₂.Adj u v ∧ G₁.Adj v w`. -/
theorem commuteAdj_iff_ncard {G₁ G₂ : SimpleGraph V} :
    CommuteAdj G₁ G₂ ↔
      ∀ u w : V,
        {v : V | G₁.Adj u v ∧ G₂.Adj v w}.ncard =
          {v : V | G₂.Adj u v ∧ G₁.Adj v w}.ncard := by
  classical
  rw [commuteAdj_iff_adjMatrix_nat, commute_adjMatrix_iff_card_filter ℕ]
  refine forall₂_congr fun u w ↦ ?_
  have hL : {v : V | G₁.Adj u v ∧ G₂.Adj v w}.ncard =
      (Finset.univ.filter fun v : V ↦ G₁.Adj u v ∧ G₂.Adj v w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hR : {v : V | G₂.Adj u v ∧ G₁.Adj v w}.ncard =
      (Finset.univ.filter fun v : V ↦ G₂.Adj u v ∧ G₁.Adj v w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [hL, hR]

/-- Every simple graph on a finite vertex type commutes with itself. -/
@[refl, simp]
theorem CommuteAdj.refl (G : SimpleGraph V) : CommuteAdj G G := by
  rw [commuteAdj_def]

/-- Symmetry of `Papers.arxiv_2312_08615.CommuteAdj`. -/
@[symm]
theorem CommuteAdj.symm {G₁ G₂ : SimpleGraph V} (h : CommuteAdj G₁ G₂) : CommuteAdj G₂ G₁ :=
  Commute.symm h

/-- Commutativity of simple graphs on a finite vertex type is symmetric. -/
@[grind =]
theorem commuteAdj_comm {G₁ G₂ : SimpleGraph V} : CommuteAdj G₁ G₂ ↔ CommuteAdj G₂ G₁ :=
  ⟨CommuteAdj.symm, CommuteAdj.symm⟩

/-- Pulling back two commuting simple graphs along a vertex equivalence preserves commutativity. -/
theorem CommuteAdj.comap {W : Type*} [Fintype W] {G₁ G₂ : SimpleGraph W}
    (h : CommuteAdj G₁ G₂) (e : V ≃ W) :
    CommuteAdj (G₁.comap e) (G₂.comap e) := by
  rw [commuteAdj_iff_ncard] at h ⊢
  intro u w
  have hL : {v : V | (G₁.comap e).Adj u v ∧ (G₂.comap e).Adj v w}.ncard =
      {v' : W | G₁.Adj (e u) v' ∧ G₂.Adj v' (e w)}.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext v'
    constructor
    · rintro ⟨v, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨e.symm v', ⟨by simpa using h₁, by simpa using h₂⟩, e.apply_symm_apply v'⟩
  have hR : {v : V | (G₂.comap e).Adj u v ∧ (G₁.comap e).Adj v w}.ncard =
      {v' : W | G₂.Adj (e u) v' ∧ G₁.Adj v' (e w)}.ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext v'
    constructor
    · rintro ⟨v, ⟨h₂, h₁⟩, rfl⟩
      exact ⟨h₂, h₁⟩
    · rintro ⟨h₂, h₁⟩
      exact ⟨e.symm v', ⟨by simpa using h₂, by simpa using h₁⟩, e.apply_symm_apply v'⟩
  rw [hL, hR]
  exact h (e u) (e w)

/-- Pulling back two simple graphs along a vertex equivalence preserves and reflects
commutativity. -/
@[simp, grind =]
theorem commuteAdj_comap_iff {W : Type*} [Fintype W] {G₁ G₂ : SimpleGraph W} (e : V ≃ W) :
    CommuteAdj (G₁.comap e) (G₂.comap e) ↔ CommuteAdj G₁ G₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap e⟩
  have h' := h.comap e.symm
  have heq₁ : (G₁.comap e).comap e.symm = G₁ := by ext x y; simp
  have heq₂ : (G₂.comap e).comap e.symm = G₂ := by ext x y; simp
  rwa [heq₁, heq₂] at h'

/-- Two `1`-factors on a finite vertex type commute as simple graphs if and only if their
underlying fixed-point-free involutions commute pointwise. -/
theorem commuteAdj_toSimpleGraph_iff_of_isOneFactor {G₁ G₂ : SimpleGraph V} {μ₁ μ₂ : V → V}
    (hμ₁ : G₁.IsOneFactor μ₁) (hμ₂ : G₂.IsOneFactor μ₂) :
    CommuteAdj hμ₁.toSimpleGraph hμ₂.toSimpleGraph ↔ ∀ v : V, μ₁ (μ₂ v) = μ₂ (μ₁ v) := by
  classical
  have hset : ∀ {G' G'' : SimpleGraph V} {f₁ f₂ : V → V}
      (hf₁ : G'.IsOneFactor f₁) (hf₂ : G''.IsOneFactor f₂) (u w : V),
      {v : V | hf₁.toSimpleGraph.Adj u v ∧ hf₂.toSimpleGraph.Adj v w}.ncard =
        if f₂ (f₁ u) = w then 1 else 0 := by
    intro G' G'' f₁ f₂ hf₁ hf₂ u w
    split_ifs with hfw
    · have hsub :
          {v : V | hf₁.toSimpleGraph.Adj u v ∧ hf₂.toSimpleGraph.Adj v w} = {f₁ u} := by
        ext v
        simp only [Set.mem_ofPred_eq, IsOneFactor.toSimpleGraph_adj, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1.symm, fun hv ↦ ⟨hv.symm, hv ▸ hfw⟩⟩
      rw [hsub, Set.ncard_singleton]
    · have hsub :
          {v : V | hf₁.toSimpleGraph.Adj u v ∧ hf₂.toSimpleGraph.Adj v w} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, IsOneFactor.toSimpleGraph_adj, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl
        exact hfw
      rw [hsub, Set.ncard_empty]
  rw [commuteAdj_iff_ncard]
  simp_rw [hset hμ₁ hμ₂, hset hμ₂ hμ₁]
  constructor
  · intro h u
    have hu := h u (μ₂ (μ₁ u))
    simp only [↓reduceIte] at hu
    split_ifs at hu with h'
    exact h'
  · intro h u w
    rw [h u]

end CommuteAdj

section Circulant

/-- Any two circulant graphs on a finite additive commutative group commute. -/
theorem commuteAdj_circulantGraph {A : Type*} [AddCommGroup A] [Fintype A] (s t : Set A) :
    CommuteAdj (circulantGraph s) (circulantGraph t) := by
  rw [commuteAdj_iff_ncard]
  intro u w
  let φ : A ↪ A :=
    { toFun := fun v ↦ u + w - v
      inj' := fun v₁ v₂ hv ↦ by
        have hsub : (u + w - v₁) - (u + w - v₂) = 0 := sub_eq_zero.mpr hv
        have heq : v₂ - v₁ = 0 := by
          calc
            v₂ - v₁ = (u + w - v₁) - (u + w - v₂) := by abel
            _ = 0 := hsub
        exact (sub_eq_zero.mp heq).symm }
  rw [← Set.ncard_image_of_injective _ φ.injective]
  congr 1
  ext v'
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hadj_left : ∀ v : A,
      (circulantGraph t).Adj u (u + w - v) ↔ (circulantGraph t).Adj v w := by
    intro v
    simp only [circulantGraph_adj]
    have hne : u ≠ u + w - v ↔ v ≠ w := by
      rw [ne_comm]
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 : (u + w - v) - u = 0 := sub_eq_zero.mpr h
        have hv : w - v = 0 := by
          calc
            w - v = (u + w - v) - u := by abel
            _ = 0 := h0
        exact (sub_eq_zero.mp hv).symm
      · subst h
        abel
    have hd₁ : u - (u + w - v) = v - w := by abel
    have hd₂ : (u + w - v) - u = w - v := by abel
    rw [← ne_eq, ← ne_eq (a := v), hne, hd₁, hd₂]
  have hadj_right : ∀ v : A,
      (circulantGraph s).Adj (u + w - v) w ↔ (circulantGraph s).Adj u v := by
    intro v
    simp only [circulantGraph_adj]
    have hne : u + w - v ≠ w ↔ u ≠ v := by
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 : (u + w - v) - w = 0 := sub_eq_zero.mpr h
        have hu : u - v = 0 := by
          calc
            u - v = (u + w - v) - w := by abel
            _ = 0 := h0
        exact sub_eq_zero.mp hu
      · subst h
        abel
    have hd₁ : (u + w - v) - w = u - v := by abel
    have hd₂ : w - (u + w - v) = v - u := by abel
    rw [← ne_eq, ← ne_eq (a := u), hne, hd₁, hd₂]
  constructor
  · rintro ⟨v, ⟨hs, ht⟩, rfl⟩
    exact ⟨(hadj_left v).mpr ht, (hadj_right v).mpr hs⟩
  · rintro ⟨ht, hs⟩
    refine ⟨u + w - v', ⟨?_, ?_⟩, ?_⟩
    · have hinv : u + w - (u + w - v') = v' := by abel
      have hs' := (hadj_right (u + w - v')).mp (by simpa [hinv] using hs)
      exact hs'
    · have hinv : u + w - (u + w - v') = v' := by abel
      have ht' := (hadj_left (u + w - v')).mp (by simpa [hinv] using ht)
      exact ht'
    · change u + w - (u + w - v') = v'
      abel

end Circulant

/-! ### 2. Complete Graph Decomposition into Commuting `1`- and `2`-Factors -/

section CompleteGraphDecomposition

private lemma finset_sup_adj {ι V : Type*} (S : Finset ι) (f : ι → SimpleGraph V) (u v : V) :
    (S.sup f).Adj u v ↔ ∃ i ∈ S, (f i).Adj u v := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => simp [ih]

private lemma disjoint_comap_iff {V W : Type*} {G₁ G₂ : SimpleGraph W} (e : V ≃ W) :
    Disjoint (G₁.comap e) (G₂.comap e) ↔ Disjoint G₁ G₂ := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h w₁ w₂ h₁ h₂
    exact h (e.symm w₁) (e.symm w₂) (by simpa using h₁) (by simpa using h₂)
  · intro h v₁ v₂ h₁ h₂
    exact h (e v₁) (e v₂) h₁ h₂

private lemma isKFactor_comap_equiv {V W : Type*} {G H : SimpleGraph W} {k : ℕ} (e : V ≃ W)
    (h : G.IsKFactor H k) : (G.comap e).IsKFactor (H.comap e) k := by
  let iso : G ≃g G.comap e :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro w₁ w₂
        simp }
  have hcongr := h.congr iso
  have hmap : H.map iso.toEquiv.toEmbedding = H.comap e := H.map_symm e
  rwa [hmap] at hcongr

private def zmodPairCirculant (n : ℕ) (a : ZMod n) : SimpleGraph (ZMod n) :=
  circulantGraph ({a, -a} : Set (ZMod n))

private lemma zmodPairCirculant_adj {n : ℕ} {a u v : ZMod n} (ha : a ≠ 0) :
    (zmodPairCirculant n a).Adj u v ↔ u - v = a ∨ u - v = -a := by
  simp only [zmodPairCirculant, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · refine Or.inr ?_
      calc
        u - v = -(v - u) := by abel
        _ = -a := by rw [h]
    · refine Or.inl ?_
      calc
        u - v = -(v - u) := by abel
        _ = -(-a) := by rw [h]
        _ = a := neg_neg a
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rcases h with h | h
    · exact ha (by simpa using h.symm)
    · exact neg_ne_zero.mpr ha (by simpa using h.symm)

private lemma zmodPairCirculant_neighborSet {n : ℕ} {a : ZMod n} (ha : a ≠ 0) (u : ZMod n) :
    (zmodPairCirculant n a).neighborSet u = {u - a, u + a} := by
  ext v
  rw [mem_neighborSet, zmodPairCirculant_adj ha, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · refine Or.inl ?_
      calc
        v = u - (u - v) := by abel
        _ = u - a := by rw [h]
    · refine Or.inr ?_
      calc
        v = u - (u - v) := by abel
        _ = u - (-a) := by rw [h]
        _ = u + a := sub_neg_eq_add u a
  · rintro (rfl | rfl)
    · exact Or.inl (by abel)
    · exact Or.inr (by abel)

private lemma zmodPairCirculant_isKFactor_one_of_eq_neg {n : ℕ} {a : ZMod n}
    (ha : a ≠ 0) (hneg : a = -a) :
    (⊤ : SimpleGraph (ZMod n)).IsKFactor (zmodPairCirculant n a) 1 := by
  rw [isKFactor_top_iff]
  intro u
  rw [zmodPairCirculant_neighborSet ha]
  have heq : u - a = u + a := by
    calc
      u - a = u + (-a) := sub_eq_add_neg u a
      _ = u + a := by rw [← hneg]
  rw [heq, Set.pair_eq_singleton]
  simp

private lemma zmodPairCirculant_isKFactor_two_of_ne_neg {n : ℕ} {a : ZMod n}
    (ha : a ≠ 0) (hneg : a ≠ -a) :
    (⊤ : SimpleGraph (ZMod n)).IsKFactor (zmodPairCirculant n a) 2 := by
  rw [isKFactor_top_iff]
  intro u
  rw [zmodPairCirculant_neighborSet ha]
  have hne : u - a ≠ u + a := by
    intro h
    apply hneg
    have h0 : (u - a) - u = (u + a) - u := congrArg (· - u) h
    have h1 : -a = a := by
      calc
        -a = (u - a) - u := by abel
        _ = (u + a) - u := h0
        _ = a := by abel
    exact h1.symm
  exact Set.encard_pair hne

private lemma zmodPairCirculant_disjoint_of_ne {n : ℕ} {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : zmodPairCirculant n a ≠ zmodPairCirculant n b) :
    Disjoint (zmodPairCirculant n a) (zmodPairCirculant n b) := by
  have hab : a ≠ b := fun h ↦ hne (h ▸ rfl)
  have hab_neg : a ≠ -b := by
    intro h
    apply hne
    have hset : ({a, -a} : Set (ZMod n)) = {b, -b} := by
      rw [h, neg_neg, Set.pair_comm]
    simp only [zmodPairCirculant, hset]
  rw [disjoint_left]
  intro u v hua hub
  rw [zmodPairCirculant_adj ha] at hua
  rw [zmodPairCirculant_adj hb] at hub
  rcases hua with ha' | ha' <;> rcases hub with hb' | hb'
  · exact hab (ha'.symm.trans hb')
  · exact hab_neg (ha'.symm.trans hb')
  · apply hab_neg
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -(u - v) := by rw [ha']
      _ = -b := by rw [hb']
  · apply hab
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -(u - v) := by rw [ha']
      _ = -(-b) := by rw [hb']
      _ = b := neg_neg b

private noncomputable def completeGraphCirculantSet (n : ℕ) [NeZero n] :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact (Finset.univ.erase (0 : ZMod n)).image fun a ↦
    (zmodPairCirculant n a).comap (ZMod.finEquiv n).toEquiv

private lemma completeGraphCirculantSet_spec (n : ℕ) [NeZero n] :
    ((completeGraphCirculantSet n : Set (SimpleGraph (Fin n))).Pairwise Disjoint) ∧
    (completeGraphCirculantSet n).sup id = (⊤ : SimpleGraph (Fin n)) ∧
    (∀ H ∈ completeGraphCirculantSet n,
      (⊤ : SimpleGraph (Fin n)).IsKFactor H 1 ∨
      (⊤ : SimpleGraph (Fin n)).IsKFactor H 2) ∧
    (∀ H₁ ∈ completeGraphCirculantSet n, ∀ H₂ ∈ completeGraphCirculantSet n,
      CommuteAdj H₁ H₂) := by
  classical
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let f : ZMod n → SimpleGraph (Fin n) := fun a ↦ (zmodPairCirculant n a).comap e
  have hS : completeGraphCirculantSet n = (Finset.univ.erase (0 : ZMod n)).image f := by
    simp [completeGraphCirculantSet, e, f]
  rw [hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp hH₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨b, hb, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hne' : zmodPairCirculant n a ≠ zmodPairCirculant n b := fun h ↦ hne (by simp [f, h])
    exact (disjoint_comap_iff e).mpr (zmodPairCirculant_disjoint_of_ne ha0 hb0 hne')
  · refine le_antisymm (Finset.sup_le fun H _ ↦ le_top) fun u v huv ↦ ?_
    rw [finset_sup_adj]
    have heuv : e u ≠ e v := e.injective.ne huv
    have hsub0 : e u - e v ≠ 0 := sub_ne_zero.mpr heuv
    refine ⟨f (e u - e v), Finset.mem_image.mpr ⟨e u - e v, Finset.mem_erase.mpr
      ⟨hsub0, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    change (zmodPairCirculant n (e u - e v)).Adj (e u) (e v)
    rw [zmodPairCirculant_adj hsub0]
    exact Or.inl rfl
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have htop : (⊤ : SimpleGraph (ZMod n)).comap e = (⊤ : SimpleGraph (Fin n)) :=
      comap_top e.injective
    by_cases hneg : a = -a
    · refine Or.inl ?_
      rw [← htop]
      exact isKFactor_comap_equiv e (zmodPairCirculant_isKFactor_one_of_eq_neg ha0 hneg)
    · refine Or.inr ?_
      rw [← htop]
      exact isKFactor_comap_equiv e (zmodPairCirculant_isKFactor_two_of_ne_neg ha0 hneg)
  · intro H₁ hH₁ H₂ hH₂
    rcases Finset.mem_image.mp hH₁ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨b, -, rfl⟩
    exact (commuteAdj_circulantGraph ({a, -a} : Set (ZMod n)) ({b, -b} : Set (ZMod n))).comap e

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` with `n ≥ 2` admits a decomposition into
pairwise edge-disjoint, pairwise commuting spanning subgraphs each of which is either a `1`-factor
(perfect matching) or a `2`-factor (`2`-regular spanning subgraph). -/
theorem exists_commuting_one_or_two_regular_decomposition_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset (SimpleGraph (Fin n)),
      (S : Set (SimpleGraph (Fin n))).Pairwise Disjoint ∧
      S.sup id = (⊤ : SimpleGraph (Fin n)) ∧
      (∀ H ∈ S, (⊤ : SimpleGraph (Fin n)).IsKFactor H 1 ∨
        (⊤ : SimpleGraph (Fin n)).IsKFactor H 2) ∧
      (∀ H₁ ∈ S, ∀ H₂ ∈ S, CommuteAdj H₁ H₂) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨completeGraphCirculantSet n, completeGraphCirculantSet_spec n⟩

end CompleteGraphDecomposition

/-! ### 3. Complete Balanced Bipartite Decomposition into Commuting `1`-Factors -/

section CompleteBipartiteDecomposition

private def elemAbelianPartner {B : Type*} [AddCommGroup B] (a : B) : B ⊕ B → B ⊕ B
  | .inl x => .inr (x + a)
  | .inr y => .inl (y - a)

private lemma elemAbelianPartner_involutive {B : Type*} [AddCommGroup B] (a : B) :
    Function.Involutive (elemAbelianPartner a) := by
  rintro (x | y) <;> simp [elemAbelianPartner]

private lemma elemAbelianPartner_isOneFactor {B : Type*} [AddCommGroup B] (a : B) :
    (completeBipartiteGraph B B).IsOneFactor (elemAbelianPartner a) := by
  refine ⟨elemAbelianPartner_involutive a, ?_⟩
  rintro (x | y) <;> simp [elemAbelianPartner]

private lemma exists_commuting_one_factor_completeBipartiteGraph_of_pow_two {n k : ℕ}
    (hk : n = 2 ^ k) :
    ∃ S : Finset (SimpleGraph (Fin n ⊕ Fin n)),
      (S : Set (SimpleGraph (Fin n ⊕ Fin n))).Pairwise Disjoint ∧
      S.sup id = completeBipartiteGraph (Fin n) (Fin n) ∧
      (∀ M ∈ S, (completeBipartiteGraph (Fin n) (Fin n)).IsKFactor M 1) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, CommuteAdj M₁ M₂) := by
  classical
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin k → ZMod 2) := by
    simp [hk]
  let e : Fin n ≃ (Fin k → ZMod 2) := Fintype.equivOfCardEq hcard
  let esum : Fin n ⊕ Fin n ≃ (Fin k → ZMod 2) ⊕ (Fin k → ZMod 2) := Equiv.sumCongr e e
  have hcb_comap :
      (completeBipartiteGraph (Fin k → ZMod 2) (Fin k → ZMod 2)).comap esum =
        completeBipartiteGraph (Fin n) (Fin n) := by
    ext (x | x) (y | y) <;> simp [esum]
  let gB : (Fin k → ZMod 2) → SimpleGraph ((Fin k → ZMod 2) ⊕ (Fin k → ZMod 2)) :=
    fun a ↦ (elemAbelianPartner_isOneFactor a).toSimpleGraph
  let gFin : (Fin k → ZMod 2) → SimpleGraph (Fin n ⊕ Fin n) := fun a ↦ (gB a).comap esum
  let S : Finset (SimpleGraph (Fin n ⊕ Fin n)) := Finset.univ.image gFin
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro M₁ hM₁ M₂ hM₂ hne
    rcases Finset.mem_image.mp hM₁ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hM₂ with ⟨b, -, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (h ▸ rfl)
    rw [disjoint_comap_iff esum, disjoint_left]
    rintro (x | y) v ha hb
    · rw [IsOneFactor.toSimpleGraph_adj] at ha hb
      have heq : elemAbelianPartner a (.inl x) = elemAbelianPartner b (.inl x) :=
        ha.trans hb.symm
      simp only [elemAbelianPartner, Sum.inr.injEq, add_right_inj] at heq
      exact hab heq
    · rw [IsOneFactor.toSimpleGraph_adj] at ha hb
      have heq : elemAbelianPartner a (.inr y) = elemAbelianPartner b (.inr y) :=
        ha.trans hb.symm
      simp only [elemAbelianPartner, Sum.inl.injEq, sub_right_inj] at heq
      exact hab heq
  · refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun M hM ↦ ?_
      rcases Finset.mem_image.mp hM with ⟨a, -, rfl⟩
      rw [← hcb_comap]
      intro u v huv
      exact (elemAbelianPartner_isOneFactor a).isKFactor_toSimpleGraph.le huv
    · intro u v huv
      rw [finset_sup_adj]
      rcases u with x | y <;> rcases v with x' | y'
      · simp at huv
      · refine ⟨gFin (e y' - e x), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        change (gB (e y' - e x)).Adj (.inl (e x)) (.inr (e y'))
        rw [IsOneFactor.toSimpleGraph_adj]
        simp [elemAbelianPartner]
      · refine ⟨gFin (e y - e x'), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        change (gB (e y - e x')).Adj (.inr (e y)) (.inl (e x'))
        rw [IsOneFactor.toSimpleGraph_adj]
        simp [elemAbelianPartner]
      · simp at huv
  · intro M hM
    rcases Finset.mem_image.mp hM with ⟨a, -, rfl⟩
    rw [← hcb_comap]
    exact isKFactor_comap_equiv esum (elemAbelianPartner_isOneFactor a).isKFactor_toSimpleGraph
  · intro M₁ hM₁ M₂ hM₂
    rcases Finset.mem_image.mp hM₁ with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hM₂ with ⟨b, -, rfl⟩
    have hchar2 : ∀ u v w : ZMod 2, u + v - w = u + w - v := by decide
    have hchar2' : ∀ u v w : ZMod 2, u - v + w = u - w + v := by decide
    refine CommuteAdj.comap ?_ esum
    rw [commuteAdj_toSimpleGraph_iff_of_isOneFactor]
    rintro (x | y)
    · simp only [elemAbelianPartner, Sum.inl.injEq]
      ext i
      exact hchar2 (x i) (b i) (a i)
    · simp only [elemAbelianPartner, Sum.inr.injEq]
      ext i
      exact hchar2' (y i) (b i) (a i)

private def permBipartitePartner {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl x => .inr (π x)
  | .inr y => .inl (π.symm y)

private lemma permBipartitePartner_isOneFactor {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsOneFactor (permBipartitePartner π) := by
  refine ⟨?_, ?_⟩
  · rintro (x | y) <;> simp [permBipartitePartner]
  · rintro (x | y) <;> simp [permBipartitePartner]

private lemma exists_perm_of_isKFactor_one_completeBipartiteGraph {n : ℕ}
    {M : SimpleGraph (Fin n ⊕ Fin n)}
    (hM : (completeBipartiteGraph (Fin n) (Fin n)).IsKFactor M 1) :
    ∃ π : Equiv.Perm (Fin n), M = (permBipartitePartner_isOneFactor π).toSimpleGraph := by
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hM
  have hinl : ∀ x : Fin n, ∃ y : Fin n, μ (.inl x) = .inr y := by
    intro x
    have hadj := hμ.adj (.inl x)
    rcases hμ_eq : μ (.inl x) with x' | y
    · rw [hμ_eq] at hadj
      simp at hadj
    · exact ⟨y, rfl⟩
  have hinr : ∀ y : Fin n, ∃ x : Fin n, μ (.inr y) = .inl x := by
    intro y
    have hadj := hμ.adj (.inr y)
    rcases hμ_eq : μ (.inr y) with x | y'
    · exact ⟨x, rfl⟩
    · rw [hμ_eq] at hadj
      simp at hadj
  let f : Fin n → Fin n := fun x ↦ (hinl x).choose
  let g : Fin n → Fin n := fun y ↦ (hinr y).choose
  have hf : ∀ x, μ (.inl x) = .inr (f x) := fun x ↦ (hinl x).choose_spec
  have hg : ∀ y, μ (.inr y) = .inl (g y) := fun y ↦ (hinr y).choose_spec
  let π : Equiv.Perm (Fin n) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        have h := hμ.apply_apply (.inl x)
        rw [hf, hg, Sum.inl.injEq] at h
        exact h
      right_inv := fun y ↦ by
        have h := hμ.apply_apply (.inr y)
        rw [hg, hf, Sum.inr.injEq] at h
        exact h }
  refine ⟨π, ?_⟩
  ext (x | y) v <;> simp [hf, hg, permBipartitePartner, π]

private lemma eq_pow_two_of_prime_dvd_eq_two :
    ∀ {n : ℕ}, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hp2
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · have hp_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin2 : n.minFac = 2 := hp2 n.minFac hp_prime hp_dvd
      rw [hmin2] at hp_dvd
      rcases hp_dvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      obtain ⟨k, rfl⟩ := ih m hm_lt hm_pos fun p hp hpm ↦ hp2 p hp (dvd_mul_of_dvd_right hpm 2)
      exact ⟨k + 1, by ring⟩

/-- For every positive integer `n ≥ 1`, the balanced complete bipartite graph
`completeBipartiteGraph (Fin n) (Fin n)` decomposes into pairwise edge-disjoint commuting
`1`-factors if and only if `n` is a power of `2`. -/
theorem exists_commuting_one_factor_completeBipartiteGraph_iff_of_pos {n : ℕ}
    (hn : 1 ≤ n) :
    (∃ S : Finset (SimpleGraph (Fin n ⊕ Fin n)),
      (S : Set (SimpleGraph (Fin n ⊕ Fin n))).Pairwise Disjoint ∧
      S.sup id = completeBipartiteGraph (Fin n) (Fin n) ∧
      (∀ M ∈ S, (completeBipartiteGraph (Fin n) (Fin n)).IsKFactor M 1) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, CommuteAdj M₁ M₂)) ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨S, hdisj, hsup, hfac, hcomm⟩
    classical
    let x₀ : Fin n := ⟨0, by omega⟩
    have hex_M₀ : ∃ M₀ ∈ S, M₀.Adj (.inl x₀) (.inr x₀) := by
      have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl x₀) (.inr x₀) := by simp
      rw [← hsup, finset_sup_adj] at hadj
      simpa using hadj
    obtain ⟨M₀, hM₀_mem, -⟩ := hex_M₀
    let π_of : ∀ M ∈ S, Equiv.Perm (Fin n) := fun M hM ↦
      (exists_perm_of_isKFactor_one_completeBipartiteGraph (hfac M hM)).choose
    have hM_eq : ∀ (M) (hM : M ∈ S),
        M = (permBipartitePartner_isOneFactor (π_of M hM)).toSimpleGraph :=
      fun M hM ↦ (exists_perm_of_isKFactor_one_completeBipartiteGraph (hfac M hM)).choose_spec
    have hM_adj_inl_inr : ∀ (M) (hM : M ∈ S) (x y : Fin n),
        M.Adj (.inl x) (.inr y) ↔ π_of M hM x = y := by
      intro M hM x y
      conv_lhs => rw [hM_eq M hM]
      simp [permBipartitePartner]
    have hπ_comm_rel : ∀ (M₁) (hM₁ : M₁ ∈ S) (M₂) (hM₂ : M₂ ∈ S),
        (π_of M₁ hM₁)⁻¹ * π_of M₂ hM₂ = (π_of M₂ hM₂)⁻¹ * π_of M₁ hM₁ := by
      intro M₁ hM₁ M₂ hM₂
      have hc := hcomm M₁ hM₁ M₂ hM₂
      rw [hM_eq M₁ hM₁, hM_eq M₂ hM₂, commuteAdj_toSimpleGraph_iff_of_isOneFactor] at hc
      refine Equiv.Perm.ext fun x ↦ ?_
      have hx := hc (.inl x)
      simp only [permBipartitePartner, Sum.inl.injEq] at hx
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hx
    let π₀ : Equiv.Perm (Fin n) := π_of M₀ hM₀_mem
    let σ : ∀ M ∈ S, Equiv.Perm (Fin n) := fun M hM ↦ π₀⁻¹ * π_of M hM
    have hσ_M₀ : σ M₀ hM₀_mem = 1 := inv_mul_cancel π₀
    have hσ_inv : ∀ (M) (hM : M ∈ S), (σ M hM)⁻¹ = σ M hM := by
      intro M hM
      calc
        (σ M hM)⁻¹ = (π₀⁻¹ * π_of M hM)⁻¹ := rfl
        _ = (π_of M hM)⁻¹ * π₀ := by group
        _ = π₀⁻¹ * π_of M hM := hπ_comm_rel M hM M₀ hM₀_mem
    have hσ_sq : ∀ (M) (hM : M ∈ S), σ M hM ^ 2 = 1 := by
      intro M hM
      calc
        σ M hM ^ 2 = σ M hM * σ M hM := sq _
        _ = (σ M hM)⁻¹ * σ M hM := by nth_rw 1 [← hσ_inv M hM]
        _ = 1 := inv_mul_cancel _
    have hσ_comm : ∀ (M₁) (hM₁ : M₁ ∈ S) (M₂) (hM₂ : M₂ ∈ S),
        σ M₁ hM₁ * σ M₂ hM₂ = σ M₂ hM₂ * σ M₁ hM₁ := by
      intro M₁ hM₁ M₂ hM₂
      have hprod : ∀ (A) (hA : A ∈ S) (B) (hB : B ∈ S),
          σ A hA * σ B hB = (π_of A hA)⁻¹ * π_of B hB := by
        intro A hA B hB
        calc
          σ A hA * σ B hB = (σ A hA)⁻¹ * σ B hB := by rw [hσ_inv A hA]
          _ = ((π_of A hA)⁻¹ * π₀) * (π₀⁻¹ * π_of B hB) := by
            dsimp [σ]
            group
          _ = (π_of A hA)⁻¹ * π_of B hB := by group
      rw [hprod M₁ hM₁ M₂ hM₂, hprod M₂ hM₂ M₁ hM₁]
      exact hπ_comm_rel M₁ hM₁ M₂ hM₂
    have hσ_apply_iff : ∀ (M) (hM : M ∈ S) (x y : Fin n),
        σ M hM x = y ↔ M.Adj (.inl x) (.inr (π₀ y)) := by
      intro M hM x y
      rw [hM_adj_inl_inr M hM x (π₀ y)]
      change π₀.symm (π_of M hM x) = y ↔ π_of M hM x = π₀ y
      exact π₀.symm_apply_eq
    have hσ_exists : ∀ x y : Fin n, ∃ M, ∃ hM : M ∈ S, σ M hM x = y := by
      intro x y
      have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl x) (.inr (π₀ y)) := by simp
      rw [← hsup, finset_sup_adj] at hadj
      obtain ⟨M, hM, hMadj⟩ := hadj
      exact ⟨M, hM, (hσ_apply_iff M hM x y).mpr hMadj⟩
    have hσ_unique : ∀ {M₁} (hM₁ : M₁ ∈ S) {M₂} (hM₂ : M₂ ∈ S) {x : Fin n},
        σ M₁ hM₁ x = σ M₂ hM₂ x → M₁ = M₂ := by
      intro M₁ hM₁ M₂ hM₂ x hx
      by_contra hne
      have hadj₁ : M₁.Adj (.inl x) (.inr (π₀ (σ M₁ hM₁ x))) :=
        (hσ_apply_iff M₁ hM₁ x _).mp rfl
      have hadj₂ : M₂.Adj (.inl x) (.inr (π₀ (σ M₁ hM₁ x))) :=
        (hσ_apply_iff M₂ hM₂ x _).mp hx.symm
      exact disjoint_left.mp (hdisj hM₁ hM₂ hne) _ _ hadj₁ hadj₂
    let Gsub : Subgroup (Equiv.Perm (Fin n)) :=
      { carrier := {τ | ∃ M, ∃ hM : M ∈ S, σ M hM = τ}
        one_mem' := ⟨M₀, hM₀_mem, hσ_M₀⟩
        inv_mem' := by
          rintro τ ⟨M, hM, rfl⟩
          exact ⟨M, hM, (hσ_inv M hM).symm⟩
        mul_mem' := by
          rintro τ₁ τ₂ ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, rfl⟩
          obtain ⟨M₃, hM₃, hM₃_x₀⟩ := hσ_exists x₀ ((σ M₁ hM₁ * σ M₂ hM₂) x₀)
          refine ⟨M₃, hM₃, Equiv.Perm.ext fun z ↦ ?_⟩
          obtain ⟨Mz, hMz, rfl⟩ := hσ_exists x₀ z
          calc
            σ M₃ hM₃ (σ Mz hMz x₀) = (σ M₃ hM₃ * σ Mz hMz) x₀ := rfl
            _ = (σ Mz hMz * σ M₃ hM₃) x₀ := by rw [hσ_comm M₃ hM₃ Mz hMz]
            _ = σ Mz hMz (σ M₃ hM₃ x₀) := rfl
            _ = σ Mz hMz ((σ M₁ hM₁ * σ M₂ hM₂) x₀) := by rw [hM₃_x₀]
            _ = (σ Mz hMz * (σ M₁ hM₁ * σ M₂ hM₂)) x₀ := rfl
            _ = (σ M₁ hM₁ * (σ Mz hMz * σ M₂ hM₂)) x₀ := by
              rw [← mul_assoc, hσ_comm Mz hMz M₁ hM₁, mul_assoc]
            _ = ((σ M₁ hM₁ * σ M₂ hM₂) * σ Mz hMz) x₀ := by
              rw [hσ_comm Mz hMz M₂ hM₂, ← mul_assoc]
            _ = (σ M₁ hM₁ * σ M₂ hM₂) (σ Mz hMz x₀) := rfl }
    have hbij : Function.Bijective (fun g : Gsub ↦ g.1 x₀) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨τ₁, M₁, hM₁, rfl⟩ ⟨τ₂, M₂, hM₂, rfl⟩ h
        dsimp at h
        have hM12 : M₁ = M₂ := hσ_unique hM₁ hM₂ h
        subst hM12
        rfl
      · intro y
        obtain ⟨M, hM, hy⟩ := hσ_exists x₀ y
        exact ⟨⟨σ M hM, M, hM, rfl⟩, hy⟩
    have hcard_Gsub : Fintype.card Gsub = n := by
      rw [Fintype.card_of_bijective hbij, Fintype.card_fin]
    refine eq_pow_two_of_prime_dvd_eq_two (by omega) fun p hp hp_dvd ↦ ?_
    rw [← hcard_Gsub] at hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Gsub) p hp_dvd
    have hg_sq : g ^ 2 = 1 := by
      rcases g with ⟨τ, M, hM, rfl⟩
      exact Subtype.ext (hσ_sq M hM)
    have hdvd2 : p ∣ 2 := hg ▸ orderOf_dvd_of_pow_eq_one hg_sq
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  · rintro ⟨k, hk⟩
    exact exists_commuting_one_factor_completeBipartiteGraph_of_pow_two hk

/-- For every integer `n ≥ 2`, the balanced complete bipartite graph
`completeBipartiteGraph (Fin n) (Fin n)` decomposes into pairwise edge-disjoint commuting
`1`-factors (perfect matchings) if and only if `n` is a power of `2`. -/
theorem exists_commuting_one_factor_decomposition_completeBipartiteGraph_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ S : Finset (SimpleGraph (Fin n ⊕ Fin n)),
      (S : Set (SimpleGraph (Fin n ⊕ Fin n))).Pairwise Disjoint ∧
      S.sup id = completeBipartiteGraph (Fin n) (Fin n) ∧
      (∀ M ∈ S, (completeBipartiteGraph (Fin n) (Fin n)).IsKFactor M 1) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, CommuteAdj M₁ M₂)) ↔ ∃ k : ℕ, n = 2 ^ k :=
  exists_commuting_one_factor_completeBipartiteGraph_iff_of_pos
    (Nat.one_le_of_lt hn)

end CompleteBipartiteDecomposition

/-! ### 4. Concrete Non-Vacuity Benchmarks -/

section Benchmarks

/-- Negative benchmark (`n = 3`): `completeBipartiteGraph (Fin 3) (Fin 3)` (`K_{3,3}`) does not
admit a decomposition into pairwise edge-disjoint commuting `1`-factors, since `3` is not a power
of `2`. -/
theorem not_exists_commuting_one_factor_completeBipartiteGraph_three :
    ¬ ∃ S : Finset (SimpleGraph (Fin 3 ⊕ Fin 3)),
      (S : Set (SimpleGraph (Fin 3 ⊕ Fin 3))).Pairwise Disjoint ∧
      S.sup id = completeBipartiteGraph (Fin 3) (Fin 3) ∧
      (∀ M ∈ S, (completeBipartiteGraph (Fin 3) (Fin 3)).IsKFactor M 1) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, CommuteAdj M₁ M₂) := by
  rw [exists_commuting_one_factor_decomposition_completeBipartiteGraph_iff (by omega)]
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k
  · omega
  · omega
  · have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Positive benchmark (`n = 4`): `completeBipartiteGraph (Fin 4) (Fin 4)` (`K_{4,4}`) decomposes
into pairwise edge-disjoint commuting `1`-factors, since `4 = 2 ^ 2`. -/
theorem exists_commuting_one_factor_completeBipartiteGraph_four :
    ∃ S : Finset (SimpleGraph (Fin 4 ⊕ Fin 4)),
      (S : Set (SimpleGraph (Fin 4 ⊕ Fin 4))).Pairwise Disjoint ∧
      S.sup id = completeBipartiteGraph (Fin 4) (Fin 4) ∧
      (∀ M ∈ S, (completeBipartiteGraph (Fin 4) (Fin 4)).IsKFactor M 1) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, CommuteAdj M₁ M₂) :=
  (exists_commuting_one_factor_decomposition_completeBipartiteGraph_iff (by omega)).mpr ⟨2, rfl⟩

/-- Mixed benchmark (`n = 6`): the complete graph `⊤ : SimpleGraph (Fin 6)` (`K_6`) admits a
decomposition `S` into pairwise edge-disjoint commuting `1`- and `2`-factors that contains both a
genuine `1`-factor (the antipodal perfect matching) and a genuine `2`-factor. -/
theorem exists_commuting_one_or_two_regular_completeGraph_six :
    ∃ S : Finset (SimpleGraph (Fin 6)),
      (S : Set (SimpleGraph (Fin 6))).Pairwise Disjoint ∧
      S.sup id = (⊤ : SimpleGraph (Fin 6)) ∧
      (∀ H ∈ S, (⊤ : SimpleGraph (Fin 6)).IsKFactor H 1 ∨
        (⊤ : SimpleGraph (Fin 6)).IsKFactor H 2) ∧
      (∀ H₁ ∈ S, ∀ H₂ ∈ S, CommuteAdj H₁ H₂) ∧
      (∃ H₁ ∈ S, (⊤ : SimpleGraph (Fin 6)).IsKFactor H₁ 1) ∧
      (∃ H₂ ∈ S, (⊤ : SimpleGraph (Fin 6)).IsKFactor H₂ 2) := by
  classical
  let e : Fin 6 ≃ ZMod 6 := (ZMod.finEquiv 6).toEquiv
  have htop : (⊤ : SimpleGraph (ZMod 6)).comap e = (⊤ : SimpleGraph (Fin 6)) :=
    comap_top e.injective
  obtain ⟨hdisj, hsup, hfac, hcomm⟩ := completeGraphCirculantSet_spec 6
  refine ⟨completeGraphCirculantSet 6, hdisj, hsup, hfac, hcomm, ?_, ?_⟩
  · have h3_ne : (3 : ZMod 6) ≠ 0 := by decide
    have h3_neg : (3 : ZMod 6) = -(3 : ZMod 6) := by decide
    refine ⟨(zmodPairCirculant 6 3).comap e, ?_, ?_⟩
    · simp only [completeGraphCirculantSet]
      exact Finset.mem_image.mpr ⟨3, Finset.mem_erase.mpr ⟨h3_ne, Finset.mem_univ _⟩, rfl⟩
    · rw [← htop]
      exact isKFactor_comap_equiv e (zmodPairCirculant_isKFactor_one_of_eq_neg h3_ne h3_neg)
  · have h1_ne : (1 : ZMod 6) ≠ 0 := by decide
    have h1_neg : (1 : ZMod 6) ≠ -(1 : ZMod 6) := by decide
    refine ⟨(zmodPairCirculant 6 1).comap e, ?_, ?_⟩
    · simp only [completeGraphCirculantSet]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨h1_ne, Finset.mem_univ _⟩, rfl⟩
    · rw [← htop]
      exact isKFactor_comap_equiv e (zmodPairCirculant_isKFactor_two_of_ne_neg h1_ne h1_neg)

end Benchmarks

end Papers.arxiv_2312_08615
