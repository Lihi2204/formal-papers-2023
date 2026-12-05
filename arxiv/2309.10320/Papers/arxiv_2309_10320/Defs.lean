module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QDistance
public import PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $q$-Analogues of the Bipartite Distance Matrix

This module defines the fundamental graph-theoretic and matrix objects for formalizing inverse
formulae of $q$-analogues of the bipartite distance matrix:

1. `StandardBipartition`, `swap`, `reindex`, `isoMap`, `matching`, uniqueness of perfect matchings
   on finite trees, and existence of standard bipartitions from full-rank adjacency matrices.
2. `IsAltPath`, `IsEvenAltPath`, `IsOddAltPath`, and `diffVal`, with tree geodesic
   characterizations and isomorphism invariance.
3. `qDeg`, bipartite adjacency/distance/$q$-distance/exponential-distance matrices,
   `qBipartiteLaplacian`, `bipartiteLaplacian`, `qSignedDegVec`, `signedDegVec`, `tauVec`,
   `qTauVec`, `qTauLeft`, `qTauRight`, `tauLeft`, and `tauRight`.
4. `attachP2` and `attachP2Bipartition` for attaching a $P_2$ at a vertex.
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix
open scoped symmDiff

/-! ### 1. Standard Bipartition and Nonsingular Tree Bridge -/

section StandardBipartition

/-- A standard vertex bipartition `(L, R)` of `T` on `2 * p` vertices is an indexed bijection
`Fin p ⊕ Fin p → V` such that `(range l, range r)` is a bipartition of `T` and each pair
`(l i, r i)` is an edge of `T`. -/
@[ext]
structure StandardBipartition {V : Type*} (T : SimpleGraph V) (p : ℕ) where
  /-- Left vertex indexing. -/
  l : Fin p → V
  /-- Right vertex indexing. -/
  r : Fin p → V
  /-- Combined map `Fin p ⊕ Fin p → V` is bijective. -/
  bij : Function.Bijective (Sum.elim l r)
  /-- `T` is bipartite with parts `Set.range l` and `Set.range r`. -/
  isBipartiteWith : T.IsBipartiteWith (Set.range l) (Set.range r)
  /-- Matched pairs `(l i, r i)` are adjacent in `T`. -/
  adj_diag : ∀ i : Fin p, T.Adj (l i) (r i)

section
variable {V : Type*} {T : SimpleGraph V} {p : ℕ}

/-- The equivalence `Fin p ⊕ Fin p ≃ V` induced by a standard bipartition. -/
noncomputable def StandardBipartition.equiv (B : StandardBipartition T p) : Fin p ⊕ Fin p ≃ V :=
  Equiv.ofBijective (Sum.elim B.l B.r) B.bij

theorem StandardBipartition.equiv_def (B : StandardBipartition T p) :
    B.equiv = Equiv.ofBijective (Sum.elim B.l B.r) B.bij := by rfl
@[simp, grind =] theorem StandardBipartition.equiv_inl (B : StandardBipartition T p)
    (i : Fin p) : B.equiv (.inl i) = B.l i := by rfl
@[simp, grind =] theorem StandardBipartition.equiv_inr (B : StandardBipartition T p)
    (i : Fin p) : B.equiv (.inr i) = B.r i := by rfl
@[simp, grind =] theorem StandardBipartition.equiv_symm_l (B : StandardBipartition T p)
    (i : Fin p) : B.equiv.symm (B.l i) = .inl i := B.equiv.symm_apply_apply (.inl i)
@[simp, grind =] theorem StandardBipartition.equiv_symm_r (B : StandardBipartition T p)
    (i : Fin p) : B.equiv.symm (B.r i) = .inr i := B.equiv.symm_apply_apply (.inr i)
theorem StandardBipartition.l_injective (B : StandardBipartition T p) : Function.Injective B.l :=
  B.bij.injective.comp Sum.inl_injective
theorem StandardBipartition.r_injective (B : StandardBipartition T p) : Function.Injective B.r :=
  B.bij.injective.comp Sum.inr_injective
@[simp] theorem StandardBipartition.l_inj (B : StandardBipartition T p) {i j : Fin p} :
    B.l i = B.l j ↔ i = j := B.l_injective.eq_iff
@[simp] theorem StandardBipartition.r_inj (B : StandardBipartition T p) {i j : Fin p} :
    B.r i = B.r j ↔ i = j := B.r_injective.eq_iff
theorem StandardBipartition.l_ne_r (B : StandardBipartition T p) (i j : Fin p) :
    B.l i ≠ B.r j := fun h ↦ Sum.inl_ne_inr (B.bij.injective h)
theorem StandardBipartition.r_ne_l (B : StandardBipartition T p) (i j : Fin p) :
    B.r i ≠ B.l j := (B.l_ne_r j i).symm
theorem StandardBipartition.disjoint_range (B : StandardBipartition T p) :
    Disjoint (Set.range B.l) (Set.range B.r) := B.isBipartiteWith.disjoint
theorem StandardBipartition.l_mem_range_l (B : StandardBipartition T p) (i : Fin p) :
    B.l i ∈ Set.range B.l := ⟨i, rfl⟩
theorem StandardBipartition.l_notMem_range_r (B : StandardBipartition T p) (i : Fin p) :
    B.l i ∉ Set.range B.r := fun ⟨j, hj⟩ ↦ B.l_ne_r i j hj.symm
theorem StandardBipartition.r_mem_range_r (B : StandardBipartition T p) (i : Fin p) :
    B.r i ∈ Set.range B.r := ⟨i, rfl⟩
theorem StandardBipartition.r_notMem_range_l (B : StandardBipartition T p) (i : Fin p) :
    B.r i ∉ Set.range B.l := fun ⟨j, hj⟩ ↦ B.l_ne_r j i hj
theorem StandardBipartition.mem_or_mem (B : StandardBipartition T p) (v : V) :
    v ∈ Set.range B.l ∨ v ∈ Set.range B.r := by
  obtain ⟨i | i, rfl⟩ := B.bij.surjective v; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]
theorem StandardBipartition.mem_range_l_iff_notMem_range_r (B : StandardBipartition T p)
    {v : V} : v ∈ Set.range B.l ↔ v ∉ Set.range B.r :=
  ⟨fun hl hr ↦ Set.disjoint_left.mp B.disjoint_range hl hr,
    fun hnr ↦ (B.mem_or_mem v).resolve_right hnr⟩
theorem StandardBipartition.mem_range_r_iff_notMem_range_l (B : StandardBipartition T p)
    {v : V} : v ∈ Set.range B.r ↔ v ∉ Set.range B.l :=
  ⟨fun hr hl ↦ Set.disjoint_right.mp B.disjoint_range hr hl,
    fun hnl ↦ (B.mem_or_mem v).resolve_left hnl⟩
theorem StandardBipartition.not_adj_l_l (B : StandardBipartition T p) (i j : Fin p) :
    ¬T.Adj (B.l i) (B.l j) :=
  fun h ↦ B.l_notMem_range_r j (B.isBipartiteWith.mem_of_mem_adj (B.l_mem_range_l i) h)
theorem StandardBipartition.not_adj_r_r (B : StandardBipartition T p) (i j : Fin p) :
    ¬T.Adj (B.r i) (B.r j) :=
  fun h ↦ B.r_notMem_range_l j (B.isBipartiteWith.mem_of_mem_adj' (B.r_mem_range_r i) h.symm)
theorem StandardBipartition.card_eq_two_mul [Fintype V] (B : StandardBipartition T p) :
    Fintype.card V = 2 * p := by
  rw [← Fintype.card_congr B.equiv, Fintype.card_sum, Fintype.card_fin, two_mul]
theorem StandardBipartition.pos_of_isTree (hT : T.IsTree) (B : StandardBipartition T p) :
    0 < p := by
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨i | i, _⟩ := B.bij.surjective v <;> exact i.pos

/-- The spanning matching subgraph formed by `(B.l i, B.r i)`. -/
def StandardBipartition.matching (B : StandardBipartition T p) : T.Subgraph where
  verts := Set.univ
  Adj u v := ∃ i : Fin p, (u = B.l i ∧ v = B.r i) ∨ (u = B.r i ∧ v = B.l i)
  adj_sub := by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [B.adj_diag i, (B.adj_diag i).symm]
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨i, Or.inr ⟨rfl, rfl⟩⟩, ⟨i, Or.inl ⟨rfl, rfl⟩⟩]⟩

@[simp] theorem StandardBipartition.matching_verts (B : StandardBipartition T p) :
    B.matching.verts = Set.univ := by rfl
theorem StandardBipartition.matching_adj_iff (B : StandardBipartition T p) (u v : V) :
    B.matching.Adj u v ↔ ∃ i : Fin p, (u = B.l i ∧ v = B.r i) ∨ (u = B.r i ∧ v = B.l i) := by rfl
@[simp, grind =] theorem StandardBipartition.matching_adj_l_r (B : StandardBipartition T p)
    (i j : Fin p) : B.matching.Adj (B.l i) (B.r j) ↔ i = j := by
  refine ⟨?_, fun h ↦ h ▸ ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · exact (B.l_injective h1).trans (B.r_injective h2).symm
  · exact (B.l_ne_r i k h1).elim
@[simp, grind =] theorem StandardBipartition.matching_adj_r_l (B : StandardBipartition T p)
    (i j : Fin p) : B.matching.Adj (B.r i) (B.l j) ↔ i = j := by
  rw [Subgraph.adj_comm, B.matching_adj_l_r, eq_comm]
@[simp] theorem StandardBipartition.not_matching_adj_l_l (B : StandardBipartition T p)
    (i j : Fin p) : ¬B.matching.Adj (B.l i) (B.l j) :=
  fun h ↦ B.not_adj_l_l i j (B.matching.adj_sub h)
@[simp] theorem StandardBipartition.not_matching_adj_r_r (B : StandardBipartition T p)
    (i j : Fin p) : ¬B.matching.Adj (B.r i) (B.r j) :=
  fun h ↦ B.not_adj_r_r i j (B.matching.adj_sub h)
theorem StandardBipartition.matching_isPerfectMatching (B : StandardBipartition T p) :
    B.matching.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; intro v
  obtain ⟨i | i, rfl⟩ := B.bij.surjective v
  · refine ⟨B.r i, (B.matching_adj_l_r i i).mpr rfl, fun w hw ↦ ?_⟩
    rcases (B.matching_adj_iff _ _).mp hw with ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · exact B.l_injective h1 ▸ h2
    · exact (B.l_ne_r i k h1).elim
  · refine ⟨B.l i, (B.matching_adj_r_l i i).mpr rfl, fun w hw ↦ ?_⟩
    rcases (B.matching_adj_iff _ _).mp hw with ⟨k, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
    · exact (B.r_ne_l i k h1).elim
    · exact B.r_injective h1 ▸ h2

/-- Swap the left and right sides of a standard bipartition. -/
def StandardBipartition.swap (B : StandardBipartition T p) : StandardBipartition T p where
  l := B.r
  r := B.l
  bij := by
    have hc : Sum.elim B.r B.l = Sum.elim B.l B.r ∘ Equiv.sumComm (Fin p) (Fin p) := by
      ext (i | i) <;> rfl
    rw [hc]; exact B.bij.comp (Equiv.sumComm (Fin p) (Fin p)).bijective
  isBipartiteWith := B.isBipartiteWith.symm
  adj_diag i := (B.adj_diag i).symm

@[simp, grind =] theorem StandardBipartition.swap_l (B : StandardBipartition T p) (i : Fin p) :
    B.swap.l i = B.r i := by rfl
@[simp, grind =] theorem StandardBipartition.swap_r (B : StandardBipartition T p) (i : Fin p) :
    B.swap.r i = B.l i := by rfl
@[simp] theorem StandardBipartition.swap_swap (B : StandardBipartition T p) :
    B.swap.swap = B := by ext i <;> simp
@[simp] theorem StandardBipartition.swap_matching (B : StandardBipartition T p) :
    B.swap.matching = B.matching := by
  refine Subgraph.ext rfl (funext₂ fun u v ↦ propext ?_)
  simp [StandardBipartition.matching_adj_iff, or_comm]

/-- Reindex both sides of a standard bipartition by `σ : Fin p ≃ Fin p`. -/
def StandardBipartition.reindex (B : StandardBipartition T p) (σ : Fin p ≃ Fin p) :
    StandardBipartition T p where
  l := B.l ∘ σ
  r := B.r ∘ σ
  bij := by
    have hc : Sum.elim (B.l ∘ σ) (B.r ∘ σ) = Sum.elim B.l B.r ∘ Equiv.sumCongr σ σ := by
      ext (i | i) <;> rfl
    rw [hc]; exact B.bij.comp (Equiv.sumCongr σ σ).bijective
  isBipartiteWith := by
    rw [σ.surjective.range_comp, σ.surjective.range_comp]; exact B.isBipartiteWith
  adj_diag i := B.adj_diag (σ i)

@[simp, grind =] theorem StandardBipartition.reindex_l (B : StandardBipartition T p)
    (σ : Fin p ≃ Fin p) (i : Fin p) : (B.reindex σ).l i = B.l (σ i) := by rfl
@[simp, grind =] theorem StandardBipartition.reindex_r (B : StandardBipartition T p)
    (σ : Fin p ≃ Fin p) (i : Fin p) : (B.reindex σ).r i = B.r (σ i) := by rfl
@[simp] theorem StandardBipartition.reindex_refl (B : StandardBipartition T p) :
    B.reindex (Equiv.refl (Fin p)) = B := by ext i <;> simp
@[simp] theorem StandardBipartition.reindex_matching (B : StandardBipartition T p)
    (σ : Fin p ≃ Fin p) : (B.reindex σ).matching = B.matching := by
  refine Subgraph.ext rfl (funext₂ fun u v ↦ propext ?_)
  simp only [StandardBipartition.matching_adj_iff, StandardBipartition.reindex_l,
    StandardBipartition.reindex_r]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
theorem StandardBipartition.reindex_swap (B : StandardBipartition T p) (σ : Fin p ≃ Fin p) :
    (B.reindex σ).swap = B.swap.reindex σ := by ext i <;> simp

/-- Transport a standard bipartition along a graph isomorphism `e : T ≃g T'`. -/
def StandardBipartition.isoMap (B : StandardBipartition T p) {W : Type*} {T' : SimpleGraph W}
    (e : T ≃g T') : StandardBipartition T' p where
  l := e ∘ B.l
  r := e ∘ B.r
  bij := by
    have hc : Sum.elim (e ∘ B.l) (e ∘ B.r) = e ∘ Sum.elim B.l B.r := by ext (i | i) <;> rfl
    rw [hc]; exact e.bijective.comp B.bij
  isBipartiteWith := by
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rw [Set.range_comp, Set.range_comp]
      exact Set.disjoint_image_of_injective e.injective B.isBipartiteWith.disjoint
    · rcases B.isBipartiteWith.mem_of_adj (e.symm.map_rel_iff.mpr huv) with
        ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · exact Or.inl ⟨⟨i, by dsimp; rw [hi, e.apply_symm_apply]⟩,
          ⟨j, by dsimp; rw [hj, e.apply_symm_apply]⟩⟩
      · exact Or.inr ⟨⟨i, by dsimp; rw [hi, e.apply_symm_apply]⟩,
          ⟨j, by dsimp; rw [hj, e.apply_symm_apply]⟩⟩
  adj_diag i := e.map_rel_iff.mpr (B.adj_diag i)

@[simp, grind =] theorem StandardBipartition.isoMap_l (B : StandardBipartition T p) {W : Type*}
    {T' : SimpleGraph W} (e : T ≃g T') (i : Fin p) : (B.isoMap e).l i = e (B.l i) := by rfl
@[simp, grind =] theorem StandardBipartition.isoMap_r (B : StandardBipartition T p) {W : Type*}
    {T' : SimpleGraph W} (e : T ≃g T') (i : Fin p) : (B.isoMap e).r i = e (B.r i) := by rfl
@[simp] theorem StandardBipartition.isoMap_matching (B : StandardBipartition T p) {W : Type*}
    {T' : SimpleGraph W} (e : T ≃g T') : (B.isoMap e).matching = B.matching.map e.toHom := by
  refine Subgraph.ext (by ext; simp) (funext₂ fun u v ↦ propext ⟨?_, ?_⟩)
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨B.l i, B.r i, (B.matching_adj_l_r i i).mpr rfl, rfl, rfl⟩
    · exact ⟨B.r i, B.l i, (B.matching_adj_r_l i i).mpr rfl, rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    rcases (B.matching_adj_iff a b).mp hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      [exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩]

end

/-- A finite tree admits at most one perfect matching. -/
theorem isPerfectMatching_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {M₁ M₂ : T.Subgraph} (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) : M₁ = M₂ := by
  by_contra hne
  have hadj : ∃ u v : V, M₁.Adj u v ≠ M₂.Adj u v := by
    by_contra! hall
    exact hne (Subgraph.ext (h₁.2.verts_eq_univ.trans h₂.2.verts_eq_univ.symm)
      (funext₂ fun u v ↦ propext (iff_of_eq (hall u v))))
  obtain ⟨u, v, huv⟩ := hadj
  let G := M₁.spanningCoe ∆ M₂.spanningCoe
  have hGuv : G.Adj u v := by
    simp only [G, symmDiff_def, sup_adj, sdiff_adj, Subgraph.spanningCoe_adj]
    by_cases h1 : M₁.Adj u v
    · exact Or.inl ⟨h1, fun h2 ↦ huv (propext ⟨fun _ ↦ h2, fun _ ↦ h1⟩)⟩
    · exact Or.inr ⟨by_contra fun h2 ↦ huv (propext ⟨(h1 · |>.elim), (h2 · |>.elim)⟩), h1⟩
  have hcyc := h₁.symmDiff_isCycles h₂
  obtain ⟨p, hp, _⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk u) rfl ⟨v, hGuv⟩
  have hle : G ≤ T := fun a b hab ↦ by
    simp only [G, symmDiff_def, sup_adj, sdiff_adj, Subgraph.spanningCoe_adj] at hab
    exact hab.elim (fun h ↦ M₁.adj_sub h.1) (fun h ↦ M₂.adj_sub h.1)
  exact hT.isAcyclic (p.mapLe hle) (hp.mapLe hle)

/-- Every finite tree admitting a perfect matching `M` admits a standard bipartition matching
`M`. -/
theorem exists_standardBipartition_of_isPerfectMatching {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ p : ℕ, ∃ B : StandardBipartition T p, B.matching = M := by
  have := Fintype.ofFinite V; classical
  let c := hT.coloringTwo
  let L : Set V := {v : V | c v = 0}; let R : Set V := {v : V | c v = 1}
  have hc_cases : ∀ v : V, v ∈ L ∨ v ∈ R := fun v ↦ by
    cases h : (c v : ℕ) with
    | zero => exact Or.inl (Fin.ext h)
    | succ _ => exact Or.inr (Fin.ext (by have := (c v).isLt; omega))
  have hbip : T.IsBipartiteWith L R := by
    refine ⟨Set.disjoint_left.mpr fun v hL hR ↦ zero_ne_one (hL.symm.trans hR), fun u v huv ↦ ?_⟩
    have hne : c u ≠ c v := c.valid huv
    rcases hc_cases u with hu | hu <;> rcases hc_cases v with hv | hv
    exacts [(hne (hu.trans hv.symm)).elim, Or.inl ⟨hu, hv⟩, Or.inr ⟨hu, hv⟩,
      (hne (hu.trans hv.symm)).elim]
  let p := Fintype.card L; let eL : Fin p ≃ L := (Fintype.equivFin L).symm
  let l : Fin p → V := fun i ↦ (eL i).1; let r : Fin p → V := fun i ↦ (hM.1 (hM.2 (l i))).choose
  have hr_spec : ∀ i : Fin p, M.Adj (l i) (r i) ∧ ∀ w, M.Adj (l i) w → w = r i := fun i ↦
    ⟨(hM.1 (hM.2 (l i))).choose_spec.1, (hM.1 (hM.2 (l i))).choose_spec.2⟩
  have hrl : Set.range l = L := by
    ext v; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eL i).2, fun hv ↦ ⟨eL.symm ⟨v, hv⟩, by
      simp [l, eL.apply_symm_apply]⟩⟩
  have hrr : Set.range r = R := by
    ext w
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hbip.mem_of_mem_adj (eL i).2 (M.adj_sub (hr_spec i).1),
      fun hw ↦ ?_⟩
    obtain ⟨u, huM, -⟩ := hM.1 (hM.2 w)
    have huL : u ∈ L := hbip.mem_of_mem_adj' hw (M.adj_sub huM).symm
    let i := eL.symm ⟨u, huL⟩
    have hli : l i = u := congrArg Subtype.val (eL.apply_symm_apply ⟨u, huL⟩)
    exact ⟨i, ((hr_spec i).2 w (hli ▸ huM.symm)).symm⟩
  have hbij : Function.Bijective (Sum.elim l r) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
      · exact congrArg Sum.inl (eL.injective (Subtype.ext hij))
      · exact (Set.disjoint_left.mp hbip.disjoint
          (hrl ▸ Set.mem_range_self i) (hrr ▸ hij ▸ Set.mem_range_self j)).elim
      · exact (Set.disjoint_left.mp hbip.disjoint
          (hrl ▸ Set.mem_range_self j) (hrr ▸ hij ▸ Set.mem_range_self i)).elim
      · exact congrArg Sum.inr (eL.injective (Subtype.ext
          (hM.1.eq_of_adj_right (hr_spec i).1 (hij ▸ (hr_spec j).1))))
    · rcases hc_cases v with hv | hv
      · obtain ⟨i, rfl⟩ := hrl ▸ hv; exact ⟨.inl i, rfl⟩
      · obtain ⟨i, rfl⟩ := hrr ▸ hv; exact ⟨.inr i, rfl⟩
  refine ⟨p, ⟨l, r, hbij, hrl ▸ hrr ▸ hbip, fun i ↦ M.adj_sub (hr_spec i).1⟩,
    Subgraph.ext hM.2.verts_eq_univ.symm (funext₂ fun u v ↦ propext ⟨?_, fun huv ↦ ?_⟩)⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [(hr_spec i).1, (hr_spec i).1.symm]
  · rcases hbip.mem_of_adj (M.adj_sub huv) with ⟨huL, _⟩ | ⟨_, hvL⟩
    · obtain ⟨i, rfl⟩ := hrl ▸ huL; exact ⟨i, Or.inl ⟨rfl, (hr_spec i).2 v huv⟩⟩
    · obtain ⟨i, rfl⟩ := hrl ▸ hvL; exact ⟨i, Or.inr ⟨(hr_spec i).2 u huv.symm, rfl⟩⟩

/-- A finite tree whose adjacency matrix over a field has full rank admits a standard
bipartition. -/
theorem exists_standardBipartition_of_rank_adjMatrix_eq_card {V K : Type*} [Fintype V] [Field K]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hrank : (T.adjMatrix K).rank = Fintype.card V) :
    ∃ p : ℕ, Fintype.card V = 2 * p ∧ Nonempty (StandardBipartition T p) := by
  obtain ⟨M, hM⟩ := (hT.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card (K := K)).mpr hrank
  obtain ⟨p, B, _⟩ := exists_standardBipartition_of_isPerfectMatching hT hM
  exact ⟨p, B.card_eq_two_mul, ⟨B⟩⟩

end StandardBipartition

/-! ### 2. Alternating Paths and `diffVal` -/

section AlternatingPaths

section
variable {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)

private def IsAltWalk {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ¬p.Nil ∧ Odd p.length ∧
    ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i

/-- An alternating path between `u` and `v` in `(G, M)`. -/
def IsAltPath (u v : V) : Prop := ∃ p : G.Walk u v, IsAltWalk G M p

/-- An even alternating path between `u` and `v` in `(G, M)`. -/
def IsEvenAltPath (u v : V) : Prop :=
  ∃ p : G.Walk u v, IsAltWalk G M p ∧ Even ((p.length + 1) / 2)

/-- An odd alternating path between `u` and `v` in `(G, M)`. -/
def IsOddAltPath (u v : V) : Prop :=
  ∃ p : G.Walk u v, IsAltWalk G M p ∧ Odd ((p.length + 1) / 2)

theorem isAltPath_def (u v : V) :
    IsAltPath G M u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ ¬p.Nil ∧ Odd p.length ∧
      ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i := by exact Iff.rfl

theorem isEvenAltPath_def (u v : V) :
    IsEvenAltPath G M u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ ¬p.Nil ∧ Odd p.length ∧
      (∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i) ∧
      Even ((p.length + 1) / 2) := by
  exact ⟨fun ⟨p, ⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨p, h1, h2, h3, h4, h5⟩,
    fun ⟨p, h1, h2, h3, h4, h5⟩ ↦ ⟨p, ⟨h1, h2, h3, h4⟩, h5⟩⟩

theorem isOddAltPath_def (u v : V) :
    IsOddAltPath G M u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ ¬p.Nil ∧ Odd p.length ∧
      (∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i) ∧
      Odd ((p.length + 1) / 2) := by
  exact ⟨fun ⟨p, ⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨p, h1, h2, h3, h4, h5⟩,
    fun ⟨p, h1, h2, h3, h4, h5⟩ ↦ ⟨p, ⟨h1, h2, h3, h4⟩, h5⟩⟩

end

section
variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v : V}

theorem IsEvenAltPath.isAltPath (h : IsEvenAltPath G M u v) : IsAltPath G M u v :=
  let ⟨p, hp, _⟩ := h; ⟨p, hp⟩
theorem IsOddAltPath.isAltPath (h : IsOddAltPath G M u v) : IsAltPath G M u v :=
  let ⟨p, hp, _⟩ := h; ⟨p, hp⟩
theorem isEvenAltPath_or_isOddAltPath_of_isAltPath (h : IsAltPath G M u v) :
    IsEvenAltPath G M u v ∨ IsOddAltPath G M u v := by
  obtain ⟨p, hp⟩ := h
  rcases Nat.even_or_odd ((p.length + 1) / 2) with he | ho
  · exact Or.inl ⟨p, hp, he⟩
  · exact Or.inr ⟨p, hp, ho⟩
theorem isAltPath_iff_isEvenAltPath_or_isOddAltPath (G : SimpleGraph V) (M : G.Subgraph)
    (u v : V) : IsAltPath G M u v ↔ IsEvenAltPath G M u v ∨ IsOddAltPath G M u v :=
  ⟨isEvenAltPath_or_isOddAltPath_of_isAltPath,
    fun h ↦ h.elim IsEvenAltPath.isAltPath IsOddAltPath.isAltPath⟩

private lemma isAltWalk_reverse {p : G.Walk u v} (h : IsAltWalk G M p) :
    IsAltWalk G M p.reverse := by
  rcases h with ⟨hp, hnil, hodd, halt⟩
  refine ⟨hp.reverse, fun hr ↦ hnil (by simpa using hr), by simpa using hodd, fun i hi ↦ ?_⟩
  rw [Walk.length_reverse] at hi; rw [Walk.getVert_reverse, Walk.getVert_reverse]
  obtain ⟨k, hk⟩ := hodd; let j := 2 * k - i
  have h1 : p.length - i = j + 1 := by omega
  have h2 : p.length - (i + 1) = j := by omega
  rw [h1, h2, Subgraph.adj_comm, halt j (by omega)]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨k - m, by omega⟩⟩

theorem IsAltPath.symm (h : IsAltPath G M u v) : IsAltPath G M v u :=
  let ⟨p, hp⟩ := h; ⟨p.reverse, isAltWalk_reverse hp⟩
theorem IsEvenAltPath.symm (h : IsEvenAltPath G M u v) : IsEvenAltPath G M v u :=
  let ⟨p, hp, he⟩ := h; ⟨p.reverse, isAltWalk_reverse hp, by simpa using he⟩
theorem IsOddAltPath.symm (h : IsOddAltPath G M u v) : IsOddAltPath G M v u :=
  let ⟨p, hp, ho⟩ := h; ⟨p.reverse, isAltWalk_reverse hp, by simpa using ho⟩
theorem isAltPath_comm (G : SimpleGraph V) (M : G.Subgraph) (u v : V) :
    IsAltPath G M u v ↔ IsAltPath G M v u := ⟨IsAltPath.symm, IsAltPath.symm⟩
theorem isEvenAltPath_comm (G : SimpleGraph V) (M : G.Subgraph) (u v : V) :
    IsEvenAltPath G M u v ↔ IsEvenAltPath G M v u := ⟨IsEvenAltPath.symm, IsEvenAltPath.symm⟩
theorem isOddAltPath_comm (G : SimpleGraph V) (M : G.Subgraph) (u v : V) :
    IsOddAltPath G M u v ↔ IsOddAltPath G M v u := ⟨IsOddAltPath.symm, IsOddAltPath.symm⟩
theorem IsAltPath.ne (h : IsAltPath G M u v) : u ≠ v :=
  let ⟨_, hp, hnil, _⟩ := h; hp.nil_iff_eq.not.mp hnil
theorem IsEvenAltPath.ne (h : IsEvenAltPath G M u v) : u ≠ v := h.isAltPath.ne
theorem IsOddAltPath.ne (h : IsOddAltPath G M u v) : u ≠ v := h.isAltPath.ne
@[simp] theorem not_isAltPath_self (G : SimpleGraph V) (M : G.Subgraph) (u : V) :
    ¬IsAltPath G M u u := fun h ↦ h.ne rfl
@[simp] theorem not_isEvenAltPath_self (G : SimpleGraph V) (M : G.Subgraph) (u : V) :
    ¬IsEvenAltPath G M u u := fun h ↦ h.ne rfl
@[simp] theorem not_isOddAltPath_self (G : SimpleGraph V) (M : G.Subgraph) (u : V) :
    ¬IsOddAltPath G M u u := fun h ↦ h.ne rfl

theorem isAcyclic_not_isEvenAltPath_and_isOddAltPath (hG : G.IsAcyclic) (M : G.Subgraph)
    (u v : V) : ¬(IsEvenAltPath G M u v ∧ IsOddAltPath G M u v) := by
  rintro ⟨⟨p, ⟨hp, _⟩, he⟩, ⟨q, ⟨hq, _⟩, ho⟩⟩
  have hpq : p = q := Subtype.mk.inj (hG.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  subst hpq; exact (Nat.not_even_iff_odd.mpr ho) he

theorem isTree_not_isEvenAltPath_and_isOddAltPath {T : SimpleGraph V} (hT : T.IsTree)
    (M : T.Subgraph) (u v : V) : ¬(IsEvenAltPath T M u v ∧ IsOddAltPath T M u v) :=
  isAcyclic_not_isEvenAltPath_and_isOddAltPath hT.isAcyclic M u v

theorem isOddAltPath_of_matching_adj (h : M.Adj u v) : IsOddAltPath G M u v := by
  refine ⟨Walk.cons (M.adj_sub h) Walk.nil,
    ⟨Walk.IsPath.of_adj (M.adj_sub h), Walk.not_nil_cons, by simp, fun i hi ↦ ?_⟩, by simp⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0; simpa using h

theorem isAltPath_of_matching_adj (h : M.Adj u v) : IsAltPath G M u v :=
  (isOddAltPath_of_matching_adj h).isAltPath

theorem isAcyclic_not_isAltPath_of_adj_not_matching (hG : G.IsAcyclic) (hadj : G.Adj u v)
    (hnM : ¬M.Adj u v) : ¬IsAltPath G M u v := by
  rintro ⟨p, hp, _, _, halt⟩
  have hp_eq : p = Walk.cons hadj Walk.nil :=
    Subtype.mk.inj (hG.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨_, Walk.IsPath.of_adj hadj⟩)
  subst hp_eq; exact hnM (by simpa using (halt 0 (by simp)).mpr Even.zero)

theorem isTree_not_isAltPath_of_adj_not_matching {T : SimpleGraph V} (hT : T.IsTree)
    {M : T.Subgraph} {u v : V} (hadj : T.Adj u v) (hnM : ¬M.Adj u v) : ¬IsAltPath T M u v :=
  isAcyclic_not_isAltPath_of_adj_not_matching hT.isAcyclic hadj hnM

theorem isAltPath_isTree_iff {T : SimpleGraph V} (hT : T.IsTree) (M : T.Subgraph) (u v : V) :
    IsAltPath T M u v ↔ let p := hT.uniquePath u v
      ¬p.Nil ∧ Odd p.length ∧
        ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i := by
  refine ⟨?_, fun ⟨hnil, hodd, halt⟩ ↦
    ⟨hT.uniquePath u v, hT.uniquePath_isPath u v, hnil, hodd, halt⟩⟩
  rintro ⟨q, hq, hnil, hodd, halt⟩; dsimp only
  rw [← hT.uniquePath_eq_of_isPath hq]; exact ⟨hnil, hodd, halt⟩

theorem isEvenAltPath_isTree_iff {T : SimpleGraph V} (hT : T.IsTree) (M : T.Subgraph) (u v : V) :
    IsEvenAltPath T M u v ↔ IsAltPath T M u v ∧ Even (((hT.uniquePath u v).length + 1) / 2) :=
  ⟨fun ⟨p, hp, he⟩ ↦ ⟨⟨p, hp⟩, (hT.uniquePath_eq_of_isPath hp.1) ▸ he⟩,
    fun ⟨⟨p, hp⟩, he⟩ ↦ ⟨p, hp, (hT.uniquePath_eq_of_isPath hp.1).symm ▸ he⟩⟩

theorem isOddAltPath_isTree_iff {T : SimpleGraph V} (hT : T.IsTree) (M : T.Subgraph) (u v : V) :
    IsOddAltPath T M u v ↔ IsAltPath T M u v ∧ Odd (((hT.uniquePath u v).length + 1) / 2) :=
  ⟨fun ⟨p, hp, ho⟩ ↦ ⟨⟨p, hp⟩, (hT.uniquePath_eq_of_isPath hp.1) ▸ ho⟩,
    fun ⟨⟨p, hp⟩, ho⟩ ↦ ⟨p, hp, (hT.uniquePath_eq_of_isPath hp.1).symm ▸ ho⟩⟩

theorem isOddAltPath_isTree_iff_not_isEvenAltPath {T : SimpleGraph V} (hT : T.IsTree)
    {M : T.Subgraph} {u v : V} (halt : IsAltPath T M u v) :
    IsOddAltPath T M u v ↔ ¬IsEvenAltPath T M u v :=
  ⟨fun ho he ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT M u v ⟨he, ho⟩,
    fun hne ↦ (isEvenAltPath_or_isOddAltPath_of_isAltPath halt).resolve_left hne⟩

theorem isBipartiteWith_opposite_of_isAltPath {L R : Set V} (hbip : G.IsBipartiteWith L R)
    (h : IsAltPath G M u v) : (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L) := by
  obtain ⟨p, _, _, hodd, _⟩ := h
  have hp : ∀ {a b : V} (w : G.Walk a b),
      (Odd w.length → (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L)) ∧
      (Even w.length → w.Nil ∨ (a ∈ L ∧ b ∈ L) ∨ (a ∈ R ∧ b ∈ R)) := by
    intro a b w; induction w with
    | nil => exact ⟨fun ho ↦ by simp at ho, fun _ ↦ Or.inl Walk.Nil.nil⟩
    | @cons x y z hadj w ih =>
      refine ⟨fun ho ↦ ?_, fun hev ↦ ?_⟩
      · have he : Even w.length := by simpa [Walk.length_cons, Nat.odd_add_one] using ho
        rcases ih.2 he with hnil | ⟨hyL, hzL⟩ | ⟨hyR, hzR⟩
        · cases hnil; exact hbip.mem_of_adj hadj
        · exact Or.inr ⟨hbip.mem_of_mem_adj hyL hadj.symm, hzL⟩
        · exact Or.inl ⟨hbip.mem_of_mem_adj' hyR hadj, hzR⟩
      · have ho : Odd w.length := by simpa [Walk.length_cons, Nat.even_add_one] using hev
        rcases ih.1 ho with ⟨hyL, hzR⟩ | ⟨hyR, hzL⟩
        · exact Or.inr (Or.inr ⟨hbip.mem_of_mem_adj hyL hadj.symm, hzR⟩)
        · exact Or.inr (Or.inl ⟨hbip.mem_of_mem_adj' hyR hadj, hzL⟩)
  exact (hp p).1 hodd

@[simp] theorem StandardBipartition.not_isAltPath_l_l {T : SimpleGraph V} {p : ℕ}
    (B : StandardBipartition T p) (i j : Fin p) :
    ¬IsAltPath T B.matching (B.l i) (B.l j) := fun h ↦ by
  rcases isBipartiteWith_opposite_of_isAltPath B.isBipartiteWith h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact B.l_notMem_range_r j h1
  · exact B.l_notMem_range_r i h1

@[simp] theorem StandardBipartition.not_isAltPath_r_r {T : SimpleGraph V} {p : ℕ}
    (B : StandardBipartition T p) (i j : Fin p) :
    ¬IsAltPath T B.matching (B.r i) (B.r j) := fun h ↦ by
  rcases isBipartiteWith_opposite_of_isAltPath B.isBipartiteWith h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact B.r_notMem_range_l i h1
  · exact B.r_notMem_range_l j h1

end

private lemma walk_map_iso_getVert {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.map e.toHom).getVert i = e (p.getVert i) := by
  induction p generalizing i with | nil => simp | cons _ q ih => cases i <;> simp [ih]

private lemma isAltWalk_map_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) {u v : V} {p : G.Walk u v}
    (hp : IsAltWalk G M p) : IsAltWalk G' M' (p.map e.toHom) := by
  rcases hp with ⟨hp, hnil, hodd, halt⟩
  refine ⟨hp.map e.injective, fun hn ↦ hnil (by simpa using hn),
    by simpa using hodd, fun i hi ↦ ?_⟩
  rw [Walk.length_map] at hi; rw [walk_map_iso_getVert, walk_map_iso_getVert]
  exact (hM _ _).symm.trans (halt i hi)

private lemma isAltWalk_copy {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v u' v' : V}
    (hu : u = u') (hv : v = v') {p : G.Walk u v} (hp : IsAltWalk G M p) :
    IsAltWalk G M (p.copy hu hv) := by subst hu hv; exact hp

private lemma isAltWalk_congr_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) {u v : V} (P : ℕ → Prop) :
    (∃ q : G'.Walk (e u) (e v), IsAltWalk G' M' q ∧ P q.length) ↔
      (∃ p : G.Walk u v, IsAltWalk G M p ∧ P p.length) := by
  have hM' : ∀ a b, M'.Adj a b ↔ M.Adj (e.symm a) (e.symm b) := fun a b ↦ by
    rw [hM, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨fun ⟨q, hq, hP⟩ ↦ ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v), isAltWalk_copy _ _ (isAltWalk_map_iso e.symm hM' hq),
      by simpa using hP⟩,
    fun ⟨p, hp, hP⟩ ↦ ⟨p.map e.toHom, isAltWalk_map_iso e hM hp, by simpa using hP⟩⟩

section
variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')

theorem isAltPath_congr_iso {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) (u v : V) :
    IsAltPath G' M' (e u) (e v) ↔ IsAltPath G M u v := by
  simpa [IsAltPath] using isAltWalk_congr_iso e hM (fun _ ↦ True)
theorem isEvenAltPath_congr_iso {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) (u v : V) :
    IsEvenAltPath G' M' (e u) (e v) ↔ IsEvenAltPath G M u v :=
  isAltWalk_congr_iso e hM (fun n ↦ Even ((n + 1) / 2))
theorem isOddAltPath_congr_iso {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) (u v : V) :
    IsOddAltPath G' M' (e u) (e v) ↔ IsOddAltPath G M u v :=
  isAltWalk_congr_iso e hM (fun n ↦ Odd ((n + 1) / 2))
private lemma subgraph_map_adj_iff (M : G.Subgraph) (a b : V) :
    M.Adj a b ↔ (M.map e.toHom).Adj (e a) (e b) :=
  ⟨fun h ↦ ⟨a, b, h, rfl, rfl⟩,
    fun ⟨_, _, h, hx, hy⟩ ↦ e.injective hx ▸ e.injective hy ▸ h⟩
@[simp] theorem isAltPath_isoMap_iff (M : G.Subgraph) (u v : V) :
    IsAltPath G' (M.map e.toHom) (e u) (e v) ↔ IsAltPath G M u v :=
  isAltPath_congr_iso e (subgraph_map_adj_iff e M) u v
@[simp] theorem isEvenAltPath_isoMap_iff (M : G.Subgraph) (u v : V) :
    IsEvenAltPath G' (M.map e.toHom) (e u) (e v) ↔ IsEvenAltPath G M u v :=
  isEvenAltPath_congr_iso e (subgraph_map_adj_iff e M) u v
@[simp] theorem isOddAltPath_isoMap_iff (M : G.Subgraph) (u v : V) :
    IsOddAltPath G' (M.map e.toHom) (e u) (e v) ↔ IsOddAltPath G M u v :=
  isOddAltPath_congr_iso e (subgraph_map_adj_iff e M) u v

end

/-- The alternating-path count difference `diff_G(v) = |A⁺_{G,v}| - |A⁻_{G,v}|`. -/
noncomputable def diffVal {V : Type*} [Fintype V] (G : SimpleGraph V) (M : G.Subgraph)
    (v : V) : ℤ := by
  classical
  exact ((Finset.univ.filter fun w ↦ IsEvenAltPath G M v w).card : ℤ) -
    ((Finset.univ.filter fun w ↦ IsOddAltPath G M v w).card : ℤ)

theorem diffVal_def {V : Type*} [Fintype V] (G : SimpleGraph V) (M : G.Subgraph) (v : V) :
    diffVal G M v = ({w : V | IsEvenAltPath G M v w}.ncard : ℤ) -
      ({w : V | IsOddAltPath G M v w}.ncard : ℤ) := by
  classical
  dsimp [diffVal]; rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  congr 1 <;> exact congrArg Nat.cast (congrArg Finset.card (by ext w; simp))

theorem diffVal_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) (M : G.Subgraph)
    (v : V) [DecidablePred (IsEvenAltPath G M v)] [DecidablePred (IsOddAltPath G M v)] :
    diffVal G M v = ((Finset.univ.filter fun w ↦ IsEvenAltPath G M v w).card : ℤ) -
      ((Finset.univ.filter fun w ↦ IsOddAltPath G M v w).card : ℤ) := by
  dsimp [diffVal]; congr

theorem isAcyclic_diffVal_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (M : G.Subgraph) (v : V) [DecidablePred (IsEvenAltPath G M v)]
    [DecidablePred (IsOddAltPath G M v)] :
    diffVal G M v = ∑ w : V,
      if IsEvenAltPath G M v w then (1 : ℤ) else if IsOddAltPath G M v w then -1 else 0 := by
  rw [diffVal_eq_card_filter, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases he : IsEvenAltPath G M v w <;> by_cases ho : IsOddAltPath G M v w
  · exact (isAcyclic_not_isEvenAltPath_and_isOddAltPath hG M v w ⟨he, ho⟩).elim
  · simp [he, ho]
  · simp [he, ho]
  · simp [he, ho]

theorem diffVal_congr_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {M : G.Subgraph} {M' : G'.Subgraph}
    (hM : ∀ a b, M.Adj a b ↔ M'.Adj (e a) (e b)) (v : V) :
    diffVal G' M' (e v) = diffVal G M v := by
  have hev : {w' : W | IsEvenAltPath G' M' (e v) w'} = e '' {w : V | IsEvenAltPath G M v w} := by
    ext w'; exact ⟨fun h ↦ ⟨e.symm w', (isEvenAltPath_congr_iso e hM v _).mp (by simpa using h),
      e.apply_symm_apply w'⟩, fun ⟨w, hw, hwe⟩ ↦ hwe ▸ (isEvenAltPath_congr_iso e hM v w).mpr hw⟩
  have hod : {w' : W | IsOddAltPath G' M' (e v) w'} = e '' {w : V | IsOddAltPath G M v w} := by
    ext w'; exact ⟨fun h ↦ ⟨e.symm w', (isOddAltPath_congr_iso e hM v _).mp (by simpa using h),
      e.apply_symm_apply w'⟩, fun ⟨w, hw, hwe⟩ ↦ hwe ▸ (isOddAltPath_congr_iso e hM v w).mpr hw⟩
  rw [diffVal_def, diffVal_def, hev, hod,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective]

@[simp] theorem diffVal_isoMap {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') (M : G.Subgraph) (v : V) :
    diffVal G' (M.map e.toHom) (e v) = diffVal G M v :=
  diffVal_congr_iso e (subgraph_map_adj_iff e M) v

end AlternatingPaths

/-! ### 3. `qDeg`, Bipartite Matrices, Laplacians, and Vectors -/

section MatricesAndVectors

section QDeg
variable {R S : Type*} [CommRing R]

/-- The $q$-analogue degree `k_q = 1 + (k - 1) q^2`. -/
def qDeg (q : R) (k : ℕ) : R := 1 + ((k : R) - 1) * q ^ 2
theorem qDeg_def (q : R) (k : ℕ) : qDeg q k = 1 + ((k : R) - 1) * q ^ 2 := by rfl
@[simp, grind =] theorem qDeg_one (k : ℕ) : qDeg (1 : R) k = (k : R) := by rw [qDeg_def]; ring
@[simp, grind =] theorem qDeg_of_one (q : R) : qDeg q 1 = 1 := by rw [qDeg_def]; ring
theorem qDeg_zero (q : R) : qDeg q 0 = 1 - q ^ 2 := by rw [qDeg_def]; ring
theorem qDeg_succ (q : R) (k : ℕ) : qDeg q (k + 1) = qDeg q k + q ^ 2 := by
  rw [qDeg_def, qDeg_def, Nat.cast_add, Nat.cast_one]; ring
theorem map_qDeg [CommRing S] (f : R →+* S) (q : R) (k : ℕ) : f (qDeg q k) = qDeg (f q) k := by
  simp [qDeg_def]

end QDeg

section BipartiteMatrices
variable {V W R S : Type*} {m n m' n' : ℕ}

/-- The `m × n` bipartite adjacency matrix of `G` with rows `l` and columns `r`. -/
noncomputable def bipartiteAdjMatrix (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin n) R := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj (l i) (r j) then 1 else 0

@[simp, grind =] theorem bipartiteAdjMatrix_apply_of_adj {G : SimpleGraph V} {l : Fin m → V}
    {r : Fin n → V} [Zero R] [One R] {i : Fin m} {j : Fin n} (h : G.Adj (l i) (r j)) :
    bipartiteAdjMatrix G l r R i j = 1 := by
  classical
  simp [bipartiteAdjMatrix, h]
@[simp, grind =] theorem bipartiteAdjMatrix_apply_of_not_adj {G : SimpleGraph V} {l : Fin m → V}
    {r : Fin n → V} [Zero R] [One R] {i : Fin m} {j : Fin n} (h : ¬G.Adj (l i) (r j)) :
    bipartiteAdjMatrix G l r R i j = 0 := by
  classical
  simp [bipartiteAdjMatrix, h]
theorem bipartiteAdjMatrix_apply (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [Zero R] [One R] [DecidableRel G.Adj] (i : Fin m) (j : Fin n) :
    bipartiteAdjMatrix G l r R i j = if G.Adj (l i) (r j) then 1 else 0 := by
  by_cases h : G.Adj (l i) (r j) <;> simp [h]
theorem bipartiteAdjMatrix_transpose (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [Zero R] [One R] :
    (bipartiteAdjMatrix G l r R)ᵀ = bipartiteAdjMatrix G r l R := by
  ext j i; by_cases h : G.Adj (r j) (l i)
  · simp [h, h.symm]
  · have h' : ¬G.Adj (l i) (r j) := fun hij ↦ h hij.symm; simp [h, h']
theorem bipartiteAdjMatrix_submatrix (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [Zero R] [One R] (σ : Fin m' → Fin m) (τ : Fin n' → Fin n) :
    bipartiteAdjMatrix G (l ∘ σ) (r ∘ τ) R = (bipartiteAdjMatrix G l r R).submatrix σ τ := by
  ext i j; by_cases h : G.Adj (l (σ i)) (r (τ j)) <;> simp [h]
theorem bipartiteAdjMatrix_reindex (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [Zero R] [One R] (σ : Fin m ≃ Fin m) (τ : Fin n ≃ Fin n) :
    bipartiteAdjMatrix G (l ∘ σ) (r ∘ τ) R =
      (bipartiteAdjMatrix G l r R).reindex σ.symm τ.symm :=
  bipartiteAdjMatrix_submatrix G l r R σ τ
theorem bipartiteAdjMatrix_isoMap {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (l : Fin m → V) (r : Fin n → V) (R : Type*) [Zero R] [One R] :
    bipartiteAdjMatrix G' (e ∘ l) (e ∘ r) R = bipartiteAdjMatrix G l r R := by
  ext i j; by_cases h : G.Adj (l i) (r j)
  · simp [h, e.map_rel_iff.mpr h]
  · simp [h, mt e.map_rel_iff.mp h]
theorem bipartiteAdjMatrix_map (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    [Semiring R] [Semiring S] (f : R →+* S) :
    (bipartiteAdjMatrix G l r R).map f = bipartiteAdjMatrix G l r S := by
  ext i j; by_cases h : G.Adj (l i) (r j) <;> simp [h]

/-- The `m × n` bipartite distance matrix of `G` with `(i, j)`-entry `G.dist (l i) (r j)`. -/
noncomputable def bipartiteDistMatrix (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [NatCast R] : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ (G.dist (l i) (r j) : R)

theorem bipartiteDistMatrix_def (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [NatCast R] :
    bipartiteDistMatrix G l r R = Matrix.of fun i j ↦ (G.dist (l i) (r j) : R) := by rfl
@[simp, grind =] theorem bipartiteDistMatrix_apply (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (R : Type*) [NatCast R] (i : Fin m) (j : Fin n) :
    bipartiteDistMatrix G l r R i j = (G.dist (l i) (r j) : R) := by rfl
theorem bipartiteDistMatrix_transpose (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [NatCast R] :
    (bipartiteDistMatrix G l r R)ᵀ = bipartiteDistMatrix G r l R := by
  ext j i; simp [SimpleGraph.dist_comm]
theorem bipartiteDistMatrix_submatrix (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [NatCast R] (σ : Fin m' → Fin m) (τ : Fin n' → Fin n) :
    bipartiteDistMatrix G (l ∘ σ) (r ∘ τ) R = (bipartiteDistMatrix G l r R).submatrix σ τ := by
  ext i j; simp
theorem bipartiteDistMatrix_reindex (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    (R : Type*) [NatCast R] (σ : Fin m ≃ Fin m) (τ : Fin n ≃ Fin n) :
    bipartiteDistMatrix G (l ∘ σ) (r ∘ τ) R =
      (bipartiteDistMatrix G l r R).reindex σ.symm τ.symm :=
  bipartiteDistMatrix_submatrix G l r R σ τ
theorem bipartiteDistMatrix_isoMap {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (l : Fin m → V) (r : Fin n → V) (R : Type*) [NatCast R] :
    bipartiteDistMatrix G' (e ∘ l) (e ∘ r) R = bipartiteDistMatrix G l r R := by
  ext i j; simp [e.dist_eq]
theorem bipartiteDistMatrix_map (G : SimpleGraph V) (l : Fin m → V) (r : Fin n → V)
    [Semiring R] [Semiring S] (f : R →+* S) :
    (bipartiteDistMatrix G l r R).map f = bipartiteDistMatrix G l r S := by ext i j; simp

/-- The `m × n` exponential bipartite distance matrix of `G` with `(i, j)`-entry
`q ^ (G.dist (l i) (r j))`. -/
noncomputable def expBipartiteDistMatrix [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ q ^ G.dist (l i) (r j)

theorem expBipartiteDistMatrix_def [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) :
    expBipartiteDistMatrix G l r q = Matrix.of fun i j ↦ q ^ G.dist (l i) (r j) := by rfl
@[simp, grind =] theorem expBipartiteDistMatrix_apply [Semiring R] (G : SimpleGraph V)
    (l : Fin m → V) (r : Fin n → V) (q : R) (i : Fin m) (j : Fin n) :
    expBipartiteDistMatrix G l r q i j = q ^ G.dist (l i) (r j) := by rfl
@[simp] theorem expBipartiteDistMatrix_one [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) :
    expBipartiteDistMatrix G l r (1 : R) = Matrix.of (fun _ _ ↦ (1 : R)) := by ext i j; simp
theorem expBipartiteDistMatrix_transpose [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) :
    (expBipartiteDistMatrix G l r q)ᵀ = expBipartiteDistMatrix G r l q := by
  ext j i; simp [SimpleGraph.dist_comm]
theorem expBipartiteDistMatrix_submatrix [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (σ : Fin m' → Fin m) (τ : Fin n' → Fin n) :
    expBipartiteDistMatrix G (l ∘ σ) (r ∘ τ) q =
      (expBipartiteDistMatrix G l r q).submatrix σ τ := by ext i j; simp
theorem expBipartiteDistMatrix_reindex [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (σ : Fin m ≃ Fin m) (τ : Fin n ≃ Fin n) :
    expBipartiteDistMatrix G (l ∘ σ) (r ∘ τ) q =
      (expBipartiteDistMatrix G l r q).reindex σ.symm τ.symm :=
  expBipartiteDistMatrix_submatrix G l r q σ τ
theorem expBipartiteDistMatrix_isoMap [Semiring R] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (l : Fin m → V) (r : Fin n → V) (q : R) :
    expBipartiteDistMatrix G' (e ∘ l) (e ∘ r) q = expBipartiteDistMatrix G l r q := by
  ext i j; simp [e.dist_eq]
theorem expBipartiteDistMatrix_map [Semiring R] [Semiring S] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (f : R →+* S) :
    (expBipartiteDistMatrix G l r q).map f = expBipartiteDistMatrix G l r (f q) := by
  ext i j; simp
theorem mapMatrix_expBipartiteDistMatrix [Semiring R] [Semiring S] {p : ℕ} (G : SimpleGraph V)
    (l r : Fin p → V) (q : R) (f : R →+* S) :
    f.mapMatrix (expBipartiteDistMatrix G l r q) = expBipartiteDistMatrix G l r (f q) :=
  expBipartiteDistMatrix_map G l r q f

/-- The `m × n` $q$-bipartite distance matrix of `G` with `(i, j)`-entry
`SimpleGraph.qBracket q (G.dist (l i) (r j))`. -/
noncomputable def qBipartiteDistMatrix [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ SimpleGraph.qBracket q (G.dist (l i) (r j))

theorem qBipartiteDistMatrix_def [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) :
    qBipartiteDistMatrix G l r q =
      Matrix.of fun i j ↦ SimpleGraph.qBracket q (G.dist (l i) (r j)) := by rfl
@[simp, grind =] theorem qBipartiteDistMatrix_apply [Semiring R] (G : SimpleGraph V)
    (l : Fin m → V) (r : Fin n → V) (q : R) (i : Fin m) (j : Fin n) :
    qBipartiteDistMatrix G l r q i j = SimpleGraph.qBracket q (G.dist (l i) (r j)) := by rfl
@[simp] theorem qBipartiteDistMatrix_one [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) : qBipartiteDistMatrix G l r (1 : R) = bipartiteDistMatrix G l r R := by
  ext i j; simp
theorem qBipartiteDistMatrix_transpose [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) :
    (qBipartiteDistMatrix G l r q)ᵀ = qBipartiteDistMatrix G r l q := by
  ext j i; simp [SimpleGraph.dist_comm]
theorem qBipartiteDistMatrix_submatrix [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (σ : Fin m' → Fin m) (τ : Fin n' → Fin n) :
    qBipartiteDistMatrix G (l ∘ σ) (r ∘ τ) q =
      (qBipartiteDistMatrix G l r q).submatrix σ τ := by ext i j; simp
theorem qBipartiteDistMatrix_reindex [Semiring R] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (σ : Fin m ≃ Fin m) (τ : Fin n ≃ Fin n) :
    qBipartiteDistMatrix G (l ∘ σ) (r ∘ τ) q =
      (qBipartiteDistMatrix G l r q).reindex σ.symm τ.symm :=
  qBipartiteDistMatrix_submatrix G l r q σ τ
theorem qBipartiteDistMatrix_isoMap [Semiring R] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (l : Fin m → V) (r : Fin n → V) (q : R) :
    qBipartiteDistMatrix G' (e ∘ l) (e ∘ r) q = qBipartiteDistMatrix G l r q := by
  ext i j; simp [e.dist_eq]
theorem qBipartiteDistMatrix_map [Semiring R] [Semiring S] (G : SimpleGraph V) (l : Fin m → V)
    (r : Fin n → V) (q : R) (f : R →+* S) :
    (qBipartiteDistMatrix G l r q).map f = qBipartiteDistMatrix G l r (f q) := by
  ext i j; simp [SimpleGraph.map_qBracket]
theorem mapMatrix_qBipartiteDistMatrix [Semiring R] [Semiring S] {p : ℕ} (G : SimpleGraph V)
    (l r : Fin p → V) (q : R) (f : R →+* S) :
    f.mapMatrix (qBipartiteDistMatrix G l r q) = qBipartiteDistMatrix G l r (f q) :=
  qBipartiteDistMatrix_map G l r q f

end BipartiteMatrices

section Laplacians
variable {V W R S : Type*} {p : ℕ}

/-- The `p × p` $q$-bipartite Laplacian matrix of `(T, B)` with rows `B.r` and columns `B.l`. -/
noncomputable def qBipartiteLaplacian [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) : Matrix (Fin p) (Fin p) R := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then
      qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l i)).ncard - q ^ 2
    else if IsOddAltPath T B.matching (B.r i) (B.l j) then
      qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard
    else if IsEvenAltPath T B.matching (B.r i) (B.l j) then
      -(qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard)
    else if T.Adj (B.r i) (B.l j) then -q ^ 2
    else 0

/-- The `p × p` bipartite Laplacian matrix of `(T, B)` (the `q = 1` specialization). -/
noncomputable def bipartiteLaplacian (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] : Matrix (Fin p) (Fin p) R :=
  qBipartiteLaplacian T B (1 : R)

theorem bipartiteLaplacian_def (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] : bipartiteLaplacian T B R = qBipartiteLaplacian T B (1 : R) := by rfl
@[simp] theorem qBipartiteLaplacian_one [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) :
    qBipartiteLaplacian T B (1 : R) = bipartiteLaplacian T B R := by rfl
@[simp, grind =] theorem qBipartiteLaplacian_apply_diag [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (i : Fin p) :
    qBipartiteLaplacian T B q i i =
      qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l i)).ncard - q ^ 2 := by
  classical
  simp [qBipartiteLaplacian]
theorem qBipartiteLaplacian_apply_of_odd [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hodd : IsOddAltPath T B.matching (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j =
      qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard := by
  classical
  simp [qBipartiteLaplacian, hne, hodd]
theorem qBipartiteLaplacian_apply_of_even [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hnodd : ¬IsOddAltPath T B.matching (B.r i) (B.l j))
    (hev : IsEvenAltPath T B.matching (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j =
      -(qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard) := by
  classical
  simp [qBipartiteLaplacian, hne, hnodd, hev]
theorem isAcyclic_qBipartiteLaplacian_apply_of_even [CommRing R] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hev : IsEvenAltPath T B.matching (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j =
      -(qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard) :=
  qBipartiteLaplacian_apply_of_even T B q hne
    (fun ho ↦ isAcyclic_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨hev, ho⟩) hev
theorem qBipartiteLaplacian_apply_of_adj_ne [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hnalt : ¬IsAltPath T B.matching (B.r i) (B.l j)) (hadj : T.Adj (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j = -q ^ 2 := by
  classical
  have h1 : ¬IsOddAltPath T B.matching (B.r i) (B.l j) := fun h ↦ hnalt h.isAltPath
  have h2 : ¬IsEvenAltPath T B.matching (B.r i) (B.l j) := fun h ↦ hnalt h.isAltPath
  simp [qBipartiteLaplacian, hne, h1, h2, hadj]
theorem isAcyclic_qBipartiteLaplacian_apply_of_adj_ne [CommRing R] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hadj : T.Adj (B.r i) (B.l j)) : qBipartiteLaplacian T B q i j = -q ^ 2 :=
  qBipartiteLaplacian_apply_of_adj_ne T B q hne
    (isAcyclic_not_isAltPath_of_adj_not_matching hT hadj
      (by simpa [B.matching_adj_r_l] using hne)) hadj
theorem qBipartiteLaplacian_apply_of_else [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {i j : Fin p} (hne : i ≠ j)
    (hnalt : ¬IsAltPath T B.matching (B.r i) (B.l j)) (hnadj : ¬T.Adj (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j = 0 := by
  classical
  have h1 : ¬IsOddAltPath T B.matching (B.r i) (B.l j) := fun h ↦ hnalt h.isAltPath
  have h2 : ¬IsEvenAltPath T B.matching (B.r i) (B.l j) := fun h ↦ hnalt h.isAltPath
  simp [qBipartiteLaplacian, hne, h1, h2, hnadj]
theorem qBipartiteLaplacian_swap [CommRing R] (T : SimpleGraph V) (B : StandardBipartition T p)
    (q : R) : qBipartiteLaplacian T B.swap q = (qBipartiteLaplacian T B q)ᵀ := by
  classical
  ext j i
  simp only [qBipartiteLaplacian, Matrix.transpose_apply, Matrix.of_apply,
    StandardBipartition.swap_r, StandardBipartition.swap_l, StandardBipartition.swap_matching]
  by_cases hji : j = i
  · subst hji; simp [mul_comm]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, hij, ↓reduceIte, isOddAltPath_comm T B.matching (B.l j) (B.r i),
      isEvenAltPath_comm T B.matching (B.l j) (B.r i), adj_comm T (B.l j) (B.r i)]
    split_ifs <;> ring
theorem qBipartiteLaplacian_reindex [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (σ : Fin p ≃ Fin p) :
    qBipartiteLaplacian T (B.reindex σ) q =
      (qBipartiteLaplacian T B q).reindex σ.symm σ.symm := by
  classical
  ext i j; simp [qBipartiteLaplacian, σ.apply_eq_iff_eq]
private lemma ncard_neighborSet_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (v : V) : (G'.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have hs : G'.neighborSet (e v) = e '' G.neighborSet v := by
    ext w; exact ⟨fun hw ↦ ⟨e.symm w, by rwa [mem_neighborSet, ← e.map_rel_iff,
      e.apply_symm_apply], e.apply_symm_apply w⟩, fun ⟨u, hu, huw⟩ ↦ huw ▸ e.map_rel_iff.mpr hu⟩
  rw [hs, Set.ncard_image_of_injective _ e.injective]
theorem qBipartiteLaplacian_isoMap [CommRing R] {T : SimpleGraph V} {T' : SimpleGraph W}
    (e : T ≃g T') (B : StandardBipartition T p) (q : R) :
    qBipartiteLaplacian T' (B.isoMap e) q = qBipartiteLaplacian T B q := by
  classical
  ext i j; simp [qBipartiteLaplacian, ncard_neighborSet_iso e, e.map_rel_iff]
theorem qBipartiteLaplacian_map [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (f : R →+* S) :
    (qBipartiteLaplacian T B q).map f = qBipartiteLaplacian T B (f q) := by
  classical
  ext i j; simp only [qBipartiteLaplacian, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [map_qDeg]
theorem mapMatrix_qBipartiteLaplacian [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (f : R →+* S) :
    f.mapMatrix (qBipartiteLaplacian T B q) = qBipartiteLaplacian T B (f q) :=
  qBipartiteLaplacian_map T B q f

@[simp, grind =] theorem bipartiteLaplacian_apply_diag (T : SimpleGraph V)
    (B : StandardBipartition T p) (R : Type*) [CommRing R] (i : Fin p) :
    bipartiteLaplacian T B R i i =
      ((T.neighborSet (B.r i)).ncard : R) * ((T.neighborSet (B.l i)).ncard : R) - 1 := by
  rw [bipartiteLaplacian_def]; simp
theorem bipartiteLaplacian_apply_of_odd (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] {i j : Fin p} (hne : i ≠ j)
    (hodd : IsOddAltPath T B.matching (B.r i) (B.l j)) :
    bipartiteLaplacian T B R i j =
      ((T.neighborSet (B.r i)).ncard : R) * ((T.neighborSet (B.l j)).ncard : R) := by
  simp [bipartiteLaplacian_def, qBipartiteLaplacian_apply_of_odd T B (1 : R) hne hodd]
theorem isAcyclic_bipartiteLaplacian_apply_of_even {T : SimpleGraph V} (hT : T.IsAcyclic)
    (B : StandardBipartition T p) (R : Type*) [CommRing R] {i j : Fin p} (hne : i ≠ j)
    (hev : IsEvenAltPath T B.matching (B.r i) (B.l j)) :
    bipartiteLaplacian T B R i j =
      -(((T.neighborSet (B.r i)).ncard : R) * ((T.neighborSet (B.l j)).ncard : R)) := by
  simp [bipartiteLaplacian_def, isAcyclic_qBipartiteLaplacian_apply_of_even hT B (1 : R) hne hev]
theorem isAcyclic_bipartiteLaplacian_apply_of_adj_ne {T : SimpleGraph V} (hT : T.IsAcyclic)
    (B : StandardBipartition T p) (R : Type*) [CommRing R] {i j : Fin p} (hne : i ≠ j)
    (hadj : T.Adj (B.r i) (B.l j)) : bipartiteLaplacian T B R i j = -1 := by
  simp [bipartiteLaplacian_def,
    isAcyclic_qBipartiteLaplacian_apply_of_adj_ne hT B (1 : R) hne hadj]
theorem bipartiteLaplacian_apply_of_else (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] {i j : Fin p} (hne : i ≠ j)
    (hnalt : ¬IsAltPath T B.matching (B.r i) (B.l j)) (hnadj : ¬T.Adj (B.r i) (B.l j)) :
    bipartiteLaplacian T B R i j = 0 :=
  qBipartiteLaplacian_apply_of_else T B (1 : R) hne hnalt hnadj
theorem bipartiteLaplacian_swap (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] : bipartiteLaplacian T B.swap R = (bipartiteLaplacian T B R)ᵀ :=
  qBipartiteLaplacian_swap T B (1 : R)
theorem bipartiteLaplacian_reindex (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] (σ : Fin p ≃ Fin p) :
    bipartiteLaplacian T (B.reindex σ) R = (bipartiteLaplacian T B R).reindex σ.symm σ.symm :=
  qBipartiteLaplacian_reindex T B (1 : R) σ
theorem bipartiteLaplacian_isoMap {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T')
    (B : StandardBipartition T p) (R : Type*) [CommRing R] :
    bipartiteLaplacian T' (B.isoMap e) R = bipartiteLaplacian T B R :=
  qBipartiteLaplacian_isoMap e B (1 : R)
theorem bipartiteLaplacian_map [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (f : R →+* S) :
    (bipartiteLaplacian T B R).map f = bipartiteLaplacian T B S := by
  rw [bipartiteLaplacian_def, bipartiteLaplacian_def, qBipartiteLaplacian_map, map_one]

end Laplacians

section SignedDegAndTau
variable {V W R S : Type*} {p : ℕ}

/-- The $q$-signed degree vector `qμ_v : Fin p → R` at `v`. -/
noncomputable def qSignedDegVec [CommRing R] (T : SimpleGraph V) (B : StandardBipartition T p)
    (q : R) (v : V) : Fin p → R := by
  classical
  exact fun i ↦
    let w : V := if v ∈ Set.range B.l then B.r i else B.l i
    if IsOddAltPath T B.matching v w then qDeg q (T.neighborSet w).ncard
    else if IsEvenAltPath T B.matching v w then -qDeg q (T.neighborSet w).ncard
    else 0

/-- The signed degree vector `μ_v : Fin p → R` at `v` (the `q = 1` specialization). -/
noncomputable def signedDegVec (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] (v : V) : Fin p → R := qSignedDegVec T B (1 : R) v

theorem signedDegVec_def (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] (v : V) : signedDegVec T B R v = qSignedDegVec T B (1 : R) v := by rfl
@[simp] theorem qSignedDegVec_one [CommRing R] (T : SimpleGraph V) (B : StandardBipartition T p)
    (v : V) : qSignedDegVec T B (1 : R) v = signedDegVec T B R v := by rfl
theorem qSignedDegVec_apply_of_mem_l [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.l) (i : Fin p)
    [Decidable (IsOddAltPath T B.matching v (B.r i))]
    [Decidable (IsEvenAltPath T B.matching v (B.r i))] :
    qSignedDegVec T B q v i =
      if IsOddAltPath T B.matching v (B.r i) then qDeg q (T.neighborSet (B.r i)).ncard
      else if IsEvenAltPath T B.matching v (B.r i) then -qDeg q (T.neighborSet (B.r i)).ncard
      else 0 := by
  classical
  dsimp [qSignedDegVec]; rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
  by_cases ho : IsOddAltPath T B.matching v (B.r i) <;>
    [simp [ho]; (by_cases he : IsEvenAltPath T B.matching v (B.r i) <;> simp [ho, he])]
theorem qSignedDegVec_apply_of_mem_r [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.r) (i : Fin p)
    [Decidable (IsOddAltPath T B.matching v (B.l i))]
    [Decidable (IsEvenAltPath T B.matching v (B.l i))] :
    qSignedDegVec T B q v i =
      if IsOddAltPath T B.matching v (B.l i) then qDeg q (T.neighborSet (B.l i)).ncard
      else if IsEvenAltPath T B.matching v (B.l i) then -qDeg q (T.neighborSet (B.l i)).ncard
      else 0 := by
  classical
  have hnl : v ∉ Set.range B.l := B.mem_range_r_iff_notMem_range_l.mp hv
  dsimp [qSignedDegVec]; rw [ite_eq_right_iff.mpr fun h ↦ (hnl h).elim]
  by_cases ho : IsOddAltPath T B.matching v (B.l i) <;>
    [simp [ho]; (by_cases he : IsEvenAltPath T B.matching v (B.l i) <;> simp [ho, he])]
theorem qSignedDegVec_apply_of_mem_l_odd [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.l) {i : Fin p}
    (hodd : IsOddAltPath T B.matching v (B.r i)) :
    qSignedDegVec T B q v i = qDeg q (T.neighborSet (B.r i)).ncard := by
  classical
  simp [qSignedDegVec_apply_of_mem_l T B q hv i, hodd]
theorem isAcyclic_qSignedDegVec_apply_of_mem_l_even [CommRing R] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.l)
    {i : Fin p} (hev : IsEvenAltPath T B.matching v (B.r i)) :
    qSignedDegVec T B q v i = -qDeg q (T.neighborSet (B.r i)).ncard := by
  classical
  have ho : ¬IsOddAltPath T B.matching v (B.r i) :=
    fun h ↦ isAcyclic_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨hev, h⟩
  rw [qSignedDegVec_apply_of_mem_l T B q hv i]; simp [ho, hev]
theorem qSignedDegVec_apply_of_mem_l_not_alt [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.l) {i : Fin p}
    (hnalt : ¬IsAltPath T B.matching v (B.r i)) : qSignedDegVec T B q v i = 0 := by
  classical
  have h1 : ¬IsOddAltPath T B.matching v (B.r i) := (hnalt ·.isAltPath)
  have h2 : ¬IsEvenAltPath T B.matching v (B.r i) := (hnalt ·.isAltPath)
  rw [qSignedDegVec_apply_of_mem_l T B q hv i]; simp [h1, h2]
theorem qSignedDegVec_apply_of_mem_r_odd [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.r) {i : Fin p}
    (hodd : IsOddAltPath T B.matching v (B.l i)) :
    qSignedDegVec T B q v i = qDeg q (T.neighborSet (B.l i)).ncard := by
  classical
  simp [qSignedDegVec_apply_of_mem_r T B q hv i, hodd]
theorem isAcyclic_qSignedDegVec_apply_of_mem_r_even [CommRing R] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.r)
    {i : Fin p} (hev : IsEvenAltPath T B.matching v (B.l i)) :
    qSignedDegVec T B q v i = -qDeg q (T.neighborSet (B.l i)).ncard := by
  classical
  have ho : ¬IsOddAltPath T B.matching v (B.l i) :=
    fun h ↦ isAcyclic_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨hev, h⟩
  rw [qSignedDegVec_apply_of_mem_r T B q hv i]; simp [ho, hev]
theorem qSignedDegVec_apply_of_mem_r_not_alt [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) {v : V} (hv : v ∈ Set.range B.r) {i : Fin p}
    (hnalt : ¬IsAltPath T B.matching v (B.l i)) : qSignedDegVec T B q v i = 0 := by
  classical
  have h1 : ¬IsOddAltPath T B.matching v (B.l i) := (hnalt ·.isAltPath)
  have h2 : ¬IsEvenAltPath T B.matching v (B.l i) := (hnalt ·.isAltPath)
  rw [qSignedDegVec_apply_of_mem_r T B q hv i]; simp [h1, h2]
@[simp] theorem qSignedDegVec_swap [CommRing R] (T : SimpleGraph V) (B : StandardBipartition T p)
    (q : R) (v : V) : qSignedDegVec T B.swap q v = qSignedDegVec T B q v := by
  classical
  ext i; rcases B.mem_or_mem v with hv | hv
  · simp [qSignedDegVec_apply_of_mem_r T B.swap q (by simpa using hv) i,
      qSignedDegVec_apply_of_mem_l T B q hv i]
  · simp [qSignedDegVec_apply_of_mem_l T B.swap q (by simpa using hv) i,
      qSignedDegVec_apply_of_mem_r T B q hv i]
theorem qSignedDegVec_reindex [CommRing R] (T : SimpleGraph V) (B : StandardBipartition T p)
    (q : R) (σ : Fin p ≃ Fin p) (v : V) :
    qSignedDegVec T (B.reindex σ) q v = qSignedDegVec T B q v ∘ σ := by
  classical
  ext i; rcases B.mem_or_mem v with hv | hv
  · rw [qSignedDegVec_apply_of_mem_l T (B.reindex σ) q
      ((σ.surjective.range_comp B.l).symm ▸ hv) i, Function.comp_apply,
      qSignedDegVec_apply_of_mem_l T B q hv (σ i)]; simp
  · rw [qSignedDegVec_apply_of_mem_r T (B.reindex σ) q
      ((σ.surjective.range_comp B.r).symm ▸ hv) i, Function.comp_apply,
      qSignedDegVec_apply_of_mem_r T B q hv (σ i)]; simp
theorem qSignedDegVec_isoMap [CommRing R] {T : SimpleGraph V} {T' : SimpleGraph W}
    (e : T ≃g T') (B : StandardBipartition T p) (q : R) (v : V) :
    qSignedDegVec T' (B.isoMap e) q (e v) = qSignedDegVec T B q v := by
  classical
  ext i; rcases B.mem_or_mem v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hl : e (B.l k) ∈ Set.range (B.isoMap e).l := ⟨k, rfl⟩
    rw [qSignedDegVec_apply_of_mem_l T' (B.isoMap e) q hl i,
      qSignedDegVec_apply_of_mem_l T B q (B.l_mem_range_l k) i]; simp [ncard_neighborSet_iso e]
  · have hr : e (B.r k) ∈ Set.range (B.isoMap e).r := ⟨k, rfl⟩
    rw [qSignedDegVec_apply_of_mem_r T' (B.isoMap e) q hr i,
      qSignedDegVec_apply_of_mem_r T B q (B.r_mem_range_r k) i]; simp [ncard_neighborSet_iso e]
theorem map_qSignedDegVec [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (f : R →+* S) (v : V) :
    f ∘ qSignedDegVec T B q v = qSignedDegVec T B (f q) v := by
  classical
  ext i; rcases B.mem_or_mem v with hv | hv
  · rw [Function.comp_apply, qSignedDegVec_apply_of_mem_l T B q hv i,
      qSignedDegVec_apply_of_mem_l T B (f q) hv i]; split_ifs <;> simp [map_qDeg]
  · rw [Function.comp_apply, qSignedDegVec_apply_of_mem_r T B q hv i,
      qSignedDegVec_apply_of_mem_r T B (f q) hv i]; split_ifs <;> simp [map_qDeg]
@[simp] theorem signedDegVec_swap (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] (v : V) : signedDegVec T B.swap R v = signedDegVec T B R v :=
  qSignedDegVec_swap T B (1 : R) v
theorem signedDegVec_reindex (T : SimpleGraph V) (B : StandardBipartition T p) (R : Type*)
    [CommRing R] (σ : Fin p ≃ Fin p) (v : V) :
    signedDegVec T (B.reindex σ) R v = signedDegVec T B R v ∘ σ :=
  qSignedDegVec_reindex T B (1 : R) σ v
theorem signedDegVec_isoMap {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T')
    (B : StandardBipartition T p) (R : Type*) [CommRing R] (v : V) :
    signedDegVec T' (B.isoMap e) R (e v) = signedDegVec T B R v :=
  qSignedDegVec_isoMap e B (1 : R) v
theorem map_signedDegVec [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (f : R →+* S) (v : V) :
    f ∘ signedDegVec T B R v = signedDegVec T B S v := by
  rw [signedDegVec_def, signedDegVec_def, map_qSignedDegVec, map_one]

/-- The vertex weight `τ(v) = 1 - d_T(v)(1 + diff_T(v))`. -/
noncomputable def tauVec [Fintype V] [CommRing R] (T : SimpleGraph V) (M : T.Subgraph)
    (v : V) : R := 1 - ((T.neighborSet v).ncard : R) * (1 + (diffVal T M v : R))

/-- The $q$-vertex weight `τ_q(v) = (1 - d_T(v))(1 + diff_T(v))q^2 - diff_T(v)`. -/
noncomputable def qTauVec [Fintype V] [CommRing R] (T : SimpleGraph V) (M : T.Subgraph) (q : R)
    (v : V) : R :=
  (1 - ((T.neighborSet v).ncard : R)) * (1 + (diffVal T M v : R)) * q ^ 2 - (diffVal T M v : R)

/-- Restriction of `qTauVec` to `B.l`. -/
noncomputable def qTauLeft [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) : Fin p → R := fun i ↦ qTauVec T B.matching q (B.l i)

/-- Restriction of `qTauVec` to `B.r`. -/
noncomputable def qTauRight [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) : Fin p → R := fun i ↦ qTauVec T B.matching q (B.r i)

/-- Restriction of `tauVec` to `B.l`. -/
noncomputable def tauLeft [Fintype V] (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] : Fin p → R := fun i ↦ tauVec T B.matching (B.l i)

/-- Restriction of `tauVec` to `B.r`. -/
noncomputable def tauRight [Fintype V] (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] : Fin p → R := fun i ↦ tauVec T B.matching (B.r i)

theorem tauVec_def [Fintype V] [CommRing R] (T : SimpleGraph V) (M : T.Subgraph) (v : V) :
    (tauVec T M v : R) = 1 - ((T.neighborSet v).ncard : R) * (1 + (diffVal T M v : R)) := by rfl
theorem qTauVec_def [Fintype V] [CommRing R] (T : SimpleGraph V) (M : T.Subgraph) (q : R)
    (v : V) : qTauVec T M q v = (1 - ((T.neighborSet v).ncard : R)) *
      (1 + (diffVal T M v : R)) * q ^ 2 - (diffVal T M v : R) := by rfl
@[simp, grind =] theorem qTauVec_one [Fintype V] [CommRing R] (T : SimpleGraph V)
    (M : T.Subgraph) (v : V) : qTauVec T M (1 : R) v = tauVec T M v := by
  rw [qTauVec_def, tauVec_def]; ring
@[simp, grind =] theorem qTauLeft_apply [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (i : Fin p) :
    qTauLeft T B q i = qTauVec T B.matching q (B.l i) := by rfl
@[simp, grind =] theorem qTauRight_apply [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (i : Fin p) :
    qTauRight T B q i = qTauVec T B.matching q (B.r i) := by rfl
@[simp, grind =] theorem tauLeft_apply [Fintype V] (T : SimpleGraph V)
    (B : StandardBipartition T p) (R : Type*) [CommRing R] (i : Fin p) :
    (tauLeft T B R i : R) = tauVec T B.matching (B.l i) := by rfl
@[simp, grind =] theorem tauRight_apply [Fintype V] (T : SimpleGraph V)
    (B : StandardBipartition T p) (R : Type*) [CommRing R] (i : Fin p) :
    (tauRight T B R i : R) = tauVec T B.matching (B.r i) := by rfl
@[simp] theorem qTauLeft_one [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) : qTauLeft T B (1 : R) = tauLeft T B R := by ext i; simp
@[simp] theorem qTauRight_one [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) : qTauRight T B (1 : R) = tauRight T B R := by ext i; simp
@[simp] theorem qTauLeft_swap [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) : qTauLeft T B.swap q = qTauRight T B q := by
  ext i; simp
@[simp] theorem qTauRight_swap [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) : qTauRight T B.swap q = qTauLeft T B q := by
  ext i; simp
@[simp] theorem tauLeft_swap [Fintype V] (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] : tauLeft T B.swap R = tauRight T B R := by ext i; simp
@[simp] theorem tauRight_swap [Fintype V] (T : SimpleGraph V) (B : StandardBipartition T p)
    (R : Type*) [CommRing R] : tauRight T B.swap R = tauLeft T B R := by ext i; simp
theorem qTauLeft_reindex [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (σ : Fin p ≃ Fin p) :
    qTauLeft T (B.reindex σ) q = qTauLeft T B q ∘ σ := by ext i; simp
theorem qTauRight_reindex [Fintype V] [CommRing R] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (σ : Fin p ≃ Fin p) :
    qTauRight T (B.reindex σ) q = qTauRight T B q ∘ σ := by ext i; simp
theorem qTauVec_isoMap [Fintype V] [Fintype W] [CommRing R] {T : SimpleGraph V}
    {T' : SimpleGraph W} (e : T ≃g T') (M : T.Subgraph) (q : R) (v : V) :
    qTauVec T' (M.map e.toHom) q (e v) = qTauVec T M q v := by
  rw [qTauVec_def, qTauVec_def, ncard_neighborSet_iso e v, diffVal_isoMap]
theorem qTauLeft_isoMap [Fintype V] [Fintype W] [CommRing R] {T : SimpleGraph V}
    {T' : SimpleGraph W} (e : T ≃g T') (B : StandardBipartition T p) (q : R) :
    qTauLeft T' (B.isoMap e) q = qTauLeft T B q := by ext i; simp [qTauVec_isoMap]
theorem qTauRight_isoMap [Fintype V] [Fintype W] [CommRing R] {T : SimpleGraph V}
    {T' : SimpleGraph W} (e : T ≃g T') (B : StandardBipartition T p) (q : R) :
    qTauRight T' (B.isoMap e) q = qTauRight T B q := by ext i; simp [qTauVec_isoMap]
theorem map_qTauVec [Fintype V] [CommRing R] [CommRing S] (T : SimpleGraph V) (M : T.Subgraph)
    (q : R) (f : R →+* S) (v : V) : f (qTauVec T M q v) = qTauVec T M (f q) v := by
  simp [qTauVec_def]
theorem map_qTauLeft [Fintype V] [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (f : R →+* S) :
    f ∘ qTauLeft T B q = qTauLeft T B (f q) := by ext i; simp [map_qTauVec]
theorem map_qTauRight [Fintype V] [CommRing R] [CommRing S] (T : SimpleGraph V)
    (B : StandardBipartition T p) (q : R) (f : R →+* S) :
    f ∘ qTauRight T B q = qTauRight T B (f q) := by ext i; simp [map_qTauVec]

end SignedDegAndTau

end MatricesAndVectors

/-! ### 4. Attaching a $P_2$ (`attachP2`) and Standard Bipartition Extension -/

section AttachP2

/-- Attach a path `P_2` of new vertices `.inr 0` and `.inr 1` to `T` at `v`. -/
def attachP2 {V : Type*} (T : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b => T.Adj a b
    | .inl a, .inr j => a = v ∧ j = 0
    | .inr i, .inl b => i = 0 ∧ b = v
    | .inr i, .inr j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨by
    rintro (a | i) (b | j) h; exacts [h.symm, ⟨h.2, h.1⟩, ⟨h.2, h.1⟩,
      h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)]⟩
  loopless := ⟨by
    rintro (a | i) h; exacts [T.loopless.irrefl a h, by fin_cases i <;> simp at h]⟩

@[simp, grind =] theorem attachP2_adj_inl_inl {V : Type*} (T : SimpleGraph V) (v a b : V) :
    (attachP2 T v).Adj (.inl a) (.inl b) ↔ T.Adj a b := by rfl
@[simp, grind =] theorem attachP2_adj_inl_inr {V : Type*} (T : SimpleGraph V) (v a : V)
    (j : Fin 2) : (attachP2 T v).Adj (.inl a) (.inr j) ↔ a = v ∧ j = 0 := by rfl
@[simp, grind =] theorem attachP2_adj_inr_inl {V : Type*} (T : SimpleGraph V) (v : V)
    (i : Fin 2) (b : V) : (attachP2 T v).Adj (.inr i) (.inl b) ↔ i = 0 ∧ b = v := by rfl
@[simp, grind =] theorem attachP2_adj_inr_inr {V : Type*} (T : SimpleGraph V) (v : V)
    (i j : Fin 2) : (attachP2 T v).Adj (.inr i) (.inr j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  rfl

private lemma liftWalk_of_all_inl {V : Type*} (T : SimpleGraph V) (v : V)
    {x y : V ⊕ Fin 2} (w : (attachP2 T v).Walk x y)
    (hw : ∀ z ∈ w.support, z ∈ Set.range (Sum.inl : V → V ⊕ Fin 2))
    {a b : V} (ha : x = .inl a) (hb : y = .inl b) :
    ∃ q : T.Walk a b, q.map ⟨Sum.inl, fun h ↦ h⟩ = w.copy ha hb := by
  induction w generalizing a with
  | nil => subst ha; cases Sum.inl.inj hb; exact ⟨.nil, rfl⟩
  | @cons _ y₁ _ hadj w ih =>
    subst ha; rcases y₁ with c | j
    · obtain ⟨q, hq⟩ := ih
        (fun u hu ↦ hw u (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ hu)) rfl hb
      subst hb; exact ⟨.cons hadj q, congrArg (Walk.cons hadj) hq⟩
    · exfalso; have hj := hw (.inr j)
        (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ w.start_mem_support); simp at hj

/-- Attaching a `P_2` to a tree produces a tree. -/
theorem attachP2_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    (attachP2 T v).IsTree := by
  classical
  let inlHom : T →g attachP2 T v := ⟨Sum.inl, fun hadj ↦ hadj⟩
  have hreach_v : ∀ x : V ⊕ Fin 2, (attachP2 T v).Reachable x (.inl v) := by
    rintro (a | i); · exact (hT.connected a v).map inlHom
    · fin_cases i
      · exact Adj.reachable (by simp)
      · exact (Adj.reachable (by simp : (attachP2 T v).Adj (.inr 1) (.inr 0))).trans
          (Adj.reachable (by simp))
  refine ⟨⟨fun x y ↦ (hreach_v x).trans (hreach_v y).symm⟩, fun x c hc ↦ ?_⟩
  have h1 : (.inr 1 : V ⊕ Fin 2) ∉ c.support := fun hmem ↦ by
    let c' := c.rotate (.inr 1) hmem; have hc' := hc.rotate hmem
    have heq : ∀ z : V ⊕ Fin 2, (attachP2 T v).Adj (.inr 1) z → z = .inr 0 := by
      rintro (b | j) h <;> [simp at h; (fin_cases j <;> simp_all)]
    exact hc'.snd_ne_penultimate ((heq c'.snd (c'.adj_snd hc'.not_nil)).trans
      (heq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm).symm)
  have h0 : (.inr 0 : V ⊕ Fin 2) ∉ c.support := fun hmem ↦ by
    let c' := c.rotate (.inr 0) hmem; have hc' := hc.rotate hmem
    have h01 : (.inr 1 : V ⊕ Fin 2) ∉ c'.support := fun hm ↦ by
      rw [← List.cons_head_tail c'.support_ne_nil, Walk.head_support] at hm
      rcases List.mem_cons.mp hm with heq | htl
      · simp at heq
      · exact h1 (List.mem_of_mem_tail ((c.support_rotate (.inr 0) hmem).mem_iff.mp htl))
    have hsnd : c'.snd ∈ c'.support :=
      Walk.mem_support_of_adj_toSubgraph (c'.toSubgraph_adj_snd hc'.not_nil).symm
    have hpen : c'.penultimate ∈ c'.support :=
      Walk.mem_support_of_adj_toSubgraph (c'.toSubgraph_adj_penultimate hc'.not_nil)
    have heq : ∀ z, z ∈ c'.support → (attachP2 T v).Adj (.inr 0) z → z = .inl v := by
      rintro (b | j) hzS hadj
      · simp only [attachP2_adj_inr_inl, true_and] at hadj; rw [hadj]
      · fin_cases j <;> [simp at hadj; exact (h01 hzS).elim]
    exact hc'.snd_ne_penultimate ((heq c'.snd hsnd (c'.adj_snd hc'.not_nil)).trans
      (heq c'.penultimate hpen (c'.adj_penultimate hc'.not_nil).symm).symm)
  have hall : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : V → V ⊕ Fin 2) := by
    rintro (a | i) hz; · exact ⟨a, rfl⟩
    · fin_cases i <;> [exact (h0 hz).elim; exact (h1 hz).elim]
  obtain ⟨u₀, hu₀⟩ := hall x c.start_mem_support; subst hu₀
  obtain ⟨q, hq⟩ := liftWalk_of_all_inl T v c hall rfl rfl
  refine hT.isAcyclic q ⟨⟨((hq ▸ hc.isTrail) : (q.map inlHom).IsTrail).of_map, fun hn ↦ ?_⟩, ?_⟩
  · have : (q.map inlHom).Nil := by simpa using hn
    rw [hq] at this; exact hc.not_nil this
  · have hnd : (q.map inlHom).support.tail.Nodup := hq ▸ hc.support_nodup
    rw [Walk.support_map, ← List.map_tail] at hnd; exact List.Nodup.of_map _ hnd

/-- Canonical standard bipartition of `attachP2 T v` extending `B`. -/
noncomputable def attachP2Bipartition {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (B : StandardBipartition T p) (v : V) : StandardBipartition (attachP2 T v) (p + 1) := by
  classical
  let l' : Fin (p + 1) → V ⊕ Fin 2 :=
    Fin.snoc (Sum.inl ∘ B.l) (if v ∈ Set.range B.l then .inr 1 else .inr 0)
  let r' : Fin (p + 1) → V ⊕ Fin 2 :=
    Fin.snoc (Sum.inl ∘ B.r) (if v ∈ Set.range B.l then .inr 0 else .inr 1)
  have hll : l' (Fin.last p) = if v ∈ Set.range B.l then .inr 1 else .inr 0 := Fin.snoc_last _ _
  have hrl : r' (Fin.last p) = if v ∈ Set.range B.l then .inr 0 else .inr 1 := Fin.snoc_last _ _
  have hlc : ∀ i : Fin p, l' i.castSucc = .inl (B.l i) := fun i ↦ Fin.snoc_castSucc _ _ _
  have hrc : ∀ i : Fin p, r' i.castSucc = .inl (B.r i) := fun i ↦ Fin.snoc_castSucc _ _ _
  let inv : V ⊕ Fin 2 → Fin (p + 1) ⊕ Fin (p + 1)
    | .inl x => match B.equiv.symm x with
      | .inl i => .inl i.castSucc | .inr i => .inr i.castSucc
    | .inr 0 => if v ∈ Set.range B.l then .inr (Fin.last p) else .inl (Fin.last p)
    | .inr 1 => if v ∈ Set.range B.l then .inl (Fin.last p) else .inr (Fin.last p)
  have hbij : Function.Bijective (Sum.elim l' r') := by
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun s ↦ ?_, fun x ↦ ?_⟩
    · rcases s with i | i <;> induction i using Fin.lastCases with
      | last => simp only [Sum.elim_inl, Sum.elim_inr, hll, hrl]; split_ifs <;> simp [inv, ‹_›]
      | cast j => simp [hlc, hrc, inv]
    · rcases x with x | i
      · dsimp [inv]; cases hx : B.equiv.symm x with
        | inl i => exact (hlc i).trans (congrArg Sum.inl
            (by simpa [hx] using B.equiv.apply_symm_apply x))
        | inr i => exact (hrc i).trans (congrArg Sum.inl
            (by simpa [hx] using B.equiv.apply_symm_apply x))
      · fin_cases i <;> dsimp [inv] <;> split_ifs with h <;> simp [hll, hrl, h]
  have hml : ∀ x, .inl x ∈ Set.range l' ↔ x ∈ Set.range B.l := fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ by rw [hll] at h; split_ifs at h)
      (fun j h ↦ by rw [hlc] at h; exact ⟨j, Sum.inl.inj h⟩) i hi,
     fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hlc j ▸ hj ▸ rfl⟩⟩
  have hmr : ∀ x, .inl x ∈ Set.range r' ↔ x ∈ Set.range B.r := fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ by rw [hrl] at h; split_ifs at h)
      (fun j h ↦ by rw [hrc] at h; exact ⟨j, Sum.inl.inj h⟩) i hi,
     fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hrc j ▸ hj ▸ rfl⟩⟩
  refine ⟨l', r', hbij, ⟨Set.disjoint_left.mpr ?_, ?_⟩, fun i ↦ ?_⟩
  · rintro (x | i) ⟨a, ha⟩ ⟨b, hb⟩
    · exact Set.disjoint_left.mp B.disjoint_range ((hml x).mp ⟨a, ha⟩) ((hmr x).mp ⟨b, hb⟩)
    · induction a using Fin.lastCases with
      | cast j => simp [hlc] at ha
      | last =>
        induction b using Fin.lastCases with
        | cast k => simp [hrc] at hb
        | last =>
          rw [hll] at ha; rw [hrl] at hb
          by_cases hv : v ∈ Set.range B.l <;> simp [hv] at ha hb <;>
            exact absurd (ha.trans hb.symm) (by simp)
  · rintro (a | i) (b | j) hab
    · rcases B.isBipartiteWith.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨(hml a).mpr ha, (hmr b).mpr hb⟩
      · exact Or.inr ⟨(hmr a).mpr ha, (hml b).mpr hb⟩
    · obtain ⟨rfl, rfl⟩ := (attachP2_adj_inl_inr T v a j).mp hab
      by_cases hv : a ∈ Set.range B.l
      · exact Or.inl ⟨(hml a).mpr hv, ⟨Fin.last p, by simp [hrl, hv]⟩⟩
      · exact Or.inr ⟨(hmr a).mpr (B.mem_range_r_iff_notMem_range_l.mpr hv),
          ⟨Fin.last p, by simp [hll, hv]⟩⟩
    · obtain ⟨rfl, rfl⟩ := (attachP2_adj_inr_inl T v i b).mp hab
      by_cases hv : b ∈ Set.range B.l
      · exact Or.inr ⟨⟨Fin.last p, by simp [hrl, hv]⟩, (hml b).mpr hv⟩
      · exact Or.inl ⟨⟨Fin.last p, by simp [hll, hv]⟩,
          (hmr b).mpr (B.mem_range_r_iff_notMem_range_l.mpr hv)⟩
    · rcases (attachP2_adj_inr_inr T v i j).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        by_cases hv : v ∈ Set.range B.l
      · exact Or.inr ⟨⟨Fin.last p, by simp [hrl, hv]⟩, ⟨Fin.last p, by simp [hll, hv]⟩⟩
      · exact Or.inl ⟨⟨Fin.last p, by simp [hll, hv]⟩, ⟨Fin.last p, by simp [hrl, hv]⟩⟩
      · exact Or.inl ⟨⟨Fin.last p, by simp [hll, hv]⟩, ⟨Fin.last p, by simp [hrl, hv]⟩⟩
      · exact Or.inr ⟨⟨Fin.last p, by simp [hrl, hv]⟩, ⟨Fin.last p, by simp [hll, hv]⟩⟩
  · induction i using Fin.lastCases with
    | last => rw [hll, hrl]; split_ifs <;> simp
    | cast j => rw [hlc, hrc]; exact B.adj_diag j

section
variable {V : Type*} {p : ℕ} {T : SimpleGraph V}

@[simp, grind =] theorem attachP2Bipartition_l_castSucc (B : StandardBipartition T p) (v : V)
    (i : Fin p) : (attachP2Bipartition B v).l i.castSucc = .inl (B.l i) := by
  classical
  simp [attachP2Bipartition, Fin.snoc_castSucc]
@[simp, grind =] theorem attachP2Bipartition_r_castSucc (B : StandardBipartition T p) (v : V)
    (i : Fin p) : (attachP2Bipartition B v).r i.castSucc = .inl (B.r i) := by
  classical
  simp [attachP2Bipartition, Fin.snoc_castSucc]
theorem attachP2Bipartition_l_last_of_mem_l (B : StandardBipartition T p) {v : V}
    (hv : v ∈ Set.range B.l) : (attachP2Bipartition B v).l (Fin.last p) = .inr 1 := by
  classical
  simp [attachP2Bipartition, Fin.snoc_last, hv]
theorem attachP2Bipartition_r_last_of_mem_l (B : StandardBipartition T p) {v : V}
    (hv : v ∈ Set.range B.l) : (attachP2Bipartition B v).r (Fin.last p) = .inr 0 := by
  classical
  simp [attachP2Bipartition, Fin.snoc_last, hv]
theorem attachP2Bipartition_l_last_of_mem_r (B : StandardBipartition T p) {v : V}
    (hv : v ∈ Set.range B.r) : (attachP2Bipartition B v).l (Fin.last p) = .inr 0 := by
  classical
  simp [attachP2Bipartition, Fin.snoc_last, B.mem_range_r_iff_notMem_range_l.mp hv]
theorem attachP2Bipartition_r_last_of_mem_r (B : StandardBipartition T p) {v : V}
    (hv : v ∈ Set.range B.r) : (attachP2Bipartition B v).r (Fin.last p) = .inr 1 := by
  classical
  simp [attachP2Bipartition, Fin.snoc_last, B.mem_range_r_iff_notMem_range_l.mp hv]
@[simp] theorem attachP2Bipartition_swap (B : StandardBipartition T p) (v : V) :
    (attachP2Bipartition B v).swap = attachP2Bipartition B.swap v := by
  ext i <;> induction i using Fin.lastCases with
  | cast j => simp
  | last =>
    rcases B.mem_or_mem v with hv | hv
    · have hvr : v ∈ Set.range B.swap.r := by simpa using hv
      simp only [StandardBipartition.swap_l, StandardBipartition.swap_r,
        attachP2Bipartition_r_last_of_mem_l B hv, attachP2Bipartition_l_last_of_mem_r B.swap hvr,
        attachP2Bipartition_l_last_of_mem_l B hv, attachP2Bipartition_r_last_of_mem_r B.swap hvr]
    · have hvl : v ∈ Set.range B.swap.l := by simpa using hv
      simp only [StandardBipartition.swap_l, StandardBipartition.swap_r,
        attachP2Bipartition_r_last_of_mem_r B hv, attachP2Bipartition_l_last_of_mem_l B.swap hvl,
        attachP2Bipartition_l_last_of_mem_r B hv, attachP2Bipartition_r_last_of_mem_l B.swap hvl]
@[simp] theorem attachP2Bipartition_matching_adj_inr_zero_one (B : StandardBipartition T p)
    (v : V) : (attachP2Bipartition B v).matching.Adj (.inr 0) (.inr 1) := by
  rcases B.mem_or_mem v with hv | hv
  · exact ⟨Fin.last p, Or.inr ⟨(attachP2Bipartition_r_last_of_mem_l B hv).symm,
      (attachP2Bipartition_l_last_of_mem_l B hv).symm⟩⟩
  · exact ⟨Fin.last p, Or.inl ⟨(attachP2Bipartition_l_last_of_mem_r B hv).symm,
      (attachP2Bipartition_r_last_of_mem_r B hv).symm⟩⟩
@[simp] theorem attachP2Bipartition_matching_adj_inr_one_zero (B : StandardBipartition T p)
    (v : V) : (attachP2Bipartition B v).matching.Adj (.inr 1) (.inr 0) :=
  (attachP2Bipartition_matching_adj_inr_zero_one B v).symm
@[simp] theorem attachP2Bipartition_matching_adj_inl_inl (B : StandardBipartition T p)
    (v a b : V) :
    (attachP2Bipartition B v).matching.Adj (.inl a) (.inl b) ↔ B.matching.Adj a b := by
  refine ⟨fun ⟨i, h⟩ ↦ ?_, fun ⟨j, h⟩ ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      exfalso; rcases B.mem_or_mem v with hv | hv <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        simp [attachP2Bipartition_l_last_of_mem_l, attachP2Bipartition_r_last_of_mem_l,
          attachP2Bipartition_l_last_of_mem_r, attachP2Bipartition_r_last_of_mem_r, hv] at h1
    | cast j =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [attachP2Bipartition_l_castSucc, attachP2Bipartition_r_castSucc,
          Sum.inl.injEq] at h1 h2; exact ⟨j, Or.inl ⟨h1, h2⟩⟩
      · simp only [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_castSucc,
          Sum.inl.injEq] at h1 h2; exact ⟨j, Or.inr ⟨h1, h2⟩⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact ⟨j.castSucc, Or.inl ⟨by simp, by simp⟩⟩;
       exact ⟨j.castSucc, Or.inr ⟨by simp, by simp⟩⟩]
@[simp] theorem not_attachP2Bipartition_matching_adj_inl_inr (B : StandardBipartition T p)
    (v a : V) (j : Fin 2) : ¬(attachP2Bipartition B v).matching.Adj (.inl a) (.inr j) := by
  rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> induction i using Fin.lastCases with
  | cast k => simp at h2
  | last =>
    rcases B.mem_or_mem v with hv | hv <;>
      simp [attachP2Bipartition_l_last_of_mem_l, attachP2Bipartition_r_last_of_mem_l,
        attachP2Bipartition_l_last_of_mem_r, attachP2Bipartition_r_last_of_mem_r, hv] at h1
@[simp] theorem not_attachP2Bipartition_matching_adj_inr_inl (B : StandardBipartition T p)
    (v : V) (i : Fin 2) (b : V) : ¬(attachP2Bipartition B v).matching.Adj (.inr i) (.inl b) :=
  fun h ↦ not_attachP2Bipartition_matching_adj_inl_inr B v b i h.symm

end

end AttachP2

end Papers.arxiv_2309_10320
