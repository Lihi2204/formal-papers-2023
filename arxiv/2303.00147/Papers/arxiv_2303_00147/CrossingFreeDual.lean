module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeLeftEdge
public import Papers.arxiv_2303_00147.CrossingFreeTriangulation
public import Papers.arxiv_2303_00147.CrossingFreeTiling
public import Papers.arxiv_2303_00147.CrossingFreeEuler

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Graph Adjacency and Star-Hole Covers

Proves the geometric dual-graph cover lemmas for the exponential upper bound on crossing-free
straight-line graphs:

1. `card_dualAdj_emptyTriangles_le_three`: every empty triangle of a maximal crossing-free graph
   has at most 3 dual-adjacent empty triangles.
2. `exists_dualConnected_cover_star`: when an independent set `I ⊆ P` is deleted from a maximal
   crossing-free graph `E` and the remaining graph is extended to a maximal crossing-free graph `E'`
   on `P \ I`, the neighbor set `N_E(v)` of every vertex `v ∈ I` of degree `≤ 11` is recovered as
   the vertex union of a dual-connected subset `S` of `emptyTriangles A B C (P \ I) E'` of size
   `≤ 165` containing any canonical root triangle `t₀` covering `v`.

## Main definitions

* `dualAdj`: two empty triangles are dual-adjacent if they are distinct and share 2 vertices.
* `IsDualConnected`: reachability from `t₀` inside a subset `S` via `dualAdj` steps.

## Main results

* `card_dualAdj_emptyTriangles_le_three`
* `exists_dualConnected_cover_star`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Two finite sets (triangles) are dual-adjacent if they are distinct and share exactly 2
elements (a common edge). -/
def dualAdj {α : Type*} [DecidableEq α] (t₁ t₂ : Finset α) : Prop :=
  t₁ ≠ t₂ ∧ (t₁ ∩ t₂).card = 2

/-- Defining equivalence for `dualAdj`. -/
theorem dualAdj_iff {α : Type*} [DecidableEq α] {t₁ t₂ : Finset α} :
    dualAdj t₁ t₂ ↔ t₁ ≠ t₂ ∧ (t₁ ∩ t₂).card = 2 := by
  unfold dualAdj; rfl

/-- `IsDualConnected adj t₀ S` asserts that `t₀ ∈ S` and every element of `S` is reachable from
`t₀` by `adj`-steps staying inside `S`. -/
def IsDualConnected {α : Type*} (adj : α → α → Prop) (t₀ : α) (S : Finset α) : Prop :=
  t₀ ∈ S ∧ ∀ t ∈ S, Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ adj x y) t₀ t

/-- Defining equivalence for `IsDualConnected`. -/
theorem isDualConnected_iff {α : Type*} {adj : α → α → Prop} {t₀ : α} {S : Finset α} :
    IsDualConnected adj t₀ S ↔
      t₀ ∈ S ∧ ∀ t ∈ S, Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ adj x y) t₀ t := by
  unfold IsDualConnected; rfl

/-- Every empty triangle `t` of a maximal crossing-free graph `E` has at most 3 dual-adjacent
empty triangles. -/
theorem card_dualAdj_emptyTriangles_le_three {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E)
    {t : Finset (EuclideanSpace ℝ (Fin 2))} [DecidablePred (dualAdj t)]
    (ht : t ∈ emptyTriangles A B C P E) :
    ((emptyTriangles A B C P E).filter (dualAdj t)).card ≤ 3 := by
  classical
  let T := emptyTriangles A B C P E
  let V := enclosedVerts A B C P
  have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht)
  obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp ht'.1
  let Pairs : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := {{a, b}, {b, c}, {c, a}}
  have hPairs_le : Pairs.card ≤ 3 := by
    have h1 := Finset.card_insert_le ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) {{b, c}, {c, a}}
    have h2 := Finset.card_insert_le ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) {{c, a}}
    simp only [Finset.card_singleton] at h2
    exact h1.trans (by omega)
  have hmaps : ∀ t' ∈ T.filter (dualAdj t), t ∩ t' ∈ Pairs := by
    intro t' ht'm
    have hda := (dualAdj_iff.mp (Finset.mem_filter.mp ht'm).2)
    have hsub : t ∩ t' ⊆ {a, b, c} := ht_eq ▸ Finset.inter_subset_left
    obtain ⟨x, y, hxy, hinter⟩ := Finset.card_eq_two.mp hda.2
    have hx : x ∈ ({a, b, c} : Finset _) := hsub (hinter ▸ by simp)
    have hy : y ∈ ({a, b, c} : Finset _) := hsub (hinter ▸ by simp)
    rw [hinter]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [Pairs, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by ext p; simp [or_comm]))
    · exact Or.inl (by ext p; simp [or_comm])
    · exact False.elim (hxy rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by ext p; simp [or_comm]))
    · exact False.elim (hxy rfl)
  have hinj : Set.InjOn (fun t' ↦ t ∩ t') (T.filter (dualAdj t) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)
    have hda1 := dualAdj_iff.mp h1.2
    have hda2 := dualAdj_iff.mp h2.2
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hda1.2
    have hu_t : u ∈ t := (Finset.mem_inter.mp (huv_eq ▸ Finset.mem_insert_self u {v})).1
    have hv_t : v ∈ t :=
      (Finset.mem_inter.mp (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
    have hcard_t : ((t.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv_t⟩),
        Finset.card_erase_of_mem hu_t, ht'.1]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_t
    have ht_uvw : t = {u, v, w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hu_t⟩
      · by_cases hxv : x = v
        · subst hxv; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hv_t⟩
        · have : x ∈ (t.erase u).erase v ↔ x = w := by rw [hw_eq]; simp
          rw [Finset.mem_erase, Finset.mem_erase] at this
          exact ⟨fun hx ↦ Or.inr (Or.inr (this.mp ⟨hxv, hxu, hx⟩)),
            fun h ↦ by rcases h with rfl | rfl | rfl
                       · exact False.elim (hxu rfl)
                       · exact False.elim (hxv rfl)
                       · exact (this.mpr rfl).2.2⟩
    have hget3 : ∀ s ∈ T, u ∈ s → v ∈ s → ∃ z, s = {u, v, z} ∧ z ∈ V ∧ orient2D u v z ≠ 0 := by
      intro s hs hu_s hv_s
      have hs' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp hs)
      have hcs : ((s.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv_s⟩),
          Finset.card_erase_of_mem hu_s, hs'.1]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcs
      have hs_uvz : s = {u, v, z} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxu : x = u
        · subst hxu; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hu_s⟩
        · by_cases hxv : x = v
          · subst hxv; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hv_s⟩
          · have : x ∈ (s.erase u).erase v ↔ x = z := by rw [hz_eq]; simp
            rw [Finset.mem_erase, Finset.mem_erase] at this
            exact ⟨fun hx ↦ Or.inr (Or.inr (this.mp ⟨hxv, hxu, hx⟩)),
              fun h ↦ by rcases h with rfl | rfl | rfl
                         · exact False.elim (hxu rfl)
                         · exact False.elim (hxv rfl)
                         · exact (this.mpr rfl).2.2⟩
      have hcoe : (s : Set _) = {u, v, z} := by rw [hs_uvz]; simp
      have hne0 : orient2D u v z ≠ 0 := by
        have := hs'.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
      exact ⟨z, hs_uvz, hs'.2.1 (by rw [hs_uvz]; simp), hne0⟩
    have hu_1 : u ∈ t₁ := (Finset.mem_inter.mp (huv_eq ▸ Finset.mem_insert_self u {v})).2
    have hv_1 : v ∈ t₁ :=
      (Finset.mem_inter.mp (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    dsimp only at heq
    have hu_2 : u ∈ t₂ := (Finset.mem_inter.mp (heq ▸ huv_eq ▸ Finset.mem_insert_self u {v})).2
    have hv_2 : v ∈ t₂ := (Finset.mem_inter.mp
      (heq ▸ huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    obtain ⟨w₁, ht₁_eq, hw₁V, hw₁_ne⟩ := hget3 t₁ h1.1 hu_1 hv_1
    obtain ⟨w₂, ht₂_eq, hw₂V, hw₂_ne⟩ := hget3 t₂ h2.1 hu_2 hv_2
    have hw_V : w ∈ V := ht'.2.1 (by rw [ht_uvw]; simp)
    have hcoe_t : (t : Set _) = {u, v, w} := by rw [ht_uvw]; simp
    have hw_ne : orient2D u v w ≠ 0 := by
      have := ht'.2.2.1; rwa [hcoe_t, collinear_triple_iff_orient2D_eq_zero] at this
    have huv_E : s(u, v) ∈ E := ht'.2.2.2.1 u hu_t v hv_t huv
    have hvu_E : s(v, u) ∈ E := by rwa [Sym2.eq_swap]
    have hsame_side : ∀ p q z₁ z₂, s(p, q) ∈ E → z₁ ∈ V → z₂ ∈ V →
        0 < orient2D p q z₁ → 0 < orient2D p q z₂ →
        ({p, q, z₁} : Finset _) ∈ T → ({p, q, z₂} : Finset _) ∈ T → z₁ = z₂ := by
      intro p q z₁ z₂ hpq hz₁V hz₂V hpos1 hpos2 ht1 ht2
      obtain ⟨_, _, huniq⟩ := exists_unique_emptyTriangle_on_left_of_edge hmax hpq ⟨z₁, hz₁V, hpos1⟩
      exact (huniq z₁ ⟨hz₁V, hpos1, ht1⟩).trans (huniq z₂ ⟨hz₂V, hpos2, ht2⟩).symm
    have hswap3 : ∀ z, ({u, v, z} : Finset _) = {v, u, z} := fun z ↦ Finset.insert_comm u v {z}
    rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · have hw_pos' : 0 < orient2D v u w := by rw [orient2D_swap_ab]; linarith
      have hw₁_pos : 0 < orient2D u v w₁ := by
        rcases lt_or_gt_of_ne hw₁_ne with hneg | hpos
        · exfalso
          have hpos' : 0 < orient2D v u w₁ := by rw [orient2D_swap_ab]; linarith
          have heqw := hsame_side v u w w₁ hvu_E hw_V hw₁V hw_pos' hpos'
            (hswap3 w ▸ ht_uvw ▸ ht) (hswap3 w₁ ▸ ht₁_eq ▸ h1.1)
          exact hda1.1 (by rw [ht_uvw, ht₁_eq, heqw])
        · exact hpos
      have hw₂_pos : 0 < orient2D u v w₂ := by
        rcases lt_or_gt_of_ne hw₂_ne with hneg | hpos
        · exfalso
          have hpos' : 0 < orient2D v u w₂ := by rw [orient2D_swap_ab]; linarith
          have heqw := hsame_side v u w w₂ hvu_E hw_V hw₂V hw_pos' hpos'
            (hswap3 w ▸ ht_uvw ▸ ht) (hswap3 w₂ ▸ ht₂_eq ▸ h2.1)
          exact hda2.1 (by rw [ht_uvw, ht₂_eq, heqw])
        · exact hpos
      have heq12 := hsame_side u v w₁ w₂ huv_E hw₁V hw₂V hw₁_pos hw₂_pos
        (ht₁_eq ▸ h1.1) (ht₂_eq ▸ h2.1)
      rw [ht₁_eq, ht₂_eq, heq12]
    · have hw₁_pos' : 0 < orient2D v u w₁ := by
        rcases lt_or_gt_of_ne hw₁_ne with hneg | hpos
        · rw [orient2D_swap_ab]; linarith
        · exfalso
          have heqw := hsame_side u v w w₁ huv_E hw_V hw₁V hw_pos hpos
            (ht_uvw ▸ ht) (ht₁_eq ▸ h1.1)
          exact hda1.1 (by rw [ht_uvw, ht₁_eq, heqw])
      have hw₂_pos' : 0 < orient2D v u w₂ := by
        rcases lt_or_gt_of_ne hw₂_ne with hneg | hpos
        · rw [orient2D_swap_ab]; linarith
        · exfalso
          have heqw := hsame_side u v w w₂ huv_E hw_V hw₂V hw_pos hpos
            (ht_uvw ▸ ht) (ht₂_eq ▸ h2.1)
          exact hda2.1 (by rw [ht_uvw, ht₂_eq, heqw])
      have heq12 := hsame_side v u w₁ w₂ hvu_E hw₁V hw₂V hw₁_pos' hw₂_pos'
        (hswap3 w₁ ▸ ht₁_eq ▸ h1.1) (hswap3 w₂ ▸ ht₂_eq ▸ h2.1)
      rw [ht₁_eq, ht₂_eq, heq12]
  exact (Finset.card_le_card_of_injOn (fun t' ↦ t ∩ t') hmaps hinj).trans hPairs_le

/-- Helper: an open set covered by finitely many closures `closure (f i)` and disjoint from every
`f i` must be empty. -/
private theorem empty_of_open_subset_biUnion_closure {ι : Type*} (s : Finset ι)
    (f : ι → Set (EuclideanSpace ℝ (Fin 2))) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_sub : U ⊆ ⋃ i ∈ s, closure (f i))
    (hdisj : ∀ i ∈ s, Disjoint U (f i)) : U = ∅ := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at hU_sub
      exact hU_sub
  | @insert a s ha ih =>
      have hU'_open : IsOpen (U \ closure (f a)) := hU_open.sdiff isClosed_closure
      have hU'_sub : U \ closure (f a) ⊆ ⋃ i ∈ s, closure (f i) := by
        intro x hx
        have hmem := hU_sub hx.1
        simp only [Finset.mem_insert, Set.mem_iUnion] at hmem ⊢
        rcases hmem with ⟨i, rfl | his, hxi⟩
        · exact False.elim (hx.2 hxi)
        · exact ⟨i, his, hxi⟩
      have hU'_disj : ∀ i ∈ s, Disjoint (U \ closure (f a)) (f i) := fun i hi ↦
        (hdisj i (Finset.mem_insert_of_mem hi)).mono_left Set.sdiff_subset
      have hU'_empty := ih hU'_open hU'_sub hU'_disj
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hxU
      have hx_cl : x ∈ closure (f a) := by
        by_contra hnc
        exact Set.notMem_empty x (hU'_empty ▸ ⟨hxU, hnc⟩)
      obtain ⟨y, hyU, hyf⟩ := mem_closure_iff.mp hx_cl U hU_open hxU
      exact Set.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s)) hyU hyf

/-- Helper: given a full cyclic star `L` around `v` (`3 ≤ L.length`, `0 < orient2D v L[i] L[i+1]`),
its union `K_v = ⋃ i, Δ(v, L[i], L[i+1])` contains `v` and every open star spoke
`openSegment ℝ v L[i]` in its interior. -/
private theorem star_interior_contains_center_and_spokes
    {v : EuclideanSpace ℝ (Fin 2)} {L : List (EuclideanSpace ℝ (Fin 2))}
    (hL3 : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length,
      0 < orient2D v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋃ i : Fin L.length, convexHull ℝ
        ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _)
    v ∈ interior K ∧ ∀ i : Fin L.length, openSegment ℝ v (L[i.1]'i.isLt) ⊆ interior K := by
  intro K
  have hL_pos : 0 < L.length := by omega
  have hmem_K : ∀ i : Fin L.length, ∀ y,
      0 ≤ baryWeight v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) y →
      0 ≤ baryWeight (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) v y →
      0 ≤ baryWeight (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) v (L[i.1]'i.isLt) y →
      y ∈ K := fun i y h1 h2 h3 ↦
    Set.mem_iUnion.mpr ⟨i, (mem_convexHull_triple_iff (hpos i).ne').mpr ⟨h1, h2, h3⟩⟩
  -- Part 1: `v ∈ interior K`.
  have hv_int : v ∈ interior K := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋂ i : Fin L.length, {y | 0 < baryWeight v (L[i.1]'i.isLt)
        (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) y}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_baryWeight _ _ _)
    have hv_U : v ∈ U := Set.mem_iInter.mpr fun i ↦ by
      change 0 < baryWeight v _ _ v; rw [baryWeight_self (hpos i).ne']; norm_num
    refine mem_interior.mpr ⟨U, fun y hyU ↦ ?_, hU_open, hv_U⟩
    by_cases hyv : y = v
    · subst hyv
      exact Set.mem_iUnion.mpr ⟨⟨0, hL_pos⟩, subset_convexHull ℝ _ (by simp)⟩
    · -- Find sector `i` with `0 ≤ orient2D v L[i] y ∧ 0 ≤ orient2D v y L[finRotate i]`.
      have hex_sector : ∃ i : Fin L.length,
          0 ≤ orient2D v (L[i.1]'i.isLt) y ∧
          0 ≤ orient2D v y (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) := by
        by_contra hnone; push Not at hnone
        -- Helper: cannot have `∀ i, 0 < orient2D v y' L[i]` for any `y' ≠ v`.
        have hno_all_left : ∀ y' : EuclideanSpace ℝ (Fin 2), y' ≠ v →
            ¬ ∀ i : Fin L.length, 0 < orient2D v y' (L[i.1]'i.isLt) := by
          intro y' hy' hall
          let z₀ : ℂ := toComplex (y' - v)
          have hz₀ : z₀ ≠ 0 := toComplex_sub_ne_zero hy'
          let φ : Fin L.length → ℝ := fun i ↦ (toComplex ((L[i.1]'i.isLt) - v) / z₀).arg
          have hφ_Ioo : ∀ i : Fin L.length, 0 < φ i ∧ φ i < Real.pi := by
            intro i
            have him : 0 < (toComplex ((L[i.1]'i.isLt) - v) / z₀).im :=
              (im_div_toComplex_pos_iff hy').mpr (hall i)
            exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
              fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2,
              Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
          obtain ⟨i₀, _, hi₀_max⟩ :=
            Finset.univ.exists_max_image φ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL_pos⟩⟩)
          let j₀ := finRotate L.length i₀
          have hle : φ j₀ ≤ φ i₀ := hi₀_max j₀ (Finset.mem_univ j₀)
          have hu_ne : L[i₀.1]'i₀.isLt ≠ v := fun h ↦ by
            have := hpos i₀; rw [h, orient2D_self_left] at this; exact lt_irrefl 0 this
          have hw_ne : L[j₀.1]'j₀.isLt ≠ v := fun h ↦ by
            have := hpos i₀; rw [h, orient2D_self_outer] at this; exact lt_irrefl 0 this
          have hq1 : toComplex ((L[i₀.1]'i₀.isLt) - v) / z₀ ≠ 0 :=
            div_ne_zero (toComplex_sub_ne_zero hu_ne) hz₀
          have hq2 : toComplex ((L[j₀.1]'j₀.isLt) - v) / z₀ ≠ 0 :=
            div_ne_zero (toComplex_sub_ne_zero hw_ne) hz₀
          have hdiv_eq : (toComplex ((L[j₀.1]'j₀.isLt) - v) / z₀) /
              (toComplex ((L[i₀.1]'i₀.isLt) - v) / z₀) =
              toComplex ((L[j₀.1]'j₀.isLt) - v) / toComplex ((L[i₀.1]'i₀.isLt) - v) :=
            div_div_div_cancel_right₀ hz₀ _ _
          have him : 0 < ((toComplex ((L[j₀.1]'j₀.isLt) - v) / z₀) /
              (toComplex ((L[i₀.1]'i₀.isLt) - v) / z₀)).im := by
            rw [hdiv_eq]; exact (im_div_toComplex_pos_iff hu_ne).mpr (hpos i₀)
          rcases eq_or_lt_of_le hle with heq | hlt
          · have h1 := (Complex.arg_eq_arg_iff hq1 hq2).mp heq.symm
            have hq_real : (toComplex ((L[j₀.1]'j₀.isLt) - v) / z₀) /
                (toComplex ((L[i₀.1]'i₀.isLt) - v) / z₀) =
                ((‖toComplex ((L[j₀.1]'j₀.isLt) - v) / z₀‖ /
                  ‖toComplex ((L[i₀.1]'i₀.isLt) - v) / z₀‖ : ℝ) : ℂ) := by
              rw [div_eq_iff hq1]; simpa [Complex.ofReal_div] using h1.symm
            rw [hq_real, Complex.ofReal_im] at him; exact lt_irrefl 0 him
          · have hd := (arg_div_eq_of_im_pos hq1 hq2 him).2 hlt
            have hlt_pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
            linarith [(hφ_Ioo i₀).2, (hφ_Ioo j₀).1]
        by_cases hex_nn : ∃ i : Fin L.length, 0 ≤ orient2D v (L[i.1]'i.isLt) y
        · obtain ⟨i₀, hi₀⟩ := hex_nn
          have hall_nn : ∀ m : ℕ, 0 ≤ orient2D v
              (L[((finRotate L.length ^ m) i₀).1]'((finRotate L.length ^ m) i₀).isLt) y := by
            intro m; induction m with
            | zero => simpa using hi₀
            | succ m ihm =>
                have hstep_m := hnone ((finRotate L.length ^ m) i₀) ihm
                rw [orient2D_swap_bc] at hstep_m
                have hrot_pow : (finRotate L.length ^ (m + 1)) i₀ =
                    finRotate L.length ((finRotate L.length ^ m) i₀) := by
                  rw [pow_succ']; rfl
                rw [hrot_pow]; linarith
          have hall_pos : ∀ i : Fin L.length, 0 < orient2D v (L[i.1]'i.isLt) y := by
            intro i
            let d := (i.1 + L.length - i₀.1) % L.length
            have hpow_val : ∀ (n : ℕ) (k : Fin L.length),
                ((finRotate L.length ^ n) k).1 = (k.1 + n) % L.length := by
              intro n; induction n with
              | zero => intro k; simp [Nat.mod_eq_of_lt k.isLt]
              | succ n ihn =>
                  intro k
                  rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq, ihn k,
                    Nat.mod_add_mod, add_assoc]
            have hreach : (finRotate L.length ^ d) i₀ = i := by
              ext; rw [hpow_val]
              have hd_eq : (i₀.1 + d) % L.length = i.1 := by
                dsimp only [d]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : i₀.1 + (i.1 + L.length - i₀.1) = i.1 + L.length := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              exact hd_eq
            have hnn_prev := hall_nn ((i.1 + L.length - 1 + L.length - i₀.1) % L.length)
            have hreach_prev : finRotate L.length
                ((finRotate L.length ^ ((i.1 + L.length - 1 + L.length - i₀.1) % L.length)) i₀) =
                i := by
              ext; rw [finRotate_val_eq, hpow_val]
              have hmod : ((i₀.1 + (i.1 + L.length - 1 + L.length - i₀.1) % L.length) % L.length +
                  1) % L.length =
                  (i₀.1 + (i.1 + L.length - 1 + L.length - i₀.1) + 1) % L.length := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [hmod]
              have : i₀.1 + (i.1 + L.length - 1 + L.length - i₀.1) + 1 = i.1 + 2 * L.length := by
                omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
            have hneg := hnone _ hnn_prev
            rw [hreach_prev, orient2D_swap_bc] at hneg; linarith
          have hy'_ne : (2 : ℝ) • v - y ≠ v := fun h ↦ hyv (eq_of_coord_eq
            (by have := congrArg (fun p ↦ p 0) h; simp at this; linarith)
            (by have := congrArg (fun p ↦ p 1) h; simp at this; linarith)).symm
          exact hno_all_left ((2 : ℝ) • v - y) hy'_ne fun i ↦ by
            have := hall_pos i; rw [orient2D_eq] at this ⊢
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith
        · push Not at hex_nn
          exact hno_all_left y hyv fun i ↦ by
            have := hex_nn i; rw [orient2D_swap_bc]; linarith
      obtain ⟨i, h1, h2⟩ := hex_sector
      have hbw_v : 0 < baryWeight v (L[i.1]'i.isLt)
          (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) y := Set.mem_iInter.mp hyU i
      have hpi := hpos i
      have hbw1 : 0 ≤ baryWeight (L[i.1]'i.isLt)
          (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) v y := by
        rw [baryWeight_eq, ← orient2D_eq]
        exact div_nonneg (by rw [orient2D_eq] at h2 ⊢; linarith)
          (by rw [orient2D_eq] at hpi ⊢; linarith)
      have hbw2 : 0 ≤ baryWeight (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)
          v (L[i.1]'i.isLt) y := by
        rw [baryWeight_eq, ← orient2D_eq]
        exact div_nonneg h1 (by rw [orient2D_eq] at hpi ⊢; linarith)
      exact hmem_K i y hbw_v.le hbw1 hbw2
  -- Part 2: every open spoke `openSegment ℝ v L[i]` lies in `interior K`.
  refine ⟨hv_int, fun i x hx ↦ ?_⟩
  let u := L[i.1]'i.isLt
  let j := (finRotate L.length).symm i
  have hj_rot : finRotate L.length j = i := Equiv.apply_symm_apply _ i
  let w_next := L[(finRotate L.length i).1]'(finRotate L.length i).isLt
  let w_prev := L[j.1]'j.isLt
  have hpos_next : 0 < orient2D v u w_next := hpos i
  have hpos_prev : 0 < orient2D v w_prev u := by
    have := hpos j; rwa [hj_rot] at this
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hx
  have hbw_v_next : 0 < baryWeight v u w_next x := by
    rw [← hteq, baryWeight_lineMap, baryWeight_self hpos_next.ne', baryWeight_second]; linarith
  have hbw_u_next : 0 < baryWeight u w_next v x := by
    have hp : 0 < orient2D u w_next v := by rw [orient2D_eq] at hpos_next ⊢; linarith
    rw [← hteq, baryWeight_lineMap, baryWeight_third, baryWeight_self hp.ne']; linarith
  have hbw_v_prev : 0 < baryWeight v w_prev u x := by
    rw [← hteq, baryWeight_lineMap, baryWeight_self hpos_prev.ne', baryWeight_third]; linarith
  have hbw_u_prev : 0 < baryWeight u v w_prev x := by
    have hp : 0 < orient2D u v w_prev := by rw [orient2D_eq] at hpos_prev ⊢; linarith
    rw [← hteq, baryWeight_lineMap, baryWeight_second, baryWeight_self hp.ne']; linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < baryWeight v u w_next y} ∩ {y | 0 < baryWeight u w_next v y} ∩
    ({y | 0 < baryWeight v w_prev u y} ∩ {y | 0 < baryWeight u v w_prev y})
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_baryWeight _ _ _)).inter
      (isOpen_lt continuous_const (continuous_baryWeight _ _ _))).inter
    ((isOpen_lt continuous_const (continuous_baryWeight _ _ _)).inter
      (isOpen_lt continuous_const (continuous_baryWeight _ _ _)))
  refine mem_interior.mpr ⟨U, fun y hyU ↦ ?_, hU_open,
    ⟨⟨hbw_v_next, hbw_u_next⟩, ⟨hbw_v_prev, hbw_u_prev⟩⟩⟩
  by_cases hor : 0 ≤ orient2D v u y
  · have hbw_w : 0 ≤ baryWeight w_next v u y := by
      rw [baryWeight_eq, ← orient2D_eq]
      exact div_nonneg hor (by rw [orient2D_eq] at hpos_next ⊢; linarith)
    exact hmem_K i y hyU.1.1.le hyU.1.2.le hbw_w
  · push Not at hor
    have hbw_w : 0 ≤ baryWeight w_prev u v y := by
      rw [baryWeight_eq, ← orient2D_eq]
      exact div_nonneg (by rw [orient2D_eq] at hor ⊢; linarith)
        (by rw [orient2D_eq] at hpos_prev ⊢; linarith)
    have hy_mem : y ∈ convexHull ℝ ({v, w_prev, u} : Set _) :=
      (mem_convexHull_triple_iff hpos_prev.ne').mpr ⟨hyU.2.1.le, hbw_w, hyU.2.2.le⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simpa [w_prev, u, hj_rot] using hy_mem

/-- Helper: given an empty triangle `t' ∈ T'` of `E'` that is disjoint in interior from every
boundary segment `segment ℝ L[i] L[finRotate i]` of the star `K` around `v`, if
`(interior (convexHull ℝ t') ∩ K).Nonempty` then `convexHull ℝ t' ⊆ K`. -/
private theorem emptyTriangle_subset_star_of_inter_nonempty
    {v : EuclideanSpace ℝ (Fin 2)} {L : List (EuclideanSpace ℝ (Fin 2))}
    (hL3 : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length,
      0 < orient2D v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt))
    {t' : Finset (EuclideanSpace ℝ (Fin 2))} (ht'_ne : ∃ a b c, t' = {a, b, c} ∧ 0 < orient2D a b c)
    (hbdry_disj : ∀ i : Fin L.length,
      Disjoint (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))))
        (segment ℝ (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)))
    (hinter : (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) ∩
      ⋃ i : Fin L.length, convexHull ℝ
        ({v, L[i.1]'i.isLt,
          L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _)).Nonempty) :
    convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋃ i : Fin L.length, convexHull ℝ
        ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin L.length, convexHull ℝ
      ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _)
  have hK_cl : IsClosed K :=
    isClosed_iUnion_of_finite fun i ↦ by
      have : ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} :
          Set (EuclideanSpace ℝ (Fin 2))) =
          (({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} :
            Finset _) : Set _) := by simp
      rw [this]; exact (isCompact_convexHull_finset _).isClosed
  have hstar_int := star_interior_contains_center_and_spokes hL3 hpos
  obtain ⟨p, hp_int, hp_K⟩ := hinter
  have hint_sub : interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ K := by
    intro q hq_int
    by_contra hq_notK
    let S_τ : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | AffineMap.lineMap p q τ ∈ K}
    have hS_comp : IsCompact S_τ :=
      isCompact_Icc.inter_right (hK_cl.preimage (AffineMap.lineMap_continuous (p := p) (q := q)))
    have hS_ne : S_τ.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, by rwa [AffineMap.lineMap_apply_zero]⟩
    obtain ⟨τ, hτ_mem, hτ_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
    have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦ by
      have hm := hτ_mem.2; rw [h1, AffineMap.lineMap_apply_one] at hm; exact hq_notK hm
    let z := AffineMap.lineMap p q τ
    have hz_int : z ∈ interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ((convex_convexHull ℝ _).interior).segment_subset hp_int hq_int
        (segment_eq_image_lineMap ℝ p q ▸ ⟨τ, hτ_mem.1, rfl⟩)
    -- `z` cannot lie in `interior K`, else we could step slightly beyond `τ` inside `K`!
    have hz_not_intK : z ∉ interior K := fun hz_intK ↦ by
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_intK
      have hcont : Continuous (fun s : ℝ ↦ AffineMap.lineMap p q s) :=
        AffineMap.lineMap_continuous (p := p) (q := q)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont τ ε hε_pos
      let τ' := min 1 (τ + δ / 2)
      have hτ'_gt : τ < τ' := lt_min hτ_lt1 (by linarith)
      have hτ'_Icc : τ' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ_mem.1.1], min_le_left _ _⟩
      have hdist : dist τ' τ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : τ' ≤ τ + δ / 2 := min_le_right _ _
        linarith
      have hmem' : AffineMap.lineMap p q τ' ∈ K :=
        interior_subset (hball (hδ τ' hdist))
      have hle : τ' ≤ τ := hτ_max ⟨hτ'_Icc, hmem'⟩
      linarith
    obtain ⟨i, hz_i⟩ := Set.mem_iUnion.mp hτ_mem.2
    let u := L[i.1]'i.isLt
    let w := L[(finRotate L.length i).1]'(finRotate L.length i).isLt
    have hbw := (mem_convexHull_triple_iff (hpos i).ne').mp hz_i
    have hrec := baryWeight_reconstruct (hpos i).ne' z
    have hsum := baryWeight_sum (hpos i).ne' z
    by_cases hbv : baryWeight v u w z = 0
    · -- `z ∈ segment ℝ u w`, impossible since `z ∈ interior t'` and `hbdry_disj i`!
      rw [hbv, zero_smul, zero_add] at hrec; rw [hbv, zero_add] at hsum
      have hz_seg : z ∈ segment ℝ u w := ⟨_, _, hbw.2.1, hbw.2.2, hsum, hrec⟩
      exact Set.disjoint_left.mp (hbdry_disj i) hz_int hz_seg
    · by_cases hbu : baryWeight u w v z = 0
      · by_cases hbw0 : baryWeight w v u z = 0
        · -- `z = v ∈ interior K`!
          rw [hbu, hbw0, zero_smul, zero_smul, add_zero, add_zero] at hrec
          rw [hbu, hbw0, add_zero, add_zero] at hsum
          have hzv : z = v := by rw [← hrec, hsum, one_smul]
          exact hz_not_intK (hzv ▸ hstar_int.1)
        · -- `z ∈ openSegment ℝ v w ⊆ interior K`!
          have hv0 : 0 < baryWeight v u w z := lt_of_le_of_ne hbw.1 (Ne.symm hbv)
          have hw0 : 0 < baryWeight w v u z := lt_of_le_of_ne hbw.2.2 (Ne.symm hbw0)
          rw [hbu, zero_smul, add_zero] at hrec; rw [hbu, add_zero] at hsum
          have hz_open : z ∈ openSegment ℝ v w := ⟨_, _, hv0, hw0, hsum, hrec⟩
          exact hz_not_intK (hstar_int.2 (finRotate L.length i) hz_open)
      · by_cases hbw0 : baryWeight w v u z = 0
        · -- `z ∈ openSegment ℝ v u ⊆ interior K`!
          have hv0 : 0 < baryWeight v u w z := lt_of_le_of_ne hbw.1 (Ne.symm hbv)
          have hu0 : 0 < baryWeight u w v z := lt_of_le_of_ne hbw.2.1 (Ne.symm hbu)
          rw [hbw0, zero_smul, add_zero] at hrec; rw [hbw0, add_zero] at hsum
          have hz_open : z ∈ openSegment ℝ v u := ⟨_, _, hv0, hu0, hsum, hrec⟩
          exact hz_not_intK (hstar_int.2 i hz_open)
        · -- `z ∈ interior Δ(v, u, w) ⊆ interior K`!
          have hz_int_i : z ∈ interior (convexHull ℝ ({v, u, w} : Set _)) :=
            (mem_interior_convexHull_triple_iff (hpos i).ne').mpr
              ⟨lt_of_le_of_ne hbw.1 (Ne.symm hbv), lt_of_le_of_ne hbw.2.1 (Ne.symm hbu),
                lt_of_le_of_ne hbw.2.2 (Ne.symm hbw0)⟩
          exact hz_not_intK (interior_mono (Set.subset_iUnion
            (fun j : Fin L.length ↦ convexHull ℝ
              ({v, L[j.1]'j.isLt, L[(finRotate L.length j).1]'(finRotate L.length j).isLt} : Set _))
            i) hz_int_i)
  obtain ⟨a, b, c, ht'_eq, habc_pos⟩ := ht'_ne
  have hcoe : (t' : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by rw [ht'_eq]; simp
  have hcl : closure (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))))) =
      convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hcoe]
    have htri := isSimplePolygonList_triple habc_pos.ne'
    have hcl0 := htri.closure_polygonInterior
    rw [polygonFilledHull_triple_eq_convexHull habc_pos.ne'] at hcl0
    have hint0 : polygonInterior [a, b, c] = interior (convexHull ℝ ({a, b, c} : Set _)) := by
      rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull habc_pos.ne']
    rw [← hint0]; exact hcl0
  exact hcl ▸ closure_minimal hint_sub hK_cl

/-- Helper: ray-stepping contradiction inside a dual-connected component `C₀ ⊆ T'_in` of a star `K`
around `v`: if `v ∈ U₀ = ⋃ t ∈ C₀, convexHull ℝ t` and `y ∈ interior t_* \ U₀` (`t_* ∈ T'_in`)
lies in `Δ_i ⊆ K` and avoids all rays `v → w` (`w ∈ V'`), derive `False`. -/
private theorem not_avoid_ray_exit_component
    {A B C v y : EuclideanSpace ℝ (Fin 2)}
    {P' : Finset (EuclideanSpace ℝ (Fin 2))} {E' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    {T'_in C₀ : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hmax' : IsMaxCF A B C P' E')
    (hC₀_sub : C₀ ⊆ T'_in)
    (hT'_sub : T'_in ⊆ emptyTriangles A B C P' E')
    (hT'_in_mem : ∀ t ∈ emptyTriangles A B C P' E',
      (interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) ∩ K).Nonempty → t ∈ T'_in)
    (hC₀_closed : ∀ t ∈ C₀, ∀ t' ∈ T'_in, dualAdj t t' → t' ∈ C₀)
    (hv_U₀ : v ∈ ⋃ t ∈ C₀, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))
    (hy_int_ABC : y ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hy_notU₀ : y ∉ ⋃ t ∈ C₀, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))
    (hseg_K : segment ℝ v y ⊆ K)
    (hy_avoid : ∀ w ∈ enclosedVerts A B C P', orient2D v w y ≠ 0) : False := by
  classical
  let V' := enclosedVerts A B C P'
  let T' := emptyTriangles A B C P' E'
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ t ∈ C₀, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))
  have hU₀_cl : IsClosed U₀ :=
    C₀.finite_toSet.isClosed_biUnion fun t _ ↦ (isCompact_convexHull_finset t).isClosed
  let K_τ : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | AffineMap.lineMap v y τ ∈ U₀}
  have hK_comp : IsCompact K_τ :=
    isCompact_Icc.inter_right (hU₀_cl.preimage (AffineMap.lineMap_continuous (p := v) (q := y)))
  have hK_ne : K_τ.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, by rwa [AffineMap.lineMap_apply_zero]⟩
  obtain ⟨τ, hτ_mem, hτ_max⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
  have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦ by
    have hm := hτ_mem.2; rw [h1, AffineMap.lineMap_apply_one] at hm; exact hy_notU₀ hm
  obtain ⟨z, hz_eq⟩ : ∃ z, z = AffineMap.lineMap v y τ := ⟨_, rfl⟩
  have hz_U₀ : z ∈ U₀ := hz_eq.symm ▸ hτ_mem.2
  simp only [U₀, Set.mem_iUnion] at hz_U₀
  obtain ⟨t, ht_C₀, hz_t⟩ := hz_U₀
  have ht_T' : t ∈ T' := hT'_sub (hC₀_sub ht_C₀)
  have ht_spec := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T')
  obtain ⟨a, b, c, _, _, _, ht_eq⟩ := Finset.card_eq_three.mp ht_spec.1
  have hcoe_t : (t : Set _) = {a, b, c} := by rw [ht_eq]; simp
  have habc_ne : orient2D a b c ≠ 0 := by
    have := ht_spec.2.2.1; rwa [hcoe_t, collinear_triple_iff_orient2D_eq_zero] at this
  have hex_pos : ∃ u w₁ w₂ : EuclideanSpace ℝ (Fin 2), t = {u, w₁, w₂} ∧ 0 < orient2D u w₁ w₂ := by
    rcases lt_or_gt_of_ne habc_ne with hneg | hpos
    · exact ⟨a, c, b, by rw [ht_eq]; ext p; simp; tauto, by rw [orient2D_swap_bc]; linarith⟩
    · exact ⟨a, b, c, ht_eq, hpos⟩
  obtain ⟨u, w₁, w₂, ht_uvw, huvw_pos⟩ := hex_pos
  have hcoe_uvw : (t : Set _) = {u, w₁, w₂} := by rw [ht_uvw]; simp
  rw [hcoe_uvw] at hz_t
  have hz_bw := (mem_convexHull_triple_iff huvw_pos.ne').mp hz_t
  -- Helper: given `s ∈ T'` with `z ∈ Δ(p, q, r)` and an interior entry along `z → y`, find
  -- `τ' ∈ (τ, 1)` with `lineMap v y τ' ∈ interior Δ(p, q, r)`.
  have hex_step_int : ∀ p q r, 0 < orient2D p q r → z ∈ convexHull ℝ ({p, q, r} : Set _) →
      (0 < baryWeight p q r z ∨ 0 < baryWeight p q r y) →
      (0 < baryWeight q r p z ∨ 0 < baryWeight q r p y) →
      (0 < baryWeight r p q z ∨ 0 < baryWeight r p q y) →
      ∃ τ' : ℝ, τ < τ' ∧ τ' ∈ Set.Icc (0 : ℝ) 1 ∧
        AffineMap.lineMap v y τ' ∈ interior (convexHull ℝ ({p, q, r} : Set _)) := by
    intro p q r hpqr hz_s h1 h2 h3
    have hbw_z := (mem_convexHull_triple_iff hpqr.ne').mp hz_s
    let M := |baryWeight p q r y - baryWeight p q r z| +
      |baryWeight q r p y - baryWeight q r p z| +
      |baryWeight r p q y - baryWeight r p q z| + 1
    have hM_pos : 0 < M := by positivity
    let d1 := if 0 < baryWeight p q r z then baryWeight p q r z / (2 * M) else 1
    let d2 := if 0 < baryWeight q r p z then baryWeight q r p z / (2 * M) else 1
    let d3 := if 0 < baryWeight r p q z then baryWeight r p q z / (2 * M) else 1
    have hd1 : 0 < d1 := by
      dsimp only [d1]; split_ifs with h
      · exact div_pos h (by positivity)
      · norm_num
    have hd2 : 0 < d2 := by
      dsimp only [d2]; split_ifs with h
      · exact div_pos h (by positivity)
      · norm_num
    have hd3 : 0 < d3 := by
      dsimp only [d3]; split_ifs with h
      · exact div_pos h (by positivity)
      · norm_num
    let η := min (1 / 2) (min d1 (min d2 d3))
    have hη0 : 0 < η := lt_min (by norm_num) (lt_min hd1 (lt_min hd2 hd3))
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hb1 : 0 < (1 - η) * baryWeight p q r z + η * baryWeight p q r y := by
      by_cases hz0 : 0 < baryWeight p q r z
      · have hle : η ≤ baryWeight p q r z / (2 * M) := by
          have hd : d1 = baryWeight p q r z / (2 * M) := by
            dsimp only [d1]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq hd
        have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
        have habs := neg_abs_le (baryWeight p q r y - baryWeight p q r z)
        have hMge : |baryWeight p q r y - baryWeight p q r z| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (baryWeight q r p y - baryWeight q r p z),
            abs_nonneg (baryWeight r p q y - baryWeight r p q z)]
        nlinarith only [hη0, hz0, hmul, habs, hMge]
      · have hze : baryWeight p q r z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.1
        have hypos := h1.resolve_left hz0
        rw [hze]; nlinarith only [hη0, hypos]
    have hb2 : 0 < (1 - η) * baryWeight q r p z + η * baryWeight q r p y := by
      by_cases hz0 : 0 < baryWeight q r p z
      · have hle : η ≤ baryWeight q r p z / (2 * M) := by
          have hd : d2 = baryWeight q r p z / (2 * M) := by
            dsimp only [d2]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
          exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq hd
        have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
        have habs := neg_abs_le (baryWeight q r p y - baryWeight q r p z)
        have hMge : |baryWeight q r p y - baryWeight q r p z| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (baryWeight p q r y - baryWeight p q r z),
            abs_nonneg (baryWeight r p q y - baryWeight r p q z)]
        nlinarith only [hη0, hz0, hmul, habs, hMge]
      · have hze : baryWeight q r p z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.2.1
        have hypos := h2.resolve_left hz0
        rw [hze]; nlinarith only [hη0, hypos]
    have hb3 : 0 < (1 - η) * baryWeight r p q z + η * baryWeight r p q y := by
      by_cases hz0 : 0 < baryWeight r p q z
      · have hle : η ≤ baryWeight r p q z / (2 * M) := by
          have hd : d3 = baryWeight r p q z / (2 * M) := by
            dsimp only [d3]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
          exact ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))).trans_eq hd
        have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
        have habs := neg_abs_le (baryWeight r p q y - baryWeight r p q z)
        have hMge : |baryWeight r p q y - baryWeight r p q z| ≤ M := by
          dsimp only [M]; linarith [abs_nonneg (baryWeight p q r y - baryWeight p q r z),
            abs_nonneg (baryWeight q r p y - baryWeight q r p z)]
        nlinarith only [hη0, hz0, hmul, habs, hMge]
      · have hze : baryWeight r p q z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.2.2
        have hypos := h3.resolve_left hz0
        rw [hze]; nlinarith only [hη0, hypos]
    let τ' := τ + η * (1 - τ)
    have hlin_eq : AffineMap.lineMap v y τ' = AffineMap.lineMap z y η := by
      rw [hz_eq]
      apply eq_of_coord_eq <;>
      · simp only [τ', AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
    refine ⟨τ', by dsimp only [τ']; nlinarith only [hη0, hτ_lt1],
      ⟨by dsimp only [τ']; nlinarith only [hτ_mem.1.1, hη0, hτ_lt1],
        by dsimp only [τ']; nlinarith only [hη1, hτ_lt1]⟩, ?_⟩
    rw [hlin_eq, mem_interior_convexHull_triple_iff hpqr.ne']
    exact ⟨(baryWeight_lineMap p q r z y η).symm ▸ hb1,
      (baryWeight_lineMap q r p z y η).symm ▸ hb2,
      (baryWeight_lineMap r p q z y η).symm ▸ hb3⟩
  have hno_step_t : ∀ p q r, t = {p, q, r} → 0 < orient2D p q r →
      z ∈ convexHull ℝ ({p, q, r} : Set _) →
      (0 < baryWeight p q r z ∨ 0 < baryWeight p q r y) →
      (0 < baryWeight q r p z ∨ 0 < baryWeight q r p y) →
      (0 < baryWeight r p q z ∨ 0 < baryWeight r p q y) → False := by
    intro p q r hteq hpqr hzs h1 h2 h3
    obtain ⟨τ', hgt, hIcc, hint⟩ := hex_step_int p q r hpqr hzs h1 h2 h3
    have hcoe : (t : Set _) = {p, q, r} := by rw [hteq]; simp
    have hmem : AffineMap.lineMap v y τ' ∈ U₀ :=
      Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht_C₀, hcoe.symm ▸ interior_subset hint⟩⟩
    have hle : τ' ≤ τ := hτ_max ⟨hIcc, hmem⟩
    linarith
  have hz_notV' : z ∉ V' := fun hzV ↦ by
    apply hy_avoid z hzV
    rw [hz_eq, orient2D_eq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hex_edge : ∃ p q r, t = {p, q, r} ∧ 0 < orient2D p q r ∧ z ∈ openSegment ℝ p q ∧
      0 < baryWeight p q r z ∧ 0 < baryWeight q r p z ∧ baryWeight r p q z = 0 := by
    have hnot_all : ¬ (0 < baryWeight u w₁ w₂ z ∧ 0 < baryWeight w₁ w₂ u z ∧
        0 < baryWeight w₂ u w₁ z) := fun hall ↦
      hno_step_t u w₁ w₂ ht_uvw huvw_pos hz_t
        (Or.inl hall.1) (Or.inl hall.2.1) (Or.inl hall.2.2)
    have hrec := baryWeight_reconstruct huvw_pos.ne' z
    have hsum := baryWeight_sum huvw_pos.ne' z
    have hzu : z ≠ u := fun h ↦ hz_notV' (h ▸ ht_spec.2.1 (by rw [ht_uvw]; simp))
    have hzw1 : z ≠ w₁ := fun h ↦ hz_notV' (h ▸ ht_spec.2.1 (by rw [ht_uvw]; simp))
    have hzw2 : z ≠ w₂ := fun h ↦ hz_notV' (h ▸ ht_spec.2.1 (by rw [ht_uvw]; simp))
    by_cases h1 : baryWeight w₂ u w₁ z = 0
    · have hbu : 0 < baryWeight u w₁ w₂ z := lt_of_le_of_ne hz_bw.1 fun h0 ↦ hzw1 (by
        rw [← h0, h1, zero_smul, zero_smul, zero_add, add_zero] at hrec
        rw [← h0, h1, zero_add, add_zero] at hsum; rw [← hrec, hsum, one_smul])
      have hbw1 : 0 < baryWeight w₁ w₂ u z := lt_of_le_of_ne hz_bw.2.1 fun h0 ↦ hzu (by
        rw [← h0, h1, zero_smul, zero_smul, add_zero, add_zero] at hrec
        rw [← h0, h1, add_zero, add_zero] at hsum; rw [← hrec, hsum, one_smul])
      rw [h1, zero_smul, add_zero] at hrec; rw [h1, add_zero] at hsum
      exact ⟨u, w₁, w₂, ht_uvw, huvw_pos, ⟨_, _, hbu, hbw1, hsum, hrec⟩, hbu, hbw1, h1⟩
    · by_cases h2 : baryWeight u w₁ w₂ z = 0
      · have hbw1 : 0 < baryWeight w₁ w₂ u z := lt_of_le_of_ne hz_bw.2.1 fun h0 ↦ hzw2 (by
          rw [h2, ← h0, zero_smul, zero_smul, zero_add, zero_add] at hrec
          rw [h2, ← h0, zero_add, zero_add] at hsum; rw [← hrec, hsum, one_smul])
        have hbw2 : 0 < baryWeight w₂ u w₁ z := lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)
        rw [h2, zero_smul, zero_add] at hrec; rw [h2, zero_add] at hsum
        refine ⟨w₁, w₂, u, by rw [ht_uvw]; ext p; simp; tauto,
          by rw [orient2D_eq] at huvw_pos ⊢; linarith, ⟨_, _, hbw1, hbw2, hsum, hrec⟩,
          hbw1, hbw2, h2⟩
      · have h3 : baryWeight w₁ w₂ u z = 0 := by
          by_contra h3
          exact hnot_all ⟨lt_of_le_of_ne hz_bw.1 (Ne.symm h2),
            lt_of_le_of_ne hz_bw.2.1 (Ne.symm h3), lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)⟩
        have hbu : 0 < baryWeight u w₁ w₂ z := lt_of_le_of_ne hz_bw.1 (Ne.symm h2)
        have hbw2 : 0 < baryWeight w₂ u w₁ z := lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)
        rw [h3, zero_smul, add_zero] at hrec; rw [h3, add_zero] at hsum
        refine ⟨w₂, u, w₁, by rw [ht_uvw]; ext p; simp; tauto,
          by rw [orient2D_eq] at huvw_pos ⊢; linarith,
          ⟨_, _, hbw2, hbu, by linarith, by rw [add_comm]; exact hrec⟩, hbw2, hbu, h3⟩
  obtain ⟨p, q, r, ht_pqr, hpqr, hz_pq, hzp, hzq, _⟩ := hex_edge
  have hpV : p ∈ V' := ht_spec.2.1 (by rw [ht_pqr]; simp)
  have hpq_ne : p ≠ q := fun h ↦ by rw [h, orient2D_self_left] at hpqr; exact lt_irrefl 0 hpqr
  have hy_right : 0 < orient2D q p y := by
    have hnot_pos : ¬ 0 < orient2D p q y := by
      intro hypos
      have hrpq : 0 < orient2D r p q := by rw [orient2D_eq] at hpqr ⊢; linarith
      have hby : 0 < baryWeight r p q y := by
        rw [baryWeight_eq, ← orient2D_eq]; exact div_pos hypos hrpq
      exact hno_step_t p q r ht_pqr hpqr
        (by rw [← hcoe_uvw, ht_pqr] at hz_t; simpa using hz_t)
        (Or.inl hzp) (Or.inl hzq) (Or.inr hby)
    have hne0 : orient2D p q y ≠ 0 := by
      intro h0
      rw [openSegment_eq_image_lineMap] at hz_pq
      rcases hz_pq with ⟨α, ⟨_, _⟩, hαeq⟩
      apply hy_avoid p hpV
      have h1 : orient2D p q z = 0 := by
        rw [← hαeq, orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
      have h2 : orient2D p q v = 0 := by
        rw [hz_eq, orient2D_lineMap_right, h0, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by linarith)
      rw [orient2D_eq] at h0 h2 ⊢
      have hdx_or_dy : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
        by_contra h'; push Not at h'
        exact hpq_ne (eq_of_coord_eq (by linarith) (by linarith)).symm
      rcases hdx_or_dy with hdx | hdy
      · apply mul_left_cancel₀ hdx; rw [mul_zero]
        linear_combination (y 0 - p 0) * h2 - (v 0 - p 0) * h0
      · apply mul_left_cancel₀ hdy; rw [mul_zero]
        linear_combination (y 1 - p 1) * h2 - (v 1 - p 1) * h0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · rw [orient2D_swap_ab]; linarith
    · exact False.elim (hnot_pos hgt)
  have hex_left_qp : ∃ v' ∈ V', 0 < orient2D q p v' := by
    by_contra hall; push Not at hall
    have hA : orient2D q p A ≤ 0 := hall A (mem_enclosedVerts_iff.mpr (Or.inl rfl))
    have hB : orient2D q p B ≤ 0 := hall B (mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)))
    have hC : orient2D q p C ≤ 0 :=
      hall C (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hbw := (mem_interior_convexHull_triple_iff hABC.ne').mp hy_int_ABC
    have hlin := orient2D_right_affine_comb q p A B C (baryWeight_sum hABC.ne' y)
    rw [baryWeight_reconstruct hABC.ne' y] at hlin
    nlinarith only [hy_right, hbw.1, hbw.2.1, hbw.2.2, hA, hB, hC, hlin]
  have hqp_E' : s(q, p) ∈ E' :=
    ht_spec.2.2.2.1 q (by rw [ht_pqr]; simp) p (by rw [ht_pqr]; simp) hpq_ne.symm
  obtain ⟨r', ⟨_, hqpr', ht'_T'⟩, _⟩ :=
    exists_unique_emptyTriangle_on_left_of_edge hmax' hqp_E' hex_left_qp
  -- Show `dualAdj t {q, p, r'}`!
  have hdual : dualAdj t {q, p, r'} := by
    rw [dualAdj_iff]
    have hrr' : r ≠ r' := fun h ↦ by
      rw [← h, orient2D_swap_ab] at hqpr'; linarith
    have hr'_not : r' ∉ t := by
      rw [ht_pqr]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ by rw [h, orient2D_self_right] at hqpr'; exact lt_irrefl 0 hqpr',
        fun h ↦ by rw [h, orient2D_self_outer] at hqpr'; exact lt_irrefl 0 hqpr', hrr'.symm⟩
    have hne : t ≠ {q, p, r'} := fun h ↦ hr'_not (h ▸ by simp)
    have hinter : t ∩ {q, p, r'} = {q, p} := by
      ext x; simp only [Finset.mem_inter, ht_pqr, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
        · rcases h2 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr h2
          · exact False.elim (hrr' h2)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    exact ⟨hne, by rw [hinter, Finset.card_pair hpq_ne.symm]⟩
  -- Step into `interior Δ(q, p, r')`, which also lies on `segment ℝ v y ⊆ K`!
  have hz_qp : z ∈ openSegment ℝ q p := openSegment_symm ℝ p q ▸ hz_pq
  rw [openSegment_eq_image_lineMap] at hz_qp
  rcases hz_qp with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
  have hr'qp : 0 < orient2D r' q p := by rw [orient2D_eq] at hqpr' ⊢; linarith
  have hpr'q : 0 < orient2D p r' q := by rw [orient2D_eq] at hqpr' ⊢; linarith
  have hzq' : 0 < baryWeight q p r' z := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_self hqpr'.ne', baryWeight_second]; linarith
  have hzp' : 0 < baryWeight p r' q z := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_third, baryWeight_self hpr'q.ne']; linarith
  have hzr' : baryWeight r' q p z = 0 := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
  have hyr' : 0 < baryWeight r' q p y := by
    rw [baryWeight_eq, ← orient2D_eq]; exact div_pos hy_right hr'qp
  have hz_t' : z ∈ convexHull ℝ ({q, p, r'} : Set _) :=
    (mem_convexHull_triple_iff hqpr'.ne').mpr ⟨hzq'.le, hzp'.le, hzr'.ge⟩
  obtain ⟨τ', hgt, hIcc, hint⟩ := hex_step_int q p r' hqpr' hz_t'
    (Or.inl hzq') (Or.inl hzp') (Or.inr hyr')
  have hmem_K : AffineMap.lineMap v y τ' ∈ K :=
    hseg_K (segment_eq_image_lineMap ℝ v y ▸ ⟨τ', hIcc, rfl⟩)
  have hcoe' : (({q, p, r'} : Finset _) : Set _) = {q, p, r'} := by simp
  have ht'_in : ({q, p, r'} : Finset _) ∈ T'_in :=
    hT'_in_mem {q, p, r'} ht'_T' ⟨AffineMap.lineMap v y τ', hcoe'.symm ▸ hint, hmem_K⟩
  have ht'_C₀ : ({q, p, r'} : Finset _) ∈ C₀ := hC₀_closed t ht_C₀ {q, p, r'} ht'_in hdual
  have hmem_U₀ : AffineMap.lineMap v y τ' ∈ U₀ :=
    Set.mem_iUnion.mpr ⟨{q, p, r'}, Set.mem_iUnion.mpr ⟨ht'_C₀, hcoe'.symm ▸ interior_subset hint⟩⟩
  have hle : τ' ≤ τ := hτ_max ⟨hIcc, hmem_U₀⟩
  linarith

/-- **Star-Hole Dual Cover Theorem**: Let `E` be a maximal crossing-free graph on `P ∪ {A, B, C}`,
let `I ⊆ P` be an independent set in `E`, and let `E'` be a maximal crossing-free graph on
`(P \ I) ∪ {A, B, C}` containing all edges of `E` not incident to `I`. Then for every `v ∈ I` of
degree `≤ 11` in `E` and every empty triangle `t₀` of `E'` covering `v`, there exists a
dual-connected subset `S ⊆ emptyTriangles A B C (P \ I) E'` of cardinality `≤ 165` containing `t₀`
whose vertex union equals `{u ∈ enclosedVerts A B C (P \ I) | s(v, u) ∈ E}`. -/
theorem exists_dualConnected_cover_star {A B C : EuclideanSpace ℝ (Fin 2)}
    {P I : Finset (EuclideanSpace ℝ (Fin 2))}
    {E E' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E)
    (hI_sub : I ⊆ P)
    (hI_indep : ∀ u ∈ I, ∀ w ∈ I, s(u, w) ∉ E)
    (hmax' : IsMaxCF A B C (P \ I) E')
    (hE₀_sub : E.filter (fun e ↦ ∀ w ∈ I, w ∉ e) ⊆ E')
    {v : EuclideanSpace ℝ (Fin 2)} (hvI : v ∈ I)
    (hdeg_v : ((enclosedVerts A B C P).filter (fun u ↦ s(v, u) ∈ E)).card ≤ 11)
    {t₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht₀_T' : t₀ ∈ emptyTriangles A B C (P \ I) E')
    (hv_t₀ : v ∈ convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ S ∈ (emptyTriangles A B C (P \ I) E').powerset,
      S.card ≤ 165 ∧
      IsDualConnected dualAdj t₀ S ∧
      S.biUnion id = (enclosedVerts A B C (P \ I)).filter (fun u ↦ s(v, u) ∈ E) := by
  classical
  let V := enclosedVerts A B C P
  let V' := enclosedVerts A B C (P \ I)
  let T' := emptyTriangles A B C (P \ I) E'
  have hvP : v ∈ P := hI_sub hvI
  have hA_notP : A ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP A h)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
  have hB_notP : B ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP B h)
    rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
  have hC_notP : C ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP C h)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
  have hv_notV' : v ∉ V' := fun hvV' ↦ by
    rcases mem_enclosedVerts_iff.mp hvV' with rfl | rfl | rfl | hp
    · exact hA_notP hvP
    · exact hB_notP hvP
    · exact hC_notP hvP
    · exact (Finset.mem_sdiff.mp hp).2 hvI
  have hV'_sub_V : V' ⊆ V := fun x hx ↦ by
    rcases mem_enclosedVerts_iff.mp hx with rfl | rfl | rfl | hp
    · exact mem_enclosedVerts_iff.mpr (Or.inl rfl)
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl))
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hp).1)))
  have hP'_int : ∀ p ∈ P \ I, p ∈ interior (convexHull ℝ ({A, B, C} : Set _)) :=
    fun p hp ↦ hP p (Finset.mem_sdiff.mp hp).1
  -- Cyclic star `L` around `v` in `E`.
  obtain ⟨L, hL3, hL_nd, hL_mem, hstep, _, _⟩ :=
    exists_cyclic_neighbors_interior hABC hP hmax hvP
  have hN_eq : V'.filter (fun u ↦ s(v, u) ∈ E) = V.filter (fun u ↦ s(v, u) ∈ E) := by
    ext u; simp only [Finset.mem_filter]
    refine ⟨fun h ↦ ⟨hV'_sub_V h.1, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
    rcases mem_enclosedVerts_iff.mp h.1 with rfl | rfl | rfl | hp
    · exact mem_enclosedVerts_iff.mpr (Or.inl rfl)
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl))
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · refine mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hp, ?_⟩))))
      exact fun huI ↦ hI_indep v hvI u huI h.2
  have hL_toFinset : L.toFinset = V'.filter (fun u ↦ s(v, u) ∈ E) := by
    ext u; rw [List.mem_toFinset, hL_mem, hN_eq, Finset.mem_filter]
    have hcf := isCrossingFreeGraph_iff.mp (isMaxCF_iff.mp hmax).1
    exact ⟨fun h ↦ ⟨(mem_allPairs_iff.mp (hcf.1 h)).2.1, h⟩, fun h ↦ h.2⟩
  have hL_notI : ∀ u ∈ L, u ∉ I := fun u hu huI ↦ hI_indep v hvI u huI ((hL_mem u).mp hu)
  -- Every boundary edge `s(L[i], L[finRotate i])` lies in `E₀ ⊆ E'`.
  have hbdry_E' : ∀ i : Fin L.length,
      s(L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt) ∈ E' := by
    intro i
    have ht_spec := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp (hstep i).2)
    have hne : L[i.1]'i.isLt ≠ L[(finRotate L.length i).1]'(finRotate L.length i).isLt := fun h ↦ by
      have hp := (hstep i).1; rw [h, orient2D_self_right] at hp; exact lt_irrefl 0 hp
    have heE : s(L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt) ∈ E :=
      ht_spec.2.2.2.1 _ (by simp) _ (by simp) hne
    refine hE₀_sub (Finset.mem_filter.mpr ⟨heE, fun w hwI hwe ↦ ?_⟩)
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact hL_notI _ (List.getElem_mem _) hwI
    · exact hL_notI _ (List.getElem_mem _) hwI
  -- Define star region `K` and the interior-meeting subset `T'_in`.
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ i : Fin L.length, convexHull ℝ
      ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _)
  let T'_in : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    T'.filter (fun t' ↦
      (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) ∩ K).Nonempty)
  -- Helper: every `t' ∈ T'` is positively oriented and disjoint in interior from boundary edges.
  have ht'_props : ∀ t' ∈ T',
      (∃ a b c, t' = {a, b, c} ∧ 0 < orient2D a b c) ∧
      (∀ i : Fin L.length,
        Disjoint (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))))
          (segment ℝ (L[i.1]'i.isLt)
            (L[(finRotate L.length i).1]'(finRotate L.length i).isLt))) := by
    intro t' ht'
    have hs := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht')
    obtain ⟨a, b, c, _, _, _, hteq⟩ := Finset.card_eq_three.mp hs.1
    have hcoe : (t' : Set _) = {a, b, c} := by rw [hteq]; simp
    have hne0 : orient2D a b c ≠ 0 := by
      have := hs.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
    have hex_pos : ∃ p q r, t' = {p, q, r} ∧ 0 < orient2D p q r := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · exact ⟨a, c, b, by rw [hteq]; ext p; simp; tauto, by rw [orient2D_swap_bc]; linarith⟩
      · exact ⟨a, b, c, hteq, hpos⟩
    refine ⟨hex_pos, fun i ↦ Set.disjoint_left.mpr fun x hx_int hx_seg ↦ ?_⟩
    have hdisj_open := hs.2.2.2.2.2 _ _ (hbdry_E' i)
    have hmem_V' : ∀ u ∈ L, u ∈ V' := fun u hu ↦
      (Finset.mem_filter.mp (hL_toFinset ▸ List.mem_toFinset.mpr hu)).1
    have hnot_int_V' : ∀ w ∈ V', w ∉ interior (convexHull ℝ (t' : Set _)) := by
      intro w hwV' hw_int
      have hw_t' : w ∈ t' := hs.2.2.2.2.1 w hwV' (interior_subset hw_int)
      obtain ⟨p, q, r, htp, hpqr⟩ := hex_pos
      have hcp : (t' : Set _) = {p, q, r} := by rw [htp]; simp
      rw [hcp, mem_interior_convexHull_triple_iff hpqr.ne'] at hw_int
      rw [htp] at hw_t'; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_t'
      rcases hw_t' with rfl | rfl | rfl
      · rw [baryWeight_third] at hw_int; exact lt_irrefl 0 hw_int.2.1
      · rw [baryWeight_second] at hw_int; exact lt_irrefl 0 hw_int.1
      · rw [baryWeight_third] at hw_int; exact lt_irrefl 0 hw_int.1
    rw [segment_eq_image_lineMap] at hx_seg
    obtain ⟨s, ⟨hs0, hs1⟩, hseq⟩ := hx_seg
    rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
    · rw [AffineMap.lineMap_apply_zero] at hseq
      exact hnot_int_V' _ (hmem_V' _ (List.getElem_mem _)) (hseq ▸ hx_int)
    · rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
      · rw [AffineMap.lineMap_apply_one] at hseq
        exact hnot_int_V' _ (hmem_V' _ (List.getElem_mem _)) (hseq ▸ hx_int)
      · have hx_open : x ∈ openSegment ℝ (L[i.1]'i.isLt)
            (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) := by
          rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0_pos, hs1_lt⟩, hseq⟩
        exact Set.disjoint_left.mp hdisj_open hx_open hx_int
  -- Every `t' ∈ T'_in` satisfies `convexHull ℝ t' ⊆ K` and `t' ⊆ L.toFinset`.
  have hsub_K : ∀ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
    intro t' ht'
    have hm := Finset.mem_filter.mp ht'
    have hp := ht'_props t' hm.1
    exact emptyTriangle_subset_star_of_inter_nonempty hL3 (fun i ↦ (hstep i).1) hp.1 hp.2 hm.2
  have hsub_L : ∀ t' ∈ T'_in, t' ⊆ L.toFinset := by
    intro t' ht' w hwt'
    have hm := Finset.mem_filter.mp ht'
    have hs := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp hm.1)
    have hwV' : w ∈ V' := hs.2.1 hwt'
    have hwK : w ∈ K := hsub_K t' ht' (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwt'))
    obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwK
    have hsi := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp (hstep i).2)
    have hcoe : (({v, L[i.1]'i.isLt,
        L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Finset _) : Set _) =
        {v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} := by simp
    have hw_tri : w ∈ ({v, L[i.1]'i.isLt,
        L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Finset _) :=
      hsi.2.2.2.2.1 w (hV'_sub_V hwV') (hcoe ▸ hwi)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tri
    rcases hw_tri with rfl | rfl | rfl
    · exact False.elim (hv_notV' hwV')
    · exact List.mem_toFinset.mpr (List.getElem_mem _)
    · exact List.mem_toFinset.mpr (List.getElem_mem _)
  -- Cardinality bound: `T'_in.card ≤ 165`.
  have hcard_T'_in : T'_in.card ≤ 165 := by
    have hsub_pow : T'_in ⊆ L.toFinset.powersetCard 3 := by
      intro t' ht'
      have hs := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp (Finset.mem_filter.mp ht').1)
      exact Finset.mem_powersetCard.mpr ⟨hsub_L t' ht', hs.1⟩
    have hle1 := (Finset.card_le_card hsub_pow).trans_eq (Finset.card_powersetCard 3 L.toFinset)
    have hLcard : L.toFinset.card ≤ 11 := by rw [hL_toFinset, hN_eq]; exact hdeg_v
    exact hle1.trans ((Nat.choose_le_choose 3 hLcard).trans (by decide))
  -- `K ⊆ ⋃ t' ∈ T'_in, convexHull ℝ t'`, hence `T'_in.biUnion id = L.toFinset`!
  have hK_cov : K ⊆ ⋃ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcl_tri : ∀ t' ∈ T',
        closure (interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))))) =
          convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro t' ht'
      obtain ⟨a, b, c, hteq, hp⟩ := (ht'_props t' ht').1
      have hcoe : (t' : Set _) = {a, b, c} := by rw [hteq]; simp
      rw [hcoe]
      have htri := isSimplePolygonList_triple hp.ne'
      have hcl0 := htri.closure_polygonInterior
      rw [polygonFilledHull_triple_eq_convexHull hp.ne'] at hcl0
      have hint0 : polygonInterior [a, b, c] = interior (convexHull ℝ ({a, b, c} : Set _)) := by
        rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull hp.ne']
      rw [← hint0]; exact hcl0
    have hK_sub_ABC : K ⊆ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      refine convexHull_min ?_ (convex_convexHull ℝ _) hxi
      intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have hV_sub_ABC : ∀ w ∈ V, w ∈ convexHull ℝ ({A, B, C} : Set _) := fun w hw ↦ by
        rcases mem_enclosedVerts_iff.mp hw with rfl | rfl | rfl | hwp
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact interior_subset (hP w hwp)
      have hsi := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp (hstep i).2)
      rcases hp with h | h | h <;> rw [h] <;> exact hV_sub_ABC _ (hsi.2.1 (by simp))
    have hint_K_cov : interior K ⊆
        ⋃ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hU_cl : IsClosed (⋃ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) :=
        T'_in.finite_toSet.isClosed_biUnion fun t' _ ↦ (isCompact_convexHull_finset t').isClosed
      have hdiff_empty :
          interior K \ (⋃ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
        refine empty_of_open_subset_biUnion_closure (T' \ T'_in)
          (fun t' ↦ interior (convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))))
          (isOpen_interior.sdiff hU_cl) ?_ ?_
        · intro x hx
          have hx_ABC : x ∈ convexHull ℝ ({A, B, C} : Set _) := hK_sub_ABC (interior_subset hx.1)
          rw [← union_emptyTriangles_eq_convexHull hABC hP'_int hmax'] at hx_ABC
          simp only [Set.mem_iUnion] at hx_ABC ⊢
          obtain ⟨t', ht'_T', hxt'⟩ := hx_ABC
          have hnt : t' ∉ T'_in := fun htin ↦
            hx.2 (Set.mem_iUnion.mpr ⟨t', Set.mem_iUnion.mpr ⟨htin, hxt'⟩⟩)
          exact ⟨t', Finset.mem_sdiff.mpr ⟨ht'_T', hnt⟩, (hcl_tri t' ht'_T').symm ▸ hxt'⟩
        · intro t' ht'
          refine Set.disjoint_left.mpr fun x hxU hxt' ↦ ?_
          have hnt := (Finset.mem_sdiff.mp ht').2
          exact hnt (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp ht').1, ⟨x, hxt', interior_subset hxU.1⟩⟩)
      exact Set.sdiff_eq_empty.mp hdiff_empty
    have hK_eq_cl : K ⊆ closure (interior K) := by
      intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      have htri := isSimplePolygonList_triple (hstep i).1.ne'
      have hcl0 := htri.closure_polygonInterior
      rw [polygonFilledHull_triple_eq_convexHull (hstep i).1.ne'] at hcl0
      have hint0 : polygonInterior [v, L[i.1]'i.isLt,
          L[(finRotate L.length i).1]'(finRotate L.length i).isLt] =
          interior (convexHull ℝ ({v, L[i.1]'i.isLt,
            L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _)) := by
        rw [← htri.interior_polygonFilledHull,
          polygonFilledHull_triple_eq_convexHull (hstep i).1.ne']
      rw [← hcl0, hint0] at hxi
      exact closure_mono (interior_mono (Set.subset_iUnion
        (fun j : Fin L.length ↦ convexHull ℝ
          ({v, L[j.1]'j.isLt, L[(finRotate L.length j).1]'(finRotate L.length j).isLt} : Set _))
        i)) hxi
    have hU_cl : IsClosed (⋃ t' ∈ T'_in, convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 2)))) :=
      T'_in.finite_toSet.isClosed_biUnion fun t' _ ↦ (isCompact_convexHull_finset t').isClosed
    exact hK_eq_cl.trans (closure_minimal hint_K_cov hU_cl)
  have hbiUnion_eq : T'_in.biUnion id = V'.filter (fun u ↦ s(v, u) ∈ E) := by
    rw [← hL_toFinset]
    refine Finset.Subset.antisymm ?_ ?_
    · intro w hw
      obtain ⟨t', ht', hwt'⟩ := Finset.mem_biUnion.mp hw
      exact hsub_L t' ht' hwt'
    · intro u hu
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
      have huK : u ∈ K := Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, subset_convexHull ℝ _ (by
        rw [← hk_eq]; simp)⟩
      obtain ⟨t', ht'⟩ := Set.mem_iUnion.mp (hK_cov huK)
      obtain ⟨ht'_in, hut'⟩ := Set.mem_iUnion.mp ht'
      have hs := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp (Finset.mem_filter.mp ht'_in).1)
      have huV' : u ∈ V' := (Finset.mem_filter.mp (hL_toFinset ▸ hu)).1
      exact Finset.mem_biUnion.mpr ⟨t', ht'_in, hs.2.2.2.2.1 u huV' hut'⟩
  -- `t₀ ∈ T'_in` since `v ∈ interior K` and `v ∈ convexHull ℝ t₀ = closure (interior t₀)`!
  have ht₀_in : t₀ ∈ T'_in := by
    refine Finset.mem_filter.mpr ⟨ht₀_T', ?_⟩
    have hv_intK : v ∈ interior K := (star_interior_contains_center_and_spokes hL3
      (fun i ↦ (hstep i).1)).1
    obtain ⟨a, b, c, ht₀_eq, habc_pos⟩ := (ht'_props t₀ ht₀_T').1
    have hcoe : (t₀ : Set _) = {a, b, c} := by rw [ht₀_eq]; simp
    have hcl0 : closure (interior (convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 2))))) =
        convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hcoe]
      have htri := isSimplePolygonList_triple habc_pos.ne'
      have hc := htri.closure_polygonInterior
      rw [polygonFilledHull_triple_eq_convexHull habc_pos.ne'] at hc
      have hi : polygonInterior [a, b, c] = interior (convexHull ℝ ({a, b, c} : Set _)) := by
        rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull habc_pos.ne']
      rw [← hi]; exact hc
    rw [← hcl0] at hv_t₀
    obtain ⟨y, hy_intK, hy_int0⟩ := mem_closure_iff.mp hv_t₀ (interior K) isOpen_interior hv_intK
    exact ⟨y, hy_int0, interior_subset hy_intK⟩
  -- `T'_in` is dual-connected from `t₀`!
  have hconn : IsDualConnected dualAdj t₀ T'_in := by
    rw [isDualConnected_iff]
    refine ⟨ht₀_in, ?_⟩
    let C₀ : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
      T'_in.filter (fun t ↦ Relation.ReflTransGen
        (fun x y ↦ x ∈ T'_in ∧ y ∈ T'_in ∧ dualAdj x y) t₀ t)
    have ht₀_C₀ : t₀ ∈ C₀ := Finset.mem_filter.mpr ⟨ht₀_in, Relation.ReflTransGen.refl⟩
    have hC₀_sub : C₀ ⊆ T'_in := Finset.filter_subset _ _
    have hC₀_closed : ∀ t ∈ C₀, ∀ t' ∈ T'_in, dualAdj t t' → t' ∈ C₀ := by
      intro t ht t' ht' hda
      have hm := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht', hm.2.tail ⟨hm.1, ht', hda⟩⟩
    intro t_star ht_star_in
    by_contra hnot_reach
    have ht_star_notC₀ : t_star ∉ C₀ := fun h ↦ hnot_reach (Finset.mem_filter.mp h).2
    -- Pick `x ∈ interior t_star` and perturb on parabola to avoid all lines `v → w` (`w ∈ V'`).
    have ht_star_T' : t_star ∈ T' := (Finset.mem_filter.mp ht_star_in).1
    obtain ⟨a, b, c, hteq, habc_pos⟩ := (ht'_props t_star ht_star_T').1
    have hcoe : (t_star : Set _) = {a, b, c} := by rw [hteq]; simp
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hx_int : x ∈ interior (convexHull ℝ (t_star : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hcoe, mem_interior_convexHull_triple_iff habc_pos.ne']
      have h1 : baryWeight a b c x = 1 / 3 := by
        dsimp only [x]; rw [baryWeight_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hne : orient2D a b c ≠ 0 := habc_pos.ne'
        rw [orient2D_eq] at hne ⊢; field_simp [hne]; ring
      have h2 : baryWeight b c a x = 1 / 3 := by
        dsimp only [x]; rw [baryWeight_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hne : orient2D b c a ≠ 0 := by rw [orient2D_eq] at habc_pos ⊢; linarith
        rw [orient2D_eq] at hne ⊢; field_simp [hne]; ring
      have h3 : baryWeight c a b x = 1 / 3 := by linarith [baryWeight_sum habc_pos.ne' x]
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x + !₂[s, s ^ 2]
    have hBad_fin : (⋃ w ∈ V', {s : ℝ | orient2D v w (γ s) = 0}).Finite := by
      refine V'.finite_toSet.biUnion fun w hw ↦ ?_
      have hw_ne : w ≠ v := fun h ↦ hv_notV' (h ▸ hw)
      have hab : (w 0 - v 0) ≠ 0 ∨ -(w 1 - v 1) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hw_ne (eq_of_coord_eq (by linarith) (by linarith))
      have heq : {s : ℝ | orient2D v w (γ s) = 0} =
          {s : ℝ | (w 0 - v 0) * s ^ 2 + (-(w 1 - v 1)) * s + orient2D v w x = 0} := by
        ext s
        change orient2D v w (γ s) = 0 ↔
          (w 0 - v 0) * s ^ 2 + (-(w 1 - v 1)) * s + orient2D v w x = 0
        simp only [γ, orient2D_eq, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h <;> linarith
      rw [heq]
      -- Quadratic with nonzero leading or linear term has finitely many roots.
      by_cases ha : w 0 - v 0 = 0
      · have hb : -(w 1 - v 1) ≠ 0 := hab.resolve_left (not_not.mpr ha)
        have hb' : w 1 - v 1 ≠ 0 := neg_ne_zero.mp hb
        refine (Set.finite_singleton (orient2D v w x / (w 1 - v 1))).subset fun s hs ↦ ?_
        change (w 0 - v 0) * s ^ 2 + -(w 1 - v 1) * s + orient2D v w x = 0 at hs
        rw [ha, zero_mul, zero_add] at hs
        simp only [Set.mem_singleton_iff]
        field_simp [hb']; linarith
      · by_cases hne : ({s : ℝ | (w 0 - v 0) * s ^ 2 + -(w 1 - v 1) * s + orient2D v w x = 0} :
            Set ℝ).Nonempty
        · obtain ⟨s₀, hs₀⟩ := hne
          change (w 0 - v 0) * s₀ ^ 2 + -(w 1 - v 1) * s₀ + orient2D v w x = 0 at hs₀
          refine ((Set.finite_singleton s₀).union
            (Set.finite_singleton (-s₀ - (-(w 1 - v 1)) / (w 0 - v 0)))).subset fun s hs ↦ ?_
          change (w 0 - v 0) * s ^ 2 + -(w 1 - v 1) * s + orient2D v w x = 0 at hs
          have hfac : (w 0 - v 0) * (s - s₀) * (s + s₀ + -(w 1 - v 1) / (w 0 - v 0)) = 0 := by
            have h1 : (w 0 - v 0) * (s - s₀) * (s + s₀ + -(w 1 - v 1) / (w 0 - v 0)) =
                ((w 0 - v 0) * s ^ 2 + -(w 1 - v 1) * s + orient2D v w x) -
                ((w 0 - v 0) * s₀ ^ 2 + -(w 1 - v 1) * s₀ + orient2D v w x) := by
              field_simp [ha]; ring
            rw [h1, hs, hs₀, sub_self]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rcases mul_eq_zero.mp h1 with h0 | h0
            · exact False.elim (ha h0)
            · exact Or.inl (by simp only [Set.mem_singleton_iff]; linarith)
          · exact Or.inr (by simp only [Set.mem_singleton_iff]; linarith)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
    obtain ⟨s, hs_Ioo, hs_notBad⟩ := (Set.Ioo_infinite hδ_pos).exists_notMem_finite hBad_fin
    let y := γ s
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = !₂[s, s ^ 2] := add_sub_cancel_left x _
      rw [hsub, EuclideanSpace.norm_eq]
      have hs0 : 0 < s := hs_Ioo.1
      have hs_le_eps : s < ε / 2 := lt_of_lt_of_le hs_Ioo.2 (min_le_left _ _)
      have hs_le_half : s < 1 / 2 := lt_of_lt_of_le hs_Ioo.2 (min_le_right _ _)
      have hsum_sq : ∑ i : Fin 2, ‖(!₂[s, s ^ 2] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 < ε ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hsq : s ^ 2 < s := by nlinarith only [hs0, hs_le_half]
        have hsq2 : (s ^ 2) ^ 2 < s ^ 2 := by nlinarith only [hs0, hsq]
        nlinarith only [hs0, hs_le_eps, hsq2, hε_pos]
      exact (Real.sqrt_lt' hε_pos).mpr hsum_sq
    have hy_int_t_star : y ∈ interior (convexHull ℝ (t_star : Set (EuclideanSpace ℝ (Fin 2)))) :=
      hball hy_ball
    have hy_K : y ∈ K := hsub_K t_star ht_star_in (interior_subset hy_int_t_star)
    have hseg_K : segment ℝ v y ⊆ K := by
      obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy_K
      have hv_i : v ∈ convexHull ℝ
          ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Set _) :=
        subset_convexHull ℝ _ (by simp)
      exact ((convex_convexHull ℝ _).segment_subset hv_i hyi).trans
        (Set.subset_iUnion
          (fun j : Fin L.length ↦ convexHull ℝ
            ({v, L[j.1]'j.isLt, L[(finRotate L.length j).1]'(finRotate L.length j).isLt} : Set _))
          i)
    have hy_int_ABC : y ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have ht_sub_ABC : convexHull ℝ (t_star : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro w hw
        have hwV' := (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_star_T')).2.1
          (Finset.mem_coe.mp hw)
        rcases mem_enclosedVerts_iff.mp hwV' with rfl | rfl | rfl | hwp
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact interior_subset (hP'_int w hwp)
      exact interior_mono ht_sub_ABC hy_int_t_star
    have hy_notU₀ : y ∉ ⋃ t ∈ C₀, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hyU₀
      simp only [Set.mem_iUnion] at hyU₀
      obtain ⟨t, ht_C₀, hyt⟩ := hyU₀
      have hne : t ≠ t_star := fun h ↦ ht_star_notC₀ (h ▸ ht_C₀)
      have ht_T' : t ∈ T' := (Finset.mem_filter.mp (hC₀_sub ht_C₀)).1
      obtain ⟨p, q, r, htp, hpqr⟩ := (ht'_props t ht_T').1
      have hcp : (t : Set _) = {p, q, r} := by rw [htp]; simp
      have hcl_t : closure (interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))) =
          convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hcp]
        have htri := isSimplePolygonList_triple hpqr.ne'
        have hc := htri.closure_polygonInterior
        rw [polygonFilledHull_triple_eq_convexHull hpqr.ne'] at hc
        have hi : polygonInterior [p, q, r] = interior (convexHull ℝ ({p, q, r} : Set _)) := by
          rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull hpqr.ne']
        rw [← hi]; exact hc
      rw [← hcl_t] at hyt
      obtain ⟨z', hz'_int_star, hz'_int_t⟩ :=
        mem_closure_iff.mp hyt (interior (convexHull ℝ (t_star : Set _))) isOpen_interior
          hy_int_t_star
      exact Set.disjoint_left.mp
        (emptyTriangles_disjoint_interior ht_T' ht_star_T' hne)
        hz'_int_t hz'_int_star
    have hv_U₀ : v ∈ ⋃ t ∈ C₀, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) :=
      Set.mem_iUnion.mpr ⟨t₀, Set.mem_iUnion.mpr ⟨ht₀_C₀, hv_t₀⟩⟩
    have hy_avoid : ∀ w ∈ V', orient2D v w y ≠ 0 := fun w hw h0 ↦
      hs_notBad (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, h0⟩⟩)
    exact not_avoid_ray_exit_component hABC hmax' hC₀_sub (Finset.filter_subset _ _)
      (fun t ht hinter ↦ Finset.mem_filter.mpr ⟨ht, hinter⟩)
      hC₀_closed hv_U₀ hy_int_ABC hy_notU₀ hseg_K hy_avoid
  exact ⟨T'_in, Finset.mem_powerset.mpr (Finset.filter_subset _ _), hcard_T'_in, hconn, hbiUnion_eq⟩

end Papers.arxiv_2303_00147
