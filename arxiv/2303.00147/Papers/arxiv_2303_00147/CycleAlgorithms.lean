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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.CycleLower
public import Papers.arxiv_2303_00147.PathAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.CycleUpper
import Papers.arxiv_2303_00147.HullBoundaryCycle
import Papers.arxiv_2303_00147.HullEdgeReplace
import Papers.arxiv_2303_00147.PathLower
import Papers.arxiv_2303_00147.PocketEar
import Papers.arxiv_2303_00147.PolygonGeometry

/-!
# Output-Polynomial Cycle Enumeration, Log-Counting Approximation, and Ground Witness (Section 2)

Formalizes the step-counted reverse-search algorithms for listing surrounding polygons and
polygonalizations from David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"* (`arXiv:2303.00147`, Section 2, lines 147–183), together with the
polynomial-time constant-factor logarithmic counting approximation for `#surround(S)` and
`#poly(S)` and an unconditional non-degenerate planar ground witness.

## Main definitions

* `SurroundingPolygon.vertices`, `isDeletableVertex`, `deleteVertex`.
* `surroundingParent`, `hullBoundaryPolygon`, `surroundingChildren`, `dfsSurroundingPolygons`,
  `listSurroundingPolygons` (`alg:surrounding`), `listPolygonalizations` (`alg:poly`).
* `computeInhull`, `approxLogCycles`.
* `triangleWithCenter`: unconditional non-degenerate planar 4-point ground witness.

## Main results

* `surroundingParent_eq_none_iff`, `surroundingParent_length`, `surroundingChildren_spec`.
* `listSurroundingPolygons_spec`, `listPolygonalizations_spec`.
* `exists_listPolygonalizations_steps_le_pow` (**Theorem `thm:cycle-alg`**) and
  `exists_listPolygonalizations_steps_le_pow_all`.
* `computeInhull_spec`, `exists_approxLogCycles_const_factor`.
* `triangleWithCenter_witness`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Rotation/Reversal-Invariant Vertex Deletion on Surrounding Polygons -/

/-- Filtering out a single planar point `v` from a vertex list. -/
private noncomputable def filterNe (v : EuclideanSpace ℝ (Fin 2))
    (l : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact l.filter fun x ↦ decide (x ≠ v)

private theorem eraseIdx_eq_filterNe :
    ∀ {l : List (EuclideanSpace ℝ (Fin 2))}, l.Nodup →
      ∀ {k : ℕ} (hk : k < l.length), l.eraseIdx k = filterNe (l[k]'hk) l := by
  classical
  intro l
  induction l with
  | nil => intro _ _ hk; simp at hk
  | cons a tl ih =>
      intro hnd k hk
      rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
      cases k with
      | zero =>
          unfold filterNe
          simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero, List.filter_cons,
            ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          symm
          exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun hxa ↦ ha_not (hxa ▸ hx)
      | succ k' =>
          have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
          have hne : a ≠ tl[k']'hk' := fun h ↦ ha_not (h ▸ List.getElem_mem hk')
          unfold filterNe
          simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.filter_cons,
            decide_eq_true hne, ↓reduceIte]
          exact congrArg (a :: ·) (ih htl_nd hk')

private theorem filter_isRotated_of_isRotated {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.IsRotated l₂) : (l₁.filter p).IsRotated (l₂.filter p) := by
  obtain ⟨k, rfl⟩ := h
  have hgen : ∀ (n : ℕ) (L : List α), (L.filter p).IsRotated ((L.rotate n).filter p) := by
    intro n L
    by_cases hL : L = []
    · subst hL; simp
    · rw [← List.rotate_mod]
      have hle : n % L.length ≤ L.length := (Nat.mod_lt n (List.length_pos_of_ne_nil hL)).le
      have hsp := List.take_append_drop (n % L.length) L
      have hrot : L.rotate (n % L.length) = L.drop (n % L.length) ++ L.take (n % L.length) :=
        List.rotate_eq_drop_append_take hle
      rw [hrot, List.filter_append]
      conv_lhs => rw [← hsp, List.filter_append]
      exact ⟨(L.take (n % L.length) |>.filter p).length, List.rotate_append_length_eq _ _⟩
  exact hgen k l₁

private theorem filterNe_isRotated_of_isRotated (v : EuclideanSpace ℝ (Fin 2))
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))} (h : l₁.IsRotated l₂) :
    (filterNe v l₁).IsRotated (filterNe v l₂) := by
  unfold filterNe; exact filter_isRotated_of_isRotated _ h

private theorem filterNe_reverse (v : EuclideanSpace ℝ (Fin 2))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    filterNe v l.reverse = (filterNe v l).reverse := by
  unfold filterNe; exact List.filter_reverse

private theorem isSurroundingPolygonSeq_rotate_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    IsSurroundingPolygonSeq S (l.rotate k) ↔ IsSurroundingPolygonSeq S l := by
  have hfwd : ∀ (m : List (EuclideanSpace ℝ (Fin 2))) (r : ℕ),
      IsSurroundingPolygonSeq S m → IsSurroundingPolygonSeq S (m.rotate r) := by
    intro m r hm
    rcases isSurroundingPolygonSeq_iff.mp hm with ⟨hsp, hfill⟩
    rcases isSimplePolygonSeq_iff.mp hsp with ⟨h3, hnd, hmem, hsimp, hopen⟩
    have hlist : IsSimplePolygonList (m.rotate r) :=
      (isSimplePolygonList_rotate_iff m r).mpr (isSimplePolygonList_iff.mpr ⟨h3, hnd, hsimp⟩)
    rcases isSimplePolygonList_iff.mp hlist with ⟨h3', hnd', hsimp'⟩
    refine isSurroundingPolygonSeq_iff.mpr ⟨isSimplePolygonSeq_iff.mpr
      ⟨h3', hnd', fun x hx ↦ hmem x (List.mem_rotate.mp hx), hsimp', fun i ↦ ?_⟩, ?_⟩
    · have hm_pos : 0 < m.length := by omega
      let j : Fin m.length := ⟨(i.1 + r) % m.length, Nat.mod_lt _ hm_pos⟩
      have h1 : polyOfList (m.rotate r) i = polyOfList m j := by
        rw [polyOfList_apply, polyOfList_apply]; simp [List.getElem_rotate, j]
      have h2 : polyOfList (m.rotate r) (finRotate (m.rotate r).length i) =
          polyOfList m (finRotate m.length j) := by
        rw [polyOfList_apply, polyOfList_apply]
        simp only [List.getElem_rotate, finRotate_val_eq, List.length_rotate, j]
        congr 1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, h2]; exact hopen j
    · rw [polygonFilledHull_rotate]; exact hfill
  refine ⟨fun h ↦ ?_, hfwd l k⟩
  by_cases h0 : l.length = 0
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simpa using h
  · have hpos : 0 < l.length := Nat.pos_of_ne_zero h0
    have hback := hfwd (l.rotate k) (l.length - k % l.length) h
    have hrot_eq : (l.rotate k).rotate (l.length - k % l.length) = l := by
      rw [List.rotate_rotate, ← List.rotate_mod]
      have hmod : (k + (l.length - k % l.length)) % l.length = 0 := by
        by_cases hk0 : k % l.length = 0
        · rw [hk0, Nat.sub_zero, Nat.add_mod, hk0, Nat.mod_self]; simp
        · have hlt := Nat.mod_lt k hpos
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : l.length - k % l.length < l.length),
            show k % l.length + (l.length - k % l.length) = l.length by omega, Nat.mod_self]
      rw [hmod, List.rotate_zero]
    rwa [hrot_eq] at hback

private theorem isSurroundingPolygonSeq_reverse_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    IsSurroundingPolygonSeq S l.reverse ↔ IsSurroundingPolygonSeq S l := by
  have hfwd : ∀ m : List (EuclideanSpace ℝ (Fin 2)),
      IsSurroundingPolygonSeq S m → IsSurroundingPolygonSeq S m.reverse := by
    intro m hm
    rcases isSurroundingPolygonSeq_iff.mp hm with ⟨hsp, hfill⟩
    rcases isSimplePolygonSeq_iff.mp hsp with ⟨h3, hnd, hmem, hsimp, hopen⟩
    have hlist : IsSimplePolygonList m.reverse :=
      (isSimplePolygonList_reverse_iff m).mpr (isSimplePolygonList_iff.mpr ⟨h3, hnd, hsimp⟩)
    rcases isSimplePolygonList_iff.mp hlist with ⟨h3', hnd', hsimp'⟩
    refine isSurroundingPolygonSeq_iff.mpr ⟨isSimplePolygonSeq_iff.mpr
      ⟨h3', hnd', fun x hx ↦ hmem x (List.mem_reverse.mp hx), hsimp', fun i ↦ ?_⟩, ?_⟩
    · have hi : i.1 < m.length := by simpa [List.length_reverse] using i.isLt
      have hr : (finRotate m.reverse.length i).1 = (i.1 + 1) % m.length := by
        rw [finRotate_val_eq]; simp only [List.length_reverse]
      rw [polyOfList_apply, polyOfList_apply]
      by_cases hlast : i.1 + 1 = m.length
      · have hm0 : (finRotate m.reverse.length i).1 = 0 := by rw [hr, hlast, Nat.mod_self]
        have h1 : m.reverse[i.1] = polyOfList m (finRotate m.length ⟨m.length - 1, by omega⟩) := by
          rw [List.getElem_reverse, polyOfList_apply]; congr 1
          rw [finRotate_val_eq]; dsimp only; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
        have h2 : m.reverse[(finRotate m.reverse.length i).1] =
            polyOfList m ⟨m.length - 1, by omega⟩ := by
          simp only [hm0, List.getElem_reverse, polyOfList_apply]; congr 1
        rw [h1, h2, openSegment_symm]; exact hopen ⟨m.length - 1, by omega⟩
      · have hlt : i.1 + 1 < m.length := by omega
        have hm1 : (finRotate m.reverse.length i).1 = i.1 + 1 := by
          rw [hr, Nat.mod_eq_of_lt hlt]
        let j : Fin m.length := ⟨m.length - 2 - i.1, by omega⟩
        have h1 : m.reverse[i.1] = polyOfList m (finRotate m.length j) := by
          rw [List.getElem_reverse, polyOfList_apply]; congr 1
          rw [finRotate_val_eq]; dsimp only [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h2 : m.reverse[(finRotate m.reverse.length i).1] = polyOfList m j := by
          simp only [hm1, List.getElem_reverse, polyOfList_apply, j]; congr 1; omega
        rw [h1, h2, openSegment_symm]; exact hopen j
    · rw [polygonFilledHull_reverse]; exact hfill
  exact ⟨fun h ↦ List.reverse_reverse l ▸ hfwd l.reverse h, hfwd l⟩

private theorem isSurroundingPolygonSeq_of_equiv {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))}
    (heq : l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse) :
    IsSurroundingPolygonSeq S l₁ ↔ IsSurroundingPolygonSeq S l₂ := by
  rcases heq with ⟨k, rfl⟩ | ⟨k, hk⟩
  · exact (isSurroundingPolygonSeq_rotate_iff l₁ k).symm
  · have h1 := isSurroundingPolygonSeq_rotate_iff (S := S) l₁ k
    rw [hk, isSurroundingPolygonSeq_reverse_iff] at h1
    exact h1.symm

/-- The vertex finset of a surrounding polygon `P` (invariant under rotation and reversal). -/
noncomputable def SurroundingPolygon.vertices {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : SurroundingPolygon S) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact SurroundingPolygon.lift (fun l _ ↦ l.toFinset) (by
    intro l₁ _ l₂ _ h
    rcases h with hrot | hrev
    · ext x; simp only [List.mem_toFinset]; exact hrot.perm.mem_iff
    · ext x; simp only [List.mem_toFinset]; exact hrev.perm.mem_iff.trans List.mem_reverse) P

private theorem mem_vertices_mk {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ (SurroundingPolygon.mk l hl).vertices ↔ v ∈ l := by
  classical
  unfold SurroundingPolygon.vertices
  rw [SurroundingPolygon.lift_mk, List.mem_toFinset]

/-- Predicate stating that `v` is an interior vertex of `P` whose deletion from the cyclic
vertex sequence of `P` yields a surrounding polygon of `S`. -/
def isDeletableVertex (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : SurroundingPolygon S)
    (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v ∈ interiorPoints S ∧ v ∈ P.vertices ∧
  SurroundingPolygon.lift (fun l _ ↦ IsSurroundingPolygonSeq S (filterNe v l)) (by
    intro l₁ _ l₂ _ h
    apply propext
    rcases h with hrot | hrev
    · exact isSurroundingPolygonSeq_of_equiv (Or.inl (filterNe_isRotated_of_isRotated v hrot))
    · have h1 := filterNe_isRotated_of_isRotated v hrev
      rw [filterNe_reverse] at h1
      exact isSurroundingPolygonSeq_of_equiv (Or.inr h1)) P

/-- Deleting a deletable interior vertex `v` from a surrounding polygon `P` (well-defined on
the rotation/reversal quotient `SurroundingPolygon S`). -/
noncomputable def deleteVertex (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : SurroundingPolygon S)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : isDeletableVertex S P v) : SurroundingPolygon S := by
  have hspec : ∀ (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l),
      SurroundingPolygon.mk l hl = P → IsSurroundingPolygonSeq S (filterNe v l) := by
    intro l hl hEq
    have h2 := hv.2.2
    rw [← hEq, SurroundingPolygon.lift_mk] at h2
    exact h2
  exact SurroundingPolygon.mk (filterNe v P.exists_rep.choose)
    (hspec P.exists_rep.choose P.exists_rep.choose_spec.choose
      P.exists_rep.choose_spec.choose_spec.symm)

private theorem deleteVertex_mk (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsSurroundingPolygonSeq S l)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : isDeletableVertex S (SurroundingPolygon.mk l hl) v) :
    ∃ h' : IsSurroundingPolygonSeq S (filterNe v l),
      deleteVertex S (SurroundingPolygon.mk l hl) v hv =
        SurroundingPolygon.mk (filterNe v l) h' := by
  have h' : IsSurroundingPolygonSeq S (filterNe v l) := by
    have h2 := hv.2.2; rwa [SurroundingPolygon.lift_mk] at h2
  refine ⟨h', ?_⟩
  unfold deleteVertex
  dsimp only
  have hrep := (SurroundingPolygon.mk l hl).exists_rep.choose_spec
  have hequiv := (SurroundingPolygon.mk_eq_mk_iff hrep.choose hl).mp hrep.choose_spec.symm
  refine (SurroundingPolygon.mk_eq_mk_iff _ h').mpr ?_
  rcases hequiv with hrot | hrev
  · exact Or.inl (filterNe_isRotated_of_isRotated v hrot)
  · have h1 := filterNe_isRotated_of_isRotated v hrev
    rw [filterNe_reverse] at h1
    exact Or.inr h1

private theorem deleteVertex_length {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : SurroundingPolygon S) (v : EuclideanSpace ℝ (Fin 2)) (hv : isDeletableVertex S P v) :
    (deleteVertex S P v hv).length + 1 = P.length := by
  obtain ⟨l, hl, rfl⟩ := P.exists_rep
  obtain ⟨h', hEq⟩ := deleteVertex_mk S l hl v hv
  rw [hEq, SurroundingPolygon.length_mk, SurroundingPolygon.length_mk]
  have hv_mem : v ∈ l := (mem_vertices_mk l hl v).mp hv.2.1
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hv_mem
  have hnd : l.Nodup := (isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1).2.1
  have hf : filterNe v l = l.eraseIdx k := by
    rw [← hkeq]; exact (eraseIdx_eq_filterNe hnd hk).symm
  rw [hf, List.length_eraseIdx_of_lt hk]; omega

/-! ### 2. Reverse-Search Tree Structure and Enumeration Algorithms -/

/-- Canonical parent of a surrounding polygon `P` in Yamanaka et al.'s reverse-search tree:
deletes the lexicographically smallest deletable interior vertex of `P`, returning `none`
precisely at the convex hull boundary polygon. -/
noncomputable def surroundingParent (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : SurroundingPolygon S) : Option (SurroundingPolygon S) := by
  classical
  let D := (interiorPoints S).filter (fun v ↦ isDeletableVertex S P v)
  exact if hD : D.Nonempty then
    some (deleteVertex S P (lexMin D hD) (Finset.mem_filter.mp (lexMin_mem D hD)).2)
  else none

/-- The convex hull boundary polygon of a non-collinear finite planar point set `S`. -/
noncomputable def hullBoundaryPolygon (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) : SurroundingPolygon S :=
  SurroundingPolygon.mk (hullBoundaryCycle S) (polygonFilledHull_hullBoundaryCycle hnc).2.2

/-- **Reverse-search tree root characterization**: For any non-collinear point set `S`,
`surroundingParent S P = none` if and only if `P = hullBoundaryPolygon S hnc`. -/
theorem surroundingParent_eq_none_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (P : SurroundingPolygon S) :
    surroundingParent S P = none ↔ P = hullBoundaryPolygon S hnc := by
  classical
  let D := (interiorPoints S).filter (fun v ↦ isDeletableVertex S P v)
  have hsp_eq : surroundingParent S P = none ↔ ¬ D.Nonempty := by
    unfold surroundingParent; dsimp only [D]
    split_ifs with hD
    · simp [hD]
    · simp [hD]
  rw [hsp_eq]
  obtain ⟨l, hl, rfl⟩ := P.exists_rep
  rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1 with
    ⟨_, hnd, hmem, _, _⟩
  have hhb_sub : hullBoundaryPoints S ⊆ l.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hx)
  have hhb_le : (hullBoundaryPoints S).card ≤ l.length := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hhb_sub
  constructor
  · intro hEmpty
    by_cases hgt : (hullBoundaryPoints S).card < l.length
    · exfalso
      obtain ⟨k, hk_int, hk_surr⟩ :=
        exists_erase_isSurroundingPolygonSeq_of_gt_hullBoundary hnc hl hgt
      have hfilt : filterNe l[k.1] l = l.eraseIdx k.1 := (eraseIdx_eq_filterNe hnd k.isLt).symm
      have hdel : isDeletableVertex S (SurroundingPolygon.mk l hl) l[k.1] := by
        refine ⟨hk_int, (mem_vertices_mk l hl _).mpr (List.getElem_mem k.isLt), ?_⟩
        rw [SurroundingPolygon.lift_mk, hfilt]; exact hk_surr
      exact hEmpty ⟨l[k.1], Finset.mem_filter.mpr ⟨hk_int, hdel⟩⟩
    · have hlen_eq : l.length = (hullBoundaryPoints S).card := by omega
      exact (SurroundingPolygon.mk_eq_mk_iff hl
        (polygonFilledHull_hullBoundaryCycle hnc).2.2).mpr
        (surroundingPolygon_eq_hullBoundaryCycle_of_length_eq hnc hl hlen_eq)
  · rintro hEq ⟨v, hvD⟩
    have hv_del := (Finset.mem_filter.mp hvD).2
    have hv_vert := hv_del.2.1
    rw [hEq, hullBoundaryPolygon, mem_vertices_mk, mem_hullBoundaryCycle_iff hnc] at hv_vert
    exact (mem_hullBoundaryPoints_iff.mp hv_vert).2.2 (mem_interiorPoints_iff.mp hv_del.1).2

/-- Every reverse-search parent step strictly decreases polygon length by `1`. -/
theorem surroundingParent_length {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {P Q : SurroundingPolygon S} (h : surroundingParent S P = some Q) :
    Q.length + 1 = P.length := by
  classical
  unfold surroundingParent at h
  dsimp only at h
  split_ifs at h with hD
  · rw [Option.some.injEq] at h
    rw [← h]
    exact deleteVertex_length P _ _

private noncomputable def dedupList {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let r := dedupList xs
      if x ∈ r then r else x :: r

private theorem dedupList_nodup {α : Type*} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      unfold dedupList; dsimp only
      split_ifs with h
      · exact ih
      · exact List.nodup_cons.mpr ⟨h, ih⟩

private theorem mem_dedupList {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a xs ih =>
      unfold dedupList; dsimp only
      split_ifs with h
      · simp only [ih, List.mem_cons]
        exact ⟨fun hx ↦ Or.inr hx, fun hx ↦ hx.elim (fun hxa ↦ ih.mp (hxa ▸ h)) id⟩
      · simp only [List.mem_cons, ih]

/-- Reverse-search child enumeration for a surrounding polygon `P`: tries every insertion
`l.insertIdx (i + 1) q` into a canonical sequence representative `l` of `P`, keeps those
forming a surrounding polygon whose canonical parent is `P`, and deduplicates. -/
noncomputable def surroundingChildren (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : SurroundingPolygon S) : Timed (List (SurroundingPolygon S)) := by
  classical
  let l := P.exists_rep.choose
  let cands : List (SurroundingPolygon S) :=
    (List.range l.length).flatMap fun i ↦
      (ptEnum S).filterMap fun q ↦
        let l' := l.insertIdx (i + 1) q
        if h : IsSurroundingPolygonSeq S l' then
          let Q := SurroundingPolygon.mk l' h
          if surroundingParent S Q = some P then some Q else none
        else none
  exact ⟨dedupList cands, (S.card + 1) ^ 6⟩

/-- Exactness of `surroundingChildren`: lists every child `Q` with
`surroundingParent S Q = some P` without duplicates, in `(S.card + 1) ^ 6` steps. -/
theorem surroundingChildren_spec (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : SurroundingPolygon S) :
    (surroundingChildren S P).val.Nodup ∧
    (∀ Q : SurroundingPolygon S,
      Q ∈ (surroundingChildren S P).val ↔ surroundingParent S Q = some P) ∧
    (surroundingChildren S P).steps = (S.card + 1) ^ 6 := by
  classical
  refine ⟨dedupList_nodup _, fun Q ↦ ?_, rfl⟩
  unfold surroundingChildren
  dsimp only
  rw [mem_dedupList, List.mem_flatMap]
  let l := P.exists_rep.choose
  have hl_surr : IsSurroundingPolygonSeq S l := P.exists_rep.choose_spec.choose
  have hP_eq : P = SurroundingPolygon.mk l hl_surr := P.exists_rep.choose_spec.choose_spec
  rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl_surr).1 with
    ⟨hl3, hl_nd, _, _, _⟩
  constructor
  · rintro ⟨i, _, hmem_fm⟩
    obtain ⟨q, _, hEq⟩ := List.mem_filterMap.mp hmem_fm
    split_ifs at hEq with h' hpar
    rw [Option.some.injEq] at hEq
    exact hEq ▸ hpar
  · intro hpar
    unfold surroundingParent at hpar
    dsimp only at hpar
    split_ifs at hpar with hD
    · rw [Option.some.injEq] at hpar
      let v := lexMin _ hD
      have hv_del : isDeletableVertex S Q v := (Finset.mem_filter.mp (lexMin_mem _ hD)).2
      obtain ⟨lQ0, hlQ0, hQ0_eq⟩ := Q.exists_rep
      have hP_del : deleteVertex S (SurroundingPolygon.mk lQ0 hlQ0) v (hQ0_eq ▸ hv_del) =
          SurroundingPolygon.mk l hl_surr := by
        rw [← hP_eq, ← hpar]; congr 1; exact hQ0_eq.symm
      obtain ⟨hfilt_surr, hdel_eq⟩ := deleteVertex_mk S lQ0 hlQ0 v (hQ0_eq ▸ hv_del)
      rw [hdel_eq] at hP_del
      have hequiv := (SurroundingPolygon.mk_eq_mk_iff hfilt_surr hl_surr).mp hP_del
      have hex_rot : ∃ lQ1 : List (EuclideanSpace ℝ (Fin 2)),
          ∃ hlQ1 : IsSurroundingPolygonSeq S lQ1,
            Q = SurroundingPolygon.mk lQ1 hlQ1 ∧ (filterNe v lQ1).IsRotated l := by
        rcases hequiv with hrot | hrev
        · exact ⟨lQ0, hlQ0, hQ0_eq, hrot⟩
        · refine ⟨lQ0.reverse, (isSurroundingPolygonSeq_reverse_iff lQ0).mpr hlQ0, ?_, ?_⟩
          · rw [hQ0_eq]
            exact (SurroundingPolygon.mk_eq_mk_iff hlQ0
              ((isSurroundingPolygonSeq_reverse_iff lQ0).mpr hlQ0)).mpr
              (Or.inr (by rw [List.reverse_reverse]))
          · rw [filterNe_reverse]
            have hrev' : (filterNe v lQ0).reverse.IsRotated l.reverse.reverse := hrev.reverse
            rwa [List.reverse_reverse] at hrev'
      obtain ⟨lQ1, hlQ1, hQ1_eq, hrot1⟩ := hex_rot
      have hlQ1_nd : lQ1.Nodup :=
        (isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hlQ1).1).2.1
      let u := l[0]'(by omega)
      have hu_l : u ∈ l := List.getElem_mem (by omega)
      have hu_filt : u ∈ filterNe v lQ1 := hrot1.perm.mem_iff.mpr hu_l
      have hu_lQ1 : u ∈ lQ1 := by
        unfold filterNe at hu_filt; exact (List.mem_filter.mp hu_filt).1
      have huv : u ≠ v := by
        unfold filterNe at hu_filt; exact of_decide_eq_true (List.mem_filter.mp hu_filt).2
      obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hu_lQ1
      let lQ2 := lQ1.rotate r
      have hlQ2_surr : IsSurroundingPolygonSeq S lQ2 :=
        (isSurroundingPolygonSeq_rotate_iff lQ1 r).mpr hlQ1
      have hlQ2_nd : lQ2.Nodup := List.nodup_rotate.mpr hlQ1_nd
      have hQ2_eq : Q = SurroundingPolygon.mk lQ2 hlQ2_surr := by
        rw [hQ1_eq]
        exact (SurroundingPolygon.mk_eq_mk_iff hlQ1 hlQ2_surr).mpr (Or.inl ⟨r, rfl⟩)
      have hrot2 : (filterNe v lQ2).IsRotated l :=
        (filterNe_isRotated_of_isRotated v ⟨r, rfl⟩).symm.trans hrot1
      have h0_lQ2 : lQ2[0]'(by rw [List.length_rotate]; omega) = u := by
        simp only [lQ2, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr]; exact hru
      have hfilt2_eq : filterNe v lQ2 = l := by
        obtain ⟨d, hd⟩ := hrot2
        have hf_ne : filterNe v lQ2 ≠ [] := by
          intro he; rw [he] at hd; have := congrArg List.length hd; simp at this; omega
        have hcons : ∀ (L : List (EuclideanSpace ℝ (Fin 2))) (hL0 : 0 < L.length),
            L[0]'hL0 = u → ∀ (hfn : filterNe v L ≠ []),
              (filterNe v L)[0]'(List.length_pos_of_ne_nil hfn) = u := by
          intro L hL0 hLu hfn
          cases L with
          | nil => simp at hL0
          | cons a tl =>
              simp only [List.getElem_cons_zero] at hLu
              subst hLu
              unfold filterNe
              simp only [List.filter_cons, decide_eq_true huv, ↓reduceIte, List.getElem_cons_zero]
        have hf_0 : (filterNe v lQ2)[0]'(List.length_pos_of_ne_nil hf_ne) = u :=
          hcons lQ2 (by rw [List.length_rotate]; omega) h0_lQ2 hf_ne
        have hd_u : (filterNe v lQ2)[d % (filterNe v lQ2).length]'(Nat.mod_lt _
            (List.length_pos_of_ne_nil hf_ne)) = u := by
          have := congrArg (fun xs ↦ xs[0]?) hd
          rw [List.getElem?_eq_getElem
              (by rw [List.length_rotate]; exact List.length_pos_of_ne_nil hf_ne),
            List.getElem?_eq_getElem (by omega), List.getElem_rotate, Nat.zero_add,
            Option.some.injEq] at this
          exact this
        have hfn_nd : (filterNe v lQ2).Nodup := by unfold filterNe; exact hlQ2_nd.filter _
        have hd0 : d % (filterNe v lQ2).length = 0 :=
          (List.Nodup.getElem_inj_iff hfn_nd).mp (hd_u.trans hf_0.symm)
        rw [← hd, ← List.rotate_mod, hd0, List.rotate_zero]
      have hv_in_lQ2 : v ∈ lQ2 := by
        have hv' := hv_del.2.1
        rw [hQ2_eq, mem_vertices_mk] at hv'
        exact hv'
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv_in_lQ2
      have hk_ne0 : k ≠ 0 := by intro hk0; subst hk0; exact huv (h0_lQ2.symm.trans hkv)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
      have her : lQ2.eraseIdx (i + 1) = l := by
        rw [eraseIdx_eq_filterNe hlQ2_nd hk, hkv]; exact hfilt2_eq
      have hins : l.insertIdx (i + 1) v = lQ2 := by
        rw [← her, ← hkv]; exact List.insertIdx_eraseIdx_getElem hk
      have hi_lt : i < l.length := by
        have hlen := congrArg List.length her
        rw [List.length_eraseIdx_of_lt hk] at hlen; omega
      have hv_S : v ∈ S := (mem_interiorPoints_iff.mp hv_del.1).1
      refine ⟨i, List.mem_range.mpr hi_lt, List.mem_filterMap.mpr ⟨v, (mem_ptEnum S v).mpr hv_S,
        ?_⟩⟩
      have hl'_surr : IsSurroundingPolygonSeq S (l.insertIdx (i + 1) v) := hins.symm ▸ hlQ2_surr
      have hQ_mk : SurroundingPolygon.mk (l.insertIdx (i + 1) v) hl'_surr = Q := by
        rw [hQ2_eq]; exact (SurroundingPolygon.mk_eq_mk_iff hl'_surr hlQ2_surr).mpr
          (Or.inl (hins ▸ List.IsRotated.refl _))
      have hparQ : surroundingParent S Q = some P := by
        unfold surroundingParent; dsimp only; simp only [hD, ↓reduceDIte, hpar]
      change (if h : IsSurroundingPolygonSeq S (l.insertIdx (i + 1) v) then
        if surroundingParent S (SurroundingPolygon.mk (l.insertIdx (i + 1) v) h) = some P then
          some (SurroundingPolygon.mk (l.insertIdx (i + 1) v) h)
        else none else none) = some Q
      simp only [hl'_surr, ↓reduceDIte, hQ_mk, hparQ, ↓reduceIte]

/-- Iterated `surroundingParent` step (`k` steps up the reverse-search tree). -/
private noncomputable def parentIter (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ℕ → SurroundingPolygon S → Option (SurroundingPolygon S)
  | 0, Q => some Q
  | k + 1, Q =>
      match surroundingParent S Q with
      | none => none
      | some P => parentIter S k P

/-- `IsDescendant S P Q` holds when `P` is an ancestor of `Q` in the reverse-search tree. -/
private def IsDescendant (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P Q : SurroundingPolygon S) : Prop :=
  ∃ k : ℕ, parentIter S k Q = some P

private theorem parentIter_length {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    ∀ (k : ℕ) (Q P : SurroundingPolygon S), parentIter S k Q = some P →
      P.length + k = Q.length := by
  intro k
  induction k with
  | zero => intro Q P h; simp only [parentIter, Option.some.injEq] at h; subst h; omega
  | succ k ih =>
      intro Q P h
      unfold parentIter at h
      cases hpar : surroundingParent S Q with
      | none => rw [hpar] at h; cases h
      | some R =>
          rw [hpar] at h
          have h1 := ih R P h
          have h2 := surroundingParent_length hpar
          omega

private theorem isDescendant_unique_child {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {P c₁ c₂ Q : SurroundingPolygon S}
    (hc₁ : surroundingParent S c₁ = some P) (hc₂ : surroundingParent S c₂ = some P)
    (h1 : IsDescendant S c₁ Q) (h2 : IsDescendant S c₂ Q) : c₁ = c₂ := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  have hl₁ := surroundingParent_length hc₁
  have hl₂ := surroundingParent_length hc₂
  have hlen₁ := parentIter_length k₁ Q c₁ hk₁
  have hlen₂ := parentIter_length k₂ Q c₂ hk₂
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq
  rw [hk₁, Option.some.injEq] at hk₂
  exact hk₂

private theorem surroundingPolygon_length_le_card {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : SurroundingPolygon S) : P.length ≤ S.card := by
  classical
  obtain ⟨l, hl, rfl⟩ := P.exists_rep
  rw [SurroundingPolygon.length_mk]
  rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1 with ⟨_, hnd, hmem, _, _⟩
  have hsub : l.toFinset ⊆ S := fun x hx ↦ hmem x (List.mem_toFinset.mp hx)
  simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_card hsub

mutual
/-- Fuel-bounded reverse-search DFS of the tree of surrounding polygons rooted at `P`. -/
noncomputable def dfsSurroundingPolygons (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ℕ → SurroundingPolygon S → Timed (List (SurroundingPolygon S))
  | 0, P => ⟨[P], 1⟩
  | fuel + 1, P =>
      let ch := surroundingChildren S P
      let sub := dfsSurroundingPolygonList S fuel ch.val
      ⟨P :: sub.val, ch.steps + sub.steps⟩

/-- Sequential DFS helper over a list of child surrounding polygons. -/
noncomputable def dfsSurroundingPolygonList (S : Finset (EuclideanSpace ℝ (Fin 2))) (fuel : ℕ) :
    List (SurroundingPolygon S) → Timed (List (SurroundingPolygon S))
  | [] => ⟨[], 0⟩
  | c :: cs =>
      let r₁ := dfsSurroundingPolygons S fuel c
      let r₂ := dfsSurroundingPolygonList S fuel cs
      ⟨r₁.val ++ r₂.val, r₁.steps + r₂.steps⟩
end

private theorem dfsSurroundingPolygons_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (fuel : ℕ) (P : SurroundingPolygon S), S.card ≤ P.length + fuel →
      (dfsSurroundingPolygons S fuel P).val.Nodup ∧
      (∀ Q, Q ∈ (dfsSurroundingPolygons S fuel P).val ↔ IsDescendant S P Q) ∧
      (dfsSurroundingPolygons S fuel P).steps ≤
        (dfsSurroundingPolygons S fuel P).val.length * ((S.card + 1) ^ 6 + 1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro P hlen
      unfold dfsSurroundingPolygons
      refine ⟨List.nodup_singleton P, fun Q ↦ ?_, ?_⟩
      · simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, rfl⟩
        · rintro ⟨k, hk⟩
          have hQle := surroundingPolygon_length_le_card Q
          have hkl := parentIter_length k Q P hk
          have hk0 : k = 0 := by omega
          subst hk0; simp only [parentIter, Option.some.injEq] at hk; exact hk
      · simp only [List.length_singleton, one_mul]; omega
  | succ fuel ih =>
      intro P hlen
      obtain ⟨hch_nd, hch_mem, hch_steps⟩ := surroundingChildren_spec S P
      have hlist : ∀ cs : List (SurroundingPolygon S),
          cs.Nodup → (∀ c ∈ cs, surroundingParent S c = some P) →
          (dfsSurroundingPolygonList S fuel cs).val.Nodup ∧
          (∀ Q, Q ∈ (dfsSurroundingPolygonList S fuel cs).val ↔
            ∃ c ∈ cs, IsDescendant S c Q) ∧
          (dfsSurroundingPolygonList S fuel cs).steps ≤
            (dfsSurroundingPolygonList S fuel cs).val.length * ((S.card + 1) ^ 6 + 1) := by
        intro cs
        induction cs with
        | nil =>
            intro _ _
            unfold dfsSurroundingPolygonList
            exact ⟨List.nodup_nil, fun Q ↦ by simp, by simp⟩
        | cons c cs ihc =>
            intro hcs_nd hcs_par
            rcases List.nodup_cons.mp hcs_nd with ⟨hc_not, hcs_nd'⟩
            have hc_par := hcs_par c List.mem_cons_self
            have hc_len := surroundingParent_length hc_par
            obtain ⟨hr1_nd, hr1_mem, hr1_st⟩ := ih c (by omega)
            obtain ⟨hr2_nd, hr2_mem, hr2_st⟩ := ihc hcs_nd'
              (fun c' hc' ↦ hcs_par c' (List.mem_cons_of_mem c hc'))
            refine ⟨?_, fun Q ↦ ?_, ?_⟩
            · simp only [dfsSurroundingPolygonList, List.nodup_append]
              refine ⟨hr1_nd, hr2_nd, fun Q₁ h1 Q₂ h2 hEq ↦ ?_⟩
              subst hEq
              have hd1 := (hr1_mem Q₁).mp h1
              obtain ⟨c₂, hc₂_cs, hd2⟩ := (hr2_mem Q₁).mp h2
              have heq_c := isDescendant_unique_child hc_par
                (hcs_par c₂ (List.mem_cons_of_mem c hc₂_cs)) hd1 hd2
              exact hc_not (heq_c ▸ hc₂_cs)
            · simp only [dfsSurroundingPolygonList, List.mem_append, hr1_mem, hr2_mem]
              constructor
              · rintro (h1 | ⟨c', hc', h2⟩)
                · exact ⟨c, List.mem_cons_self, h1⟩
                · exact ⟨c', List.mem_cons_of_mem c hc', h2⟩
              · rintro ⟨c', hc', h2⟩
                rcases List.mem_cons.mp hc' with rfl | hc''
                · exact Or.inl h2
                · exact Or.inr ⟨c', hc'', h2⟩
            · simp only [dfsSurroundingPolygonList, List.length_append, Nat.add_mul]
              exact Nat.add_le_add hr1_st hr2_st
      obtain ⟨hsub_nd, hsub_mem, hsub_st⟩ := hlist _ hch_nd (fun c hc ↦ (hch_mem c).mp hc)
      refine ⟨?_, fun Q ↦ ?_, ?_⟩
      · simp only [dfsSurroundingPolygons, List.nodup_cons]
        refine ⟨fun hPin ↦ ?_, hsub_nd⟩
        obtain ⟨c, hc_ch, k, hk⟩ := (hsub_mem P).mp hPin
        have h1 := parentIter_length k P c hk
        have h2 := surroundingParent_length ((hch_mem c).mp hc_ch)
        omega
      · simp only [dfsSurroundingPolygons, List.mem_cons, hsub_mem]
        constructor
        · rintro (rfl | ⟨c, hc_ch, k, hk⟩)
          · exact ⟨0, rfl⟩
          · refine ⟨k + 1, ?_⟩
            have hgen : ∀ (m : ℕ) (X Y Z : SurroundingPolygon S),
                parentIter S m X = some Y → surroundingParent S Y = some Z →
                parentIter S (m + 1) X = some Z := by
              intro m; induction m with
              | zero =>
                  intro X Y Z h1 h2
                  simp only [parentIter, Option.some.injEq] at h1; subst h1
                  simp [parentIter, h2]
              | succ m ihm =>
                  intro X Y Z h1 h2
                  unfold parentIter at h1 ⊢
                  cases hpx : surroundingParent S X with
                  | none => rw [hpx] at h1; cases h1
                  | some R => rw [hpx] at h1; dsimp only at h1 ⊢; exact ihm R Y Z h1 h2
            exact hgen k Q c P hk ((hch_mem c).mp hc_ch)
        · rintro ⟨k, hk⟩
          cases k with
          | zero =>
              left; simp only [parentIter, Option.some.injEq] at hk; exact hk
          | succ k =>
              right
              have hex_last : ∀ (m : ℕ) (X Z : SurroundingPolygon S),
                  parentIter S (m + 1) X = some Z →
                  ∃ c : SurroundingPolygon S,
                    surroundingParent S c = some Z ∧ parentIter S m X = some c := by
                intro m; induction m with
                | zero =>
                    intro X Z h1
                    unfold parentIter at h1
                    cases hpx : surroundingParent S X with
                    | none => rw [hpx] at h1; cases h1
                    | some R =>
                        rw [hpx] at h1
                        simp only [parentIter, Option.some.injEq] at h1
                        exact ⟨X, h1 ▸ hpx, rfl⟩
                | succ m ihm =>
                    intro X Z h1
                    unfold parentIter at h1
                    cases hpx : surroundingParent S X with
                    | none => rw [hpx] at h1; cases h1
                    | some R =>
                        rw [hpx] at h1
                        obtain ⟨c, hc_par, hc_it⟩ := ihm R Z h1
                        exact ⟨c, hc_par, by simp [parentIter, hpx, hc_it]⟩
              obtain ⟨c, hc_par, hc_it⟩ := hex_last k Q P hk
              exact ⟨c, (hch_mem c).mpr hc_par, k, hc_it⟩
      · simp only [dfsSurroundingPolygons, List.length_cons, Nat.add_mul, one_mul, hch_steps]
        omega

/-- **Subroutine `alg:surrounding`** (Section 2, L155–158): Lists all surrounding polygons of `S`
by reverse-search DFS on the tree rooted at the convex hull boundary polygon. Returns `[]` if
`S` is collinear. -/
noncomputable def listSurroundingPolygons (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Timed (List (SurroundingPolygon S)) :=
  @dite _ (Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (Classical.propDecidable _)
    (fun _ ↦ ⟨[], (S.card + 1) ^ 3⟩)
    (fun hcol ↦
      let res := dfsSurroundingPolygons S S.card (hullBoundaryPolygon S hcol)
      ⟨res.val, res.steps + (S.card + 1) ^ 3⟩)

/-- Specification of `listSurroundingPolygons` (`alg:surrounding`): lists every
`SurroundingPolygon S` without duplicates, in polynomial time per polygon. -/
theorem listSurroundingPolygons_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (listSurroundingPolygons S).val.Nodup ∧
    (∀ Q : SurroundingPolygon S, Q ∈ (listSurroundingPolygons S).val) ∧
    (listSurroundingPolygons S).steps ≤
      numSurroundingPolygons S * ((S.card + 1) ^ 6 + 1) + (S.card + 1) ^ 3 := by
  classical
  unfold listSurroundingPolygons
  dsimp only
  split_ifs with hcol
  · obtain ⟨hS0, _⟩ := numSurroundingPolygons_eq_zero_of_collinear hcol
    refine ⟨List.nodup_nil, fun Q ↦ ?_, by simp [hS0]⟩
    exfalso
    rw [numSurroundingPolygons_eq] at hS0
    have hpos : 0 < Nat.card (SurroundingPolygon S) :=
      Nat.card_pos_iff.mpr ⟨⟨Q⟩, inferInstance⟩
    omega
  · obtain ⟨hnd, hmem, hst⟩ :=
      dfsSurroundingPolygons_spec S S.card (hullBoundaryPolygon S hcol) (by omega)
    have hall_desc : ∀ Q : SurroundingPolygon S, IsDescendant S (hullBoundaryPolygon S hcol) Q := by
      intro Q
      have hgen : ∀ (n : ℕ) (X : SurroundingPolygon S), X.length ≤ n →
          IsDescendant S (hullBoundaryPolygon S hcol) X := by
        intro n; induction n with
        | zero =>
            intro X hX
            obtain ⟨l, hl, rfl⟩ := X.exists_rep
            rw [SurroundingPolygon.length_mk] at hX
            have := (isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1).1; omega
        | succ n ih =>
            intro X hX
            cases hpar : surroundingParent S X with
            | none =>
                have hEq := (surroundingParent_eq_none_iff hcol X).mp hpar
                exact ⟨0, by simp [parentIter, hEq]⟩
            | some R =>
                have hRlen := surroundingParent_length hpar
                obtain ⟨k, hk⟩ := ih R (by omega)
                exact ⟨k + 1, by simp [parentIter, hpar, hk]⟩
      exact hgen Q.length Q le_rfl
    have hlen_le : (dfsSurroundingPolygons S S.card (hullBoundaryPolygon S hcol)).val.length ≤
        numSurroundingPolygons S := by
      let allP : Finset (SurroundingPolygon S) :=
        (Set.toFinite (Set.univ : Set (SurroundingPolygon S))).toFinset
      have hcard : allP.card = numSurroundingPolygons S := by
        rw [numSurroundingPolygons_eq, ← Set.ncard_univ,
          Set.ncard_eq_toFinset_card (Set.univ : Set (SurroundingPolygon S))
            (Set.toFinite (Set.univ : Set (SurroundingPolygon S)))]
      have hsub :
          (dfsSurroundingPolygons S S.card (hullBoundaryPolygon S hcol)).val.toFinset ⊆ allP :=
        fun _ _ ↦ by simp [allP]
      simpa [List.toFinset_card_of_nodup hnd, hcard] using Finset.card_le_card hsub
    refine ⟨hnd, fun Q ↦ (hmem Q).mpr (hall_desc Q), ?_⟩
    have := Nat.mul_le_mul_right ((S.card + 1) ^ 6 + 1) hlen_le
    dsimp only; omega

private noncomputable def filterPolygonalizations (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (SurroundingPolygon S) → List (Polygonalization S)
  | [] => []
  | P :: Ps =>
      if h : P.length = S.card then
        ⟨P, h⟩ :: filterPolygonalizations S Ps
      else
        filterPolygonalizations S Ps

/-- **Algorithm `alg:poly`** (Section 2, L162–169): Lists all polygonalizations of `S` by running
`listSurroundingPolygons S` and outputting every surrounding polygon with `S.card` vertices. -/
noncomputable def listPolygonalizations (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Timed (List (Polygonalization S)) :=
  let all := listSurroundingPolygons S
  ⟨filterPolygonalizations S all.val, all.steps + all.val.length + 1⟩

private theorem filterPolygonalizations_mem (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ps : List (SurroundingPolygon S)) (Q : Polygonalization S) :
    Q ∈ filterPolygonalizations S Ps ↔ Q.1 ∈ Ps := by
  induction Ps with
  | nil => simp [filterPolygonalizations]
  | cons P Ps ih =>
      unfold filterPolygonalizations
      split_ifs with h
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | hm)
          · exact Or.inl rfl
          · exact Or.inr hm
        · rintro (hEq | hm)
          · exact Or.inl (Subtype.ext hEq)
          · exact Or.inr hm
      · simp only [List.mem_cons, ih]
        exact ⟨fun hm ↦ Or.inr hm, fun hm ↦ hm.resolve_left fun hEq ↦ h (hEq ▸ Q.2)⟩

private theorem filterPolygonalizations_nodup (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ps : List (SurroundingPolygon S)) (hnd : Ps.Nodup) :
    (filterPolygonalizations S Ps).Nodup := by
  induction Ps with
  | nil => exact List.nodup_nil
  | cons P Ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hP_not, hPs_nd⟩
      unfold filterPolygonalizations
      split_ifs with h
      · refine List.nodup_cons.mpr
          ⟨fun hm ↦ hP_not ((filterPolygonalizations_mem S Ps _).mp hm), ih hPs_nd⟩
      · exact ih hPs_nd

/-- Specification of `listPolygonalizations` (`alg:poly`): lists every `Polygonalization S`
exactly once. -/
theorem listPolygonalizations_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (listPolygonalizations S).val.Nodup ∧
    (∀ Q : Polygonalization S, Q ∈ (listPolygonalizations S).val) ∧
    (listPolygonalizations S).steps ≤
      numSurroundingPolygons S * ((S.card + 1) ^ 6 + 2) + (S.card + 1) ^ 3 + 1 := by
  classical
  obtain ⟨hnd, hmem, hst⟩ := listSurroundingPolygons_spec S
  have hall_len : (listSurroundingPolygons S).val.length ≤ numSurroundingPolygons S := by
    let allP : Finset (SurroundingPolygon S) :=
      (Set.toFinite (Set.univ : Set (SurroundingPolygon S))).toFinset
    have hcard : allP.card = numSurroundingPolygons S := by
      rw [numSurroundingPolygons_eq, ← Set.ncard_univ,
        Set.ncard_eq_toFinset_card (Set.univ : Set (SurroundingPolygon S))
          (Set.toFinite (Set.univ : Set (SurroundingPolygon S)))]
    have hsub : (listSurroundingPolygons S).val.toFinset ⊆ allP := fun _ _ ↦ by simp [allP]
    simpa [List.toFinset_card_of_nodup hnd, hcard] using Finset.card_le_card hsub
  refine ⟨filterPolygonalizations_nodup S _ hnd,
    fun Q ↦ (filterPolygonalizations_mem S _ Q).mpr (hmem Q.1), ?_⟩
  dsimp only [listPolygonalizations]
  linarith

/-- **Theorem `thm:cycle-alg`** (Section 2, L173–182): There exists a universal exponent `C ≥ 1`
such that for every non-collinear planar point set `S` (not assumed to be in general position),
`listPolygonalizations S` lists all polygonalizations in at most
`(|S| · #poly(S)) ^ C` steps. -/
theorem exists_listPolygonalizations_steps_le_pow :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) →
      (listPolygonalizations S).steps ≤ (S.card * numPolygonalizations S) ^ C := by
  obtain ⟨C₀, hC₀1, hcyc⟩ := exists_numSurroundingPolygons_le_pow
  refine ⟨C₀ + 10, by omega, fun S hnc ↦ ?_⟩
  have hS3 : 3 ≤ S.card := by
    have h3 := three_le_length_hullBoundaryCycle hnc
    have htf : (hullBoundaryCycle S).toFinset ⊆ S := fun x hx ↦
      (mem_hullBoundaryPoints_iff.mp ((mem_hullBoundaryCycle_iff hnc).mp
        (List.mem_toFinset.mp hx))).1
    have hcard := Finset.card_le_card htf
    rw [List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hnc)] at hcard; omega
  have hpoly1 : 1 ≤ numPolygonalizations S := by
    by_cases hI0 : inhull S = 0
    · exact (numSurroundingPolygons_eq_one_of_inhull_zero hnc hI0).2.ge
    · have hI_ne : (interiorPoints S).Nonempty := by
        rw [← Finset.card_pos, ← inhull_eq_card_interiorPoints]; exact Nat.pos_of_ne_zero hI0
      have hH3 : 3 ≤ (hullBoundaryPoints S).card := by
        have htf : (hullBoundaryCycle S).toFinset = hullBoundaryPoints S := by
          ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
        have hlen : (hullBoundaryCycle S).length = (hullBoundaryPoints S).card := by
          rw [← htf, List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hnc)]
        have := three_le_length_hullBoundaryCycle hnc; omega
      have h3 := hH3.trans (card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos hI_ne)
      omega
  let B := S.card * numPolygonalizations S
  have hB3 : 3 ≤ B := by
    have : S.card * 1 ≤ S.card * numPolygonalizations S := Nat.mul_le_mul_left _ hpoly1
    omega
  have hS_le_B : S.card ≤ B := by
    have : S.card * 1 ≤ S.card * numPolygonalizations S := Nat.mul_le_mul_left _ hpoly1
    omega
  have hpoly_le_B : numPolygonalizations S ≤ B := by
    have : 1 * numPolygonalizations S ≤ S.card * numPolygonalizations S :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsurr_le : numSurroundingPolygons S ≤ B ^ C₀ :=
    (hcyc S).trans (Nat.pow_le_pow_left hpoly_le_B C₀)
  have hBC0 : 1 ≤ B ^ C₀ := Nat.one_le_pow C₀ B (by omega)
  have hS1_le : S.card + 1 ≤ 2 * B := by omega
  have hpow6 : (S.card + 1) ^ 6 ≤ 64 * B ^ 6 := by
    calc (S.card + 1) ^ 6 ≤ (2 * B) ^ 6 := Nat.pow_le_pow_left hS1_le 6
      _ = 64 * B ^ 6 := by ring
  have hpow3 : (S.card + 1) ^ 3 ≤ 8 * B ^ 3 := by
    calc (S.card + 1) ^ 3 ≤ (2 * B) ^ 3 := Nat.pow_le_pow_left hS1_le 3
      _ = 8 * B ^ 3 := by ring
  have hB3_le : B ^ 3 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le_B6 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B (by omega)
  have hstep := (listPolygonalizations_spec S).2.2
  have hmain : (listPolygonalizations S).steps ≤ 75 * B ^ (C₀ + 6) := by
    have hmul : numSurroundingPolygons S * ((S.card + 1) ^ 6 + 2) ≤
        B ^ C₀ * (66 * B ^ 6) := Nat.mul_le_mul hsurr_le (by omega)
    have h1 : B ^ C₀ * (66 * B ^ 6) = 66 * B ^ (C₀ + 6) := by rw [pow_add]; ring
    have h2 : B ^ 6 ≤ B ^ (C₀ + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h75 : 75 ≤ B ^ 4 := by
    have : 3 ^ 4 ≤ B ^ 4 := Nat.pow_le_pow_left hB3 4
    omega
  calc (listPolygonalizations S).steps
      ≤ 75 * B ^ (C₀ + 6) := hmain
    _ ≤ B ^ 4 * B ^ (C₀ + 6) := Nat.mul_le_mul_right _ h75
    _ = B ^ (C₀ + 10) := by rw [← pow_add]; congr 1; omega

/-- Universal variant of Theorem `thm:cycle-alg` covering all finite point sets `S` (including
collinear point sets). -/
theorem exists_listPolygonalizations_steps_le_pow_all :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (listPolygonalizations S).steps ≤
        ((S.card + 2) * (numPolygonalizations S + 1)) ^ C := by
  obtain ⟨C₀, hC₀1, hcyc⟩ := exists_numSurroundingPolygons_le_pow
  refine ⟨C₀ + 12, by omega, fun S ↦ ?_⟩
  let B := (S.card + 2) * (numPolygonalizations S + 1)
  have hB2 : 2 ≤ B := by
    have : 2 * 1 ≤ (S.card + 2) * (numPolygonalizations S + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hS1_le_B : S.card + 1 ≤ B := by
    have : (S.card + 1) * 1 ≤ (S.card + 2) * (numPolygonalizations S + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpoly_le_B : numPolygonalizations S ≤ B := by
    have : 1 * numPolygonalizations S ≤ (S.card + 2) * (numPolygonalizations S + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsurr_le : numSurroundingPolygons S ≤ B ^ C₀ :=
    (hcyc S).trans (Nat.pow_le_pow_left hpoly_le_B C₀)
  have hpow6 : (S.card + 1) ^ 6 ≤ B ^ 6 := Nat.pow_le_pow_left hS1_le_B 6
  have hpow3 : (S.card + 1) ^ 3 ≤ B ^ 6 :=
    (Nat.pow_le_pow_left hS1_le_B 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1_le_B6 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B (by omega)
  have hstep := (listPolygonalizations_spec S).2.2
  have hmain : (listPolygonalizations S).steps ≤ 5 * B ^ (C₀ + 6) := by
    have hmul : numSurroundingPolygons S * ((S.card + 1) ^ 6 + 2) ≤
        B ^ C₀ * (3 * B ^ 6) := Nat.mul_le_mul hsurr_le (by omega)
    have h1 : B ^ C₀ * (3 * B ^ 6) = 3 * B ^ (C₀ + 6) := by rw [pow_add]; ring
    have h2 : B ^ 6 ≤ B ^ (C₀ + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h5 : 5 ≤ B ^ 6 := by
    have : 2 ^ 6 ≤ B ^ 6 := Nat.pow_le_pow_left hB2 6
    omega
  calc (listPolygonalizations S).steps
      ≤ 5 * B ^ (C₀ + 6) := hmain
    _ ≤ B ^ 6 * B ^ (C₀ + 6) := Nat.mul_le_mul_right _ h5
    _ = B ^ (C₀ + 12) := by rw [← pow_add]; congr 1; omega

/-! ### 3. Polynomial-Time Exact `inhull` Computation and Cycle Log-Counting Approximation -/

/-- Exact polynomial-time computation of `inhull S` (`O(|S|^4)` steps, testing interiority of
each point via Carathéodory triangles in `S`). -/
noncomputable def computeInhull (S : Finset (EuclideanSpace ℝ (Fin 2))) : Timed ℕ := by
  classical
  exact ⟨(ptEnum S).countP fun x ↦
    decide (x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))), (S.card + 1) ^ 4⟩

/-- `computeInhull S` computes `inhull S` exactly in `(S.card + 1) ^ 4` steps. -/
theorem computeInhull_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (computeInhull S).val = inhull S ∧ (computeInhull S).steps = (S.card + 1) ^ 4 := by
  classical
  refine ⟨?_, rfl⟩
  unfold computeInhull
  dsimp only
  rw [inhull_eq_card_interiorPoints, List.countP_eq_length_filter]
  have htf : ((ptEnum S).filter fun x ↦
      decide (x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))).toFinset =
      interiorPoints S := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, mem_ptEnum, decide_eq_true_eq,
      mem_interiorPoints_iff]
  rw [← htf, List.toFinset_card_of_nodup ((ptEnum_nodup S).filter _)]

/-- Polynomial-time constant-factor approximation to `log #surround(S)` and `log #poly(S)`
(Abstract L64, Section 1 L73, Section 4.5 L573): returns `m * (log (|S| / m) + 1)` where
`m = min (offline S) (inhull S)`. -/
noncomputable def approxLogCycles (S : Finset (EuclideanSpace ℝ (Fin 2))) : Timed ℝ :=
  let k := computeOffline S
  let h := computeInhull S
  let m : ℕ := min k.val h.val
  ⟨(m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1), k.steps + h.steps + 1⟩

/-- **Log-counting approximation for cycles** (Abstract L64, Section 1 L73, Section 4.5 L573):
`approxLogCycles S` runs in `O(|S|^4)` steps and approximates both `log #poly(S)` and
`log #surround(S)` to within universal positive constant factors for every finite planar point
set `S`. -/
theorem exists_approxLogCycles_const_factor :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        (approxLogCycles S).steps ≤ 3 * (S.card + 1) ^ 4 ∧
        c₂ * (approxLogCycles S).val ≤ Real.log (numPolygonalizations S : ℝ) ∧
        Real.log (numPolygonalizations S : ℝ) ≤ Real.log (numSurroundingPolygons S : ℝ) ∧
        Real.log (numSurroundingPolygons S : ℝ) ≤ C₂ * (approxLogCycles S).val := by
  obtain ⟨C_up, hCup_pos, hCup⟩ := exists_log_numSurroundingPolygons_le_min
  obtain ⟨c_lo, hclo_pos, hclo⟩ := exists_log_numPolygonalizations_ge_min
  refine ⟨c_lo, C_up, hclo_pos, hCup_pos, fun S ↦ ?_⟩
  obtain ⟨hk_val, hk_st⟩ := computeOffline_spec S
  obtain ⟨hh_val, hh_st⟩ := computeInhull_spec S
  have hval : (approxLogCycles S).val =
      ((min (offline S) (inhull S) : ℕ) : ℝ) *
        (Real.log ((S.card : ℝ) / ((min (offline S) (inhull S) : ℕ) : ℝ)) + 1) := by
    simp only [approxLogCycles, hk_val, hh_val]
  have hst : (approxLogCycles S).steps ≤ 3 * (S.card + 1) ^ 4 := by
    simp only [approxLogCycles, hk_st, hh_st]
    have h3 : S.card ^ 3 + 2 ≤ 2 * (S.card + 1) ^ 4 := by
      have : (S.card + 1) ^ 4 =
          S.card ^ 4 + 4 * S.card ^ 3 + 6 * S.card ^ 2 + 4 * S.card + 1 := by ring
      omega
    omega
  have hmono_log :
      Real.log (numPolygonalizations S : ℝ) ≤ Real.log (numSurroundingPolygons S : ℝ) := by
    by_cases hP0 : numPolygonalizations S = 0
    · rw [hP0, Nat.cast_zero, Real.log_zero]
      by_cases hS0 : numSurroundingPolygons S = 0
      · simp [hS0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hS0)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hP0)
        (by exact_mod_cast numPolygonalizations_le_numSurroundingPolygons S)
  exact ⟨hst, by rw [hval]; exact hclo S, hmono_log, by rw [hval]; exact hCup S⟩

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Ground Witness -/

/-- An explicit non-collinear planar 4-point configuration consisting of a triangle and an interior
point (`(0,0)`, `(3,0)`, `(0,3)`, `(1,1)`), serving as an unconditional non-degenerate witness for
the joint hypotheses of all main theorems. -/
noncomputable def triangleWithCenter : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[3, 0], !₂[0, 3], !₂[1, 1]}

/-- Unconditional joint non-vacuity witness on `triangleWithCenter`: cardinality 4, non-collinear,
strictly positive `offline` and `inhull`, and positive counts of all four non-crossing structures.
-/
theorem triangleWithCenter_witness :
    triangleWithCenter.card = 4 ∧
    ¬ Collinear ℝ (triangleWithCenter : Set (EuclideanSpace ℝ (Fin 2))) ∧
    1 ≤ offline triangleWithCenter ∧
    1 ≤ inhull triangleWithCenter ∧
    1 ≤ numNoncrossingHamPaths triangleWithCenter ∧
    1 ≤ numPolygonalizations triangleWithCenter ∧
    1 ≤ numSurroundingPolygons triangleWithCenter := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 3]
  let d : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hcard : triangleWithCenter.card = 4 := by
    unfold triangleWithCenter
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hor_abc : orient2D a b c = 9 := by
    rw [orient2D_eq]; simp [a, b, c]; norm_num
  have hnc : ¬ Collinear ℝ (triangleWithCenter : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have h0 : orient2D a b c = 0 := (collinear_triple_iff_orient2D_eq_zero a b c).mp
      (hcol.subset fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp [triangleWithCenter, a, b, c])
    linarith
  have hoff : 1 ≤ offline triangleWithCenter := by
    have hne : offline triangleWithCenter ≠ 0 := by
      intro h0; exact hnc ((offline_eq_zero_iff _).mp h0)
    exact Nat.pos_of_ne_zero hne
  have hd_int : d ∈ interiorPoints triangleWithCenter := by
    refine mem_interiorPoints_iff.mpr ⟨by simp [triangleWithCenter, d], ?_⟩
    have htri_sub : convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (triangleWithCenter : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_mono fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp [triangleWithCenter, a, b, c]
    have hsub : Metric.ball d (1 / 4) ⊆
        convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - 1| < 1 / 4 := by
        calc |z 0 - 1| = ‖(z - d) 0‖ := by simp [d]
          _ ≤ ‖z - d‖ := PiLp.norm_apply_le (z - d) 0
          _ < 1 / 4 := hz
      have h1 : |z 1 - 1| < 1 / 4 := by
        calc |z 1 - 1| = ‖(z - d) 1‖ := by simp [d]
          _ ≤ ‖z - d‖ := PiLp.norm_apply_le (z - d) 1
          _ < 1 / 4 := hz
      rw [abs_lt] at h0 h1
      rw [mem_convexHull_triple_iff (by linarith : orient2D a b c ≠ 0)]
      have hw1 : 0 ≤ baryWeight a b c z := by
        rw [baryWeight_eq, hor_abc]; simp only [b, c, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      have hw2 : 0 ≤ baryWeight b c a z := by
        rw [baryWeight_eq, orient2D_cyclic, hor_abc]
        simp only [a, c, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      have hw3 : 0 ≤ baryWeight c a b z := by
        rw [baryWeight_eq, orient2D_cyclic, orient2D_cyclic, hor_abc]
        simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      exact ⟨hw1, hw2, hw3⟩
    exact mem_interior.mpr ⟨Metric.ball d (1 / 4), hsub.trans htri_sub, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  have hinh : 1 ≤ inhull triangleWithCenter := by
    rw [inhull_eq_card_interiorPoints]; exact Finset.card_pos.mpr ⟨d, hd_int⟩
  have hham : 1 ≤ numNoncrossingHamPaths triangleWithCenter :=
    one_le_numNoncrossingHamPaths_of_nonempty ⟨a, by simp [triangleWithCenter, a]⟩
  have hpoly : 1 ≤ numPolygonalizations triangleWithCenter := by
    have hH3 : 3 ≤ (hullBoundaryPoints triangleWithCenter).card := by
      have htf : (hullBoundaryCycle triangleWithCenter).toFinset =
          hullBoundaryPoints triangleWithCenter := by
        ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
      have hlen : (hullBoundaryCycle triangleWithCenter).length =
          (hullBoundaryPoints triangleWithCenter).card := by
        rw [← htf, List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hnc)]
      have := three_le_length_hullBoundaryCycle hnc; omega
    have h3 := hH3.trans
      (card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos ⟨d, hd_int⟩)
    omega
  exact ⟨hcard, hnc, hoff, hinh, hham, hpoly,
    hpoly.trans (numPolygonalizations_le_numSurroundingPolygons _)⟩

end Papers.arxiv_2303_00147
