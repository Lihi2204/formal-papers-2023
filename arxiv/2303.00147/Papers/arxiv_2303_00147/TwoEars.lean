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
public import Papers.arxiv_2303_00147.HullBoundaryCycle
public import Papers.arxiv_2303_00147.PolygonSplitting
public import Papers.arxiv_2303_00147.PolygonDiagonal

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Polygon.Basic

/-!
# Two-Ears Theorem and Surrounding-Polygon Pocket-Ear Theorem

Proves the strong Two-Ears Theorem (every simple polygon with at least `4` vertices has an ear
disjoint from any designated edge) by strong induction on vertex count using
`exists_internal_diagonal_of_four_le_length` and `splitSimplePolygon_of_diagonal_zero`.

From this, proves the Pocket-Ear Theorem for surrounding polygons (Section 2, following
Yamanaka et al. 2021): every surrounding polygon of a non-collinear finite point set `S` that
contains at least one interior vertex admits an interior vertex whose deletion produces a
strictly shorter surrounding polygon of `S`. This directly justifies the reverse-search tree
of surrounding polygons rooted at the convex hull boundary cycle.

## Main results

* `exists_ear_avoiding_edge`: strong Two-Ears Theorem for arbitrary simple planar polygons
  (including `180°` collinear vertices).
* `exists_erase_isSurroundingPolygonSeq_of_gt_hullBoundary`: Pocket-Ear Theorem for
  surrounding polygons.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- If `K ⊆ filledHull L` and `L` is bounded in `ℂ`, then `filledHull K ⊆ filledHull L`. -/
theorem filledHull_subset_filledHull_of_subset {K L : Set ℂ}
    (hLb : Bornology.IsBounded L) (hsub : K ⊆ TauCeti.filledHull L) :
    TauCeti.filledHull K ⊆ TauCeti.filledHull L := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  have hconn : IsPreconnected (TauCeti.filledHull L)ᶜ :=
    (TauCeti.isConnected_compl_filledHull hrank hLb).isPreconnected
  have hunb : ¬ Bornology.IsBounded (TauCeti.filledHull L)ᶜ := by
    intro hb
    have hall : Bornology.IsBounded (Set.univ : Set ℂ) := by
      rw [← Set.union_compl_self (TauCeti.filledHull L)]
      exact (TauCeti.isBounded_filledHull.mpr hLb).union hb
    obtain ⟨R, hR⟩ := hall.subset_closedBall (0 : ℂ)
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hmem
    linarith [le_max_left R 0]
  calc TauCeti.filledHull K ⊆ TauCeti.filledHull (TauCeti.filledHull L) :=
        TauCeti.filledHull_mono hsub
    _ = TauCeti.filledHull L := TauCeti.filledHull_eq_self hconn hunb

/-- Explicit formula for the underlying natural number of `(finRotate n).symm i`. -/
theorem finRotate_symm_val_eq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((finRotate n).symm i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  have hrot : (finRotate n) ((finRotate n).symm i) = i := (finRotate n).apply_symm_apply i
  have hval := congrArg Fin.val hrot
  rw [finRotate_val_eq] at hval
  have hj := ((finRotate n).symm i).isLt
  have hi := i.isLt
  split_ifs with h0
  · by_contra hne
    have hlt : ((finRotate n).symm i).1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · by_cases hlast : ((finRotate n).symm i).1 + 1 = n
    · rw [hlast, Nat.mod_self] at hval; omega
    · have hlt : ((finRotate n).symm i).1 + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval; omega

/-- Helper: given a list `l` and a valid rotation offset `r`, shifting an index `a` of `l.rotate r`
back to `l` preserves `polyOfList`, predecessors, and successors. -/
theorem polyOfList_rotate_neighbors {l : List (EuclideanSpace ℝ (Fin 2))}
    (hn : 0 < l.length) (r : ℕ) (a : Fin (l.rotate r).length) :
    let i : Fin l.length := ⟨(a.1 + r) % l.length, Nat.mod_lt _ hn⟩
    polyOfList (l.rotate r) a = polyOfList l i ∧
    polyOfList (l.rotate r) ((finRotate (l.rotate r).length).symm a) =
      polyOfList l ((finRotate l.length).symm i) ∧
    polyOfList (l.rotate r) (finRotate (l.rotate r).length a) =
      polyOfList l (finRotate l.length i) := by
  have hlen : (l.rotate r).length = l.length := List.length_rotate l r
  refine ⟨?_, ?_, ?_⟩
  · rw [polyOfList_apply, polyOfList_apply, List.getElem_rotate]
  · rw [polyOfList_apply, polyOfList_apply, List.getElem_rotate]
    congr 1
    rw [finRotate_symm_val_eq (by omega), finRotate_symm_val_eq hn]
    have ha : a.1 < l.length := hlen ▸ a.isLt
    simp only [hlen]
    split_ifs with h1 h2 h3
    · rw [h1, zero_add] at h2
      have hdiv : l.length ∣ r := Nat.dvd_of_mod_eq_zero h2
      obtain ⟨q, rfl⟩ := hdiv
      rw [show l.length - 1 + l.length * q = (l.length - 1) + l.length * q by rfl,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [h1, zero_add] at h2
      have h1' : (l.length - 1 + r) % l.length = (l.length - 1 + r % l.length) % l.length := by
        simp [Nat.add_mod]
      rw [h1', show l.length - 1 + r % l.length = (r % l.length - 1) + l.length by
        have := Nat.mod_lt r hn; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt r hn; omega), h1, zero_add]
    · have hdiv : l.length ∣ a.1 + r := Nat.dvd_of_mod_eq_zero h3
      obtain ⟨q, hq⟩ := hdiv
      have hqpos : 0 < q := by
        by_contra hq0; push Not at hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      rw [show a.1 - 1 + r = (l.length - 1) + l.length * (q - 1) by
        have : l.length * q = l.length * (q - 1) + l.length := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hpos : 0 < (a.1 + r) % l.length := Nat.pos_of_ne_zero h3
      have hlt := Nat.mod_lt (a.1 + r) hn
      have hq : a.1 + r = l.length * ((a.1 + r) / l.length) + (a.1 + r) % l.length :=
        (Nat.div_add_mod (a.1 + r) l.length).symm
      rw [show a.1 - 1 + r = ((a.1 + r) % l.length - 1) + l.length * ((a.1 + r) / l.length) by
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [polyOfList_apply, polyOfList_apply, List.getElem_rotate]
    congr 1
    rw [finRotate_val_eq, finRotate_val_eq]
    simp only [hlen]
    calc ((a.1 + 1) % l.length + r) % l.length
        = (a.1 + 1 + r) % l.length := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (a.1 + r + 1) % l.length := by congr 1; omega
      _ = ((a.1 + r) % l.length + 1) % l.length := by
          rw [Nat.add_mod ((a.1 + r) % l.length), Nat.mod_mod, ← Nat.add_mod]

/-- **Strong Two-Ears Theorem**: Every simple planar polygon `l` with at least `4` vertices has
an ear vertex `i` that is not an endpoint of a given edge `k` (i.e. `i ≠ k` and
`i ≠ finRotate l.length k`), whose incident chord `openSegment ℝ (prev i) (next i)` lies strictly
inside `polygonInterior l`. -/
theorem exists_ear_avoiding_edge :
    ∀ (n : ℕ) (l : List (EuclideanSpace ℝ (Fin 2))),
      l.length = n → IsSimplePolygonList l → 4 ≤ n →
      ∀ k : Fin l.length,
        ∃ i : Fin l.length,
          i ≠ k ∧ i ≠ finRotate l.length k ∧
          openSegment ℝ (polyOfList l ((finRotate l.length).symm i))
            (polyOfList l (finRotate l.length i)) ⊆ polygonInterior l := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hlen hl h4 k
    have hn_pos : 0 < l.length := by omega
    obtain ⟨a, b, hba, hb_next, ha_next, hdiag⟩ :=
      exists_internal_diagonal_of_four_le_length hl (by omega)
    let r : ℕ := a.1
    let l' := l.rotate r
    have hl' : IsSimplePolygonList l' := (isSimplePolygonList_rotate_iff l r).mpr hl
    have hlen' : l'.length = l.length := List.length_rotate l r
    let j : ℕ := (b.1 + l.length - a.1) % l.length
    have hj_lt : j < l'.length := by rw [hlen']; exact Nat.mod_lt _ hn_pos
    have h0_eq : l'[0]'(by omega) = polyOfList l a := by
      simp [l', r, List.getElem_rotate, polyOfList_apply, Nat.mod_eq_of_lt a.isLt]
    have hj_eq : l'[j]'hj_lt = polyOfList l b := by
      simp only [l', r, List.getElem_rotate, polyOfList_apply]
      congr 1; dsimp only [j]
      rw [Nat.mod_add_mod, show b.1 + l.length - a.1 + a.1 = b.1 + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hj_formula : (a.1 ≤ b.1 ∧ j = b.1 - a.1) ∨ (b.1 < a.1 ∧ j = b.1 + l.length - a.1) := by
      by_cases hab : a.1 ≤ b.1
      · refine Or.inl ⟨hab, ?_⟩
        dsimp only [j]
        rw [show b.1 + l.length - a.1 = (b.1 - a.1) + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · refine Or.inr ⟨by omega, ?_⟩
        dsimp only [j]; exact Nat.mod_eq_of_lt (by omega)
    have hj2 : 2 ≤ j := by
      by_contra hlt; push Not at hlt
      rcases hj_formula with ⟨hab, hjeq⟩ | ⟨hab, hjeq⟩
      · by_cases h0 : j = 0
        · exact hba (Fin.ext (by omega))
        · apply hb_next; ext; rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases h0 : j = 0
        · omega
        · apply hb_next; ext
          rw [finRotate_val_eq, show a.1 + 1 = l.length by omega, Nat.mod_self]; omega
    have hjlt : j + 1 < l'.length := by
      by_contra hge; push Not at hge
      rcases hj_formula with ⟨hab, hjeq⟩ | ⟨hab, hjeq⟩
      · apply ha_next; ext
        rw [finRotate_val_eq, show b.1 + 1 = l.length by omega, Nat.mod_self]; omega
      · apply ha_next; ext; rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hdiag' : openSegment ℝ (l'[0]'(by omega)) (l'[j]'hj_lt) ⊆ polygonInterior l' := by
      rw [h0_eq, hj_eq, polygonInterior_rotate]; exact hdiag
    obtain ⟨hsimp1, hsimp2, hlen1, hlen2, _, _, _, hint_union⟩ :=
      splitSimplePolygon_of_diagonal_zero hl' hj2 hjlt hdiag'
    let l₁ := l'.take (j + 1)
    let l₂ := (l'[0]'(by omega)) :: l'.drop j
    have hlen1' : l₁.length = j + 1 := hlen1
    have hlen2' : l₂.length = l'.length - j + 1 := hlen2
    have hint1_sub : polygonInterior l₁ ⊆ polygonInterior l' := by
      intro x hx
      have hx' : x ∈ polygonInterior l₁ ∪ polygonInterior l₂ := Or.inl hx
      rw [hint_union] at hx'; exact hx'.1
    have hint2_sub : polygonInterior l₂ ⊆ polygonInterior l' := by
      intro x hx
      have hx' : x ∈ polygonInterior l₁ ∪ polygonInterior l₂ := Or.inr hx
      rw [hint_union] at hx'; exact hx'.1
    -- Shift target edge index `k` into `l'`.
    let k' : Fin l'.length :=
      ⟨(k.1 + l.length - r) % l.length, by rw [hlen']; exact Nat.mod_lt _ hn_pos⟩
    have hk'_back : (k'.1 + r) % l.length = k.1 := by
      dsimp only [k']
      rw [Nat.mod_add_mod, show k.1 + l.length - r + r = k.1 + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    -- Helper: lift an ear index `m : Fin l'.length` back to `l`.
    have lift_ear : ∀ m : Fin l'.length, m ≠ k' → m ≠ finRotate l'.length k' →
        openSegment ℝ (polyOfList l' ((finRotate l'.length).symm m))
          (polyOfList l' (finRotate l'.length m)) ⊆ polygonInterior l' →
        ∃ i : Fin l.length, i ≠ k ∧ i ≠ finRotate l.length k ∧
          openSegment ℝ (polyOfList l ((finRotate l.length).symm i))
            (polyOfList l (finRotate l.length i)) ⊆ polygonInterior l := by
      intro m hmk1 hmk2 hseg
      obtain ⟨_, hprev, hnext⟩ := polyOfList_rotate_neighbors hn_pos r m
      let i : Fin l.length := ⟨(m.1 + r) % l.length, Nat.mod_lt _ hn_pos⟩
      refine ⟨i, ?_, ?_, ?_⟩
      · intro hik
        apply hmk1; ext
        have hm : m.1 < l.length := hlen' ▸ m.isLt
        have hk'lt : k'.1 < l.length := hlen' ▸ k'.isLt
        have heq : (m.1 + r) % l.length = (k'.1 + r) % l.length := by
          rw [hk'_back]; exact congrArg Fin.val hik
        have hsub : (m.1 + r + (l.length - r)) % l.length =
            (k'.1 + r + (l.length - r)) % l.length := by
          rw [Nat.add_mod (m.1 + r), heq, ← Nat.add_mod]
        rw [show m.1 + r + (l.length - r) = m.1 + l.length by omega,
          show k'.1 + r + (l.length - r) = k'.1 + l.length by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk'lt] at hsub
        exact hsub
      · intro hik
        apply hmk2; ext
        have hm : m.1 < l.length := hlen' ▸ m.isLt
        have hk'lt : k'.1 < l.length := hlen' ▸ k'.isLt
        have hrot_k' : ((finRotate l'.length k').1 + r) % l.length = (finRotate l.length k).1 := by
          rw [finRotate_val_eq, finRotate_val_eq]; simp only [hlen']
          rw [Nat.mod_add_mod, show k'.1 + 1 + r = (k'.1 + r) + 1 by omega,
            Nat.add_mod (k'.1 + r) 1, hk'_back]; simp [Nat.add_mod]
        have heq : (m.1 + r) % l.length = ((finRotate l'.length k').1 + r) % l.length := by
          rw [hrot_k']; exact congrArg Fin.val hik
        have hsub : (m.1 + r + (l.length - r)) % l.length =
            ((finRotate l'.length k').1 + r + (l.length - r)) % l.length := by
          rw [Nat.add_mod (m.1 + r), heq, ← Nat.add_mod]
        have hfk : (finRotate l'.length k').1 < l.length := hlen' ▸ (finRotate l'.length k').isLt
        rw [show m.1 + r + (l.length - r) = m.1 + l.length by omega,
          show (finRotate l'.length k').1 + r + (l.length - r) =
            (finRotate l'.length k').1 + l.length by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hfk] at hsub
        exact hsub
      · rw [← hprev, ← hnext, ← polygonInterior_rotate l r]; exact hseg
    by_cases hkside : k'.1 < j
    · -- Edge `k'` lies in `l₁`; find an ear in `l₂` avoiding its closing diagonal edge `0`.
      by_cases hlen2_3 : l₂.length = 3
      · have hj_last : j = l'.length - 2 := by omega
        let m : Fin l'.length := ⟨j + 1, hjlt⟩
        have hmk1 : m ≠ k' := by intro h; have := congrArg Fin.val h; dsimp only [m] at this; omega
        have hmk2 : m ≠ finRotate l'.length k' := by
          intro h; have := congrArg Fin.val h
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)] at this
          dsimp only [m] at this; omega
        have hprev_m : polyOfList l' ((finRotate l'.length).symm m) = l'[j]'hj_lt := by
          rw [polyOfList_apply]; congr 1
          rw [finRotate_symm_val_eq (by omega)]; dsimp only [m]; simp
        have hnext_m : polyOfList l' (finRotate l'.length m) = l'[0]'(by omega) := by
          rw [polyOfList_apply]; congr 1
          rw [finRotate_val_eq]; dsimp only [m]
          rw [show j + 1 + 1 = l'.length by omega, Nat.mod_self]
        refine lift_ear m hmk1 hmk2 ?_
        rw [hprev_m, hnext_m, openSegment_symm]; exact hdiag'
      · have hlen2_4 : 4 ≤ l₂.length := by omega
        obtain ⟨e, he0, he1, heseg⟩ :=
          ih l₂.length (by omega) l₂ rfl hsimp2 hlen2_4 ⟨0, by omega⟩
        have he_ge2 : 2 ≤ e.1 := by
          by_contra hlt; push Not at hlt
          by_cases h0 : e.1 = 0
          · exact he0 (Fin.ext h0)
          · apply he1; ext; rw [finRotate_val_eq]; dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        have he_lt : e.1 < l'.length - j + 1 := by omega
        let m : Fin l'.length := ⟨j + e.1 - 1, by omega⟩
        have hmk1 : m ≠ k' := by intro h; have := congrArg Fin.val h; dsimp only [m] at this; omega
        have hmk2 : m ≠ finRotate l'.length k' := by
          intro h; have := congrArg Fin.val h
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)] at this
          dsimp only [m] at this; omega
        have hget2 : ∀ t : ℕ, 0 < t → (ht : t < l₂.length) →
            l₂[t]'ht = l'[j + t - 1]'(by omega) := by
          intro t ht0 ht
          cases t with
          | zero => omega
          | succ s =>
            change (l'.drop j)[s]'(by rw [List.length_drop]; omega) = l'[j + (s + 1) - 1]'(by omega)
            rw [List.getElem_drop]; congr 1
        have hprev_eq : polyOfList l' ((finRotate l'.length).symm m) =
            polyOfList l₂ ((finRotate l₂.length).symm e) := by
          rw [polyOfList_apply, polyOfList_apply, hget2 _
            (by rw [finRotate_symm_val_eq (by omega)]; split_ifs <;> omega) _]
          congr 1
          rw [finRotate_symm_val_eq (by omega), finRotate_symm_val_eq (by omega)]
          dsimp only [m]; split_ifs <;> omega
        have hnext_eq : polyOfList l' (finRotate l'.length m) =
            polyOfList l₂ (finRotate l₂.length e) := by
          rw [polyOfList_apply, polyOfList_apply]
          by_cases helast : e.1 + 1 = l₂.length
          · have h1 : (finRotate l₂.length e).1 = 0 := by
              rw [finRotate_val_eq, helast, Nat.mod_self]
            have h2 : (finRotate l'.length m).1 = 0 := by
              rw [finRotate_val_eq]; dsimp only [m]
              rw [show j + e.1 - 1 + 1 = l'.length by omega, Nat.mod_self]
            simp only [h1, h2, l₂, List.getElem_cons_zero]
          · have h1 : (finRotate l₂.length e).1 = e.1 + 1 := by
              rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
            have h2 : (finRotate l'.length m).1 = j + e.1 := by
              rw [finRotate_val_eq]; dsimp only [m]
              rw [show j + e.1 - 1 + 1 = j + e.1 by omega]; exact Nat.mod_eq_of_lt (by omega)
            rw [hget2 _ (by omega) _]; congr 1; omega
        refine lift_ear m hmk1 hmk2 ?_
        rw [hprev_eq, hnext_eq]; exact heseg.trans hint2_sub
    · -- Edge `k'` lies in `l₂`; find an ear in `l₁` avoiding its closing diagonal edge `j`.
      push Not at hkside
      by_cases hlen1_3 : l₁.length = 3
      · have hj_eq2 : j = 2 := by omega
        let m : Fin l'.length := ⟨1, by omega⟩
        have hmk1 : m ≠ k' := by intro h; have := congrArg Fin.val h; dsimp only [m] at this; omega
        have hmk2 : m ≠ finRotate l'.length k' := by
          intro h; have := congrArg Fin.val h
          rw [finRotate_val_eq] at this
          have hk'lt := k'.isLt
          by_cases hklast : k'.1 + 1 = l'.length
          · rw [hklast, Nat.mod_self] at this; dsimp only [m] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; dsimp only [m] at this; omega
        have hprev_m : polyOfList l' ((finRotate l'.length).symm m) = l'[0]'(by omega) := by
          rw [polyOfList_apply]; congr 1
          rw [finRotate_symm_val_eq (by omega)]; dsimp only [m]; simp
        have hnext_m : polyOfList l' (finRotate l'.length m) = l'[j]'hj_lt := by
          rw [polyOfList_apply]; congr 1
          rw [finRotate_val_eq]; dsimp only [m]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine lift_ear m hmk1 hmk2 ?_
        rw [hprev_m, hnext_m]; exact hdiag'
      · have hlen1_4 : 4 ≤ l₁.length := by omega
        obtain ⟨e, hej, he0, heseg⟩ :=
          ih l₁.length (by omega) l₁ rfl hsimp1 hlen1_4 ⟨j, by omega⟩
        have he_ne_0 : e.1 ≠ 0 := by
          intro h0; apply he0; ext
          rw [finRotate_val_eq]; dsimp only; rw [show j + 1 = l₁.length by omega, Nat.mod_self]
          exact h0
        have he_ne_j : e.1 ≠ j := fun hj' ↦ hej (Fin.ext hj')
        have he_lt_j : e.1 < j := by have := e.isLt; omega
        let m : Fin l'.length := ⟨e.1, by omega⟩
        have hmk1 : m ≠ k' := by intro h; have := congrArg Fin.val h; dsimp only [m] at this; omega
        have hmk2 : m ≠ finRotate l'.length k' := by
          intro h; have := congrArg Fin.val h
          rw [finRotate_val_eq] at this
          have hk'lt := k'.isLt
          by_cases hklast : k'.1 + 1 = l'.length
          · rw [hklast, Nat.mod_self] at this; dsimp only [m] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; dsimp only [m] at this; omega
        have hprev_eq : polyOfList l' ((finRotate l'.length).symm m) =
            polyOfList l₁ ((finRotate l₁.length).symm e) := by
          rw [polyOfList_apply, polyOfList_apply]
          have hget : l₁[((finRotate l₁.length).symm e).1] =
              l'[((finRotate l₁.length).symm e).1]'(by
                have := ((finRotate l₁.length).symm e).isLt; omega) := by
            simp only [l₁, List.getElem_take]
          rw [hget]; congr 1
          rw [finRotate_symm_val_eq (by omega), finRotate_symm_val_eq (by omega)]
          dsimp only [m]; split_ifs <;> omega
        have hnext_eq : polyOfList l' (finRotate l'.length m) =
            polyOfList l₁ (finRotate l₁.length e) := by
          rw [polyOfList_apply, polyOfList_apply]
          have hget : l₁[(finRotate l₁.length e).1] =
              l'[(finRotate l₁.length e).1]'(by have := (finRotate l₁.length e).isLt; omega) := by
            simp only [l₁, List.getElem_take]
          rw [hget]; congr 1
          rw [finRotate_val_eq, finRotate_val_eq]; dsimp only [m]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        refine lift_ear m hmk1 hmk2 ?_
        rw [hprev_eq, hnext_eq]; exact heseg.trans hint1_sub

/-- At a strict linear-functional minimum vertex `iv` of a simple polygon `l`, the two incident
edges are not collinear (`orient2D u v w ≠ 0`). -/
theorem orient2D_ne_zero_at_strict_min {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (iv : Fin l.length)
    (hφ_u : φ (polyOfList l iv) < φ (polyOfList l ((finRotate l.length).symm iv)))
    (hφ_w : φ (polyOfList l iv) < φ (polyOfList l (finRotate l.length iv))) :
    orient2D (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
      (polyOfList l (finRotate l.length iv)) ≠ 0 := by
  rcases isSimplePolygonList_iff.mp hl with ⟨hlen_l, hnd_l, _⟩
  let iu : Fin l.length := (finRotate l.length).symm iv
  let iw : Fin l.length := finRotate l.length iv
  let u := polyOfList l iu
  let v := polyOfList l iv
  let w := polyOfList l iw
  have hrot_u : finRotate l.length iu = iv := (finRotate l.length).apply_symm_apply iv
  have hrot_v : finRotate l.length iv = iw := rfl
  have hiu_ne_iv : iu ≠ iv := fun h ↦ finRotate_ne_self (by omega) iu (hrot_u.trans h.symm)
  have hiu_ne_iw : iu ≠ iw := by
    intro h
    have hv := congrArg Fin.val (show finRotate l.length (finRotate l.length iu) = iu by
      rw [hrot_u, hrot_v, ← h])
    rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod] at hv
    have hi := iu.isLt
    by_cases h2 : iu.1 + 2 < l.length
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · rw [show iu.1 + 2 = (iu.1 + 2 - l.length) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have huv_ne : u ≠ v := fun h ↦ hφ_u.ne' (congrArg φ h)
  have hwv_ne : w ≠ v := fun h ↦ hφ_w.ne' (congrArg φ h)
  intro h0
  have h0' : orient2D v u w = 0 := by rw [orient2D_swap_ab, h0, neg_zero]
  have hlin : ∃ t : ℝ, w - v = t • (u - v) := by
    by_cases hdx : u 0 - v 0 ≠ 0
    · refine ⟨(w 0 - v 0) / (u 0 - v 0), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq] at h0'; field_simp [hdx]; linarith
    · push Not at hdx
      have hdy : u 1 - v 1 ≠ 0 := fun hdy ↦ huv_ne (eq_of_coord_eq (by linarith) (by linarith))
      refine ⟨(w 1 - v 1) / (u 1 - v 1), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq, hdx, zero_mul, zero_sub, neg_eq_zero] at h0'
        have hw0 : w 0 - v 0 = 0 := (mul_eq_zero.mp h0').resolve_left hdy
        rw [hw0, hdx, mul_zero]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]
  obtain ⟨t, ht⟩ := hlin
  have ht0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
  have ht1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at ht0 ht1
  have hφ_eq : φ w - φ v = t * (φ u - φ v) := by
    have := congrArg φ ht; rw [map_sub, map_smul, map_sub, smul_eq_mul] at this; exact this
  have ht_pos : 0 < t := by nlinarith
  have hnc := hl.segmentsNoncrossing hiu_ne_iv
  rw [hrot_u, hrot_v, segmentsNoncrossing_iff] at hnc
  rcases le_or_gt t 1 with ht1_le | ht1_gt
  · have hw_seg : w ∈ segment ℝ u v := by
      rw [segment_symm]
      refine ⟨1 - t, t, by linarith, ht_pos.le, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have hpair := hnc ⟨hw_seg, right_mem_segment ℝ v w⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair.1 with hw_u | hw_v
    · dsimp only [w, u] at hw_u
      rw [polyOfList_apply, polyOfList_apply] at hw_u
      exact hiu_ne_iw (Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp hw_u.symm))
    · exact hwv_ne hw_v
  · have hu_seg : u ∈ segment ℝ v w := by
      refine ⟨1 - t⁻¹, t⁻¹, by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht1_gt.le,
        inv_nonneg.mpr ht_pos.le, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']; linarith
    have hpair := hnc ⟨left_mem_segment ℝ u v, hu_seg⟩
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    rcases hpair.2 with hu_v | hu_w
    · exact huv_ne hu_v
    · dsimp only [u, w] at hu_w
      rw [polyOfList_apply, polyOfList_apply] at hu_w
      exact hiu_ne_iw (Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp hu_w))

/-- Deleting vertex `k` from a surrounding polygon `l` (with `4 ≤ l.length`) whose new shortcut
chord `openSegment ℝ (prev k) (next k)` is disjoint from `polygonFilledHull l` produces a valid
surrounding polygon `l.eraseIdx k.1` of `S`. -/
theorem isSurroundingPolygonSeq_eraseIdx_of_disjoint_filledHull
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSurroundingPolygonSeq S l)
    (h4 : 4 ≤ l.length) (k : Fin l.length) (hk_int : l[k.1] ∈ interiorPoints S)
    (hdisj : Disjoint (openSegment ℝ (polyOfList l ((finRotate l.length).symm k))
      (polyOfList l (finRotate l.length k))) (polygonFilledHull l)) :
    IsSurroundingPolygonSeq S (l.eraseIdx k.1) := by
  classical
  rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsp, hsurr⟩
  rcases isSimplePolygonSeq_iff.mp hsp with ⟨hlen, hnd, hsubS, hsimp, hopenS⟩
  have hlist : IsSimplePolygonList l := isSimplePolygonList_iff.mpr ⟨hlen, hnd, hsimp⟩
  let l' := l.eraseIdx k.1
  have hlen' : l'.length = l.length - 1 := List.length_eraseIdx_of_lt k.isLt
  have hnd' : l'.Nodup := hnd.eraseIdx k.1
  have hsubS' : ∀ p ∈ l', p ∈ S := fun p hp ↦ hsubS p (List.mem_of_mem_eraseIdx hp)
  -- Rotate `l` so that `k` sits at the last index `n - 1` (easier indexing for eraseIdx).
  -- Actually we directly characterize edges of `l'`: every edge of `l'` is either an edge of `l`
  -- not incident to `k`, or the shortcut edge `(prev k, next k)`.
  let u := polyOfList l ((finRotate l.length).symm k)
  let w := polyOfList l k
  let v := polyOfList l (finRotate l.length k)
  have huv_ne : u ≠ v := by
    intro h
    dsimp only [u, v] at h
    rw [polyOfList_apply, polyOfList_apply] at h
    have hidx : ((finRotate l.length).symm k).1 = (finRotate l.length k).1 :=
      (List.Nodup.getElem_inj_iff hnd).mp h
    have h1 := finRotate_symm_val_eq (by omega) k
    have h2 := finRotate_val_eq (n := l.length) k
    have hk := k.isLt
    rw [h1, h2] at hidx
    split_ifs at hidx with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hidx; omega
    · by_cases hlast : k.1 + 1 = l.length
      · rw [hlast, Nat.mod_self] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega
  have hget_erase : ∀ (i : ℕ) (hi : i < l'.length),
      l'[i]'hi = if i < k.1 then l[i]'(by omega) else l[i + 1]'(by omega) := by
    intro i hi
    dsimp only [l']
    split_ifs with h
    · exact List.getElem_eraseIdx_of_lt (by omega) h
    · exact List.getElem_eraseIdx_of_ge (by omega) (by omega)
  -- Index map from `Fin l'.length` into `Fin l.length` avoiding `k`.
  let ι : Fin l'.length → Fin l.length := fun a ↦
    if h : a.1 < k.1 then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by have := a.isLt; omega⟩
  have hι_val : ∀ a : Fin l'.length, (ι a).1 = if a.1 < k.1 then a.1 else a.1 + 1 := by
    intro a; dsimp only [ι]; split_ifs <;> rfl
  have hι_ne_k : ∀ a : Fin l'.length, ι a ≠ k := by
    intro a h
    have hv := congrArg Fin.val h
    rw [hι_val] at hv; split_ifs at hv <;> omega
  have hι_get : ∀ a : Fin l'.length, polyOfList l' a = polyOfList l (ι a) := by
    intro a
    rw [polyOfList_apply, polyOfList_apply, hget_erase a.1 a.isLt]
    dsimp only [ι]; split_ifs <;> rfl
  -- Unique shortcut index in `l'` whose edge is `(u, v)`.
  let a_cut : Fin l'.length :=
    if h : k.1 = 0 then ⟨l'.length - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
  have ha_cut_val : a_cut.1 = if k.1 = 0 then l'.length - 1 else k.1 - 1 := by
    dsimp only [a_cut]; split_ifs <;> rfl
  have hι_acut : ι a_cut = (finRotate l.length).symm k := by
    ext; rw [hι_val, ha_cut_val, finRotate_symm_val_eq (by omega)]
    split_ifs <;> omega
  have hι_acut_next : ι (finRotate l'.length a_cut) = finRotate l.length k := by
    ext; rw [hι_val, finRotate_val_eq (n := l.length)]
    have hk := k.isLt
    by_cases h0 : k.1 = 0
    · have hrot : (finRotate l'.length a_cut).1 = 0 := by
        rw [finRotate_val_eq, ha_cut_val, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)),
          show l'.length - 1 + 1 = l'.length by omega, Nat.mod_self]
      rw [hrot, h0, zero_add, Nat.mod_eq_of_lt (by omega)]; simp
    · by_cases hlast : k.1 + 1 = l.length
      · have hrot : (finRotate l'.length a_cut).1 = 0 := by
          rw [finRotate_val_eq, ha_cut_val, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
            show k.1 - 1 + 1 = l'.length by omega, Nat.mod_self]
        rw [hrot, hlast, Nat.mod_self]; simp [show 0 < k.1 by omega]
      · have hrot : (finRotate l'.length a_cut).1 = k.1 := by
          rw [finRotate_val_eq, ha_cut_val, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
            show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hrot, Nat.mod_eq_of_lt (by omega)]; simp
  have hι_rot_ne : ∀ a : Fin l'.length, a ≠ a_cut →
      ι (finRotate l'.length a) = finRotate l.length (ι a) := by
    intro a ha
    ext; rw [hι_val, finRotate_val_eq (n := l.length), hι_val]
    have ha_lt := a.isLt; have hk := k.isLt
    have ha_ne : a.1 ≠ a_cut.1 := fun h ↦ ha (Fin.ext h)
    rw [ha_cut_val] at ha_ne
    by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceIte] at ha_ne
      have hrot : (finRotate l'.length a).1 = a.1 + 1 := by
        rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, h0]; simp only [not_lt_zero, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [h0, ↓reduceIte] at ha_ne
      by_cases hal : a.1 < k.1
      · have halt : a.1 + 1 < k.1 := by omega
        have hrot : (finRotate l'.length a).1 = a.1 + 1 := by
          rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
        rw [hrot]; simp only [hal, halt, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]
      · simp only [hal, ↓reduceIte]
        by_cases halast : a.1 + 1 = l'.length
        · have hrot : (finRotate l'.length a).1 = 0 := by
            rw [finRotate_val_eq, halast, Nat.mod_self]
          rw [hrot]; simp only [show 0 < k.1 by omega, ↓reduceIte,
            show a.1 + 1 + 1 = l.length by omega, Nat.mod_self]
        · have hrot : (finRotate l'.length a).1 = a.1 + 1 := by
            rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
          rw [hrot]; simp only [show ¬ (a.1 + 1 < k.1) by omega, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
  -- Show `openSegment ℝ u v` is disjoint from every edge of `l` (and from `S`).
  have huv_disj_bd : Disjoint (openSegment ℝ u v) ((polyOfList l).boundary ℝ) :=
    hdisj.mono_right (fun x hx ↦ mem_polygonFilledHull_iff.mpr
      (TauCeti.subset_filledHull ⟨x, hx, rfl⟩))
  have huv_disj_S : Disjoint (openSegment ℝ u v) (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    hdisj.mono_right hsurr
  have hnc_uv_edge : ∀ j : Fin l.length,
      SegmentsNoncrossing u v (polyOfList l j) (polyOfList l (finRotate l.length j)) := by
    intro j
    rw [segmentsNoncrossing_iff]
    intro x ⟨hx1, hx2⟩
    rcases mem_segment_iff_open_or_end.mp hx1 with hopen | rfl | rfl
    · exfalso
      exact Set.disjoint_left.mp huv_disj_bd hopen
        (by simp only [Polygon.boundary, Set.mem_iUnion]; exact ⟨j, by
          rw [polyOfList_edgeSet_eq_segment]; exact hx2⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      by_contra hnot
      have hj1 : ((finRotate l.length).symm k) ≠ j := fun h ↦
        hnot (Or.inl (by dsimp only [u]; rw [h]))
      have hj2 : ((finRotate l.length).symm k) ≠ finRotate l.length j := fun h ↦
        hnot (Or.inr (Set.mem_singleton_iff.mpr (by dsimp only [u]; rw [h])))
      exact hsimp.apply_notMem_edgeSet hj1 hj2 (by rw [polyOfList_edgeSet_eq_segment]; exact hx2)
    · refine ⟨Or.inr rfl, ?_⟩
      by_contra hnot
      have hj1 : finRotate l.length k ≠ j := fun h ↦
        hnot (Or.inl (by dsimp only [v]; rw [h]))
      have hj2 : finRotate l.length k ≠ finRotate l.length j := fun h ↦
        hnot (Or.inr (Set.mem_singleton_iff.mpr (by dsimp only [v]; rw [h])))
      exact hsimp.apply_notMem_edgeSet hj1 hj2 (by rw [polyOfList_edgeSet_eq_segment]; exact hx2)
  have hlist' : IsSimplePolygonList l' := by
    refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hnd' fun a b hab ↦ ?_
    by_cases ha : a = a_cut
    · subst ha
      have hb : b ≠ a_cut := hab.symm
      rw [hι_get a_cut, hι_get (finRotate l'.length a_cut), hι_acut, hι_acut_next,
        hι_get b, hι_get (finRotate l'.length b), hι_rot_ne b hb]
      exact hnc_uv_edge (ι b)
    · by_cases hb : b = a_cut
      · subst hb
        rw [hι_get a_cut, hι_get (finRotate l'.length a_cut), hι_acut, hι_acut_next,
          hι_get a, hι_get (finRotate l'.length a), hι_rot_ne a ha]
        exact segmentsNoncrossing_iff.mpr fun x ⟨h1, h2⟩ ↦
          (segmentsNoncrossing_iff.mp (hnc_uv_edge (ι a)) ⟨h2, h1⟩).symm
      · rw [hι_get a, hι_get (finRotate l'.length a), hι_rot_ne a ha,
          hι_get b, hι_get (finRotate l'.length b), hι_rot_ne b hb]
        have hι_ne : ι a ≠ ι b := by
          intro heq
          apply hab; ext
          have hv := congrArg Fin.val heq
          rw [hι_val, hι_val] at hv; split_ifs at hv <;> omega
        exact hlist.segmentsNoncrossing hι_ne
  have hsp' : IsSimplePolygonSeq S l' := by
    rcases isSimplePolygonList_iff.mp hlist' with ⟨hlen'', hnd'', hsimp''⟩
    refine isSimplePolygonSeq_iff.mpr ⟨hlen'', hnd'', hsubS', hsimp'', fun a ↦ ?_⟩
    by_cases ha : a = a_cut
    · subst ha
      rw [hι_get a_cut, hι_get (finRotate l'.length a_cut), hι_acut, hι_acut_next]
      exact huv_disj_S
    · rw [hι_get a, hι_get (finRotate l'.length a), hι_rot_ne a ha]
      exact hopenS (ι a)
  -- Show `polygonFilledHull l ⊆ polygonFilledHull l'` via shared wedge at a 3rd hull vertex!
  have hbd'_sub : (polyOfList l').boundary ℝ ⊆ (polyOfList l).boundary ℝ ∪ openSegment ℝ u v := by
    intro x hx
    simp only [Polygon.boundary, Set.mem_iUnion] at hx
    rcases hx with ⟨a, ha⟩
    rw [polyOfList_edgeSet_eq_segment] at ha
    by_cases hac : a = a_cut
    · subst hac
      rw [hι_get a_cut, hι_get (finRotate l'.length a_cut), hι_acut, hι_acut_next] at ha
      rcases mem_segment_iff_open_or_end.mp ha with hopen | rfl | rfl
      · exact Or.inr hopen
      · refine Or.inl ?_
        simp only [Polygon.boundary, Set.mem_iUnion]
        exact ⟨(finRotate l.length).symm k, by
          rw [polyOfList_edgeSet_eq_segment]; exact left_mem_segment _ _ _⟩
      · refine Or.inl ?_
        simp only [Polygon.boundary, Set.mem_iUnion]
        exact ⟨finRotate l.length k, by
          rw [polyOfList_edgeSet_eq_segment]; exact left_mem_segment _ _ _⟩
    · refine Or.inl ?_
      simp only [Polygon.boundary, Set.mem_iUnion]
      refine ⟨ι a, ?_⟩
      rw [polyOfList_edgeSet_eq_segment]
      rw [hι_get a, hι_get (finRotate l'.length a), hι_rot_ne a hac] at ha
      exact ha
  have hint_disj_bd' : Disjoint (polygonInterior l) ((polyOfList l').boundary ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hbd'
    rcases hbd'_sub hbd' with hbd | hopen
    · exact (mem_polygonInterior_iff.mp hx).2 hbd
    · exact Set.disjoint_left.mp hdisj hopen (mem_polygonInterior_iff.mp hx).1
  -- Pick a hull vertex `h ∈ hullVertices S` with `h ≠ u` and `h ≠ v`.
  have h3hv : 3 ≤ (hullVertices S).card := three_le_card_hullVertices_of_not_collinear hnc
  have hex_hv : ∃ h ∈ hullVertices S, h ≠ u ∧ h ≠ v := by
    have hlt : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))).card < (hullVertices S).card := by
      calc ({u, v} : Finset _).card ≤ 2 := Finset.card_le_two
        _ < (hullVertices S).card := by omega
    obtain ⟨h, hh, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨h, hh, hnot.1, hnot.2⟩
  obtain ⟨h, hh_hv, hh_ne_u, hh_ne_v⟩ := hex_hv
  have hh_hb : h ∈ hullBoundaryPoints S := hullVertices_subset_hullBoundaryPoints S hh_hv
  have hh_ne_w : h ≠ w := by
    intro heq
    have hmem_int := (mem_interiorPoints_iff.mp hk_int).2
    have hnot_int := (mem_hullBoundaryPoints_iff.mp hh_hb).2.2
    rw [heq, show w = l[k.1] from polyOfList_apply l k] at hnot_int
    exact hnot_int hmem_int
  have hh_in_l : h ∈ l := hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hh_hb
  have hh_in_l' : h ∈ l' := by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hh_in_l
    have hmk : m ≠ k.1 := fun h0 ↦ hh_ne_w (by dsimp only [w]; rw [polyOfList_apply]; congr 1)
    by_cases hlt : m < k.1
    · have : l'[m]'(by omega) = l[m] := by
        rw [hget_erase m (by omega), ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      rw [← this]; exact List.getElem_mem _
    · have : l'[m - 1]'(by omega) = l[m] := by
        rw [hget_erase (m - 1) (by omega),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
        congr 1; omega
      rw [← this]; exact List.getElem_mem _
  obtain ⟨ih, hih_lt, hih_eq⟩ := List.getElem_of_mem hh_in_l'
  let ih_fin' : Fin l'.length := ⟨ih, hih_lt⟩
  let ih_fin : Fin l.length := ι ih_fin'
  have hih_eq' : polyOfList l' ih_fin' = h := by rw [polyOfList_apply]; exact hih_eq
  have hih_eq_l : polyOfList l ih_fin = h := by rw [← hι_get, hih_eq']
  have hih_ne_acut : ih_fin' ≠ a_cut := by
    intro heq
    have : h = u := by rw [← hih_eq_l]; dsimp only [ih_fin, u]; rw [heq, hι_acut]
    exact hh_ne_u this
  have hih_ne_acut_next : ih_fin' ≠ finRotate l'.length a_cut := by
    intro heq
    have : h = v := by rw [← hih_eq_l]; dsimp only [ih_fin, v]; rw [heq, hι_acut_next]
    exact hh_ne_v this
  have hprev_ih_eq : polyOfList l' ((finRotate l'.length).symm ih_fin') =
      polyOfList l ((finRotate l.length).symm ih_fin) := by
    rw [hι_get]
    congr 1
    have hne : (finRotate l'.length).symm ih_fin' ≠ a_cut := fun heq ↦
      hih_ne_acut_next ((finRotate l'.length).symm.injective
        (heq.trans ((finRotate l'.length).symm_apply_apply a_cut).symm))
    have h1 := hι_rot_ne ((finRotate l'.length).symm ih_fin') hne
    rw [(finRotate l'.length).apply_symm_apply] at h1
    exact (finRotate l.length).injective
      (h1.symm.trans ((finRotate l.length).apply_symm_apply _).symm)
  have hnext_ih_eq : polyOfList l' (finRotate l'.length ih_fin') =
      polyOfList l (finRotate l.length ih_fin) := by
    rw [hι_get, hι_rot_ne ih_fin' hih_ne_acut]
  -- Strict linear functional minimized at `h` over `S`.
  obtain ⟨φ₀, hφ_strict⟩ := exists_strict_linear_sep_of_mem_hullVertices hh_hv
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := -φ₀
  have hφ_min_S : ∀ q ∈ S, q ≠ h → φ h < φ q := fun q hq hqh ↦ by
    simpa [φ] using hφ_strict q hq hqh
  have hφ_conv_l : ∀ p ∈ convexHull ℝ {q | q ∈ l}, φ (polyOfList l ih_fin) ≤ φ p := by
    rw [hih_eq_l]
    have hconv : Convex ℝ {q | φ h ≤ φ q} := by
      intro x hx y hy s t hs ht hst
      have hx' : φ h ≤ φ x := hx; have hy' : φ h ≤ φ y := hy
      change φ h ≤ φ (s • x + t • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hm := congrArg (· * φ h) hst; nlinarith
    refine convexHull_min (fun q hq ↦ ?_) hconv
    change φ h ≤ φ q
    by_cases hqh : q = h
    · rw [hqh]
    · exact (hφ_min_S q (hsubS q hq) hqh).le
  have hφ_conv_l' : ∀ p ∈ convexHull ℝ {q | q ∈ l'}, φ (polyOfList l' ih_fin') ≤ φ p := by
    intro p hp
    rw [hih_eq', ← hih_eq_l]
    exact hφ_conv_l p (convexHull_mono (fun q hq ↦ List.mem_of_mem_eraseIdx hq) hp)
  have hφ_prev : φ (polyOfList l ih_fin) < φ (polyOfList l ((finRotate l.length).symm ih_fin)) := by
    rw [hih_eq_l]
    refine hφ_min_S _ (hsubS _ (by rw [polyOfList_apply]; exact List.getElem_mem _)) ?_
    intro heq
    rw [← hih_eq_l, polyOfList_apply, polyOfList_apply] at heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    have hrot := (finRotate l.length).apply_symm_apply ih_fin
    exact finRotate_ne_self (by omega) ih_fin
      ((congrArg (finRotate l.length) (Fin.ext hidx)).symm.trans hrot)
  have hφ_next : φ (polyOfList l ih_fin) < φ (polyOfList l (finRotate l.length ih_fin)) := by
    rw [hih_eq_l]
    refine hφ_min_S _ (hsubS _ (by rw [polyOfList_apply]; exact List.getElem_mem _)) ?_
    intro heq
    rw [← hih_eq_l, polyOfList_apply, polyOfList_apply] at heq
    exact finRotate_ne_self (by omega) ih_fin (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
  have horient_ne : orient2D (polyOfList l ((finRotate l.length).symm ih_fin)) (polyOfList l ih_fin)
      (polyOfList l (finRotate l.length ih_fin)) ≠ 0 :=
    orient2D_ne_zero_at_strict_min hlist φ ih_fin hφ_prev hφ_next
  obtain ⟨ε₁, hε₁, hwedge₁⟩ := exists_wedge_subset_polygonInterior hlist
    (by intro h0; simp [h0] at h4) φ ih_fin hφ_conv_l hφ_prev hφ_next horient_ne
  obtain ⟨ε₂, hε₂, hwedge₂⟩ := exists_wedge_subset_polygonInterior hlist'
    (by intro h0; simp [h0] at hlen'; omega) φ ih_fin' hφ_conv_l'
    (by rw [hih_eq', ← hih_eq_l, hprev_ih_eq]; exact hφ_prev)
    (by rw [hih_eq', ← hih_eq_l, hnext_ih_eq]; exact hφ_next)
    (by rw [hih_eq', ← hih_eq_l, hprev_ih_eq, hnext_ih_eq]; exact horient_ne)
  -- Pick a point inside the common open wedge!
  let u_h := polyOfList l ((finRotate l.length).symm ih_fin)
  let w_h := polyOfList l (finRotate l.length ih_fin)
  have hw_uv : orient2D w_h u_h h ≠ 0 := by
    rw [orient2D_cyclic, orient2D_cyclic, ← hih_eq_l]; exact horient_ne
  let dvec := (u_h - h) + (w_h - h)
  have hdvec_pos : 0 < ‖dvec‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg φ h0; rw [map_add, map_sub, map_sub, map_zero] at this
    rw [hih_eq_l] at hφ_prev hφ_next; linarith
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let t₀ := ε / (2 * ‖dvec‖)
  have ht₀ : 0 < t₀ := by positivity
  let p₀ := h + t₀ • dvec
  have hp₀_ball : p₀ ∈ Metric.ball h ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀.le]
    have heq : t₀ * ‖dvec‖ = ε / 2 := by dsimp only [t₀]; field_simp [hdvec_pos.ne']
    rw [heq]; linarith
  have hp₀_bw_u : baryWeight u_h h w_h p₀ = t₀ := by
    have hlin : baryWeight u_h h w_h (h + t₀ • ((u_h - h) + (w_h - h))) =
        baryWeight u_h h w_h h + t₀ * ((baryWeight u_h h w_h u_h - baryWeight u_h h w_h h) +
          (baryWeight u_h h w_h w_h - baryWeight u_h h w_h h)) := by
      simp only [baryWeight_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight u_h h w_h (h + t₀ • ((u_h - h) + (w_h - h))) = t₀
    rw [hlin, baryWeight_self (by rw [← hih_eq_l]; exact horient_ne),
      baryWeight_second, baryWeight_third]; ring
  have hp₀_bw_w : baryWeight w_h u_h h p₀ = t₀ := by
    have hlin : baryWeight w_h u_h h (h + t₀ • ((u_h - h) + (w_h - h))) =
        baryWeight w_h u_h h h + t₀ * ((baryWeight w_h u_h h u_h - baryWeight w_h u_h h h) +
          (baryWeight w_h u_h h w_h - baryWeight w_h u_h h h)) := by
      simp only [baryWeight_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight w_h u_h h (h + t₀ • ((u_h - h) + (w_h - h))) = t₀
    rw [hlin, baryWeight_self hw_uv, baryWeight_second, baryWeight_third]; ring
  have hp₀_in_l : p₀ ∈ polygonInterior l :=
    hwedge₁ p₀ (by rw [hih_eq_l]; exact Metric.ball_subset_ball (min_le_left _ _) hp₀_ball)
      (by rw [hih_eq_l, hp₀_bw_u]; exact ht₀) (by rw [hih_eq_l, hp₀_bw_w]; exact ht₀)
  have hp₀_in_l' : p₀ ∈ polygonInterior l' :=
    hwedge₂ p₀ (by rw [hih_eq']; exact Metric.ball_subset_ball (min_le_right _ _) hp₀_ball)
      (by rw [hih_eq', hprev_ih_eq, hnext_ih_eq, hp₀_bw_u]; exact ht₀)
      (by rw [hih_eq', hprev_ih_eq, hnext_ih_eq, hp₀_bw_w]; exact ht₀)
  -- Connect `polygonInterior l ⊆ polygonFilledHull l'`, then take closures!
  have hint_sub_filled' : polygonInterior l ⊆ polygonFilledHull l' := by
    have hsubC := (hlist.isConnected_polygonInterior.isPreconnected.image _
      toComplex.continuous.continuousOn).subset_filledHull
      (Set.disjoint_image_of_injective toComplex.injective hint_disj_bd')
      ⟨toComplex p₀, ⟨p₀, hp₀_in_l, rfl⟩,
        mem_polygonFilledHull_iff.mp (mem_polygonInterior_iff.mp hp₀_in_l').1⟩
    intro x hx; exact mem_polygonFilledHull_iff.mpr (hsubC ⟨x, hx, rfl⟩)
  have hfilled_sub : polygonFilledHull l ⊆ polygonFilledHull l' := by
    rw [← hlist.closure_polygonInterior]
    exact closure_minimal hint_sub_filled' hlist'.isClosed_polygonFilledHull
  exact isSurroundingPolygonSeq_iff.mpr ⟨hsp', hsurr.trans hfilled_sub⟩

end Papers.arxiv_2303_00147
