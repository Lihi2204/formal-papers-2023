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
public import Papers.arxiv_2303_00147.HullArcSeparation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.HullRadialPartition
import Papers.arxiv_2303_00147.PathLower
import Papers.arxiv_2303_00147.PathRadial
import Papers.arxiv_2303_00147.PolarRayGeometry

/-!
# Lower Bound for Near-Convex Point Sets (Section 4.4, Lemma `lem:poly-few`)

Formalizes Lemma `lem:poly-few` of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles
in Output-Polynomial Time"* (`arXiv:2303.00147`, Section 4.4, lines 515–549), without any general
position assumption:

* `choose_le_numPolygonalizations_of_hullBoundary`: for every non-collinear finite planar point
  set `S` with `n = |S|` and `h = |(hullBoundaryPoints S)|`,
  $$\binom{\lfloor h/4\rfloor + \lceil (n - h)/2\rceil - 1}{\lceil (n - h)/2\rceil}
    \le \#\mathrm{poly}(S).$$
* `choose_le_numNoncrossingHamPaths_of_hullBoundary`: the literal printed statement of Lemma
  `lem:poly-few` (`main.tex` L524, which prints `#ham(S)` in place of `#poly(S)`), proved as an
  immediate corollary for all nonempty `S`.

## Main results

* `choose_le_numPolygonalizations_of_hullBoundary`
* `choose_le_numNoncrossingHamPaths_of_hullBoundary`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Multi-Edge Splicing Helpers -/

private theorem not_isRotated_reverse_of_nodup_three_le {α : Type*} {L : List α}
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hrot : L.IsRotated L.reverse) : False := by
  obtain ⟨k, hk⟩ := hrot
  have h0 : L[(0 + k) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.length - 1]'(by omega) := by
    have := congrArg (fun l ↦ l[0]?) hk
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.some.injEq,
      List.getElem_rotate, List.getElem_reverse] at this
    simpa using this
  have h1 : L[(1 + k) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.length - 2]'(by omega) := by
    have := congrArg (fun l ↦ l[1]?) hk
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.some.injEq,
      List.getElem_rotate, List.getElem_reverse] at this
    simpa [show L.length - 1 - 1 = L.length - 2 by omega] using this
  have hi0 := (List.Nodup.getElem_inj_iff hnd).mp h0
  have hi1 := (List.Nodup.getElem_inj_iff hnd).mp h1
  have hstep : (1 + k) % L.length = ((0 + k) % L.length + 1) % L.length := by
    rw [Nat.zero_add, add_comm 1 k, Nat.mod_add_mod]
  rw [hi1, hi0, show L.length - 1 + 1 = L.length by omega, Nat.mod_self] at hstep
  omega

private def spliceHullEdges (C_rot : List (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    (hm : 2 * m ≤ C_rot.length) (mid : Fin m → List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  (List.finRange m).flatMap (fun r ↦
      C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]) ++
    C_rot.drop (2 * m)

private theorem spliceHullEdges_filter_hull {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {C_rot : List (EuclideanSpace ℝ (Fin 2))} (hC_H : ∀ x ∈ C_rot, x ∈ hullBoundaryPoints S)
    {m : ℕ} (hm : 2 * m ≤ C_rot.length)
    (mid : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (hmid_I : ∀ r, ∀ x ∈ mid r, x ∈ interiorPoints S) :
    (spliceHullEdges C_rot m hm mid).filter (fun x ↦ decide (x ∈ hullBoundaryPoints S)) =
      C_rot := by
  let p := fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (x ∈ hullBoundaryPoints S)
  have hmid_nil : ∀ r, (mid r).filter p = [] := fun r ↦
    List.filter_eq_nil_iff.mpr fun x hx ↦ by
      simp only [p, decide_eq_true_eq]
      exact fun hxH ↦ (mem_hullBoundaryPoints_iff.mp hxH).2.2
        (mem_interiorPoints_iff.mp (hmid_I r x hx)).2
  have htake : ∀ k (hk : 2 * k ≤ C_rot.length),
      ((List.finRange k).flatMap (fun r ↦
          [C_rot[2 * r.1]'(by omega), C_rot[2 * r.1 + 1]'(by omega)])) =
        C_rot.take (2 * k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_map]
        have hih := ih (by omega)
        have hmap_eq : (List.finRange k).flatMap (fun r : Fin k ↦
            [C_rot[2 * r.castSucc.1]'(by omega), C_rot[2 * r.castSucc.1 + 1]'(by omega)]) =
            C_rot.take (2 * k) := hih
        rw [hmap_eq]
        have hstep1 : C_rot.take (2 * (k + 1)) =
            C_rot.take (2 * k) ++ [C_rot[2 * k]'(by omega), C_rot[2 * k + 1]'(by omega)] := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.take_succ_eq_append_getElem
            (by omega), List.take_succ_eq_append_getElem (by omega), List.append_assoc]; rfl
        rw [hstep1]; rfl
  rw [spliceHullEdges, List.filter_append, List.filter_flatMap]
  have hfn : ∀ r : Fin m,
      (C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]).filter p =
        [C_rot[2 * r.1]'(by omega), C_rot[2 * r.1 + 1]'(by omega)] := fun r ↦ by
    have hp1 : p (C_rot[2 * r.1]'(by omega)) = true :=
      decide_eq_true (hC_H _ (List.getElem_mem _))
    have hp2 : p (C_rot[2 * r.1 + 1]'(by omega)) = true :=
      decide_eq_true (hC_H _ (List.getElem_mem _))
    simp only [List.cons_append, List.filter_cons, hp1, ↓reduceIte, List.filter_append,
      hmid_nil r, List.nil_append, hp2, List.filter_nil]
  have hflat : (List.finRange m).flatMap (fun r ↦
      (C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]).filter p) =
      C_rot.take (2 * m) := by
    rw [← htake m hm]
    exact List.flatMap_congr fun r _ ↦ hfn r
  have hdrop : (C_rot.drop (2 * m)).filter p = C_rot.drop (2 * m) :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hC_H x (List.mem_of_mem_drop hx))
  rw [hflat, hdrop, List.take_append_drop]

private theorem spliceHullEdges_injective_mid {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {C_rot : List (EuclideanSpace ℝ (Fin 2))} (hC_H : ∀ x ∈ C_rot, x ∈ hullBoundaryPoints S)
    {m : ℕ} (hm : 2 * m ≤ C_rot.length)
    {mid₁ mid₂ : Fin m → List (EuclideanSpace ℝ (Fin 2))}
    (h1 : ∀ r, ∀ x ∈ mid₁ r, x ∈ interiorPoints S)
    (h2 : ∀ r, ∀ x ∈ mid₂ r, x ∈ interiorPoints S)
    (hEq : spliceHullEdges C_rot m hm mid₁ = spliceHullEdges C_rot m hm mid₂) :
    ∀ r : Fin m, mid₁ r = mid₂ r := by
  have hspan : ∀ (a b : List (EuclideanSpace ℝ (Fin 2)))
      (u v : EuclideanSpace ℝ (Fin 2)) (ta tb : List (EuclideanSpace ℝ (Fin 2))),
      (∀ x ∈ a, x ∈ interiorPoints S) → (∀ x ∈ b, x ∈ interiorPoints S) →
      u ∈ hullBoundaryPoints S → v ∈ hullBoundaryPoints S →
      a ++ u :: ta = b ++ v :: tb → a = b ∧ ta = tb := by
    intro a; induction a with
    | nil =>
        intro b u v ta tb _ hb hu hv h
        cases b with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.2⟩
        | cons x xs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exfalso
            exact (mem_hullBoundaryPoints_iff.mp hu).2.2
              (mem_interiorPoints_iff.mp (h.1 ▸ hb x (by simp))).2
    | cons x xs ih_a =>
        intro b u v ta tb ha hb hu hv h
        cases b with
        | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            exfalso
            exact (mem_hullBoundaryPoints_iff.mp hv).2.2
              (mem_interiorPoints_iff.mp (h.1 ▸ ha x (by simp))).2
        | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨hxs, hta⟩ := ih_a ys u v ta tb
              (fun z hz ↦ ha z (by simp [hz])) (fun z hz ↦ hb z (by simp [hz])) hu hv h.2
            exact ⟨by rw [h.1, hxs], hta⟩
  have hblock : ∀ (k : ℕ) (L : List (EuclideanSpace ℝ (Fin 2))),
      (∀ x ∈ L, x ∈ hullBoundaryPoints S) →
      (hk : 2 * k ≤ L.length) →
      ∀ (f₁ f₂ : Fin k → List (EuclideanSpace ℝ (Fin 2))),
      (∀ r, ∀ x ∈ f₁ r, x ∈ interiorPoints S) →
      (∀ r, ∀ x ∈ f₂ r, x ∈ interiorPoints S) →
      (List.finRange k).flatMap (fun r ↦
          L[2 * r.1]'(by omega) :: f₁ r ++ [L[2 * r.1 + 1]'(by omega)]) =
      (List.finRange k).flatMap (fun r ↦
          L[2 * r.1]'(by omega) :: f₂ r ++ [L[2 * r.1 + 1]'(by omega)]) →
      ∀ r : Fin k, f₁ r = f₂ r := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _ _ _ r; exact Fin.elim0 r
    | succ k ih =>
        intro L hLH hk f₁ f₂ hf₁ hf₂ heq
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
          List.flatMap_map] at heq
        simp only [Fin.val_zero, mul_zero, List.cons_append] at heq
        have htail := (List.cons.inj heq).2
        have hsp := hspan (f₁ 0) (f₂ 0) (L[1]'(by omega)) (L[1]'(by omega)) _ _
          (hf₁ 0) (hf₂ 0) (hLH _ (List.getElem_mem _)) (hLH _ (List.getElem_mem _))
          (by simpa [List.append_assoc] using htail)
        have hrest := ih (L.drop 2) (fun x hx ↦ hLH x (List.mem_of_mem_drop hx))
          (by rw [List.length_drop]; omega)
          (fun r ↦ f₁ r.succ) (fun r ↦ f₂ r.succ)
          (fun r ↦ hf₁ r.succ) (fun r ↦ hf₂ r.succ) (by
            have hconv : ∀ (g : Fin (k + 1) → List (EuclideanSpace ℝ (Fin 2))),
                (List.finRange k).flatMap (fun r : Fin k ↦
                  (L.drop 2)[2 * r.1]'(by rw [List.length_drop]; omega) :: g r.succ ++
                    [(L.drop 2)[2 * r.1 + 1]'(by rw [List.length_drop]; omega)]) =
                (List.finRange k).flatMap (fun r : Fin k ↦
                  L[2 * r.succ.1]'(by omega) :: g r.succ ++
                    [L[2 * r.succ.1 + 1]'(by omega)]) := fun g ↦
              List.flatMap_congr fun r _ ↦ by
                simp only [List.getElem_drop, Fin.val_succ]
                have h1' : 2 + 2 * r.1 = 2 * (r.1 + 1) := by omega
                have h2' : 2 + (2 * r.1 + 1) = 2 * (r.1 + 1) + 1 := by omega
                simp only [h1', h2']
            rw [hconv f₁, hconv f₂]
            simpa [List.cons_append] using hsp.2)
        intro r
        refine Fin.cases hsp.1 (fun r' ↦ hrest r') r
  exact hblock m C_rot hC_H hm mid₁ mid₂ h1 h2 (List.append_cancel_right hEq)

private theorem spliceHullEdges_edge_class
    (C_rot : List (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (hm_pos : 1 ≤ m)
    (hm : 2 * m ≤ C_rot.length) (mid : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (idx : Fin (spliceHullEdges C_rot m hm mid).length) :
    let Q := spliceHullEdges C_rot m hm mid
    let blk (r : Fin m) := C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]
    (∃ (r : Fin m) (j : ℕ) (hj : j + 1 < (blk r).length),
      polyOfList Q idx = (blk r)[j]'(by omega) ∧
      polyOfList Q (finRotate Q.length idx) = (blk r)[j + 1]'hj) ∨
    (∃ (t : Fin C_rot.length),
      (∀ r : Fin m, t.1 ≠ 2 * r.1) ∧
      polyOfList Q idx = polyOfList C_rot t ∧
      polyOfList Q (finRotate Q.length idx) = polyOfList C_rot (finRotate C_rot.length t)) := by
  intro Q blk
  have hblk_len : ∀ r : Fin m, (blk r).length = (mid r).length + 2 := fun r ↦ by simp [blk]
  let pref := (List.finRange m).flatMap blk
  let suff := C_rot.drop (2 * m)
  have hQ_eq : Q = pref ++ suff := rfl
  have hsuff_len : suff.length = C_rot.length - 2 * m := List.length_drop
  let off (t : ℕ) : ℕ :=
    ((List.finRange m).take t).foldl (fun acc r ↦ acc + (blk r).length) 0
  have hoff_eq : ∀ t ≤ m, ((List.finRange m).take t |>.flatMap blk).length = off t := by
    intro t; induction t with
    | zero => intro _; simp [off]
    | succ t ih =>
        intro ht
        have htk : (List.finRange m).take (t + 1) = (List.finRange m).take t ++ [⟨t, ht⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htk, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega)]
        simp only [off, htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hoff_m : off m = pref.length := by
    have := (hoff_eq m le_rfl).symm; rwa [List.take_of_length_le (by simp)] at this
  have hpref_get : ∀ (r : Fin m) (j : ℕ) (hj : j < (blk r).length),
      pref[off r.1 + j]'(by
        have hsp : pref = ((List.finRange m).take r.1).flatMap blk ++ blk r ++
            ((List.finRange m).drop (r.1 + 1)).flatMap blk := by
          have hfr : List.finRange m =
              (List.finRange m).take r.1 ++ [r] ++ (List.finRange m).drop (r.1 + 1) := by
            have h1 := List.take_append_drop (r.1 + 1) (List.finRange m)
            rw [List.take_succ_eq_append_getElem (by simp)] at h1
            simpa using h1.symm
          conv_lhs => rw [show pref = (List.finRange m).flatMap blk from rfl, hfr,
            List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
        rw [hsp, List.length_append, List.length_append, hoff_eq r.1 r.isLt.le]; omega) =
      (blk r)[j]'hj := by
    intro r j hj
    have hsp : pref = ((List.finRange m).take r.1).flatMap blk ++ blk r ++
        ((List.finRange m).drop (r.1 + 1)).flatMap blk := by
      have hfr : List.finRange m =
          (List.finRange m).take r.1 ++ [r] ++ (List.finRange m).drop (r.1 + 1) := by
        have h1 := List.take_append_drop (r.1 + 1) (List.finRange m)
        rw [List.take_succ_eq_append_getElem (by simp)] at h1
        simpa using h1.symm
      conv_lhs => rw [show pref = (List.finRange m).flatMap blk from rfl, hfr,
        List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hlen1 := hoff_eq r.1 r.isLt.le
    have h1 : (((List.finRange m).take r.1).flatMap blk ++ blk r ++
        ((List.finRange m).drop (r.1 + 1)).flatMap blk)[off r.1 + j]'(by
          rw [List.length_append, List.length_append, hlen1]; omega) = (blk r)[j]'hj := by
      rw [List.getElem_append_left (by rw [List.length_append, hlen1]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    simpa only [← hsp] using h1
  have hblk_0 : ∀ r : Fin m, (blk r)[0]'(by rw [hblk_len]; omega) =
      C_rot[2 * r.1]'(by omega) := fun _ ↦ rfl
  have hblk_last : ∀ r : Fin m,
      (blk r)[(blk r).length - 1]'(by rw [hblk_len]; omega) =
        C_rot[2 * r.1 + 1]'(by omega) := fun r ↦ by
    have h1 : (blk r)[(blk r).length - 1]'(by rw [hblk_len]; omega) =
        (blk r)[(mid r).length + 1]'(by rw [hblk_len]; omega) := by
      congr 1; rw [hblk_len]; omega
    rw [h1]
    simp only [blk, List.cons_append, List.getElem_cons_succ,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  have hoff_step : ∀ r : Fin m, off (r.1 + 1) = off r.1 + (blk r).length := fun r ↦ by
    have htk : (List.finRange m).take (r.1 + 1) = (List.finRange m).take r.1 ++ [r] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    simp [off, htk]
  have hmono_off : ∀ a b, a ≤ b → b ≤ m → off a ≤ off b := by
    intro a b hab hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        have hs := hoff_step ⟨a + d, by omega⟩
        dsimp only at hs
        have hle := ih (by omega) (by omega)
        rw [show a + (d + 1) = a + d + 1 by omega]; omega
  have hidx_lt : idx.1 < Q.length := idx.isLt
  by_cases hInPref : idx.1 < pref.length
  · have hex_r : ∃ r : Fin m, off r.1 ≤ idx.1 ∧ idx.1 < off (r.1 + 1) := by
      have hall : ∀ t (ht : t ≤ m), idx.1 < off t →
          ∃ r : Fin m, r.1 < t ∧ off r.1 ≤ idx.1 ∧ idx.1 < off (r.1 + 1) := by
        intro t; induction t with
        | zero => intro _ h; simp [off] at h
        | succ t ih =>
            intro ht hlt
            by_cases hprev : idx.1 < off t
            · obtain ⟨r, hr, h1, h2⟩ := ih (by omega) hprev
              exact ⟨r, by omega, h1, h2⟩
            · exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, by dsimp only; omega, hlt⟩
      obtain ⟨r, _, h1, h2⟩ := hall m le_rfl (by rwa [hoff_m])
      exact ⟨r, h1, h2⟩
    obtain ⟨r, hr1, hr2⟩ := hex_r
    let j := idx.1 - off r.1
    have hj_lt : j < (blk r).length := by have := hoff_step r; omega
    have hoff_r1_le : off (r.1 + 1) ≤ pref.length := by
      rw [← hoff_m]; exact hmono_off (r.1 + 1) m r.isLt le_rfl
    have hQ_get : ∀ (k : ℕ) (hk : k < pref.length),
        Q[k]'(by rw [hQ_eq, List.length_append]; omega) = pref[k]'hk := fun k hk ↦ by
      have h1 : Q[k]'(by rw [hQ_eq, List.length_append]; omega) =
          (pref ++ suff)[k]'(by rw [List.length_append]; omega) := by simp only [hQ_eq]
      rw [h1, List.getElem_append_left hk]
    have hQ_idx : polyOfList Q idx = (blk r)[j]'hj_lt := by
      rw [polyOfList_apply, hQ_get idx.1 hInPref]
      have hEq : off r.1 + j = idx.1 := by omega
      simpa only [hEq] using hpref_get r j hj_lt
    by_cases hj_in : j + 1 < (blk r).length
    · left
      refine ⟨r, j, hj_in, hQ_idx, ?_⟩
      have hidx1_lt_pref : idx.1 + 1 < pref.length := by have := hoff_step r; omega
      have hidx1_lt_Q : idx.1 + 1 < Q.length := by rw [hQ_eq, List.length_append]; omega
      have hrot : (finRotate Q.length idx).1 = idx.1 + 1 := by
        rw [finRotate_val_eq, Nat.mod_eq_of_lt hidx1_lt_Q]
      simp only [polyOfList_apply, hrot]
      rw [hQ_get (idx.1 + 1) hidx1_lt_pref]
      have hEq : off r.1 + (j + 1) = idx.1 + 1 := by omega
      simpa only [hEq] using hpref_get r (j + 1) hj_in
    · right
      have hj_last : j = (blk r).length - 1 := by omega
      refine ⟨⟨2 * r.1 + 1, by omega⟩, fun r' heq ↦ by dsimp only at heq; omega, ?_, ?_⟩
      · rw [hQ_idx]; simp only [hj_last, hblk_last r, polyOfList_apply]
      · by_cases hr_last : r.1 + 1 < m
        · have hnext_pref : idx.1 + 1 < pref.length := by
            have h1 := hoff_step r
            have hle := hmono_off (r.1 + 2) m (by omega) le_rfl
            have hs := hoff_step ⟨r.1 + 1, hr_last⟩
            dsimp only at hs
            rw [show r.1 + 1 + 1 = r.1 + 2 by omega] at hs
            have := hblk_len ⟨r.1 + 1, hr_last⟩; omega
          have hidx1_lt_Q : idx.1 + 1 < Q.length := by rw [hQ_eq, List.length_append]; omega
          have hrotQ : (finRotate Q.length idx).1 = idx.1 + 1 := by
            rw [finRotate_val_eq, Nat.mod_eq_of_lt hidx1_lt_Q]
          have hrotC : (finRotate C_rot.length ⟨2 * r.1 + 1, by omega⟩).1 = 2 * (r.1 + 1) := by
            rw [finRotate_val_eq]; dsimp only
            rw [show 2 * r.1 + 1 + 1 = 2 * (r.1 + 1) by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [polyOfList_apply, hrotQ, hrotC]
          rw [hQ_get (idx.1 + 1) hnext_pref]
          have hEq : off (r.1 + 1) + 0 = idx.1 + 1 := by have := hoff_step r; omega
          simpa only [hEq, hblk_0] using hpref_get ⟨r.1 + 1, hr_last⟩ 0 (by rw [hblk_len]; omega)
        · have hr_eq : r.1 = m - 1 := by omega
          have hidx1_eq : idx.1 + 1 = pref.length := by
            have hstep := hoff_step r
            have hrm : r.1 + 1 = m := by omega
            rw [hrm, hoff_m] at hstep; omega
          by_cases h2m_lt : 2 * m < C_rot.length
          · have hrotQ : (finRotate Q.length idx).1 = pref.length := by
              rw [finRotate_val_eq, hidx1_eq, Nat.mod_eq_of_lt (by
                rw [hQ_eq, List.length_append, hsuff_len]; omega)]
            have hrotC : (finRotate C_rot.length ⟨2 * r.1 + 1, by omega⟩).1 = 2 * m := by
              rw [finRotate_val_eq]; dsimp only
              rw [show 2 * r.1 + 1 + 1 = 2 * m by omega, Nat.mod_eq_of_lt h2m_lt]
            simp only [polyOfList_apply, hrotQ, hrotC]
            have h1 : Q[pref.length]'(by rw [hQ_eq, List.length_append, hsuff_len]; omega) =
                (pref ++ suff)[pref.length]'(by rw [List.length_append, hsuff_len]; omega) := by
              simp only [hQ_eq]
            rw [h1, List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, suff, List.getElem_drop, Nat.add_zero]
          · have h2m_eq : 2 * m = C_rot.length := by omega
            have hsuff0 : suff.length = 0 := by omega
            have hrotQ : (finRotate Q.length idx).1 = 0 := by
              rw [finRotate_val_eq, hidx1_eq,
                show pref.length = Q.length by rw [hQ_eq, List.length_append]; omega,
                Nat.mod_self]
            have hrotC : (finRotate C_rot.length ⟨2 * r.1 + 1, by omega⟩).1 = 0 := by
              rw [finRotate_val_eq]; dsimp only
              rw [show 2 * r.1 + 1 + 1 = C_rot.length by omega, Nat.mod_self]
            simp only [polyOfList_apply, hrotQ, hrotC]
            rw [hQ_get 0 (by omega)]
            have h0 := hpref_get ⟨0, hm_pos⟩ 0 (by rw [hblk_len]; omega)
            simpa only [off, List.take_zero, List.foldl_nil, Nat.zero_add, hblk_0,
              mul_zero] using h0
  · right
    push Not at hInPref
    let t_val := 2 * m + (idx.1 - pref.length)
    have ht_lt : t_val < C_rot.length := by
      have : Q.length = pref.length + (C_rot.length - 2 * m) := by
        rw [hQ_eq, List.length_append, hsuff_len]
      omega
    refine ⟨⟨t_val, ht_lt⟩, fun r' heq ↦ by dsimp only at heq; omega, ?_, ?_⟩
    · rw [polyOfList_apply, polyOfList_apply]
      have h1 : Q[idx.1]'hidx_lt = (pref ++ suff)[idx.1]'(by rwa [← hQ_eq]) := by simp only [hQ_eq]
      rw [h1, List.getElem_append_right hInPref]
      simp only [suff, List.getElem_drop, t_val]
    · by_cases hlast : idx.1 + 1 < Q.length
      · have hrotQ : (finRotate Q.length idx).1 = idx.1 + 1 := by
          rw [finRotate_val_eq, Nat.mod_eq_of_lt hlast]
        have hrotC : (finRotate C_rot.length ⟨t_val, ht_lt⟩).1 = t_val + 1 := by
          rw [finRotate_val_eq]; dsimp only
          have : Q.length = pref.length + (C_rot.length - 2 * m) := by
            rw [hQ_eq, List.length_append, hsuff_len]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [polyOfList_apply, hrotQ, hrotC]
        have h1 : Q[idx.1 + 1]'hlast = (pref ++ suff)[idx.1 + 1]'(by rwa [← hQ_eq]) := by
          simp only [hQ_eq]
        rw [h1, List.getElem_append_right (by omega : pref.length ≤ idx.1 + 1)]
        simp only [suff, List.getElem_drop]
        congr 1; omega
      · have hrotQ : (finRotate Q.length idx).1 = 0 := by
          rw [finRotate_val_eq, show idx.1 + 1 = Q.length by omega, Nat.mod_self]
        have hrotC : (finRotate C_rot.length ⟨t_val, ht_lt⟩).1 = 0 := by
          rw [finRotate_val_eq]; dsimp only
          have : Q.length = pref.length + (C_rot.length - 2 * m) := by
            rw [hQ_eq, List.length_append, hsuff_len]
          rw [show t_val + 1 = C_rot.length by omega, Nat.mod_self]
        have hpref_pos : 0 < pref.length := by
          have hmem : C_rot[0]'(by omega) ∈ pref :=
            List.mem_flatMap.mpr ⟨⟨0, hm_pos⟩, List.mem_finRange _, by simp [blk]⟩
          exact List.length_pos_of_mem hmem
        simp only [polyOfList_apply, hrotQ, hrotC]
        have h1 : Q[0]'(by omega) = (pref ++ suff)[0]'(by rw [List.length_append]; omega) := by
          simp only [hQ_eq]
        rw [h1, List.getElem_append_left hpref_pos]
        have h0 := hpref_get ⟨0, hm_pos⟩ 0 (by rw [hblk_len]; omega)
        simpa only [off, List.take_zero, List.foldl_nil, Nat.zero_add, hblk_0, mul_zero] using h0

private theorem spliceHullEdges_isPolygonalizationSeq
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot m : ℕ) (hm_pos : 1 ≤ m)
    (hm : 2 * m ≤ ((hullBoundaryCycle S).rotate rot).length)
    (R : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (hR_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (R r₁) (R r₂))
    (hR_cov : ∀ z, ∃ r, z ∈ R r)
    (mid : Fin m → List (EuclideanSpace ℝ (Fin 2)))
    (hmid_mem : ∀ r x, x ∈ mid r ↔ x ∈ interiorPoints S ∧ x ∈ R r)
    (hmid_nc : ∀ r, IsNoncrossingPathSeq S
      (((hullBoundaryCycle S).rotate rot)[2 * r.1]'(by omega) :: mid r ++
        [((hullBoundaryCycle S).rotate rot)[2 * r.1 + 1]'(by omega)]))
    (hmid_edges : ∀ r,
      let P := ((hullBoundaryCycle S).rotate rot)[2 * r.1]'(by omega) :: mid r ++
        [((hullBoundaryCycle S).rotate rot)[2 * r.1 + 1]'(by omega)]
      ∀ j (hj : j + 1 < P.length),
        segment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆ R r ∧
        (mid r ≠ [] → openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆
          interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))) :
    IsPolygonalizationSeq S (spliceHullEdges ((hullBoundaryCycle S).rotate rot) m hm mid) := by
  classical
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hCrot_hm : 2 * m ≤ C_rot.length := hm
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, hC_sr, hC_open⟩
  have hCrot_len : C_rot.length = C.length := List.length_rotate C rot
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hCrot_H : ∀ x ∈ C_rot, x ∈ hullBoundaryPoints S := fun x hx ↦
    (mem_hullBoundaryCycle_iff hnc).mp (List.mem_rotate.mp hx)
  have hmid_I : ∀ r, ∀ x ∈ mid r, x ∈ interiorPoints S := fun r x hx ↦
    ((hmid_mem r x).mp hx).1
  have hmid_R : ∀ r, ∀ x ∈ mid r, x ∈ R r := fun r x hx ↦
    ((hmid_mem r x).mp hx).2
  let Q := spliceHullEdges C_rot m hm mid
  let blk (r : Fin m) := C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]
  have hblk_len : ∀ r : Fin m, (blk r).length = (mid r).length + 2 := fun r ↦ by simp [blk]
  have hblk_nd : ∀ r : Fin m, (blk r).Nodup := fun r ↦ (isNoncrossingPathSeq_iff.mp (hmid_nc r)).1
  have hQ_nd : Q.Nodup := by
    dsimp only [Q, spliceHullEdges]
    rw [List.nodup_append]
    refine ⟨?_, hCrot_nd.sublist (List.drop_sublist _ _), fun x hx1 y hx2 hxy ↦ ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun r _ ↦ hblk_nd r, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      simp only [List.length_finRange] at hi₁ hi₂
      simp only [List.getElem_finRange, List.disjoint_left]
      intro x hx1 hx2
      have hmem_case : ∀ r : Fin m, x ∈ blk r →
          x = C_rot[2 * r.1]'(by omega) ∨ x ∈ mid r ∨ x = C_rot[2 * r.1 + 1]'(by omega) := by
        intro r hx; simp only [blk, List.cons_append, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hx; tauto
      rcases hmem_case ⟨i₁, hi₁⟩ hx1 with rfl | hm1 | rfl <;>
      rcases hmem_case ⟨i₂, hi₂⟩ hx2 with h2 | hm2 | h2
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h2; dsimp only at this; omega
      · exact (mem_hullBoundaryPoints_iff.mp (hCrot_H _ (List.getElem_mem _))).2.2
          (mem_interiorPoints_iff.mp (hmid_I _ _ hm2)).2
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h2; dsimp only at this; omega
      · exact (mem_hullBoundaryPoints_iff.mp (hCrot_H _ (List.getElem_mem _))).2.2
          (mem_interiorPoints_iff.mp (hmid_I _ _ (h2 ▸ hm1))).2
      · exact Set.disjoint_left.mp (hR_disj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega))
          (hmid_R _ _ hm1) (hmid_R _ _ hm2)
      · exact (mem_hullBoundaryPoints_iff.mp (hCrot_H _ (List.getElem_mem _))).2.2
          (mem_interiorPoints_iff.mp (hmid_I _ _ (h2 ▸ hm1))).2
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h2; dsimp only at this; omega
      · exact (mem_hullBoundaryPoints_iff.mp (hCrot_H _ (List.getElem_mem _))).2.2
          (mem_interiorPoints_iff.mp (hmid_I _ _ hm2)).2
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h2; dsimp only at this; omega
    · subst hxy
      obtain ⟨r, _, hxr⟩ := List.mem_flatMap.mp hx1
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx2
      rw [List.length_drop] at hj; rw [List.getElem_drop] at hjeq
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hxr
      rcases hxr with rfl | hxm | rfl
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp hjeq; omega
      · exact (mem_hullBoundaryPoints_iff.mp (hCrot_H _ (List.getElem_mem _))).2.2
          (mem_interiorPoints_iff.mp (hmid_I r _ (hjeq ▸ hxm))).2
      · have := (List.Nodup.getElem_inj_iff hCrot_nd).mp hjeq; omega
  have hQ_mem : ∀ x ∈ Q, x ∈ S := fun x hx ↦ by
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨r, _, hxr⟩ := List.mem_flatMap.mp h1
      exact (isNoncrossingPathSeq_iff.mp (hmid_nc r)).2.1 x hxr
    · exact hC_mem x (List.mem_rotate.mp (List.mem_of_mem_drop h2))
  have hQ_tf : Q.toFinset = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ hQ_mem x (List.mem_toFinset.mp hx)) ?_
    have hS_sub : S ⊆ Q.toFinset := fun x hx ↦ by
      by_cases hxI : x ∈ interiorPoints S
      · obtain ⟨r, hr⟩ := hR_cov x
        have hxm : x ∈ mid r := (hmid_mem r x).mpr ⟨hxI, hr⟩
        exact List.mem_toFinset.mpr (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by simp [hxm]⟩))
      · have hxH : x ∈ hullBoundaryPoints S := by
          rw [mem_hullBoundaryPoints_iff]
          exact ⟨hx, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)),
            fun hint ↦ hxI (mem_interiorPoints_iff.mpr ⟨hx, hint⟩)⟩
        have hxC : x ∈ C_rot := List.mem_rotate.mpr ((mem_hullBoundaryCycle_iff hnc).mpr hxH)
        have hfilt := spliceHullEdges_filter_hull hCrot_H hm mid hmid_I
        exact List.mem_toFinset.mpr (List.mem_of_mem_filter (hfilt.symm ▸ hxC))
    exact Finset.card_le_card hS_sub
  have hQ_len : Q.length = S.card := by rw [← List.toFinset_card_of_nodup hQ_nd, hQ_tf]
  have hQ_len3 : 3 ≤ Q.length := by
    have hC_sub : C.toFinset ⊆ S := fun x hx ↦ hC_mem x (List.mem_toFinset.mp hx)
    have hC_card := Finset.card_le_card hC_sub
    rw [List.toFinset_card_of_nodup hC_nd] at hC_card; omega
  have hCrot_edge_props : ∀ t : Fin C_rot.length,
      let idxC : Fin C.length := ⟨(t.1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩
      polyOfList C_rot t = polyOfList C idxC ∧
      polyOfList C_rot (finRotate C_rot.length t) = polyOfList C (finRotate C.length idxC) := by
    intro t; dsimp only
    refine ⟨by rw [polyOfList_apply, polyOfList_apply]; simp only [C_rot, List.getElem_rotate], ?_⟩
    have h1 : (finRotate C_rot.length t).1 = (t.1 + 1) % C.length := by
      rw [finRotate_val_eq]; exact congrArg ((t.1 + 1) % ·) hCrot_len
    have h2 : (finRotate C.length ⟨(t.1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩).1 =
        ((t.1 + rot) % C.length + 1) % C.length := finRotate_val_eq _
    simp only [polyOfList_apply, h1, h2, C_rot, List.getElem_rotate]
    congr 1
    have hL : ((t.1 + 1) % C.length + rot) % C.length = (t.1 + 1 + rot) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hR : ((t.1 + rot) % C.length + 1) % C.length = (t.1 + 1 + rot) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    exact hL.trans hR.symm
  have hQ_open : ∀ idx : Fin Q.length,
      Disjoint (openSegment ℝ (polyOfList Q idx) (polyOfList Q (finRotate Q.length idx)))
        (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro idx
    rcases spliceHullEdges_edge_class C_rot m hm_pos hm mid idx with
      ⟨r, j, hj, h1, h2⟩ | ⟨t, _, h1, h2⟩
    · rw [h1, h2]; exact (isNoncrossingPathSeq_iff.mp (hmid_nc r)).2.2.1 j hj
    · obtain ⟨hc1, hc2⟩ := hCrot_edge_props t
      rw [h1, h2, hc1, hc2]; exact hC_open _
  have hCrot_list : IsSimplePolygonList C_rot :=
    (isSimplePolygonList_rotate_iff C rot).mpr
      (isSimplePolygonList_iff.mpr ⟨hC_len3, hC_nd, hC_sr⟩)
  have hQ_simp : IsSimplePolygonList Q := by
    refine isSimplePolygonList_of_segmentsNoncrossing hQ_len3 hQ_nd fun k₁ k₂ hk12 ↦ ?_
    have hblk_vs_C : ∀ (r : Fin m) (j : ℕ) (hj : j + 1 < (blk r).length) (t : Fin C_rot.length),
        (∀ r' : Fin m, t.1 ≠ 2 * r'.1) →
        SegmentsNoncrossing ((blk r)[j]'(by omega)) ((blk r)[j + 1]'hj)
          (polyOfList C_rot t) (polyOfList C_rot (finRotate C_rot.length t)) := by
      intro r j hj t ht_ne
      by_cases hmr : mid r = []
      · have hj0 : j = 0 := by have := hblk_len r; rw [hmr] at this; simp at this; omega
        subst hj0
        have h0 : (blk r)[0]'(by omega) = polyOfList C_rot ⟨2 * r.1, by omega⟩ := by
          rw [polyOfList_apply]; rfl
        have h1 : (blk r)[1]'hj =
            polyOfList C_rot (finRotate C_rot.length ⟨2 * r.1, by omega⟩) := by
          have hrot : (finRotate C_rot.length ⟨2 * r.1, by omega⟩).1 = 2 * r.1 + 1 := by
            rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          simp only [polyOfList_apply, hrot, blk, hmr, List.cons_append, List.nil_append,
            List.getElem_cons_succ, List.getElem_cons_zero]
        rw [h0, h1]
        exact hCrot_list.segmentsNoncrossing fun h ↦ ht_ne r (congrArg Fin.val h).symm
      · rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        obtain ⟨hc1, hc2⟩ := hCrot_edge_props t
        have hz_fr : z ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (hullBoundaryCycle_edge_spec hnc _).2.1 (hc1 ▸ hc2 ▸ hz2)
        have hz_not_op1 : z ∉ openSegment ℝ ((blk r)[j]'(by omega)) ((blk r)[j + 1]'hj) :=
          fun hop ↦ hz_fr.2 ((hmid_edges r j hj).2 hmr hop)
        have hz_end1 : z = (blk r)[j]'(by omega) ∨ z = (blk r)[j + 1]'hj :=
          (mem_segment_iff_open_or_end.mp hz1).resolve_left hz_not_op1
        have hz_S : z ∈ S := by
          rcases hz_end1 with rfl | rfl <;>
            exact (isNoncrossingPathSeq_iff.mp (hmid_nc r)).2.1 _ (List.getElem_mem _)
        have hz_not_op2 : z ∉ openSegment ℝ (polyOfList C_rot t)
            (polyOfList C_rot (finRotate C_rot.length t)) := fun hop ↦
          Set.disjoint_left.mp (hC_open _) (hc1 ▸ hc2 ▸ hop) (Finset.mem_coe.mpr hz_S)
        exact ⟨hz_end1, (mem_segment_iff_open_or_end.mp hz2).resolve_left hz_not_op2⟩
    rcases spliceHullEdges_edge_class C_rot m hm_pos hm mid k₁ with
      ⟨r₁, j₁, hj₁, ha₁, hb₁⟩ | ⟨t₁, ht₁, ha₁, hb₁⟩ <;>
    rcases spliceHullEdges_edge_class C_rot m hm_pos hm mid k₂ with
      ⟨r₂, j₂, hj₂, ha₂, hb₂⟩ | ⟨t₂, ht₂, ha₂, hb₂⟩
    · rw [ha₁, hb₁, ha₂, hb₂]
      by_cases hr12 : r₁ = r₂
      · subst hr12
        have hj12 : j₁ ≠ j₂ := by
          intro h; subst h; apply hk12
          have hq1 : Q[k₁.1]'k₁.isLt = Q[k₂.1]'k₂.isLt := by
            rw [← polyOfList_apply, ← polyOfList_apply, ha₁, ha₂]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hq1)
        exact (isNoncrossingPathSeq_iff.mp (hmid_nc r₁)).2.2.2 j₁ j₂ hj₁ hj₂ hj12
      · rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        exact False.elim (Set.disjoint_left.mp (hR_disj r₁ r₂ hr12)
          ((hmid_edges r₁ j₁ hj₁).1 hz1) ((hmid_edges r₂ j₂ hj₂).1 hz2))
    · rw [ha₁, hb₁, ha₂, hb₂]; exact hblk_vs_C r₁ j₁ hj₁ t₂ ht₂
    · rw [ha₁, hb₁, ha₂, hb₂]; exact (hblk_vs_C r₂ j₂ hj₂ t₁ ht₁).symm
    · rw [ha₁, hb₁, ha₂, hb₂]
      have ht12 : t₁ ≠ t₂ := fun h ↦ by
        subst h; apply hk12
        have hq1 : Q[k₁.1]'k₁.isLt = Q[k₂.1]'k₂.isLt := by
          rw [← polyOfList_apply, ← polyOfList_apply, ha₁, ha₂]
        exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hq1)
      exact hCrot_list.segmentsNoncrossing ht12
  exact isPolygonalizationSeq_of_isSimplePolygonSeq
    (isSimplePolygonSeq_iff.mpr
      ⟨hQ_len3, hQ_nd, hQ_mem, (isSimplePolygonList_iff.mp hQ_simp).2.2, hQ_open⟩) hQ_len

/-! ### 2. Lemma `lem:poly-few` (Polygonalization and Hamiltonian Path Forms) -/

/-- **Lemma `lem:poly-few` (Polygonalization form, Section 4.4, L520–549)**:
For every non-collinear finite planar point set `S` with `n = S.card` and
`h = (hullBoundaryPoints S).card`,
$$\binom{\lfloor h/4\rfloor + \lceil (n - h)/2\rceil - 1}{\lceil (n - h)/2\rceil}
  \le \#\mathrm{poly}(S).$$ -/
theorem choose_le_numPolygonalizations_of_hullBoundary
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    Nat.choose ((hullBoundaryPoints S).card / 4 +
      ((S.card - (hullBoundaryPoints S).card + 1) / 2) - 1)
      ((S.card - (hullBoundaryPoints S).card + 1) / 2) ≤ numPolygonalizations S := by
  classical
  let C := hullBoundaryCycle S
  let H := hullBoundaryPoints S
  let I_all := interiorPoints S
  have hpart := card_interiorPoints_add_card_hullBoundaryPoints S
  have hI_sub : S.card - H.card = I_all.card := by dsimp only [H, I_all]; omega
  rw [hI_sub]
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, hC_sr, hC_open⟩
  have hC_tf : C.toFinset = H := by
    ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
  have hC_len : C.length = H.card := by
    rw [← hC_tf, List.toFinset_card_of_nodup hC_nd]
  -- Trivial cases: `I_all = ∅` or `H.card < 4`.
  by_cases hI0 : I_all.card = 0
  · rw [hI0]; simp only [Nat.zero_add, Nat.reduceDiv, Nat.choose_zero_right]
    have hC_lenS : C.length = S.card := by
      dsimp only [C, H, I_all] at hC_len hI0 hpart ⊢; omega
    have hC_poly : IsPolygonalizationSeq S C :=
      isPolygonalizationSeq_of_isSimplePolygonSeq hC_simp hC_lenS
    have hne : Nonempty (Polygonalization S) := ⟨Polygonalization.mk C hC_poly⟩
    rw [numPolygonalizations_eq]
    exact Nat.card_pos
  by_cases hH4 : H.card < 4
  · have hdiv0 : H.card / 4 = 0 := by omega
    have hk_pos : 1 ≤ (I_all.card + 1) / 2 := by omega
    rw [hdiv0, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  push Not at hH4
  -- Main case: `4 ≤ H.card` and `1 ≤ I_all.card`.
  let m := H.card / 4
  let k := (I_all.card + 1) / 2
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  let half := H.card / 2
  have hhalf_ge : 2 * m ≤ half := by dsimp only [m, half]; omega
  have hhalf_lt : half < C.length := by dsimp only [half]; omega
  let pA := C[0]'(by omega)
  let pB := C[half]'hhalf_lt
  have hpig : k ≤ (I_all.filter (fun x ↦ 0 ≤ orient2D pA pB x)).card ∨
      k ≤ (I_all.filter (fun x ↦ 0 ≤ orient2D pB pA x)).card := by
    have hun : I_all.filter (fun x ↦ 0 ≤ orient2D pA pB x) ∪
        I_all.filter (fun x ↦ 0 ≤ orient2D pB pA x) = I_all := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hneg : orient2D pB pA x = -orient2D pA pB x := by rw [orient2D_eq, orient2D_eq]; ring
        rcases le_total 0 (orient2D pA pB x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by linarith⟩
    have hle := Finset.card_union_le (I_all.filter (fun x ↦ 0 ≤ orient2D pA pB x))
      (I_all.filter (fun x ↦ 0 ≤ orient2D pB pA x))
    rw [hun] at hle; dsimp only [k]; omega
  obtain ⟨rot, L, h2m_L, hL_lt, hIside_ge⟩ : ∃ (rot L : ℕ) (_ : 2 * m ≤ L)
      (hL_lt : L < (C.rotate rot).length),
      k ≤ (I_all.filter (fun x ↦
        (0 : ℝ) ≤ orient2D ((C.rotate rot)[0]'(by rw [List.length_rotate]; omega))
          ((C.rotate rot)[L]'hL_lt) x)).card := by
    rcases hpig with h1 | h2
    · refine ⟨0, half, hhalf_ge, by rw [List.length_rotate]; omega, ?_⟩
      simpa [pA, pB] using h1
    · refine ⟨half, C.length - half, by dsimp only [m, half]; omega,
        by rw [List.length_rotate]; omega, ?_⟩
      have h0 : (C.rotate half)[0]'(by rw [List.length_rotate]; omega) = pB := by
        simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hhalf_lt, pB]
      have hL : (C.rotate half)[C.length - half]'(by rw [List.length_rotate]; omega) = pA := by
        simp only [List.getElem_rotate, pA]
        congr 1; rw [show C.length - half + half = C.length by omega, Nat.mod_self]
      simpa [h0, hL] using h2
  let C_rot := C.rotate rot
  have hCrot_len : C_rot.length = C.length := List.length_rotate C rot
  have hL_Crot : L < C_rot.length := hL_lt
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hCrot_H : ∀ x ∈ C_rot, x ∈ H := fun x hx ↦
    (mem_hullBoundaryCycle_iff hnc).mp (List.mem_rotate.mp hx)
  let e₁ := C_rot[0]'(by omega)
  let e₂ := C_rot[L]'hL_Crot
  obtain ⟨I_side, hIside_sub, hIside_card⟩ := Finset.exists_subset_card_eq hIside_ge
  have hIside_spec : ∀ x ∈ I_side, x ∈ interiorPoints S ∧
      (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by rw [List.length_rotate]; omega))
        (((hullBoundaryCycle S).rotate rot)[L]'hL_lt) x := fun x hx ↦
    Finset.mem_filter.mp (hIside_sub hx)
  -- Build a distinct polygonalization `Q` for each `cs ∈ weakComps (m - 1) k`.
  have hex_poly : ∀ (cs : List ℕ) (hcs : cs ∈ weakComps (m - 1) k),
      ∃ (mid : Fin m → List (EuclideanSpace ℝ (Fin 2))),
        (∀ r, ∀ x ∈ mid r, x ∈ I_all) ∧
        (∀ r : Fin m, ((mid r).filter (fun x ↦ decide (x ∈ I_side))).length = cs[r.1]'(by
          have := (mem_weakComps_spec hcs).1; omega)) ∧
        IsPolygonalizationSeq S (spliceHullEdges C_rot m (by omega) mid) := by
    intro cs hcs
    obtain ⟨R, hR_conv, hR_disj, hR_cov, hR_uv, hR_card⟩ :=
      exists_convex_radial_partition_hull_arcs hnc rot m L k hm_pos hk_pos h2m_L hL_lt
        hIside_card hIside_spec hcs
    have hmid_ex : ∀ r : Fin m,
        ∃ mid : List (EuclideanSpace ℝ (Fin 2)),
          mid.Nodup ∧
          mid.toFinset = I_all.filter (fun x ↦ x ∈ R r) ∧
          let u := C_rot[2 * r.1]'(by omega)
          let v := C_rot[2 * r.1 + 1]'(by omega)
          let P := u :: mid ++ [v]
          IsNoncrossingPathSeq S P ∧
          (∀ j (hj : j + 1 < P.length),
            segment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆ R r ∧
            (mid ≠ [] → openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆
              interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))) := by
      intro r
      let u := C_rot[2 * r.1]'(by omega)
      let v := C_rot[2 * r.1 + 1]'(by omega)
      let I_r := I_all.filter (fun x ↦ x ∈ R r)
      have huv : u ≠ v := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
      have hu_eq : u = polyOfList C ⟨(2 * r.1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩ := by
        rw [polyOfList_apply]; simp only [u, C_rot, List.getElem_rotate]
      have hv_eq : v = polyOfList C
          (finRotate C.length ⟨(2 * r.1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩) := by
        have hrot : (finRotate C.length ⟨(2 * r.1 + rot) % C.length,
            Nat.mod_lt _ (by omega)⟩).1 = ((2 * r.1 + rot) % C.length + 1) % C.length :=
          finRotate_val_eq _
        simp only [polyOfList_apply, hrot, v, C_rot, List.getElem_rotate]
        congr 1; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hu_S : u ∈ S := hC_mem _ (List.mem_rotate.mp (List.getElem_mem _))
      have hv_S : v ∈ S := hC_mem _ (List.mem_rotate.mp (List.getElem_mem _))
      by_cases hIr : I_r = ∅
      · refine ⟨[], List.nodup_nil, by simpa [I_r] using hIr.symm, ?_, fun j hj ↦ ?_⟩
        · refine isNoncrossingPathSeq_iff.mpr ⟨by simpa [u, v] using huv, fun x hx ↦ by
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl <;> assumption,
            fun j hj ↦ ?_, fun i j hi hj hij ↦ ?_⟩
          · have hj0 : j = 0 := by simp at hj; omega
            subst hj0; simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]
            change Disjoint (openSegment ℝ u v) (S : Set (EuclideanSpace ℝ (Fin 2)))
            rw [hu_eq, hv_eq]; exact hC_open _
          · simp at hi hj; omega
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          refine ⟨?_, fun hne ↦ False.elim (hne rfl)⟩
          simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]
          exact (hR_conv r).segment_subset (hR_uv r).1 (hR_uv r).2
      · have hIr_ne : I_r.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIr
        let T := insert u (insert v I_r)
        have hT_sub_S : T ⊆ S := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hu_S
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hv_S
            · exact (mem_interiorPoints_iff.mp (Finset.mem_filter.mp hx2).1).1
        have hT_sub_R : ∀ x ∈ T, x ∈ R r := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact (hR_uv r).1
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact (hR_uv r).2
            · exact (Finset.mem_filter.mp hx2).2
        have hT_uv_ge : ∀ x ∈ T, 0 ≤ orient2D u v x := fun x hx ↦ by
          rw [hu_eq, hv_eq]
          exact (hullBoundaryCycle_edge_spec hnc _).1 x
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hT_sub_S hx)))
        have hT_uv_0 : ∀ x ∈ T, orient2D u v x = 0 → x = u ∨ x = v := fun x hx h0 ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact Or.inr rfl
            · exfalso
              have hpos : 0 < orient2D u v x := by
                rw [hu_eq, hv_eq]
                exact orient2D_hullBoundaryCycle_edge_pos_of_interior hnc _
                  (Finset.mem_filter.mp hx2).1
              linarith
        have hlp_uv : lineProj u v u < lineProj u v v := by
          rw [lineProj_eq, lineProj_eq]
          have hD : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
            by_contra hle; push Not at hle
            exact huv (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
          linarith
        have hu_hv : u ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme huv
          (Finset.mem_insert_self u _) (orient2D_self_outer u v) hT_uv_ge
          (Or.inl fun x hx h0 ↦ by rcases hT_uv_0 x hx h0 with rfl | rfl <;> linarith)
        have hv_hv : v ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme huv
          (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) (orient2D_self_right u v)
          hT_uv_ge (Or.inr fun x hx h0 ↦ by rcases hT_uv_0 x hx h0 with rfl | rfl <;> linarith)
        obtain ⟨P, hP_max, hP_hd, hP_lt⟩ :=
          exists_hamiltonianPath_endpoints_of_mem_hullVertices hu_hv hv_hv huv
        have hP_ham := hP_max.isHamiltonianPathSeq ⟨u, Finset.mem_insert_self u _⟩
        rcases isHamiltonianPathSeq_iff.mp hP_ham with ⟨hP_ne, hP_nc, hP_len⟩
        rcases isNoncrossingPathSeq_iff.mp hP_nc with ⟨hP_nd, hP_mem, hP_open, hP_seg⟩
        have hu_notI : u ∉ I_r := fun h ↦
          (mem_hullBoundaryPoints_iff.mp (hCrot_H u (List.getElem_mem _))).2.2
            (mem_interiorPoints_iff.mp (Finset.mem_filter.mp h).1).2
        have hv_notI : v ∉ I_r := fun h ↦
          (mem_hullBoundaryPoints_iff.mp (hCrot_H v (List.getElem_mem _))).2.2
            (mem_interiorPoints_iff.mp (Finset.mem_filter.mp h).1).2
        have hT_card : T.card = I_r.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, hu_notI]),
            Finset.card_insert_of_notMem hv_notI]
        have hP_len3 : 3 ≤ P.length := by
          have := Finset.card_pos.mpr hIr_ne; dsimp only [T] at hT_card; omega
        let mid := P.tail.dropLast
        have hP_decomp : P = u :: mid ++ [v] := by
          cases hP : P with
          | nil => exact False.elim (hP_ne hP)
          | cons a tl =>
              simp only [hP, List.head?_cons, Option.some.injEq] at hP_hd
              subst hP_hd
              have htl_ne : tl ≠ [] := by
                cases tl with | nil => simp [hP] at hP_len3 | cons _ _ => simp
              have htl_lt : tl.getLast htl_ne = v := by
                rw [hP] at hP_lt
                have hgl : tl.getLast? = some v := by
                  cases tl with
                  | nil => exact absurd rfl htl_ne
                  | cons b bs => simpa [List.getLast?_cons_cons] using hP_lt
                rwa [List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hgl
              have hsp := List.dropLast_append_getLast htl_ne
              rw [htl_lt] at hsp
              simp only [mid, hP, List.tail_cons, List.cons_append, hsp]
        have hmid_nd : mid.Nodup := by
          have h := hP_nd; rw [hP_decomp, List.cons_append, List.nodup_cons,
            List.nodup_append] at h
          exact h.2.1
        have hmid_sub_Ir : mid.toFinset ⊆ I_r := by
          intro x hx
          have hx_m := List.mem_toFinset.mp hx
          have hxT := hP_mem x (by rw [hP_decomp]; simp [hx_m])
          have h := hP_nd; rw [hP_decomp, List.cons_append, List.nodup_cons,
            List.nodup_append] at h
          have hxu : x ≠ u := fun he ↦ h.1 (List.mem_append_left _ (he ▸ hx_m))
          have hxv : x ≠ v := fun he ↦ h.2.2.2 x hx_m v (by simp) he
          rcases Finset.mem_insert.mp hxT with rfl | hx1
          · exact False.elim (hxu rfl)
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact False.elim (hxv rfl)
            · exact hx2
        have hmid_len : mid.length = I_r.card := by
          have hl := congrArg List.length hP_decomp
          simp only [List.length_append, List.length_cons, List.length_nil] at hl
          dsimp only [T] at hT_card; omega
        have hP_len_mid : P.length = mid.length + 2 := by
          have hl := congrArg List.length hP_decomp
          simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        have hmid_tf : mid.toFinset = I_r := Finset.eq_of_subset_of_card_le hmid_sub_Ir
          (by rw [List.toFinset_card_of_nodup hmid_nd, hmid_len])
        have hP_edge_int : ∀ j (hj : j + 1 < P.length),
            openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆
              interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
          intro j hj
          have hch1 : P[j]'(by omega) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (hT_sub_S (hP_mem _ (List.getElem_mem _))))
          have hch2 : P[j + 1]'hj ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (hT_sub_S (hP_mem _ (List.getElem_mem _))))
          by_cases hj0 : j = 0
          · have h1_mid : P[j + 1]'hj ∈ mid := by
              have hlen_m : 0 < mid.length := by have := Finset.card_pos.mpr hIr_ne; omega
              have heq : P[j + 1]'hj = mid[0]'hlen_m := by
                subst hj0; simp only [hP_decomp, List.cons_append, List.getElem_cons_succ,
                  List.getElem_append_left hlen_m]
              rw [heq]; exact List.getElem_mem _
            have hint2 : P[j + 1]'hj ∈ interior (convexHull ℝ (S : Set _)) :=
              (mem_interiorPoints_iff.mp (Finset.mem_filter.mp
                (hmid_tf ▸ List.mem_toFinset.mpr h1_mid)).1).2
            rw [openSegment_symm]
            exact openSegment_interior_subset_interior (convex_convexHull ℝ _) hint2 hch1
          · have hj_mid : P[j]'(by omega) ∈ mid := by
              have heq : P[j]'(by omega) = mid[j - 1]'(by omega) := by
                obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [hP_decomp, List.cons_append, List.getElem_cons_succ,
                  List.getElem_append_left (by omega : j' < mid.length), Nat.succ_sub_one]
              rw [heq]; exact List.getElem_mem _
            have hint1 : P[j]'(by omega) ∈ interior (convexHull ℝ (S : Set _)) :=
              (mem_interiorPoints_iff.mp (Finset.mem_filter.mp
                (hmid_tf ▸ List.mem_toFinset.mpr hj_mid)).1).2
            exact openSegment_interior_subset_interior (convex_convexHull ℝ _) hint1 hch2
        have hP_open_S : ∀ j (hj : j + 1 < P.length),
            Disjoint (openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj))
              (S : Set (EuclideanSpace ℝ (Fin 2))) := by
          intro j hj; rw [Set.disjoint_left]; intro z hz hzS
          have hz_int := hP_edge_int j hj hz
          have hz_R : z ∈ R r := (hR_conv r).segment_subset
            (hT_sub_R _ (hP_mem _ (List.getElem_mem _)))
            (hT_sub_R _ (hP_mem _ (List.getElem_mem _))) (openSegment_subset_segment ℝ _ _ hz)
          have hzT : z ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨mem_interiorPoints_iff.mpr ⟨Finset.mem_coe.mp hzS, hz_int⟩,
              hz_R⟩))
          exact Set.disjoint_left.mp (hP_open j hj) hz (Finset.mem_coe.mpr hzT)
        refine ⟨mid, hmid_nd, hmid_tf, ?_, fun j hj ↦ ?_⟩
        · rw [← hP_decomp]
          exact isNoncrossingPathSeq_iff.mpr ⟨hP_nd, fun x hx ↦ hT_sub_S (hP_mem x hx),
            hP_open_S, hP_seg⟩
        · have hj' : j + 1 < P.length := by rwa [hP_decomp]
          have hg1 : (C_rot[2 * r.1]'(by omega) :: mid ++ [C_rot[2 * r.1 + 1]'(by omega)])[j]'(
              by omega) = P[j]'(by omega) := by simp only [hP_decomp]; rfl
          have hg2 : (C_rot[2 * r.1]'(by omega) :: mid ++ [C_rot[2 * r.1 + 1]'(by omega)])[j + 1]'hj
              = P[j + 1]'hj' := by simp only [hP_decomp]; rfl
          rw [hg1, hg2]
          exact ⟨(hR_conv r).segment_subset
              (hT_sub_R _ (hP_mem _ (List.getElem_mem _)))
              (hT_sub_R _ (hP_mem _ (List.getElem_mem _))),
            fun _ ↦ hP_edge_int j hj'⟩
    let mid : Fin m → List (EuclideanSpace ℝ (Fin 2)) := fun r ↦ (hmid_ex r).choose
    have hmid_nd : ∀ r, (mid r).Nodup := fun r ↦ (hmid_ex r).choose_spec.1
    have hmid_tf : ∀ r, (mid r).toFinset = I_all.filter (fun x ↦ x ∈ R r) :=
      fun r ↦ (hmid_ex r).choose_spec.2.1
    have hmid_nc : ∀ r, IsNoncrossingPathSeq S
        (C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]) :=
      fun r ↦ (hmid_ex r).choose_spec.2.2.1
    have hmid_edges : ∀ r,
        let P := C_rot[2 * r.1]'(by omega) :: mid r ++ [C_rot[2 * r.1 + 1]'(by omega)]
        ∀ j (hj : j + 1 < P.length),
          segment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆ R r ∧
          (mid r ≠ [] → openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj) ⊆
            interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :=
      fun r ↦ (hmid_ex r).choose_spec.2.2.2
    have hmid_I : ∀ r, ∀ x ∈ mid r, x ∈ I_all := fun r x hx ↦
      (Finset.mem_filter.mp (hmid_tf r ▸ List.mem_toFinset.mpr hx)).1
    refine ⟨mid, hmid_I, ?_, ?_⟩
    · intro r
      obtain ⟨F, hF_mem, hF_card⟩ := hR_card r
      have htf_filt : ((mid r).filter (fun x ↦ decide (x ∈ I_side))).toFinset = F := by
        ext x; rw [hF_mem]
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [← List.mem_toFinset, hmid_tf r, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hR⟩, hxS⟩ ↦ ⟨hxS, hR⟩,
          fun ⟨hxS, hR⟩ ↦ ⟨⟨(hIside_spec x hxS).1, hR⟩, hxS⟩⟩
      rw [← List.toFinset_card_of_nodup ((hmid_nd r).filter _), htf_filt, hF_card]
    · exact spliceHullEdges_isPolygonalizationSeq hnc rot m hm_pos
        (by dsimp only [C, C_rot] at hL_Crot; omega) R hR_disj hR_cov mid
        (fun r x ↦ by rw [← List.mem_toFinset, hmid_tf r, Finset.mem_filter]) hmid_nc hmid_edges
  -- Inject `weakComps (m - 1) k` into `Polygonalization S` and count!
  let φ : {cs // cs ∈ weakComps (m - 1) k} → Polygonalization S := fun ⟨cs, hcs⟩ ↦
    Polygonalization.mk (spliceHullEdges C_rot m (by omega) (hex_poly cs hcs).choose)
      (hex_poly cs hcs).choose_spec.2.2
  have hφ_inj : Function.Injective φ := by
    rintro ⟨cs₁, hcs₁⟩ ⟨cs₂, hcs₂⟩ hEq
    apply Subtype.ext
    let mid₁ := (hex_poly cs₁ hcs₁).choose
    let mid₂ := (hex_poly cs₂ hcs₂).choose
    let Q₁ := spliceHullEdges C_rot m (by omega) mid₁
    let Q₂ := spliceHullEdges C_rot m (by omega) mid₂
    have hsp₁ := (hex_poly cs₁ hcs₁).choose_spec
    have hsp₂ := (hex_poly cs₂ hcs₂).choose_spec
    have hrot_or := (Polygonalization.mk_eq_mk_iff hsp₁.2.2 hsp₂.2.2).mp hEq
    have hf₁ := spliceHullEdges_filter_hull hCrot_H (by omega) mid₁ hsp₁.1
    have hf₂ := spliceHullEdges_filter_hull hCrot_H (by omega) mid₂ hsp₂.1
    have hQ_rot : Q₁.IsRotated Q₂ := by
      rcases hrot_or with h | hrev
      · exact h
      · exfalso
        have hC_rot_rev : C_rot.IsRotated C_rot.reverse := by
          have h1 := filter_isRotated_of_isRotated (fun x ↦ decide (x ∈ H)) hrev
          rw [hf₁, List.filter_reverse, hf₂] at h1; exact h1
        exact not_isRotated_reverse_of_nodup_three_le (by omega) hCrot_nd hC_rot_rev
    have hfr_m : List.finRange m = ⟨0, hm_pos⟩ ::
        (List.finRange (m - 1)).map (fun x ↦ ⟨x.1 + 1, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp
      | succ i' => simp
    have hQ1_0 : Q₁.head? = some (C_rot[0]'(by omega)) := by
      simp only [Q₁, spliceHullEdges, hfr_m, List.flatMap_cons, List.cons_append, List.head?_cons]
    have hQ2_0 : Q₂.head? = some (C_rot[0]'(by omega)) := by
      simp only [Q₂, spliceHullEdges, hfr_m, List.flatMap_cons, List.cons_append, List.head?_cons]
    have hQ_eq : Q₁ = Q₂ := by
      obtain ⟨d, hd⟩ := hQ_rot
      have hnd1 := (isSimplePolygonSeq_iff.mp
        (isSurroundingPolygonSeq_iff.mp (isPolygonalizationSeq_iff.mp hsp₁.2.2).1).1).2.1
      have hlen1 : 3 ≤ Q₁.length := (isSimplePolygonSeq_iff.mp
        (isSurroundingPolygonSeq_iff.mp (isPolygonalizationSeq_iff.mp hsp₁.2.2).1).1).1
      have hne1 : Q₁ ≠ [] := by intro h; simp [h] at hlen1
      have hne2 : Q₂ ≠ [] := by intro h; rw [← hd] at h; simp [hne1] at h
      have h01 : Q₁[0]'(by omega) = C_rot[0]'(by omega) := by
        rw [List.head?_eq_some_head hne1, List.head_eq_getElem, Option.some.injEq] at hQ1_0
        exact hQ1_0
      have h02 : Q₂[0]'(by rw [← hd, List.length_rotate]; omega) = C_rot[0]'(by omega) := by
        rw [List.head?_eq_some_head hne2, List.head_eq_getElem, Option.some.injEq] at hQ2_0
        exact hQ2_0
      have h0d : Q₁[d % Q₁.length]'(Nat.mod_lt _ (by omega)) = C_rot[0]'(by omega) := by
        simpa [← hd, List.getElem_rotate, Nat.zero_add] using h02
      have hd0 : d % Q₁.length = 0 := (List.Nodup.getElem_inj_iff hnd1).mp (h0d.trans h01.symm)
      rw [← hd, ← List.rotate_mod, hd0, List.rotate_zero]
    have hmid_eq := spliceHullEdges_injective_mid hCrot_H (by omega) hsp₁.1 hsp₂.1 hQ_eq
    have hlen₁ := (mem_weakComps_spec hcs₁).1
    have hlen₂ := (mem_weakComps_spec hcs₂).1
    dsimp only
    refine List.ext_getElem (by omega) fun r hr₁ hr₂ ↦ ?_
    have hr_lt : r < m := by omega
    rw [← hsp₁.2.1 ⟨r, hr_lt⟩, ← hsp₂.2.1 ⟨r, hr_lt⟩, hmid_eq ⟨r, hr_lt⟩]
  have hcard_le : (weakComps (m - 1) k).card ≤ numPolygonalizations S := by
    rw [numPolygonalizations_eq]
    have h1 := Nat.card_le_card_of_injective φ hφ_inj
    simpa [Nat.card_coe_set_eq] using h1
  rw [card_weakComps, add_comm k (m - 1), Nat.choose_symm_add] at hcard_le
  have hadd_eq : m - 1 + k = m + k - 1 := by omega
  rwa [hadd_eq] at hcard_le

/-- **Literal printed statement of Lemma `lem:poly-few`** (Section 4.4, L520–526):
For every nonempty finite planar point set `S` with `n = S.card` and
`h = (hullBoundaryPoints S).card`,
$$\binom{\lfloor h/4\rfloor + \lceil (n - h)/2\rceil - 1}{\lceil (n - h)/2\rceil}
  \le \#\mathrm{ham}(S).$$ -/
theorem choose_le_numNoncrossingHamPaths_of_hullBoundary
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    Nat.choose ((hullBoundaryPoints S).card / 4 +
      ((S.card - (hullBoundaryPoints S).card + 1) / 2) - 1)
      ((S.card - (hullBoundaryPoints S).card + 1) / 2) ≤ numNoncrossingHamPaths S := by
  by_cases hnc : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  · have hI0 : (interiorPoints S).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hint := (mem_interiorPoints_iff.mp hx).2
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
      have hcol_ch := collinear_convexHull_of_collinear hnc
      have hsub_ch : Metric.ball x r ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        hr_sub.trans interior_subset
      let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
      have he0 : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
      have he1 : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
      have hx0 : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        hsub_ch (Metric.mem_ball_self hr_pos)
      have hx1 : x + (r / 2) • e₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        hsub_ch (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith), he0, mul_one]; linarith)
      have hx2 : x + (r / 2) • e₁ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        hsub_ch (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith), he1, mul_one]; linarith)
      have h0 := (collinear_iff_forall_orient2D_eq_zero _).mp hcol_ch _ hx0 _ hx1 _ hx2
      rw [orient2D_eq] at h0
      simp only [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, add_sub_cancel_left, sub_self,
        sub_zero] at h0
      nlinarith
    have hpart := card_interiorPoints_add_card_hullBoundaryPoints S
    have hdiff0 : S.card - (hullBoundaryPoints S).card = 0 := by omega
    rw [hdiff0]; simp only [Nat.zero_add, Nat.reduceDiv, Nat.choose_zero_right]
    exact one_le_numNoncrossingHamPaths_of_nonempty hS
  · exact (choose_le_numPolygonalizations_of_hullBoundary hnc).trans
      (numPolygonalizations_le_numNoncrossingHamPaths S)

end Papers.arxiv_2303_00147
