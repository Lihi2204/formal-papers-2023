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
public import Papers.arxiv_2303_00147.PolarRayGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.PathRadial

/-!
# Steinhaus Polygon Completion (Section 4.3)

Formalizes Steinhaus's acyclic visibility-ordering completion argument used in Lemma
`lem:inner-ham` of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"* (`arXiv:2303.00147`, Section 4.3, lines 510–511), building on the
polar-ray visibility calculus in `PolarRayGeometry`:

* `steinhaus_step`: given a simple polygon `Q` on a non-collinear finite point set `S` containing
  `interiorPoints S` with `Q.length < S.card`, selects a missing hull-boundary vertex `q*` and a
  completely visible edge of `Q`, gluing `q*` onto that edge to produce a simple polygon `Q'` of
  length `Q.length + 1` preserving the cyclic order of `interiorPoints S`.
* `steinhaus_complete`: iterates `steinhaus_step` to obtain a full polygonalization of `S`.

## Main results

* `steinhaus_step`
* `steinhaus_complete`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Steinhaus Single-Vertex Insertion and Full Completion -/

private lemma mem_convexHull_triple_exists {a b c p : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) (hp : p ∈ convexHull ℝ ({a, b, c} : Set _)) :
    ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
      t₁ • a + t₂ • b + t₃ • c = p := by
  rcases (mem_convexHull_triple_iff h).mp hp with ⟨h1, h2, h3⟩
  exact ⟨_, _, _, h1, h2, h3, baryWeight_sum h p, baryWeight_reconstruct h p⟩

/-- Steinhaus single-vertex insertion step: given a simple polygon `Q` on a non-collinear point set
`S` containing `interiorPoints S` with `Q.length < S.card`, inserts some missing hull-boundary
vertex `q* ∈ S \ Q.toFinset` onto a completely visible edge of `Q`, producing a simple polygon `Q'`
of length `Q.length + 1` whose restriction to `interiorPoints S` is a cyclic rotation of `Q`'s. -/
theorem steinhaus_step {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {Q : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : IsSimplePolygonSeq S Q) (hI_sub : interiorPoints S ⊆ Q.toFinset)
    (hQ_lt : Q.length < S.card) :
    ∃ Q' : List (EuclideanSpace ℝ (Fin 2)),
      IsSimplePolygonSeq S Q' ∧ Q'.length = Q.length + 1 ∧
      interiorPoints S ⊆ Q'.toFinset ∧
      (Q'.filter (fun x ↦ decide (x ∈ interiorPoints S))).IsRotated
        (Q.filter (fun x ↦ decide (x ∈ interiorPoints S))) := by
  classical
  rcases isSimplePolygonSeq_iff.mp hQ with ⟨hQ_len3, hQ_nd, hQ_mem, hQ_simp_raw, hQ_open⟩
  have hQ_list : IsSimplePolygonList Q := isSimplePolygonList_iff.mpr ⟨hQ_len3, hQ_nd, hQ_simp_raw⟩
  have hQ_sub_S : Q.toFinset ⊆ S := fun x hx ↦ hQ_mem x (List.mem_toFinset.mp hx)
  have hM_ne : (S \ Q.toFinset).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hQ_sub_S,
      List.toFinset_card_of_nodup hQ_nd]; omega
  obtain ⟨q₀, hq₀M⟩ := hM_ne
  obtain ⟨hq₀S, hq₀_notQ⟩ := Finset.mem_sdiff.mp hq₀M
  have hq₀_H : q₀ ∈ hullBoundaryPoints S :=
    mem_hullBoundaryPoints_iff.mpr ⟨hq₀S, subset_closure (subset_convexHull ℝ _
      (Finset.mem_coe.mpr hq₀S)), fun hint ↦ hq₀_notQ (hI_sub (mem_interiorPoints_iff.mpr
        ⟨hq₀S, hint⟩))⟩
  let C := hullBoundaryCycle S
  obtain ⟨ic, hic, hic_eq⟩ := List.getElem_of_mem ((mem_hullBoundaryCycle_iff hnc).mpr hq₀_H)
  let icf : Fin C.length := ⟨ic, hic⟩
  let b₀ := polyOfList C (finRotate C.length icf)
  have hq₀_eq : polyOfList C icf = q₀ := by rw [polyOfList_apply]; exact hic_eq
  have hqb : q₀ ≠ b₀ := by
    intro h; dsimp only [b₀] at h; rw [← hq₀_eq, polyOfList_apply, polyOfList_apply] at h
    have hClen3 : 3 ≤ C.length := three_le_length_hullBoundaryCycle hnc
    exact finRotate_ne_self (by omega) icf
      (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_hullBoundaryCycle hnc)).mp h).symm)
  have hsupp : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ orient2D q₀ b₀ x := fun x hx ↦ by
    rw [← hq₀_eq]; exact (hullBoundaryCycle_edge_spec hnc icf).1 x hx
  have hQ_not_q₀ : ∀ (i : Fin Q.length), polyOfList Q i ≠ q₀ := fun i h ↦
    hq₀_notQ (List.mem_toFinset.mpr (by rw [← h, polyOfList_apply]; exact List.getElem_mem _))
  have hQ_y : ∀ (i : Fin Q.length), 0 ≤ orient2D q₀ b₀ (polyOfList Q i) := fun i ↦
    hsupp _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hQ_mem _
      (by rw [polyOfList_apply]; exact List.getElem_mem _))))
  have hq₀_not_seg : ∀ (i : Fin Q.length),
      q₀ ∉ segment ℝ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) := by
    intro i hmem
    rcases mem_segment_iff_open_or_end.mp hmem with hop | h | h
    · exact Set.disjoint_left.mp (hQ_open i) hop (Finset.mem_coe.mpr hq₀S)
    · exact hQ_not_q₀ i h.symm
    · exact hQ_not_q₀ (finRotate Q.length i) h.symm
  let eU : Fin Q.length → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if 0 < orient2D q₀ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) then
      polyOfList Q i else polyOfList Q (finRotate Q.length i)
  let eV : Fin Q.length → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if 0 < orient2D q₀ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) then
      polyOfList Q (finRotate Q.length i) else polyOfList Q i
  let G : Finset (Fin Q.length) := Finset.univ.filter fun i ↦
    orient2D q₀ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) ≠ 0
  have hG_or : ∀ i ∈ G, 0 < orient2D q₀ (eU i) (eV i) := by
    intro i hi; have hne := (Finset.mem_filter.mp hi).2
    dsimp only [eU, eV]; split_ifs with h
    · exact h
    · rw [orient2D_swap_bc]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith
      · exact False.elim (h hgt)
  have hG_ne_q : ∀ i ∈ G, eU i ≠ q₀ ∧ eV i ≠ q₀ := fun i _ ↦ by
    dsimp only [eU, eV]; split_ifs <;> exact ⟨hQ_not_q₀ _, hQ_not_q₀ _⟩
  have hG_y : ∀ i ∈ G, 0 ≤ orient2D q₀ b₀ (eU i) ∧ 0 ≤ orient2D q₀ b₀ (eV i) := fun i _ ↦ by
    dsimp only [eU, eV]; split_ifs <;> exact ⟨hQ_y _, hQ_y _⟩
  have hG_seg_eq : ∀ i : Fin Q.length,
      segment ℝ (eU i) (eV i) =
        segment ℝ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) := fun i ↦ by
    dsimp only [eU, eV]; split_ifs
    · rfl
    · exact segment_symm ℝ _ _
  have hG_open_eq : ∀ i : Fin Q.length,
      openSegment ℝ (eU i) (eV i) =
        openSegment ℝ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) := fun i ↦ by
    dsimp only [eU, eV]; split_ifs
    · rfl
    · exact openSegment_symm ℝ _ _
  have hG_nc : ∀ {i j : Fin Q.length}, i ≠ j →
      SegmentsNoncrossing (eU i) (eV i) (eU j) (eV j) := by
    intro i j hij; have h := hQ_list.segmentsNoncrossing hij
    dsimp only [eU, eV]; split_ifs
    · exact h
    · exact h.swap_right
    · exact h.swap_left
    · exact h.swap_left.swap_right
  have hG_ne : G.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin Q.length,
        orient2D q₀ (polyOfList Q i) (polyOfList Q (finRotate Q.length i)) = 0 := by
      intro i; by_contra hne
      have : i ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    have hcolQ : ∀ k : ℕ, (hk : k < Q.length) →
        polarParam q₀ b₀ (Q[k]'hk) = polarParam q₀ b₀ (Q[0]'(by omega)) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          let kf : Fin Q.length := ⟨k, by omega⟩
          have hrot_eq : finRotate Q.length kf = ⟨k + 1, hk⟩ :=
            Fin.ext (by rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hk)
          have hstep := polarParam_eq_of_orient2D_zero_of_notMem_segment hqb (hQ_not_q₀ kf)
            (hQ_not_q₀ (finRotate Q.length kf)) (hQ_y kf) (hQ_y (finRotate Q.length kf))
            (hall0 kf) (hq₀_not_seg kf)
          rw [hrot_eq, polyOfList_apply, polyOfList_apply] at hstep
          exact hstep.symm.trans (ih (by omega))
    obtain ⟨kmin, _, hkmin_le⟩ := Finset.univ.exists_min_image
      (fun i : Fin Q.length ↦ ‖polyOfList Q i - q₀‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact false_of_both_neighbors_same_ray hqb hQ hQ_not_q₀ hQ_y
      (by rw [polyOfList_apply, polyOfList_apply]; exact (hcolQ _ _).trans (hcolQ _ _).symm)
      (by rw [polyOfList_apply, polyOfList_apply]; exact (hcolQ _ _).trans (hcolQ _ _).symm)
      (hkmin_le _ (Finset.mem_univ _)) (hkmin_le _ (Finset.mem_univ _))
  -- Steinhaus left-exposed max-`tL` selection on `G`.
  let tL : Fin Q.length → ℝ := fun i ↦ polarParam q₀ b₀ (eU i)
  let tR : Fin Q.length → ℝ := fun i ↦ polarParam q₀ b₀ (eV i)
  have hG_tLtR : ∀ i ∈ G, tL i < tR i := fun i hi ↦
    polarParam_lt_of_orient2D_pos hqb (hG_ne_q i hi).1 (hG_ne_q i hi).2
      (hG_y i hi).1 (hG_y i hi).2 (hG_or i hi)
  let CloserOn : Fin Q.length → Fin Q.length → Prop := fun j i ↦
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ q₀ ∧ 0 ≤ orient2D q₀ b₀ w ∧
      tL i ≤ polarParam q₀ b₀ w ∧ polarParam q₀ b₀ w ≤ tR i ∧
      tL j ≤ polarParam q₀ b₀ w ∧ polarParam q₀ b₀ w ≤ tR j ∧
      rayDist q₀ (eU j) (eV j) w < rayDist q₀ (eU i) (eV i) w
  let LeftExposed : Fin Q.length → Prop := fun i ↦
    (∀ j ∈ G, tL j ≤ tL i → tL i ≤ tR j →
      rayDist q₀ (eU i) (eV i) (eU i) ≤ rayDist q₀ (eU j) (eV j) (eU i)) ∧
    (∀ j ∈ G, tL j ≤ tL i → tL i < tR j →
      rayDist q₀ (eU j) (eV j) (eU i) = rayDist q₀ (eU i) (eV i) (eU i) →
      ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ q₀ → 0 ≤ orient2D q₀ b₀ w →
        tL i < polarParam q₀ b₀ w → polarParam q₀ b₀ w < min (tR i) (tR j) →
        rayDist q₀ (eU i) (eV i) w ≤ rayDist q₀ (eU j) (eV j) w)
  have hrayDist_u : ∀ i ∈ G, rayDist q₀ (eU i) (eV i) (eU i) = ‖eU i - q₀‖ := fun i hi ↦
    rayDist_self_left (hG_or i hi)
  have hLE_ne : (G.filter (fun i ↦ LeftExposed i)).Nonempty := by
    obtain ⟨i₀, hi₀G, hi₀_min⟩ := G.exists_min_image tL hG_ne
    let G₀ := G.filter (fun i ↦ tL i = tL i₀)
    have hG₀_ne : G₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀G, rfl⟩⟩
    obtain ⟨jR, hjRG₀, hjR_min⟩ := G₀.exists_min_image tR hG₀_ne
    have hjRG : jR ∈ G := (Finset.mem_filter.mp hjRG₀).1
    have hjR_tL : tL jR = tL i₀ := (Finset.mem_filter.mp hjRG₀).2
    obtain ⟨w₀, hw₀_ne, hw₀_y, hw₀_gt, hw₀_lt⟩ := exists_between_polarParam hqb
      (hG_ne_q jR hjRG).1 (hG_ne_q jR hjRG).2 (hG_y jR hjRG).1 (hG_y jR hjRG).2 (hG_tLtR jR hjRG)
    obtain ⟨s₀, hs₀G₀, hs₀_min⟩ := G₀.exists_min_image
      (fun i ↦ rayDist q₀ (eU i) (eV i) w₀) hG₀_ne
    have hs₀G : s₀ ∈ G := (Finset.mem_filter.mp hs₀G₀).1
    have hs₀_tL : tL s₀ = tL i₀ := (Finset.mem_filter.mp hs₀G₀).2
    refine ⟨s₀, Finset.mem_filter.mpr ⟨hs₀G, ?_, ?_⟩⟩
    · intro j hjG hj_le _
      have hjG₀ : j ∈ G₀ := Finset.mem_filter.mpr ⟨hjG, le_antisymm (by linarith) (hi₀_min j hjG)⟩
      by_cases hjs : j = s₀
      · subst hjs; exact le_rfl
      · have hw₀_s : tL s₀ < polarParam q₀ b₀ w₀ ∧ polarParam q₀ b₀ w₀ < tR s₀ :=
          ⟨by linarith, lt_of_lt_of_le hw₀_lt (hjR_min s₀ hs₀G₀)⟩
        have hw₀_j : tL j < polarParam q₀ b₀ w₀ ∧ polarParam q₀ b₀ w₀ < tR j :=
          ⟨by linarith [(Finset.mem_filter.mp hjG₀).2], lt_of_lt_of_le hw₀_lt (hjR_min j hjG₀)⟩
        have hlt_w0 := rayDist_lt_of_le_in_open_overlap hqb (hG_ne_q s₀ hs₀G).1 (hG_ne_q s₀ hs₀G).2
          (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₀_ne (hG_y s₀ hs₀G).1 (hG_y s₀ hs₀G).2
          (hG_y j hjG).1 (hG_y j hjG).2 hw₀_y (hG_or s₀ hs₀G) (hG_or j hjG) (hG_nc (Ne.symm hjs))
          hw₀_s hw₀_j (hs₀_min j hjG₀)
        exact rayDist_le_of_noncrossing_overlap hqb (hG_ne_q s₀ hs₀G).1 (hG_ne_q s₀ hs₀G).2
          (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₀_ne (hG_ne_q s₀ hs₀G).1
          (hG_y s₀ hs₀G).1 (hG_y s₀ hs₀G).2 (hG_y j hjG).1 (hG_y j hjG).2 hw₀_y (hG_y s₀ hs₀G).1
          (hG_or s₀ hs₀G) (hG_or j hjG) (hG_nc (Ne.symm hjs))
          ⟨hw₀_s.1.le, hw₀_s.2.le⟩ ⟨hw₀_j.1.le, hw₀_j.2.le⟩ ⟨le_rfl, (hG_tLtR s₀ hs₀G).le⟩
          ⟨by linarith [(Finset.mem_filter.mp hjG₀).2], by linarith [hG_tLtR j hjG,
            (Finset.mem_filter.mp hjG₀).2]⟩
          (Or.inl ⟨hw₀_s.1, hw₀_s.2, hw₀_j.1, hw₀_j.2⟩) hlt_w0
    · intro j hjG hj_le _ _ w hw_ne hw_y hw_gt hw_lt
      have hjG₀ : j ∈ G₀ := Finset.mem_filter.mpr ⟨hjG, le_antisymm (by linarith) (hi₀_min j hjG)⟩
      by_cases hjs : j = s₀
      · subst hjs; exact le_rfl
      · have hw₀_s : tL s₀ < polarParam q₀ b₀ w₀ ∧ polarParam q₀ b₀ w₀ < tR s₀ :=
          ⟨by linarith, lt_of_lt_of_le hw₀_lt (hjR_min s₀ hs₀G₀)⟩
        have hw₀_j : tL j < polarParam q₀ b₀ w₀ ∧ polarParam q₀ b₀ w₀ < tR j :=
          ⟨by linarith [(Finset.mem_filter.mp hjG₀).2], lt_of_lt_of_le hw₀_lt (hjR_min j hjG₀)⟩
        have hlt_w0 := rayDist_lt_of_le_in_open_overlap hqb (hG_ne_q s₀ hs₀G).1 (hG_ne_q s₀ hs₀G).2
          (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₀_ne (hG_y s₀ hs₀G).1 (hG_y s₀ hs₀G).2
          (hG_y j hjG).1 (hG_y j hjG).2 hw₀_y (hG_or s₀ hs₀G) (hG_or j hjG) (hG_nc (Ne.symm hjs))
          hw₀_s hw₀_j (hs₀_min j hjG₀)
        exact rayDist_le_of_noncrossing_overlap hqb (hG_ne_q s₀ hs₀G).1 (hG_ne_q s₀ hs₀G).2
          (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₀_ne hw_ne
          (hG_y s₀ hs₀G).1 (hG_y s₀ hs₀G).2 (hG_y j hjG).1 (hG_y j hjG).2 hw₀_y hw_y
          (hG_or s₀ hs₀G) (hG_or j hjG) (hG_nc (Ne.symm hjs))
          ⟨hw₀_s.1.le, hw₀_s.2.le⟩ ⟨hw₀_j.1.le, hw₀_j.2.le⟩
          ⟨hw_gt.le, (lt_of_lt_of_le hw_lt (min_le_left _ _)).le⟩
          ⟨by linarith [(Finset.mem_filter.mp hjG₀).2],
            (lt_of_lt_of_le hw_lt (min_le_right _ _)).le⟩
          (Or.inl ⟨hw₀_s.1, hw₀_s.2, hw₀_j.1, hw₀_j.2⟩) hlt_w0
  obtain ⟨s_star, hs_mem, hs_max⟩ := (G.filter (fun i ↦ LeftExposed i)).exists_max_image tL hLE_ne
  obtain ⟨hsG, hs_LE⟩ := Finset.mem_filter.mp hs_mem
  have hno_closer : ∀ j ∈ G, ¬ CloserOn j s_star := by
    by_contra hex; push Not at hex
    let B := G.filter (fun j ↦ CloserOn j s_star)
    have hB_ne : B.Nonempty := by
      obtain ⟨j, hjG, hcl⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨hjG, hcl⟩⟩
    have hB_gt : ∀ j ∈ B, tL s_star < tL j := by
      intro j hjB
      obtain ⟨hjG, w, hw_ne, hw_y, hws1, hws2, hwj1, hwj2, hlt_w⟩ := Finset.mem_filter.mp hjB
      have hjs : j ≠ s_star := fun h ↦ by subst h; exact lt_irrefl _ hlt_w
      by_contra hle; push Not at hle
      have hts_le_tj : tL s_star ≤ tR j := le_trans hws1 hwj2
      rcases eq_or_lt_of_le hts_le_tj with heq | hlt_r
      · have hpw : polarParam q₀ b₀ w = tL s_star := by linarith
        have h1 := (rayDist_of_polarParam_eq hqb hw_ne (hG_ne_q s_star hsG).1 hw_y
          (hG_y s_star hsG).1 hpw (u := eU j) (v := eV j)).1
        have h2 := (rayDist_of_polarParam_eq hqb hw_ne (hG_ne_q s_star hsG).1 hw_y
          (hG_y s_star hsG).1 hpw (u := eU s_star) (v := eV s_star)).1
        linarith [hs_LE.1 j hjG hle hts_le_tj]
      · let rmin := if tR s_star ≤ tR j then eV s_star else eV j
        have hr_ne : rmin ≠ q₀ := by dsimp only [rmin]; split_ifs <;> exact (hG_ne_q _ ‹_›).2
        have hr_y : 0 ≤ orient2D q₀ b₀ rmin := by
          dsimp only [rmin]; split_ifs <;> exact (hG_y _ ‹_›).2
        have hr_p : polarParam q₀ b₀ rmin = min (tR s_star) (tR j) := by
          dsimp only [rmin]; split_ifs with h
          · exact (min_eq_left h).symm
          · exact (min_eq_right (le_of_not_ge h)).symm
        obtain ⟨wm, hwm_ne, hwm_y, hwm_gt, hwm_lt⟩ := exists_between_polarParam hqb
          (hG_ne_q s_star hsG).1 hr_ne (hG_y s_star hsG).1 hr_y
          (by rw [hr_p]; exact lt_min (hG_tLtR s_star hsG) hlt_r)
        rw [hr_p] at hwm_lt
        have hwm_le := rayDist_le_of_noncrossing_overlap hqb (hG_ne_q j hjG).1 (hG_ne_q j hjG).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hw_ne hwm_ne
          (hG_y j hjG).1 (hG_y j hjG).2 (hG_y s_star hsG).1 (hG_y s_star hsG).2 hw_y hwm_y
          (hG_or j hjG) (hG_or s_star hsG) (hG_nc hjs) ⟨hwj1, hwj2⟩ ⟨hws1, hws2⟩
          ⟨by linarith, (lt_of_lt_of_le hwm_lt (min_le_right _ _)).le⟩
          ⟨hwm_gt.le, (lt_of_lt_of_le hwm_lt (min_le_left _ _)).le⟩
          (Or.inr ⟨by linarith, lt_of_lt_of_le hwm_lt (min_le_right _ _),
            hwm_gt, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩) hlt_w
        have hwm_lt' := rayDist_lt_of_le_in_open_overlap hqb (hG_ne_q j hjG).1 (hG_ne_q j hjG).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hwm_ne (hG_y j hjG).1 (hG_y j hjG).2
          (hG_y s_star hsG).1 (hG_y s_star hsG).2 hwm_y (hG_or j hjG) (hG_or s_star hsG)
          (hG_nc hjs) ⟨by linarith, lt_of_lt_of_le hwm_lt (min_le_right _ _)⟩
          ⟨hwm_gt, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩ hwm_le
        have hu_le := rayDist_le_of_noncrossing_overlap hqb (hG_ne_q j hjG).1 (hG_ne_q j hjG).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hwm_ne (hG_ne_q s_star hsG).1
          (hG_y j hjG).1 (hG_y j hjG).2 (hG_y s_star hsG).1 (hG_y s_star hsG).2 hwm_y
          (hG_y s_star hsG).1 (hG_or j hjG) (hG_or s_star hsG) (hG_nc hjs)
          ⟨by linarith, (lt_of_lt_of_le hwm_lt (min_le_right _ _)).le⟩
          ⟨hwm_gt.le, (lt_of_lt_of_le hwm_lt (min_le_left _ _)).le⟩
          ⟨hle, hts_le_tj⟩ ⟨le_rfl, (hG_tLtR s_star hsG).le⟩
          (Or.inl ⟨by linarith, lt_of_lt_of_le hwm_lt (min_le_right _ _),
            hwm_gt, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩) hwm_lt'
        have hu_eq := le_antisymm hu_le (hs_LE.1 j hjG hle hts_le_tj)
        linarith [hs_LE.2 j hjG hle hlt_r hu_eq wm hwm_ne hwm_y hwm_gt hwm_lt]
    obtain ⟨s₁, hs₁B, hs₁_min⟩ := B.exists_min_image tL hB_ne
    obtain ⟨hs₁G, ws1, hws1_ne, hws1_y, hws1_s1, hws1_s2, hws1_j1, hws1_j2, hws1_lt⟩ :=
      Finset.mem_filter.mp hs₁B
    have hx₁_gt : tL s_star < tL s₁ := hB_gt s₁ hs₁B
    have hx₁_le : tL s₁ ≤ tR s_star := le_trans hws1_j1 hws1_s2
    let z₁ := eU s₁
    have hz₁_ne : z₁ ≠ q₀ := (hG_ne_q s₁ hs₁G).1
    have hz₁_y : 0 ≤ orient2D q₀ b₀ z₁ := (hG_y s₁ hs₁G).1
    have hs1_ne_s : s₁ ≠ s_star := fun h ↦ by subst h; exact lt_irrefl _ hx₁_gt
    have hs1_strict : rayDist q₀ (eU s₁) (eV s₁) z₁ < rayDist q₀ (eU s_star) (eV s_star) z₁ := by
      rcases eq_or_lt_of_le hx₁_le with heq | hlt_r
      · have hpw : polarParam q₀ b₀ ws1 = polarParam q₀ b₀ z₁ := by linarith
        have h1 := (rayDist_of_polarParam_eq hqb hws1_ne hz₁_ne hws1_y hz₁_y hpw
          (u := eU s₁) (v := eV s₁)).1
        have h2 := (rayDist_of_polarParam_eq hqb hws1_ne hz₁_ne hws1_y hz₁_y hpw
          (u := eU s_star) (v := eV s_star)).1
        linarith
      · let rmin := if tR s_star ≤ tR s₁ then eV s_star else eV s₁
        have hr_ne : rmin ≠ q₀ := by dsimp only [rmin]; split_ifs <;> exact (hG_ne_q _ ‹_›).2
        have hr_y : 0 ≤ orient2D q₀ b₀ rmin := by
          dsimp only [rmin]; split_ifs <;> exact (hG_y _ ‹_›).2
        have hr_p : polarParam q₀ b₀ rmin = min (tR s_star) (tR s₁) := by
          dsimp only [rmin]; split_ifs with h
          · exact (min_eq_left h).symm
          · exact (min_eq_right (le_of_not_ge h)).symm
        obtain ⟨wm, hwm_ne, hwm_y, hwm_gt, hwm_lt⟩ := exists_between_polarParam hqb
          hz₁_ne hr_ne hz₁_y hr_y (by rw [hr_p]; exact lt_min hlt_r (hG_tLtR s₁ hs₁G))
        rw [hr_p] at hwm_lt
        have hwm_le := rayDist_le_of_noncrossing_overlap hqb hz₁_ne (hG_ne_q s₁ hs₁G).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hws1_ne hwm_ne
          hz₁_y (hG_y s₁ hs₁G).2 (hG_y s_star hsG).1 (hG_y s_star hsG).2 hws1_y hwm_y
          (hG_or s₁ hs₁G) (hG_or s_star hsG) (hG_nc hs1_ne_s) ⟨hws1_j1, hws1_j2⟩ ⟨hws1_s1, hws1_s2⟩
          ⟨hwm_gt.le, (lt_of_lt_of_le hwm_lt (min_le_right _ _)).le⟩
          ⟨by linarith, (lt_of_lt_of_le hwm_lt (min_le_left _ _)).le⟩
          (Or.inr ⟨hwm_gt, lt_of_lt_of_le hwm_lt (min_le_right _ _),
            by linarith, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩) hws1_lt
        have hwm_lt' := rayDist_lt_of_le_in_open_overlap hqb hz₁_ne (hG_ne_q s₁ hs₁G).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hwm_ne hz₁_y (hG_y s₁ hs₁G).2
          (hG_y s_star hsG).1 (hG_y s_star hsG).2 hwm_y (hG_or s₁ hs₁G) (hG_or s_star hsG)
          (hG_nc hs1_ne_s) ⟨hwm_gt, lt_of_lt_of_le hwm_lt (min_le_right _ _)⟩
          ⟨by linarith, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩ hwm_le
        have hz_le := rayDist_le_of_noncrossing_overlap hqb hz₁_ne (hG_ne_q s₁ hs₁G).2
          (hG_ne_q s_star hsG).1 (hG_ne_q s_star hsG).2 hwm_ne hz₁_ne
          hz₁_y (hG_y s₁ hs₁G).2 (hG_y s_star hsG).1 (hG_y s_star hsG).2 hwm_y hz₁_y
          (hG_or s₁ hs₁G) (hG_or s_star hsG) (hG_nc hs1_ne_s)
          ⟨hwm_gt.le, (lt_of_lt_of_le hwm_lt (min_le_right _ _)).le⟩
          ⟨by linarith, (lt_of_lt_of_le hwm_lt (min_le_left _ _)).le⟩
          ⟨le_rfl, (hG_tLtR s₁ hs₁G).le⟩ ⟨hx₁_gt.le, hlt_r.le⟩
          (Or.inl ⟨hwm_gt, lt_of_lt_of_le hwm_lt (min_le_right _ _),
            by linarith, lt_of_lt_of_le hwm_lt (min_le_left _ _)⟩) hwm_lt'
        refine lt_of_le_of_ne hz_le fun heq ↦ ?_
        have hz_op : z₁ ∈ openSegment ℝ (eU s_star) (eV s_star) :=
          mem_openSegment_of_rayDist_eq_self_left hqb hz₁_ne (hG_ne_q s_star hsG).1
            (hG_ne_q s_star hsG).2 hz₁_y (hG_y s_star hsG).1 (hG_y s_star hsG).2
            (hG_or s₁ hs₁G) (hG_or s_star hsG) hx₁_gt hlt_r heq
        rw [hG_open_eq s_star] at hz_op
        have hz₁_S : z₁ ∈ S := by
          dsimp only [z₁, eU]; split_ifs <;>
            exact hQ_mem _ (by rw [polyOfList_apply]; exact List.getElem_mem _)
        exact Set.disjoint_left.mp (hQ_open s_star) hz_op (Finset.mem_coe.mpr hz₁_S)
    let H₁ := G.filter (fun t ↦ tL t ≤ tL s₁ ∧ tL s₁ ≤ tR t)
    have hH₁_ne : H₁.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨hs₁G, le_rfl, (hG_tLtR s₁ hs₁G).le⟩⟩
    obtain ⟨t₀, ht₀H₁, ht₀_min⟩ := H₁.exists_min_image
      (fun t ↦ rayDist q₀ (eU t) (eV t) z₁) hH₁_ne
    let d_min := rayDist q₀ (eU t₀) (eV t₀) z₁
    let M₁ := H₁.filter (fun t ↦ rayDist q₀ (eU t) (eV t) z₁ = d_min)
    have hM₁_ne : M₁.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨ht₀H₁, rfl⟩⟩
    have hM₁_tL : ∀ t ∈ M₁, tL t = tL s₁ := by
      intro t htM; obtain ⟨htH₁, htd⟩ := Finset.mem_filter.mp htM
      obtain ⟨htG, ht1, ht2⟩ := Finset.mem_filter.mp htH₁
      have hlt_s : rayDist q₀ (eU t) (eV t) z₁ < rayDist q₀ (eU s_star) (eV s_star) z₁ := by
        linarith [ht₀_min s₁ (Finset.mem_filter.mpr ⟨hs₁G, le_rfl, (hG_tLtR s₁ hs₁G).le⟩)]
      exact le_antisymm ht1 (hs₁_min t (Finset.mem_filter.mpr ⟨htG, z₁, hz₁_ne, hz₁_y, hx₁_gt.le,
        hx₁_le, ht1, ht2, hlt_s⟩))
    obtain ⟨tR_min, htRmM, htRm_le⟩ := M₁.exists_min_image tR hM₁_ne
    have htRmG : tR_min ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp htRmM).1).1
    obtain ⟨w₁, hw₁_ne, hw₁_y, hw₁_gt, hw₁_lt⟩ := exists_between_polarParam hqb
      hz₁_ne (hG_ne_q tR_min htRmG).2 hz₁_y (hG_y tR_min htRmG).2
      (by change tL s₁ < tR tR_min; rw [← hM₁_tL tR_min htRmM]; exact hG_tLtR tR_min htRmG)
    obtain ⟨t_star, htsM, hts_min⟩ := M₁.exists_min_image
      (fun t ↦ rayDist q₀ (eU t) (eV t) w₁) hM₁_ne
    have htsG : t_star ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp htsM).1).1
    have hts_tL : tL t_star = tL s₁ := hM₁_tL t_star htsM
    have hts_d : rayDist q₀ (eU t_star) (eV t_star) z₁ = d_min := (Finset.mem_filter.mp htsM).2
    have hts_LE : LeftExposed t_star := by
      constructor
      · intro j hjG hj1 hj2
        have hjH₁ : j ∈ H₁ := Finset.mem_filter.mpr ⟨hjG, by linarith, by linarith⟩
        have h1 := (rayDist_of_polarParam_eq hqb (hG_ne_q t_star htsG).1 hz₁_ne
          (hG_y t_star htsG).1 hz₁_y hts_tL (u := eU t_star) (v := eV t_star)).1
        have h2 := (rayDist_of_polarParam_eq hqb (hG_ne_q t_star htsG).1 hz₁_ne
          (hG_y t_star htsG).1 hz₁_y hts_tL (u := eU j) (v := eV j)).1
        linarith [ht₀_min j hjH₁]
      · intro j hjG hj1 hj2 hdeq w hw_ne hw_y hw_gt hw_lt
        have h1 := (rayDist_of_polarParam_eq hqb (hG_ne_q t_star htsG).1 hz₁_ne
          (hG_y t_star htsG).1 hz₁_y hts_tL (u := eU t_star) (v := eV t_star)).1
        have h2 := (rayDist_of_polarParam_eq hqb (hG_ne_q t_star htsG).1 hz₁_ne
          (hG_y t_star htsG).1 hz₁_y hts_tL (u := eU j) (v := eV j)).1
        have hjM : j ∈ M₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hjG, by linarith, by linarith⟩, by linarith⟩
        by_cases hjt : j = t_star
        · subst hjt; exact le_rfl
        · have hw₁_t : tL t_star < polarParam q₀ b₀ w₁ ∧ polarParam q₀ b₀ w₁ < tR t_star :=
            ⟨by linarith, lt_of_lt_of_le hw₁_lt (htRm_le t_star htsM)⟩
          have hw₁_j : tL j < polarParam q₀ b₀ w₁ ∧ polarParam q₀ b₀ w₁ < tR j :=
            ⟨by linarith [hM₁_tL j hjM], lt_of_lt_of_le hw₁_lt (htRm_le j hjM)⟩
          have hlt_w1 := rayDist_lt_of_le_in_open_overlap hqb (hG_ne_q t_star htsG).1
            (hG_ne_q t_star htsG).2 (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₁_ne
            (hG_y t_star htsG).1 (hG_y t_star htsG).2 (hG_y j hjG).1 (hG_y j hjG).2 hw₁_y
            (hG_or t_star htsG) (hG_or j hjG) (hG_nc (Ne.symm hjt)) hw₁_t hw₁_j (hts_min j hjM)
          exact rayDist_le_of_noncrossing_overlap hqb (hG_ne_q t_star htsG).1
            (hG_ne_q t_star htsG).2 (hG_ne_q j hjG).1 (hG_ne_q j hjG).2 hw₁_ne hw_ne
            (hG_y t_star htsG).1 (hG_y t_star htsG).2 (hG_y j hjG).1 (hG_y j hjG).2 hw₁_y hw_y
            (hG_or t_star htsG) (hG_or j hjG) (hG_nc (Ne.symm hjt))
            ⟨hw₁_t.1.le, hw₁_t.2.le⟩ ⟨hw₁_j.1.le, hw₁_j.2.le⟩
            ⟨hw_gt.le, (lt_of_lt_of_le hw_lt (min_le_left _ _)).le⟩
            ⟨by linarith [hM₁_tL j hjM], (lt_of_lt_of_le hw_lt (min_le_right _ _)).le⟩
            (Or.inl ⟨hw₁_t.1, hw₁_t.2, hw₁_j.1, hw₁_j.2⟩) hlt_w1
    linarith [hs_max t_star (Finset.mem_filter.mpr ⟨htsG, hts_LE⟩)]
  -- Step 2: Prove `T₀ ∩ boundary Q ⊆ segment ℝ u_s v_s`.
  let u_s := eU s_star
  let v_s := eV s_star
  let T₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({q₀, u_s, v_s} : Set _)
  have hT₀_bd : T₀ ∩ (polyOfList Q).boundary ℝ ⊆ segment ℝ u_s v_s := by
    intro z ⟨hzT, hzB⟩
    by_contra hz_not_seg
    obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ :=
      mem_convexHull_triple_exists (hG_or s_star hsG).ne' hzT
    simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hzB
    obtain ⟨j, hjz⟩ := hzB
    have hz_ne_q : a • q₀ + b • u_s + c • v_s ≠ q₀ := fun h ↦ hq₀_not_seg j (h ▸ hjz)
    have hbc_pos : 0 < b + c := by
      by_contra hle; push Not at hle
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      exact hz_ne_q (by rw [ha1, hb0, hc0]; simp)
    have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le ha with rfl | h
      · exact False.elim (hz_not_seg
          ⟨b, c, hb, hc, by linarith, by simp only [zero_smul, zero_add]; rfl⟩)
      · exact h
    let p_z := (b / (b + c)) • u_s + (c / (b + c)) • v_s
    have hz_ray : a • q₀ + b • u_s + c • v_s = q₀ + (b + c) • (p_z - q₀) := by
      dsimp only [p_z]; rw [smul_sub, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne']
      have hq1 : a • q₀ = q₀ - (b + c) • q₀ := by
        rw [show a = 1 - (b + c) by linarith, sub_smul, one_smul]
      rw [hq1]; abel
    have hpz_seg : p_z ∈ segment ℝ u_s v_s :=
      ⟨b / (b + c), c / (b + c), div_nonneg hb hbc_pos.le, div_nonneg hc hbc_pos.le,
        by field_simp [hbc_pos.ne'], rfl⟩
    have hpz_y : 0 ≤ orient2D q₀ b₀ p_z := by
      dsimp only [p_z]; rw [orient2D_combo q₀ b₀ u_s v_s (by field_simp [hbc_pos.ne'])]
      exact add_nonneg (mul_nonneg (div_nonneg hb hbc_pos.le) (hG_y s_star hsG).1)
        (mul_nonneg (div_nonneg hc hbc_pos.le) (hG_y s_star hsG).2)
    have hpz_ne : p_z ≠ q₀ := fun h ↦ hz_ne_q (by rw [hz_ray, h, sub_self, smul_zero, add_zero])
    have hz_y : 0 ≤ orient2D q₀ b₀ (a • q₀ + b • u_s + c • v_s) := by
      rw [hz_ray]; have : orient2D q₀ b₀ (q₀ + (b + c) • (p_z - q₀)) =
          (b + c) * orient2D q₀ b₀ p_z := by
        simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [this]; exact mul_nonneg hbc_pos.le hpz_y
    have hpz_in : tL s_star ≤ polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) ∧
        polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) ≤ tR s_star := by
      rw [hz_ray, polarParam_of_ray_smul hbc_pos]
      exact polarParam_mem_Icc_of_mem_segment_nonradial hqb (hG_ne_q s_star hsG).1
        (hG_ne_q s_star hsG).2 hpz_ne (hG_y s_star hsG).1 (hG_y s_star hsG).2 hpz_y
        (hG_or s_star hsG) hpz_seg
    have hz_dist_lt : ‖(a • q₀ + b • u_s + c • v_s) - q₀‖ <
        rayDist q₀ u_s v_s (a • q₀ + b • u_s + c • v_s) := by
      have hds_eq : rayDist q₀ u_s v_s p_z = ‖p_z - q₀‖ :=
        rayDist_eq_norm_of_mem_segment (hG_or s_star hsG) hpz_seg
      have hsame_r := (rayDist_of_polarParam_eq hqb hz_ne_q hpz_ne hz_y hpz_y
        (by rw [hz_ray, polarParam_of_ray_smul hbc_pos]) (u := u_s) (v := v_s)).1
      rw [hsame_r, hds_eq, hz_ray, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hbc_pos.le]
      nlinarith [norm_sub_pos_of_ne hpz_ne]
    rw [← hG_seg_eq j] at hjz
    by_cases hjG : j ∈ G
    · have hj_in := polarParam_mem_Icc_of_mem_segment_nonradial hqb (hG_ne_q j hjG).1
        (hG_ne_q j hjG).2 hz_ne_q (hG_y j hjG).1 (hG_y j hjG).2 hz_y (hG_or j hjG) hjz
      have hzd_j : rayDist q₀ (eU j) (eV j) (a • q₀ + b • u_s + c • v_s) =
          ‖(a • q₀ + b • u_s + c • v_s) - q₀‖ :=
        rayDist_eq_norm_of_mem_segment (hG_or j hjG) hjz
      exact hno_closer j hjG ⟨a • q₀ + b • u_s + c • v_s, hz_ne_q, hz_y, hpz_in.1, hpz_in.2,
        hj_in.1, hj_in.2, by linarith⟩
    · have hj0 : orient2D q₀ (polyOfList Q j) (polyOfList Q (finRotate Q.length j)) = 0 := by
        by_contra hne; exact hjG (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [hG_seg_eq j] at hjz
      have hp_jf : polarParam q₀ b₀ (polyOfList Q j) =
          polarParam q₀ b₀ (polyOfList Q (finRotate Q.length j)) :=
        polarParam_eq_of_orient2D_zero_of_notMem_segment hqb (hQ_not_q₀ j)
          (hQ_not_q₀ (finRotate Q.length j)) (hQ_y j) (hQ_y (finRotate Q.length j)) hj0
          (hq₀_not_seg j)
      have hp_j_eq : polarParam q₀ b₀ (polyOfList Q j) =
          polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) := by
        rcases hjz with ⟨t₁, t₂, ht₁, ht₂, hts, htc⟩
        have hsmul := exists_pos_smul_of_polarParam_eq hqb (hQ_not_q₀ j)
          (hQ_not_q₀ (finRotate Q.length j)) (hQ_y j) (hQ_y (finRotate Q.length j)) hp_jf
        let c_z := t₁ + t₂ * (‖polyOfList Q (finRotate Q.length j) - q₀‖ / ‖polyOfList Q j - q₀‖)
        have hcz_pos : 0 < c_z := by
          have hrp : 0 < ‖polyOfList Q (finRotate Q.length j) - q₀‖ / ‖polyOfList Q j - q₀‖ :=
            div_pos (norm_sub_pos_of_ne (hQ_not_q₀ _)) (norm_sub_pos_of_ne (hQ_not_q₀ j))
          rcases eq_or_lt_of_le ht₁ with rfl | ht1p <;> nlinarith
        have hz_eq_ray : a • q₀ + b • u_s + c • v_s = q₀ + c_z • (polyOfList Q j - q₀) := by
          rw [← htc, hsmul]
          calc t₁ • polyOfList Q j +
                t₂ • (q₀ + (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                  ‖polyOfList Q j - q₀‖) • (polyOfList Q j - q₀))
              = (t₁ + t₂) • q₀ +
                (t₁ + t₂ * (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                  ‖polyOfList Q j - q₀‖)) • (polyOfList Q j - q₀) := by
                rw [smul_add, smul_smul, add_smul, add_smul, smul_sub, smul_sub]; abel
            _ = q₀ + c_z • (polyOfList Q j - q₀) := by rw [hts, one_smul]
        rw [hz_eq_ray, polarParam_of_ray_smul hcz_pos]
      let V_ray := Finset.univ.filter fun k : Fin Q.length ↦
        polarParam q₀ b₀ (polyOfList Q k) = polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s)
      have hV_ne : V_ray.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_j_eq⟩⟩
      obtain ⟨kmin, hkminV, hkmin_le⟩ := V_ray.exists_min_image
        (fun k ↦ ‖polyOfList Q k - q₀‖) hV_ne
      have hkmin_p : polarParam q₀ b₀ (polyOfList Q kmin) =
          polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) := (Finset.mem_filter.mp hkminV).2
      have hkmin_dist_lt : ‖polyOfList Q kmin - q₀‖ <
          rayDist q₀ u_s v_s (a • q₀ + b • u_s + c • v_s) := by
        rcases hjz with ⟨t₁, t₂, ht₁, ht₂, hts, htc⟩
        have hfj : finRotate Q.length j ∈ V_ray :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_jf.symm.trans hp_j_eq⟩
        have hj_sm := exists_pos_smul_of_polarParam_eq hqb (hQ_not_q₀ kmin) (hQ_not_q₀ j)
          (hQ_y kmin) (hQ_y j) (hkmin_p.trans hp_j_eq.symm)
        have hfj_sm := exists_pos_smul_of_polarParam_eq hqb (hQ_not_q₀ kmin)
          (hQ_not_q₀ (finRotate Q.length j)) (hQ_y kmin) (hQ_y (finRotate Q.length j))
          (hkmin_p.trans (Finset.mem_filter.mp hfj).2.symm)
        have hz_norm : ‖(a • q₀ + b • u_s + c • v_s) - q₀‖ =
            t₁ * ‖polyOfList Q j - q₀‖ + t₂ * ‖polyOfList Q (finRotate Q.length j) - q₀‖ := by
          have hsub : (a • q₀ + b • u_s + c • v_s) - q₀ =
              ((t₁ * ‖polyOfList Q j - q₀‖ + t₂ * ‖polyOfList Q (finRotate Q.length j) - q₀‖) /
                ‖polyOfList Q kmin - q₀‖) • (polyOfList Q kmin - q₀) := by
            rw [← htc]
            conv_lhs => rw [hj_sm, hfj_sm]
            have hq1 : t₁ • q₀ + t₂ • q₀ = q₀ := by rw [← add_smul, hts, one_smul]
            have h1 : t₁ • (q₀ + (‖polyOfList Q j - q₀‖ / ‖polyOfList Q kmin - q₀‖) •
                  (polyOfList Q kmin - q₀)) +
                t₂ • (q₀ + (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                  ‖polyOfList Q kmin - q₀‖) • (polyOfList Q kmin - q₀)) - q₀ =
                (t₁ * (‖polyOfList Q j - q₀‖ / ‖polyOfList Q kmin - q₀‖) +
                  t₂ * (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                    ‖polyOfList Q kmin - q₀‖)) • (polyOfList Q kmin - q₀) := by
              rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
              calc t₁ • q₀ + (t₁ * (‖polyOfList Q j - q₀‖ / ‖polyOfList Q kmin - q₀‖)) •
                      (polyOfList Q kmin - q₀) +
                    (t₂ • q₀ + (t₂ * (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                      ‖polyOfList Q kmin - q₀‖)) • (polyOfList Q kmin - q₀)) - q₀
                  = (t₁ • q₀ + t₂ • q₀ - q₀) +
                    ((t₁ * (‖polyOfList Q j - q₀‖ / ‖polyOfList Q kmin - q₀‖)) •
                      (polyOfList Q kmin - q₀) +
                    (t₂ * (‖polyOfList Q (finRotate Q.length j) - q₀‖ /
                      ‖polyOfList Q kmin - q₀‖)) • (polyOfList Q kmin - q₀)) := by abel
                _ = _ := by rw [hq1, sub_self, zero_add]
            rw [h1]; congr 1; field_simp [(norm_sub_pos_of_ne (hQ_not_q₀ kmin)).ne']
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (norm_sub_pos_of_ne (hQ_not_q₀ kmin)).ne']
        have hle_j := hkmin_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_j_eq⟩)
        have hle_fj := hkmin_le (finRotate Q.length j) hfj
        have hkm_eq : t₁ * ‖polyOfList Q kmin - q₀‖ + t₂ * ‖polyOfList Q kmin - q₀‖ =
            ‖polyOfList Q kmin - q₀‖ := by
          linear_combination ‖polyOfList Q kmin - q₀‖ * hts
        linarith [mul_le_mul_of_nonneg_left hle_j ht₁, mul_le_mul_of_nonneg_left hle_fj ht₂]
      let prev : Fin Q.length := ⟨(kmin.1 + Q.length - 1) % Q.length, Nat.mod_lt _ (by omega)⟩
      have hprev_rot : finRotate Q.length prev = kmin := by
        apply Fin.ext; rw [finRotate_val_eq]; dsimp only [prev]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show kmin.1 + Q.length - 1 + 1 = kmin.1 + Q.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt kmin.isLt]
      have hor_incident : kmin ∈ G ∨ prev ∈ G := by
        by_contra hneither; push Not at hneither
        have h1_0 : orient2D q₀ (polyOfList Q kmin) (polyOfList Q (finRotate Q.length kmin)) =
          0 := by
          by_contra hne; exact hneither.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h2_0 : orient2D q₀ (polyOfList Q prev) (polyOfList Q (finRotate Q.length prev)) =
          0 := by
          by_contra hne; exact hneither.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hp_next := (polarParam_eq_of_orient2D_zero_of_notMem_segment hqb (hQ_not_q₀ kmin)
          (hQ_not_q₀ (finRotate Q.length kmin)) (hQ_y kmin) (hQ_y (finRotate Q.length kmin))
          h1_0 (hq₀_not_seg kmin)).symm
        have hp_prev := polarParam_eq_of_orient2D_zero_of_notMem_segment hqb (hQ_not_q₀ prev)
          (hQ_not_q₀ (finRotate Q.length prev)) (hQ_y prev) (hQ_y (finRotate Q.length prev))
          h2_0 (hq₀_not_seg prev)
        rw [hprev_rot] at hp_prev
        exact false_of_both_neighbors_same_ray hqb hQ hQ_not_q₀ hQ_y hp_prev hp_next
          (hkmin_le prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_prev.trans hkmin_p⟩))
          (hkmin_le (finRotate Q.length kmin)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_next.trans hkmin_p⟩))
      have hcontrad_e : ∀ e_nr ∈ G, (polyOfList Q kmin = eU e_nr ∨ polyOfList Q kmin = eV e_nr) →
          False := by
        intro e_nr heG hkend
        have hray_e : rayDist q₀ (eU e_nr) (eV e_nr) (polyOfList Q kmin) =
            ‖polyOfList Q kmin - q₀‖ := by
          rcases hkend with h | h
          · rw [h]; exact hrayDist_u e_nr heG
          · rw [h]; exact rayDist_self_right (hG_or e_nr heG)
        have hsame_e := (rayDist_of_polarParam_eq hqb (hQ_not_q₀ kmin) hz_ne_q (hQ_y kmin) hz_y
          hkmin_p (u := eU e_nr) (v := eV e_nr)).1
        have htr : tL e_nr ≤ polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) ∧
            polarParam q₀ b₀ (a • q₀ + b • u_s + c • v_s) ≤ tR e_nr := by
          rw [← hkmin_p]; rcases hkend with h | h
          · rw [h]; exact ⟨le_rfl, (hG_tLtR e_nr heG).le⟩
          · rw [h]; exact ⟨(hG_tLtR e_nr heG).le, le_rfl⟩
        exact hno_closer e_nr heG ⟨a • q₀ + b • u_s + c • v_s, hz_ne_q, hz_y, hpz_in.1, hpz_in.2,
          htr.1, htr.2, by linarith⟩
      rcases hor_incident with hkG | hpG
      · refine hcontrad_e kmin hkG ?_; dsimp only [eU, eV]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine hcontrad_e prev hpG ?_; dsimp only [eU, eV]; rw [hprev_rot]; split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
  -- Step 3: Pick `q_star ∈ (S \ Q.toFinset) ∩ T₀` minimizing `orient2D q u_s v_s`.
  let C_cand := (S \ Q.toFinset).filter (fun q ↦ q ∈ T₀)
  have hC_ne : C_cand.Nonempty := ⟨q₀, Finset.mem_filter.mpr
    ⟨hq₀M, subset_convexHull ℝ _ (by simp)⟩⟩
  obtain ⟨q_star, hqsC, hqs_min⟩ := C_cand.exists_min_image (fun q ↦ orient2D q u_s v_s) hC_ne
  obtain ⟨hqsM, hqsT₀⟩ := Finset.mem_filter.mp hqsC
  obtain ⟨hqsS, hqs_notQ⟩ := Finset.mem_sdiff.mp hqsM
  have hqs_not_seg : q_star ∉ segment ℝ u_s v_s := by
    intro hmem; rw [hG_seg_eq s_star] at hmem
    rcases mem_segment_iff_open_or_end.mp hmem with hop | h | h
    · exact Set.disjoint_left.mp (hQ_open s_star) hop (Finset.mem_coe.mpr hqsS)
    · exact hqs_notQ (List.mem_toFinset.mpr (by rw [h, polyOfList_apply]; exact List.getElem_mem _))
    · exact hqs_notQ (List.mem_toFinset.mpr (by rw [h, polyOfList_apply]; exact List.getElem_mem _))
  have hor_combo_uv : ∀ (p : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ), a + b + c = 1 →
      orient2D (a • p + b • u_s + c • v_s) u_s v_s = a * orient2D p u_s v_s := by
    intro p a b c hsum
    have hc : c = 1 - a - b := by linarith
    subst hc
    simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hqs_or_pos : 0 < orient2D q_star u_s v_s := by
    obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ :=
      mem_convexHull_triple_exists (hG_or s_star hsG).ne' hqsT₀
    have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le ha with rfl | h
      · exact False.elim (hqs_not_seg
          ⟨b, c, hb, hc, by linarith, by simp only [zero_smul, zero_add]; rfl⟩)
      · exact h
    rw [hor_combo_uv q₀ a b c hsum]; exact mul_pos ha_pos (hG_or s_star hsG)
  let T_star : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({q_star, u_s, v_s} : Set _)
  have hT_sub_T₀ : T_star ⊆ T₀ := convexHull_min (fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hqsT₀
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _)
  have hT_inter_S : T_star ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {q_star, u_s, v_s} := by
    intro x ⟨hxT, hxS⟩; by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    by_cases hxQ : x ∈ Q.toFinset
    · have hxB : x ∈ (polyOfList Q).boundary ℝ := by
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxQ)
        simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
        refine ⟨⟨k, hk⟩, ?_⟩; rw [polyOfList_apply, hkx]; exact left_mem_segment ℝ _ _
      have hx_seg := hT₀_bd ⟨hT_sub_T₀ hxT, hxB⟩
      rcases mem_segment_iff_open_or_end.mp hx_seg with hop | rfl | rfl
      · rw [hG_open_eq s_star] at hop; exact Set.disjoint_left.mp (hQ_open s_star) hop hxS
      · exact hnot.2.1 rfl
      · exact hnot.2.2 rfl
    · have hxC : x ∈ C_cand := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxS, hxQ⟩, hT_sub_T₀ hxT⟩
      obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ :=
        mem_convexHull_triple_exists hqs_or_pos.ne' hxT
      have ha_lt1 : a < 1 := by
        by_contra hge; have ha1 : a = 1 := by linarith
        have hb0 : b = 0 := by linarith
        have hc0 : c = 0 := by linarith
        exact hnot.1 (by rw [ha1, hb0, hc0]; simp)
      have hle_min := hqs_min _ hxC
      rw [hor_combo_uv q_star a b c hsum] at hle_min; nlinarith
  -- Step 4: Form `Q' := q_star :: Q.rotate ((s_star.1 + 1) % Q.length)`.
  let Q_rot := Q.rotate ((s_star.1 + 1) % Q.length)
  have hQrot_len : Q_rot.length = Q.length := List.length_rotate Q _
  let Q' := q_star :: Q_rot
  have hQ'_len : Q'.length = Q.length + 1 := by rw [List.length_cons, hQrot_len]
  have hQ'_nd : Q'.Nodup := List.nodup_cons.mpr
    ⟨fun h ↦ hqs_notQ (List.mem_toFinset.mpr (List.mem_rotate.mp h)), List.nodup_rotate.mpr hQ_nd⟩
  have hQ'_mem : ∀ x ∈ Q', x ∈ S := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | h
    · exact hqsS
    · exact hQ_mem x (List.mem_rotate.mp h)
  let p_u := polyOfList Q s_star
  let p_v := polyOfList Q (finRotate Q.length s_star)
  have hpu_pv_eq : ({p_u, p_v} : Set _) = {u_s, v_s} ∧
      segment ℝ p_u p_v = segment ℝ u_s v_s ∧ orient2D q_star p_u p_v ≠ 0 := by
    refine ⟨?_, (hG_seg_eq s_star).symm, ?_⟩
    · dsimp only [u_s, v_s, eU, eV, p_u, p_v]; split_ifs
      · rfl
      · ext x; simp [or_comm]
    · dsimp only [u_s, v_s, eU, eV, p_u, p_v] at hqs_or_pos ⊢; split_ifs at hqs_or_pos
      · exact hqs_or_pos.ne'
      · intro h; rw [orient2D_swap_bc] at hqs_or_pos; linarith
  have hQ'_e0 : polyOfList Q' ⟨0, by omega⟩ = q_star ∧
      polyOfList Q' (finRotate Q'.length ⟨0, by omega⟩) = p_v := by
    refine ⟨by rw [polyOfList_apply]; rfl, ?_⟩
    have hrot0 : (finRotate Q'.length ⟨0, by omega⟩).1 = 1 := by
      rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    simp only [polyOfList_apply, hrot0, Q', List.getElem_cons_succ, Q_rot, List.getElem_rotate,
      Nat.zero_add, Nat.mod_mod]
    rw [show p_v = Q[(finRotate Q.length s_star).1] from polyOfList_apply Q _]
    congr 1; exact (finRotate_val_eq s_star).symm
  have hQ'_elast : polyOfList Q' ⟨Q.length, by omega⟩ = p_u ∧
      polyOfList Q' (finRotate Q'.length ⟨Q.length, by omega⟩) = q_star := by
    refine ⟨?_, ?_⟩
    · have hget : Q'[Q.length]'(by omega) = Q_rot[Q.length - 1]'(by omega) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q.length ≠ 0)
        simp only [Q', hm, List.getElem_cons_succ, Nat.succ_sub_one]
      rw [polyOfList_apply, hget]
      simp only [Q_rot, List.getElem_rotate]
      rw [show p_u = Q[s_star.1]'s_star.isLt from polyOfList_apply Q _]
      congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show Q.length - 1 + (s_star.1 + 1) = s_star.1 + Q.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt s_star.isLt]
    · have hrotl : (finRotate Q'.length ⟨Q.length, by omega⟩).1 = 0 := by
        rw [finRotate_val_eq, show Q.length + 1 = Q'.length from hQ'_len.symm, Nat.mod_self]
      simp only [polyOfList_apply, hrotl, Q', List.getElem_cons_zero]
  have hQ'_emid : ∀ (k : Fin Q'.length), 0 < k.1 → k.1 < Q.length →
      let idx : Fin Q.length :=
        ⟨(k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length, Nat.mod_lt _ (by omega)⟩
      idx ≠ s_star ∧
      polyOfList Q' k = polyOfList Q idx ∧
      polyOfList Q' (finRotate Q'.length k) = polyOfList Q (finRotate Q.length idx) := by
    intro k hk0 hkl; dsimp only
    have hidx_ne : (⟨(k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length, Nat.mod_lt _ (by omega)⟩ :
        Fin Q.length) ≠ s_star := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
      have h1 : (k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length = (k.1 + s_star.1) % Q.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [h1] at hv
      by_cases hlt : k.1 + s_star.1 < Q.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show k.1 + s_star.1 = (k.1 + s_star.1 - Q.length) + Q.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    refine ⟨hidx_ne, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
      simp only [polyOfList_apply, hm, Q', List.getElem_cons_succ, Q_rot, List.getElem_rotate,
        Nat.succ_sub_one]
    · have hk1 : (finRotate Q'.length k).1 = k.1 + 1 := by
        rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
      have hidx1 : (finRotate Q.length
          ⟨(k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length, Nat.mod_lt _ (by omega)⟩).1 =
          ((k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length + 1) % Q.length := finRotate_val_eq _
      simp only [polyOfList_apply, hk1, hidx1, Q', List.getElem_cons_succ, Q_rot,
        List.getElem_rotate]
      congr 1
      have hL : (k.1 + (s_star.1 + 1) % Q.length) % Q.length = (k.1 + s_star.1 + 1) % Q.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hR : ((k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length + 1) % Q.length =
          (k.1 + s_star.1 + 1) % Q.length := by
        have h1 : (k.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length =
            (k.1 + s_star.1) % Q.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hL.trans hR.symm
  have hseg_q_sub : ∀ x ∈ ({p_u, p_v} : Set _),
      segment ℝ q_star x ⊆ T_star ∧ Disjoint (openSegment ℝ q_star x) (S : Set _) := by
    intro x hx
    have hx_uv : x = u_s ∨ x = v_s := by
      have hx' : x ∈ ({u_s, v_s} : Set _) := hpu_pv_eq.1 ▸ hx
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
    have hsub : segment ℝ q_star x ⊆ T_star := (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by rcases hx_uv with rfl | rfl <;> simp))
    refine ⟨hsub, Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
    have hz_end := hT_inter_S ⟨hsub (openSegment_subset_segment ℝ _ _ hz), hzS⟩
    have hne_qx : q_star ≠ x := fun h ↦ by
      rcases hx_uv with rfl | rfl
      · exact hqs_or_pos.ne' (by rw [h, orient2D_self_left])
      · exact hqs_or_pos.ne' (by rw [h, orient2D_self_outer])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_end
    rcases hz_end with rfl | rfl | rfl
    · exact left_notMem_openSegment_of_ne hne_qx hz
    · rcases hx_uv with rfl | rfl
      · exact right_notMem_openSegment_of_ne hne_qx hz
      · rcases hz with ⟨t₁, t₂, _, _, hsum, hcomb⟩
        have h0 : orient2D q_star v_s u_s = 0 := by
          rw [← hcomb, orient2D_combo q_star v_s q_star v_s hsum, orient2D_self_outer,
            orient2D_self_right]; ring
        rw [orient2D_swap_bc] at h0; linarith
    · rcases hx_uv with rfl | rfl
      · rcases hz with ⟨t₁, t₂, _, _, hsum, hcomb⟩
        have h0 : orient2D q_star u_s v_s = 0 := by
          rw [← hcomb, orient2D_combo q_star u_s q_star u_s hsum, orient2D_self_outer,
            orient2D_self_right]; ring
        exact hqs_or_pos.ne' h0
      · exact right_notMem_openSegment_of_ne hne_qx hz
  have hQ'_open : ∀ k : Fin Q'.length,
      Disjoint (openSegment ℝ (polyOfList Q' k) (polyOfList Q' (finRotate Q'.length k)))
        (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro k
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hQ'_e0.1, hQ'_e0.2]
      exact (hseg_q_sub p_v (Or.inr rfl)).2
    · by_cases hkl : k.1 = Q.length
      · rw [show k = ⟨Q.length, by omega⟩ from Fin.ext hkl, hQ'_elast.1, hQ'_elast.2,
          openSegment_symm]
        exact (hseg_q_sub p_u (Or.inl rfl)).2
      · obtain ⟨_, ha, hb⟩ := hQ'_emid k (by omega) (by omega); rw [ha, hb]; exact hQ_open _
  have hQ'_simp : IsSimplePolygonList Q' := by
    refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hQ'_nd fun k₁ k₂ hk12 ↦ ?_
    have htri_nc : SegmentsNoncrossing q_star p_v p_u q_star := by
      rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
      rcases hz1 with ⟨a₁, b₁, _, _, hs1, hc1⟩
      rcases hz2 with ⟨a₂, b₂, _, _, hs2, hc2⟩
      have hor_v : orient2D q_star p_v z = 0 := by
        rw [← hc1, orient2D_combo q_star p_v q_star p_v hs1, orient2D_self_outer,
          orient2D_self_right]; ring
      rw [← hc2, orient2D_combo q_star p_v p_u q_star hs2, orient2D_self_outer, mul_zero,
        add_zero] at hor_v
      have ha2_0 : a₂ = 0 := (mul_eq_zero.mp hor_v).resolve_right (by
        intro h; rw [orient2D_swap_bc] at h; exact hpu_pv_eq.2.2 (by linarith))
      have hz_q : z = q_star := by rw [← hc2, ha2_0, show b₂ = 1 by linarith]; simp
      subst hz_q; exact ⟨Or.inl rfl, Or.inr rfl⟩
    have hnew_vs_old : ∀ (x : EuclideanSpace ℝ (Fin 2)) (idx : Fin Q.length),
        x ∈ ({p_u, p_v} : Set _) → idx ≠ s_star →
        SegmentsNoncrossing q_star x (polyOfList Q idx) (polyOfList Q (finRotate Q.length idx))
          := by
      intro x idx hx hne_s
      rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
      have hzT : z ∈ T_star := (hseg_q_sub x hx).1 hz1
      have hzB : z ∈ (polyOfList Q).boundary ℝ := by
        simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]; exact ⟨idx,
          hz2⟩
      have hz_uv : z ∈ segment ℝ p_u p_v := hpu_pv_eq.2.1.symm ▸ hT₀_bd ⟨hT_sub_T₀ hzT, hzB⟩
      have hzx : z = x := by
        rcases hz1 with ⟨a₁, b₁, _, _, hs1, hc1⟩
        have hor0 : orient2D p_u p_v z = 0 := by
          rcases hz_uv with ⟨t₁, t₂, _, _, hts, htc⟩
          rw [← htc, orient2D_combo p_u p_v p_u p_v hts, orient2D_self_outer, orient2D_self_right]
          ring
        have horx : orient2D p_u p_v x = 0 := by
          rcases hx with rfl | rfl
          · exact orient2D_self_outer p_u p_v
          · exact orient2D_self_right p_u p_v
        rw [← hc1, orient2D_combo p_u p_v q_star x hs1, horx, mul_zero, add_zero] at hor0
        have ha1_0 : a₁ = 0 := (mul_eq_zero.mp hor0).resolve_right (by
          intro h; apply hpu_pv_eq.2.2
          have : orient2D q_star p_u p_v = orient2D p_u p_v q_star := by
            rw [orient2D_eq, orient2D_eq]; ring
          linarith)
        rw [← hc1, ha1_0, show b₁ = 1 by linarith]; simp
      subst hzx
      exact ⟨Or.inr rfl, ((segmentsNoncrossing_iff.mp
        (hQ_list.segmentsNoncrossing hne_s.symm)) ⟨hz_uv, hz2⟩).2⟩
    by_cases h10 : k₁.1 = 0
    · rw [show k₁ = ⟨0, by omega⟩ from Fin.ext h10, hQ'_e0.1, hQ'_e0.2]
      by_cases h2l : k₂.1 = Q.length
      · rw [show k₂ = ⟨Q.length, by omega⟩ from Fin.ext h2l, hQ'_elast.1, hQ'_elast.2]
        exact htri_nc
      · have h20 : 0 < k₂.1 := Nat.pos_of_ne_zero fun h ↦ hk12 (Fin.ext (by omega))
        obtain ⟨hne, ha, hb⟩ := hQ'_emid k₂ (by omega) (by omega); rw [ha, hb]
        exact hnew_vs_old p_v _ (Or.inr rfl) hne
    · by_cases h1l : k₁.1 = Q.length
      · rw [show k₁ = ⟨Q.length, by omega⟩ from Fin.ext h1l, hQ'_elast.1, hQ'_elast.2]
        by_cases h20 : k₂.1 = 0
        · rw [show k₂ = ⟨0, by omega⟩ from Fin.ext h20, hQ'_e0.1, hQ'_e0.2]; exact htri_nc.symm
        · obtain ⟨hne, ha, hb⟩ := hQ'_emid k₂ (by omega) (by omega); rw [ha, hb]
          exact (hnew_vs_old p_u _ (Or.inl rfl) hne).swap_left
      · obtain ⟨hne1, ha1, hb1⟩ := hQ'_emid k₁ (by omega) (by omega); rw [ha1, hb1]
        by_cases h20 : k₂.1 = 0
        · rw [show k₂ = ⟨0, by omega⟩ from Fin.ext h20, hQ'_e0.1, hQ'_e0.2]
          exact (hnew_vs_old p_v _ (Or.inr rfl) hne1).symm
        · by_cases h2l : k₂.1 = Q.length
          · rw [show k₂ = ⟨Q.length, by omega⟩ from Fin.ext h2l, hQ'_elast.1, hQ'_elast.2]
            exact (hnew_vs_old p_u _ (Or.inl rfl) hne1).swap_left.symm
          · obtain ⟨hne2, ha2, hb2⟩ := hQ'_emid k₂ (by omega) (by omega); rw [ha2, hb2]
            have hidx_ne : (⟨(k₁.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length,
                Nat.mod_lt _ (by omega)⟩ : Fin Q.length) ≠
                ⟨(k₂.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length,
                  Nat.mod_lt _ (by omega)⟩ := by
              intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
              have hm_lt : (s_star.1 + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
              have hs1 : ((k₁.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length +
                  (Q.length - (s_star.1 + 1) % Q.length)) % Q.length = k₁.1 - 1 := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k₁.1 - 1 + (s_star.1 + 1) % Q.length +
                    (Q.length - (s_star.1 + 1) % Q.length) = k₁.1 - 1 + Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hs2 : ((k₂.1 - 1 + (s_star.1 + 1) % Q.length) % Q.length +
                  (Q.length - (s_star.1 + 1) % Q.length)) % Q.length = k₂.1 - 1 := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k₂.1 - 1 + (s_star.1 + 1) % Q.length +
                    (Q.length - (s_star.1 + 1) % Q.length) = k₂.1 - 1 + Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hv] at hs1; exact hk12 (Fin.ext (by omega))
            exact hQ_list.segmentsNoncrossing hidx_ne
  refine ⟨Q', isSimplePolygonSeq_iff.mpr
      ⟨by omega, hQ'_nd, hQ'_mem, (isSimplePolygonList_iff.mp hQ'_simp).2.2, hQ'_open⟩,
    hQ'_len, fun x hx ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_rotate.mpr (List.mem_toFinset.mp (hI_sub hx)))), ?_⟩
  have hqs_notI : q_star ∉ interiorPoints S := fun h ↦ hqs_notQ (hI_sub h)
  simp only [Q', List.filter_cons, decide_eq_false hqs_notI, Bool.false_eq_true, ↓reduceIte]
  exact (filter_isRotated_of_isRotated _ ⟨(s_star.1 + 1) % Q.length, rfl⟩).symm

/-- Iterated Steinhaus completion: completes any simple polygon `Q` on a non-collinear point set
`S` containing `interiorPoints S` to a polygonalization `C` of `S` whose restriction to
`interiorPoints S` is a cyclic rotation of `Q`'s restriction. -/
theorem steinhaus_complete {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {Q : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : IsSimplePolygonSeq S Q) (hI_sub : interiorPoints S ⊆ Q.toFinset) :
    ∃ C : List (EuclideanSpace ℝ (Fin 2)),
      IsPolygonalizationSeq S C ∧
      (C.filter (fun x ↦ decide (x ∈ interiorPoints S))).IsRotated
        (Q.filter (fun x ↦ decide (x ∈ interiorPoints S))) := by
  classical
  have hrec : ∀ (k : ℕ) (Q₀ : List (EuclideanSpace ℝ (Fin 2))),
      S.card - Q₀.length = k → IsSimplePolygonSeq S Q₀ → interiorPoints S ⊆ Q₀.toFinset →
      ∃ C : List (EuclideanSpace ℝ (Fin 2)),
        IsPolygonalizationSeq S C ∧
        (C.filter (fun x ↦ decide (x ∈ interiorPoints S))).IsRotated
          (Q₀.filter (fun x ↦ decide (x ∈ interiorPoints S))) := by
    intro k; induction k with
    | zero =>
        intro Q₀ hdiff hQ₀ _
        have hle : Q₀.length ≤ S.card := by
          have hsub : Q₀.toFinset ⊆ S := fun x hx ↦
            (isSimplePolygonSeq_iff.mp hQ₀).2.2.1 x (List.mem_toFinset.mp hx)
          simpa [List.toFinset_card_of_nodup (isSimplePolygonSeq_iff.mp hQ₀).2.1] using
            Finset.card_le_card hsub
        exact ⟨Q₀, isPolygonalizationSeq_iff_isSimplePolygonSeq_and_length.mpr ⟨hQ₀, by omega⟩,
          List.IsRotated.refl _⟩
    | succ k ih =>
        intro Q₀ hdiff hQ₀ hI₀
        obtain ⟨Q₁, hQ₁, hlen₁, hI₁, hrot₁⟩ := steinhaus_step hnc hQ₀ hI₀ (by omega)
        obtain ⟨C, hC, hrotC⟩ := ih Q₁ (by omega) hQ₁ hI₁
        exact ⟨C, hC, hrotC.trans hrot₁⟩
  exact hrec (S.card - Q.length) Q rfl hQ hI_sub

end Papers.arxiv_2303_00147
