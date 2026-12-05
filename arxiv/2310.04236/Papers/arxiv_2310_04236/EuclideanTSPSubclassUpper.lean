module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2310_04236.EuclideanTSPLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean TSP Upper Bound for Proper Subclasses of `Av(231)` (Section 7.1)

Formalization of **Section 7.1, Theorem `p:mst-sep-subclasses-ind`**
(`euclideanTSP_le_of_avoids231_and_pattern`) of Berendsohn, Kozma, and Opler
(`arXiv:2310.04236v1`), under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 3. Section 7.1 Subclass Dichotomy Upper Bound (`p:mst-sep-subclasses-ind`) -/

private theorem permAvoidsPattern_of_orderEmbedding {n k : ℕ}
    (π : Equiv.Perm (Fin n)) (hπ : PermAvoidsPattern π pattern231) (ι : Fin k ↪o Fin n) :
    ∃ α : Equiv.Perm (Fin k), PermAvoidsPattern α pattern231 ∧
      (∀ i j : Fin k, α i < α j ↔ π (ι i) < π (ι j)) := by
  classical
  let rank : Fin k → Fin k := fun i ↦
    ⟨((Finset.univ : Finset (Fin k)).filter (fun j : Fin k ↦ π (ι j) < π (ι i))).card,
     (Finset.card_lt_card
       ⟨Finset.filter_subset (fun j : Fin k ↦ π (ι j) < π (ι i)) Finset.univ, fun hsub ↦
         lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2⟩).trans_eq
       (Finset.card_fin k)⟩
  have hrank_lt : ∀ i j : Fin k, rank i < rank j ↔ π (ι i) < π (ι j) := fun i j ↦ by
    simp only [rank, Fin.lt_def]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hle; push Not at hle
      refine not_lt_of_ge (Finset.card_le_card fun r hr ↦ ?_) hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact lt_of_lt_of_le hr hle
    · refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ lt_irrefl _
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))).2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact lt_trans hr hlt
  have hrank_inj : Function.Injective rank := fun i j hij ↦ by
    have hiff : ∀ r : Fin k, π (ι r) < π (ι i) ↔ π (ι r) < π (ι j) := fun r ↦ by
      rw [← hrank_lt, hij, hrank_lt]
    exact ι.injective (π.injective (le_antisymm
      (le_of_not_gt fun h ↦ lt_irrefl _ ((hiff j).mp h))
      (le_of_not_gt fun h ↦ lt_irrefl _ ((hiff i).mpr h))))
  let α : Equiv.Perm (Fin k) := Equiv.ofBijective rank
    ((Fintype.bijective_iff_injective_and_card rank).mpr ⟨hrank_inj, rfl⟩)
  refine ⟨α, ?_, hrank_lt⟩; rintro ⟨emb, hemb⟩; apply hπ
  refine ⟨emb.trans ι, fun a b ↦ ?_⟩
  have hrank_real : ∀ i j : Fin k,
      ((rank i : ℕ) : ℝ) < ((rank j : ℕ) : ℝ) ↔ ((π (ι i) : ℕ) : ℝ) < ((π (ι j) : ℕ) : ℝ) :=
    fun i j ↦ by exact_mod_cast hrank_lt i j
  simp only [RelEmbedding.coe_trans, Function.comp_apply] at hemb ⊢
  rw [← hrank_real]; exact hemb a b

private theorem exists_corners_tree_empty {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    ∃ S : Finset Point2, {mkPoint2 0 0, mkPoint2 w 0, mkPoint2 0 h, mkPoint2 w h} ⊆ S ∧
      ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T ≤ 2 * (w + h) := by
  let S₀ : Finset Point2 := {mkPoint2 0 0}
  have hT₀ : (⊥ : SimpleGraph ↥S₀).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk fun x y ↦ ?_, by simp [S₀]⟩
    rw [Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)]
  rcases exists_tree_insert_edge hT₀ ⟨mkPoint2 0 0, Finset.mem_singleton_self _⟩
    (mkPoint2 w 0) with ⟨T₁, hT₁, hw₁⟩
  rcases exists_tree_insert_two_edges hT₁ ⟨mkPoint2 w 0, Finset.mem_insert_self _ _⟩
    (mkPoint2 w h) ⟨mkPoint2 0 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    (mkPoint2 0 h) with ⟨T₃, hT₃, hw₂₃⟩
  refine ⟨insert (mkPoint2 0 h) (insert (mkPoint2 w h) (insert (mkPoint2 w 0) S₀)),
    fun x hx ↦ ?_, T₃, hT₃, ?_⟩
  · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have hd1 := dist_mkPoint2_y_eq (y := 0) hw; have hd2 := dist_mkPoint2_x_eq (x := w) hh
    have hd3 := dist_mkPoint2_x_eq (x := 0) hh
    have hw0_eq : euclideanGraphWeight S₀ (⊥ : SimpleGraph ↥S₀) = 0 := by
      simp only [euclideanGraphWeight_def]; convert Finset.sum_empty
      ext e; simp [SimpleGraph.mem_edgeFinset]
    dsimp only at hw₁ hw₂₃; linarith

private theorem exists_corners_tree_merge_ab {w' h wA hA wB hB : ℝ}
    (hwA : 0 ≤ wA ∧ wA ≤ w') (hhA : 0 ≤ hA ∧ hA ≤ h) (hwB : wB = w' - wA) (hhB : hB = h - hA)
    {Q A B : Finset Point2} {q₀ : Point2} (hq₀_x : xCoord q₀ = 0) (hq₀_y : yCoord q₀ = hA)
    (hQ_part : ∀ x ∈ Q, x = q₀ ∨ x ∈ A ∨ x ∈ B)
    {SA SB0 : Finset Point2}
    (hSA : A ∪ {mkPoint2 0 0, mkPoint2 wA 0, mkPoint2 0 hA, mkPoint2 wA hA} ⊆ SA)
    (hSB0 : B.image (affinePt 1 (-wA) (-hA)) ∪
      {mkPoint2 0 0, mkPoint2 wB 0, mkPoint2 0 hB, mkPoint2 wB hB} ⊆ SB0)
    {TA : SimpleGraph ↥SA} (hTA : TA.IsTree) {TB0 : SimpleGraph ↥SB0} (hTB0 : TB0.IsTree)
    {bound : ℝ}
    (hw_le : euclideanGraphWeight SA TA + euclideanGraphWeight SB0 TB0 + (wA + hA) ≤ bound ∨
            euclideanGraphWeight SA TA + euclideanGraphWeight SB0 TB0 + (wB + hB) ≤ bound) :
    ∃ SQ : Finset Point2,
      Q ∪ {mkPoint2 0 0, mkPoint2 w' 0, mkPoint2 0 h, mkPoint2 w' h} ⊆ SQ ∧
      ∃ TQ : SimpleGraph ↥SQ, TQ.IsTree ∧ euclideanGraphWeight SQ TQ ≤ bound := by
  let SB := SB0.image (affinePt 1 wA hA)
  have htr : ∀ u v : ℝ, affinePt 1 wA hA (mkPoint2 u v) = mkPoint2 (wA + u) (hA + v) :=
    fun u v ↦ by apply point2_ext <;> simp
  have hSB : B ∪ {mkPoint2 wA hA, mkPoint2 w' hA, mkPoint2 wA h, mkPoint2 w' h} ⊆ SB := by
    intro x hx; rcases Finset.mem_union.mp hx with hxB | hxc
    · have heq : affinePt 1 wA hA (affinePt 1 (-wA) (-hA) x) = x := by apply point2_ext <;> simp
      exact heq ▸ Finset.mem_image_of_mem _
        (hSB0 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxB)))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      rcases hxc with rfl | rfl | rfl | rfl
      · exact (by simpa using htr 0 0 : affinePt 1 wA hA (mkPoint2 0 0) = mkPoint2 wA hA) ▸
          Finset.mem_image_of_mem _ (hSB0 (by simp))
      · exact (by simpa [hwB] using htr wB 0 : affinePt 1 wA hA (mkPoint2 wB 0) = mkPoint2 w' hA) ▸
          Finset.mem_image_of_mem _ (hSB0 (by simp))
      · exact (by simpa [hhB] using htr 0 hB : affinePt 1 wA hA (mkPoint2 0 hB) = mkPoint2 wA h) ▸
          Finset.mem_image_of_mem _ (hSB0 (by simp))
      · exact (by simpa [hwB, hhB] using htr wB hB :
          affinePt 1 wA hA (mkPoint2 wB hB) = mkPoint2 w' h) ▸
          Finset.mem_image_of_mem _ (hSB0 (by simp))
  rcases exists_tree_image_affine hTB0 zero_lt_one wA hA with ⟨TB, hTB, hwB_shift⟩
  rcases exists_tree_union_of_inter_nonempty ⟨mkPoint2 wA hA,
    Finset.mem_inter.mpr ⟨hSA (by simp), hSB (by simp)⟩⟩ hTA hTB with ⟨TAB, hTAB, hwAB⟩
  let SQ := insert (mkPoint2 0 h) (insert (mkPoint2 w' 0) (SA ∪ SB))
  have hSQ : Q ∪ {mkPoint2 0 0, mkPoint2 w' 0, mkPoint2 0 h, mkPoint2 w' h} ⊆ SQ := by
    intro x hx; rcases Finset.mem_union.mp hx with hxQ | hxc
    · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      rcases hQ_part x hxQ with hxq0 | hxA | hxB
      · rw [hxq0, (point2_ext hq₀_x hq₀_y : q₀ = mkPoint2 0 hA)]
        exact Finset.mem_union_left _ (hSA (by simp))
      · exact Finset.mem_union_left _ (hSA (Finset.mem_union_left _ hxA))
      · exact Finset.mem_union_right _ (hSB (Finset.mem_union_left _ hxB))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      rcases hxc with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (hSA (by simp))))
      · simp [SQ]
      · simp [SQ]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (hSB (by simp))))
  rcases hw_le with hw1 | hw2
  · rcases exists_tree_insert_two_edges hTAB
      ⟨mkPoint2 w' hA, Finset.mem_union_right _ (hSB (by simp))⟩ (mkPoint2 w' 0)
      ⟨mkPoint2 wA h, Finset.mem_union_right _ (hSB (by simp))⟩ (mkPoint2 0 h) with ⟨T2, hT2, hw12⟩
    have hd1 := dist_comm (mkPoint2 w' hA) (mkPoint2 w' 0) ▸ dist_mkPoint2_x_eq (x := w') hhA.1
    have hd2 := dist_comm (mkPoint2 wA h) (mkPoint2 0 h) ▸ dist_mkPoint2_y_eq (y := h) hwA.1
    dsimp only at hw12; exact ⟨SQ, hSQ, T2, hT2, by linarith⟩
  · rcases exists_tree_insert_two_edges hTAB
      ⟨mkPoint2 wA 0, Finset.mem_union_left _ (hSA (by simp))⟩ (mkPoint2 w' 0)
      ⟨mkPoint2 0 hA, Finset.mem_union_left _ (hSA (by simp))⟩ (mkPoint2 0 h) with ⟨T2, hT2, hw12⟩
    have hd1 := dist_mkPoint2_y_eq (y := 0) hwA.2; have hd2 := dist_mkPoint2_x_eq (x := 0) hhA.2
    dsimp only at hw12; exact ⟨SQ, hSQ, T2, hT2, by linarith⟩

private theorem exists_corners_tree_shift_left {w w' h x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hw' : w' = w - x₀) {P SQ : Finset Point2}
    (hSQ_sub : P.image (affinePt 1 (-x₀) 0) ∪
      {mkPoint2 0 0, mkPoint2 w' 0, mkPoint2 0 h, mkPoint2 w' h} ⊆ SQ)
    {TQ : SimpleGraph ↥SQ} (hTQ : TQ.IsTree) :
    ∃ S : Finset Point2, P ∪ {mkPoint2 0 0, mkPoint2 w 0, mkPoint2 0 h, mkPoint2 w h} ⊆ S ∧
      ∃ T : SimpleGraph ↥S, T.IsTree ∧
        euclideanGraphWeight S T ≤ euclideanGraphWeight SQ TQ + 2 * x₀ := by
  rcases exists_tree_image_affine hTQ zero_lt_one x₀ 0 with ⟨TS, hTS, hwS_shift⟩
  let S_shift := SQ.image (affinePt 1 x₀ 0)
  have htr : ∀ u v : ℝ, affinePt 1 x₀ 0 (mkPoint2 u v) = mkPoint2 (x₀ + u) v :=
    fun u v ↦ by apply point2_ext <;> simp
  have hx00 : mkPoint2 x₀ 0 ∈ S_shift :=
    (by simpa using htr 0 0 : affinePt 1 x₀ 0 (mkPoint2 0 0) = mkPoint2 x₀ 0) ▸
      Finset.mem_image_of_mem _ (hSQ_sub (by simp))
  have hx0h : mkPoint2 x₀ h ∈ S_shift :=
    (by simpa using htr 0 h : affinePt 1 x₀ 0 (mkPoint2 0 h) = mkPoint2 x₀ h) ▸
      Finset.mem_image_of_mem _ (hSQ_sub (by simp))
  rcases exists_tree_insert_two_edges hTS ⟨mkPoint2 x₀ 0, hx00⟩ (mkPoint2 0 0)
    ⟨mkPoint2 x₀ h, hx0h⟩ (mkPoint2 0 h) with ⟨Tf2, hTf2, hwf12⟩
  refine ⟨insert (mkPoint2 0 h) (insert (mkPoint2 0 0) S_shift), ?_, Tf2, hTf2, ?_⟩
  · intro x hx; rcases Finset.mem_union.mp hx with hxP | hxc
    · have heq : affinePt 1 x₀ 0 (affinePt 1 (-x₀) 0 x) = x := by apply point2_ext <;> simp
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸
        Finset.mem_image_of_mem _ (hSQ_sub (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hxP)))))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      rcases hxc with rfl | rfl | rfl | rfl
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((by simpa [hw'] using htr w' 0 :
          affinePt 1 x₀ 0 (mkPoint2 w' 0) = mkPoint2 w 0) ▸
          Finset.mem_image_of_mem _ (hSQ_sub (by simp))))
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((by simpa [hw'] using htr w' h :
          affinePt 1 x₀ 0 (mkPoint2 w' h) = mkPoint2 w h) ▸
          Finset.mem_image_of_mem _ (hSQ_sub (by simp))))
  · have hd1 := dist_comm (mkPoint2 x₀ 0) (mkPoint2 0 0) ▸ dist_mkPoint2_y_eq (y := 0) hx₀
    have hd2 := dist_comm (mkPoint2 x₀ h) (mkPoint2 0 h) ▸ dist_mkPoint2_y_eq (y := h) hx₀
    dsimp only at hwf12; linarith

private theorem exists_corners_tree_of_avoids231_and_pattern :
    ∀ (N : ℕ) {k : ℕ}, 1 ≤ k → ∀ (π : Equiv.Perm (Fin k)), PermAvoidsPattern π pattern231 →
      ∀ {w h : ℝ}, 0 ≤ w → 0 ≤ h →
      ∀ {P : Finset Point2}, P.card + k ≤ N → InGeneralPosition P →
      (∀ p ∈ P, xCoord p ∈ Set.Icc 0 w ∧ yCoord p ∈ Set.Icc 0 h) →
      PointSetAvoidsPattern P pattern231 → PointSetAvoidsPattern P π →
      ∃ S : Finset Point2,
        P ∪ {mkPoint2 0 0, mkPoint2 w 0, mkPoint2 0 h, mkPoint2 w h} ⊆ S ∧
        ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T ≤ 3 * (k : ℝ) * (w + h)
  | 0, _, _, _, _, _, _, _, _, _, hN, _, _, _, _ => by omega
  | N + 1, k, hk, π, hπ, w, h, hw, hh, P, hN, hP, hPwh, hav231, havπ => by
    classical
    by_cases hbase : k = 1 ∨ P = ∅
    · have hP_empty : P = ∅ := by
        rcases hbase with rfl | rfl
        · refine Finset.eq_empty_of_forall_notMem fun p hp ↦ havπ
            ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd hij (by omega), fun i j ↦ ?_⟩
          fin_cases i; fin_cases j; simp
        · rfl
      subst hP_empty; rcases exists_corners_tree_empty hw hh with ⟨S, hS, T, hT, hwT⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact ⟨S, by simpa using hS, T, hT, by nlinarith⟩
    · push Not at hbase; rcases hbase with ⟨hk_ne1, hPne⟩; have hk2 : 2 ≤ k := by omega
      obtain ⟨p₀, hp₀P, hp₀_min⟩ := Finset.exists_mem_eq_inf' hPne xCoord
      have hx₀_le_all : ∀ p ∈ P, xCoord p₀ ≤ xCoord p :=
        fun p hp ↦ hp₀_min ▸ Finset.inf'_le xCoord hp
      let x₀ : ℝ := xCoord p₀; have hx₀_bounds : 0 ≤ x₀ ∧ x₀ ≤ w := (hPwh p₀ hp₀P).1
      let w' : ℝ := w - x₀; have hw' : 0 ≤ w' := sub_nonneg.mpr hx₀_bounds.2
      let Q : Finset Point2 := P.image (affinePt 1 (-x₀) 0)
      have hQ_card : Q.card = P.card :=
        Finset.card_image_of_injective P (affinePt_injective one_ne_zero _ _)
      have hQ_gp : InGeneralPosition Q := inGeneralPosition_affinePt one_ne_zero (-x₀) 0 hP
      have hQ_box : ∀ q ∈ Q, xCoord q ∈ Set.Icc 0 w' ∧ yCoord q ∈ Set.Icc 0 h := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hb := hPwh p hp; have hle := hx₀_le_all p hp
        simp only [xCoord_affinePt, yCoord_affinePt, one_mul, zero_add, Set.mem_Icc] at hb ⊢
        exact ⟨⟨by linarith, by linarith⟩, hb.2⟩
      have hQ_av231 := pointSetAvoidsPattern_affinePt zero_lt_one (-x₀) 0 hav231
      have hQ_avπ := pointSetAvoidsPattern_affinePt zero_lt_one (-x₀) 0 havπ
      let q₀ : Point2 := affinePt 1 (-x₀) 0 p₀
      have hq₀Q : q₀ ∈ Q := Finset.mem_image_of_mem _ hp₀P
      have hq₀_x : xCoord q₀ = 0 := by simp [q₀, x₀]
      let hA : ℝ := yCoord q₀; have hhA_bounds : 0 ≤ hA ∧ hA ≤ h := (hQ_box q₀ hq₀Q).2
      let hB : ℝ := h - hA; have hhB : 0 ≤ hB := sub_nonneg.mpr hhA_bounds.2
      have hq₀_lt_x : ∀ q ∈ Q.erase q₀, 0 < xCoord q := fun q hq ↦ by
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hq) with ⟨p, hp, rfl⟩
        have hxne := (hP p hp p₀ hp₀P fun h ↦ Finset.ne_of_mem_erase hq (by simp [q₀, h])).1
        have hle := hx₀_le_all p hp; simp only [xCoord_affinePt, one_mul]
        exact lt_of_le_of_ne (by linarith) fun h ↦ hxne (by dsimp [x₀] at h; linarith)
      let A : Finset Point2 := (Q.erase q₀).filter fun q ↦ yCoord q < hA
      let B : Finset Point2 := (Q.erase q₀).filter fun q ↦ hA < yCoord q
      have hAB_part : Q.erase q₀ = A ∪ B := by
        ext q; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hq ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        rcases lt_or_gt_of_ne (hQ_gp q (Finset.mem_of_mem_erase hq) q₀ hq₀Q
          (Finset.ne_of_mem_erase hq)).2 with hlt | hgt
        · exact Or.inl ⟨hq, hlt⟩
        · exact Or.inr ⟨hq, hgt⟩
      have hAB_x_sep : ∀ a ∈ A, ∀ b ∈ B, xCoord a < xCoord b := fun a ha b hb ↦ by
        by_contra hle; push Not at hle
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        have hxne := (hQ_gp a (Finset.mem_of_mem_erase ha'.1) b (Finset.mem_of_mem_erase hb'.1)
          (fun h ↦ by subst h; linarith [ha'.2, hb'.2])).1
        have hxb_lt_xa : xCoord b < xCoord a := lt_of_le_of_ne hle hxne.symm
        apply hQ_av231; let f : Fin 3 → Point2 := fun i ↦ match i with | 0 => q₀ | 1 => b | 2 => a
        refine ⟨f, fun i ↦ by fin_cases i <;> [exact hq₀Q; exact Finset.mem_of_mem_erase hb'.1;
          exact Finset.mem_of_mem_erase ha'.1], ?_, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
          · change xCoord q₀ < xCoord b; linarith [hq₀_x, hq₀_lt_x b hb'.1]
          · change xCoord q₀ < xCoord a; linarith [hq₀_x, hq₀_lt_x a ha'.1]
        · intro i j; fin_cases i <;> fin_cases j <;>
            simp only [f, pattern231_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            constructor <;> intro h <;>
            first | exact absurd h (lt_irrefl _) | exact absurd h (by decide) | decide |
              exact hb'.2 | exact ha'.2 | exact lt_trans ha'.2 hb'.2 | linarith [ha'.2, hb'.2]
      let wA : ℝ := (insert q₀ A).sup' (Finset.insert_nonempty q₀ A) xCoord
      have hwA_bounds : 0 ≤ wA ∧ wA ≤ w' := by
        refine ⟨by linarith [hq₀_x, Finset.le_sup' xCoord (Finset.mem_insert_self q₀ A)],
          Finset.sup'_le _ _ fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqA
        · linarith [hq₀_x]
        · exact (hQ_box q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqA).1)).1.2
      let wB : ℝ := w' - wA; have hwB : 0 ≤ wB := sub_nonneg.mpr hwA_bounds.2
      have hA_box : ∀ a ∈ A, xCoord a ∈ Set.Icc 0 wA ∧ yCoord a ∈ Set.Icc 0 hA := fun a ha ↦ by
        have ha_mem := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1
        exact ⟨⟨(hQ_box a ha_mem).1.1, Finset.le_sup' xCoord (Finset.mem_insert_of_mem ha)⟩,
          ⟨(hQ_box a ha_mem).2.1, le_of_lt (Finset.mem_filter.mp ha).2⟩⟩
      have hB_box : ∀ b ∈ B, xCoord b ∈ Set.Icc wA w' ∧ yCoord b ∈ Set.Icc hA h := fun b hb ↦ by
        have hb_mem := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
        have hwA_le_b : wA ≤ xCoord b := Finset.sup'_le _ _ fun q hq ↦ by
          rcases Finset.mem_insert.mp hq with rfl | hqA
          · linarith [hq₀_x, hq₀_lt_x b (Finset.mem_filter.mp hb).1]
          · exact le_of_lt (hAB_x_sep q hqA b hb)
        exact ⟨⟨hwA_le_b, (hQ_box b hb_mem).1.2⟩,
          ⟨le_of_lt (Finset.mem_filter.mp hb).2, (hQ_box b hb_mem).2.2⟩⟩
      let seqπ : Fin ((k - 1) + 1) → ℝ := fun i ↦ (π ⟨i.val, by omega⟩ : ℝ)
      have hseqπ_av : SeqAvoidsPattern seqπ pattern231 := fun ⟨emb, hemb⟩ ↦ hπ
        ⟨OrderEmbedding.ofStrictMono (fun a ↦ ⟨(emb a).val, by omega⟩)
          (fun _ _ h ↦ emb.strictMono h), fun a b ↦ hemb a b⟩
      rcases exists_decomp_of_avoids_231 hseqπ_av with ⟨m₁, m₂, hm12, hleft_le, hright_ge, _, _⟩
      let emb₁ : Fin m₁ ↪o Fin k := OrderEmbedding.ofStrictMono
        (fun r : Fin m₁ ↦ ⟨1 + r.val, by omega⟩) (fun _ _ h ↦ by simp at h ⊢; omega)
      let emb₂ : Fin m₂ ↪o Fin k := OrderEmbedding.ofStrictMono
        (fun s : Fin m₂ ↦ ⟨1 + m₁ + s.val, by omega⟩) (fun _ _ h ↦ by simp at h ⊢; omega)
      rcases permAvoidsPattern_of_orderEmbedding π hπ emb₁ with ⟨α, hα231, hα_ord⟩
      rcases permAvoidsPattern_of_orderEmbedding π hπ emb₂ with ⟨β, hβ231, hβ_ord⟩
      have hav_or : PointSetAvoidsPattern A α ∨ PointSetAvoidsPattern B β := by
        by_contra hboth; push Not at hboth; rcases hboth with ⟨hA_not, hB_not⟩
        rw [PointSetAvoidsPattern_def, not_not] at hA_not hB_not
        rcases hA_not with ⟨fA, hfAP, hfAx, hfAy⟩; rcases hB_not with ⟨fB, hfBP, hfBx, hfBy⟩
        apply hQ_avπ; let f : Fin k → Point2 := fun i ↦ if hi0 : i.val = 0 then q₀
          else if hi1 : i.val < 1 + m₁ then fA ⟨i.val - 1, by omega⟩
          else fB ⟨i.val - (1 + m₁), by omega⟩
        refine ⟨f, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
        · dsimp only [f]; split_ifs
          · exact hq₀Q
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hfAP _)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hfBP _)).1
        · have hij_val : i.val < j.val := Fin.lt_def.mp hij
          dsimp only [f]; split_ifs with hi0 hi1 hj0 hj1 hj1'
          · omega
          · rw [hq₀_x]; exact hq₀_lt_x _ (Finset.mem_filter.mp (hfAP _)).1
          · rw [hq₀_x]; exact hq₀_lt_x _ (Finset.mem_filter.mp (hfBP _)).1
          · omega
          · exact hfAx _ _ (by simp only [Fin.lt_def]; omega)
          · exact hAB_x_sep _ (hfAP _) _ (hfBP _)
          · omega
          · omega
          · exact hfBx _ _ (by simp only [Fin.lt_def]; omega)
        · have hfAP_y := fun r ↦ (Finset.mem_filter.mp (hfAP r)).2
          have hfBP_y := fun s ↦ (Finset.mem_filter.mp (hfBP s)).2
          have hπ_lt : ∀ r : Fin m₁, π (emb₁ r) < π ⟨0, by omega⟩ := fun r ↦ by
            have hle := hleft_le r; dsimp [seqπ] at hle; norm_cast at hle
            refine lt_of_le_of_ne hle (π.injective.ne fun h ↦ ?_)
            have hv : 1 + r.val = 0 := congrArg Fin.val h; omega
          have hπ_gt : ∀ s : Fin m₂, π ⟨0, by omega⟩ < π (emb₂ s) := fun s ↦ by
            have hge := hright_ge s; dsimp [seqπ] at hge; norm_cast at hge
            refine lt_of_le_of_ne hge (π.injective.ne fun h ↦ ?_).symm
            have hv : 1 + m₁ + s.val = 0 := congrArg Fin.val h; omega
          have hcls : ∀ idx : Fin k, (idx = ⟨0, by omega⟩ ∧ f idx = q₀) ∨
              (∃ r : Fin m₁, idx = emb₁ r ∧ f idx = fA r) ∨
              (∃ s : Fin m₂, idx = emb₂ s ∧ f idx = fB s) := fun idx ↦ by
            by_cases h0 : idx.val = 0
            · exact Or.inl ⟨Fin.ext h0, by simp [f, h0]⟩
            · by_cases h1 : idx.val < 1 + m₁
              · exact Or.inr (Or.inl ⟨⟨idx.val - 1, by omega⟩,
                  Fin.ext (by change idx.val = 1 + (idx.val - 1); omega), by simp [f, h0, h1]⟩)
              · exact Or.inr (Or.inr ⟨⟨idx.val - (1 + m₁), by omega⟩,
                  Fin.ext (by change idx.val = 1 + m₁ + (idx.val - (1 + m₁)); omega),
                  by simp [f, h0, h1]⟩)
          rcases hcls i with ⟨rfl, hfi⟩ | ⟨r, rfl, hfi⟩ | ⟨s, rfl, hfi⟩ <;>
            rcases hcls j with ⟨hj_eq, hfj⟩ | ⟨r', rfl, hfj⟩ | ⟨s', rfl, hfj⟩ <;> rw [hfi, hfj]
          · subst hj_eq; simp
          · exact iff_of_false (not_lt_of_gt (hfAP_y r')) (not_lt_of_gt (hπ_lt r'))
          · exact iff_of_true (hfBP_y s') (hπ_gt s')
          · subst hj_eq; exact iff_of_true (hfAP_y r) (hπ_lt r)
          · rw [hfAy, hα_ord]
          · exact iff_of_true (lt_trans (hfAP_y r) (hfBP_y s')) (lt_trans (hπ_lt r) (hπ_gt s'))
          · subst hj_eq; exact iff_of_false (not_lt_of_gt (hfBP_y s)) (not_lt_of_gt (hπ_gt s))
          · exact iff_of_false (not_lt_of_gt (lt_trans (hfAP_y r') (hfBP_y s)))
              (not_lt_of_gt (lt_trans (hπ_lt r') (hπ_gt s)))
          · rw [hfBy, hβ_ord]
      have hA_sub : A ⊆ Q := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hB_sub : B ⊆ Q := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hA_card : A.card < Q.card := Finset.card_lt_card
        ⟨hA_sub, fun hsub ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp (hsub hq₀Q)).1 rfl⟩
      have hB_card : B.card < Q.card := Finset.card_lt_card
        ⟨hB_sub, fun hsub ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp (hsub hq₀Q)).1 rfl⟩
      let B0 : Finset Point2 := B.image (affinePt 1 (-wA) (-hA))
      have hB0_card : B0.card = B.card :=
        Finset.card_image_of_injective B (affinePt_injective one_ne_zero _ _)
      have hB0_box : ∀ b ∈ B0, xCoord b ∈ Set.Icc 0 wB ∧ yCoord b ∈ Set.Icc 0 hB := fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩; have hb'b := hB_box b' hb'
        simp only [xCoord_affinePt, yCoord_affinePt, one_mul, Set.mem_Icc] at hb'b ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hgpB0 := inGeneralPosition_affinePt one_ne_zero (-wA) (-hA) (hQ_gp.subset hB_sub)
      have hav231B0 :=
        pointSetAvoidsPattern_affinePt zero_lt_one (-wA) (-hA) fun h ↦ hQ_av231 (h.mono hB_sub)
      have hQ_part : ∀ x ∈ Q, x = q₀ ∨ x ∈ A ∨ x ∈ B := fun x hx ↦
        if hxq0 : x = q₀ then Or.inl hxq0
        else Or.inr (Finset.mem_union.mp (hAB_part ▸ Finset.mem_erase.mpr ⟨hxq0, hx⟩))
      have hQ_tree : ∃ SQ : Finset Point2,
          Q ∪ {mkPoint2 0 0, mkPoint2 w' 0, mkPoint2 0 h, mkPoint2 w' h} ⊆ SQ ∧
          ∃ TQ : SimpleGraph ↥SQ, TQ.IsTree ∧
            euclideanGraphWeight SQ TQ ≤ 3 * (k : ℝ) * (w' + h) := by
        rcases hav_or with havA | havB
        · have hm₁_pos : 1 ≤ m₁ := by
            by_contra h0; have hm₁0 : m₁ = 0 := by omega
            subst hm₁0
            exact havA ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
          rcases exists_corners_tree_of_avoids231_and_pattern N hm₁_pos α hα231
            hwA_bounds.1 hhA_bounds.1 (by omega) (hQ_gp.subset hA_sub) hA_box
            (fun h ↦ hQ_av231 (h.mono hA_sub)) havA with ⟨SA, hSA, TA, hTA, hwA_le⟩
          rcases exists_corners_tree_of_avoids231_and_pattern N hk π hπ hwB hhB
            (by rw [hB0_card]; omega) hgpB0 hB0_box hav231B0
            (pointSetAvoidsPattern_affinePt zero_lt_one (-wA) (-hA) fun h ↦ hQ_avπ (h.mono hB_sub))
            with ⟨SB0, hSB0, TB0, hTB0, hwB_le⟩
          have hm₁_le : (m₁ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ k)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hb1 := mul_le_mul_of_nonneg_right (by linarith : 3 * ((m₁ : ℝ) + 1) ≤ 3 * (k : ℝ))
            (by linarith : 0 ≤ wA + hA)
          have hb2 := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) * 1 ≤ 3 * (k : ℝ))
            (by linarith : 0 ≤ wB + hB)
          exact exists_corners_tree_merge_ab hwA_bounds hhA_bounds rfl rfl hq₀_x rfl hQ_part
            hSA hSB0 hTA hTB0 (Or.inl (by linarith))
        · have hm₂_pos : 1 ≤ m₂ := by
            by_contra h0; have hm₂0 : m₂ = 0 := by omega
            subst hm₂0
            exact havB ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
          rcases exists_corners_tree_of_avoids231_and_pattern N hk π hπ
            hwA_bounds.1 hhA_bounds.1 (by omega) (hQ_gp.subset hA_sub) hA_box
            (fun h ↦ hQ_av231 (h.mono hA_sub)) (fun h ↦ hQ_avπ (h.mono hA_sub)) with
            ⟨SA, hSA, TA, hTA, hwA_le⟩
          rcases exists_corners_tree_of_avoids231_and_pattern N hm₂_pos β hβ231 hwB hhB
            (by rw [hB0_card]; omega) hgpB0 hB0_box hav231B0
            (pointSetAvoidsPattern_affinePt zero_lt_one (-wA) (-hA) havB) with
            ⟨SB0, hSB0, TB0, hTB0, hwB_le⟩
          have hm₂_le : (m₂ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m₂ + 1 ≤ k)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hb1 := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) * 1 ≤ 3 * (k : ℝ))
            (by linarith : 0 ≤ wA + hA)
          have hb2 := mul_le_mul_of_nonneg_right (by linarith : 3 * ((m₂ : ℝ) + 1) ≤ 3 * (k : ℝ))
            (by linarith : 0 ≤ wB + hB)
          exact exists_corners_tree_merge_ab hwA_bounds hhA_bounds rfl rfl hq₀_x rfl hQ_part
            hSA hSB0 hTA hTB0 (Or.inr (by linarith))
      rcases hQ_tree with ⟨SQ, hSQ_sub, TQ, hTQ, hwQ_le⟩
      rcases exists_corners_tree_shift_left hx₀_bounds.1 rfl hSQ_sub hTQ with
        ⟨S, hS_sub, T, hT, hw_shift⟩
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h2w := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 3 * (k : ℝ)) hx₀_bounds.1
      exact ⟨S, hS_sub, T, hT, by linarith⟩

/-- **Section 7.1, Theorem `p:mst-sep-subclasses-ind`**: if `π` is a `231`-avoiding permutation of
size `k ≥ 1`, then every point set `P ⊆ [0, 1]^2` in general position avoiding both `231` and `π`
satisfies `TSP(P) ≤ 12 * k`. -/
theorem euclideanTSP_le_of_avoids231_and_pattern {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) (hπ : PermAvoidsPattern π pattern231)
    {P : Finset Point2} (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (hav231 : PointSetAvoidsPattern P pattern231)
    (havπ : PointSetAvoidsPattern P π) :
    euclideanTSP P ≤ 12 * (k : ℝ) := by
  rcases exists_corners_tree_of_avoids231_and_pattern (P.card + k) hk π hπ
    zero_le_one zero_le_one le_rfl hP hP01 hav231 havπ with ⟨S, hS_sub, T, hT, hw_le⟩
  exact (euclideanTSP_le_two_mul_tree_superset (Finset.subset_union_left.trans hS_sub) hT).trans
    (by linarith)

end Papers.arxiv_2310_04236
