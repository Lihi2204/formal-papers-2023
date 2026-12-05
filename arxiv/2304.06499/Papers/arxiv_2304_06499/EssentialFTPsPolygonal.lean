module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2304_06499.EssentialFTPsWitnesses

import Mathlib.Topology.Connected.Basic

/-!
# Polygonal Theorem 3 Witnesses (`arXiv:2304.06499v1`)

Polygonal Theorem 3 witnesses for Definition 6 (`def:EssentialFTP`) and Theorem 3
(`thrm:TangentCountToObstacle`) of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`), proved
under standard Lean axioms:

* **Two disjoint rectangles witness (`twoRect_*`)**: discrete `2 × 9` safe-squares DTM
  (`twoRectDTM`) and continuous DTM (`twoRectContDTM`) realizing `(O₁ ∪ O₂)ᶜ`, exact FTP
  classification, essential FTP pair `((100, 40), (150, 10))`, globally ALO two-segment Cessna
  172S glide (`twoRectBypassTrajectory`), full Theorem 3 verification, and necessity of
  `ftpExtension` in `ftpBarrier` (`twoRect_unextended_segments_not_clopen`).
* **Connected non-convex C-shaped polygon witness (`cShape_*`)**: connected C-shaped obstacle
  (`cShape_isConnected`), discrete `4 × 6` safe-squares DTM (`cShapeDTM`) and continuous DTM
  (`cShapeContDTM`), exact FTP classification, essential FTP pair `((150, 10), (150, -10))`,
  globally ALO two-segment glide (`cShapeBypassTrajectory`), and full Theorem 3 verification.
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### 1. Two Disjoint Rectangles Witness (`twoRectDTM`) -/

/-- Starting horizontal point `P_A = (0, 0)` for the two-rectangle witness. -/
noncomputable def twoRectPA : EuclideanSpace ℝ (Fin 2) := witnessPt 0 0

/-- Definitional unfolding of `twoRectPA`. -/
theorem twoRectPA_def : twoRectPA = witnessPt 0 0 := by rfl

/-- Target horizontal point `P_B = (170, 25)` for the two-rectangle witness. -/
noncomputable def twoRectPB : EuclideanSpace ℝ (Fin 2) := witnessPt 170 25

/-- Definitional unfolding of `twoRectPB`. -/
theorem twoRectPB_def : twoRectPB = witnessPt 170 25 := by rfl

/-- Union obstacle `O₁ ∪ O₂` with `O₁ = (100, 150) × (10, 40)` and
`O₂ = (100, 150) × (-40, -10)`. -/
def twoRectObst : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ 10 < Q 1 ∧ Q 1 < 40} ∪
  {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ -40 < Q 1 ∧ Q 1 < -10}

/-- Definitional unfolding of `twoRectObst`. -/
theorem twoRectObst_def :
    twoRectObst =
      ({Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 150 ∧ 10 < Q 1 ∧ Q 1 < 40} ∪
       {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ -40 < Q 1 ∧ Q 1 < -10}) := by rfl

/-- Free space `(O₁ ∪ O₂)ᶜ` of the two-rectangle scenario. -/
def twoRectFree : Set (EuclideanSpace ℝ (Fin 2)) := twoRectObstᶜ

/-- Definitional unfolding of `twoRectFree`. -/
theorem twoRectFree_def : twoRectFree = twoRectObstᶜ := by rfl

/-- `1`-column `2 × 9` `DiscreteDTM` realizing `twoRectFree` via safe squares. -/
noncomputable def twoRectDTM : DiscreteDTM where
  M := 2
  N := 9
  hM := by omega
  hN := by omega
  origin := witnessPt 100 (-40)
  ΔX := 50
  ΔY := 10
  hΔX := by norm_num
  hΔY := by norm_num
  dtm _ n := if n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 6 ∨ n.1 = 7 then 3000 else -10000

/-- Continuous-space DTM realizing `twoRectObst` above a valley floor `-10000 - 10 * ‖P‖`. -/
noncomputable def twoRectContDTM (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (P ∈ twoRectObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖)

/-- Definitional unfolding of `twoRectContDTM`. -/
theorem twoRectContDTM_def (P : EuclideanSpace ℝ (Fin 2)) :
    twoRectContDTM P =
      @ite _ (P ∈ twoRectObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖) := by rfl

private lemma twoRect_discreteLO_sign {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300)
    (m : Fin twoRectDTM.M) (n : Fin twoRectDTM.N) :
    (n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 6 ∨ n.1 = 7 →
      twoRectDTM.discreteLO cessna172Params 0 P (-2000 + d) m n < 0) ∧
    (¬ (n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 6 ∨ n.1 = 7) →
      0 ≤ twoRectDTM.discreteLO cessna172Params 0 P (-2000 + d) m n) := by
  have hs := discreteLO_sign_of_box twoRectDTM (witnessPt_zero 100 (-40))
    (witnessPt_one 100 (-40)) rfl rfl ⟨by norm_num, by dsimp [twoRectDTM]; norm_num⟩
    ⟨by norm_num, by dsimp [twoRectDTM]; norm_num⟩
    ⟨by dsimp [twoRectDTM]; norm_num, by dsimp [twoRectDTM]; norm_num⟩ hPnorm hd m n
  exact ⟨fun hn => hs.1 (ite_eq_left_iff.mpr fun h => (h hn).elim),
    fun hn => hs.2 (ite_eq_right_iff.mpr fun h => (hn h).elim)⟩

private lemma twoRect_isSafeCell_iff {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) (c : twoRectDTM.Cell) :
    ¬ twoRectDTM.IsSafeCell (twoRectDTM.discreteLO cessna172Params 0 P (-2000 + d)) c ↔
      (c.1.2.1 ≤ 2 ∨ 5 ≤ c.1.2.1) := by
  have hsign := twoRect_discreteLO_sign hPnorm hd; rw [DiscreteDTM.isSafeCell_def]
  have hn8 : c.1.2.1 < 8 := by have : c.1.2.1 + 1 < 9 := c.2.2; omega
  refine ⟨fun hnot => by_contra fun hgt => hnot ⟨(hsign _ _).2 (by simp; omega),
      (hsign _ _).2 (by simp; omega), (hsign _ _).2 (by simp; omega),
        (hsign _ _).2 (by simp; omega)⟩,
    fun hrange hsafe => ?_⟩
  rcases (by omega : (c.1.2.1 = 0 ∨ c.1.2.1 = 5) ∨
      (c.1.2.1 = 1 ∨ c.1.2.1 = 2 ∨ c.1.2.1 = 6 ∨ c.1.2.1 = 7)) with h | h
  · linarith [(hsign c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩).1 (by rcases h with h | h <;> simp [h]),
      hsafe.2.2.1]
  · linarith [(hsign c.1.1 c.1.2).1 (by rcases h with h | h | h | h <;> simp [h]), hsafe.1]

/-- `twoRectDTM` satisfies `NoCheckerboardPinch` for every discrete local obstacle matrix `L`. -/
theorem twoRect_noCheckerboardPinch (L : Fin twoRectDTM.M → Fin twoRectDTM.N → ℝ) :
    twoRectDTM.NoCheckerboardPinch L := by
  rw [DiscreteDTM.noCheckerboardPinch_def]; intro m n
  have hi0 : ∀ i j : ℤ, twoRectDTM.cellIsUnsafe L i j → i = 0 := fun i j h => by
    rw [DiscreteDTM.cellIsUnsafe_def] at h; obtain ⟨c, hi, _, _⟩ := h
    have : c.1.1.1 + 1 < 2 := c.2.1; omega
  constructor <;> rintro ⟨h1, h2, _, _⟩ <;> have := hi0 _ _ h1 <;> have := hi0 _ _ h2 <;> omega

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the safe-squares free space of
`twoRectDTM` equals `twoRectFree`. -/
theorem twoRect_safeSquaresFree_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    twoRectDTM.safeSquaresFree (twoRectDTM.discreteLO cessna172Params 0 P (-2000 + d)) =
      twoRectFree := by
  set L := twoRectDTM.discreteLO cessna172Params 0 P (-2000 + d)
  let F1 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 100 ≤ Q 0 ∧ Q 0 ≤ 150 ∧ 10 ≤ Q 1 ∧ Q 1 ≤ 40}
  let F2 : Set (EuclideanSpace ℝ (Fin 2)) := {Q | 100 ≤ Q 0 ∧ Q 0 ≤ 150 ∧ -40 ≤ Q 1 ∧ Q 1 ≤ -10}
  have hunion : twoRectDTM.unsafeUnion L = F1 ∪ F2 := by
    ext Q; constructor
    · rw [DiscreteDTM.mem_unsafeUnion_iff]; rintro ⟨c, huns, hQc⟩
      have hm0 : c.1.1.1 = 0 := by have : c.1.1.1 + 1 < 2 := c.2.1; omega
      have hn8 : c.1.2.1 < 8 := by have : c.1.2.1 + 1 < 9 := c.2.2; omega
      rw [DiscreteDTM.mem_cellSquare_iff, show twoRectDTM.origin = witnessPt 100 (-40) from rfl,
        show twoRectDTM.ΔX = 50 from rfl, show twoRectDTM.ΔY = 10 from rfl, witnessPt_zero,
        witnessPt_one, hm0, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hQc
      norm_num at hQc
      rcases (twoRect_isSafeCell_iff hPnorm hd c).mp huns with hle2 | hge5
      · have hle2' : (c.1.2.1 : ℝ) ≤ 2 := by exact_mod_cast hle2
        exact Or.inr ⟨hQc.1, hQc.2.1, by linarith [Nat.cast_nonneg (α := ℝ) c.1.2.1, hQc.2.2.1],
          by linarith [hQc.2.2.2]⟩
      · have hge5' : (5 : ℝ) ≤ c.1.2.1 := by exact_mod_cast hge5
        have hle7' : (c.1.2.1 : ℝ) ≤ 7 := by exact_mod_cast (by omega : c.1.2.1 ≤ 7)
        exact Or.inl ⟨hQc.1, hQc.2.1, by linarith [hQc.2.2.1], by linarith [hQc.2.2.2]⟩
    · intro hQ
      let j : ℕ := if Q 1 ≤ -30 then 0 else if Q 1 ≤ -20 then 1 else if Q 1 ≤ -10 then 2
        else if Q 1 ≤ 20 then 5 else if Q 1 ≤ 30 then 6 else 7
      have hj : j < 8 ∧ (j ≤ 2 ∨ 5 ≤ j) ∧ -40 + (j : ℝ) * 10 ≤ Q 1 ∧
        Q 1 ≤ -40 + ((j : ℝ) + 1) * 10 := by
        rcases hQ with ⟨_, _, hy1, hy2⟩ | ⟨_, _, hy1, hy2⟩ <;> dsimp only [j] <;> split_ifs <;>
          first | (exfalso; linarith) | exact ⟨by decide, by decide, by norm_num; linarith,
            by norm_num; linarith⟩
      exact mem_unsafeUnion_of_cell_lt twoRectDTM (L := L) (Q := Q) (i := 0) (j := j)
        (by decide) (by change j + 1 < 9; omega) ((twoRect_isSafeCell_iff hPnorm hd _).mpr hj.2.1)
        (by rw [show twoRectDTM.origin = witnessPt 100 (-40) from rfl,
              show twoRectDTM.ΔX = 50 from rfl, show twoRectDTM.ΔY = 10 from rfl,
              witnessPt_zero, witnessPt_one]
            rcases hQ with h | h <;> exact ⟨by norm_num; linarith [h.1],
              by norm_num; linarith [h.2.1], hj.2.2.1, hj.2.2.2⟩)
  have hint : interior (F1 ∪ F2) = twoRectObst := by
    refine Set.Subset.antisymm (fun Q hQ => ?_) (by
      rw [twoRectObst_def, ← interior_closedBox 100 150 10 40,
        ← interior_closedBox 100 150 (-40) (-10)]
      exact Set.union_subset (interior_mono Set.subset_union_left)
        (interior_mono Set.subset_union_right))
    rw [twoRectObst_def]; rcases interior_subset hQ with h1 | h2
    · left; rw [← interior_closedBox 100 150 10 40]
      have hsub1 : interior (F1 ∪ F2) ∩ {R : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < R 1} ⊆ F1 :=
        fun R hR => (interior_subset hR.1).elim id fun r =>
          False.elim (by have : (0 : ℝ) < R 1 := hR.2; linarith [r.2.2.2])
      exact interior_maximal hsub1 (isOpen_interior.inter (isOpen_gt1 0))
        ⟨hQ, by change (0 : ℝ) < Q 1; linarith [h1.2.2.1]⟩
    · right; rw [← interior_closedBox 100 150 (-40) (-10)]
      have hsub2 : interior (F1 ∪ F2) ∩ {R : EuclideanSpace ℝ (Fin 2) | R 1 < (0 : ℝ)} ⊆ F2 :=
        fun R hR => (interior_subset hR.1).elim (fun r =>
          False.elim (by have : R 1 < (0 : ℝ) := hR.2; linarith [r.2.2.1])) id
      exact interior_maximal hsub2 (isOpen_interior.inter (isOpen_lt1 0))
        ⟨hQ, by change Q 1 < (0 : ℝ); linarith [h2.2.2.2]⟩
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion, hint,
    twoRectFree_def]

/-- `twoRectFree` satisfies `IsNonPinchedPolygonal`. -/
theorem twoRect_isNonPinchedPolygonal : IsNonPinchedPolygonal twoRectFree := by
  rw [← twoRect_safeSquaresFree_eq (P := twoRectPA) (d := 0)
    (twoRectPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩]
  exact twoRectDTM.safeSquares_isNonPinchedPolygonal _ (twoRect_noCheckerboardPinch _)

private lemma twoRectObst_mem_witnessPt {x y : ℝ} :
    witnessPt x y ∈ twoRectObst ↔
      (100 < x ∧ x < 150) ∧ ((10 < y ∧ y < 40) ∨ (-40 < y ∧ y < -10)) := by
  rw [twoRectObst_def]; simp only [Set.mem_union, Set.mem_ofPred_eq, witnessPt_zero,
    witnessPt_one]; tauto

private lemma not_mem_frontier_twoRectFree_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : 150 < Q 0 ∨ Q 0 < 100 ∨ 40 < Q 1 ∨ Q 1 < -40 ∨ (-10 < Q 1 ∧ Q 1 < 10)) :
    Q ∉ frontier twoRectFree :=
  not_mem_frontier_compl_of
    ((isOpen_gt0 150).union ((isOpen_lt0 100).union ((isOpen_gt1 40).union
      ((isOpen_lt1 (-40)).union ((isOpen_gt1 (-10)).inter (isOpen_lt1 10))))))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hR
      rw [twoRectObst_def] at hO
      rcases hR with h1 | h2 | h3 | h4 | ⟨h5, h6⟩ <;> rcases hO with hO | hO <;> linarith [hO.1,
        hO.2.1, hO.2.2.1, hO.2.2.2]) h

/-- The four corner points `(100, 40)`, `(150, 10)`, `(150, -10)`, and `(100, -40)` are
standard FTPs of `twoRectFree` from `P_A = (0, 0)`. -/
theorem twoRect_standardFTPs :
    IsStandardFTP twoRectFree twoRectPA (witnessPt 100 40) ∧
    IsStandardFTP twoRectFree twoRectPA (witnessPt 150 10) ∧
    IsStandardFTP twoRectFree twoRectPA (witnessPt 150 (-10)) ∧
    IsStandardFTP twoRectFree twoRectPA (witnessPt 100 (-40)) := by
  have mk : ∀ {x y dx dy : ℝ},
      (x = 100 ∧ ((y = 40 ∧ dx = 1 ∧ dy = -1) ∨ (y = -40 ∧ dx = 1 ∧ dy = 1))) ∨
      (x = 150 ∧ ((y = 10 ∧ dx = -1 ∧ dy = 1) ∨ (y = -10 ∧ dx = -1 ∧ dy = -1))) →
      IsStandardFTP twoRectFree twoRectPA (witnessPt x y) := fun {x y dx dy} h => by
    rw [twoRectFree_def]
    exact ray_ftp_of twoRectPA_def zero_lt_one (dx := dx) (dy := dy)
      (by rcases h with ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ | ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ <;>
        norm_num)
      (by rcases h with ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        norm_num)
      (fun hm => by
        have hx := (twoRectObst_mem_witnessPt.mp hm).1
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith [hx.1, hx.2])
      (fun _ _ _ => twoRectObst_mem_witnessPt.mpr (by
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
          ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
          first
          | exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
          | exact ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩))
      (fun u _ _ hm => by
        rw [twoRectObst_mem_witnessPt] at hm
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          rcases le_or_gt u 1 with _ | _ <;> rcases hm.2 with h2 | h2 <;> linarith)
      (fun _ ht => not_mem_frontier_twoRectFree_of (by
        have ht1 := ht.1
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          simp only [witnessPt_zero, witnessPt_one]
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)))
  exact ⟨mk (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩), mk (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩),
    mk (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩), mk (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩

/-- Exact classification: every standard FTP of `twoRectFree` from `P_A = (0, 0)` is one of the
four corners `(100, 40)`, `(150, 10)`, `(150, -10)`, `(100, -40)`. -/
theorem twoRect_standardFTP_subset {Q : EuclideanSpace ℝ (Fin 2)}
    (hFTP : IsStandardFTP twoRectFree twoRectPA Q) :
    Q = witnessPt 100 40 ∨ Q = witnessPt 150 10 ∨
      Q = witnessPt 150 (-10) ∨ Q = witnessPt 100 (-40) := by
  obtain ⟨m, n, rfl, hfr, hseg, _, _, _, hbad⟩ := safeSquares_ftp_witness twoRectDTM twoRectPA_def
    (twoRect_safeSquaresFree_eq (P := twoRectPA)
      (twoRectPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩)
    hFTP
  rw [show twoRectDTM.origin = witnessPt 100 (-40) from rfl, show twoRectDTM.ΔX = 50 from rfl,
    show twoRectDTM.ΔY = 10 from rfl, witnessPt_zero, witnessPt_one] at hfr hseg hbad ⊢
  have hm2 : m.1 < 2 := m.2; have hn9 : n.1 < 9 := n.2
  rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm | hm
  · simp only [hm, Nat.cast_zero, zero_mul, add_zero] at hfr hbad ⊢
    have hbad' := twoRectObst_mem_witnessPt.not.mp hbad
    rcases (by omega : n.1 = 0 ∨ (1 ≤ n.1 ∧ n.1 ≤ 3) ∨ n.1 = 4 ∨ (5 ≤ n.1 ∧ n.1 ≤ 7) ∨ n.1 = 8) with
      hn | ⟨h1, h3⟩ | hn | ⟨h5, h7⟩ | hn
    · right; right; right; simp [hn]
    · exfalso; have : (1 : ℝ) ≤ n.1 := by exact_mod_cast h1
      have : (n.1 : ℝ) ≤ 3 := by exact_mod_cast h3
      exact hbad' ⟨⟨by nlinarith, by nlinarith⟩, Or.inr ⟨by nlinarith, by nlinarith⟩⟩
    · exfalso; apply not_mem_frontier_twoRectFree_of _ hfr; right; right; right; right
      simp only [witnessPt_one, hn, Nat.cast_ofNat]; norm_num
    · exfalso; have : (5 : ℝ) ≤ n.1 := by exact_mod_cast h5
      have : (n.1 : ℝ) ≤ 7 := by exact_mod_cast h7
      exact hbad' ⟨⟨by nlinarith, by nlinarith⟩, Or.inl ⟨by nlinarith, by nlinarith⟩⟩
    · left; simp [hn]; norm_num
  · simp only [hm, Nat.cast_one, one_mul] at hfr hseg ⊢
    rw [show (100 : ℝ) + 50 = 150 by norm_num] at hfr hseg ⊢
    have hbad' := twoRectObst_mem_witnessPt.not.mp (hseg (5 / 6) ⟨by norm_num, by norm_num⟩)
    rcases (by omega : n.1 ≤ 2 ∨ n.1 = 3 ∨ n.1 = 4 ∨ n.1 = 5 ∨ 6 ≤ n.1) with h2 | hn | hn | hn | h6
    · exfalso; have : (n.1 : ℝ) ≤ 2 := by exact_mod_cast h2
      exact hbad' ⟨⟨by linarith, by linarith⟩,
        Or.inr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n.1], by nlinarith⟩⟩
    · right; right; left; simp [hn]; norm_num
    · exfalso; apply not_mem_frontier_twoRectFree_of _ hfr; right; right; right; right
      simp only [witnessPt_one, hn, Nat.cast_ofNat]; norm_num
    · right; left; simp [hn]; norm_num
    · exfalso; have : (6 : ℝ) ≤ n.1 := by exact_mod_cast h6
      have : (n.1 : ℝ) ≤ 8 := by exact_mod_cast (by omega : n.1 ≤ 8)
      exact hbad' ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by nlinarith, by nlinarith⟩⟩

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the continuous free space of
`twoRectContDTM` equals `twoRectFree`. -/
theorem twoRect_contDTM_freeSpace_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cessna172Params.freeSpace 0 twoRectContDTM P (-2000 + d) = twoRectFree :=
  mkContDTM_freeSpace_eq twoRectObst twoRectContDTM twoRectContDTM_def hP hd

private lemma twoRect_freeSpace_PA :
    cessna172Params.freeSpace 0 twoRectContDTM twoRectPA (-2000) = twoRectFree := by
  simpa [add_zero] using twoRect_contDTM_freeSpace_eq
    (twoRectPA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩

/-- Target `P_B = (170, 25)` is not directly reachable from `P_A = (0, 0)` in `twoRectFree`. -/
theorem twoRect_not_directlyReachable : ¬ DirectlyReachable twoRectFree twoRectPA twoRectPB := by
  intro h; have hm := directlyReachable_apply h ⟨by norm_num, by norm_num⟩ (t := 25 / 34)
  rw [twoRectFree_def, Set.mem_compl_iff, convexCombFrom_def, twoRectPA_def, twoRectPB_def,
    linear_comb_witnessPt, twoRectObst_mem_witnessPt] at hm
  exact hm ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- `((100, 40), (150, 10))` is an essential FTP pair enclosing `P_B = (170, 25)` inside the
open sector `{Q | Q 0 < 15 * Q 1 ∧ 5 * Q 1 < 2 * Q 0}` in `twoRectFree`. -/
theorem twoRect_isEssentialFTPPair :
    IsEssentialFTPPair twoRectFree twoRectPA twoRectPB (witnessPt 100 40) (witnessPt 150 10)
      {P | IsStandardFTP twoRectFree twoRectPA P} := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {Q | Q 0 < 15 * Q 1 ∧ 5 * Q 1 < 2 * Q 0}
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 0 ≤ 15 * q 1 ∧ 5 * q 1 ≤ 2 * q 0}
  have hU : IsOpen U :=
    (isOpen_lt (coord_continuous 0) (continuous_const.mul (coord_continuous 1))).inter
    (isOpen_lt (continuous_const.mul (coord_continuous 1))
      (continuous_const.mul (coord_continuous 0)))
  have hK : IsClosed K :=
    (isClosed_le (coord_continuous 0) (continuous_const.mul (coord_continuous 1))).inter
    (isClosed_le (continuous_const.mul (coord_continuous 1))
      (continuous_const.mul (coord_continuous 0)))
  have hsubK : U ∩ twoRectFree ⊆ K := fun _ hq => ⟨hq.1.1.le, hq.1.2.le⟩
  have hbd : closure (U ∩ twoRectFree) ∩ (twoRectFree \ U) ⊆
      ftpBarrier twoRectFree twoRectPA (witnessPt 100 40) ∪
        ftpBarrier twoRectFree twoRectPA (witnessPt 150 10) := by
    rintro q ⟨hq_cl, _, hq_notU⟩
    have hqK : q ∈ K := hK.closure_subset_iff.mpr hsubK hq_cl
    have hq0 : 0 ≤ q 0 := by linarith [hqK.1, hqK.2]
    by_cases htop : 5 * q 1 = 2 * q 0
    · exact Or.inl (mem_ftpBarrier_of_ray twoRectPA_def (x := 100) (y := 40) (b := q 0 / 100 + 1)
        (by norm_num) (fun t ht _ s _ h => by
          rw [twoRectObst_mem_witnessPt] at h; rcases le_or_gt (s * t) 1 with _ | _ <;>
            rcases h.2 with h2 | h2 <;> linarith)
        (fun _ _ _ => not_mem_frontier_twoRectFree_of
          (Or.inr (Or.inr (Or.inl (by rw [witnessPt_one]; linarith))))) hq0 (by linarith)
            (by linarith))
    · have hbot : q 0 = 15 * q 1 := by_contra fun hne =>
        hq_notU ⟨lt_of_le_of_ne hqK.1 hne, lt_of_le_of_ne hqK.2 htop⟩
      exact Or.inr (mem_ftpBarrier_of_ray twoRectPA_def (x := 150) (y := 10) (b := q 0 / 150 + 1)
        (by norm_num) (fun t ht _ s _ h => by
          rw [twoRectObst_mem_witnessPt] at h; rcases le_or_gt (s * t) 1 with _ | _ <;>
            rcases h.2 with h2 | h2 <;> linarith)
        (fun _ _ _ => not_mem_frontier_twoRectFree_of
          (Or.inl (by rw [witnessPt_zero]; linarith))) hq0 (by linarith) (by linarith))
  have hneg : ∀ x y : ℝ, y < 0 → witnessPt x y ∉ U ∩ twoRectFree ∧
      witnessPt x y ∉ ftpBarrier twoRectFree twoRectPA (witnessPt 100 40) ∧
      witnessPt x y ∉ ftpBarrier twoRectFree twoRectPA (witnessPt 150 10) := fun x y hy =>
    ⟨fun h => by have h0 := hK.closure_subset_iff.mpr hsubK (subset_closure h)
                 have h1 : 0 ≤ witnessPt x y 1 := by linarith [h0.1, h0.2]
                 rw [witnessPt_one] at h1; linarith,
     fun h => by have h2 := (ftpBarrier_collinear_zero twoRectPA_def h).1.2
                 rw [witnessPt_one] at h2; linarith,
     fun h => by have h2 := (ftpBarrier_collinear_zero twoRectPA_def h).1.2
                 rw [witnessPt_one] at h2; linarith⟩
  refine isEssentialFTPPair_of_open_closure_subset twoRect_standardFTPs.1 twoRect_standardFTPs.2.1
    twoRect_standardFTPs.1.directlyReachable twoRect_standardFTPs.2.1.directlyReachable hU hbd
    ⟨by simp only [U, Set.mem_ofPred_eq, twoRectPB_def, witnessPt_zero, witnessPt_one]; norm_num,
     by rw [twoRectFree_def, Set.mem_compl_iff, twoRectPB_def, twoRectObst_mem_witnessPt]
        rintro ⟨⟨_, h2⟩, _⟩; norm_num at h2⟩ fun P_k hPk h1 h2 => by
      rcases twoRect_standardFTP_subset hPk with rfl | rfl | rfl | rfl
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact hneg 150 (-10) (by norm_num)
      · exact hneg 100 (-40) (by norm_num)

/-- Concrete 2-segment Cessna 172S glide `(0, 0) → (150, 10) → (170, 25)` bypassing
`twoRectObst`. -/
noncomputable def twoRectBypassTrajectory :
    FeasibleTrajectory cessna172Params 0 twoRectContDTM twoRectPA (-2000) twoRectPB :=
  twoSegBypass_witnessPt twoRectObst twoRectContDTM twoRectContDTM_def twoRectPA_def
    (xT := 150) (yT := 10) twoRectPB_def (witnessPt_norm_le_300 (by norm_num) (by norm_num))
    (by rw [← twoRectFree_def]; exact twoRect_standardFTPs.2.1.directlyReachable)
    (by rw [directlyReachable_def]; intro t ht
        rw [Set.mem_compl_iff, twoRectPB_def, convexCombFrom_def, linear_comb_witnessPt,
          twoRectObst_mem_witnessPt]
        rintro ⟨⟨_, h⟩, _⟩; linarith [ht.1])
    (by norm_num) (by norm_num)

/-- Exact altitude-loss cost of `twoRectBypassTrajectory`. -/
theorem twoRectBypassTrajectory_cost :
    twoRectBypassTrajectory.cost = witnessZeroWindSlope * (Real.sqrt 22600 + 25) := by
  have hc : twoRectBypassTrajectory.cost =
      witnessZeroWindSlope *
        (‖witnessPt 150 10 - twoRectPA‖ + ‖twoRectPB - witnessPt 150 10‖) :=
    twoSegBypass_cost twoRectObst twoRectContDTM twoRectContDTM_def _ _ _ _ _
  rw [hc, twoRectPA_def, twoRectPB_def, norm_sub_eq_sqrt, norm_sub_eq_sqrt]
  simp only [witnessPt_zero, witnessPt_one]
  rw [show (150 - 0 : ℝ) ^ 2 + (10 - 0) ^ 2 = 22600 by norm_num,
    show (170 - 150 : ℝ) ^ 2 + (25 - 10) ^ 2 = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `twoRectBypassTrajectory` is globally ALO (`IsALOTrajectory`) over `twoRectContDTM`. -/
theorem twoRectBypassTrajectory_isALO : IsALOTrajectory twoRectBypassTrajectory :=
  alo_two_seg_hit_box twoRectBypassTrajectory (a := 150) (b := 10) (c := 20) (d := 15) (y₂ := 40)
    twoRectPA_def (by rw [twoRectPB_def]; norm_num)
    (by rw [twoRectBypassTrajectory_cost, show (150 : ℝ) ^ 2 + 10 ^ 2 = 22600 by norm_num,
      show (20 : ℝ) ^ 2 + 15 ^ 2 = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (150 : ℝ) ^ 2 + 10 ^ 2 = 22600 by norm_num,
          show (20 : ℝ) ^ 2 + 15 ^ 2 = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h1 : Real.sqrt 22600 ≤ 151 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        have h2 : (155 : ℝ) ≤ Real.sqrt (150 ^ 2 + 40 ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
        have h3 : (25 : ℝ) ≤ Real.sqrt (20 ^ 2 + (40 - (10 + 15)) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
        linarith)
    (fun R hx1 hx0 hy1 hy2 => by
      rw [twoRectContDTM_def]; split_ifs with hR
      · rfl
      · exact (hR (by rw [twoRectObst_def]; exact Or.inl ⟨hx1, hx0, hy1, hy2⟩)).elim)

/-- Theorem 3 impossibility on `twoRectContDTM`: no ALO trajectory can begin with a
fixed-heading segment to the non-essential FTPs `(150, -10)` or `(100, -40)`. -/
theorem twoRect_theorem3_nonEssential_impossible
    (γ : FeasibleTrajectory cessna172Params 0 twoRectContDTM twoRectPA (-2000) twoRectPB)
    (hALO : IsALOTrajectory γ) :
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 150 (-10)) ∧
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 (-40)) :=
  witness_nonEssential_pair twoRect_freeSpace_PA twoRect_isEssentialFTPPair
    twoRect_standardFTPs.2.2.1 twoRect_standardFTPs.2.2.2
    (witnessPt_ne_of_one (by norm_num)) (witnessPt_ne_of_one (by norm_num))
    (witnessPt_ne_of_one (by norm_num)) (witnessPt_ne_of_one (by norm_num)) γ hALO

/-- Local free-space Theorem 3 witness on `twoRectFree`. -/
theorem twoRect_theorem3_localFreeSpace
    (γ : FreeSpaceTrajectory cessna172Params 0 twoRectPA twoRectPB)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ twoRectFree)
    (hmin : ∀ γ' : FreeSpaceTrajectory cessna172Params 0 twoRectPA twoRectPB,
      (∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ twoRectFree) → γ.cost ≤ γ'.cost) :
    HasFixedHeadingFreeSpaceSegmentTo cessna172Params 0 γ (witnessPt 100 40) ∨
    HasFixedHeadingFreeSpaceSegmentTo cessna172Params 0 γ (witnessPt 150 10) :=
  theorem3_localFreeSpace cessnaZeroWind_lt twoRect_isNonPinchedPolygonal
    twoRect_not_directlyReachable γ hγF hmin twoRect_isEssentialFTPPair

/-- Full Cessna 172S Theorem 3 witness on `twoRectContDTM`. -/
theorem twoRect_theorem3_tangentCountToObstacle :
    let FREE := cessna172Params.freeSpace 0 twoRectContDTM twoRectPA (-2000)
    IsNonPinchedPolygonal FREE ∧ ¬ DirectlyReachable FREE twoRectPA twoRectPB ∧
    IsALOTrajectory twoRectBypassTrajectory ∧
    IsEssentialFTPPair FREE twoRectPA twoRectPB (witnessPt 100 40) (witnessPt 150 10)
      {P | IsStandardFTP FREE twoRectPA P} ∧
    ∀ γ : FeasibleTrajectory cessna172Params 0 twoRectContDTM twoRectPA (-2000) twoRectPB,
      IsALOTrajectory γ →
        HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 40) ∨
        HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 150 10) :=
  witness_theorem3_full twoRect_freeSpace_PA twoRect_isNonPinchedPolygonal
    twoRect_not_directlyReachable twoRectBypassTrajectory_isALO twoRect_isEssentialFTPPair

/-- Necessity of `ftpExtension` in `ftpBarrier`: removing only the unextended segments
`[P_A, P_1] ∪ [P_A, P_2]` leaves `P_B = (170, 25)` connected to the non-essential FTP `(150, -10)`
via the continuous 2-segment path `(170, 25) → (160, 0) → (150, -10)`. -/
theorem twoRect_unextended_segments_not_clopen (C : Set (EuclideanSpace ℝ (Fin 2)))
    (hPB : twoRectPB ∈ C) (hQ3 : witnessPt 150 (-10) ∉ C) :
    ¬ IsClopen {x : ↑(twoRectFree \
      (segment ℝ twoRectPA (witnessPt 100 40) ∪
        segment ℝ twoRectPA (witnessPt 150 10))) | x.1 ∈ C} := by
  have hseg_x : ∀ {x y : ℝ} {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ segment ℝ twoRectPA (witnessPt x y) → (0 ≤ x → q 0 ≤ x) ∧ (0 ≤ y → 0 ≤ q 1) := by
    intro x y q hq; obtain ⟨s, hs, rfl⟩ := mem_segment_iff_convexCombFrom.mp hq
    rw [twoRectPA_def, convexCombFrom_zero_witnessPt, witnessPt_zero, witnessPt_one]
    exact ⟨fun _ => by nlinarith [hs.2], fun _ => by nlinarith [hs.1]⟩
  refine not_clopen_twoSegPath twoRectPB (witnessPt 160 0) (witnessPt 150 (-10)) hPB hQ3
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [twoRectPB_def, linear_comb_witnessPt]; refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [twoRectObst_mem_witnessPt] at h; linarith [ht.2, h.1.2]
    · rcases h with h | h <;>
        [have := (hseg_x h).1 (by norm_num); have := (hseg_x h).1 (by norm_num)] <;>
        rw [witnessPt_zero] at this <;> linarith [ht.2]
  · rw [linear_comb_witnessPt]; refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [twoRectObst_mem_witnessPt] at h; linarith [ht.2, h.1.2]
    · rcases h with ha | hb
      · have := (hseg_x ha).1 (by norm_num); rw [witnessPt_zero] at this; linarith [ht.2]
      · rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · have := (hseg_x hb).1 (by norm_num); rw [witnessPt_zero] at this; linarith
        · have := (hseg_x hb).2 (by norm_num); rw [witnessPt_one] at this; linarith

/-! ### 2. Connected Non-Convex C-Shaped Polygon Witness (`cShapeDTM`) -/

/-- Starting horizontal point `P_A = (0, 0)` for the C-shaped obstacle witness. -/
noncomputable def cShapePA : EuclideanSpace ℝ (Fin 2) := witnessPt 0 0
/-- Definitional unfolding of `cShapePA`. -/
theorem cShapePA_def : cShapePA = witnessPt 0 0 := by rfl

/-- Target horizontal point `P_B = (175, 20)` inside the C-shaped cavity. -/
noncomputable def cShapePB : EuclideanSpace ℝ (Fin 2) := witnessPt 175 20
/-- Definitional unfolding of `cShapePB`. -/
theorem cShapePB_def : cShapePB = witnessPt 175 20 := by rfl

/-- Connected open non-convex C-shaped polygonal obstacle inside `(100, 250) × (-50, 50)`. -/
def cShapeObst : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q | 100 < Q 0 ∧ Q 0 < 250 ∧ -50 < Q 1 ∧ Q 1 < 50 ∧
    ¬ (150 ≤ Q 0 ∧ Q 0 ≤ 200 ∧ -30 ≤ Q 1 ∧ Q 1 ≤ 30) ∧
    ¬ (Q 0 ≤ 150 ∧ -10 ≤ Q 1 ∧ Q 1 ≤ 10)}
/-- Definitional unfolding of `cShapeObst`. -/
theorem cShapeObst_def :
    cShapeObst = {Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 250 ∧ -50 < Q 1 ∧ Q 1 < 50 ∧
      ¬ (150 ≤ Q 0 ∧ Q 0 ≤ 200 ∧ -30 ≤ Q 1 ∧ Q 1 ≤ 30) ∧
      ¬ (Q 0 ≤ 150 ∧ -10 ≤ Q 1 ∧ Q 1 ≤ 10)} := by rfl

/-- Free space `cShapeObstᶜ` of the C-shaped polygon scenario. -/
def cShapeFree : Set (EuclideanSpace ℝ (Fin 2)) := cShapeObstᶜ
/-- Definitional unfolding of `cShapeFree`. -/
theorem cShapeFree_def : cShapeFree = cShapeObstᶜ := by rfl

/-- `4 × 6` `DiscreteDTM` realizing the C-shaped polygon `cShapeFree` via safe squares. -/
noncomputable def cShapeDTM : DiscreteDTM where
  M := 4
  N := 6
  hM := by omega
  hN := by omega
  origin := witnessPt 100 (-50)
  ΔX := 50
  ΔY := 20
  hΔX := by norm_num
  hΔY := by norm_num
  dtm m n :=
    if (m.1 = 0 ∧ (n.1 = 2 ∨ n.1 = 3)) ∨ ((m.1 = 1 ∨ m.1 = 2) ∧ 1 ≤ n.1 ∧ n.1 ≤ 4)
    then -10000 else 3000

/-- Continuous-space DTM realizing `cShapeObst` above a valley floor `-10000 - 10 * ‖P‖`. -/
noncomputable def cShapeContDTM (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @ite _ (P ∈ cShapeObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖)
/-- Definitional unfolding of `cShapeContDTM`. -/
theorem cShapeContDTM_def (P : EuclideanSpace ℝ (Fin 2)) :
    cShapeContDTM P =
      @ite _ (P ∈ cShapeObst) (Classical.propDecidable _) 3000 (-10000 - 10 * ‖P‖) := by rfl

private lemma cShapeObst_eq_union :
    cShapeObst =
      {Q : EuclideanSpace ℝ (Fin 2) | 100 < Q 0 ∧ Q 0 < 250 ∧ 30 < Q 1 ∧ Q 1 < 50} ∪
      {Q | 200 < Q 0 ∧ Q 0 < 250 ∧ -50 < Q 1 ∧ Q 1 < 50} ∪
      {Q | 100 < Q 0 ∧ Q 0 < 250 ∧ -50 < Q 1 ∧ Q 1 < -30} ∪
      {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ 10 < Q 1 ∧ Q 1 < 50} ∪
      {Q | 100 < Q 0 ∧ Q 0 < 150 ∧ -50 < Q 1 ∧ Q 1 < -10} := by
  ext Q; rw [cShapeObst_def]; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases hx200 : 200 < Q 0; · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx200, h2, h3, h4⟩)))
    by_cases hy30 : 30 < Q 1; · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2, hy30, h4⟩)))
    by_cases hym30 : Q 1 < -30; · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, h3, hym30⟩))
    have hx150 : Q 0 < 150 := by_contra fun _ => h5 ⟨by linarith, by linarith, by linarith,
      by linarith⟩
    by_cases hy10 : 10 < Q 1; · exact Or.inl (Or.inr ⟨h1, hx150, hy10, h4⟩)
    exact Or.inr ⟨h1, hx150, h3, by_contra fun _ => h6 ⟨by linarith, by linarith, by linarith⟩⟩
  · rintro ((((h | h) | h) | h) | h) <;> refine ⟨by linarith [h.1], by linarith [h.2.1],
      by linarith [h.2.2.1], by linarith [h.2.2.2], ?_, ?_⟩ <;>
      first | (rintro ⟨a, b, c, d⟩; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]) |
        (rintro ⟨a, b, c⟩; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2])

private lemma isOpen_cShapeObst : IsOpen cShapeObst :=
  cShapeObst_eq_union ▸ ((((isOpen_openBox 100 250 30 50).union
    (isOpen_openBox 200 250 (-50) 50)).union (isOpen_openBox 100 250 (-50) (-30))).union
    (isOpen_openBox 100 150 10 50)).union (isOpen_openBox 100 150 (-50) (-10))

/-- `cShapeObst` is a single connected obstacle (`IsConnected cShapeObst`). -/
theorem cShape_isConnected : IsConnected cShapeObst := by
  rw [cShapeObst_eq_union]
  have hp : ∀ {x y x₁ x₂ y₁ y₂ : ℝ}, x₁ < x ∧ x < x₂ ∧ y₁ < y ∧ y < y₂ →
      witnessPt x y ∈ {Q | x₁ < Q 0 ∧ Q 0 < x₂ ∧ y₁ < Q 1 ∧ Q 1 < y₂} := fun h => by
    simpa [witnessPt_zero, witnessPt_one] using h
  have b (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ < x₂) (hy : y₁ < y₂) := isConnected_openBox hx hy
  have h13 := IsConnected.union ⟨witnessPt 225 40, hp (by norm_num), hp (by norm_num)⟩
    (b 100 250 30 50 (by norm_num) (by norm_num)) (b 200 250 (-50) 50 (by norm_num) (by norm_num))
  have h132 := IsConnected.union ⟨witnessPt 225 (-40), Or.inr (hp (by norm_num)),
    hp (by norm_num)⟩ h13 (b 100 250 (-50) (-30) (by norm_num) (by norm_num))
  have h1324 := IsConnected.union ⟨witnessPt 125 40, Or.inl (Or.inl (hp (by norm_num))),
    hp (by norm_num)⟩ h132 (b 100 150 10 50 (by norm_num) (by norm_num))
  exact IsConnected.union ⟨witnessPt 125 (-40), Or.inl (Or.inr (hp (by norm_num))),
    hp (by norm_num)⟩ h1324 (b 100 150 (-50) (-10) (by norm_num) (by norm_num))

private lemma cShape_discreteLO_sign {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300)
    (m : Fin cShapeDTM.M) (n : Fin cShapeDTM.N) :
    ((m.1 = 0 ∧ (n.1 = 2 ∨ n.1 = 3)) ∨ ((m.1 = 1 ∨ m.1 = 2) ∧ 1 ≤ n.1 ∧ n.1 ≤ 4) →
      0 ≤ cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d) m n) ∧
    (¬ ((m.1 = 0 ∧ (n.1 = 2 ∨ n.1 = 3)) ∨ ((m.1 = 1 ∨ m.1 = 2) ∧ 1 ≤ n.1 ∧ n.1 ≤ 4)) →
      cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d) m n < 0) := by
  have hs := discreteLO_sign_of_box cShapeDTM (witnessPt_zero 100 (-50))
    (witnessPt_one 100 (-50)) rfl rfl ⟨by norm_num, by dsimp [cShapeDTM]; norm_num⟩
    ⟨by norm_num, by dsimp [cShapeDTM]; norm_num⟩
    ⟨by dsimp [cShapeDTM]; norm_num, by dsimp [cShapeDTM]; norm_num⟩ hPnorm hd m n
  exact ⟨fun hp => hs.2 (ite_eq_left_iff.mpr fun h => (h hp).elim),
    fun hp => hs.1 (ite_eq_right_iff.mpr fun h => (hp h).elim)⟩

private lemma cShape_isSafeCell_iff {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) (c : cShapeDTM.Cell) :
    ¬ cShapeDTM.IsSafeCell (cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d)) c ↔
      ¬ ((c.1.1.1 = 0 ∧ c.1.2.1 = 2) ∨ (c.1.1.1 = 1 ∧ 1 ≤ c.1.2.1 ∧ c.1.2.1 ≤ 3)) := by
  have hsign := cShape_discreteLO_sign hPnorm hd; rw [DiscreteDTM.isSafeCell_def]
  have hm3 : c.1.1.1 < 3 := by have : c.1.1.1 + 1 < 4 := c.2.1; omega
  have hn5 : c.1.2.1 < 5 := by have : c.1.2.1 + 1 < 6 := c.2.2; omega
  refine ⟨fun hnot hs => hnot ⟨(hsign _ _).1 (by omega), (hsign _ _).1 (by simp; omega),
      (hsign _ _).1 (by simp; omega), (hsign _ _).1 (by simp; omega)⟩, fun hbad hsafe => ?_⟩
  rcases (by omega : (c.1.1.1 = 0 ∧ (c.1.2.1 ≤ 1 ∨ c.1.2.1 = 3 ∨ c.1.2.1 = 4)) ∨
      (c.1.1.1 = 1 ∧ (c.1.2.1 = 0 ∨ c.1.2.1 = 4)) ∨ c.1.1.1 = 2) with
    ⟨_, h | h | h⟩ | ⟨_, h | h⟩ | h <;> first
    | linarith [(hsign c.1.1 c.1.2).2 (by omega), hsafe.1]
    | linarith [(hsign c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩).2 (by simp; omega), hsafe.2.2.1]
    | linarith [(hsign ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2).2 (by simp; omega), hsafe.2.1]

/-- `cShapeDTM` satisfies `NoCheckerboardPinch` for every discrete local obstacle matrix `L`
generated by `discreteLO` on `[-2000, -1700]` within radius `300`. -/
theorem cShape_noCheckerboardPinch {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cShapeDTM.NoCheckerboardPinch (cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d)) := by
  set L := cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d)
  rw [DiscreteDTM.noCheckerboardPinch_def]; intro m n
  have hcell : ∀ i j : ℤ, cShapeDTM.cellIsUnsafe L i j ↔ (0 ≤ i ∧ i < 3 ∧ 0 ≤ j ∧ j < 5 ∧
      ¬ ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ 1 ≤ j ∧ j ≤ 3))) := fun i j => by
    rw [DiscreteDTM.cellIsUnsafe_def]; constructor
    · rintro ⟨c, rfl, rfl, huns⟩
      have : c.1.1.1 + 1 < 4 := c.2.1; have : c.1.2.1 + 1 < 6 := c.2.2
      have := (cShape_isSafeCell_iff hP hd c).mp huns; omega
    · rintro ⟨hi0, hi3, hj0, hj5, hbad⟩
      let i' : Fin cShapeDTM.M := ⟨i.toNat, by change i.toNat < 4; omega⟩
      let j' : Fin cShapeDTM.N := ⟨j.toNat, by change j.toNat < 6; omega⟩
      refine ⟨⟨(i', j'), ⟨by change i.toNat + 1 < 4; omega, by change j.toNat + 1 < 6; omega⟩⟩,
        by change (i.toNat : ℤ) = i; omega, by change (j.toNat : ℤ) = j; omega,
        (cShape_isSafeCell_iff hP hd _).mpr ?_⟩
      change ¬ ((i.toNat = 0 ∧ j.toNat = 2) ∨ (i.toNat = 1 ∧ 1 ≤ j.toNat ∧ j.toNat ≤ 3)); omega
  simp only [hcell]; constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> omega

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the safe-squares free space of
`cShapeDTM` equals `cShapeFree`. -/
theorem cShape_safeSquaresFree_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hPnorm : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cShapeDTM.safeSquaresFree (cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d)) =
      cShapeFree := by
  set L := cShapeDTM.discreteLO cessna172Params 0 P (-2000 + d)
  let Fcl : Set (EuclideanSpace ℝ (Fin 2)) :=
    {Q | 100 ≤ Q 0 ∧ Q 0 ≤ 250 ∧ -50 ≤ Q 1 ∧ Q 1 ≤ 50 ∧
      ¬ (150 < Q 0 ∧ Q 0 < 200 ∧ -30 < Q 1 ∧ Q 1 < 30) ∧
      ¬ (Q 0 ≤ 150 ∧ -10 < Q 1 ∧ Q 1 < 10)}
  have hunion : cShapeDTM.unsafeUnion L = Fcl := by
    ext Q; constructor
    · rw [DiscreteDTM.mem_unsafeUnion_iff]; rintro ⟨c, huns, hQc⟩
      have hm3 : c.1.1.1 < 3 := by have : c.1.1.1 + 1 < 4 := c.2.1; omega
      have hn5 : c.1.2.1 < 5 := by have : c.1.2.1 + 1 < 6 := c.2.2; omega
      rw [DiscreteDTM.mem_cellSquare_iff, show cShapeDTM.origin = witnessPt 100 (-50) from rfl,
        show cShapeDTM.ΔX = 50 from rfl, show cShapeDTM.ΔY = 20 from rfl, witnessPt_zero,
        witnessPt_one] at hQc
      have hbad := (cShape_isSafeCell_iff hPnorm hd c).mp huns
      have hnn := Nat.cast_nonneg (α := ℝ) c.1.2.1
      have h4 : (c.1.2.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : c.1.2.1 ≤ 4)
      rcases (by omega : (c.1.1.1 = 0 ∧ (c.1.2.1 ≤ 1 ∨ 3 ≤ c.1.2.1)) ∨
          (c.1.1.1 = 1 ∧ (c.1.2.1 = 0 ∨ c.1.2.1 = 4)) ∨ c.1.1.1 = 2) with
        ⟨hm, h | h⟩ | ⟨hm, hn | hn⟩ | hm
      · have h1 : (c.1.2.1 : ℝ) ≤ 1 := by exact_mod_cast h
        simp only [hm, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hQc; norm_num at hQc
        exact ⟨hQc.1, by linarith, by linarith, by linarith, fun a => by linarith [a.1],
          fun a => by linarith [a.2.2]⟩
      · have h3 : (3 : ℝ) ≤ c.1.2.1 := by exact_mod_cast h
        simp only [hm, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hQc; norm_num at hQc
        exact ⟨hQc.1, by linarith, by linarith, by linarith, fun a => by linarith [a.1],
          fun a => by linarith [a.2.1]⟩
      · simp only [hm, hn, Nat.cast_one, Nat.cast_zero] at hQc; norm_num at hQc
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          fun a => by linarith [a.2.2.1], fun a => by linarith [a.1, a.2.2]⟩
      · simp only [hm, hn, Nat.cast_one, Nat.cast_ofNat] at hQc; norm_num at hQc
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          fun a => by linarith [a.2.2.2], fun a => by linarith [a.1, a.2.1]⟩
      · simp only [hm, Nat.cast_ofNat] at hQc; norm_num at hQc
        exact ⟨by linarith, hQc.2.1, by linarith, by linarith, fun a => by linarith [a.2.1],
          fun a => by linarith [a.1]⟩
    · rintro ⟨hx1, hx2, hy1, hy2, hbox, hmouth⟩
      let i : ℕ := if Q 0 ≤ 150 then 0 else if Q 0 < 200 then 1 else 2
      let j : ℕ := if Q 1 ≤ -30 then 0 else if Q 1 ≤ -10 then 1 else if Q 1 < 10 then 2
        else if Q 1 < 30 then 3 else 4
      have hij : i < 3 ∧ j < 5 ∧ ¬ ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ 1 ≤ j ∧ j ≤ 3)) ∧
          100 + (i : ℝ) * 50 ≤ Q 0 ∧ Q 0 ≤ 100 + ((i : ℝ) + 1) * 50 ∧
          -50 + (j : ℝ) * 20 ≤ Q 1 ∧ Q 1 ≤ -50 + ((j : ℝ) + 1) * 20 := by
        dsimp only [i, j]; split_ifs <;> first
          | exact False.elim (hbox ⟨by linarith, by linarith, by linarith, by linarith⟩)
          | exact False.elim (hmouth ⟨by linarith, by linarith, by linarith⟩)
          | exact ⟨by decide, by decide, by decide, by norm_num; linarith, by norm_num; linarith,
              by norm_num; linarith, by norm_num; linarith⟩
      exact mem_unsafeUnion_of_cell_lt cShapeDTM (Q := Q) (i := i) (j := j)
        (by change i + 1 < 4; omega) (by change j + 1 < 6; omega)
        ((cShape_isSafeCell_iff hPnorm hd _).mpr hij.2.2.1)
        (by rw [show cShapeDTM.origin = witnessPt 100 (-50) from rfl,
              show cShapeDTM.ΔX = 50 from rfl, show cShapeDTM.ΔY = 20 from rfl,
              witnessPt_zero, witnessPt_one]
            exact ⟨hij.2.2.2.1, hij.2.2.2.2.1, hij.2.2.2.2.2.1, hij.2.2.2.2.2.2⟩)
  have hint : interior Fcl = cShapeObst := by
    refine Set.Subset.antisymm (fun Q hQ => ?_) (interior_maximal (fun Q hQ => by
        rw [cShapeObst_def] at hQ
        exact ⟨hQ.1.le, hQ.2.1.le, hQ.2.2.1.le, hQ.2.2.2.1.le,
          fun h => hQ.2.2.2.2.1 ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩,
          fun h => hQ.2.2.2.2.2 ⟨h.1, h.2.1.le, h.2.2.le⟩⟩) isOpen_cShapeObst)
    have hbox : Q ∈ {R : EuclideanSpace ℝ (Fin 2) |
        100 < R 0 ∧ R 0 < 250 ∧ -50 < R 1 ∧ R 1 < 50} := by
      rw [← interior_closedBox 100 250 (-50) 50]
      exact interior_mono (t := {R : EuclideanSpace ℝ (Fin 2) |
        100 ≤ R 0 ∧ R 0 ≤ 250 ∧ -50 ≤ R 1 ∧ R 1 ≤ 50})
        (fun _ (hR : _ ∈ Fcl) => ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩) hQ
    have h1 := not_mem_interior_of_disjoint_openBox (S := Fcl) (x₁ := 150) (x₂ := 200) (y₁ := -30)
      (y₂ := 30) (by norm_num) (by norm_num) (fun _ a b c d hR => hR.2.2.2.2.1 ⟨a, b, c, d⟩) hQ
    have h2 := not_mem_interior_of_disjoint_openBox (S := Fcl) (x₁ := 100) (x₂ := 150) (y₁ := -10)
      (y₂ := 10) (by norm_num) (by norm_num) (fun _ _ b c d hR => hR.2.2.2.2.2 ⟨b.le, c, d⟩) hQ
    rw [cShapeObst_def]; exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2, h1,
      fun hm => h2 ⟨by linarith [hbox.1], hm.1, hm.2.1, hm.2.2⟩⟩
  rw [DiscreteDTM.safeSquaresFree_def, DiscreteDTM.safeSquaresObst_def, hunion, hint,
    cShapeFree_def]

/-- `cShapeFree` satisfies `IsNonPinchedPolygonal`. -/
theorem cShape_isNonPinchedPolygonal : IsNonPinchedPolygonal cShapeFree := by
  have h0 : ‖cShapePA‖ ≤ 300 := cShapePA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)
  rw [← cShape_safeSquaresFree_eq h0 ⟨le_rfl, by norm_num⟩]
  exact cShapeDTM.safeSquares_isNonPinchedPolygonal _
    (cShape_noCheckerboardPinch h0 ⟨le_rfl, by norm_num⟩)

private lemma cShapeObst_mem_witnessPt {x y : ℝ} :
    witnessPt x y ∈ cShapeObst ↔
      100 < x ∧ x < 250 ∧ -50 < y ∧ y < 50 ∧
      ¬ (150 ≤ x ∧ x ≤ 200 ∧ -30 ≤ y ∧ y ≤ 30) ∧ ¬ (x ≤ 150 ∧ -10 ≤ y ∧ y ≤ 10) := by
  rw [cShapeObst_def]; simp only [Set.mem_ofPred_eq, witnessPt_zero, witnessPt_one]

private lemma not_mem_frontier_cShapeFree_of {Q : EuclideanSpace ℝ (Fin 2)}
    (h : Q 0 < 100 ∨ 250 < Q 0 ∨ Q 1 < -50 ∨ 50 < Q 1 ∨
      (150 < Q 0 ∧ Q 0 < 200 ∧ -30 < Q 1 ∧ Q 1 < 30)) : Q ∉ frontier cShapeFree :=
  not_mem_frontier_compl_of
    ((isOpen_lt0 100).union ((isOpen_gt0 250).union ((isOpen_lt1 (-50)).union
      ((isOpen_gt1 50).union (isOpen_openBox 150 200 (-30) 30)))))
    (fun _ hR hO => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hR; rw [cShapeObst_def] at hO
      rcases hR with h1 | h2 | h3 | h4 | ⟨h5, h6, h7, h8⟩ <;>
        [linarith [hO.1]; linarith [hO.2.1]; linarith [hO.2.2.1]; linarith [hO.2.2.2.1];
         exact hO.2.2.2.2.1 ⟨h5.le, h6.le, h7.le, h8.le⟩]) h

/-- The four corner points `(100, 50)`, `(150, 10)`, `(150, -10)`, and `(100, -50)` are
standard FTPs of `cShapeFree` from `P_A = (0, 0)`. -/
theorem cShape_standardFTPs :
    IsStandardFTP cShapeFree cShapePA (witnessPt 100 50) ∧
    IsStandardFTP cShapeFree cShapePA (witnessPt 150 10) ∧
    IsStandardFTP cShapeFree cShapePA (witnessPt 150 (-10)) ∧
    IsStandardFTP cShapeFree cShapePA (witnessPt 100 (-50)) := by
  have mk : ∀ {x y dx dy : ℝ},
      (x = 100 ∧ ((y = 50 ∧ dx = 1 ∧ dy = -1) ∨ (y = -50 ∧ dx = 1 ∧ dy = 1))) ∨
      (x = 150 ∧ ((y = 10 ∧ dx = -1 ∧ dy = 1) ∨ (y = -10 ∧ dx = -1 ∧ dy = -1))) →
      IsStandardFTP cShapeFree cShapePA (witnessPt x y) := fun {x y dx dy} h => by
    rw [cShapeFree_def]
    exact ray_ftp_of cShapePA_def (ε := 1 / 3) (by norm_num) (dx := dx) (dy := dy)
      (by rcases h with ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ | ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ <;>
        norm_num)
      (by rcases h with ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        norm_num)
      (fun hm => by rw [cShapeObst_mem_witnessPt] at hm
                    rcases h with ⟨rfl, _⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                    · linarith
                    · exact hm.2.2.2.2.2 ⟨le_rfl, by norm_num, by norm_num⟩
                    · exact hm.2.2.2.2.2 ⟨le_rfl, by norm_num, by norm_num⟩)
      (fun _ _ _ => cShapeObst_mem_witnessPt.mpr (by
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
          ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith, fun _ => by linarith,
            fun _ => by linarith⟩))
      (fun u _ _ hm => by
        rw [cShapeObst_mem_witnessPt] at hm
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          rcases le_or_gt u 1 with _ | _ <;> first
            | linarith
            | exact hm.2.2.2.2.2 ⟨by linarith, by linarith, by linarith⟩
            | exact hm.2.2.2.2.1 ⟨by linarith, by linarith, by linarith, by linarith⟩)
      (fun _ ht => not_mem_frontier_cShapeFree_of (by
        have ht1 := ht.1; have ht2 := ht.2
        rcases h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
          simp only [witnessPt_zero, witnessPt_one]
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by linarith, by linarith, by linarith, by linarith⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by linarith, by linarith, by linarith, by linarith⟩)))))
  exact ⟨mk (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩), mk (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩),
    mk (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩), mk (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩

/-- Exact classification: every standard FTP of `cShapeFree` from `P_A = (0, 0)` is one of the
four corners `(100, 50)`, `(150, 10)`, `(150, -10)`, `(100, -50)`. -/
theorem cShape_standardFTP_subset {Q : EuclideanSpace ℝ (Fin 2)}
    (hFTP : IsStandardFTP cShapeFree cShapePA Q) :
    Q = witnessPt 100 50 ∨ Q = witnessPt 150 10 ∨
      Q = witnessPt 150 (-10) ∨ Q = witnessPt 100 (-50) := by
  obtain ⟨m, n, rfl, _, hseg, t, ht1, ht76, hbad⟩ := safeSquares_ftp_witness cShapeDTM cShapePA_def
    (cShape_safeSquaresFree_eq (P := cShapePA)
      (cShapePA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩)
    hFTP
  rw [show cShapeDTM.origin = witnessPt 100 (-50) from rfl, show cShapeDTM.ΔX = 50 from rfl,
    show cShapeDTM.ΔY = 20 from rfl, witnessPt_zero, witnessPt_one] at hseg hbad ⊢
  have hm4 : m.1 < 4 := m.2; have hn6 : n.1 < 6 := n.2
  rw [cShapeObst_mem_witnessPt] at hbad
  rcases (by omega : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 3) with hm | hm | hm | hm
  · rcases (by omega : n.1 = 0 ∨ n.1 = 5 ∨ (n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 4)) with
      hn | hn | hn
    · right; right; right; simp [hm, hn]
    · left; simp [hm, hn]; norm_num
    · exfalso; rcases hn with hn | hn | hn | hn <;>
        (simp only [hm, hn, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hbad;
         exact hbad ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
           fun _ => by nlinarith, fun _ => by nlinarith⟩)
  · rcases (by omega : n.1 = 2 ∨ n.1 = 3 ∨ (n.1 = 0 ∨ n.1 = 1 ∨ n.1 = 4 ∨ n.1 = 5)) with
      hn | hn | hn
    · right; right; left; simp [hm, hn]; norm_num
    · right; left; simp [hm, hn]; norm_num
    · exfalso; have hs := hseg (5 / 6) ⟨by norm_num, by norm_num⟩
      rw [cShapeObst_mem_witnessPt] at hs
      rcases hn with hn | hn | hn | hn <;>
        (simp only [hm, hn, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs; norm_num at hs)
  · exfalso
    rcases (by omega : (n.1 = 2 ∨ n.1 = 3) ∨ (n.1 = 0 ∨ n.1 = 1 ∨ n.1 = 4 ∨ n.1 = 5)) with
      hn | hn
    · rcases hn with hn | hn <;>
        (simp only [hm, hn, Nat.cast_ofNat] at hbad;
         exact hbad ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
           fun _ => by nlinarith, fun _ => by nlinarith⟩)
    · have hs := hseg (5 / 8) ⟨by norm_num, by norm_num⟩; rw [cShapeObst_mem_witnessPt] at hs
      rcases hn with hn | hn | hn | hn <;>
        (simp only [hm, hn, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs; norm_num at hs)
  · exfalso; have hs := hseg (9 / 10) ⟨by norm_num, by norm_num⟩
    rw [cShapeObst_mem_witnessPt] at hs; simp only [hm, Nat.cast_ofNat] at hs
    have : (n.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : n.1 ≤ 5)
    exact hs ⟨by norm_num, by norm_num, by nlinarith [Nat.cast_nonneg (α := ℝ) n.1],
      by nlinarith, fun _ => by linarith, fun _ => by nlinarith⟩

/-- For every `P` with `‖P‖ ≤ 300` and `d ∈ [0, 300]`, the continuous free space of
`cShapeContDTM` equals `cShapeFree`. -/
theorem cShape_contDTM_freeSpace_eq {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hP : ‖P‖ ≤ 300) (hd : d ∈ Set.Icc (0 : ℝ) 300) :
    cessna172Params.freeSpace 0 cShapeContDTM P (-2000 + d) = cShapeFree :=
  mkContDTM_freeSpace_eq cShapeObst cShapeContDTM cShapeContDTM_def hP hd

private lemma cShape_freeSpace_PA :
    cessna172Params.freeSpace 0 cShapeContDTM cShapePA (-2000) = cShapeFree := by
  simpa [add_zero] using cShape_contDTM_freeSpace_eq
    (cShapePA_def ▸ witnessPt_norm_le_300 (by norm_num) (by norm_num)) ⟨le_rfl, by norm_num⟩

/-- Target `P_B = (175, 20)` is not directly reachable from `P_A = (0, 0)` in `cShapeFree`. -/
theorem cShape_not_directlyReachable : ¬ DirectlyReachable cShapeFree cShapePA cShapePB := by
  intro h; have hm := directlyReachable_apply h ⟨by norm_num, by norm_num⟩ (t := 4 / 5)
  rw [cShapeFree_def, Set.mem_compl_iff, convexCombFrom_def, cShapePA_def, cShapePB_def,
    linear_comb_witnessPt, cShapeObst_mem_witnessPt] at hm
  exact hm ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by linarith,
    fun _ => by linarith⟩

/-- `((150, 10), (150, -10))` is an essential FTP pair enclosing `P_B = (175, 20)` in `cShapeFree`
via the open wedge `{Q | 130 < Q 0 ∧ Q 0 < 220 ∧ 160 < Q 0 + Q 1 ∧ 10 * Q 0 < 150 * Q 1 ∧
  Q 1 < 40}`. -/
theorem cShape_isEssentialFTPPair :
    IsEssentialFTPPair cShapeFree cShapePA cShapePB (witnessPt 150 10) (witnessPt 150 (-10))
      {P | IsStandardFTP cShapeFree cShapePA P} := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {Q | 130 < Q 0 ∧ Q 0 < 220 ∧ 160 < Q 0 + Q 1 ∧ 10 * Q 0 < 150 * Q 1 ∧ Q 1 < 40}
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 150 ≤ q 0 ∧ q 0 ≤ 200 ∧ 10 * q 0 ≤ 150 * q 1 ∧ q 1 ≤ 30}
  have hU : IsOpen U := (isOpen_gt0 130).inter ((isOpen_lt0 220).inter
    ((isOpen_lt continuous_const ((coord_continuous 0).add (coord_continuous 1))).inter
    ((isOpen_lt (continuous_const.mul (coord_continuous 0))
      (continuous_const.mul (coord_continuous 1))).inter (isOpen_lt1 40))))
  have hK : IsClosed K := (isClosed_le continuous_const (coord_continuous 0)).inter
    ((isClosed_le (coord_continuous 0) continuous_const).inter
    ((isClosed_le (continuous_const.mul (coord_continuous 0))
      (continuous_const.mul (coord_continuous 1))).inter
      (isClosed_le (coord_continuous 1) continuous_const)))
  have hsubK : U ∩ cShapeFree ⊆ K := fun Q ⟨hQU, hQF⟩ => by
    rw [cShapeFree_def, Set.mem_compl_iff, cShapeObst_def] at hQF
    exact ⟨by_contra fun _ => hQF ⟨by linarith [hQU.1], by linarith [hQU.2.1],
        by linarith [hQU.2.2.1], by linarith [hQU.2.2.2.2], fun _ => by linarith,
        fun _ => by linarith [hQU.2.2.1]⟩,
      by_contra fun _ => hQF ⟨by linarith, by linarith [hQU.2.1], by linarith [hQU.2.2.2.1],
        by linarith [hQU.2.2.2.2], fun _ => by linarith, fun _ => by linarith⟩,
      hQU.2.2.2.1.le,
      by_contra fun _ => hQF ⟨by linarith [hQU.1], by linarith [hQU.2.1],
        by linarith [hQU.2.1, hQU.2.2.1], by linarith [hQU.2.2.2.2], fun _ => by linarith,
        fun _ => by linarith⟩⟩
  have hbd : closure (U ∩ cShapeFree) ∩ (cShapeFree \ U) ⊆
      ftpBarrier cShapeFree cShapePA (witnessPt 150 10) ∪
        ftpBarrier cShapeFree cShapePA (witnessPt 150 (-10)) := by
    rintro q ⟨hq_cl, _, hq_notU⟩
    have hqK : q ∈ K := hK.closure_subset_iff.mpr hsubK hq_cl
    have hcol : q 1 * 150 = q 0 * 10 := by_contra fun hne => by
      have hlt : 10 * q 0 < 150 * q 1 := lt_of_le_of_ne hqK.2.2.1 fun h => hne (by linarith)
      exact hq_notU ⟨by linarith [hqK.1], by linarith [hqK.2.1], by linarith [hqK.1, hlt],
        hlt, by linarith [hqK.2.2.2]⟩
    exact Or.inl (mem_ftpBarrier_of_ray cShapePA_def (x := 150) (y := 10) (b := 4 / 3) (by norm_num)
      (fun t ht hle s hs h => by
        rw [cShapeObst_mem_witnessPt] at h
        have hst_le : s * t ≤ 4 / 3 := by nlinarith [hs.1, hs.2, ht, hle]
        rcases le_or_gt (s * t) 1 with _ | _
        · exact h.2.2.2.2.2 ⟨by nlinarith, by nlinarith, by nlinarith⟩
        · exact h.2.2.2.2.1 ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
      (fun t ht _ => not_mem_frontier_cShapeFree_of (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by rw [witnessPt_zero]; linarith, by rw [witnessPt_zero]; linarith,
         by rw [witnessPt_one]; linarith, by rw [witnessPt_one]; linarith⟩)))))
      (by linarith [hqK.1]) (by linarith [hqK.2.1]) hcol)
  refine isEssentialFTPPair_of_open_closure_subset cShape_standardFTPs.2.1 cShape_standardFTPs.2.2.1
    cShape_standardFTPs.2.1.directlyReachable cShape_standardFTPs.2.2.1.directlyReachable hU hbd
    ⟨by simp only [U, Set.mem_ofPred_eq, cShapePB_def, witnessPt_zero, witnessPt_one]; norm_num,
     by rw [cShapeFree_def, Set.mem_compl_iff, cShapePB_def, cShapeObst_mem_witnessPt]
        rintro ⟨_, _, _, _, h1, _⟩; exact h1 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
    fun P_k hPk h1 h2 => by
      rcases cShape_standardFTP_subset hPk with rfl | rfl | rfl | rfl
      · exact ⟨fun h => by have := (hK.closure_subset_iff.mpr hsubK (subset_closure h)).1
                           rw [witnessPt_zero] at this; norm_num at this,
          fun h => by have := (ftpBarrier_collinear_zero cShapePA_def h).2
                      rw [witnessPt_zero, witnessPt_one] at this; linarith,
          fun h => by have := (ftpBarrier_collinear_zero cShapePA_def h).2
                      rw [witnessPt_zero, witnessPt_one] at this; linarith⟩
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact ⟨fun h => by have := (hK.closure_subset_iff.mpr hsubK (subset_closure h)).1
                           rw [witnessPt_zero] at this; norm_num at this,
          fun h => by have := (ftpBarrier_collinear_zero cShapePA_def h).2
                      rw [witnessPt_zero, witnessPt_one] at this; linarith,
          fun h => by have := (ftpBarrier_collinear_zero cShapePA_def h).2
                      rw [witnessPt_zero, witnessPt_one] at this; linarith⟩

/-- Concrete 2-segment Cessna 172S glide `(0, 0) → (150, 10) → (175, 20)` bypassing `cShapeObst`. -/
noncomputable def cShapeBypassTrajectory :
    FeasibleTrajectory cessna172Params 0 cShapeContDTM cShapePA (-2000) cShapePB :=
  twoSegBypass_witnessPt cShapeObst cShapeContDTM cShapeContDTM_def cShapePA_def
    (xT := 150) (yT := 10) cShapePB_def (witnessPt_norm_le_300 (by norm_num) (by norm_num))
    (by rw [← cShapeFree_def]; exact cShape_standardFTPs.2.1.directlyReachable)
    (by rw [directlyReachable_def]; intro t ht
        rw [Set.mem_compl_iff, cShapePB_def, convexCombFrom_def, linear_comb_witnessPt,
          cShapeObst_mem_witnessPt]
        rintro ⟨_, _, _, _, h5, _⟩
        exact h5 ⟨by linarith [ht.1], by linarith [ht.2], by linarith [ht.1], by linarith [ht.2]⟩)
    (by norm_num) (by norm_num)

/-- Exact altitude-loss cost of `cShapeBypassTrajectory`. -/
theorem cShapeBypassTrajectory_cost :
    cShapeBypassTrajectory.cost =
      witnessZeroWindSlope * (Real.sqrt 22600 + Real.sqrt 725) := by
  have hc : cShapeBypassTrajectory.cost =
      witnessZeroWindSlope *
        (‖witnessPt 150 10 - cShapePA‖ + ‖cShapePB - witnessPt 150 10‖) :=
    twoSegBypass_cost cShapeObst cShapeContDTM cShapeContDTM_def _ _ _ _ _
  rw [hc, cShapePA_def, cShapePB_def, norm_sub_eq_sqrt, norm_sub_eq_sqrt]
  simp only [witnessPt_zero, witnessPt_one]
  rw [show (150 - 0 : ℝ) ^ 2 + (10 - 0) ^ 2 = 22600 by norm_num,
    show (175 - 150 : ℝ) ^ 2 + (20 - 10) ^ 2 = 725 by norm_num]

/-- `cShapeBypassTrajectory` is globally ALO (`IsALOTrajectory`) over `cShapeContDTM`. -/
theorem cShapeBypassTrajectory_isALO : IsALOTrajectory cShapeBypassTrajectory :=
  alo_two_seg_hit_box cShapeBypassTrajectory (a := 150) (b := 10) (c := 25) (d := 10) (y₂ := 50)
    cShapePA_def (by rw [cShapePB_def]; norm_num)
    (by rw [cShapeBypassTrajectory_cost, show (150 : ℝ) ^ 2 + 10 ^ 2 = 22600 by norm_num,
      show (25 : ℝ) ^ 2 + 10 ^ 2 = 725 by norm_num])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (150 : ℝ) ^ 2 + 10 ^ 2 = 22600 by norm_num,
          show (25 : ℝ) ^ 2 + 10 ^ 2 = 725 by norm_num]
        have h1 : Real.sqrt 22600 ≤ 151 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        have h2 : Real.sqrt 725 ≤ 27 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        have h3 : (158 : ℝ) ≤ Real.sqrt (150 ^ 2 + 50 ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
        have h4 : (39 : ℝ) ≤ Real.sqrt (25 ^ 2 + (50 - (10 + 10)) ^ 2) :=
          (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
        linarith)
    (fun R hx1 _ _ hy2 => by
      rw [cShapeContDTM_def]; split_ifs with hR
      · rfl
      · exact (hR (by rw [cShapeObst_def]; exact ⟨hx1, by linarith, by linarith, hy2,
          fun _ => by linarith, fun _ => by linarith⟩)).elim)

/-- Theorem 3 impossibility on `cShapeContDTM`: no ALO trajectory can begin with a
fixed-heading segment to the non-essential FTPs `(100, 50)` or `(100, -50)`. -/
theorem cShape_theorem3_nonEssential_impossible
    (γ : FeasibleTrajectory cessna172Params 0 cShapeContDTM cShapePA (-2000) cShapePB)
    (hALO : IsALOTrajectory γ) :
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 50) ∧
    ¬ HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 100 (-50)) :=
  witness_nonEssential_pair cShape_freeSpace_PA cShape_isEssentialFTPPair cShape_standardFTPs.1
    cShape_standardFTPs.2.2.2 (witnessPt_ne_of_zero (by norm_num))
    (witnessPt_ne_of_zero (by norm_num)) (witnessPt_ne_of_zero (by norm_num))
    (witnessPt_ne_of_zero (by norm_num)) γ hALO

/-- Local free-space Theorem 3 witness on `cShapeFree`. -/
theorem cShape_theorem3_localFreeSpace
    (γ : FreeSpaceTrajectory cessna172Params 0 cShapePA cShapePB)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ cShapeFree)
    (hmin : ∀ γ' : FreeSpaceTrajectory cessna172Params 0 cShapePA cShapePB,
      (∀ t ∈ Set.Icc 0 γ'.t_f, γ'.pos t ∈ cShapeFree) → γ.cost ≤ γ'.cost) :
    HasFixedHeadingFreeSpaceSegmentTo cessna172Params 0 γ (witnessPt 150 10) ∨
    HasFixedHeadingFreeSpaceSegmentTo cessna172Params 0 γ (witnessPt 150 (-10)) :=
  theorem3_localFreeSpace cessnaZeroWind_lt cShape_isNonPinchedPolygonal
    cShape_not_directlyReachable γ hγF hmin cShape_isEssentialFTPPair

/-- Full Cessna 172S Theorem 3 witness on `cShapeContDTM`. -/
theorem cShape_theorem3_tangentCountToObstacle :
    let FREE := cessna172Params.freeSpace 0 cShapeContDTM cShapePA (-2000)
    IsNonPinchedPolygonal FREE ∧ ¬ DirectlyReachable FREE cShapePA cShapePB ∧
    IsALOTrajectory cShapeBypassTrajectory ∧
    IsEssentialFTPPair FREE cShapePA cShapePB (witnessPt 150 10) (witnessPt 150 (-10))
      {P | IsStandardFTP FREE cShapePA P} ∧
    ∀ γ : FeasibleTrajectory cessna172Params 0 cShapeContDTM cShapePA (-2000) cShapePB,
      IsALOTrajectory γ →
        HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 150 10) ∨
        HasFixedHeadingSegmentTo cessna172Params 0 γ (witnessPt 150 (-10)) :=
  witness_theorem3_full cShape_freeSpace_PA cShape_isNonPinchedPolygonal
    cShape_not_directlyReachable cShapeBypassTrajectory_isALO cShape_isEssentialFTPPair

end Papers.arxiv_2304_06499
