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

public import Papers.arxiv_2310_04236.DistanceBalanced

/-!
# Construction of Distance-Balanced Merge Sequences and Pattern-Avoiding Twin-Width

Formalization of Theorem 7 (`thm:decomposition`, existence of distance-balanced merge sequences
for pattern-avoiding point sets), Theorem 4 (`thm:tw`, Guillemot–Marx twin-width bound
`O(c_π)`), Lemma 2 (`lem:canonical-grid-tww`, twin-width of canonical grid permutations), and
Corollary 1 of Berendsohn, Kozma, and Opler, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Coarsening Helper Lemmas for `IntervalPartition` -/

theorem IntervalPartition.memCell_mergeConsecutive_iff {s : ℕ} (P : IntervalPartition (s + 1))
    (j : Fin s) (x : Fin s) (t : ℝ) :
    (P.mergeConsecutive j).memCell x t ↔
      P.memCell (j.succ.succAbove x) t ∨
      (x = j ∧ P.memCell j.succ t) := by
  simp only [IntervalPartition.memCell_def, IntervalPartition.mergeConsecutive_bounds]
  by_cases hxj : x = j
  · subst hxj
    have h1 : x.succ.succAbove x = x.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      exact Fin.castSucc_lt_succ
    have h2 : x.castSucc.succ.succAbove x.castSucc = x.castSucc.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      exact Fin.lt_def.mpr (by simp)
    have h3 : x.castSucc.succ.succAbove x.succ = x.succ.succ := by
      rw [Fin.succAbove_of_le_castSucc]
      exact Fin.le_iff_val_le_val.mpr (by simp)
    rw [h1, h2, h3]
    have hmid' : P.bounds x.castSucc.succ = P.bounds x.succ.castSucc := rfl
    constructor
    · rintro ⟨hlow, hhigh⟩
      by_cases hle : t ≤ P.bounds x.castSucc.succ
      · left; exact ⟨hlow, hle⟩
      · push Not at hle
        right
        refine ⟨rfl, ?_, hhigh⟩
        have hne0 : x.succ.val ≠ 0 := by simp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
        rwa [← hmid']
    · rintro (⟨hlow, hle⟩ | ⟨_, hgt, hhigh⟩)
      · refine ⟨hlow, le_trans hle ?_⟩
        exact P.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
      · have hne0 : x.succ.val ≠ 0 := by simp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0] at hgt
        refine ⟨?_, hhigh⟩
        split_ifs with hx0
        · have h0le : P.bounds x.castSucc.castSucc ≤ P.bounds x.succ.castSucc :=
            P.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
          exact le_of_lt (lt_of_le_of_lt h0le hgt)
        · have h0lt : P.bounds x.castSucc.castSucc < P.bounds x.succ.castSucc :=
            P.strictMono (Fin.lt_def.mpr (by simp))
          exact lt_trans h0lt hgt
  · simp only [hxj, false_and, or_false]
    have hlt_or_gt : x < j ∨ j < x := lt_or_gt_of_ne hxj
    rcases hlt_or_gt with hlt | hgt
    · have h1 : j.succ.succAbove x = x.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      have h2 : j.castSucc.succ.succAbove x.castSucc = x.castSucc.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      have h3 : j.castSucc.succ.succAbove x.succ = x.succ.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      rw [h1, h2, h3]
      rfl
    · have h1 : j.succ.succAbove x = x.succ := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ]
      have h2 : j.castSucc.succ.succAbove x.castSucc = x.succ.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ, Fin.val_castSucc]
      have h3 : j.castSucc.succ.succAbove x.succ = x.succ.succ := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ]
      have hx0 : x.val ≠ 0 := by have := Fin.lt_def.mp hgt; omega
      have hsx0 : x.succ.val ≠ 0 := by simp
      rw [h1, h2, h3, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsx0]

theorem IntervalPartition.width_mergeConsecutive {s : ℕ} (P : IntervalPartition (s + 1))
    (j : Fin s) (x : Fin s) :
    (P.mergeConsecutive j).width x =
      if x = j then P.width j.castSucc + P.width j.succ
      else P.width (j.succ.succAbove x) := by
  simp only [IntervalPartition.width_def, IntervalPartition.mergeConsecutive_bounds]
  split_ifs with hxj
  · subst hxj
    have h1 : x.castSucc.succ.succAbove x.castSucc = x.castSucc.castSucc := by
      ext; simp [Fin.succAbove]
    have h2 : x.castSucc.succ.succAbove x.succ = x.succ.succ := by
      ext; simp [Fin.succAbove]
    rw [h1, h2]
    have hmid : P.bounds x.castSucc.succ = P.bounds x.succ.castSucc := rfl
    linarith
  · rcases lt_or_gt_of_ne hxj with hlt | hgt
    · have h1 : j.succ.succAbove x = x.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      have h2 : j.castSucc.succ.succAbove x.castSucc = x.castSucc.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      have h3 : j.castSucc.succ.succAbove x.succ = x.succ.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.val_castSucc]
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      rw [h1, h2, h3]
      rfl
    · have h1 : j.succ.succAbove x = x.succ := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ]
      have h2 : j.castSucc.succ.succAbove x.castSucc = x.succ.castSucc := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ, Fin.val_castSucc]
      have h3 : j.castSucc.succ.succAbove x.succ = x.succ.succ := by
        ext; simp only [Fin.succAbove]; split_ifs with hif
        · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega
        · simp only [Fin.val_succ]
      rw [h1, h2, h3]

/-! ### 2. Algorithmic State for Distance-Balanced Merge Sequences -/

/-- Intermediate state of the distance-balanced merge-sequence construction at step `m`
(`m = n - i` remaining rectangles). -/
structure StepState (P : Finset Point2) (t m : ℕ) where
  /-- Current rectangle family `ℛ_i`. -/
  fam : Finset AxisRect
  /-- Number of columns `p_i`. -/
  r : ℕ
  /-- Number of rows `q_i`. -/
  s : ℕ
  /-- Current `r × s` gridding `G_i`. -/
  G : UnitSquareGridding r s
  /-- Exact rectangle count `|ℛ_i| = m`. -/
  card_eq : fam.card = m
  /-- Positive rectangle count `1 ≤ m`. -/
  hm : 1 ≤ m
  /-- Positive column count `1 ≤ r`. -/
  hr : 1 ≤ r
  /-- Positive row count `1 ≤ s`. -/
  hs : 1 ≤ s
  /-- Partition of a subset of `P` into nonempty subsets whose bounding boxes form `fam`. -/
  part : Finset (Finset Point2)
  /-- `fam` is the image of `part` under `bboxOpt`. -/
  fam_eq : fam = part.image bboxOpt
  /-- Every cluster in `part` is a nonempty subset of `P`. -/
  part_ne : ∀ S ∈ part, S.Nonempty ∧ S ⊆ P
  /-- Clusters in `part` are pairwise disjoint. -/
  part_disj : (part : Set (Finset Point2)).PairwiseDisjoint id
  /-- Invariant `(i)`: every rectangle lies inside a single cell of `G`. -/
  in_cell : ∀ R ∈ fam, ∃ x : Fin r, ∃ y : Fin s, G.rectInCell x y R
  /-- Invariant `(ii)` (columns): each column contains at most `t` rectangles. -/
  col_le : ∀ x : Fin r, (fam.filter fun R ↦ ∃ y : Fin s, G.rectInCell x y R).card ≤ t
  /-- Invariant `(ii)` (rows): each row contains at most `t` rectangles. -/
  row_le : ∀ y : Fin s, (fam.filter fun R ↦ ∃ x : Fin r, G.rectInCell x y R).card ≤ t
  /-- Invariant `(iii)` (columns): two consecutive non-wide columns contain `> t` rectangles. -/
  col_pair_gt : ∀ (j : ℕ) (hj : j + 1 < r),
    ¬ G.IsWideCol ⟨j, Nat.lt_of_succ_lt hj⟩ → ¬ G.IsWideCol ⟨j + 1, hj⟩ →
    t < (fam.filter fun R ↦
      ∃ y : Fin s, G.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ y R ∨
        G.rectInCell ⟨j + 1, hj⟩ y R).card
  /-- Invariant `(iii)` (rows): two consecutive non-tall rows contain `> t` rectangles. -/
  row_pair_gt : ∀ (j : ℕ) (hj : j + 1 < s),
    ¬ G.IsTallRow ⟨j, Nat.lt_of_succ_lt hj⟩ → ¬ G.IsTallRow ⟨j + 1, hj⟩ →
    t < (fam.filter fun R ↦
      ∃ x : Fin r, G.rectInCell x ⟨j, Nat.lt_of_succ_lt hj⟩ R ∨
        G.rectInCell x ⟨j + 1, hj⟩ R).card
  /-- Size invariant: every rectangle has `width ≤ 20 / r` and `height ≤ 20 / s`. -/
  size_le : ∀ R ∈ fam, R.width ≤ (20 : ℝ) / (r : ℝ) ∧ R.height ≤ (20 : ℝ) / (s : ℝ)
  /-- Super-wide column bound: columns of width `> 40 / r` contain at most `t` points of `P`. -/
  super_col : ∀ x : Fin r, (40 : ℝ) / (r : ℝ) < G.cols.width x →
    (P.filter fun pt ↦ G.cols.memCell x (xCoord pt)).card ≤ t
  /-- Super-tall row bound: rows of height `> 40 / s` contain at most `t` points of `P`. -/
  super_row : ∀ y : Fin s, (40 : ℝ) / (s : ℝ) < G.rows.width y →
    (P.filter fun pt ↦ G.rows.memCell y (yCoord pt)).card ≤ t

theorem StepState.is_bbox {P : Finset Point2} {t m : ℕ} (st : StepState P t m)
    {R : AxisRect} (hR : R ∈ st.fam) :
    ∃ S : Finset Point2, ∃ hSne : S.Nonempty, S ⊆ P ∧ R = AxisRect.bbox S hSne := by
  classical
  rw [st.fam_eq] at hR
  rcases Finset.mem_image.mp hR with ⟨S, hS, rfl⟩
  rcases st.part_ne S hS with ⟨hSne, hSP⟩
  exact ⟨S, hSne, hSP, bboxOpt_of_nonempty hSne⟩

/-- Initial state at `i = 0` (`m = P.card`, `ℛ_1 = P.image AxisRect.singleton`). -/
theorem stepState_init {P : Finset Point2} (hP : InGeneralPosition P)
    (hP01 : ∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1)
    (hPne : P.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    ∃ st : StepState P t P.card, st.fam = P.image AxisRect.singleton := by
  classical
  have hn : 1 ≤ P.card := hPne.card_pos
  have hx_card : (P.image xCoord).card = P.card :=
    Finset.card_image_of_injOn fun a ha b hb h ↦ hP.xCoord_inj ha hb h
  have hy_card : (P.image yCoord).card = P.card :=
    Finset.card_image_of_injOn fun a ha b hb h ↦ hP.yCoord_inj ha hb h
  let isoX : Fin P.card ≃o (P.image xCoord) := (P.image xCoord).orderIsoOfFin hx_card
  let isoY : Fin P.card ≃o (P.image yCoord) := (P.image yCoord).orderIsoOfFin hy_card
  let xs : Fin P.card → ℝ := fun i ↦ (isoX i).val
  let ys : Fin P.card → ℝ := fun i ↦ (isoY i).val
  have hxs_mono : StrictMono xs := fun i j hij ↦ isoX.lt_iff_lt.mpr hij
  have hys_mono : StrictMono ys := fun i j hij ↦ isoY.lt_iff_lt.mpr hij
  have hxs_mem : ∀ i : Fin P.card, ∃ p ∈ P, xCoord p = xs i := by
    intro i
    simpa [xs] using Finset.mem_image.mp (isoX i).2
  have hys_mem : ∀ i : Fin P.card, ∃ p ∈ P, yCoord p = ys i := by
    intro i
    simpa [ys] using Finset.mem_image.mp (isoY i).2
  have hx0 : 0 ≤ xs ⟨0, hn⟩ := by
    rcases hxs_mem ⟨0, hn⟩ with ⟨p, hp, hpx⟩
    rw [← hpx]; exact (hP01 p hp).1.1
  have hx1 : xs ⟨P.card - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 1 := by
    rcases hxs_mem ⟨P.card - 1, Nat.sub_lt hn Nat.one_pos⟩ with ⟨p, hp, hpx⟩
    rw [← hpx]; exact (hP01 p hp).1.2
  have hy0 : 0 ≤ ys ⟨0, hn⟩ := by
    rcases hys_mem ⟨0, hn⟩ with ⟨p, hp, hpy⟩
    rw [← hpy]; exact (hP01 p hp).2.1
  have hy1 : ys ⟨P.card - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 1 := by
    rcases hys_mem ⟨P.card - 1, Nat.sub_lt hn Nat.one_pos⟩ with ⟨p, hp, hpy⟩
    rw [← hpy]; exact (hP01 p hp).2.2
  set s := (P.card + t - 1) / t
  rcases exists_initial_intervalPartition hn ht xs hxs_mono hx0 hx1 with
    ⟨hs, cols, hcols_le, hcols_pair⟩
  rcases exists_initial_intervalPartition hn ht ys hys_mono hy0 hy1 with
    ⟨_, rows, hrows_le, hrows_pair⟩
  let G : UnitSquareGridding s s := ⟨cols, rows⟩
  have hsing_inj : Set.InjOn AxisRect.singleton (P : Set Point2) :=
    fun p _ q _ h ↦ AxisRect.singleton_inj.mp h
  have hcol_pt_le : ∀ x : Fin s, (P.filter fun pt ↦ cols.memCell x (xCoord pt)).card ≤ t := by
    intro x
    let idxOf : Point2 → Fin P.card := fun pt ↦
      if h : pt ∈ P then isoX.symm ⟨xCoord pt, Finset.mem_image_of_mem xCoord h⟩
      else ⟨0, hn⟩
    calc (P.filter fun pt ↦ cols.memCell x (xCoord pt)).card
      _ ≤ (Finset.univ.filter fun i : Fin P.card ↦ cols.memCell x (xs i)).card := by
          refine Finset.card_le_card_of_injOn idxOf ?_ ?_
          · intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hptP, hpt_cell⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hxs_eq : xs (idxOf pt) = xCoord pt := by
              simp only [idxOf, hptP, ↓reduceDIte, xs, OrderIso.apply_symm_apply]
            rwa [hxs_eq]
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp₁P := (Finset.mem_filter.mp hp₁).1
            have hp₂P := (Finset.mem_filter.mp hp₂).1
            simp only [idxOf, hp₁P, hp₂P, ↓reduceDIte] at heq
            have hval := congrArg (fun u : Fin P.card ↦ (isoX u).val) heq
            simp only [OrderIso.apply_symm_apply] at hval
            exact hP.xCoord_inj hp₁P hp₂P hval
      _ ≤ t := hcols_le x
  have hrow_pt_le : ∀ y : Fin s, (P.filter fun pt ↦ rows.memCell y (yCoord pt)).card ≤ t := by
    intro y
    let idxOf : Point2 → Fin P.card := fun pt ↦
      if h : pt ∈ P then isoY.symm ⟨yCoord pt, Finset.mem_image_of_mem yCoord h⟩
      else ⟨0, hn⟩
    calc (P.filter fun pt ↦ rows.memCell y (yCoord pt)).card
      _ ≤ (Finset.univ.filter fun i : Fin P.card ↦ rows.memCell y (ys i)).card := by
          refine Finset.card_le_card_of_injOn idxOf ?_ ?_
          · intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hptP, hpt_cell⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hys_eq : ys (idxOf pt) = yCoord pt := by
              simp only [idxOf, hptP, ↓reduceDIte, ys, OrderIso.apply_symm_apply]
            rwa [hys_eq]
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp₁P := (Finset.mem_filter.mp hp₁).1
            have hp₂P := (Finset.mem_filter.mp hp₂).1
            simp only [idxOf, hp₁P, hp₂P, ↓reduceDIte] at heq
            have hval := congrArg (fun u : Fin P.card ↦ (isoY u).val) heq
            simp only [OrderIso.apply_symm_apply] at hval
            exact hP.yCoord_inj hp₁P hp₂P hval
      _ ≤ t := hrows_le y
  refine ⟨{
    fam := P.image AxisRect.singleton
    r := s
    s := s
    G := G
    card_eq := Finset.card_image_of_injOn hsing_inj
    hm := hn
    hr := hs
    hs := hs
    part := P.image singleton
    fam_eq := by
      ext R
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨{p}, ⟨p, hp, rfl⟩, bboxOpt_singleton p⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, (bboxOpt_singleton p).symm⟩
    part_ne := by
      rintro S hS
      rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
      exact ⟨Finset.singleton_nonempty p, Finset.singleton_subset_iff.mpr hp⟩
    part_disj := by
      intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨q, _, rfl⟩
      exact Finset.disjoint_singleton.mpr fun hpq ↦ hAB (congrArg singleton hpq)
    in_cell := by
      rintro R hR
      rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      rcases hP01 p hp with ⟨hx01, hy01⟩
      refine ⟨cols.cellOf hx01.1 hx01.2, rows.cellOf hy01.1 hy01.2, ?_⟩
      simp only [UnitSquareGridding.rectInCell_def, G, AxisRect.singleton_def]
      exact ⟨cols.memCell_cellOf hx01.1 hx01.2, cols.memCell_cellOf hx01.1 hx01.2,
        rows.memCell_cellOf hy01.1 hy01.2, rows.memCell_cellOf hy01.1 hy01.2⟩
    col_le := fun x ↦ by
      calc ((P.image AxisRect.singleton).filter fun R ↦
            ∃ y : Fin s, G.rectInCell x y R).card
        _ ≤ (P.filter fun pt ↦ cols.memCell x (xCoord pt)).card := by
            refine Finset.card_le_card_of_injOn (fun R ↦ mkPoint2 R.xMin R.yMin) ?_ ?_
            · rintro R hR
              rcases Finset.mem_filter.mp hR with ⟨hRimg, y, hxy⟩
              rcases Finset.mem_image.mp hRimg with ⟨p, hp, rfl⟩
              dsimp only
              have hp_eq : mkPoint2 (AxisRect.singleton p).xMin (AxisRect.singleton p).yMin = p :=
                mkPoint2_xCoord_yCoord p
              rw [hp_eq]
              exact Finset.mem_filter.mpr ⟨hp, hxy.1⟩
            · intro R₁ hR₁ R₂ hR₂ heq
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hR₁).1 with ⟨p₁, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hR₂).1 with ⟨p₂, _, rfl⟩
              simp only [AxisRect.singleton_def, mkPoint2_xCoord_yCoord] at heq
              rw [heq]
        _ ≤ t := hcol_pt_le x
    row_le := fun y ↦ by
      calc ((P.image AxisRect.singleton).filter fun R ↦
            ∃ x : Fin s, G.rectInCell x y R).card
        _ ≤ (P.filter fun pt ↦ rows.memCell y (yCoord pt)).card := by
            refine Finset.card_le_card_of_injOn (fun R ↦ mkPoint2 R.xMin R.yMin) ?_ ?_
            · rintro R hR
              rcases Finset.mem_filter.mp hR with ⟨hRimg, x, hxy⟩
              rcases Finset.mem_image.mp hRimg with ⟨p, hp, rfl⟩
              dsimp only
              have hp_eq : mkPoint2 (AxisRect.singleton p).xMin (AxisRect.singleton p).yMin = p :=
                mkPoint2_xCoord_yCoord p
              rw [hp_eq]
              exact Finset.mem_filter.mpr ⟨hp, hxy.2.2.1⟩
            · intro R₁ hR₁ R₂ hR₂ heq
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hR₁).1 with ⟨p₁, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hR₂).1 with ⟨p₂, _, rfl⟩
              simp only [AxisRect.singleton_def, mkPoint2_xCoord_yCoord] at heq
              rw [heq]
        _ ≤ t := hrow_pt_le y
    col_pair_gt := fun j hj _ _ ↦ by
      calc t
        _ < (Finset.univ.filter fun i : Fin P.card ↦
              cols.memCell ⟨j, Nat.lt_of_succ_lt hj⟩ (xs i) ∨
              cols.memCell ⟨j + 1, hj⟩ (xs i)).card := hcols_pair j hj
        _ ≤ ((P.image AxisRect.singleton).filter fun R ↦
              ∃ y : Fin s, G.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ y R ∨
                G.rectInCell ⟨j + 1, hj⟩ y R).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin P.card ↦ AxisRect.singleton
                (Classical.choose (hxs_mem i))) ?_ ?_
            · intro i hi
              have hspec := Classical.choose_spec (hxs_mem i)
              have hcell := (Finset.mem_filter.mp hi).2
              rw [← hspec.2] at hcell
              rcases hP01 _ hspec.1 with ⟨hx01, hy01⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hspec.1,
                rows.cellOf hy01.1 hy01.2, ?_⟩
              rcases hcell with hc1 | hc2
              · left
                exact ⟨hc1, hc1, rows.memCell_cellOf hy01.1 hy01.2,
                  rows.memCell_cellOf hy01.1 hy01.2⟩
              · right
                exact ⟨hc2, hc2, rows.memCell_cellOf hy01.1 hy01.2,
                  rows.memCell_cellOf hy01.1 hy01.2⟩
            · intro i₁ _ i₂ _ heq
              have hpt_eq := AxisRect.singleton_inj.mp heq
              have h1 := (Classical.choose_spec (hxs_mem i₁)).2
              have h2 := (Classical.choose_spec (hxs_mem i₂)).2
              have hxs_eq : xs i₁ = xs i₂ := by rw [← h1, ← h2, hpt_eq]
              exact hxs_mono.injective hxs_eq
    row_pair_gt := fun j hj _ _ ↦ by
      calc t
        _ < (Finset.univ.filter fun i : Fin P.card ↦
              rows.memCell ⟨j, Nat.lt_of_succ_lt hj⟩ (ys i) ∨
              rows.memCell ⟨j + 1, hj⟩ (ys i)).card := hrows_pair j hj
        _ ≤ ((P.image AxisRect.singleton).filter fun R ↦
              ∃ x : Fin s, G.rectInCell x ⟨j, Nat.lt_of_succ_lt hj⟩ R ∨
                G.rectInCell x ⟨j + 1, hj⟩ R).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin P.card ↦ AxisRect.singleton
                (Classical.choose (hys_mem i))) ?_ ?_
            · intro i hi
              have hspec := Classical.choose_spec (hys_mem i)
              have hcell := (Finset.mem_filter.mp hi).2
              rw [← hspec.2] at hcell
              rcases hP01 _ hspec.1 with ⟨hx01, hy01⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hspec.1,
                cols.cellOf hx01.1 hx01.2, ?_⟩
              rcases hcell with hc1 | hc2
              · left
                exact ⟨cols.memCell_cellOf hx01.1 hx01.2,
                  cols.memCell_cellOf hx01.1 hx01.2, hc1, hc1⟩
              · right
                exact ⟨cols.memCell_cellOf hx01.1 hx01.2,
                  cols.memCell_cellOf hx01.1 hx01.2, hc2, hc2⟩
            · intro i₁ _ i₂ _ heq
              have hpt_eq := AxisRect.singleton_inj.mp heq
              have h1 := (Classical.choose_spec (hys_mem i₁)).2
              have h2 := (Classical.choose_spec (hys_mem i₂)).2
              have hys_eq : ys i₁ = ys i₂ := by rw [← h1, ← h2, hpt_eq]
              exact hys_mono.injective hys_eq
    size_le := by
      rintro R hR
      rcases Finset.mem_image.mp hR with ⟨p, _, rfl⟩
      simp only [AxisRect.width_def, AxisRect.height_def, AxisRect.singleton_def, sub_self]
      exact ⟨by positivity, by positivity⟩
    super_col := fun x _ ↦ hcol_pt_le x
    super_row := fun y _ ↦ hrow_pt_le y
  }, rfl⟩

/-- Repeatedly coarsen a gridding by merging consecutive non-wide columns or consecutive non-tall
rows whose combined rectangle count is `≤ t`, preserving all invariants of `StepState` except
`col_pair_gt`/`row_pair_gt` and restoring both upon termination. -/
theorem stepState_coarsen {P : Finset Point2} {t m : ℕ}
    (fam : Finset AxisRect) (part : Finset (Finset Point2)) (r₀ s₀ : ℕ)
    (G₀ : UnitSquareGridding r₀ s₀)
    (hcard : fam.card = m) (hm : 1 ≤ m) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    (hfam_eq : fam = part.image bboxOpt)
    (hpart_ne : ∀ S ∈ part, S.Nonempty ∧ S ⊆ P)
    (hpart_disj : (part : Set (Finset Point2)).PairwiseDisjoint id)
    (hin_cell : ∀ R ∈ fam, ∃ x : Fin r₀, ∃ y : Fin s₀, G₀.rectInCell x y R)
    (hcol_le : ∀ x : Fin r₀, (fam.filter fun R ↦ ∃ y : Fin s₀, G₀.rectInCell x y R).card ≤ t)
    (hrow_le : ∀ y : Fin s₀, (fam.filter fun R ↦ ∃ x : Fin r₀, G₀.rectInCell x y R).card ≤ t)
    (hsize_le : ∀ R ∈ fam, R.width ≤ (20 : ℝ) / (r₀ : ℝ) ∧ R.height ≤ (20 : ℝ) / (s₀ : ℝ))
    (hsuper_col : ∀ x : Fin r₀, (40 : ℝ) / (r₀ : ℝ) < G₀.cols.width x →
      (P.filter fun pt ↦ G₀.cols.memCell x (xCoord pt)).card ≤ t)
    (hsuper_row : ∀ y : Fin s₀, (40 : ℝ) / (s₀ : ℝ) < G₀.rows.width y →
      (P.filter fun pt ↦ G₀.rows.memCell y (yCoord pt)).card ≤ t) :
    ∃ st : StepState P t m, st.fam = fam := by
  classical
  suffices hrec : ∀ (N r s : ℕ) (G : UnitSquareGridding r s),
      r + s ≤ N → 1 ≤ r → 1 ≤ s →
      (∀ R ∈ fam, ∃ x : Fin r, ∃ y : Fin s, G.rectInCell x y R) →
      (∀ x : Fin r, (fam.filter fun R ↦ ∃ y : Fin s, G.rectInCell x y R).card ≤ t) →
      (∀ y : Fin s, (fam.filter fun R ↦ ∃ x : Fin r, G.rectInCell x y R).card ≤ t) →
      (∀ R ∈ fam, R.width ≤ (20 : ℝ) / (r : ℝ) ∧ R.height ≤ (20 : ℝ) / (s : ℝ)) →
      (∀ x : Fin r, (40 : ℝ) / (r : ℝ) < G.cols.width x →
        (P.filter fun pt ↦ G.cols.memCell x (xCoord pt)).card ≤ t) →
      (∀ y : Fin s, (40 : ℝ) / (s : ℝ) < G.rows.width y →
        (P.filter fun pt ↦ G.rows.memCell y (yCoord pt)).card ≤ t) →
      ∃ st : StepState P t m, st.fam = fam from
    hrec (r₀ + s₀) r₀ s₀ G₀ le_rfl hr₀ hs₀ hin_cell hcol_le hrow_le hsize_le hsuper_col hsuper_row
  intro N
  induction N with
  | zero =>
    intro r _ _ _ hr _
    omega
  | succ N ih =>
    intro r s G hN hr hs hin hcol hrow hsz hsc hsr
    by_cases hbadC : ∃ (j : ℕ) (hj : j + 1 < r),
        ¬ G.IsWideCol ⟨j, Nat.lt_of_succ_lt hj⟩ ∧ ¬ G.IsWideCol ⟨j + 1, hj⟩ ∧
        (fam.filter fun R ↦
          ∃ y : Fin s, G.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ y R ∨
            G.rectInCell ⟨j + 1, hj⟩ y R).card ≤ t
    · rcases hbadC with ⟨j, hj, hnw1, hnw2, hpair_le⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr_eq⟩
      subst hr_eq
      have hr'_pos : 1 ≤ r' := by omega
      let jfin : Fin r' := ⟨j, Nat.lt_succ_iff.mp hj⟩
      let G' : UnitSquareGridding r' s := ⟨G.cols.mergeConsecutive jfin, G.rows⟩
      have hcell_merge : ∀ (x : Fin r') (y : Fin s) (R : AxisRect), R ∈ fam →
          (G'.rectInCell x y R ↔
            G.rectInCell (jfin.succ.succAbove x) y R ∨
              (x = jfin ∧ G.rectInCell jfin.succ y R)) := by
        intro x y R hR
        rcases hin R hR with ⟨x₀, _, hxy₀⟩
        simp only [UnitSquareGridding.rectInCell_def, G',
          IntervalPartition.memCell_mergeConsecutive_iff]
        constructor
        · rintro ⟨h1 | ⟨hxj, h1⟩, h2 | ⟨hxj, h2⟩, h3, h4⟩
          · left; exact ⟨h1, h2, h3, h4⟩
          · exfalso
            have hx1 := G.cols.unique_of_memCell hxy₀.1 h1
            have hx2 := G.cols.unique_of_memCell hxy₀.2.1 h2
            exact Fin.succAbove_ne jfin.succ x (hx1.symm.trans hx2)
          · exfalso
            have hx1 := G.cols.unique_of_memCell hxy₀.1 h1
            have hx2 := G.cols.unique_of_memCell hxy₀.2.1 h2
            exact Fin.succAbove_ne jfin.succ x (hx2.symm.trans hx1)
          · right; exact ⟨hxj, h1, h2, h3, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨hxj, h1, h2, h3, h4⟩)
          · exact ⟨Or.inl h1, Or.inl h2, h3, h4⟩
          · exact ⟨Or.inr ⟨hxj, h1⟩, Or.inr ⟨hxj, h2⟩, h3, h4⟩
      refine ih r' s G' (by omega) hr'_pos hs ?_ ?_ ?_ ?_ ?_ ?_
      · intro R hR
        rcases hin R hR with ⟨x₀, y₀, hxy₀⟩
        by_cases hx₀ : x₀ = jfin.succ
        · subst hx₀
          exact ⟨jfin, y₀, (hcell_merge jfin y₀ R hR).mpr (Or.inr ⟨rfl, hxy₀⟩)⟩
        · rcases Fin.exists_succAbove_eq hx₀ with ⟨x, rfl⟩
          exact ⟨x, y₀, (hcell_merge x y₀ R hR).mpr (Or.inl hxy₀)⟩
      · intro x
        by_cases hxj : x = jfin
        · rw [hxj]
          have hsub : (fam.filter fun R ↦ ∃ y : Fin s, G'.rectInCell jfin y R) ⊆
              (fam.filter fun R ↦
                ∃ y : Fin s, G.rectInCell ⟨j, Nat.lt_of_succ_lt hj⟩ y R ∨
                  G.rectInCell ⟨j + 1, hj⟩ y R) := by
            intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRfam, y, hy⟩
            refine Finset.mem_filter.mpr ⟨hRfam, y, ?_⟩
            rcases (hcell_merge jfin y R hRfam).mp hy with h1 | ⟨_, h2⟩
            · left
              have hidx : jfin.succ.succAbove jfin = ⟨j, Nat.lt_of_succ_lt hj⟩ := by
                ext; simp [Fin.succAbove]; rfl
              rwa [hidx] at h1
            · right; exact h2
          exact le_trans (Finset.card_le_card hsub) hpair_le
        · have hsub : (fam.filter fun R ↦ ∃ y : Fin s, G'.rectInCell x y R) ⊆
              (fam.filter fun R ↦ ∃ y : Fin s, G.rectInCell (jfin.succ.succAbove x) y R) := by
            intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRfam, y, hy⟩
            refine Finset.mem_filter.mpr ⟨hRfam, y, ?_⟩
            rcases (hcell_merge x y R hRfam).mp hy with h1 | ⟨hxj', _⟩
            · exact h1
            · exact absurd hxj' hxj
          exact le_trans (Finset.card_le_card hsub) (hcol (jfin.succ.succAbove x))
      · intro y
        have hsub : (fam.filter fun R ↦ ∃ x : Fin r', G'.rectInCell x y R) ⊆
            (fam.filter fun R ↦ ∃ x₀ : Fin (r' + 1), G.rectInCell x₀ y R) := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRfam, x, hx⟩
          refine Finset.mem_filter.mpr ⟨hRfam, ?_⟩
          rcases (hcell_merge x y R hRfam).mp hx with h1 | ⟨_, h2⟩
          · exact ⟨jfin.succ.succAbove x, h1⟩
          · exact ⟨jfin.succ, h2⟩
        exact le_trans (Finset.card_le_card hsub) (hrow y)
      · intro R hR
        rcases hsz R hR with ⟨hw, hh⟩
        refine ⟨le_trans hw ?_, hh⟩
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.le_succ r')
      · intro x hx
        rw [IntervalPartition.width_mergeConsecutive] at hx
        split_ifs at hx with hxj
        · exfalso
          simp only [UnitSquareGridding.IsWideCol_def, not_lt] at hnw1 hnw2
          have hsum_le : G.cols.width jfin.castSucc + G.cols.width jfin.succ ≤
              (40 : ℝ) / ((r'.succ : ℕ) : ℝ) := by
            have h1 : G.cols.width jfin.castSucc ≤ (20 : ℝ) / ((r'.succ : ℕ) : ℝ) := hnw1
            have h2 : G.cols.width jfin.succ ≤ (20 : ℝ) / ((r'.succ : ℕ) : ℝ) := hnw2
            linarith [show (20 : ℝ) / ((r'.succ : ℕ) : ℝ) + (20 : ℝ) / ((r'.succ : ℕ) : ℝ) =
              (40 : ℝ) / ((r'.succ : ℕ) : ℝ) by ring]
          have h40 : (40 : ℝ) / ((r'.succ : ℕ) : ℝ) ≤ (40 : ℝ) / (r' : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by exact_mod_cast Nat.le_succ r')
          linarith
        · have h40 : (40 : ℝ) / ((r'.succ : ℕ) : ℝ) ≤ (40 : ℝ) / (r' : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by exact_mod_cast Nat.le_succ r')
          have hsub : (P.filter fun pt ↦ G'.cols.memCell x (xCoord pt)) ⊆
              (P.filter fun pt ↦ G.cols.memCell (jfin.succ.succAbove x) (xCoord pt)) := by
            intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hptP, hptC⟩
            refine Finset.mem_filter.mpr ⟨hptP, ?_⟩
            rw [IntervalPartition.memCell_mergeConsecutive_iff] at hptC
            rcases hptC with h1 | ⟨hxj', _⟩
            · exact h1
            · exact absurd hxj' hxj
          exact le_trans (Finset.card_le_card hsub)
            (hsc (jfin.succ.succAbove x) (lt_of_le_of_lt h40 hx))
      · exact hsr
    · by_cases hbadR : ∃ (j : ℕ) (hj : j + 1 < s),
          ¬ G.IsTallRow ⟨j, Nat.lt_of_succ_lt hj⟩ ∧ ¬ G.IsTallRow ⟨j + 1, hj⟩ ∧
          (fam.filter fun R ↦
            ∃ x : Fin r, G.rectInCell x ⟨j, Nat.lt_of_succ_lt hj⟩ R ∨
              G.rectInCell x ⟨j + 1, hj⟩ R).card ≤ t
      · rcases hbadR with ⟨j, hj, hnt1, hnt2, hpair_le⟩
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', hs_eq⟩
        subst hs_eq
        have hs'_pos : 1 ≤ s' := by omega
        let jfin : Fin s' := ⟨j, Nat.lt_succ_iff.mp hj⟩
        let G' : UnitSquareGridding r s' := ⟨G.cols, G.rows.mergeConsecutive jfin⟩
        have hcell_merge : ∀ (x : Fin r) (y : Fin s') (R : AxisRect), R ∈ fam →
            (G'.rectInCell x y R ↔
              G.rectInCell x (jfin.succ.succAbove y) R ∨
                (y = jfin ∧ G.rectInCell x jfin.succ R)) := by
          intro x y R hR
          rcases hin R hR with ⟨_, y₀, hxy₀⟩
          simp only [UnitSquareGridding.rectInCell_def, G',
            IntervalPartition.memCell_mergeConsecutive_iff]
          constructor
          · rintro ⟨h1, h2, h3 | ⟨hyj, h3⟩, h4 | ⟨hyj, h4⟩⟩
            · left; exact ⟨h1, h2, h3, h4⟩
            · exfalso
              have hy1 := G.rows.unique_of_memCell hxy₀.2.2.1 h3
              have hy2 := G.rows.unique_of_memCell hxy₀.2.2.2 h4
              exact Fin.succAbove_ne jfin.succ y (hy1.symm.trans hy2)
            · exfalso
              have hy1 := G.rows.unique_of_memCell hxy₀.2.2.1 h3
              have hy2 := G.rows.unique_of_memCell hxy₀.2.2.2 h4
              exact Fin.succAbove_ne jfin.succ y (hy2.symm.trans hy1)
            · right; exact ⟨hyj, h1, h2, h3, h4⟩
          · rintro (⟨h1, h2, h3, h4⟩ | ⟨hyj, h1, h2, h3, h4⟩)
            · exact ⟨h1, h2, Or.inl h3, Or.inl h4⟩
            · exact ⟨h1, h2, Or.inr ⟨hyj, h3⟩, Or.inr ⟨hyj, h4⟩⟩
        refine ih r s' G' (by omega) hr hs'_pos ?_ ?_ ?_ ?_ ?_ ?_
        · intro R hR
          rcases hin R hR with ⟨x₀, y₀, hxy₀⟩
          by_cases hy₀ : y₀ = jfin.succ
          · subst hy₀
            exact ⟨x₀, jfin, (hcell_merge x₀ jfin R hR).mpr (Or.inr ⟨rfl, hxy₀⟩)⟩
          · rcases Fin.exists_succAbove_eq hy₀ with ⟨y, rfl⟩
            exact ⟨x₀, y, (hcell_merge x₀ y R hR).mpr (Or.inl hxy₀)⟩
        · intro x
          have hsub : (fam.filter fun R ↦ ∃ y : Fin s', G'.rectInCell x y R) ⊆
              (fam.filter fun R ↦ ∃ y₀ : Fin (s' + 1), G.rectInCell x y₀ R) := by
            intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRfam, y, hy⟩
            refine Finset.mem_filter.mpr ⟨hRfam, ?_⟩
            rcases (hcell_merge x y R hRfam).mp hy with h1 | ⟨_, h2⟩
            · exact ⟨jfin.succ.succAbove y, h1⟩
            · exact ⟨jfin.succ, h2⟩
          exact le_trans (Finset.card_le_card hsub) (hcol x)
        · intro y
          by_cases hyj : y = jfin
          · rw [hyj]
            have hsub : (fam.filter fun R ↦ ∃ x : Fin r, G'.rectInCell x jfin R) ⊆
                (fam.filter fun R ↦
                  ∃ x : Fin r, G.rectInCell x ⟨j, Nat.lt_of_succ_lt hj⟩ R ∨
                    G.rectInCell x ⟨j + 1, hj⟩ R) := by
              intro R hR
              rcases Finset.mem_filter.mp hR with ⟨hRfam, x, hx⟩
              refine Finset.mem_filter.mpr ⟨hRfam, x, ?_⟩
              rcases (hcell_merge x jfin R hRfam).mp hx with h1 | ⟨_, h2⟩
              · left
                have hidx : jfin.succ.succAbove jfin = ⟨j, Nat.lt_of_succ_lt hj⟩ := by
                  ext; simp [Fin.succAbove]; rfl
                rwa [hidx] at h1
              · right; exact h2
            exact le_trans (Finset.card_le_card hsub) hpair_le
          · have hsub : (fam.filter fun R ↦ ∃ x : Fin r, G'.rectInCell x y R) ⊆
                (fam.filter fun R ↦ ∃ x : Fin r, G.rectInCell x (jfin.succ.succAbove y) R) := by
              intro R hR
              rcases Finset.mem_filter.mp hR with ⟨hRfam, x, hx⟩
              refine Finset.mem_filter.mpr ⟨hRfam, x, ?_⟩
              rcases (hcell_merge x y R hRfam).mp hx with h1 | ⟨hyj', _⟩
              · exact h1
              · exact absurd hyj' hyj
            exact le_trans (Finset.card_le_card hsub) (hrow (jfin.succ.succAbove y))
        · intro R hR
          rcases hsz R hR with ⟨hw, hh⟩
          refine ⟨hw, le_trans hh ?_⟩
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by exact_mod_cast Nat.le_succ s')
        · exact hsc
        · intro y hy
          rw [IntervalPartition.width_mergeConsecutive] at hy
          split_ifs at hy with hyj
          · exfalso
            simp only [UnitSquareGridding.IsTallRow_def, not_lt] at hnt1 hnt2
            have hsum_le : G.rows.width jfin.castSucc + G.rows.width jfin.succ ≤
                (40 : ℝ) / ((s'.succ : ℕ) : ℝ) := by
              have h1 : G.rows.width jfin.castSucc ≤ (20 : ℝ) / ((s'.succ : ℕ) : ℝ) := hnt1
              have h2 : G.rows.width jfin.succ ≤ (20 : ℝ) / ((s'.succ : ℕ) : ℝ) := hnt2
              linarith [show (20 : ℝ) / ((s'.succ : ℕ) : ℝ) + (20 : ℝ) / ((s'.succ : ℕ) : ℝ) =
                (40 : ℝ) / ((s'.succ : ℕ) : ℝ) by ring]
            have h40 : (40 : ℝ) / ((s'.succ : ℕ) : ℝ) ≤ (40 : ℝ) / (s' : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (by exact_mod_cast Nat.le_succ s')
            linarith
          · have h40 : (40 : ℝ) / ((s'.succ : ℕ) : ℝ) ≤ (40 : ℝ) / (s' : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (by exact_mod_cast Nat.le_succ s')
            have hsub : (P.filter fun pt ↦ G'.rows.memCell y (yCoord pt)) ⊆
                (P.filter fun pt ↦ G.rows.memCell (jfin.succ.succAbove y) (yCoord pt)) := by
              intro pt hpt
              rcases Finset.mem_filter.mp hpt with ⟨hptP, hptR⟩
              refine Finset.mem_filter.mpr ⟨hptP, ?_⟩
              rw [IntervalPartition.memCell_mergeConsecutive_iff] at hptR
              rcases hptR with h1 | ⟨hyj', _⟩
              · exact h1
              · exact absurd hyj' hyj
            exact le_trans (Finset.card_le_card hsub)
              (hsr (jfin.succ.succAbove y) (lt_of_le_of_lt h40 hy))
      · push Not at hbadC hbadR
        exact ⟨{
          fam := fam, r := r, s := s, G := G,
          card_eq := hcard, hm := hm, hr := hr, hs := hs,
          part := part, fam_eq := hfam_eq, part_ne := hpart_ne, part_disj := hpart_disj,
          in_cell := hin, col_le := hcol, row_le := hrow,
          col_pair_gt := fun j hj h1 h2 ↦ hbadC j hj h1 h2,
          row_pair_gt := fun j hj h1 h2 ↦ hbadR j hj h1 h2,
          size_le := hsz, super_col := hsc, super_row := hsr
        }, rfl⟩

end Papers.arxiv_2310_04236
