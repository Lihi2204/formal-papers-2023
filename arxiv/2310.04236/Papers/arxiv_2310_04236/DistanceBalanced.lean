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

public import PaperLib.Combinatorics.Grid.MarcusTardos
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2310_04236.Basic
public import Papers.arxiv_2310_04236.TwinWidth
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Distance-Balanced Merge Sequences and Pattern-Avoiding Twin-Width

Formalization of Section 2.2 (rectangular Marcus–Tardos lemma and twin-width bounds) and Section 5
(distance-balanced merge sequences, logarithmic sum of merged bounding-box dimensions, and
balanced unit-square griddings) of Berendsohn, Kozma, and Opler, under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Rectangular Marcus–Tardos Containment -/

/-- Every `m × n` Boolean matrix with strictly more than `c_π · max(m, n)` `true` entries contains
the permutation pattern `π` (for `1 ≤ k`). -/
theorem matrixContains_of_furediHajnalLimit_lt {m n k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin m) (Fin n) Bool) (π : Equiv.Perm (Fin k))
    (h : π.furediHajnalLimit * (max m n : ℝ) < (M.countTrue : ℝ)) :
    MatrixContains M (permMatrix π) := by
  rcases M.containsPermPattern_of_furediHajnalLimit_lt hk π h with ⟨row, col, htrue⟩
  refine ⟨row, col, ?_⟩
  intro i j hij
  simp only [permMatrix_def, decide_eq_true_eq] at hij
  rw [hij]
  exact htrue j

/-! ### 2. Partitions of `[0, 1]` and Griddings of `[0, 1]^2` -/

private theorem fin_telescoping_sum (s : ℕ) (f : Fin (s + 1) → ℝ) :
    ∑ x : Fin s, (f x.succ - f x.castSucc) = f (Fin.last s) - f 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i ↦ f i.castSucc)
    have hcast : ∀ x : Fin s, f x.castSucc.succ - f x.castSucc.castSucc =
        f x.succ.castSucc - f x.castSucc.castSucc := fun _ ↦ rfl
    simp only [hcast] at h ⊢
    rw [h]
    have h1 : (Fin.last s).succ = Fin.last (s + 1) := rfl
    have h0 : Fin.castSucc (0 : Fin (s + 1)) = (0 : Fin (s + 1 + 1)) := rfl
    rw [h1, h0]
    ring

/-- A partition of `[0, 1]` into `s` consecutive non-degenerate intervals `[b_0, b_1], (b_1, b_2],
..., (b_{s-1}, b_s]` with `0 = b_0 < b_1 < ... < b_s = 1`. -/
structure IntervalPartition (s : ℕ) where
  /-- Strictly increasing boundary points `b_0 < b_1 < ... < b_s`. -/
  bounds : Fin (s + 1) → ℝ
  /-- Left endpoint is `0`. -/
  zero_eq : bounds 0 = 0
  /-- Right endpoint is `1`. -/
  last_eq : bounds (Fin.last s) = 1
  /-- Strict monotonicity of the boundary points. -/
  strictMono : StrictMono bounds

namespace IntervalPartition

/-- Length of the `x`-th interval (`x : Fin s`) in the partition. -/
def width {s : ℕ} (P : IntervalPartition s) (x : Fin s) : ℝ :=
  P.bounds x.succ - P.bounds x.castSucc

theorem width_def {s : ℕ} (P : IntervalPartition s) (x : Fin s) :
    P.width x = P.bounds x.succ - P.bounds x.castSucc := rfl

theorem width_pos {s : ℕ} (P : IntervalPartition s) (x : Fin s) : 0 < P.width x :=
  sub_pos.mpr (P.strictMono x.castSucc_lt_succ)

/-- Membership of a coordinate `t ∈ [0, 1]` in the `x`-th interval of `P`. -/
def memCell {s : ℕ} (P : IntervalPartition s) (x : Fin s) (t : ℝ) : Prop :=
  (if x.val = 0 then P.bounds x.castSucc ≤ t else P.bounds x.castSucc < t) ∧ t ≤ P.bounds x.succ

theorem memCell_def {s : ℕ} (P : IntervalPartition s) (x : Fin s) (t : ℝ) :
    P.memCell x t ↔
      (if x.val = 0 then P.bounds x.castSucc ≤ t else P.bounds x.castSucc < t) ∧
      t ≤ P.bounds x.succ := Iff.rfl

noncomputable instance instDecidablePredMemCell {s : ℕ} (P : IntervalPartition s) (x : Fin s) :
    DecidablePred (P.memCell x) :=
  fun _ ↦ Classical.propDecidable _

theorem memCell_bounds {s : ℕ} {P : IntervalPartition s} {x : Fin s} {t : ℝ}
    (ht : P.memCell x t) : P.bounds x.castSucc ≤ t ∧ t ≤ P.bounds x.succ := by
  refine ⟨?_, ht.2⟩
  have h1 := ht.1
  split_ifs at h1
  · exact h1
  · exact le_of_lt h1

theorem sum_width {s : ℕ} (P : IntervalPartition s) : ∑ x : Fin s, P.width x = 1 := by
  rw [show (∑ x : Fin s, P.width x) = ∑ x : Fin s, (P.bounds x.succ - P.bounds x.castSucc) from rfl,
    fin_telescoping_sum, P.last_eq, P.zero_eq, sub_zero]

theorem exists_unique_memCell {s : ℕ} (P : IntervalPartition s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∃! x : Fin s, P.memCell x t := by
  classical
  have hs : 1 ≤ s := by
    by_contra h0
    simp only [not_le, Nat.lt_one_iff] at h0
    subst h0
    have h01 : P.bounds 0 = P.bounds (Fin.last 0) := rfl
    rw [P.zero_eq, P.last_eq] at h01
    norm_num at h01
  have hex : ∃ j : ℕ, ∃ hj : j < s, t ≤ P.bounds ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
    refine ⟨s - 1, Nat.sub_lt hs Nat.one_pos, ?_⟩
    have hidx : (⟨s - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hs Nat.one_pos)⟩ : Fin (s + 1)) =
        Fin.last s := by ext; simp; omega
    rw [hidx, P.last_eq]
    exact ht1
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  rcases hj_spec with ⟨hj_lt, hj_le⟩
  let x : Fin s := ⟨j, hj_lt⟩
  have hx_mem : P.memCell x t := by
    refine ⟨?_, hj_le⟩
    split_ifs with hj0
    · have hidx : x.castSucc = 0 := by ext; exact hj0
      rw [hidx, P.zero_eq]
      exact ht0
    · by_contra hle
      push Not at hle
      have hj1 : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos
      apply Nat.find_min hex hj1
      refine ⟨Nat.lt_trans hj1 hj_lt, ?_⟩
      have hidx : (⟨j - 1 + 1, Nat.succ_lt_succ (Nat.lt_trans hj1 hj_lt)⟩ : Fin (s + 1)) =
          x.castSucc := by ext; simp [x]; omega
      rw [hidx]
      exact hle
  refine ⟨x, hx_mem, ?_⟩
  intro y hy
  by_contra hyx
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have hy_le := hy.2
    have hx_gt := hx_mem.1
    have hx0 : x.val ≠ 0 := by
      have := Fin.lt_def.mp hlt
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0] at hx_gt
    have hmono : P.bounds y.succ ≤ P.bounds x.castSucc :=
      P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith
  · exact hyx heq
  · have hx_le := hx_mem.2
    have hy_gt := hy.1
    have hy0 : y.val ≠ 0 := by
      have := Fin.lt_def.mp hgt
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0] at hy_gt
    have hmono : P.bounds x.succ ≤ P.bounds y.castSucc :=
      P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith

/-- The unique cell index `x : Fin s` containing `t ∈ [0, 1]`. -/
noncomputable def cellOf {s : ℕ} (P : IntervalPartition s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Fin s :=
  Classical.choose (P.exists_unique_memCell ht0 ht1).exists

theorem memCell_cellOf {s : ℕ} (P : IntervalPartition s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P.memCell (P.cellOf ht0 ht1) t :=
  Classical.choose_spec (P.exists_unique_memCell ht0 ht1).exists

theorem cellOf_eq_of_memCell {s : ℕ} (P : IntervalPartition s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Fin s} (hx : P.memCell x t) :
    P.cellOf ht0 ht1 = x :=
  (P.exists_unique_memCell ht0 ht1).unique (P.memCell_cellOf ht0 ht1) hx

theorem cellOf_lt_of_lt {s : ℕ} (P : IntervalPartition s) {t₁ t₂ : ℝ}
    (h10 : 0 ≤ t₁) (h11 : t₁ ≤ 1) (h20 : 0 ≤ t₂) (h21 : t₂ ≤ 1)
    (hlt : t₁ < t₂) (hne : P.cellOf h10 h11 ≠ P.cellOf h20 h21) :
    P.cellOf h10 h11 < P.cellOf h20 h21 := by
  rcases lt_trichotomy (P.cellOf h10 h11) (P.cellOf h20 h21) with h | h | h
  · exact h
  · exact absurd h hne
  · exfalso
    have hm1 := P.memCell_bounds (P.memCell_cellOf h10 h11)
    have hm2 := P.memCell_bounds (P.memCell_cellOf h20 h21)
    have hmono : P.bounds (P.cellOf h20 h21).succ ≤ P.bounds (P.cellOf h10 h11).castSucc :=
      P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)
    linarith

theorem unique_of_memCell {s : ℕ} (P : IntervalPartition s) {t : ℝ} {x y : Fin s}
    (hx : P.memCell x t) (hy : P.memCell y t) : x = y := by
  have hb := P.memCell_bounds hx
  have h0 : 0 ≤ t := by
    have h0le : P.bounds 0 ≤ P.bounds x.castSucc := P.strictMono.monotone (Fin.zero_le _)
    linarith [P.zero_eq]
  have h1 : t ≤ 1 := by
    have hle1 : P.bounds x.succ ≤ P.bounds (Fin.last s) := P.strictMono.monotone (Fin.le_last _)
    linarith [P.last_eq]
  exact (P.exists_unique_memCell h0 h1).unique hx hy

/-- Merge consecutive cells `j` and `j + 1` (`j : Fin s`) of a partition of size `s + 1` into a
partition of size `s` by removing the interior boundary `j.castSucc.succ`. -/
def mergeConsecutive {s : ℕ} (P : IntervalPartition (s + 1)) (j : Fin s) :
    IntervalPartition s where
  bounds := fun i ↦ P.bounds (j.castSucc.succ.succAbove i)
  zero_eq := by
    have h0 : j.castSucc.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.lt_def.mpr (by simp)
    rw [h0, P.zero_eq]
  last_eq := by
    have hlast : j.castSucc.succ.succAbove (Fin.last s) = Fin.last (s + 1) := by
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp
      · exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt j.isLt)
    rw [hlast, P.last_eq]
  strictMono := P.strictMono.comp (Fin.strictMono_succAbove j.castSucc.succ)

@[simp]
theorem mergeConsecutive_bounds {s : ℕ} (P : IntervalPartition (s + 1)) (j : Fin s)
    (i : Fin (s + 1)) :
    (P.mergeConsecutive j).bounds i = P.bounds (j.castSucc.succ.succAbove i) := rfl

end IntervalPartition

/-- An `r × s`-gridding of `[0, 1]^2` given by a column partition of `[0, 1]` of size `r` and
a row partition of `[0, 1]` of size `s`. -/
structure UnitSquareGridding (r s : ℕ) where
  /-- Partition of the horizontal unit interval `[0, 1]` into `r` columns. -/
  cols : IntervalPartition r
  /-- Partition of the vertical unit interval `[0, 1]` into `s` rows. -/
  rows : IntervalPartition s

namespace UnitSquareGridding

/-- Whether a rectangle `R` lies inside the `(x, y)`-cell of `G`. -/
def rectInCell {r s : ℕ} (G : UnitSquareGridding r s) (x : Fin r) (y : Fin s)
    (R : AxisRect) : Prop :=
  G.cols.memCell x R.xMin ∧ G.cols.memCell x R.xMax ∧
  G.rows.memCell y R.yMin ∧ G.rows.memCell y R.yMax

theorem rectInCell_def {r s : ℕ} (G : UnitSquareGridding r s) (x : Fin r) (y : Fin s)
    (R : AxisRect) :
    G.rectInCell x y R ↔
      G.cols.memCell x R.xMin ∧ G.cols.memCell x R.xMax ∧
      G.rows.memCell y R.yMin ∧ G.rows.memCell y R.yMax := Iff.rfl

noncomputable instance instDecidablePredRectInCell {r s : ℕ} (G : UnitSquareGridding r s)
    (x : Fin r) (y : Fin s) : DecidablePred (G.rectInCell x y) :=
  fun _ ↦ Classical.propDecidable _

theorem memCell_of_rectInCell {r s : ℕ} {G : UnitSquareGridding r s} {x : Fin r} {y : Fin s}
    {R : AxisRect} (hR : G.rectInCell x y R) {p : Point2} (hp : p ∈ R) :
    G.cols.memCell x (xCoord p) ∧ G.rows.memCell y (yCoord p) := by
  refine ⟨⟨?_, le_trans hp.2.1 hR.2.1.2⟩, ⟨?_, le_trans hp.2.2.2 hR.2.2.2.2⟩⟩
  · have h1 := hR.1.1
    split_ifs at h1 ⊢
    · exact le_trans h1 hp.1
    · exact lt_of_lt_of_le h1 hp.1
  · have h2 := hR.2.2.1.1
    split_ifs at h2 ⊢
    · exact le_trans h2 hp.2.2.1
    · exact lt_of_lt_of_le h2 hp.2.2.1

/-- Whether a column `x : Fin r` is wide (`width > 20 / r`). -/
def IsWideCol {r s : ℕ} (G : UnitSquareGridding r s) (x : Fin r) : Prop :=
  (20 : ℝ) / (r : ℝ) < G.cols.width x

theorem IsWideCol_def {r s : ℕ} (G : UnitSquareGridding r s) (x : Fin r) :
    G.IsWideCol x ↔ (20 : ℝ) / (r : ℝ) < G.cols.width x := Iff.rfl

/-- Whether a row `y : Fin s` is tall (`height > 20 / s`). -/
def IsTallRow {r s : ℕ} (G : UnitSquareGridding r s) (y : Fin s) : Prop :=
  (20 : ℝ) / (s : ℝ) < G.rows.width y

theorem IsTallRow_def {r s : ℕ} (G : UnitSquareGridding r s) (y : Fin s) :
    G.IsTallRow y ↔ (20 : ℝ) / (s : ℝ) < G.rows.width y := Iff.rfl

/-- Number of wide columns in `G` is at most `(r - 1) / 20`. -/
theorem twenty_mul_card_wideCols_le {r s : ℕ} (G : UnitSquareGridding r s)
    [DecidablePred G.IsWideCol] (hr : 1 ≤ r) :
    20 * (Finset.univ.filter G.IsWideCol).card ≤ r - 1 := by
  classical
  by_cases hW : (Finset.univ.filter G.IsWideCol).card = 0
  · simp [hW]
  · have hW_pos : 0 < (Finset.univ.filter G.IsWideCol).card := Nat.pos_of_ne_zero hW
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hsum_gt : ((Finset.univ.filter G.IsWideCol).card : ℝ) * ((20 : ℝ) / (r : ℝ)) <
        ∑ x ∈ Finset.univ.filter G.IsWideCol, G.cols.width x := by
      calc ((Finset.univ.filter G.IsWideCol).card : ℝ) * ((20 : ℝ) / (r : ℝ))
        _ = ∑ _x ∈ Finset.univ.filter G.IsWideCol, ((20 : ℝ) / (r : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ x ∈ Finset.univ.filter G.IsWideCol, G.cols.width x :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hW_pos) fun x hx ↦
              (Finset.mem_filter.mp hx).2
    have hsum_le : ∑ x ∈ Finset.univ.filter G.IsWideCol, G.cols.width x ≤ 1 := by
      calc ∑ x ∈ Finset.univ.filter G.IsWideCol, G.cols.width x
        _ ≤ ∑ x : Fin r, G.cols.width x :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ le_of_lt (G.cols.width_pos x)
        _ = 1 := G.cols.sum_width
    have hlt1 : ((Finset.univ.filter G.IsWideCol).card : ℝ) * ((20 : ℝ) / (r : ℝ)) < 1 :=
      lt_of_lt_of_le hsum_gt hsum_le
    rw [mul_div_assoc', div_lt_one hr_pos] at hlt1
    have hnat : (Finset.univ.filter G.IsWideCol).card * 20 < r := by exact_mod_cast hlt1
    omega

/-- Number of tall rows in `G` is at most `(s - 1) / 20`. -/
theorem twenty_mul_card_tallRows_le {r s : ℕ} (G : UnitSquareGridding r s)
    [DecidablePred G.IsTallRow] (hs : 1 ≤ s) :
    20 * (Finset.univ.filter G.IsTallRow).card ≤ s - 1 := by
  classical
  let G' : UnitSquareGridding s r := ⟨G.rows, G.cols⟩
  have heq : (Finset.univ.filter G.IsTallRow).card = (Finset.univ.filter G'.IsWideCol).card := by
    refine Finset.card_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', IsWideCol_def]
      simpa [IsTallRow_def] using (Finset.mem_filter.mp hy).2
    · intro y hy
      refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsTallRow_def]
      simpa [G', IsWideCol_def] using (Finset.mem_filter.mp hy).2
  rw [heq]
  exact G'.twenty_mul_card_wideCols_le hs

end UnitSquareGridding

/-! ### 3. Distance-Balanced Merge Sequences -/

/-- A distance-balanced `d`-wide merge sequence of `P ⊆ [0, 1]^2` (`|P| = n`) consists of a
`d`-wide merge sequence `ms` together with a compatible sequence of griddings `G_i` (`p_i × q_i`)
satisfying properties `(a)`, `(b)`, `(c)`, and `(d)` of Section 5. -/
structure DistanceBalancedMergeSeq (P : Finset Point2) (d : ℕ) where
  /-- The underlying `d`-wide merge sequence of `P`. -/
  ms : MergeSequence P
  /-- Width witness `ms.IsWide d`. -/
  wide : ms.IsWide d
  /-- Number of columns `p_i` at step `i`. -/
  numCols : Fin P.card → ℕ
  /-- Number of rows `q_i` at step `i`. -/
  numRows : Fin P.card → ℕ
  /-- Gridding `G_i` of `[0, 1]^2` at step `i`. -/
  gridding : ∀ i : Fin P.card, UnitSquareGridding (numCols i) (numRows i)
  /-- Property `(a)` (rows): each row of `G_i` contains at most `d / 2` rectangles of `ℛ_i`. -/
  row_sparse : ∀ (i : Fin P.card) (y : Fin (numRows i)),
    ((ms.families i).filter fun R ↦ ∃ x : Fin (numCols i), (gridding i).rectInCell x y R).card ≤
      d / 2
  /-- Property `(a)` (columns): each column of `G_i` contains at most `d / 2` rectangles of `ℛ_i`.
  -/
  col_sparse : ∀ (i : Fin P.card) (x : Fin (numCols i)),
    ((ms.families i).filter fun R ↦ ∃ y : Fin (numRows i), (gridding i).rectInCell x y R).card ≤
      d / 2
  /-- Property `(b)`: every rectangle `R ∈ ℛ_i` lies in a single cell of `G_i` and satisfies
  `R.width < 20 / p_i` and `R.height < 20 / q_i`. -/
  rect_in_cell : ∀ (i : Fin P.card) (R : AxisRect), R ∈ ms.families i →
    (∃ x : Fin (numCols i), ∃ y : Fin (numRows i), (gridding i).rectInCell x y R) ∧
    R.width ≤ (20 : ℝ) / (numCols i : ℝ) ∧
    R.height ≤ (20 : ℝ) / (numRows i : ℝ)
  /-- Property `(c)` (columns): each column of width `> 40 / p_i` contains at most `d / 2` points
  of `P`. -/
  super_wide_col : ∀ (i : Fin P.card) (x : Fin (numCols i)),
    (40 : ℝ) / (numCols i : ℝ) < (gridding i).cols.width x →
      (P.filter fun p ↦ (gridding i).cols.memCell x (xCoord p)).card ≤ d / 2
  /-- Property `(c)` (rows): each row of height `> 40 / q_i` contains at most `d / 2` points
  of `P`. -/
  super_tall_row : ∀ (i : Fin P.card) (y : Fin (numRows i)),
    (40 : ℝ) / (numRows i : ℝ) < (gridding i).rows.width y →
      (P.filter fun p ↦ (gridding i).rows.memCell y (yCoord p)).card ≤ d / 2
  /-- Property `(d)`: `(9 / 40) * d * (max(p_i, q_i) - 1) ≤ n - i ≤ (1 / 2) * d * min(p_i, q_i)`. -/
  grid_size : ∀ i : Fin P.card,
    (9 : ℝ) / 40 * (d : ℝ) * ((max (numCols i) (numRows i) : ℝ) - 1) ≤ (P.card - i.val : ℝ) ∧
    (P.card - i.val : ℝ) ≤ (1 : ℝ) / 2 * (d : ℝ) * (min (numCols i) (numRows i) : ℝ)

/-! ### 4. Initial 1D Partition Helper -/

private theorem ceilDiv_bounds {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    1 ≤ (n + t - 1) / t ∧ ((n + t - 1) / t - 1) * t < n ∧ n ≤ ((n + t - 1) / t) * t := by
  classical
  have hs : 1 ≤ (n + t - 1) / t := Nat.div_pos (by omega) ht
  have h1 : ((n + t - 1) / t) * t ≤ n + t - 1 := Nat.div_mul_le_self (n + t - 1) t
  have h2 : n + t - 1 < ((n + t - 1) / t) * t + t := by
    have := Nat.lt_div_mul_add (a := n + t - 1) ht
    linarith
  have h3 : ((n + t - 1) / t - 1) * t + t = ((n + t - 1) / t) * t := by
    have hsub : (n + t - 1) / t = ((n + t - 1) / t - 1) + 1 := (Nat.sub_add_cancel hs).symm
    conv_rhs => rw [hsub, Nat.add_mul, Nat.one_mul]
  refine ⟨hs, ?_, ?_⟩
  · omega
  · omega

/-- Helper: building a 1D interval partition of `[0, 1]` from `n ≥ 1` distinct coordinates in
`[0, 1]` such that each of the `s = (n + t - 1) / t` intervals contains at most `t` points, and
the union of any two consecutive intervals contains strictly more than `t` points (for `1 ≤ t`). -/
theorem exists_initial_intervalPartition {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (xs : Fin n → ℝ) (hxs_mono : StrictMono xs) (hx0 : 0 ≤ xs ⟨0, hn⟩)
    (hx1 : xs ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ 1) :
    let s := (n + t - 1) / t
    ∃ (_hs : 1 ≤ s) (part : IntervalPartition s),
      (∀ x : Fin s, (Finset.univ.filter fun i : Fin n ↦ part.memCell x (xs i)).card ≤ t) ∧
      (∀ (j : ℕ) (hj : j + 1 < s),
        t < (Finset.univ.filter fun i : Fin n ↦
          part.memCell ⟨j, Nat.lt_of_succ_lt hj⟩ (xs i) ∨
          part.memCell ⟨j + 1, hj⟩ (xs i)).card) := by
  classical
  intro s
  have hcb := ceilDiv_bounds hn ht
  have hs : 1 ≤ s := hcb.1
  have hs_prev_lt : (s - 1) * t < n := hcb.2.1
  have hs_ge_n : n ≤ s * t := hcb.2.2
  have hidx_lt : ∀ (m : ℕ), 1 ≤ m → m < s → m * t - 1 < n ∧ m * t < n := by
    intro m _ hm
    have hm_le : m ≤ s - 1 := by omega
    have hmul : m * t ≤ (s - 1) * t := Nat.mul_le_mul_right t hm_le
    omega
  let b : Fin (s + 1) → ℝ := fun idx ↦
    if idx.val = 0 then 0
    else if idx.val = s then 1
    else
      (xs ⟨min (idx.val * t - 1) (n - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩ +
       xs ⟨min (idx.val * t) (n - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩) / 2
  have hb0 : b 0 = 0 := by simp [b]
  have hblast : b (Fin.last s) = 1 := by
    have hs0 : s ≠ 0 := by omega
    simp [b, hs0]
  have hb_mid_lt : ∀ (m : ℕ) (hm0 : 1 ≤ m) (hms : m < s),
      xs ⟨m * t - 1, (hidx_lt m hm0 hms).1⟩ < b ⟨m, Nat.lt_succ_of_lt hms⟩ ∧
      b ⟨m, Nat.lt_succ_of_lt hms⟩ < xs ⟨m * t, (hidx_lt m hm0 hms).2⟩ := by
    intro m hm0 hms
    have hm_ne0 : m ≠ 0 := by omega
    have hm_nes : m ≠ s := by omega
    have hlt_pair : (⟨m * t - 1, (hidx_lt m hm0 hms).1⟩ : Fin n) <
        ⟨m * t, (hidx_lt m hm0 hms).2⟩ := by
      rw [Fin.lt_def]; simp only
      have hpos : 1 ≤ m * t := Nat.mul_pos hm0 ht
      omega
    have hxs_lt := hxs_mono hlt_pair
    have hle1 : m * t - 1 ≤ n - 1 := by have := (hidx_lt m hm0 hms).1; omega
    have hle2 : m * t ≤ n - 1 := by have := (hidx_lt m hm0 hms).2; omega
    have heq1 : (⟨min (m * t - 1) (n - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩ : Fin n) =
        ⟨m * t - 1, (hidx_lt m hm0 hms).1⟩ := by ext; simp [Nat.min_eq_left hle1]
    have heq2 : (⟨min (m * t) (n - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩ : Fin n) =
        ⟨m * t, (hidx_lt m hm0 hms).2⟩ := by ext; simp [Nat.min_eq_left hle2]
    have hb_eq : b ⟨m, Nat.lt_succ_of_lt hms⟩ =
        (xs ⟨m * t - 1, (hidx_lt m hm0 hms).1⟩ + xs ⟨m * t, (hidx_lt m hm0 hms).2⟩) / 2 := by
      simp only [b, hm_ne0, hm_nes, ↓reduceIte, heq1, heq2]
    rw [hb_eq]
    exact ⟨by linarith, by linarith⟩
  have hb_mono : StrictMono b := by
    intro i j hij
    have hij_lt : i.val < j.val := Fin.lt_def.mp hij
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := by ext; exact hi0
      rw [hi_eq, hb0]
      by_cases hjlast : j.val = s
      · have hj_eq : j = Fin.last s := by ext; exact hjlast
        rw [hj_eq, hblast]; norm_num
      · have hj0 : 1 ≤ j.val := by omega
        have hjs : j.val < s := by have := j.isLt; omega
        have h0_le : xs ⟨0, hn⟩ ≤ xs ⟨j.val * t - 1, (hidx_lt j.val hj0 hjs).1⟩ :=
          hxs_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
        linarith [(hb_mid_lt j.val hj0 hjs).1]
    · by_cases hjlast : j.val = s
      · have hj_eq : j = Fin.last s := by ext; exact hjlast
        rw [hj_eq, hblast]
        have hi_pos : 1 ≤ i.val := by omega
        have his : i.val < s := by have := i.isLt; omega
        have hlast_le : xs ⟨i.val * t, (hidx_lt i.val hi_pos his).2⟩ ≤
            xs ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
          hxs_mono.monotone (Fin.le_iff_val_le_val.mpr
            (by simp only; have := (hidx_lt i.val hi_pos his).2; omega))
        linarith [(hb_mid_lt i.val hi_pos his).2]
      · have hi_pos : 1 ≤ i.val := by omega
        have his : i.val < s := by have := i.isLt; omega
        have hj_pos : 1 ≤ j.val := by omega
        have hjs : j.val < s := by have := j.isLt; omega
        have hmid_le : xs ⟨i.val * t, (hidx_lt i.val hi_pos his).2⟩ ≤
            xs ⟨j.val * t - 1, (hidx_lt j.val hj_pos hjs).1⟩ := by
          refine hxs_mono.monotone (Fin.le_iff_val_le_val.mpr ?_)
          simp only
          have hmul : (i.val + 1) * t ≤ j.val * t := Nat.mul_le_mul_right t (by omega)
          have hadd : (i.val + 1) * t = i.val * t + t := by ring
          omega
        linarith [(hb_mid_lt i.val hi_pos his).2, (hb_mid_lt j.val hj_pos hjs).1]
  let part : IntervalPartition s := ⟨b, hb0, hblast, hb_mono⟩
  have hcell_iff : ∀ (x : Fin s) (i : Fin n),
      part.memCell x (xs i) ↔ x.val * t ≤ i.val ∧ i.val < (x.val + 1) * t := by
    intro x i
    simp only [IntervalPartition.memCell, part]
    constructor
    · rintro ⟨hlow, hhigh⟩
      have hlow_nat : x.val * t ≤ i.val := by
        split_ifs at hlow with hx0_val
        · simp [hx0_val]
        · have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero hx0_val
          have hmid := (hb_mid_lt x.val hx_pos x.isLt).1
          have hlt_xs : xs ⟨x.val * t - 1, (hidx_lt x.val hx_pos x.isLt).1⟩ < xs i :=
            lt_trans hmid hlow
          have hlt_fin := hxs_mono.lt_iff_lt.mp hlt_xs
          rw [Fin.lt_def] at hlt_fin
          simp only at hlt_fin
          have hpos : 1 ≤ x.val * t := Nat.mul_pos hx_pos ht
          omega
      have hhigh_nat : i.val < (x.val + 1) * t := by
        by_cases hsxlast : x.val + 1 = s
        · rw [hsxlast]; exact lt_of_lt_of_le i.isLt hs_ge_n
        · have hsx_pos : 1 ≤ x.val + 1 := Nat.succ_pos _
          have hsx_lt : x.val + 1 < s := by have := x.isLt; omega
          have hmid := (hb_mid_lt (x.val + 1) hsx_pos hsx_lt).2
          have hxs_lt : xs i < xs ⟨(x.val + 1) * t, (hidx_lt (x.val + 1) hsx_pos hsx_lt).2⟩ :=
            lt_of_le_of_lt hhigh hmid
          have hlt_fin := hxs_mono.lt_iff_lt.mp hxs_lt
          rw [Fin.lt_def] at hlt_fin
          simpa using hlt_fin
      exact ⟨hlow_nat, hhigh_nat⟩
    · rintro ⟨hlow_nat, hhigh_nat⟩
      refine ⟨?_, ?_⟩
      · split_ifs with hx0_val
        · have hidx0 : x.castSucc = 0 := by ext; exact hx0_val
          rw [hidx0, hb0]
          exact le_trans hx0 (hxs_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
        · have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero hx0_val
          have hmid := (hb_mid_lt x.val hx_pos x.isLt).2
          have hpos : 1 ≤ x.val * t := Nat.mul_pos hx_pos ht
          have hle_xs : xs ⟨x.val * t, (hidx_lt x.val hx_pos x.isLt).2⟩ ≤ xs i :=
            hxs_mono.monotone (Fin.le_iff_val_le_val.mpr hlow_nat)
          exact lt_of_lt_of_le hmid hle_xs
      · by_cases hsxlast : x.val + 1 = s
        · have hidx_last : x.succ = Fin.last s := by ext; simp [hsxlast]
          rw [hidx_last, hblast]
          exact le_trans (hxs_mono.monotone (Fin.le_iff_val_le_val.mpr
            (Nat.le_sub_one_of_lt i.isLt))) hx1
        · have hsx_pos : 1 ≤ x.val + 1 := Nat.succ_pos _
          have hsx_lt : x.val + 1 < s := by have := x.isLt; omega
          have hmid := (hb_mid_lt (x.val + 1) hsx_pos hsx_lt).1
          have hpos : 1 ≤ (x.val + 1) * t := Nat.mul_pos hsx_pos ht
          have hle_xs : xs i ≤ xs ⟨(x.val + 1) * t - 1, (hidx_lt (x.val + 1) hsx_pos hsx_lt).1⟩ :=
            hxs_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
          exact le_trans hle_xs (le_of_lt hmid)
  refine ⟨hs, part, ?_, ?_⟩
  · intro x
    let g : Fin n → Fin t := fun i ↦
      if h : x.val * t ≤ i.val ∧ i.val < (x.val + 1) * t then
        ⟨i.val - x.val * t, by
          have h1 : (x.val + 1) * t = x.val * t + t := by ring
          omega⟩
      else ⟨0, ht⟩
    calc (Finset.univ.filter fun i : Fin n ↦ part.memCell x (xs i)).card
      _ ≤ (Finset.univ : Finset (Fin t)).card := by
          refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
          intro i hi j hj hij
          have hi_bounds := (hcell_iff x i).mp (Finset.mem_filter.mp hi).2
          have hj_bounds := (hcell_iff x j).mp (Finset.mem_filter.mp hj).2
          simp only [g, hi_bounds, hj_bounds, and_self, ↓reduceDIte, Fin.mk.injEq] at hij
          ext
          omega
      _ = t := Finset.card_fin t
  · intro j hj
    have hj_lt_n : j * t + t < n := by
      have hj_le : j + 1 ≤ s - 1 := by omega
      have hmul : (j + 1) * t ≤ (s - 1) * t := Nat.mul_le_mul_right t hj_le
      have h1 : (j + 1) * t = j * t + t := by ring
      omega
    let f : Fin (t + 1) → Fin n := fun a ↦ ⟨j * t + a.val, by have := a.isLt; omega⟩
    calc t
      _ < t + 1 := Nat.lt_succ_self t
      _ = (Finset.univ : Finset (Fin (t + 1))).card := (Finset.card_fin (t + 1)).symm
      _ ≤ (Finset.univ.filter fun i : Fin n ↦
            part.memCell ⟨j, Nat.lt_of_succ_lt hj⟩ (xs i) ∨
            part.memCell ⟨j + 1, hj⟩ (xs i)).card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro a _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hcell_iff, hcell_iff]
            simp only [f]
            by_cases ha : a.val < t
            · left; exact ⟨Nat.le_add_right _ _, by
                have h1 : (j + 1) * t = j * t + t := by ring
                omega⟩
            · right
              have hat : a.val = t := by have := a.isLt; omega
              rw [hat]
              exact ⟨by ring_nf; exact le_rfl, by
                have hmul : (j + 1 + 1) * t = j * t + t + t := by ring
                omega⟩
          · intro a _ b _ hab
            simp only [f, Fin.mk.injEq] at hab
            ext
            omega

/-! ### 5. Corollaries 2 and 3 of Distance-Balanced Merge Sequences -/

/-- **Corollary 2 (`p:bal-rect-size`)**: In any distance-balanced `d`-wide merge sequence of a
point set `P` (`|P| = n`), the sum of `width + height` of the `n - 1` newly created rectangles
`Q_i` is bounded by `20 · d · H_{n - 1}` (and hence `20 · d · (1 + log(n - 1))`). -/
theorem DistanceBalancedMergeSeq.sum_width_add_height_le {P : Finset Point2} {d : ℕ}
    (hd : 1 ≤ d) (db : DistanceBalancedMergeSeq P d) :
    let mergedRect : Fin (P.card - 1) → AxisRect := by
      classical
      exact fun i ↦
        have hi : i.val + 1 < P.card := by omega
        (Classical.choose (db.ms.step i.val hi)).merge
          (Classical.choose (Classical.choose_spec (db.ms.step i.val hi)))
    ∑ i : Fin (P.card - 1), ((mergedRect i).width + (mergedRect i).height) ≤
      20 * (d : ℝ) * (harmonic (P.card - 1) : ℝ) := by
  intro mergedRect
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hterm : ∀ i : Fin (P.card - 1),
      (mergedRect i).width + (mergedRect i).height ≤
        20 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹ := by
    intro i
    have hi : i.val + 1 < P.card := by omega
    let idx : Fin P.card := ⟨i.val + 1, hi⟩
    have hmem : mergedRect i ∈ db.ms.families idx := by
      rcases Classical.choose_spec (Classical.choose_spec (db.ms.step i.val hi)) with
        ⟨_, _, _, hnext⟩
      dsimp only [mergedRect, idx]
      rw (occs := .pos [1]) [hnext]
      exact Finset.mem_insert_self _ _
    rcases db.rect_in_cell idx (mergedRect i) hmem with ⟨_, hw, hh⟩
    have hgs := (db.grid_size idx).2
    have hrem_eq : (P.card - idx.val : ℝ) = ((P.card - 1 - i.val : ℕ) : ℝ) := by
      have hsub : P.card - (i.val + 1) = P.card - 1 - i.val := by omega
      have hcast : ((P.card - (i.val + 1) : ℕ) : ℝ) = (P.card : ℝ) - ((i.val + 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      simp only [idx]
      rw [← hsub, hcast]
    have hrem_pos : (0 : ℝ) < ((P.card - 1 - i.val : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hcol_pos : (0 : ℝ) < (db.numCols idx : ℝ) := by
      by_contra hle
      simp only [not_lt, Nat.cast_nonpos] at hle
      have hmin : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ 0 := by
        simp [hle]
      have : 0 < (1 : ℝ) / 2 * (d : ℝ) * (min (db.numCols idx) (db.numRows idx) : ℝ) :=
        lt_of_lt_of_le hrem_pos (hrem_eq ▸ hgs)
      nlinarith
    have hrow_pos : (0 : ℝ) < (db.numRows idx : ℝ) := by
      by_contra hle
      simp only [not_lt, Nat.cast_nonpos] at hle
      have hmin : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ 0 := by
        simp [hle]
      have : 0 < (1 : ℝ) / 2 * (d : ℝ) * (min (db.numCols idx) (db.numRows idx) : ℝ) :=
        lt_of_lt_of_le hrem_pos (hrem_eq ▸ hgs)
      nlinarith
    have hmin_col : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ (db.numCols idx : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    have hmin_row : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ (db.numRows idx : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    have hinv_col : ((db.numCols idx : ℝ))⁻¹ ≤ (d : ℝ) / (2 * ((P.card - 1 - i.val : ℕ) : ℝ)) := by
      rw [inv_le_comm₀ hcol_pos (by positivity), inv_div]
      rw [div_le_iff₀ hd_pos]
      rw [hrem_eq] at hgs
      nlinarith
    have hinv_row : ((db.numRows idx : ℝ))⁻¹ ≤ (d : ℝ) / (2 * ((P.card - 1 - i.val : ℕ) : ℝ)) := by
      rw [inv_le_comm₀ hrow_pos (by positivity), inv_div]
      rw [div_le_iff₀ hd_pos]
      rw [hrem_eq] at hgs
      nlinarith
    have hw' : (mergedRect i).width ≤ 10 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹ := by
      have : (20 : ℝ) / (db.numCols idx : ℝ) = 20 * ((db.numCols idx : ℝ))⁻¹ := div_eq_mul_inv _ _
      linarith [show 20 * ((d : ℝ) / (2 * ((P.card - 1 - i.val : ℕ) : ℝ))) =
        10 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹ by ring]
    have hh' : (mergedRect i).height ≤ 10 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹ := by
      have : (20 : ℝ) / (db.numRows idx : ℝ) = 20 * ((db.numRows idx : ℝ))⁻¹ := div_eq_mul_inv _ _
      linarith [show 20 * ((d : ℝ) / (2 * ((P.card - 1 - i.val : ℕ) : ℝ))) =
        10 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹ by ring]
    linarith
  have hsum_inv : ∑ i : Fin (P.card - 1), (((P.card - 1 - i.val : ℕ) : ℝ))⁻¹ =
      (harmonic (P.card - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_bij (fun (i : Fin (P.card - 1)) _ ↦ P.card - 1 - i.val) ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_Icc]
      omega
    · intro i _ j _ hij
      ext
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨⟨P.card - 1 - b, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    · intro i _
      simp
  calc ∑ i : Fin (P.card - 1), ((mergedRect i).width + (mergedRect i).height)
    _ ≤ ∑ i : Fin (P.card - 1), (20 * (d : ℝ) * ((P.card - 1 - i.val : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 20 * (d : ℝ) * ∑ i : Fin (P.card - 1), (((P.card - 1 - i.val : ℕ) : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ = 20 * (d : ℝ) * (harmonic (P.card - 1) : ℝ) := by rw [hsum_inv]

/-- **Corollary 3 (`p:bal-gridding`)**: Given a distance-balanced `2 * t`-wide merge sequence of
`P ⊆ [0, 1]^2` (`|P| = n`, in general position, `5 ≤ t`) and `m : ℝ` with `2 ≤ m` and
`m ≤ n / t`, there exists a `p × q` gridding `G` of `[0, 1]^2` with:
- `(I)` `m ≤ p ≤ 3 * m` and `m ≤ q ≤ 3 * m`,
- `(II)` each row and each column of `G` contains at most `t` non-empty cells (`P`-occupied cells),
- `(III)` each column of width `> 40 / m` (resp. row of height `> 40 / m`) contains at most `t`
  points of `P`. -/
theorem DistanceBalancedMergeSeq.exists_balanced_gridding {P : Finset Point2} {t : ℕ}
    (hP : InGeneralPosition P) (ht : 5 ≤ t) (db : DistanceBalancedMergeSeq P (2 * t))
    {m : ℝ} (hm2 : 2 ≤ m) (hmn : m ≤ (P.card : ℝ) / (t : ℝ)) :
    ∃ (p q : ℕ) (G : UnitSquareGridding p q),
      (m ≤ (p : ℝ) ∧ (p : ℝ) ≤ 3 * m ∧ m ≤ (q : ℝ) ∧ (q : ℝ) ≤ 3 * m) ∧
      (∀ x : Fin p,
        ((Finset.univ : Finset (Fin q)).filter fun y ↦
          ∃ pt ∈ P, G.cols.memCell x (xCoord pt) ∧ G.rows.memCell y (yCoord pt)).card ≤ t) ∧
      (∀ y : Fin q,
        ((Finset.univ : Finset (Fin p)).filter fun x ↦
          ∃ pt ∈ P, G.cols.memCell x (xCoord pt) ∧ G.rows.memCell y (yCoord pt)).card ≤ t) ∧
      (∀ x : Fin p, (40 : ℝ) / m < G.cols.width x →
        (P.filter fun pt ↦ G.cols.memCell x (xCoord pt)).card ≤ t) ∧
      (∀ y : Fin q, (40 : ℝ) / m < G.rows.width y →
        (P.filter fun pt ↦ G.rows.memCell y (yCoord pt)).card ≤ t) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht5 : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let s : ℕ := ⌈(t : ℝ) * m⌉₊
  have hs_ge1 : 1 ≤ s :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht_pos (by linarith))).ne'
  have hs_le_n : s ≤ P.card := by
    have h1 : (t : ℝ) * m ≤ (P.card : ℝ) := (le_div_iff₀' ht_pos).mp hmn
    exact Nat.ceil_le.mpr h1
  have hcard_pos : 0 < P.card := lt_of_lt_of_le Nat.zero_lt_one (le_trans hs_ge1 hs_le_n)
  let idx : Fin P.card := ⟨P.card - s, Nat.sub_lt hcard_pos hs_ge1⟩
  have hrem_nat : P.card - idx.val = s := Nat.sub_sub_self hs_le_n
  have hrem_real : (P.card - idx.val : ℝ) = (s : ℝ) := by
    have hcast : ((P.card - idx.val : ℕ) : ℝ) = (P.card : ℝ) - (idx.val : ℝ) :=
      Nat.cast_sub (Nat.sub_le _ _)
    rw [← hcast, hrem_nat]
  have hs_ge_real : (t : ℝ) * m ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt_real : (s : ℝ) < (t : ℝ) * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgs := db.grid_size idx
  rw [hrem_real] at hgs
  have hd_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
  rw [hd_cast] at hgs
  have hmin_ge : m ≤ (min (db.numCols idx) (db.numRows idx) : ℝ) := by
    have h1 : (t : ℝ) * m ≤ (t : ℝ) * (min (db.numCols idx) (db.numRows idx) : ℝ) := by
      linarith [hgs.2]
    exact (mul_le_mul_iff_of_pos_left ht_pos).mp h1
  have hmax_le : (max (db.numCols idx) (db.numRows idx) : ℝ) ≤ 3 * m := by
    have h1 : (9 : ℝ) / 20 * (t : ℝ) * ((max (db.numCols idx) (db.numRows idx) : ℝ) - 1) <
        (t : ℝ) * m + 1 := by linarith [hgs.1]
    have h2 : (t : ℝ) * ((max (db.numCols idx) (db.numRows idx) : ℝ) - 1) <
        (20 : ℝ) / 9 * (t : ℝ) * m + (20 : ℝ) / 9 := by linarith
    have h3 : (t : ℝ) * ((max (db.numCols idx) (db.numRows idx) : ℝ) - 1) <
        (t : ℝ) * (3 * m - 1) := by
      have : (t : ℝ) * (3 * m - 1) = 3 * ((t : ℝ) * m) - (t : ℝ) := by ring
      nlinarith
    have h4 := (mul_lt_mul_iff_of_pos_left ht_pos).mp h3
    linarith
  have hp_ge : m ≤ (db.numCols idx : ℝ) := by
    have : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ (db.numCols idx : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    linarith
  have hq_ge : m ≤ (db.numRows idx : ℝ) := by
    have : (min (db.numCols idx) (db.numRows idx) : ℝ) ≤ (db.numRows idx : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    linarith
  have hp_le : (db.numCols idx : ℝ) ≤ 3 * m := by
    have : (db.numCols idx : ℝ) ≤ (max (db.numCols idx) (db.numRows idx) : ℝ) := by
      exact_mod_cast Nat.le_max_left _ _
    linarith
  have hq_le : (db.numRows idx : ℝ) ≤ 3 * m := by
    have : (db.numRows idx : ℝ) ≤ (max (db.numCols idx) (db.numRows idx) : ℝ) := by
      exact_mod_cast Nat.le_max_right _ _
    linarith
  rcases db.ms.exists_partitions hP with ⟨parts, _, hparts_box, _, hparts_union, _⟩
  have hpt_rect : ∀ pt ∈ P, ∃ R ∈ db.ms.families idx,
      ∃ (x : Fin (db.numCols idx)) (y : Fin (db.numRows idx)),
        (db.gridding idx).rectInCell x y R ∧
        (db.gridding idx).cols.memCell x (xCoord pt) ∧
        (db.gridding idx).rows.memCell y (yCoord pt) := by
    intro pt hpt
    have hpt_u : pt ∈ (db.ms.families idx).biUnion (parts idx) := by
      rw [hparts_union idx]; exact hpt
    rcases Finset.mem_biUnion.mp hpt_u with ⟨R, hR, hptR⟩
    rcases hparts_box idx R hR with ⟨hne, _, hRbox⟩
    have hsub := AxisRect.singleton_le_bbox hptR
    rw [← hRbox] at hsub
    have hpt_in_R : pt ∈ R := ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
    rcases (db.rect_in_cell idx R hR).1 with ⟨x, y, hxy⟩
    rcases (db.gridding idx).memCell_of_rectInCell hxy hpt_in_R with ⟨hx, hy⟩
    exact ⟨R, hR, x, y, hxy, hx, hy⟩
  have hdiv2 : (2 * t) / 2 = t := Nat.mul_div_right t Nat.two_pos
  refine ⟨db.numCols idx, db.numRows idx, db.gridding idx,
    ⟨hp_ge, hp_le, hq_ge, hq_le⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    let pick : Fin (db.numRows idx) → AxisRect := fun y ↦
      if h : ∃ pt ∈ P, (db.gridding idx).cols.memCell x (xCoord pt) ∧
          (db.gridding idx).rows.memCell y (yCoord pt) then
        Classical.choose (hpt_rect (Classical.choose h) (Classical.choose_spec h).1)
      else AxisRect.singleton 0
    calc ((Finset.univ : Finset (Fin (db.numRows idx))).filter fun y ↦
          ∃ pt ∈ P, (db.gridding idx).cols.memCell x (xCoord pt) ∧
            (db.gridding idx).rows.memCell y (yCoord pt)).card
      _ ≤ ((db.ms.families idx).filter fun R ↦
            ∃ y : Fin (db.numRows idx), (db.gridding idx).rectInCell x y R).card := by
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro y hy
            have hex := (Finset.mem_filter.mp hy).2
            simp only [pick, hex, ↓reduceDIte]
            have hpt := Classical.choose_spec hex
            have hspec := Classical.choose_spec (hpt_rect _ hpt.1)
            rcases hspec.2 with ⟨x', y', hxy', hx', _⟩
            have hxx' : x' = x := (db.gridding idx).cols.unique_of_memCell hx' hpt.2.1
            subst hxx'
            exact Finset.mem_filter.mpr ⟨hspec.1, ⟨y', hxy'⟩⟩
          · intro y₁ hy₁ y₂ hy₂ heq
            have hex₁ := (Finset.mem_filter.mp hy₁).2
            have hex₂ := (Finset.mem_filter.mp hy₂).2
            simp only [pick, hex₁, hex₂, ↓reduceDIte] at heq
            have hpt₁ := Classical.choose_spec hex₁
            have hpt₂ := Classical.choose_spec hex₂
            have hspec₁ := Classical.choose_spec (hpt_rect _ hpt₁.1)
            have hspec₂ := Classical.choose_spec (hpt_rect _ hpt₂.1)
            rcases hspec₁.2 with ⟨x₁, y₁', hxy₁, _, hy₁'⟩
            rcases hspec₂.2 with ⟨x₂, y₂', hxy₂, _, hy₂'⟩
            have hy1_eq : y₁' = y₁ := (db.gridding idx).rows.unique_of_memCell hy₁' hpt₁.2.2
            have hy2_eq : y₂' = y₂ := (db.gridding idx).rows.unique_of_memCell hy₂' hpt₂.2.2
            have hxy₁_in_2 : (db.gridding idx).rectInCell x₂ y₂'
                (Classical.choose (hpt_rect _ hpt₁.1)) := heq ▸ hxy₂
            have hy12 : y₁' = y₂' :=
              (db.gridding idx).rows.unique_of_memCell hxy₁.2.2.1 hxy₁_in_2.2.2.1
            rw [← hy1_eq, ← hy2_eq, hy12]
      _ ≤ (2 * t) / 2 := db.col_sparse idx x
      _ = t := hdiv2
  · intro y
    let pick : Fin (db.numCols idx) → AxisRect := fun x ↦
      if h : ∃ pt ∈ P, (db.gridding idx).cols.memCell x (xCoord pt) ∧
          (db.gridding idx).rows.memCell y (yCoord pt) then
        Classical.choose (hpt_rect (Classical.choose h) (Classical.choose_spec h).1)
      else AxisRect.singleton 0
    calc ((Finset.univ : Finset (Fin (db.numCols idx))).filter fun x ↦
          ∃ pt ∈ P, (db.gridding idx).cols.memCell x (xCoord pt) ∧
            (db.gridding idx).rows.memCell y (yCoord pt)).card
      _ ≤ ((db.ms.families idx).filter fun R ↦
            ∃ x : Fin (db.numCols idx), (db.gridding idx).rectInCell x y R).card := by
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro x hx
            have hex := (Finset.mem_filter.mp hx).2
            simp only [pick, hex, ↓reduceDIte]
            have hpt := Classical.choose_spec hex
            have hspec := Classical.choose_spec (hpt_rect _ hpt.1)
            rcases hspec.2 with ⟨x', y', hxy', _, hy'⟩
            have hyy' : y' = y := (db.gridding idx).rows.unique_of_memCell hy' hpt.2.2
            subst hyy'
            exact Finset.mem_filter.mpr ⟨hspec.1, ⟨x', hxy'⟩⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have hex₁ := (Finset.mem_filter.mp hx₁).2
            have hex₂ := (Finset.mem_filter.mp hx₂).2
            simp only [pick, hex₁, hex₂, ↓reduceDIte] at heq
            have hpt₁ := Classical.choose_spec hex₁
            have hpt₂ := Classical.choose_spec hex₂
            have hspec₁ := Classical.choose_spec (hpt_rect _ hpt₁.1)
            have hspec₂ := Classical.choose_spec (hpt_rect _ hpt₂.1)
            rcases hspec₁.2 with ⟨x₁', y₁, hxy₁, hx₁', _⟩
            rcases hspec₂.2 with ⟨x₂', y₂, hxy₂, hx₂', _⟩
            have hx1_eq : x₁' = x₁ := (db.gridding idx).cols.unique_of_memCell hx₁' hpt₁.2.1
            have hx2_eq : x₂' = x₂ := (db.gridding idx).cols.unique_of_memCell hx₂' hpt₂.2.1
            have hxy₁_in_2 : (db.gridding idx).rectInCell x₂' y₂
                (Classical.choose (hpt_rect _ hpt₁.1)) := heq ▸ hxy₂
            have hx12 : x₁' = x₂' :=
              (db.gridding idx).cols.unique_of_memCell hxy₁.1 hxy₁_in_2.1
            rw [← hx1_eq, ← hx2_eq, hx12]
      _ ≤ (2 * t) / 2 := db.row_sparse idx y
      _ = t := hdiv2
  · intro x hx
    have hw : (40 : ℝ) / (db.numCols idx : ℝ) < (db.gridding idx).cols.width x := by
      have hle : (40 : ℝ) / (db.numCols idx : ℝ) ≤ (40 : ℝ) / m :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hp_ge
      exact lt_of_le_of_lt hle hx
    exact le_trans (db.super_wide_col idx x hw) (le_of_eq hdiv2)
  · intro y hy
    have hh : (40 : ℝ) / (db.numRows idx : ℝ) < (db.gridding idx).rows.width y := by
      have hle : (40 : ℝ) / (db.numRows idx : ℝ) ≤ (40 : ℝ) / m :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hq_ge
      exact lt_of_le_of_lt hle hy
    exact le_trans (db.super_tall_row idx y hh) (le_of_eq hdiv2)

end Papers.arxiv_2310_04236
