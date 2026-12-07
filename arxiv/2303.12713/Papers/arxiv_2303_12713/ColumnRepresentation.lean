module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Botelho-Andrade, Peter G. Casazza,
   Desai Cheng, Tin Tran, Janet Tremain, "Real matrices whose columns have equal modulus
   coordinates", arXiv:2303.12713 (v1), https://arxiv.org/abs/2303.12713v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12713.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column Representation Vectors and Realization Engines (`arXiv:2303.12713v1`)

This module develops the structural algebra of $m$-Hadamardesque matrices and their Column
Representation Vectors under standard Lean axioms, formalizing Section 2.2 of Sara
Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, and Janet Tremain, *Real matrices whose
columns have equal modulus coordinates* (`arXiv:2303.12713v1`).

## Main declarations

- `Papers.arxiv_2303_12713.isHadamardesque_iff_equal_modulus`: equivalence between
  `IsHadamardesque` and positive top-row entries with columnwise constant modulus.
- `Papers.arxiv_2303_12713.hadamardesqueColIdx`,
  `Papers.arxiv_2303_12713.colRepVec_apply_of_isHadamardesque`,
  `Papers.arxiv_2303_12713.sum_colRepVec_of_isHadamardesque`: canonical column-index assignment
  into `Fin (2 ^ (m - 1))` and fiberwise squared-norm formulas for `colRepVec`.
- `Papers.arxiv_2303_12713.HasZeroOneCount`,
  `Papers.arxiv_2303_12713.entries_pm_one_of_square_hasZeroOneCount`,
  `Papers.arxiv_2303_12713.hasZeroOneCount_colRepVec_iff_injective_cols`: $\{0, 1\}$-support
  multiplicity theory for square and rectangular $m$-Hadamardesque matrices.
- `Papers.arxiv_2303_12713.exampleMatrix4x6`,
  `Papers.arxiv_2303_12713.colRepVec_exampleMatrix4x6`: explicit $4 \times 6$ example and its
  Column Representation Vector $(7, 9, 0, 0, 5, 1, 0, 1)$.
- `Papers.arxiv_2303_12713.dotProduct_row_eq_dotProduct_colRepVec`,
  `Papers.arxiv_2303_12713.rowPairwiseDotProduct_eq_mulVec_colRepVec`: pairwise row dot products
  of an $m$-Hadamardesque matrix as dot products of `colRepVec` against rows of $CT_m$.
- `Papers.arxiv_2303_12713.exists_isHadamardesque_of_pos_vec`,
  `Papers.arxiv_2303_12713.exists_zeroOne_isHadamardesque`,
  `Papers.arxiv_2303_12713.exists_rat_entries_isHadamardesque_of_pos_vec`,
  `Papers.arxiv_2303_12713.exists_rat_const_modulus_isHadamardesque_of_pos_vec`,
  `Papers.arxiv_2303_12713.exists_irrational_const_modulus_of_rat_const_modulus`,
  `Papers.arxiv_2303_12713.dotProduct_rows_eq_int_mul_sq_of_entries_pm`: real, $\{0, 1\}$,
  rational, constant-rational-modulus, and constant-irrational-modulus realization engines for
  `colRepVec`, together with the integer-$r^2$ row dot-product obstruction for $\pm r$ matrices.

## Source correspondence

- `main.tex` (L76–L78, L180–L183, `def2` L466–L469, `def1`
  L479–L483, L551–L553): `isHadamardesque_iff_equal_modulus`, `hadamardesqueColIdx`,
  `colRepVec_apply_of_isHadamardesque`, `HasZeroOneCount`,
  `entries_pm_one_of_square_hasZeroOneCount`, `hasZeroOneCount_colRepVec_iff_injective_cols`.
- `main.tex` (Example 2.16, L484–L512):
  `exampleMatrix4x6`, `isHadamardesque_exampleMatrix4x6`, `colRepVec_exampleMatrix4x6`.
- `main.tex` (`prop5`, Proposition 2.17, L514–L522):
  `dotProduct_row_eq_dotProduct_colRepVec`, `rowPairwiseDotProduct_eq_mulVec_colRepVec`.
- `main.tex` (`thm1` L589–L600, `thm2` L605–L615, `cor1`
  L624–L627, Remark 2.27 L629–L631): realization engines and constant-modulus row dot-product
  integrality.
-/

public section

namespace Papers.arxiv_2303_12713

open scoped Matrix

/-! ### 1. Canonical Column Decomposition and `colRepVec` Algebra -/

private lemma exists_fin_testBit :
    ∀ (d : ℕ) (b : Fin d → Bool),
      ∃ k : Fin (2 ^ d), ∀ (r : ℕ) (hr : r < d), k.val.testBit r = b ⟨r, hr⟩
  | 0, _ => ⟨⟨0, by positivity⟩, fun _ hr ↦ (Nat.not_lt_zero _ hr).elim⟩
  | d + 1, b => by
    obtain ⟨k', hk'⟩ := exists_fin_testBit d (fun r ↦ b r.succ)
    let bit0 : ℕ := if b 0 then 1 else 0
    have hklt : bit0 + 2 * k'.val < 2 ^ (d + 1) := by
      have hbit0 : bit0 ≤ 1 := by dsimp [bit0]; split_ifs <;> omega
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hk'lt : k'.val < 2 ^ d := k'.isLt
      omega
    refine ⟨⟨bit0 + 2 * k'.val, hklt⟩, fun r hr ↦ ?_⟩
    cases r with
    | zero =>
      rw [Nat.testBit_zero]
      dsimp [bit0]
      by_cases hb0 : b 0 = true
      · have hmod : (1 + 2 * k'.val) % 2 = 1 := by omega
        simp [hb0, hmod]
      · have hb0f : b 0 = false := Bool.eq_false_iff.mpr hb0
        simp [hb0f]
    | succ r' =>
      have hbit0 : bit0 ≤ 1 := by dsimp [bit0]; split_ifs <;> omega
      rw [Nat.testBit_succ, show (bit0 + 2 * k'.val) / 2 = k'.val by omega]
      exact hk' r' (Nat.lt_of_succ_lt_succ hr)

/-- For $m \ge 1$, an $m \times n$ matrix $M$ is $m$-Hadamardesque if and only if every column has
strictly positive top entry and constant coordinate modulus equal to that top entry. -/
theorem isHadamardesque_iff_equal_modulus {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} :
    IsHadamardesque M ↔ ∀ j : Fin n, 0 < M ⟨0, hm⟩ j ∧ ∀ i : Fin m, |M i j| = M ⟨0, hm⟩ j := by
  rw [isHadamardesque_iff]
  constructor
  · intro hM j
    obtain ⟨k, p, hp, hcol⟩ := hM j
    have htop : M ⟨0, hm⟩ j = p := by
      simpa [truthTable_zero_apply hm k] using congrFun hcol ⟨0, hm⟩
    refine ⟨htop ▸ hp, fun i ↦ ?_⟩
    have hi := congrFun hcol i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, abs_mul, abs_of_pos hp, htop]
    rcases truthTable_entry_eq_one_or_neg_one m i k with ht | ht <;> simp [ht]
  · intro h j
    obtain ⟨htop, habs⟩ := h j
    obtain ⟨k, hk⟩ :=
      exists_fin_testBit (m - 1) fun r ↦ decide (M ⟨r.val + 1, by omega⟩ j < 0)
    refine ⟨k, M ⟨0, hm⟩ j, htop, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, truthTable_apply]
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hm⟩ := Fin.ext hi0
      subst hieq
      simp
    · simp only [hi0, ↓reduceIte]
      have hlt : i.val - 1 < m - 1 := by omega
      rw [hk (i.val - 1) hlt]
      have hidx : (⟨(⟨i.val - 1, hlt⟩ : Fin (m - 1)).val + 1, by omega⟩ : Fin m) = i := by
        ext
        dsimp
        omega
      rw [hidx]
      rcases (abs_eq (le_of_lt htop)).mp (habs i) with hpos | hneg
      · have hnotlt : ¬ M ⟨0, hm⟩ j < 0 := by linarith
        simp [hpos, hnotlt]
      · have hnegtop : -M ⟨0, hm⟩ j < 0 := by linarith
        simp [hneg, hnegtop]

/-- Every top-row entry of an $m$-Hadamardesque matrix ($m \ge 1$) is strictly positive. -/
theorem isHadamardesque_top_pos {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsHadamardesque M) (j : Fin n) :
    0 < M ⟨0, hm⟩ j :=
  ((isHadamardesque_iff_equal_modulus hm).mp hM j).1

private lemma exists_col_eq_top_mul_truthTable {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) (j : Fin n) :
    ∃ k : Fin (2 ^ (m - 1)), ∀ i : Fin m, M i j = M ⟨0, hm⟩ j * truthTable m i k := by
  obtain ⟨k, p, _, hcol⟩ := isHadamardesque_iff.mp hM j
  have htop : M ⟨0, hm⟩ j = p := by
    simpa [truthTable_zero_apply hm k] using congrFun hcol ⟨0, hm⟩
  exact ⟨k, fun i ↦ by simpa [htop] using congrFun hcol i⟩

/-- Canonical truth-table column index in `Fin (2 ^ (m - 1))` associated to column `j` of an
$m$-Hadamardesque matrix $M$ ($m \ge 1$). -/
noncomputable def hadamardesqueColIdx {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsHadamardesque M) (j : Fin n) : Fin (2 ^ (m - 1)) :=
  (exists_col_eq_top_mul_truthTable hm hM j).choose

/-- Each column `j` of an $m$-Hadamardesque matrix $M$ ($m \ge 1$) equals its top-row entry
`M ⟨0, hm⟩ j` times column `hadamardesqueColIdx hm hM j` of `truthTable m`. -/
theorem hadamardesqueColIdx_spec {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsHadamardesque M) (i : Fin m) (j : Fin n) :
    M i j = M ⟨0, hm⟩ j * truthTable m i (hadamardesqueColIdx hm hM j) :=
  (exists_col_eq_top_mul_truthTable hm hM j).choose_spec i

/-- Uniqueness of `hadamardesqueColIdx`: any column of `truthTable m` scaling to column `j` of $M$
coincides with `hadamardesqueColIdx hm hM j`. -/
theorem hadamardesqueColIdx_unique {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsHadamardesque M) (j : Fin n) {k : Fin (2 ^ (m - 1))} {p : ℝ}
    (hcol : ∀ i : Fin m, M i j = p * truthTable m i k) :
    hadamardesqueColIdx hm hM j = k := by
  have hp_eq : M ⟨0, hm⟩ j = p := by simpa [truthTable_zero_apply hm k] using hcol ⟨0, hm⟩
  have hne : M ⟨0, hm⟩ j ≠ 0 := ne_of_gt (isHadamardesque_top_pos hm hM j)
  apply truthTable_col_injective m
  ext i
  refine mul_left_cancel₀ hne ?_
  rw [← hadamardesqueColIdx_spec hm hM i j, hcol i, hp_eq]

/-- Explicit fiberwise formula for `colRepVec M` on an $m$-Hadamardesque matrix ($m \ge 1$) in
terms of `hadamardesqueColIdx` and squared top-row weights. -/
theorem colRepVec_apply_of_isHadamardesque {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) (x : Fin (2 ^ (m - 1))) :
    colRepVec M x =
      ∑ j ∈ Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x), (M ⟨0, hm⟩ j) ^ 2 :=
  colRepVec_eq_sum_filter_sq hm (isHadamardesque_top_pos hm hM) (hadamardesqueColIdx_spec hm hM) x

/-- The sum of all coordinates of `colRepVec M` for an $m$-Hadamardesque matrix ($m \ge 1$) equals
the sum of squared top-row entries across all columns. -/
theorem sum_colRepVec_of_isHadamardesque {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) :
    ∑ x : Fin (2 ^ (m - 1)), colRepVec M x = ∑ j : Fin n, (M ⟨0, hm⟩ j) ^ 2 := by
  simp_rw [colRepVec_apply_of_isHadamardesque hm hM, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- For $m \ge 1$, a matrix with entries in $\{1, -1\}$ is $m$-Hadamardesque if and only if its
top row consists entirely of $1$'s. -/
theorem isHadamardesque_of_pm_one_iff {m n : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin n) ℝ}
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    IsHadamardesque M ↔ ∀ j : Fin n, M ⟨0, hm⟩ j = 1 := by
  rw [isHadamardesque_iff_equal_modulus hm]
  constructor
  · intro h j
    rcases hpm ⟨0, hm⟩ j with h1 | hneg1
    · exact h1
    · linarith [(h j).1]
  · intro htop j
    rw [htop j]
    exact ⟨zero_lt_one, fun i ↦ by rcases hpm i j with hi | hi <;> simp [hi]⟩

/-- For an $m$-Hadamardesque matrix ($m \ge 1$) with entries in $\{1, -1\}$, the $x$-th coordinate
of `colRepVec M` equals the multiplicity of column $x$ of `truthTable m` among the columns of $M$.
-/
theorem colRepVec_apply_of_isHadamardesque_pm_one {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) (x : Fin (2 ^ (m - 1))) :
    colRepVec M x =
      ((Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x)).card : ℝ) := by
  rw [colRepVec_apply_of_isHadamardesque hm hM x]
  simp [(isHadamardesque_of_pm_one_iff hm hpm).mp hM]

/-- For an $m \times n$ $m$-Hadamardesque matrix ($m \ge 1$) with entries in $\{1, -1\}$, the
coordinates of `colRepVec M` sum to $n$. -/
theorem sum_colRepVec_of_isHadamardesque_pm_one {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    ∑ x : Fin (2 ^ (m - 1)), colRepVec M x = n := by
  rw [sum_colRepVec_of_isHadamardesque hm hM]
  simp [(isHadamardesque_of_pm_one_iff hm hpm).mp hM]

/-- Predicate asserting that a vector $v \in \mathbb{R}^k$ has entries in $\{0, 1\}$ with exactly
$c$ ones and $k - c$ zeros. -/
def HasZeroOneCount {k : ℕ} (c : ℕ) (v : Fin k → ℝ) : Prop :=
  (∀ x, v x = 1 ∨ v x = 0) ∧
    { x : Fin k | v x = 1 }.ncard = c ∧
    { x : Fin k | v x = 0 }.ncard = k - c

lemma hasZeroOneCount_def {k : ℕ} (c : ℕ) (v : Fin k → ℝ) :
    HasZeroOneCount c v =
      ((∀ x, v x = 1 ∨ v x = 0) ∧
        { x : Fin k | v x = 1 }.ncard = c ∧
        { x : Fin k | v x = 0 }.ncard = k - c) := by
  rfl

@[grind =]
theorem hasZeroOneCount_iff {k : ℕ} {c : ℕ} {v : Fin k → ℝ} :
    HasZeroOneCount c v ↔
      (∀ x, v x = 1 ∨ v x = 0) ∧
        { x : Fin k | v x = 1 }.ncard = c ∧
        { x : Fin k | v x = 0 }.ncard = k - c :=
  Iff.rfl

private lemma ncard_setOf_eq_card_filter {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    { x : Fin k | P x }.ncard = (Finset.univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

/-- If $v \in \{0, 1\}^k$ has `ncard` of its $1$-support equal to $c$, then the $0$-support
automatically has `ncard` equal to $k - c$, so `HasZeroOneCount c v` holds. -/
theorem hasZeroOneCount_of_ncard_one {k c : ℕ} {v : Fin k → ℝ}
    (h01 : ∀ x, v x = 1 ∨ v x = 0) (hone : { x : Fin k | v x = 1 }.ncard = c) :
    HasZeroOneCount c v := by
  classical
  refine ⟨h01, hone, ?_⟩
  rw [ncard_setOf_eq_card_filter] at hone ⊢
  have hcompl :
      Finset.univ.filter (fun x ↦ v x = 0) = (Finset.univ.filter (fun x ↦ v x = 1))ᶜ := by
    ext x
    rcases h01 x with hx | hx <;> simp [hx]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hone]

/-- For a square $m \times m$ $m$-Hadamardesque matrix ($m \ge 1$) whose `colRepVec` satisfies
`HasZeroOneCount m`, `hadamardesqueColIdx hm hM` maps `Set.univ` bijectively onto the $1$-support
`{ x | colRepVec M x = 1 }`. -/
theorem hadamardesqueColIdx_bijective_of_square_hasZeroOneCount {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsHadamardesque M)
    (hv : HasZeroOneCount m (colRepVec M)) :
    Set.BijOn (hadamardesqueColIdx hm hM) Set.univ { x | colRepVec M x = 1 } := by
  classical
  let S : Finset (Fin (2 ^ (m - 1))) := Finset.univ.filter (fun x ↦ colRepVec M x = 1)
  have hcardS : S.card = m := by
    rw [← ncard_setOf_eq_card_filter]
    exact hv.2.1
  have hmaps : ∀ j : Fin m, colRepVec M (hadamardesqueColIdx hm hM j) = 1 := by
    intro j
    have hpos : 0 < colRepVec M (hadamardesqueColIdx hm hM j) := by
      rw [colRepVec_apply_of_isHadamardesque hm hM (hadamardesqueColIdx hm hM j)]
      have hmem :
          j ∈ Finset.univ.filter
            (fun j' ↦ hadamardesqueColIdx hm hM j' = hadamardesqueColIdx hm hM j) := by simp
      exact lt_of_lt_of_le (pow_pos (isHadamardesque_top_pos hm hM j) 2)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem)
    rcases hv.1 (hadamardesqueColIdx hm hM j) with h1 | h0
    · exact h1
    · linarith
  have hsurjS : S ⊆ Finset.univ.image (hadamardesqueColIdx hm hM) := by
    intro x hx
    have hx1 : colRepVec M x = 1 := (Finset.mem_filter.mp hx).2
    rw [colRepVec_apply_of_isHadamardesque hm hM x] at hx1
    have hne : (Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x)).Nonempty := by
      by_contra hempty
      have heq0 : Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hempty
      rw [heq0] at hx1
      simp at hx1
    obtain ⟨j, hj⟩ := hne
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have himg_eq : Finset.univ.image (hadamardesqueColIdx hm hM) = S := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) hsurjS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps j⟩
  have hcard_img :
      (Finset.univ.image (hadamardesqueColIdx hm hM)).card =
        (Finset.univ : Finset (Fin m)).card := by
    rw [himg_eq, hcardS, Finset.card_univ, Fintype.card_fin]
  have hinjOn := Finset.injOn_of_card_image_eq hcard_img
  refine ⟨fun j _ ↦ hmaps j,
    fun j₁ _ j₂ _ heq ↦ hinjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) heq, ?_⟩
  intro x hx
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsurjS hxS)
  exact ⟨j, Set.mem_univ j, rfl⟩

/-- Every entry of a square $m \times m$ $m$-Hadamardesque matrix ($m \ge 1$) whose `colRepVec`
satisfies `HasZeroOneCount m` belongs to $\{1, -1\}$. -/
theorem entries_pm_one_of_square_hasZeroOneCount {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsHadamardesque M)
    (hv : HasZeroOneCount m (colRepVec M)) (i j : Fin m) :
    M i j = 1 ∨ M i j = -1 := by
  classical
  have hbij := hadamardesqueColIdx_bijective_of_square_hasZeroOneCount hm hM hv
  have hf1 : colRepVec M (hadamardesqueColIdx hm hM j) = 1 := hbij.mapsTo (Set.mem_univ j)
  rw [colRepVec_apply_of_isHadamardesque hm hM (hadamardesqueColIdx hm hM j)] at hf1
  have hfilt :
      Finset.univ.filter
        (fun j' ↦ hadamardesqueColIdx hm hM j' = hadamardesqueColIdx hm hM j) = {j} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun heq ↦ hbij.injOn (Set.mem_univ j') (Set.mem_univ j) heq, fun h ↦ h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton] at hf1
  have htop_pos : 0 < M ⟨0, hm⟩ j := isHadamardesque_top_pos hm hM j
  have htop_one : M ⟨0, hm⟩ j = 1 := by
    rcases sq_eq_one_iff.mp hf1 with h1 | hneg1
    · exact h1
    · linarith
  rw [hadamardesqueColIdx_spec hm hM i j, htop_one, one_mul]
  exact truthTable_entry_eq_one_or_neg_one m i (hadamardesqueColIdx hm hM j)

/-- For an $m \times n$ $m$-Hadamardesque matrix ($m \ge 1$) with entries in $\{1, -1\}$,
`HasZeroOneCount n (colRepVec M)` holds if and only if the columns of $M$ are pairwise distinct. -/
theorem hasZeroOneCount_colRepVec_iff_injective_cols {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    HasZeroOneCount n (colRepVec M) ↔
      Function.Injective fun j : Fin n ↦ fun i : Fin m ↦ M i j := by
  classical
  have htop := (isHadamardesque_of_pm_one_iff hm hpm).mp hM
  have hinj_iff :
      (Function.Injective fun j : Fin n ↦ fun i : Fin m ↦ M i j) ↔
        Function.Injective (hadamardesqueColIdx hm hM) := by
    refine ⟨fun hinj j₁ j₂ hfj ↦ hinj (funext fun i ↦ ?_),
      fun hinj j₁ j₂ hcol ↦ hinj (truthTable_col_injective m (funext fun i ↦ ?_))⟩
    · dsimp only
      rw [hadamardesqueColIdx_spec hm hM i j₁, hadamardesqueColIdx_spec hm hM i j₂, hfj,
        htop j₁, htop j₂]
    · simpa [hadamardesqueColIdx_spec hm hM i, htop] using congrFun hcol i
  rw [hinj_iff]
  constructor
  · intro hv j₁ j₂ hfj
    have hcard_cast :=
      colRepVec_apply_of_isHadamardesque_pm_one hm hM hpm (hadamardesqueColIdx hm hM j₁)
    have hle1 :
        (Finset.univ.filter
          (fun j ↦ hadamardesqueColIdx hm hM j = hadamardesqueColIdx hm hM j₁)).card ≤ 1 := by
      rcases hv.1 (hadamardesqueColIdx hm hM j₁) with h1 | h0
      · rw [h1] at hcard_cast; exact_mod_cast hcard_cast.symm.le
      · rw [h0] at hcard_cast
        have hzero :
            (Finset.univ.filter
              (fun j ↦ hadamardesqueColIdx hm hM j = hadamardesqueColIdx hm hM j₁)).card = 0 := by
          exact_mod_cast hcard_cast.symm
        omega
    exact Finset.card_le_one_iff.mp hle1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hfj.symm⟩)
  · intro hinj
    have h01 : ∀ x : Fin (2 ^ (m - 1)), colRepVec M x = 1 ∨ colRepVec M x = 0 := fun x ↦ by
      rw [colRepVec_apply_of_isHadamardesque_pm_one hm hM hpm x]
      have hle1 : (Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x)).card ≤ 1 :=
        Finset.card_le_one_iff.mpr fun {j₁ j₂} hj₁ hj₂ ↦ hinj <| by
          rw [(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inr (by exact_mod_cast h0)
      · exact Or.inl (by exact_mod_cast h1)
    refine hasZeroOneCount_of_ncard_one h01 ?_
    rw [ncard_setOf_eq_card_filter]
    have hfilter_eq :
        Finset.univ.filter (fun x ↦ colRepVec M x = 1) =
          Finset.univ.image (hadamardesqueColIdx hm hM) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        colRepVec_apply_of_isHadamardesque_pm_one hm hM hpm x]
      refine ⟨fun hcard ↦ ?_, ?_⟩
      · have hcard1 :
            (Finset.univ.filter (fun j ↦ hadamardesqueColIdx hm hM j = x)).card = 1 := by
          exact_mod_cast hcard
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hmem : j ∈ Finset.univ.filter (fun j' ↦ hadamardesqueColIdx hm hM j' = x) := by
          simp [hj]
        exact ⟨j, (Finset.mem_filter.mp hmem).2⟩
      · rintro ⟨j, rfl⟩
        have hfilt :
            Finset.univ.filter
              (fun j' ↦ hadamardesqueColIdx hm hM j' = hadamardesqueColIdx hm hM j) = {j} := by
          ext j'; simp [hinj.eq_iff]
        rw [hfilt]; simp
    rw [hfilter_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The truth-table matrix `truthTable m` is $m$-Hadamardesque for every $m$. -/
theorem isHadamardesque_truthTable (m : ℕ) : IsHadamardesque (truthTable m) := by
  rw [isHadamardesque_iff]
  exact fun k ↦ ⟨k, 1, zero_lt_one, by simp⟩

/-- For $m \ge 1$, the Column Representation Vector of `truthTable m` is the all-ones vector. -/
theorem colRepVec_truthTable {m : ℕ} (hm : 0 < m) :
    colRepVec (truthTable m) = fun _ ↦ 1 := by
  ext x
  rw [colRepVec_eq_sum_filter_sq hm (M := truthTable m) (k := id) (p := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun i j ↦ by simp) x]
  simp [Finset.filter_eq']

/-! ### 2. Explicit $4 \times 6$ Matrix Example -/

/-- The concrete $4 \times 6$ $4$-Hadamardesque matrix whose Column Representation Vector is
$(7, 9, 0, 0, 5, 1, 0, 1)$. -/
noncomputable def exampleMatrix4x6 : Matrix (Fin 4) (Fin 6) ℝ :=
  !![2, 1, Real.sqrt 3, 1, Real.sqrt 5, 3;
     2, -1, Real.sqrt 3, -1, Real.sqrt 5, -3;
     2, 1, Real.sqrt 3, -1, Real.sqrt 5, 3;
     2, -1, Real.sqrt 3, -1, -Real.sqrt 5, 3]

lemma exampleMatrix4x6_def :
    exampleMatrix4x6 =
      !![2, 1, Real.sqrt 3, 1, Real.sqrt 5, 3;
         2, -1, Real.sqrt 3, -1, Real.sqrt 5, -3;
         2, 1, Real.sqrt 3, -1, Real.sqrt 5, 3;
         2, -1, Real.sqrt 3, -1, -Real.sqrt 5, 3] := by
  rfl

private def exampleColIdx : Fin 6 → Fin (2 ^ (4 - 1)) :=
  ![0, 5, 0, 7, 4, 1]

private noncomputable def exampleColScale : Fin 6 → ℝ :=
  ![2, 1, Real.sqrt 3, 1, Real.sqrt 5, 3]

private lemma exampleColScale_pos (j : Fin 6) : 0 < exampleColScale j := by
  fin_cases j <;> simp [exampleColScale]

private lemma exampleMatrix4x6_eq_scale_mul_truthTable (i : Fin 4) (j : Fin 6) :
    exampleMatrix4x6 i j = exampleColScale j * truthTable 4 i (exampleColIdx j) := by
  fin_cases i <;> fin_cases j <;>
    simp [exampleMatrix4x6, exampleColScale, exampleColIdx, truthTable_apply, Nat.testBit_succ]

/-- The $4 \times 6$ matrix `exampleMatrix4x6` is $4$-Hadamardesque. -/
theorem isHadamardesque_exampleMatrix4x6 : IsHadamardesque exampleMatrix4x6 := by
  rw [isHadamardesque_iff]
  intro j
  refine ⟨exampleColIdx j, exampleColScale j, exampleColScale_pos j, ?_⟩
  ext i
  exact exampleMatrix4x6_eq_scale_mul_truthTable i j

/-- The Column Representation Vector of `exampleMatrix4x6` is `(7, 9, 0, 0, 5, 1, 0, 1)`. -/
theorem colRepVec_exampleMatrix4x6 :
    colRepVec exampleMatrix4x6 = ![7, 9, 0, 0, 5, 1, 0, 1] := by
  ext x
  rw [colRepVec_eq_sum_filter_sq (by decide : 0 < 4) exampleColScale_pos
    exampleMatrix4x6_eq_scale_mul_truthTable x, Finset.sum_filter]
  simp_rw [Fin.ext_iff]
  fin_cases x <;> norm_num [Fin.sum_univ_six, exampleColIdx, exampleColScale]

/-! ### 3. Pairwise Row Dot Products via `colRepVec` -/

/-- For $i < j$ in `Fin m` ($m \ge 1$), the dot product of rows $i$ and $j$ of an $m$-Hadamardesque
matrix $M$ equals the dot product of `colRepVec M` with row `pairIdx i j hij` of
`colPairwiseTruthTable m`. -/
theorem dotProduct_row_eq_dotProduct_colRepVec {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) {i j : Fin m} (hij : i < j) :
    dotProduct (M i) (M j) =
      dotProduct (colRepVec M) (colPairwiseTruthTable m (pairIdx i j hij)) := by
  classical
  change (∑ c : Fin n, M i c * M j c) =
    ∑ x : Fin (2 ^ (m - 1)), colRepVec M x * colPairwiseTruthTable m (pairIdx i j hij) x
  have hlhs :
      (∑ c : Fin n, M i c * M j c) =
        ∑ c : Fin n,
          (M ⟨0, hm⟩ c) ^ 2 *
            colPairwiseTruthTable m (pairIdx i j hij) (hadamardesqueColIdx hm hM c) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hadamardesqueColIdx_spec hm hM i c, hadamardesqueColIdx_spec hm hM j c,
      colPairwiseTruthTable_pairIdx m hij (hadamardesqueColIdx hm hM c)]
    ring
  rw [hlhs]
  simp_rw [colRepVec_apply_of_isHadamardesque hm hM, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

/-- Vector-level identity expressing the strict upper-triangular row dot products of an
$m$-Hadamardesque matrix as `colPairwiseTruthTable m *ᵥ colRepVec M`. -/
theorem rowPairwiseDotProduct_eq_mulVec_colRepVec {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M) :
    rowPairwiseDotProduct M = colPairwiseTruthTable m *ᵥ colRepVec M := by
  refine ext_pairIdx fun i j hij ↦ ?_
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [rowPairwiseDotProduct_pairIdx]
  change dotProduct (M i) (M j) =
    dotProduct (colPairwiseTruthTable m (pairIdx i j hij)) (colRepVec M)
  rw [dotProduct_comm (colPairwiseTruthTable m (pairIdx i j hij))]
  exact dotProduct_row_eq_dotProduct_colRepVec hm hM hij

/-! ### 4. Realization Engines and Constant-Modulus Obstruction -/

private noncomputable def replicatedColEquiv {k : ℕ} (count : Fin k → ℕ) :
    Fin (Fintype.card (Σ x : Fin k, Fin (count x))) ≃ Σ x : Fin k, Fin (count x) :=
  (Fintype.equivFin (Σ x : Fin k, Fin (count x))).symm

private noncomputable def replicatedTruthTable (m : ℕ) (count : Fin (2 ^ (m - 1)) → ℕ)
    (scale : Fin (2 ^ (m - 1)) → ℝ) :
    Matrix (Fin m) (Fin (Fintype.card (Σ x : Fin (2 ^ (m - 1)), Fin (count x)))) ℝ :=
  Matrix.of fun i j ↦
    let s := replicatedColEquiv count j
    scale s.1 * truthTable m i s.1

private lemma replicatedTruthTable_pos_cols {k : ℕ} {count : Fin k → ℕ}
    (hex : ∃ x, 0 < count x) :
    0 < Fintype.card (Σ x : Fin k, Fin (count x)) := by
  obtain ⟨x, hx⟩ := hex
  exact Fintype.card_pos_iff.mpr ⟨⟨x, ⟨0, hx⟩⟩⟩

private lemma isHadamardesque_replicatedTruthTable {m : ℕ} {count : Fin (2 ^ (m - 1)) → ℕ}
    {scale : Fin (2 ^ (m - 1)) → ℝ} (hscale : ∀ x, 0 < count x → 0 < scale x) :
    IsHadamardesque (replicatedTruthTable m count scale) := by
  rw [isHadamardesque_iff]
  intro j
  let s := replicatedColEquiv count j
  exact ⟨s.1, scale s.1, hscale s.1 (Nat.zero_lt_of_lt s.2.isLt), rfl⟩

private lemma colRepVec_replicatedTruthTable {m : ℕ} (hm : 0 < m)
    {count : Fin (2 ^ (m - 1)) → ℕ} {scale : Fin (2 ^ (m - 1)) → ℝ}
    (hscale : ∀ x, 0 < count x → 0 < scale x) (x : Fin (2 ^ (m - 1))) :
    colRepVec (replicatedTruthTable m count scale) x = (count x : ℝ) * (scale x) ^ 2 := by
  classical
  let e := replicatedColEquiv count
  have hp : ∀ j, 0 < scale (e j).1 := fun j ↦ hscale (e j).1 (Nat.zero_lt_of_lt (e j).2.isLt)
  rw [colRepVec_eq_sum_filter_sq hm (M := replicatedTruthTable m count scale)
    hp (fun _ _ ↦ rfl) x]
  have hsum_sigma :
      (∑ j ∈ Finset.univ.filter (fun j ↦ (e j).1 = x), (scale (e j).1) ^ 2) =
        ∑ s ∈ Finset.univ.filter (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x),
          (scale s.1) ^ 2 :=
    Finset.sum_equiv e (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hsum_sigma]
  have hconst :
      (∑ s ∈ Finset.univ.filter (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x),
          (scale s.1) ^ 2) =
        ((Finset.univ.filter
            (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x)).card : ℝ) *
          (scale x) ^ 2 := by
    have hcongr :
        (∑ s ∈ Finset.univ.filter (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x),
            (scale s.1) ^ 2) =
          ∑ _s ∈ Finset.univ.filter (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x),
            (scale x) ^ 2 :=
      Finset.sum_congr rfl fun _ hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 2
  have hcard :
      (Finset.univ.filter (fun s : Σ y : Fin (2 ^ (m - 1)), Fin (count y) ↦ s.1 = x)).card =
        (Finset.univ : Finset (Fin (count x))).card := by
    refine Finset.card_bij (fun s hs ↦ (Finset.mem_filter.mp hs).2 ▸ s.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ⟨x₁, a₁⟩ h₁ ⟨x₂, a₂⟩ h₂ heq
      rcases Finset.mem_filter.mp h₁ with ⟨-, rfl⟩
      rcases Finset.mem_filter.mp h₂ with ⟨-, rfl⟩
      simpa using heq
    · exact fun a _ ↦ ⟨⟨x, a⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  simpa using hcard

/-- Every strictly positive vector $v \in \mathbb{R}^{2^{m-1}}$ ($m \ge 1$) is the Column
Representation Vector of an explicit $m \times 2^{m-1}$ $m$-Hadamardesque matrix. -/
theorem exists_isHadamardesque_of_pos_vec {m : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℝ} (hv : ∀ k, 0 < v k) :
    ∃ M : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ, IsHadamardesque M ∧ colRepVec M = v := by
  let M : Matrix (Fin m) (Fin (2 ^ (m - 1))) ℝ :=
    Matrix.of fun i k ↦ Real.sqrt (v k) * truthTable m i k
  have hsqrt_pos : ∀ k, 0 < Real.sqrt (v k) := fun k ↦ Real.sqrt_pos.mpr (hv k)
  refine ⟨M, (isHadamardesque_iff.mpr fun k ↦ ⟨k, Real.sqrt (v k), hsqrt_pos k, rfl⟩), ?_⟩
  ext x
  rw [colRepVec_eq_sum_filter_sq hm (M := M) hsqrt_pos (k := id) (fun _ _ ↦ rfl) x]
  simp [Finset.filter_eq', Real.sq_sqrt (le_of_lt (hv x))]

/-- Every nonzero non-negative vector $v \in \mathbb{R}^{2^{m-1}}$ ($m \ge 1$) is the Column
Representation Vector of an $m \times n$ $m$-Hadamardesque matrix with $n > 0$. -/
theorem exists_isHadamardesque_of_nonneg_vec {m : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℝ} (hv : ∀ k, 0 ≤ v k) (hpos : ∃ k, 0 < v k) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ colRepVec M = v := by
  classical
  let count : Fin (2 ^ (m - 1)) → ℕ := fun k ↦ if 0 < v k then 1 else 0
  let scale : Fin (2 ^ (m - 1)) → ℝ := fun k ↦ Real.sqrt (v k)
  have hscale : ∀ k, 0 < count k → 0 < scale k := by
    intro k hk
    dsimp [count] at hk
    split_ifs at hk with hvk
    · exact Real.sqrt_pos.mpr hvk
    · omega
  obtain ⟨k₀, hk₀⟩ := hpos
  refine ⟨_, replicatedTruthTable m count scale,
    replicatedTruthTable_pos_cols ⟨k₀, by simp [count, hk₀]⟩,
    isHadamardesque_replicatedTruthTable hscale, ?_⟩
  ext x
  rw [colRepVec_replicatedTruthTable hm hscale x]
  dsimp [count, scale]
  split_ifs with hvx
  · simp [Real.sq_sqrt (hv x)]
  · simp [le_antisymm (not_lt.mp hvx) (hv x)]

/-- Every vector $v \in \{0, 1\}^{2^{m-1}}$ ($m \ge 1$) satisfying `HasZeroOneCount c v` is the
Column Representation Vector of an $m \times c$ $m$-Hadamardesque matrix with entries in
$\{1, -1\}$. -/
theorem exists_zeroOne_isHadamardesque {m c : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℝ} (hv : HasZeroOneCount c v) :
    ∃ M : Matrix (Fin m) (Fin c) ℝ,
      IsHadamardesque M ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧ colRepVec M = v := by
  classical
  let S : Finset (Fin (2 ^ (m - 1))) := Finset.univ.filter (fun k ↦ v k = 1)
  have hcard : S.card = c := by rw [← ncard_setOf_eq_card_filter]; exact hv.2.1
  let e : Fin c ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin m) (Fin c) ℝ := Matrix.of fun i j ↦ truthTable m i (e j).1
  refine ⟨M, isHadamardesque_iff.mpr fun j ↦ ⟨(e j).1, 1, zero_lt_one, by ext i; simp [M]⟩,
    fun i j ↦ truthTable_entry_eq_one_or_neg_one m i (e j).1, ?_⟩
  ext x
  rw [colRepVec_eq_sum_filter_sq hm (M := M) (p := fun _ ↦ 1) (k := fun j ↦ (e j).1)
    (fun _ ↦ zero_lt_one) (fun i j ↦ by simp [M]) x]
  rcases hv.1 x with hx1 | hx0
  · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
    have hfilt : Finset.univ.filter (fun j : Fin c ↦ (e j).1 = x) = {e.symm ⟨x, hxS⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun heq ↦ e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext heq),
        fun h ↦ by subst h; simp⟩
    simp [hfilt, hx1]
  · have hfilt : Finset.univ.filter (fun j : Fin c ↦ (e j).1 = x) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      linarith [heq ▸ (Finset.mem_filter.mp (e j).2).2]
    simp [hfilt, hx0]

/-- Non-uniqueness across column counts: every strictly positive vector
$v \in \mathbb{R}^{2^{m-1}}$ ($m \ge 1$) is realized by $m$-Hadamardesque matrices of two distinct
positive column counts. -/
theorem exists_ne_isHadamardesque_same_colRepVec {m : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℝ} (hv : ∀ k, 0 < v k) :
    ∃ (n₁ n₂ : ℕ) (M₁ : Matrix (Fin m) (Fin n₁) ℝ) (M₂ : Matrix (Fin m) (Fin n₂) ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ ≠ n₂ ∧
        IsHadamardesque M₁ ∧ IsHadamardesque M₂ ∧
        colRepVec M₁ = v ∧ colRepVec M₂ = v := by
  obtain ⟨M₁, hM₁, hv₁⟩ := exists_isHadamardesque_of_pos_vec hm hv
  let count : Fin (2 ^ (m - 1)) → ℕ := fun _ ↦ 2
  let scale : Fin (2 ^ (m - 1)) → ℝ := fun k ↦ Real.sqrt (v k / 2)
  have hscale : ∀ k, 0 < count k → 0 < scale k := fun k _ ↦
    Real.sqrt_pos.mpr (div_pos (hv k) zero_lt_two)
  have hn₁ : 0 < 2 ^ (m - 1) := by positivity
  have hcard₂ : Fintype.card (Σ _ : Fin (2 ^ (m - 1)), Fin 2) = 2 * 2 ^ (m - 1) := by
    simp [Fintype.card_sigma, mul_comm]
  refine ⟨2 ^ (m - 1), Fintype.card (Σ x : Fin (2 ^ (m - 1)), Fin (count x)),
    M₁, replicatedTruthTable m count scale, hn₁, ?_, ?_, hM₁,
    isHadamardesque_replicatedTruthTable hscale, hv₁, ?_⟩
  · change 0 < Fintype.card (Σ _ : Fin (2 ^ (m - 1)), Fin 2); omega
  · change 2 ^ (m - 1) ≠ Fintype.card (Σ _ : Fin (2 ^ (m - 1)), Fin 2); omega
  · ext x
    rw [colRepVec_replicatedTruthTable hm hscale x]
    dsimp [count, scale]
    rw [Real.sq_sqrt (le_of_lt (div_pos (hv x) zero_lt_two))]
    ring

/-- Rational-entry realization: for every strictly positive rational vector
$v \in \mathbb{Q}^{2^{m-1}}$ ($m \ge 1$), taking $p_k q_k$ copies of $(1 / q_k) c_k$ where
$v_k = p_k / q_k$ yields an $m \times n$ $m$-Hadamardesque matrix ($n > 0$) with rational entries
whose Column Representation Vector is $v$. -/
theorem exists_rat_entries_isHadamardesque_of_pos_vec {m : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℚ} (hv : ∀ k, 0 < v k) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ IsHadamardesque M ∧ (∀ i j, ∃ q : ℚ, M i j = (q : ℝ)) ∧
        colRepVec M = fun k ↦ (v k : ℝ) := by
  let count : Fin (2 ^ (m - 1)) → ℕ := fun k ↦ (v k).num.natAbs * (v k).den
  let scale : Fin (2 ^ (m - 1)) → ℝ := fun k ↦ (1 : ℝ) / ((v k).den : ℝ)
  have hcount_pos : ∀ k, 0 < count k := fun k ↦
    Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr (hv k)))) (v k).den_pos
  have hscale_pos : ∀ k, 0 < count k → 0 < scale k := fun k _ ↦
    div_pos zero_lt_one (Nat.cast_pos.mpr (v k).den_pos)
  refine ⟨_, replicatedTruthTable m count scale,
    replicatedTruthTable_pos_cols ⟨⟨0, by positivity⟩, hcount_pos _⟩,
    isHadamardesque_replicatedTruthTable hscale_pos, ?_, ?_⟩
  · intro i j
    let s := replicatedColEquiv count j
    change ∃ q : ℚ, scale s.1 * truthTable m i s.1 = (q : ℝ)
    rcases truthTable_entry_eq_one_or_neg_one m i s.1 with ht | ht
    · exact ⟨(1 : ℚ) / (v s.1).den, by simp [scale, ht]⟩
    · exact ⟨-((1 : ℚ) / (v s.1).den), by simp [scale, ht]⟩
  · ext k
    rw [colRepVec_replicatedTruthTable hm hscale_pos k]
    dsimp [count, scale]
    have hnum_nat : ((v k).num.natAbs : ℤ) = (v k).num :=
      Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr (hv k)))
    have hnum_cast : (((v k).num.natAbs : ℕ) : ℝ) = ((v k).num : ℝ) := by
      rw [← Int.cast_natCast, hnum_nat]
    have hden_ne : ((v k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v k).den_nz
    rw [Nat.cast_mul, hnum_cast, Rat.cast_def]
    field_simp

/-- Constant-rational-modulus realization: for every strictly positive rational vector
$v \in \mathbb{Q}^{2^{m-1}}$ ($m \ge 1$), clearing column denominators via
$d = \mathrm{lcm}_k \, q_k$ yields $r = 1 / d \in \mathbb{Q}_{> 0}$ and an $m \times n$
$m$-Hadamardesque matrix ($n > 0$) with entries in $\{r, -r\}$ whose Column Representation Vector
is $v$. -/
theorem exists_rat_const_modulus_isHadamardesque_of_pos_vec {m : ℕ} (hm : 0 < m)
    {v : Fin (2 ^ (m - 1)) → ℚ} (hv : ∀ k, 0 < v k) :
    ∃ (n : ℕ) (r : ℚ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < n ∧ 0 < r ∧ IsHadamardesque M ∧
        (∀ i j, M i j = (r : ℝ) ∨ M i j = -(r : ℝ)) ∧
        colRepVec M = fun k ↦ (v k : ℝ) := by
  let d : ℕ := Finset.univ.lcm fun k : Fin (2 ^ (m - 1)) ↦ (v k).den
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    obtain ⟨k, -, hk0⟩ := Finset.lcm_eq_zero_iff.mp hd0
    exact (v k).den_nz hk0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let r : ℚ := 1 / (d : ℚ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let count : Fin (2 ^ (m - 1)) → ℕ := fun k ↦
    (v k).num.natAbs * (v k).den * (d / (v k).den) ^ 2
  let scale : Fin (2 ^ (m - 1)) → ℝ := fun _ ↦ (r : ℝ)
  have hdiv_mul : ∀ k, (v k).den * (d / (v k).den) = d := fun k ↦
    Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ k))
  have hcount_pos : ∀ k, 0 < count k := by
    intro k
    have hnatAbs : 0 < (v k).num.natAbs :=
      Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr (hv k)))
    have hquot_pos : 0 < d / (v k).den := by
      rcases Nat.eq_zero_or_pos (d / (v k).den) with hq0 | hpos
      · exfalso
        have hmul := hdiv_mul k
        rw [hq0, mul_zero] at hmul
        exact hd_ne hmul.symm
      · exact hpos
    exact Nat.mul_pos (Nat.mul_pos hnatAbs (v k).den_pos) (pow_pos hquot_pos 2)
  have hscale_pos : ∀ k, 0 < count k → 0 < scale k := fun _ _ ↦ by
    dsimp [scale]
    exact_mod_cast hr_pos
  refine ⟨_, r, replicatedTruthTable m count scale,
    replicatedTruthTable_pos_cols ⟨⟨0, by positivity⟩, hcount_pos _⟩,
    hr_pos, isHadamardesque_replicatedTruthTable hscale_pos, ?_, ?_⟩
  · intro i j
    let s := replicatedColEquiv count j
    change scale s.1 * truthTable m i s.1 = (r : ℝ) ∨
      scale s.1 * truthTable m i s.1 = -(r : ℝ)
    rcases truthTable_entry_eq_one_or_neg_one m i s.1 with ht | ht
    · exact Or.inl (by simp [scale, ht])
    · exact Or.inr (by simp [scale, ht])
  · ext k
    rw [colRepVec_replicatedTruthTable hm hscale_pos k]
    dsimp [count, scale, r]
    have hnum_nat : ((v k).num.natAbs : ℤ) = (v k).num :=
      Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr (hv k)))
    have hnum_cast : (((v k).num.natAbs : ℕ) : ℝ) = ((v k).num : ℝ) := by
      rw [← Int.cast_natCast, hnum_nat]
    have hd_cast_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hden_ne : ((v k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v k).den_nz
    have hdiv_cast : ((v k).den : ℝ) * ((d / (v k).den : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast hdiv_mul k
    push_cast
    rw [hnum_cast, Rat.cast_def]
    field_simp
    calc
      ((v k).num : ℝ) * ((v k).den : ℝ) ^ 2 * ((d / (v k).den : ℕ) : ℝ) ^ 2
        = ((v k).num : ℝ) * (((v k).den : ℝ) * ((d / (v k).den : ℕ) : ℝ)) ^ 2 := by ring
      _ = ((v k).num : ℝ) * (d : ℝ) ^ 2 := by rw [hdiv_cast]

/-- Irrational column-doubling scaling: duplicating each column of an $m \times n$
$m$-Hadamardesque matrix ($m \ge 1$) with entries in $\{\pm r\}$ ($r \in \mathbb{Q}_{> 0}$) and
dividing by $\sqrt{2}$ yields an $m \times 2n$ $m$-Hadamardesque matrix with entries in
$\{\pm r / \sqrt{2}\}$, irrational modulus $r / \sqrt{2} > 0$, and identical `colRepVec`. -/
theorem exists_irrational_const_modulus_of_rat_const_modulus {m n : ℕ} (hm : 0 < m)
    {r : ℚ} (hr : 0 < r) {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsHadamardesque M)
    (hentries : ∀ i j, M i j = (r : ℝ) ∨ M i j = -(r : ℝ)) :
    ∃ (r' : ℝ) (M' : Matrix (Fin m) (Fin (2 * n)) ℝ),
      r' = (r : ℝ) / Real.sqrt 2 ∧ 0 < r' ∧ Irrational r' ∧ IsHadamardesque M' ∧
        (∀ i j, M' i j = r' ∨ M' i j = -r') ∧ colRepVec M' = colRepVec M := by
  classical
  let r' : ℝ := (r : ℝ) / Real.sqrt 2
  have hr_real : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr'_pos : 0 < r' := div_pos hr_real (Real.sqrt_pos.mpr zero_lt_two)
  have hirr : Irrational r' := irrational_sqrt_two.ratCast_div (ne_of_gt hr)
  let halfIdx : Fin (2 * n) → Fin n := fun j ↦ ⟨j.val / 2, by omega⟩
  let M' : Matrix (Fin m) (Fin (2 * n)) ℝ :=
    Matrix.of fun i j ↦ M i (halfIdx j) / Real.sqrt 2
  have htopM : ∀ j : Fin n, M ⟨0, hm⟩ j = (r : ℝ) := fun j ↦ by
    rcases hentries ⟨0, hm⟩ j with hpos_eq | hneg_eq
    · exact hpos_eq
    · linarith [isHadamardesque_top_pos hm hM j]
  have hM'_spec : ∀ (i : Fin m) (j : Fin (2 * n)),
      M' i j = r' * truthTable m i (hadamardesqueColIdx hm hM (halfIdx j)) := by
    intro i j
    dsimp [M', r']
    rw [hadamardesqueColIdx_spec hm hM i (halfIdx j), htopM (halfIdx j)]
    ring
  refine ⟨r', M', rfl, hr'_pos, hirr,
    isHadamardesque_iff.mpr fun j ↦
      ⟨hadamardesqueColIdx hm hM (halfIdx j), r', hr'_pos, funext fun i ↦ hM'_spec i j⟩,
    ?_, ?_⟩
  · intro i j
    dsimp [M', r']
    rcases hentries i (halfIdx j) with h1 | h2
    · exact Or.inl (by rw [h1])
    · exact Or.inr (by rw [h2, neg_div])
  · ext x
    rw [colRepVec_eq_sum_filter_sq hm (M := M') (fun _ ↦ hr'_pos) hM'_spec x,
      colRepVec_apply_of_isHadamardesque hm hM x]
    have hsq : r' ^ 2 = (r : ℝ) ^ 2 / 2 := by
      dsimp [r']
      rw [div_pow, Real.sq_sqrt zero_le_two]
    have hcard_double :
        (Finset.univ.filter
            (fun j : Fin (2 * n) ↦ hadamardesqueColIdx hm hM (halfIdx j) = x)).card =
          2 * (Finset.univ.filter
            (fun j₀ : Fin n ↦ hadamardesqueColIdx hm hM j₀ = x)).card := by
      let S₀ := Finset.univ.filter (fun j₀ : Fin n ↦ hadamardesqueColIdx hm hM j₀ = x)
      let S₁ := Finset.univ.filter
        (fun j : Fin (2 * n) ↦ hadamardesqueColIdx hm hM (halfIdx j) = x)
      change S₁.card = 2 * S₀.card
      have hbij : S₁.card = (Finset.univ ×ˢ S₀ : Finset (Fin 2 × Fin n)).card := by
        refine Finset.card_bij
          (fun j _ ↦ (⟨j.val % 2, by omega⟩, halfIdx j))
          (fun j hj ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
          (fun j₁ _ j₂ _ heq ↦ ?_)
          (fun ⟨b, j₀⟩ hmem ↦ ?_)
        · have hb : j₁.val % 2 = j₂.val % 2 := congrArg (fun p ↦ p.1.val) heq
          have hq : j₁.val / 2 = j₂.val / 2 := congrArg (fun p ↦ p.2.val) heq
          exact Fin.ext (by omega)
        · have hb : b.val < 2 := b.isLt
          have hj₀ : j₀.val < n := j₀.isLt
          refine ⟨⟨2 * j₀.val + b.val, by omega⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hhalf : halfIdx ⟨2 * j₀.val + b.val, by omega⟩ = j₀ := by
              ext; dsimp [halfIdx]; omega
            rw [hhalf]
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
          · ext <;> dsimp [halfIdx] <;> omega
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    simp_rw [htopM, Finset.sum_const, nsmul_eq_mul, hcard_double, hsq]
    push_cast
    ring

/-- In any $m \times n$ matrix whose entries all belong to $\{r, -r\}$, the dot product of any two
rows is an integer multiple of $r^2$. -/
theorem dotProduct_rows_eq_int_mul_sq_of_entries_pm {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {r : ℝ} (hM : ∀ i j, M i j = r ∨ M i j = -r) (i₁ i₂ : Fin m) :
    ∃ s : ℤ, dotProduct (M i₁) (M i₂) = (s : ℝ) * r ^ 2 := by
  have hterm : ∀ j : Fin n, ∃ s : ℤ, M i₁ j * M i₂ j = (s : ℝ) * r ^ 2 := fun j ↦ by
    rcases hM i₁ j with h₁ | h₁ <;> rcases hM i₂ j with h₂ | h₂
    · exact ⟨1, by rw [h₁, h₂]; ring⟩
    · exact ⟨-1, by rw [h₁, h₂]; ring⟩
    · exact ⟨-1, by rw [h₁, h₂]; ring⟩
    · exact ⟨1, by rw [h₁, h₂]; ring⟩
  choose s hs using hterm
  refine ⟨∑ j : Fin n, s j, ?_⟩
  change (∑ j : Fin n, M i₁ j * M i₂ j) = ((∑ j : Fin n, s j : ℤ) : ℝ) * r ^ 2
  simp_rw [hs, ← Finset.sum_mul, Int.cast_sum]

end Papers.arxiv_2303_12713

end
