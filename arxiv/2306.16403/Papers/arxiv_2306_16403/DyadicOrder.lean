module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.PiLex

import Mathlib.Tactic.Positivity

/-!
# Dyadic Order and Multiscale Projections

Discrete geometry and multiscale dyadic total order on `Fin d → ℕ`:

1. **Rectangles & lattice orders**: `rectZero`/`rectOne` with `rectZeroEquivRectOne`, log-height
   `rectMaxLog`, coordinatewise `leCw`/`ltCw`/`strictLtCw`, and decidable `lexLt`/`lexLe`.
2. **Dyadic projections & order**: `dyadicProj`, `dyadicMergeScale`/`dyadicSplitScale`, total
   order `dyadicLe`/`dyadicLt` with finite-set sorting `dyadicOrderEquiv`, `dyadicCellZero`/
   `dyadicCell`, `dyadicPrefixLt`/`dyadicPrefixLe`, and parts `(0)`–`(vi)` of the order lemma.

## Main declarations

* `Papers.arxiv_2306_16403.rectZero`, `Papers.arxiv_2306_16403.rectOne`,
  `Papers.arxiv_2306_16403.rectZeroEquivRectOne`, `Papers.arxiv_2306_16403.rectMaxLog`
* `Papers.arxiv_2306_16403.leCw`, `Papers.arxiv_2306_16403.ltCw`,
  `Papers.arxiv_2306_16403.strictLtCw`, `Papers.arxiv_2306_16403.lexLt`,
  `Papers.arxiv_2306_16403.lexLe`
* `Papers.arxiv_2306_16403.dyadicProj`, `Papers.arxiv_2306_16403.dyadicMergeScale`,
  `Papers.arxiv_2306_16403.dyadicSplitScale`, `Papers.arxiv_2306_16403.dyadicLe`,
  `Papers.arxiv_2306_16403.dyadicLt`, `Papers.arxiv_2306_16403.dyadicOrderEquiv`
* `Papers.arxiv_2306_16403.dyadicCellZero`, `Papers.arxiv_2306_16403.dyadicCell`,
  `Papers.arxiv_2306_16403.dyadicPrefixLt`, `Papers.arxiv_2306_16403.dyadicPrefixLe`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{thm:mres_rect2_new}` / `\label{eq:assptdel_01}`: `rectOne`, `rectMaxLog`,
  `intCast_rectMaxLog_eq_sup'_floor_logb`.
* `\label{eq:defkappa_01}` / `\label{eq:deforder_01}`: `dyadicProj`, `dyadicMergeScale`,
  `dyadicSplitScale`, `dyadicLe`, `dyadicLt`, `dyadicLe_refl`, `dyadicLe_antisymm`,
  `dyadicLe_trans`, `dyadicLe_total`.
* `\label{eq:defpikprec_01}` / `\label{eq:defpik_01}` / `\label{lem:proporder_01}` /
  `\label{eq:proppik1_01}` / `\label{eq:proppik2_01}` / `\label{eq:inclscales_01}`:
  `dyadicPrefixLt`, `dyadicPrefixLe`, `dyadicProj_comp_le_left`, `dyadicProj_comp_le_right`,
  `leCw_imp_lexLe_and_dyadicLe`, `dyadicLe_dyadicProj_of_le`, `dyadicProj_dyadicLe_mono`,
  `dyadicProj_eq_of_mem_dyadicCell`, `dyadicPrefixLt_eq_setOf_dyadicLt`,
  `dyadicPrefixLe_eq_dyadicPrefixLt_union_dyadicCell`, `dyadicPrefixLt_succ_subset`,
  `dyadicPrefixLe_subset_dyadicPrefixLe_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16403

open scoped Finset

/-! ### Rectangles, shift bijection, and dyadic log-height -/

section Rectangles
variable {d : ℕ}

/-- Zero-based `d`-dimensional hyperrectangle `∏ i, {0, ..., N i - 1}`. -/
def rectZero (N : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (N i)
theorem rectZero_def (N : Fin d → ℕ) :
    rectZero N = Fintype.piFinset fun i ↦ Finset.range (N i) := (rfl)
@[simp, grind =] theorem mem_rectZero {N : Fin d → ℕ} {t : Fin d → ℕ} :
    t ∈ rectZero N ↔ ∀ i, t i < N i := by simp [rectZero_def]
@[simp, grind =] theorem card_rectZero (N : Fin d → ℕ) :
    (rectZero N).card = ∏ i, N i := by simp [rectZero_def]
/-- The origin belongs to `rectZero N` whenever all sidelengths are at least `1`. -/
theorem zero_mem_rectZero {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i) : 0 ∈ rectZero N :=
  mem_rectZero.mpr hN
theorem rectZero_nonempty_iff (N : Fin d → ℕ) : (rectZero N).Nonempty ↔ ∀ i, 1 ≤ N i :=
  ⟨fun ⟨t, ht⟩ i ↦ Nat.succ_le_of_lt ((Nat.zero_le (t i)).trans_lt (mem_rectZero.mp ht i)),
    fun hN ↦ ⟨0, zero_mem_rectZero hN⟩⟩

/-- One-based `d`-dimensional hyperrectangle `∏ i, {1, ..., N i}` in `Fin d → ℤ`. -/
def rectOne (N : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc 1 (N i : ℤ)
theorem rectOne_def (N : Fin d → ℕ) :
    rectOne N = Fintype.piFinset fun i ↦ Finset.Icc 1 (N i : ℤ) := (rfl)
@[simp, grind =] theorem mem_rectOne {N : Fin d → ℕ} {t : Fin d → ℤ} :
    t ∈ rectOne N ↔ ∀ i, 1 ≤ t i ∧ t i ≤ (N i : ℤ) := by simp [rectOne_def]

/-- Coordinatewise `+ 1` shift from `Fin d → ℕ` to `Fin d → ℤ`. -/
def shiftToOne (t : Fin d → ℕ) : Fin d → ℤ := fun i ↦ (t i : ℤ) + 1
theorem shiftToOne_def (t : Fin d → ℕ) : shiftToOne t = fun i ↦ (t i : ℤ) + 1 := (rfl)
@[simp, grind =] theorem shiftToOne_apply (t : Fin d → ℕ) (i : Fin d) :
    shiftToOne t i = (t i : ℤ) + 1 := (rfl)

/-- Coordinatewise `- 1` shift from `Fin d → ℤ` to `Fin d → ℕ` (truncated below `1`). -/
def shiftToZero (t : Fin d → ℤ) : Fin d → ℕ := fun i ↦ (t i - 1).toNat
theorem shiftToZero_def (t : Fin d → ℤ) : shiftToZero t = fun i ↦ (t i - 1).toNat := (rfl)
@[simp, grind =] theorem shiftToZero_apply (t : Fin d → ℤ) (i : Fin d) :
    shiftToZero t i = (t i - 1).toNat := (rfl)
@[grind =] theorem shiftToOne_mem_rectOne_iff {N : Fin d → ℕ} {t : Fin d → ℕ} :
    shiftToOne t ∈ rectOne N ↔ t ∈ rectZero N := by
  simp only [mem_rectOne, mem_rectZero, shiftToOne_apply]; exact forall_congr' fun _ ↦ by omega

/-- Explicit equivalence between `rectZero N` and `rectOne N`. -/
def rectZeroEquivRectOne (N : Fin d → ℕ) : rectZero N ≃ rectOne N where
  toFun t := ⟨shiftToOne t.1, shiftToOne_mem_rectOne_iff.mpr t.2⟩
  invFun u := ⟨shiftToZero u.1, mem_rectZero.mpr fun i ↦ by
    have := (mem_rectOne.mp u.2) i; simp only [shiftToZero_apply]; omega⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by
    simp only [shiftToZero_apply, shiftToOne_apply]; omega
  right_inv u := Subtype.ext <| funext fun i ↦ by
    have := (mem_rectOne.mp u.2) i; simp only [shiftToOne_apply, shiftToZero_apply]; omega
@[simp] theorem rectZeroEquivRectOne_apply (N : Fin d → ℕ) (t : rectZero N) (i : Fin d) :
    (rectZeroEquivRectOne N t).1 i = (t.1 i : ℤ) + 1 := (rfl)
@[simp] theorem rectZeroEquivRectOne_symm_apply (N : Fin d → ℕ) (u : rectOne N) (i : Fin d) :
    ((rectZeroEquivRectOne N).symm u).1 i = (u.1 i - 1).toNat := (rfl)

/-- Coordinatewise `+ 1` shift restricts to a bijection between `rectZero N` and `rectOne N`. -/
theorem bijOn_shiftToOne (N : Fin d → ℕ) :
    Set.BijOn shiftToOne (rectZero N : Set (Fin d → ℕ)) (rectOne N : Set (Fin d → ℤ)) :=
  ⟨fun _ ht ↦ shiftToOne_mem_rectOne_iff.mpr ht,
   fun t₁ ht₁ t₂ ht₂ h ↦ congrArg Subtype.val ((rectZeroEquivRectOne N).injective
     (Subtype.ext h : rectZeroEquivRectOne N ⟨t₁, ht₁⟩ = rectZeroEquivRectOne N ⟨t₂, ht₂⟩)),
   fun y hy ↦ ⟨((rectZeroEquivRectOne N).symm ⟨y, hy⟩).1,
     ((rectZeroEquivRectOne N).symm ⟨y, hy⟩).2,
     congrArg Subtype.val ((rectZeroEquivRectOne N).apply_symm_apply ⟨y, hy⟩)⟩⟩

@[simp, grind =] theorem card_rectOne (N : Fin d → ℕ) : (rectOne N).card = ∏ i, N i := by
  rw [← Fintype.card_coe (rectOne N), Fintype.card_congr (rectZeroEquivRectOne N).symm,
    Fintype.card_coe, card_rectZero]

/-- Maximum binary log-height `sup_i Nat.log 2 (N i)` of a rectangle `rectZero N`. -/
def rectMaxLog (N : Fin d → ℕ) : ℕ := Finset.univ.sup fun i ↦ Nat.log 2 (N i)
theorem rectMaxLog_def (N : Fin d → ℕ) :
    rectMaxLog N = Finset.univ.sup fun i ↦ Nat.log 2 (N i) := (rfl)
/-- Each coordinate's `Nat.log 2 (N i)` is bounded above by `rectMaxLog N`. -/
theorem natLog_le_rectMaxLog (N : Fin d → ℕ) (i : Fin d) : Nat.log 2 (N i) ≤ rectMaxLog N :=
  Finset.le_sup (f := fun j ↦ Nat.log 2 (N j)) (Finset.mem_univ i)
/-- Every sidelength `N i` is strictly less than `2 ^ (rectMaxLog N + 1)`. -/
theorem lt_two_pow_rectMaxLog_succ (N : Fin d → ℕ) (i : Fin d) : N i < 2 ^ (rectMaxLog N + 1) :=
  (Nat.lt_pow_succ_log_self (by decide) (N i)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (natLog_le_rectMaxLog N i) 1))

/-- For `d > 0` and `∀ i, 1 ≤ N i`, some coordinate satisfies `2 ^ rectMaxLog N ≤ N i`. -/
theorem exists_two_pow_rectMaxLog_le [NeZero d] {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i) :
    ∃ i, 2 ^ rectMaxLog N ≤ N i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j ↦ Nat.log 2 (N j)
  rw [← rectMaxLog_def] at hi; exact ⟨i, hi ▸ Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp (hN i))⟩

/-- For `n ≥ 1`, `(Nat.log 2 n : ℤ)` equals `⌊Real.logb 2 (n : ℝ)⌋`. -/
theorem intCast_natLog_eq_floor_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℤ) = ⌊Real.logb 2 (n : ℝ)⌋ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (Int.floor_eq_iff.mpr ⟨?_, ?_⟩).symm
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_intCast]
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn_pos, ← Int.cast_one, ← Int.cast_add,
      Real.rpow_intCast]; exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n

/-- For `d > 0` and `∀ i, 1 ≤ N i`, `(rectMaxLog N : ℤ)` equals `sup' i, ⌊log_2 (N i)⌋`. -/
theorem intCast_rectMaxLog_eq_sup'_floor_logb [NeZero d] {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i) :
    (rectMaxLog N : ℤ) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i ↦ Nat.log 2 (N i)
  rw [← rectMaxLog_def] at hi₀
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [hi₀, intCast_natLog_eq_floor_logb (hN i₀)]
    exact Finset.le_sup' (fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋) (Finset.mem_univ i₀)
  · rw [← intCast_natLog_eq_floor_logb (hN i)]; exact Int.ofNat_le.mpr (natLog_le_rectMaxLog N i)

/-- Real-cast version of `intCast_rectMaxLog_eq_sup'_floor_logb`. -/
theorem realCast_rectMaxLog_eq_sup'_floor_logb [NeZero d] {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i) :
    ((rectMaxLog N : ℤ) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (⌊Real.logb 2 (N i : ℝ)⌋ : ℝ) := by
  rw [intCast_rectMaxLog_eq_sup'_floor_logb hN]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun k ↦ ⌊Real.logb 2 (N k : ℝ)⌋
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ Int.cast_le.mpr
    (Finset.le_sup' (fun k ↦ ⌊Real.logb 2 (N k : ℝ)⌋) (Finset.mem_univ j)))
  rw [hi]; exact Finset.le_sup' (fun k ↦ (⌊Real.logb 2 (N k : ℝ)⌋ : ℝ)) (Finset.mem_univ i)
end Rectangles

/-! ### Coordinatewise and lexicographical orders -/

section LatticeOrders
variable {d : ℕ} {α : Type*}

/-- Coordinatewise weak inequality `∀ i, t i ≤ u i` on `Fin d → α`. -/
def leCw [LE α] (t u : Fin d → α) : Prop := ∀ i, t i ≤ u i
theorem leCw_def [LE α] (t u : Fin d → α) : leCw t u ↔ ∀ i, t i ≤ u i := Iff.rfl
@[simp, grind =] theorem leCw_iff [LE α] (t u : Fin d → α) : leCw t u ↔ ∀ i, t i ≤ u i := Iff.rfl
theorem leCw_iff_le [LE α] (t u : Fin d → α) : leCw t u ↔ t ≤ u := Iff.rfl
theorem leCw_refl [Preorder α] (t : Fin d → α) : leCw t t := fun _ ↦ le_rfl
theorem leCw_trans [Preorder α] {t u v : Fin d → α} (htu : leCw t u) (huv : leCw u v) :
    leCw t v := fun i ↦ (htu i).trans (huv i)
theorem leCw_antisymm [PartialOrder α] {t u : Fin d → α} (htu : leCw t u) (hut : leCw u t) :
    t = u := funext fun i ↦ le_antisymm (htu i) (hut i)

/-- Coordinatewise non-strict inequality with at least one strict coordinate. -/
def ltCw [LE α] [LT α] (t u : Fin d → α) : Prop := leCw t u ∧ ∃ i, t i < u i
theorem ltCw_def [LE α] [LT α] (t u : Fin d → α) :
    ltCw t u ↔ leCw t u ∧ ∃ i, t i < u i := Iff.rfl
theorem ltCw_iff_lt [PartialOrder α] (t u : Fin d → α) : ltCw t u ↔ t < u := Pi.lt_def.symm
theorem ltCw_imp_leCw [LE α] [LT α] {t u : Fin d → α} (h : ltCw t u) : leCw t u := h.1

/-- Strict coordinatewise inequality `∀ i, t i < u i` on `Fin d → α`. -/
def strictLtCw [LT α] (t u : Fin d → α) : Prop := ∀ i, t i < u i
theorem strictLtCw_def [LT α] (t u : Fin d → α) : strictLtCw t u ↔ ∀ i, t i < u i := Iff.rfl
@[simp, grind =] theorem strictLtCw_iff [LT α] (t u : Fin d → α) :
    strictLtCw t u ↔ ∀ i, t i < u i := Iff.rfl
theorem strictLtCw_imp_ltCw [Preorder α] [NeZero d] {t u : Fin d → α}
    (h : strictLtCw t u) : ltCw t u := ⟨fun i ↦ (h i).le, ⟨0, h 0⟩⟩
theorem strictLtCw_imp_leCw [Preorder α] {t u : Fin d → α} (h : strictLtCw t u) :
    leCw t u := fun i ↦ (h i).le

/-- Strict lexicographical order on `Fin d → α`. -/
def lexLt [LT α] (t u : Fin d → α) : Prop := ∃ i : Fin d, (∀ j < i, t j = u j) ∧ t i < u i
theorem lexLt_def [LT α] (t u : Fin d → α) :
    lexLt t u ↔ ∃ i : Fin d, (∀ j < i, t j = u j) ∧ t i < u i := Iff.rfl
theorem lexLt_iff_piLex [LT α] (t u : Fin d → α) :
    lexLt t u ↔ Pi.Lex (· < ·) (· < ·) t u := Iff.rfl
theorem lexLt_iff_toLex_lt [LT α] (t u : Fin d → α) : lexLt t u ↔ toLex t < toLex u := Iff.rfl
/-- Decidability of strict lexicographical order `lexLt` on `Fin d → α`. -/
instance instDecidableRelLexLt [LT α] [DecidableEq α] [DecidableLT α] :
    DecidableRel (lexLt (d := d) (α := α)) :=
  fun t u ↦ decidable_of_iff' (∃ i : Fin d, (∀ j < i, t j = u j) ∧ t i < u i) (lexLt_def t u)
theorem lexLt_irrefl [Preorder α] (t : Fin d → α) : ¬ lexLt t t := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl (t i) hi

/-- `lexLt` is transitive on any `Preorder`. -/
theorem lexLt_trans [Preorder α] {t u v : Fin d → α} (htu : lexLt t u) (huv : lexLt u v) :
    lexLt t v := by
  rcases htu with ⟨i, hi_eq, hi_lt⟩; rcases huv with ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with h | rfl | h
  · exact ⟨i, fun j hj ↦ (hi_eq j hj).trans (hk_eq j (hj.trans h)), (hk_eq i h) ▸ hi_lt⟩
  · exact ⟨i, fun j hj ↦ (hi_eq j hj).trans (hk_eq j hj), hi_lt.trans hk_lt⟩
  · exact ⟨k, fun j hj ↦ (hi_eq j (hj.trans h)).trans (hk_eq j hj), (hi_eq k h).symm ▸ hk_lt⟩

theorem lexLt_asymm [Preorder α] {t u : Fin d → α} (htu : lexLt t u) : ¬ lexLt u t :=
  fun hut ↦ lexLt_irrefl t (lexLt_trans htu hut)

private theorem exists_min_ne_coord {t u : Fin d → α} (h : t ≠ u) :
    ∃ i : Fin d, (∀ j < i, t j = u j) ∧ t i ≠ u i := by
  classical
  have hne : (Finset.univ.filter fun i : Fin d ↦ t i ≠ u i).Nonempty := by
    rw [Finset.filter_nonempty_iff]; by_contra hcon; push Not at hcon
    exact h (funext fun i ↦ hcon i (Finset.mem_univ i))
  let i := (Finset.univ.filter fun j : Fin d ↦ t j ≠ u j).min' hne
  refine ⟨i, fun j hj ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
  by_contra hj_ne; exact hj.not_ge (Finset.min'_le _ j (by simp [hj_ne]))

/-- `lexLt` is trichotomous when `α` is a `LinearOrder`. -/
theorem lexLt_trichotomous [LinearOrder α] (t u : Fin d → α) : lexLt t u ∨ t = u ∨ lexLt u t := by
  by_cases h : t = u
  · exact Or.inr (Or.inl h)
  · obtain ⟨i, heq, hne⟩ := exists_min_ne_coord h
    rcases lt_trichotomy (t i) (u i) with hlt | heqi | hgt
    · exact Or.inl ⟨i, heq, hlt⟩
    · exact absurd heqi hne
    · exact Or.inr (Or.inr ⟨i, fun j hj ↦ (heq j hj).symm, hgt⟩)

/-- Weak lexicographical order `t = u ∨ lexLt t u` on `Fin d → α`. -/
def lexLe [LT α] (t u : Fin d → α) : Prop := t = u ∨ lexLt t u
theorem lexLe_def [LT α] (t u : Fin d → α) : lexLe t u ↔ t = u ∨ lexLt t u := Iff.rfl
theorem lexLe_iff_toLex_le [LinearOrder α] (t u : Fin d → α) : lexLe t u ↔ toLex t ≤ toLex u := by
  rw [lexLe_def, le_iff_lt_or_eq, lexLt_iff_toLex_lt, or_comm (a := t = u)]
  exact or_congr_right toLex.injective.eq_iff.symm
/-- Decidability of weak lexicographical order `lexLe` on `Fin d → α`. -/
instance instDecidableRelLexLe [LT α] [DecidableEq α] [DecidableLT α] :
    DecidableRel (lexLe (d := d) (α := α)) :=
  fun t u ↦ decidable_of_iff' (t = u ∨ lexLt t u) (lexLe_def t u)
theorem lexLe_refl [LT α] (t : Fin d → α) : lexLe t t := Or.inl rfl
theorem lexLe_antisymm [Preorder α] {t u : Fin d → α} (htu : lexLe t u) (hut : lexLe u t) :
    t = u := htu.elim id fun h1 ↦ hut.elim Eq.symm fun h2 ↦ absurd h2 (lexLt_asymm h1)
theorem lexLe_trans [Preorder α] {t u v : Fin d → α} (htu : lexLe t u) (huv : lexLe u v) :
    lexLe t v := htu.elim (fun h ↦ h ▸ huv) fun h1 ↦ huv.elim (fun h ↦ h ▸ Or.inr h1)
  fun h2 ↦ Or.inr (lexLt_trans h1 h2)
theorem lexLe_total [LinearOrder α] (t u : Fin d → α) : lexLe t u ∨ lexLe u t :=
  (lexLt_trichotomous t u).elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦
    h.elim (fun e ↦ Or.inl (Or.inl e)) fun h' ↦ Or.inr (Or.inr h')

/-- Coordinatewise inequality implies weak lexicographical inequality on any `PartialOrder`. -/
theorem leCw_imp_lexLe [PartialOrder α] {t u : Fin d → α} (h : leCw t u) : lexLe t u := by
  by_cases heq : t = u
  · exact Or.inl heq
  · obtain ⟨i, hprefix, hne⟩ := exists_min_ne_coord heq
    exact Or.inr ⟨i, hprefix, lt_of_le_of_ne (h i) hne⟩
end LatticeOrders

/-! ### Dyadic projections, split scale, and total order $\preceq$ -/

section DyadicOrder
variable {d : ℕ}

/-- Dyadic projection at scale `k` on `Fin d → ℕ`: `π_k(t)_i = ⌊t_i / 2^k⌋ * 2^k`. -/
def dyadicProj (k : ℕ) (t : Fin d → ℕ) : Fin d → ℕ := fun i ↦ (t i / 2 ^ k) * 2 ^ k
theorem dyadicProj_def (k : ℕ) (t : Fin d → ℕ) :
    dyadicProj k t = fun i ↦ (t i / 2 ^ k) * 2 ^ k := (rfl)
@[simp, grind =] theorem dyadicProj_apply (k : ℕ) (t : Fin d → ℕ) (i : Fin d) :
    dyadicProj k t i = (t i / 2 ^ k) * 2 ^ k := (rfl)
@[simp, grind =] theorem dyadicProj_zero (t : Fin d → ℕ) : dyadicProj 0 t = t := by
  ext i; simp [dyadicProj_apply]
/-- `dyadicProj k t = 0` whenever every coordinate of `t` is strictly below `2 ^ k`. -/
theorem dyadicProj_eq_zero_of_lt {k : ℕ} {t : Fin d → ℕ} (ht : ∀ i, t i < 2 ^ k) :
    dyadicProj k t = 0 := by ext i; simp [dyadicProj_apply, Nat.div_eq_of_lt (ht i)]
/-- `dyadicProj k t` is coordinatewise at most `t`. -/
theorem dyadicProj_le (k : ℕ) (t : Fin d → ℕ) : leCw (dyadicProj k t) t :=
  fun i ↦ Nat.div_mul_le_self (t i) (2 ^ k)
/-- Every coordinate of `dyadicProj k t` is divisible by `2 ^ k`. -/
theorem two_pow_dvd_dyadicProj (k : ℕ) (t : Fin d → ℕ) (i : Fin d) : 2 ^ k ∣ dyadicProj k t i :=
  dvd_mul_left (2 ^ k) (t i / 2 ^ k)

/-- Monotonicity of `dyadicProj` in scale and point under `leCw`. -/
theorem dyadicProj_mono_left {k l : ℕ} (hkl : l ≤ k) (t : Fin d → ℕ) :
    leCw (dyadicProj k t) (dyadicProj l t) := fun i ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl; simp only [dyadicProj_apply, pow_add]
  rw [← Nat.div_div_eq_div_mul, mul_comm (2 ^ l) (2 ^ m), ← mul_assoc]
  exact Nat.mul_le_mul_right (2 ^ l) (Nat.div_mul_le_self (t i / 2 ^ l) (2 ^ m))

theorem dyadicProj_mono_right (k : ℕ) {t u : Fin d → ℕ} (htu : leCw t u) :
    leCw (dyadicProj k t) (dyadicProj k u) :=
  fun i ↦ Nat.mul_le_mul_right (2 ^ k) (Nat.div_le_div_right (htu i))

/-- Left scale-absorption law for `dyadicProj`: when `k ≤ l`, `π_l (π_k t) = π_l t`. -/
theorem dyadicProj_comp_le_left {k l : ℕ} (hkl : k ≤ l) (t : Fin d → ℕ) :
    dyadicProj l (dyadicProj k t) = dyadicProj l t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl; ext i; simp only [dyadicProj_apply, pow_add]
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), Nat.div_div_eq_div_mul]

/-- Right scale-absorption law for `dyadicProj`: when `k ≤ l`, `π_k (π_l t) = π_l t`. -/
theorem dyadicProj_comp_le_right {k l : ℕ} (hkl : k ≤ l) (t : Fin d → ℕ) :
    dyadicProj k (dyadicProj l t) = dyadicProj l t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl; ext i; simp only [dyadicProj_apply, pow_add]
  rw [mul_comm (2 ^ k) (2 ^ m), ← mul_assoc, Nat.mul_div_cancel _ (by positivity), mul_assoc]

@[simp, grind =] theorem dyadicProj_idem (k : ℕ) (t : Fin d → ℕ) :
    dyadicProj k (dyadicProj k t) = dyadicProj k t := dyadicProj_comp_le_left le_rfl t

/-- For any `t, u : Fin d → ℕ`, there exists `k` with `dyadicProj k t = dyadicProj k u`. -/
theorem exists_dyadicProj_eq (t u : Fin d → ℕ) : ∃ k : ℕ, dyadicProj k t = dyadicProj k u := by
  let M := Finset.univ.sup fun i ↦ max (t i) (u i)
  refine ⟨M + 1, ?_⟩
  have hlt : ∀ v : Fin d → ℕ, (∀ i, v i ≤ M) → dyadicProj (M + 1) v = 0 := fun v hv ↦
    dyadicProj_eq_zero_of_lt fun i ↦ ((hv i).trans (Nat.le_succ M)).trans_lt Nat.lt_two_pow_self
  rw [hlt t fun i ↦ (le_max_left _ _).trans (Finset.le_sup (f := fun j ↦ max (t j) (u j))
      (Finset.mem_univ i)),
    hlt u fun i ↦ (le_max_right _ _).trans (Finset.le_sup (f := fun j ↦ max (t j) (u j))
      (Finset.mem_univ i))]

/-- Smallest scale `k : ℕ` where `dyadicProj k t = dyadicProj k u`. -/
def dyadicMergeScale (t u : Fin d → ℕ) : ℕ := Nat.find (exists_dyadicProj_eq t u)
theorem dyadicMergeScale_def (t u : Fin d → ℕ) :
    dyadicMergeScale t u = Nat.find (exists_dyadicProj_eq t u) := (rfl)

/-- Split scale `κ(t, u) = min { k : π_k(t) = π_k(u) } - 1` as an integer. -/
def dyadicSplitScale (t u : Fin d → ℕ) : ℤ := (dyadicMergeScale t u : ℤ) - 1
theorem dyadicSplitScale_def (t u : Fin d → ℕ) :
    dyadicSplitScale t u = (dyadicMergeScale t u : ℤ) - 1 := (rfl)

/-- `dyadicProj k t = dyadicProj k u` holds if and only if `dyadicMergeScale t u ≤ k`. -/
theorem dyadicProj_eq_iff_dyadicMergeScale_le {k : ℕ} {t u : Fin d → ℕ} :
    dyadicProj k t = dyadicProj k u ↔ dyadicMergeScale t u ≤ k := by
  refine ⟨fun h ↦ Nat.find_min' (exists_dyadicProj_eq t u) h, fun hk ↦ ?_⟩
  have hspec : dyadicProj (dyadicMergeScale t u) t = dyadicProj (dyadicMergeScale t u) u :=
    Nat.find_spec (exists_dyadicProj_eq t u)
  rw [← dyadicProj_comp_le_left hk t, ← dyadicProj_comp_le_left hk u, hspec]

theorem dyadicMergeScale_eq_zero_iff (t u : Fin d → ℕ) : dyadicMergeScale t u = 0 ↔ t = u := by
  rw [← Nat.le_zero, ← dyadicProj_eq_iff_dyadicMergeScale_le, dyadicProj_zero, dyadicProj_zero]
theorem dyadicSplitScale_eq_neg_one_iff (t u : Fin d → ℕ) : dyadicSplitScale t u = -1 ↔ t = u := by
  rw [dyadicSplitScale_def, ← dyadicMergeScale_eq_zero_iff]; omega
theorem dyadicMergeScale_comm (t u : Fin d → ℕ) : dyadicMergeScale t u = dyadicMergeScale u t := by
  apply le_antisymm <;> rw [← dyadicProj_eq_iff_dyadicMergeScale_le]
  · exact (Nat.find_spec (exists_dyadicProj_eq u t)).symm
  · exact (Nat.find_spec (exists_dyadicProj_eq t u)).symm

private theorem dyadicMergeScale_lt_of_ne {t u : Fin d → ℕ} {k : ℕ}
    (hk : k < dyadicMergeScale t u) : dyadicProj k t ≠ dyadicProj k u :=
  Nat.find_min (exists_dyadicProj_eq t u) hk

private theorem dyadicMergeScale_eq_of_lt_left {t u v : Fin d → ℕ}
    (h : dyadicMergeScale t u < dyadicMergeScale u v) :
    dyadicMergeScale t v = dyadicMergeScale u v := by
  have hm_pos : 1 ≤ dyadicMergeScale u v := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h)
  refine le_antisymm (dyadicProj_eq_iff_dyadicMergeScale_le.mp <|
    (dyadicProj_eq_iff_dyadicMergeScale_le.mpr h.le).trans
      (dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl)) ?_
  by_contra hlt; push Not at hlt
  exact dyadicMergeScale_lt_of_ne (Nat.sub_lt hm_pos Nat.one_pos)
    ((dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt h)).symm.trans
      (dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hlt)))

/-- Multiscale dyadic weak order `t ⪯ u` on `Fin d → ℕ`. -/
def dyadicLe (t u : Fin d → ℕ) : Prop :=
  t = u ∨ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
    (dyadicProj (dyadicMergeScale t u - 1) u)
theorem dyadicLe_def (t u : Fin d → ℕ) :
    dyadicLe t u ↔ t = u ∨ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
      (dyadicProj (dyadicMergeScale t u - 1) u) := Iff.rfl

/-- Multiscale dyadic strict order `t ≺ u` on `Fin d → ℕ`. -/
def dyadicLt (t u : Fin d → ℕ) : Prop :=
  t ≠ u ∧ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
    (dyadicProj (dyadicMergeScale t u - 1) u)
theorem dyadicLt_def (t u : Fin d → ℕ) :
    dyadicLt t u ↔ t ≠ u ∧ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
      (dyadicProj (dyadicMergeScale t u - 1) u) := Iff.rfl

/-- Characterization of `dyadicLe` in terms of `dyadicSplitScale` (Eq. (10)). -/
theorem dyadicLe_iff_splitScale (t u : Fin d → ℕ) :
    dyadicLe t u ↔ dyadicSplitScale t u = -1 ∨ (0 ≤ dyadicSplitScale t u ∧
      lexLt (dyadicProj (dyadicSplitScale t u).toNat t)
        (dyadicProj (dyadicSplitScale t u).toNat u)) := by
  rw [dyadicLe_def, dyadicSplitScale_eq_neg_one_iff]
  refine ⟨fun h ↦ h.elim Or.inl fun h1 ↦ if heq : t = u then Or.inl heq else ?_,
    fun h ↦ h.elim Or.inl fun ⟨h0, h1⟩ ↦ Or.inr ?_⟩
  · have hpos := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp heq)
    have hnat : (dyadicSplitScale t u).toNat = dyadicMergeScale t u - 1 := by
      rw [dyadicSplitScale_def]; omega
    exact Or.inr ⟨by rw [dyadicSplitScale_def]; omega, hnat ▸ h1⟩
  · have hnat : (dyadicSplitScale t u).toNat = dyadicMergeScale t u - 1 := by
      rw [dyadicSplitScale_def] at h0 ⊢; omega
    exact hnat ▸ h1

/-- `dyadicLe` is reflexive. -/
theorem dyadicLe_refl (t : Fin d → ℕ) : dyadicLe t t := Or.inl rfl
theorem dyadicLt_irrefl (t : Fin d → ℕ) : ¬ dyadicLt t t := fun h ↦ h.1 rfl
theorem dyadicLt_asymm {t u : Fin d → ℕ} (h : dyadicLt t u) : ¬ dyadicLt u t := fun hut ↦ by
  rw [dyadicLt_def, dyadicMergeScale_comm] at hut; exact lexLt_asymm h.2 hut.2

/-- `dyadicLt` is transitive. -/
theorem dyadicLt_trans {t u v : Fin d → ℕ} (htu : dyadicLt t u) (huv : dyadicLt u v) :
    dyadicLt t v := by
  rcases lt_trichotomy (dyadicMergeScale t u) (dyadicMergeScale u v) with hlt | heq | hgt
  · have hmv := dyadicMergeScale_eq_of_lt_left hlt
    exact ⟨fun h ↦ lt_irrefl _ (by rwa [h, dyadicMergeScale_comm] at hlt), by
      rw [hmv, dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hlt)]; exact huv.2⟩
  · have h_le : dyadicMergeScale t v ≤ dyadicMergeScale t u :=
      dyadicProj_eq_iff_dyadicMergeScale_le.mp <|
        (dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl).trans
          (dyadicProj_eq_iff_dyadicMergeScale_le.mpr heq.symm.le)
    rw [dyadicLt_def, ← heq] at huv; have hlex := lexLt_trans htu.2 huv.2
    have h_gt : dyadicMergeScale t u - 1 < dyadicMergeScale t v := by
      by_contra hcon; push Not at hcon
      exact lexLt_irrefl _ ((dyadicProj_eq_iff_dyadicMergeScale_le.mpr hcon) ▸ hlex)
    have hmv : dyadicMergeScale t v = dyadicMergeScale t u := by omega
    have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp htu.1)
    exact ⟨fun h ↦ by have := (dyadicMergeScale_eq_zero_iff t v).mpr h; omega, by rwa [hmv]⟩
  · have hmv := dyadicMergeScale_eq_of_lt_left
      (by rwa [dyadicMergeScale_comm v u, dyadicMergeScale_comm u t] :
        dyadicMergeScale v u < dyadicMergeScale u t)
    rw [dyadicMergeScale_comm v t, dyadicMergeScale_comm u t] at hmv
    exact ⟨fun h ↦ lt_irrefl _ (by rwa [← h, dyadicMergeScale_comm] at hgt), by
      rw [hmv, ← dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hgt)]; exact htu.2⟩

/-- `dyadicLe` is antisymmetric. -/
theorem dyadicLe_antisymm {t u : Fin d → ℕ} (htu : dyadicLe t u) (hut : dyadicLe u t) : t = u :=
  htu.elim id fun h1 ↦ hut.elim Eq.symm fun h2 ↦ by
    rw [dyadicMergeScale_comm] at h2; exact absurd h2 (lexLt_asymm h1)

/-- `dyadicLe` is total. -/
theorem dyadicLe_total (t u : Fin d → ℕ) : dyadicLe t u ∨ dyadicLe u t := by
  by_cases heq : t = u
  · exact Or.inl (Or.inl heq)
  · have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp heq)
    rcases lexLt_trichotomous (dyadicProj (dyadicMergeScale t u - 1) t)
        (dyadicProj (dyadicMergeScale t u - 1) u) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact absurd h (dyadicMergeScale_lt_of_ne (Nat.sub_lt hm Nat.one_pos))
    · rw [dyadicLe_def u t, dyadicMergeScale_comm]; exact Or.inr (Or.inr h)

/-- `dyadicLe` is transitive. -/
theorem dyadicLe_trans {t u v : Fin d → ℕ} (htu : dyadicLe t u) (huv : dyadicLe u v) :
    dyadicLe t v := by
  by_cases h1 : t = u
  · subst h1; exact huv
  · by_cases h2 : u = v
    · subst h2; exact htu
    · exact Or.inr (dyadicLt_trans ⟨h1, htu.resolve_left h1⟩ ⟨h2, huv.resolve_left h2⟩).2

theorem dyadicLt_iff_dyadicLe_not_le (t u : Fin d → ℕ) :
    dyadicLt t u ↔ dyadicLe t u ∧ ¬ dyadicLe u t := by
  refine ⟨fun h ↦ ⟨Or.inr h.2, ?_⟩, fun ⟨htu, hnot⟩ ↦ ?_⟩
  · rintro (rfl | hut)
    · exact h.1 rfl
    · rw [dyadicMergeScale_comm] at hut; exact lexLt_asymm h.2 hut
  · exact ⟨fun heq ↦ hnot (heq ▸ dyadicLe_refl u),
      htu.resolve_left fun e ↦ hnot (e ▸ dyadicLe_refl u)⟩

theorem dyadicLe_iff_eq_or_dyadicLt (t u : Fin d → ℕ) : dyadicLe t u ↔ t = u ∨ dyadicLt t u :=
  ⟨fun h ↦ if heq : t = u then Or.inl heq else Or.inr ⟨heq, h.resolve_left heq⟩,
    fun h ↦ h.elim (fun e ↦ e ▸ dyadicLe_refl t) (fun lt ↦ Or.inr lt.2)⟩
theorem not_dyadicLe_iff_dyadicLt (t u : Fin d → ℕ) : ¬ dyadicLe t u ↔ dyadicLt u t := by
  rw [dyadicLt_iff_dyadicLe_not_le]
  exact ⟨fun h ↦ ⟨(dyadicLe_total t u).resolve_left h, h⟩, fun h ↦ h.2⟩
theorem not_dyadicLt_iff_dyadicLe (t u : Fin d → ℕ) : ¬ dyadicLt t u ↔ dyadicLe u t := by
  rw [← not_dyadicLe_iff_dyadicLt, not_not]

/-- Decidability of `dyadicLe`. -/
instance instDecidableRelDyadicLe : DecidableRel (dyadicLe (d := d)) :=
  fun t u ↦ decidable_of_iff'
    (t = u ∨ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
      (dyadicProj (dyadicMergeScale t u - 1) u)) (dyadicLe_def t u)
/-- Decidability of `dyadicLt`. -/
instance instDecidableRelDyadicLt : DecidableRel (dyadicLt (d := d)) :=
  fun t u ↦ decidable_of_iff'
    (t ≠ u ∧ lexLt (dyadicProj (dyadicMergeScale t u - 1) t)
      (dyadicProj (dyadicMergeScale t u - 1) u)) (dyadicLt_def t u)
/-- Transitivity instance for `dyadicLe`. -/
instance instIsTransDyadicLe : IsTrans (Fin d → ℕ) dyadicLe where trans _ _ _ := dyadicLe_trans
/-- Antisymmetry instance for `dyadicLe`. -/
instance instAntisymmDyadicLe : Std.Antisymm (dyadicLe (d := d)) where
  antisymm _ _ := dyadicLe_antisymm
/-- Totality instance for `dyadicLe`. -/
instance instTotalDyadicLe : Std.Total (dyadicLe (d := d)) where total := dyadicLe_total
/-- Strict-order instance for `dyadicLt`. -/
instance instIsStrictOrderDyadicLt : IsStrictOrder (Fin d → ℕ) dyadicLt where
  irrefl := dyadicLt_irrefl; trans _ _ _ := dyadicLt_trans

theorem length_sort_dyadicLe (s : Finset (Fin d → ℕ)) : (s.sort dyadicLe).length = s.card :=
  Finset.length_sort dyadicLe
theorem mem_sort_dyadicLe (s : Finset (Fin d → ℕ)) {t : Fin d → ℕ} :
    t ∈ s.sort dyadicLe ↔ t ∈ s := Finset.mem_sort dyadicLe
theorem pairwise_dyadicLe_sort (s : Finset (Fin d → ℕ)) :
    (s.sort dyadicLe).Pairwise dyadicLe := Finset.pairwise_sort s dyadicLe

/-- `s.sort dyadicLe` is strictly pairwise ordered by `dyadicLt`. -/
theorem pairwise_dyadicLt_sort (s : Finset (Fin d → ℕ)) :
    (s.sort dyadicLe).Pairwise dyadicLt := by
  have hp := s.pairwise_sort dyadicLe; have hnd := s.sort_nodup dyadicLe
  rw [List.pairwise_iff_getElem] at hp ⊢; intro i j hi hj hij
  have hne : (s.sort dyadicLe)[i] ≠ (s.sort dyadicLe)[j] :=
    (List.nodup_iff_injective_getElem.mp hnd).ne
      (Fin.ne_of_val_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij.ne)
  exact ((dyadicLe_iff_eq_or_dyadicLt _ _).mp (hp i j hi hj hij)).resolve_left hne

/-- Indexing into `s.sort dyadicLe` strictly preserves and reflects `dyadicLt`. -/
theorem getElem_sort_dyadicLt_iff (s : Finset (Fin d → ℕ)) {i j : ℕ}
    (hi : i < (s.sort dyadicLe).length) (hj : j < (s.sort dyadicLe).length) :
    dyadicLt ((s.sort dyadicLe)[i]) ((s.sort dyadicLe)[j]) ↔ i < j := by
  have hp := pairwise_dyadicLt_sort s; rw [List.pairwise_iff_getElem] at hp
  refine ⟨fun hlt ↦ ?_, fun hij ↦ hp i j hi hj hij⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (dyadicLt_irrefl _ hlt)
  · exact False.elim (dyadicLt_asymm hlt (hp j i hj hi hji))

theorem getElem_sort_dyadicLe_iff (s : Finset (Fin d → ℕ)) {i j : ℕ}
    (hi : i < (s.sort dyadicLe).length) (hj : j < (s.sort dyadicLe).length) :
    dyadicLe ((s.sort dyadicLe)[i]) ((s.sort dyadicLe)[j]) ↔ i ≤ j := by
  rw [← not_dyadicLt_iff_dyadicLe, getElem_sort_dyadicLt_iff s hj hi, not_lt]

/-- Explicit enumeration of `s : Finset (Fin d → ℕ)` in increasing `dyadicLe` order. -/
def dyadicOrderEquiv (s : Finset (Fin d → ℕ)) : Fin s.card ≃ s where
  toFun i := ⟨(s.sort dyadicLe)[i.1]'(by rw [length_sort_dyadicLe]; exact i.2),
    (mem_sort_dyadicLe s).mp (List.getElem_mem _)⟩
  invFun x := ⟨(s.sort dyadicLe).idxOf x.1, by
    rw [← length_sort_dyadicLe]; exact List.idxOf_lt_length_iff.mpr ((mem_sort_dyadicLe s).mpr x.2)⟩
  left_inv i := Fin.ext <| List.Nodup.idxOf_getElem (s.sort_nodup dyadicLe) i.1
    (by rw [length_sort_dyadicLe]; exact i.2)
  right_inv x := Subtype.ext <| List.getElem_idxOf
    (List.idxOf_lt_length_iff.mpr ((mem_sort_dyadicLe s).mpr x.2))
@[simp] theorem dyadicOrderEquiv_apply (s : Finset (Fin d → ℕ)) (i : Fin s.card) :
    (dyadicOrderEquiv s i).1 =
      (s.sort dyadicLe)[i.1]'(by rw [length_sort_dyadicLe]; exact i.2) := (rfl)
theorem dyadicOrderEquiv_strictMono (s : Finset (Fin d → ℕ)) {i j : Fin s.card} :
    dyadicLt (dyadicOrderEquiv s i).1 (dyadicOrderEquiv s j).1 ↔ i < j := by
  simp only [dyadicOrderEquiv_apply]
  exact getElem_sort_dyadicLt_iff s
    (by rw [length_sort_dyadicLe]; exact i.2) (by rw [length_sort_dyadicLe]; exact j.2)

/-- Reindexing a `Finset` sum along `dyadicOrderEquiv s`. -/
theorem sum_eq_sum_sort_dyadicLe {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin d → ℕ)) (f : (Fin d → ℕ) → M) :
    ∑ t ∈ s, f t = ∑ i : Fin s.card, f (dyadicOrderEquiv s i).1 := by
  rw [← Finset.sum_coe_sort s]; exact (Fintype.sum_equiv (dyadicOrderEquiv s) _ _ fun _ ↦ rfl).symm
end DyadicOrder

/-! ### Dyadic cells, prefix sets, and structural order properties -/

section DyadicCells
variable {d : ℕ}

/-- Origin-anchored dyadic cell `∏ i, {0, ..., 2 ^ k - 1}`. -/
def dyadicCellZero (k : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (2 ^ k)
theorem dyadicCellZero_def (k : ℕ) :
    dyadicCellZero k = Fintype.piFinset fun (_ : Fin d) ↦ Finset.range (2 ^ k) := (rfl)
@[simp, grind =] theorem mem_dyadicCellZero {k : ℕ} {t : Fin d → ℕ} :
    t ∈ dyadicCellZero k ↔ ∀ i, t i < 2 ^ k := by simp [dyadicCellZero_def]
@[simp, grind =] theorem card_dyadicCellZero (k : ℕ) :
    (dyadicCellZero (d := d) k).card = (2 ^ k) ^ d := by simp [dyadicCellZero_def]
/-- Cardinality of `dyadicCellZero k ∩ rectZero N`. -/
theorem card_dyadicCellZero_inter_rectZero (k : ℕ) (N : Fin d → ℕ) :
    (dyadicCellZero k ∩ rectZero N).card = ∏ i, min (2 ^ k) (N i) := by
  rw [dyadicCellZero_def, rectZero_def, ← Fintype.piFinset_inter, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.range_inter_range, Finset.card_range]

/-- Shifted dyadic cell `∏ i, [b_i, b_i + 2^k)`. -/
def dyadicCell (k : ℕ) (b : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (b i) (b i + 2 ^ k)
theorem dyadicCell_def (k : ℕ) (b : Fin d → ℕ) :
    dyadicCell k b = Fintype.piFinset fun i ↦ Finset.Ico (b i) (b i + 2 ^ k) := (rfl)
@[simp, grind =] theorem mem_dyadicCell {k : ℕ} {b t : Fin d → ℕ} :
    t ∈ dyadicCell k b ↔ ∀ i, b i ≤ t i ∧ t i < b i + 2 ^ k := by simp [dyadicCell_def]
@[simp, grind =] theorem card_dyadicCell (k : ℕ) (b : Fin d → ℕ) :
    (dyadicCell k b).card = (2 ^ k) ^ d := by simp [dyadicCell_def]
@[simp, grind =] theorem dyadicCell_zero (k : ℕ) : dyadicCell (d := d) k 0 = dyadicCellZero k := by
  ext t; simp [mem_dyadicCell, mem_dyadicCellZero]

/-- Strict scale-`k` dyadic prefix `{t' | dyadicProj k t' ≺ dyadicProj k t}`. -/
def dyadicPrefixLt (k : ℕ) (t : Fin d → ℕ) : Set (Fin d → ℕ) :=
  {t' | dyadicLt (dyadicProj k t') (dyadicProj k t)}
theorem dyadicPrefixLt_def (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLt k t = {t' | dyadicLt (dyadicProj k t') (dyadicProj k t)} := (rfl)
@[simp, grind =] theorem mem_dyadicPrefixLt {k : ℕ} {t t' : Fin d → ℕ} :
    t' ∈ dyadicPrefixLt k t ↔ dyadicLt (dyadicProj k t') (dyadicProj k t) := Iff.rfl

/-- Weak scale-`k` dyadic prefix `{t' | dyadicProj k t' ⪯ dyadicProj k t}`. -/
def dyadicPrefixLe (k : ℕ) (t : Fin d → ℕ) : Set (Fin d → ℕ) :=
  {t' | dyadicLe (dyadicProj k t') (dyadicProj k t)}
theorem dyadicPrefixLe_def (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLe k t = {t' | dyadicLe (dyadicProj k t') (dyadicProj k t)} := (rfl)
@[simp, grind =] theorem mem_dyadicPrefixLe {k : ℕ} {t t' : Fin d → ℕ} :
    t' ∈ dyadicPrefixLe k t ↔ dyadicLe (dyadicProj k t') (dyadicProj k t) := Iff.rfl

/-- Coordinatewise inequality `leCw` implies `dyadicLe`. -/
theorem leCw_imp_dyadicLe {t u : Fin d → ℕ} (htu : leCw t u) : dyadicLe t u := by
  by_cases heq : t = u
  · exact Or.inl heq
  · have hm := Nat.pos_of_ne_zero (mt (dyadicMergeScale_eq_zero_iff t u).mp heq)
    have hne := dyadicMergeScale_lt_of_ne (Nat.sub_lt hm Nat.one_pos)
    have hlex := leCw_imp_lexLe (dyadicProj_mono_right (dyadicMergeScale t u - 1) htu)
    exact Or.inr (hlex.resolve_left hne)

/-- The coordinatewise partial order `leCw` is compatible with both `lexLe` and `dyadicLe`. -/
theorem leCw_imp_lexLe_and_dyadicLe {t u : Fin d → ℕ} (htu : leCw t u) :
    lexLe t u ∧ dyadicLe t u := ⟨leCw_imp_lexLe htu, leCw_imp_dyadicLe htu⟩

/-- Coarser dyadic projections precede finer ones under `dyadicLe`: `l ≤ k → π_k t ⪯ π_l t`. -/
theorem dyadicLe_dyadicProj_of_le {k l : ℕ} (hkl : l ≤ k) (t : Fin d → ℕ) :
    dyadicLe (dyadicProj k t) (dyadicProj l t) := leCw_imp_dyadicLe (dyadicProj_mono_left hkl t)
/-- Every dyadic projection precedes the point itself under `dyadicLe`: `π_k t ⪯ t`. -/
theorem dyadicProj_dyadicLe (k : ℕ) (t : Fin d → ℕ) : dyadicLe (dyadicProj k t) t := by
  simpa using dyadicLe_dyadicProj_of_le (Nat.zero_le k) t

/-- For every scale `k`, `dyadicProj k` is monotone nondecreasing with respect to `dyadicLe`. -/
theorem dyadicProj_dyadicLe_mono (k : ℕ) {t u : Fin d → ℕ} (htu : dyadicLe t u) :
    dyadicLe (dyadicProj k t) (dyadicProj k u) := by
  rcases (dyadicLe_iff_eq_or_dyadicLt t u).mp htu with rfl | hlt
  · exact dyadicLe_refl _
  · by_cases hk : dyadicMergeScale t u ≤ k
    · rw [dyadicProj_eq_iff_dyadicMergeScale_le.mpr hk]; exact dyadicLe_refl _
    · have hk_lt : k < dyadicMergeScale t u := Nat.lt_of_not_le hk
      let t₁ := dyadicProj k t; let u₁ := dyadicProj k u
      have hm_tu : 1 ≤ dyadicMergeScale t u := Nat.succ_le_of_lt ((Nat.zero_le k).trans_lt hk_lt)
      have hproj : ∀ m, dyadicProj m t₁ = dyadicProj (max m k) t ∧
          dyadicProj m u₁ = dyadicProj (max m k) u := fun m ↦ by
        rcases le_total m k with hmk | hkm
        · rw [max_eq_right hmk]
          exact ⟨dyadicProj_comp_le_right hmk t, dyadicProj_comp_le_right hmk u⟩
        · rw [max_eq_left hkm]
          exact ⟨dyadicProj_comp_le_left hkm t, dyadicProj_comp_le_left hkm u⟩
      have hm_eq : dyadicMergeScale t₁ u₁ = dyadicMergeScale t u := by
        apply le_antisymm
        · rw [← dyadicProj_eq_iff_dyadicMergeScale_le]
          have h1 := hproj (dyadicMergeScale t u); rw [max_eq_left hk_lt.le] at h1
          rw [h1.1, h1.2]; exact dyadicProj_eq_iff_dyadicMergeScale_le.mpr le_rfl
        · by_contra hcon; push Not at hcon
          have hpeq := dyadicProj_eq_iff_dyadicMergeScale_le.mpr (Nat.le_sub_one_of_lt hcon)
          have h1 := hproj (dyadicMergeScale t u - 1)
          rw [max_eq_left (Nat.le_sub_one_of_lt hk_lt)] at h1; rw [h1.1, h1.2] at hpeq
          exact dyadicMergeScale_lt_of_ne (Nat.sub_lt hm_tu Nat.one_pos) hpeq
      have h1 := hproj (dyadicMergeScale t u - 1)
      rw [max_eq_left (Nat.le_sub_one_of_lt hk_lt)] at h1
      exact Or.inr (by rw [hm_eq, h1.1, h1.2]; exact hlt.2)

/-- If `∀ i, 2 ^ k ∣ b i`, then `dyadicProj k b = b`. -/
theorem dyadicProj_eq_self_of_dvd {k : ℕ} {b : Fin d → ℕ} (hb : ∀ i, 2 ^ k ∣ b i) :
    dyadicProj k b = b := by ext i; rw [dyadicProj_apply, Nat.div_mul_cancel (hb i)]

/-- For `b ∈ 2 ^ k ℕ ^ d`, every `t ∈ dyadicCell k b` satisfies `dyadicProj k t = b`. -/
theorem dyadicProj_eq_of_mem_dyadicCell {k : ℕ} {b t : Fin d → ℕ}
    (hb : ∀ i, 2 ^ k ∣ b i) (ht : t ∈ dyadicCell k b) : dyadicProj k t = b := by
  ext i; obtain ⟨q, hq⟩ := hb i; have hti := (mem_dyadicCell.mp ht) i
  have hdiv : t i / 2 ^ k = q := Nat.div_eq_of_lt_le
    (by rw [mul_comm]; exact hq ▸ hti.1) (by rw [add_mul, one_mul, mul_comm q]; exact hq ▸ hti.2)
  rw [dyadicProj_apply, hdiv, hq, mul_comm]

theorem dyadicProj_eq_iff_mem_dyadicCell {k : ℕ} {t t' : Fin d → ℕ} :
    dyadicProj k t' = dyadicProj k t ↔ t' ∈ dyadicCell k (dyadicProj k t) :=
  ⟨fun h ↦ mem_dyadicCell.mpr fun i ↦ by
      rw [← congrFun h i]; exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by positivity)⟩,
    fun ht' ↦ dyadicProj_eq_of_mem_dyadicCell (two_pow_dvd_dyadicProj k t) ht'⟩

/-- Invariance of the strict prefix `dyadicPrefixLt k` across `t ∈ dyadicCell k b`. -/
theorem dyadicPrefixLt_eq_of_mem_dyadicCell {k : ℕ} {b t : Fin d → ℕ}
    (hb : ∀ i, 2 ^ k ∣ b i) (ht : t ∈ dyadicCell k b) :
    dyadicPrefixLt k t = dyadicPrefixLt k b := by
  ext t'; simp only [mem_dyadicPrefixLt, dyadicProj_eq_of_mem_dyadicCell hb ht,
    dyadicProj_eq_self_of_dvd hb]

/-- Invariance of the weak prefix `dyadicPrefixLe k` across `t ∈ dyadicCell k b`. -/
theorem dyadicPrefixLe_eq_of_mem_dyadicCell {k : ℕ} {b t : Fin d → ℕ}
    (hb : ∀ i, 2 ^ k ∣ b i) (ht : t ∈ dyadicCell k b) :
    dyadicPrefixLe k t = dyadicPrefixLe k b := by
  ext t'; simp only [mem_dyadicPrefixLe, dyadicProj_eq_of_mem_dyadicCell hb ht,
    dyadicProj_eq_self_of_dvd hb]

/-- Characterization `dyadicPrefixLt k t = {t' | dyadicLt t' (dyadicProj k t)}`. -/
theorem dyadicPrefixLt_eq_setOf_dyadicLt (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLt k t = {t' | dyadicLt t' (dyadicProj k t)} := by
  ext t'; simp only [mem_dyadicPrefixLt, Set.mem_ofPred_eq]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot; rw [not_dyadicLt_iff_dyadicLe] at hnot
    have hm := dyadicProj_dyadicLe_mono k hnot; rw [dyadicProj_idem] at hm
    exact ((dyadicLt_iff_dyadicLe_not_le _ _).mp hlt).2 hm
  · have h1 := dyadicProj_dyadicLe k t'; have hle := dyadicLe_trans h1 (Or.inr hlt.2)
    have hne : dyadicProj k t' ≠ dyadicProj k t := fun heq ↦
      ((dyadicLt_iff_dyadicLe_not_le _ _).mp hlt).2 (heq ▸ h1)
    exact ⟨hne, hle.resolve_left hne⟩

/-- Decomposition of `dyadicPrefixLe k t` into `dyadicPrefixLt k t` and `dyadicCell k (π_k t)`. -/
theorem dyadicPrefixLe_eq_dyadicPrefixLt_union_dyadicCell (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLe k t =
      dyadicPrefixLt k t ∪ (dyadicCell k (dyadicProj k t) : Set (Fin d → ℕ)) := by
  ext t'; simp only [mem_dyadicPrefixLe, Set.mem_union, mem_dyadicPrefixLt, Finset.mem_coe,
    ← dyadicProj_eq_iff_mem_dyadicCell, dyadicLe_iff_eq_or_dyadicLt, or_comm]

/-- `dyadicPrefixLt k t` and `dyadicCell k (dyadicProj k t)` are disjoint. -/
theorem disjoint_dyadicPrefixLt_dyadicCell (k : ℕ) (t : Fin d → ℕ) :
    Disjoint (dyadicPrefixLt k t) (dyadicCell k (dyadicProj k t) : Set (Fin d → ℕ)) := by
  rw [Set.disjoint_left]; intro t' hlt hcell
  rw [mem_dyadicPrefixLt, ← dyadicProj_eq_iff_mem_dyadicCell.mpr hcell] at hlt
  exact dyadicLt_irrefl _ hlt

/-- Strict dyadic prefixes shrink with increasing scale: `Π^≺_{k+1}(t) ⊆ Π^≺_k(t)`. -/
theorem dyadicPrefixLt_succ_subset (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLt (k + 1) t ⊆ dyadicPrefixLt k t := fun _ ht' ↦ by
  rw [dyadicPrefixLt_eq_setOf_dyadicLt] at ht' ⊢
  rcases (dyadicLe_iff_eq_or_dyadicLt _ _).mp
      (dyadicLe_dyadicProj_of_le (Nat.le_succ k) t) with heq | hlt
  · exact heq ▸ ht'
  · exact dyadicLt_trans ht' hlt

/-- Strict dyadic prefix `dyadicPrefixLt k t` is contained in `dyadicPrefixLe k t`. -/
theorem dyadicPrefixLt_subset_dyadicPrefixLe (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLt k t ⊆ dyadicPrefixLe k t := fun _ ht' ↦ Or.inr ht'.2

/-- Weak dyadic prefixes grow with increasing scale: `Π_k(t) ⊆ Π_{k+1}(t)`. -/
theorem dyadicPrefixLe_subset_dyadicPrefixLe_succ (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLe k t ⊆ dyadicPrefixLe (k + 1) t := fun _ ht' ↦ by
  have hm := dyadicProj_dyadicLe_mono (k + 1) ht'
  rwa [dyadicProj_comp_le_left (Nat.le_succ k), dyadicProj_comp_le_left (Nat.le_succ k)] at hm

/-- For `0 < k`, `dyadicPrefixLt k t ⊆ dyadicPrefixLt (k - 1) t`. -/
theorem dyadicPrefixLt_subset_dyadicPrefixLt_pred {k : ℕ} (hk : 0 < k) (t : Fin d → ℕ) :
    dyadicPrefixLt k t ⊆ dyadicPrefixLt (k - 1) t := by
  rw [← Nat.sub_add_cancel hk]; exact dyadicPrefixLt_succ_subset (k - 1) t

/-- For `0 < k`, `dyadicPrefixLe (k - 1) t ⊆ dyadicPrefixLe k t`. -/
theorem dyadicPrefixLe_pred_subset_dyadicPrefixLe {k : ℕ} (hk : 0 < k) (t : Fin d → ℕ) :
    dyadicPrefixLe (k - 1) t ⊆ dyadicPrefixLe k t := by
  rw [← Nat.sub_add_cancel hk]; exact dyadicPrefixLe_subset_dyadicPrefixLe_succ (k - 1) t

/-- Points in `dyadicCell k (dyadicProj k t)` share the strict scale-`k` prefix of `t`. -/
theorem dyadicPrefixLt_dyadicProj (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLt k (dyadicProj k t) = dyadicPrefixLt k t :=
  (dyadicPrefixLt_eq_of_mem_dyadicCell (two_pow_dvd_dyadicProj k t)
    (dyadicProj_eq_iff_mem_dyadicCell.mp rfl)).symm

/-- Points in `dyadicCell k (dyadicProj k t)` share the weak scale-`k` prefix of `t`. -/
theorem dyadicPrefixLe_dyadicProj (k : ℕ) (t : Fin d → ℕ) :
    dyadicPrefixLe k (dyadicProj k t) = dyadicPrefixLe k t :=
  (dyadicPrefixLe_eq_of_mem_dyadicCell (two_pow_dvd_dyadicProj k t)
    (dyadicProj_eq_iff_mem_dyadicCell.mp rfl)).symm

/-- For `b ∈ s.image (dyadicProj k)`, `dyadicProj k b = b`. -/
theorem dyadicProj_eq_self_of_mem_image {s : Finset (Fin d → ℕ)} {k : ℕ} {b : Fin d → ℕ}
    (hb : b ∈ s.image (dyadicProj k)) : dyadicProj k b = b := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb; exact dyadicProj_idem k t

/-- For `b ∈ s.image (dyadicProj k)` and `t ∈ dyadicCell k b`, `dyadicProj k t = b`. -/
theorem dyadicProj_eq_of_mem_image_mem_dyadicCell {s : Finset (Fin d → ℕ)} {k : ℕ}
    {b t : Fin d → ℕ} (hb : b ∈ s.image (dyadicProj k)) (ht : t ∈ dyadicCell k b) :
    dyadicProj k t = b := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
  exact dyadicProj_eq_of_mem_dyadicCell (two_pow_dvd_dyadicProj k u) ht
end DyadicCells

end Papers.arxiv_2306_16403
