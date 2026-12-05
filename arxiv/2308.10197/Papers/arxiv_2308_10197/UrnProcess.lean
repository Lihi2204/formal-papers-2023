module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Fady Alajaji, and Bahman
   Gharesifard, "Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors",
   arXiv:2308.10197v2, https://arxiv.org/abs/2308.10197, DOI: https://doi.org/10.1017/nws.2024.3.
   Original paper copyright (c) 2023 Somya Singh, Fady Alajaji, and Bahman Gharesifard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expanding-Color Pólya Urn Process (`arxiv-2308.10197`, Section 2)

Formalizes the expanding-color Pólya urn process of Somya Singh, Fady Alajaji, and Bahman
Gharesifard, *Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors*
(`main.tex`, Section 2 and cumulative draw counts of Section 3).

## Main declarations

- `Papers.arxiv_2308_10197.UrnStep`, `Papers.arxiv_2308_10197.UrnTraj`,
  `Papers.arxiv_2308_10197.drawnColor`, `Papers.arxiv_2308_10197.drawIndicator`,
  `Papers.arxiv_2308_10197.drawVec`, `Papers.arxiv_2308_10197.drawCount`.
- `Papers.arxiv_2308_10197.ballCount`, `Papers.arxiv_2308_10197.totalBalls`,
  `Papers.arxiv_2308_10197.urnRatio`, `Papers.arxiv_2308_10197.urnRatioVec`,
  `Papers.arxiv_2308_10197.urnRatio_eq`, `Papers.arxiv_2308_10197.sum_urnRatio`.
- `Papers.arxiv_2308_10197.extendPrefix`, `Papers.arxiv_2308_10197.urnKernel`,
  `Papers.arxiv_2308_10197.polyaUrnMeasure`,
  `Papers.arxiv_2308_10197.measureReal_inter_drawnColor_eq`,
  `Papers.arxiv_2308_10197.historyMeasurableSpace`, `Papers.arxiv_2308_10197.drawHistoryEvent`,
  `Papers.arxiv_2308_10197.condExp_drawIndicator`, `Papers.arxiv_2308_10197.cond_drawIndicator_eq`,
  `Papers.arxiv_2308_10197.indepFun_drawIndicator_self_drawVec`,
  `Papers.arxiv_2308_10197.measureReal_drawIndicator_eq_one_rec`.

## Source correspondence

- Draw mechanism (Eq. (1), lines 142–152) & Section 3 $N_{j,t}$ (lines 257–259):
  `Papers.arxiv_2308_10197.drawIndicator`, `Papers.arxiv_2308_10197.drawVec`,
  `Papers.arxiv_2308_10197.sum_drawIndicator`, `Papers.arxiv_2308_10197.sum_drawVec`,
  `Papers.arxiv_2308_10197.drawCount`, `Papers.arxiv_2308_10197.sum_drawCount`.
- Composition, Lemma 1, Remark 1, Figure 1 (Eqs. (2)–(5), lines 139–194):
  `Papers.arxiv_2308_10197.ballCount_eq_one_add_sum`, `Papers.arxiv_2308_10197.totalBalls_eq`,
  `Papers.arxiv_2308_10197.urnRatio_eq`, `Papers.arxiv_2308_10197.urnRatioVec_eq`,
  `Papers.arxiv_2308_10197.sum_urnRatio`, `Papers.arxiv_2308_10197.urnRatioVec_samplePath_two`.
- Conditional laws, independence, & marginal recursion (Eqs. (6)–(9), lines 195–217):
  `Papers.arxiv_2308_10197.condExp_drawIndicator`, `Papers.arxiv_2308_10197.cond_drawIndicator_eq`,
  `Papers.arxiv_2308_10197.measureReal_drawIndicator_self_eq_one`,
  `Papers.arxiv_2308_10197.cond_drawIndicator_self_eq_one`,
  `Papers.arxiv_2308_10197.measureReal_drawIndicator_self_eq_zero`,
  `Papers.arxiv_2308_10197.cond_drawIndicator_self_eq_zero`,
  `Papers.arxiv_2308_10197.indepFun_drawIndicator_self_drawVec`,
  `Papers.arxiv_2308_10197.measureReal_drawIndicator_eq_one_rec`,
  `Papers.arxiv_2308_10197.measureReal_drawIndicator_eq_one_sub`.
-/

public section
noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2308_10197

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (t : ℕ) (f : ℕ → α) :
    (∑ idx : Fin t, f (idx.val + 1)) = ∑ j ∈ Finset.Icc 1 t, f j := by
  refine Finset.sum_bij (fun (idx : Fin t) _ ↦ idx.val + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun idx _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), idx.isLt⟩
  · exact fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj hab)
  · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-! ### Coordinate and Trajectory Spaces -/

/-- For every step index `n`, `max 1 n` is positive so `Fin (max 1 n)` is nonempty and pointed. -/
instance instNeZeroMaxOne (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩
/-- Coordinate state space at time `n`: `Fin 1` at `n = 0` and `Fin n` for `n ≥ 1`. -/
abbrev UrnStep (n : ℕ) : Type := Fin (max 1 n)
/-- Infinite sample-path space of the expanding-color Pólya urn process. -/
abbrev UrnTraj : Type := ∀ n : ℕ, UrnStep n
/-- The 1-indexed color drawn at time `t` (`0` at `t = 0`, `(ω t).val + 1` for `t ≥ 1`). -/
def drawnColor (t : ℕ) (ω : UrnTraj) : ℕ := if t = 0 then 0 else (ω t).val + 1
lemma drawnColor_def (t : ℕ) (ω : UrnTraj) :
    drawnColor t ω = if t = 0 then 0 else (ω t).val + 1 := by rfl
@[simp] lemma drawnColor_zero (ω : UrnTraj) : drawnColor 0 ω = 0 := by rfl
@[simp] lemma drawnColor_one (ω : UrnTraj) : drawnColor 1 ω = 1 := by simp [drawnColor]
lemma drawnColor_of_pos {t : ℕ} (ht : 0 < t) (ω : UrnTraj) : drawnColor t ω = (ω t).val + 1 := by
  rw [drawnColor, ite_eq_right_iff.mpr fun h0 ↦ (ht.ne' h0).elim]
lemma one_le_drawnColor {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) : 1 ≤ drawnColor t ω := by
  rw [drawnColor_of_pos ht]; exact Nat.succ_le_succ (Nat.zero_le _)
lemma drawnColor_le {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) : drawnColor t ω ≤ t := by
  rw [drawnColor_of_pos ht]
  exact Nat.succ_le_of_lt (lt_of_lt_of_eq (ω t).isLt (Nat.max_eq_right ht))
lemma drawnColor_mem_Icc {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) : drawnColor t ω ∈ Finset.Icc 1 t :=
  Finset.mem_Icc.mpr ⟨one_le_drawnColor ht ω, drawnColor_le ht ω⟩
@[fun_prop] lemma measurable_drawnColor (t : ℕ) : Measurable (drawnColor t) := by
  by_cases ht : t = 0
  · subst ht; change Measurable fun _ : UrnTraj ↦ (0 : ℕ); exact measurable_const
  · have hfun : drawnColor t = (fun x : UrnStep t ↦ x.val + 1) ∘ (fun ω : UrnTraj ↦ ω t) := by
      ext ω; simp [drawnColor, ht]
    rw [hfun]; exact (Measurable.of_discrete).comp (measurable_pi_apply t)
lemma drawnColor_eq_of_frestrictLe_eq {t n : ℕ} (htn : t ≤ n) {ω ω' : UrnTraj}
    (h : frestrictLe n ω = frestrictLe n ω') : drawnColor t ω = drawnColor t ω' := by
  by_cases ht : t = 0
  · simp [ht]
  · have hcoord : ω t = ω' t := congrFun h ⟨t, Finset.mem_Iic.mpr htn⟩
    simp [drawnColor, ht, hcoord]

/-! ### Draw Indicators, Draw Vectors, and Cumulative Draw Counts -/

/-- Indicator $Z_{j,t}(\omega)$ equal to `1` if `t ≥ 1` and color `j` is drawn at `t`, else `0`. -/
def drawIndicator (t j : ℕ) (ω : UrnTraj) : ℝ := if 1 ≤ t ∧ drawnColor t ω = j then 1 else 0
/-- Length-`t` draw vector $\mathbf{Z}_t(\omega) = (Z_{1,t}(\omega), \dots, Z_{t,t}(\omega))$. -/
def drawVec (t : ℕ) (ω : UrnTraj) : Fin t → ℝ := fun idx ↦ drawIndicator t (idx.val + 1) ω

lemma drawIndicator_def (t j : ℕ) (ω : UrnTraj) :
    drawIndicator t j ω = if 1 ≤ t ∧ drawnColor t ω = j then 1 else 0 := by rfl
lemma drawVec_def (t : ℕ) (ω : UrnTraj) :
    drawVec t ω = fun idx ↦ drawIndicator t (idx.val + 1) ω := by rfl
@[simp] lemma drawVec_apply (t : ℕ) (ω : UrnTraj) (idx : Fin t) :
    drawVec t ω idx = drawIndicator t (idx.val + 1) ω := by rfl
@[simp] lemma drawIndicator_one_one (ω : UrnTraj) : drawIndicator 1 1 ω = 1 := by
  simp [drawIndicator]
@[simp] lemma drawVec_one (ω : UrnTraj) : drawVec 1 ω = fun _ ↦ 1 := by
  ext idx; rw [Fin.fin_one_eq_zero idx]; simp [drawVec]
@[simp] lemma drawIndicator_zero_left (j : ℕ) (ω : UrnTraj) : drawIndicator 0 j ω = 0 := by
  simp [drawIndicator]
@[simp] lemma drawIndicator_zero_right (t : ℕ) (ω : UrnTraj) : drawIndicator t 0 ω = 0 := by
  rw [drawIndicator_def, ite_eq_right_iff]; rintro ⟨ht, h0⟩; have := one_le_drawnColor ht ω; omega
lemma drawIndicator_eq_zero_or_one (t j : ℕ) (ω : UrnTraj) :
    drawIndicator t j ω = 0 ∨ drawIndicator t j ω = 1 := by
  rw [drawIndicator_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
lemma drawIndicator_nonneg (t j : ℕ) (ω : UrnTraj) : 0 ≤ drawIndicator t j ω := by
  rcases drawIndicator_eq_zero_or_one t j ω with h | h <;> linarith
lemma drawIndicator_le_one (t j : ℕ) (ω : UrnTraj) : drawIndicator t j ω ≤ 1 := by
  rcases drawIndicator_eq_zero_or_one t j ω with h | h <;> linarith
lemma drawIndicator_eq_zero_of_lt {t j : ℕ} (h : t < j) (ω : UrnTraj) :
    drawIndicator t j ω = 0 := by
  rw [drawIndicator_def, ite_eq_right_iff]
  rintro ⟨ht, rfl⟩; exact ((drawnColor_le ht ω).not_gt h).elim

/-- For `t ≥ 1`, the draw indicators across colors `1, …, t` sum to `1`. -/
theorem sum_drawIndicator {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) :
    ∑ j ∈ Finset.Icc 1 t, drawIndicator t j ω = 1 := by
  have hcongr : ∀ j ∈ Finset.Icc 1 t,
      drawIndicator t j ω = if drawnColor t ω = j then (1 : ℝ) else 0 :=
    fun j _ ↦ by simp [drawIndicator, ht]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq (Finset.Icc 1 t) (drawnColor t ω) (fun _ ↦ 1)]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (drawnColor_mem_Icc ht ω)).elim
/-- For `t ≥ 1`, the entries of the standard unit vector $\mathbf{Z}_t(\omega)$ sum to `1`. -/
theorem sum_drawVec {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) : ∑ idx : Fin t, drawVec t ω idx = 1 :=
  (sum_fin_eq_sum_Icc t fun j ↦ drawIndicator t j ω).trans (sum_drawIndicator ht ω)
lemma drawVec_eq_iff {t : ℕ} (ht : 1 ≤ t) (ω ω' : UrnTraj) :
    drawVec t ω = drawVec t ω' ↔ drawnColor t ω = drawnColor t ω' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext idx; simp [drawVec, drawIndicator, h]⟩
  let idx : Fin t := ⟨drawnColor t ω - 1, by
    have := one_le_drawnColor ht ω; have := drawnColor_le ht ω; omega⟩
  have hidx : idx.val + 1 = drawnColor t ω := by
    have := one_le_drawnColor ht ω; dsimp [idx]; omega
  have h2 : drawVec t ω' idx = 1 := h ▸ by simp [drawVec, drawIndicator, ht, hidx]
  simp only [drawVec_apply, drawIndicator_def, ht, true_and, hidx] at h2
  split_ifs at h2 with heq <;> [exact heq.symm; norm_num at h2]
@[fun_prop] lemma measurable_drawIndicator (t j : ℕ) : Measurable (drawIndicator t j) := by
  by_cases ht : 1 ≤ t
  · have hfun : drawIndicator t j =
        (fun c : ℕ ↦ if c = j then (1 : ℝ) else 0) ∘ drawnColor t := by
      ext ω; simp [drawIndicator, ht]
    rw [hfun]; exact (Measurable.of_discrete).comp (measurable_drawnColor t)
  · have hfun : drawIndicator t j = fun _ ↦ (0 : ℝ) := by ext ω; simp [drawIndicator, ht]
    rw [hfun]; exact measurable_const
@[fun_prop] lemma measurable_drawVec (t : ℕ) : Measurable (drawVec t) :=
  Measurable.of_eval fun (idx : Fin t) ↦ measurable_drawIndicator t (idx.val + 1)
lemma drawIndicator_eq_of_frestrictLe_eq {t j n : ℕ} (htn : t ≤ n) {ω ω' : UrnTraj}
    (h : frestrictLe n ω = frestrictLe n ω') : drawIndicator t j ω = drawIndicator t j ω' := by
  simp [drawIndicator, drawnColor_eq_of_frestrictLe_eq htn h]
/-- Cumulative draw count $N_{j,t}(\omega)$ of color `j` up to and including time `t`. -/
def drawCount (j t : ℕ) (ω : UrnTraj) : ℕ :=
  ((Finset.Icc j t).filter (fun n ↦ 1 ≤ n ∧ drawnColor n ω = j)).card
lemma drawCount_def (j t : ℕ) (ω : UrnTraj) :
    drawCount j t ω = ((Finset.Icc j t).filter (fun n ↦ 1 ≤ n ∧ drawnColor n ω = j)).card := by rfl
lemma cast_drawCount (j t : ℕ) (ω : UrnTraj) :
    (drawCount j t ω : ℝ) = ∑ n ∈ Finset.Icc j t, drawIndicator n j ω := by
  classical
  rw [drawCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [drawIndicator_def]; split_ifs <;> simp
private lemma drawCount_eq_card_filter_of_one_le {j t : ℕ} (hj : 1 ≤ j) (ω : UrnTraj) :
    drawCount j t ω = ((Finset.Icc j t).filter (fun n ↦ drawnColor n ω = j)).card := by
  rw [drawCount_def]; congr 1
  exact Finset.filter_congr fun n hn ↦ by simp [hj.trans (Finset.mem_Icc.mp hn).1]
@[simp] lemma drawCount_zero_right (j : ℕ) (ω : UrnTraj) : drawCount j 0 ω = 0 := by
  rw [drawCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn; have := (Finset.mem_Icc.mp hn).2; omega
lemma drawCount_eq_zero_of_gt {j t : ℕ} (h : t < j) (ω : UrnTraj) : drawCount j t ω = 0 := by
  rw [drawCount_def, Finset.Icc_eq_empty (not_le.mpr h)]; simp
@[simp] lemma drawCount_succ_left (t : ℕ) (ω : UrnTraj) : drawCount (t + 1) t ω = 0 :=
  drawCount_eq_zero_of_gt (Nat.lt_succ_self t) ω
lemma drawCount_succ {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) :
    drawCount j (t + 1) ω = drawCount j t ω + if drawnColor (t + 1) ω = j then 1 else 0 := by
  have hIcc : Finset.Icc j (t + 1) = insert (t + 1) (Finset.Icc j t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [drawCount_eq_card_filter_of_one_le hj ω, drawCount_eq_card_filter_of_one_le hj ω,
    hIcc, Finset.filter_insert]
  have hnotmem : t + 1 ∉ (Finset.Icc j t).filter (fun n ↦ drawnColor n ω = j) := by
    intro hmem; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2; omega
  split_ifs <;> [rw [Finset.card_insert_of_notMem hnotmem]; rfl]
lemma drawCount_le {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) (ω : UrnTraj) :
    drawCount j t ω ≤ t - j + 1 := by
  induction t, hjt using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [drawCount_succ hj le_rfl ω, drawCount_succ_left]; split_ifs <;> omega
  | succ k hjk ih => rw [drawCount_succ hj (hjk.trans (Nat.le_succ k)) ω]; split_ifs <;> omega
lemma one_le_drawCount_one {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) : 1 ≤ drawCount 1 t ω := by
  rw [drawCount_def]
  exact Finset.one_le_card.mpr ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, le_rfl, drawnColor_one ω⟩⟩
/-- At any time `t`, the cumulative draw counts across colors `1, …, t` sum to `t`. -/
theorem sum_drawCount (t : ℕ) (ω : UrnTraj) : ∑ j ∈ Finset.Icc 1 t, drawCount j t ω = t := by
  induction t with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos s),
      drawCount_succ (Nat.succ_pos s) le_rfl ω, drawCount_succ_left, zero_add]
    have hsum : ∑ x ∈ Finset.Icc 1 s, drawCount x (s + 1) ω =
        ∑ x ∈ Finset.Icc 1 s, (drawCount x s ω + if drawnColor (s + 1) ω = x then 1 else 0) :=
      Finset.sum_congr rfl fun x hx ↦ drawCount_succ (Finset.mem_Icc.mp hx).1
        ((Finset.mem_Icc.mp hx).2.trans (Nat.le_succ s)) ω
    rw [hsum, Finset.sum_add_distrib, ih, add_assoc, ← Finset.sum_Icc_succ_top (Nat.succ_pos s)
      (fun x ↦ if drawnColor (s + 1) ω = x then 1 else 0), Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (drawnColor_mem_Icc (Nat.succ_pos s) ω)).elim]

/-! ### Recursive Urn Ball Counts and Composition Ratios -/

/-- Recursive number of balls of color `j` in the urn at time `t` under reinforcements `Δ`. -/
def ballCount (Δ : ℕ → ℝ) : ℕ → ℕ → UrnTraj → ℝ
  | 0, j, _ => if j = 1 then 1 else 0
  | s + 1, j, ω =>
      if j = s + 2 then 1
      else if 1 ≤ j ∧ j ≤ s + 1 then
        ballCount Δ s j ω + (if drawnColor (s + 1) ω = j then Δ (s + 1) else 0)
      else 0

@[simp] lemma ballCount_zero (Δ : ℕ → ℝ) (j : ℕ) (ω : UrnTraj) :
    ballCount Δ 0 j ω = if j = 1 then 1 else 0 := by rfl
lemma ballCount_succ (Δ : ℕ → ℝ) (s j : ℕ) (ω : UrnTraj) :
    ballCount Δ (s + 1) j ω = if j = s + 2 then 1 else if 1 ≤ j ∧ j ≤ s + 1 then
      ballCount Δ s j ω + (if drawnColor (s + 1) ω = j then Δ (s + 1) else 0) else 0 := by rfl
@[simp] lemma ballCount_zero_color (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    ballCount Δ t 0 ω = 0 := by cases t <;> simp [ballCount_succ]
@[simp] lemma ballCount_top (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    ballCount Δ t (t + 1) ω = 1 := by cases t <;> simp [ballCount_succ]
lemma ballCount_eq_zero_of_gt (Δ : ℕ → ℝ) {t j : ℕ} (h : t + 1 < j) (ω : UrnTraj) :
    ballCount Δ t j ω = 0 := by
  cases t with
  | zero => rw [ballCount_zero, ite_eq_right_iff]; omega
  | succ s => rw [ballCount_succ, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Total number of balls in the urn at time `t` across all active colors `1, …, t + 1`. -/
def totalBalls (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (t + 1), ballCount Δ t j ω
lemma totalBalls_def (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    totalBalls Δ t ω = ∑ j ∈ Finset.Icc 1 (t + 1), ballCount Δ t j ω := by rfl

/-- Urn proportion $U_{j,t}(\omega)$ of color `j` balls among all balls in the urn at time `t`. -/
def urnRatio (Δ : ℕ → ℝ) (j t : ℕ) (ω : UrnTraj) : ℝ := ballCount Δ t j ω / totalBalls Δ t ω
lemma urnRatio_def (Δ : ℕ → ℝ) (j t : ℕ) (ω : UrnTraj) :
    urnRatio Δ j t ω = ballCount Δ t j ω / totalBalls Δ t ω := by rfl

/-- Composition vector $\mathbf{U}_t(\omega) = (U_{1,t}(\omega), \dots, U_{t+1,t}(\omega))$. -/
def urnRatioVec (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) : Fin (t + 1) → ℝ :=
  fun idx ↦ urnRatio Δ (idx.val + 1) t ω
lemma urnRatioVec_def (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    urnRatioVec Δ t ω = fun idx ↦ urnRatio Δ (idx.val + 1) t ω := by rfl
@[simp] lemma urnRatioVec_apply (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) (idx : Fin (t + 1)) :
    urnRatioVec Δ t ω idx = urnRatio Δ (idx.val + 1) t ω := by rfl

/-! ### Closed-Form Composition Formulas, Simplex Sum, and Sample Path -/

/-- Closed-form expression $1 + \sum_{n=j}^{t} \Delta_n Z_{j,n}(\omega)$ for `ballCount`. -/
theorem ballCount_eq_one_add_sum (Δ : ℕ → ℝ) {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1)
    (ω : UrnTraj) : ballCount Δ t j ω = 1 + ∑ n ∈ Finset.Icc j t, Δ n * drawIndicator n j ω := by
  induction t with
  | zero =>
    obtain rfl : j = 1 := by omega
    simp
  | succ s ih =>
    by_cases htop : j = s + 2
    · subst htop; rw [ballCount_top, Finset.Icc_eq_empty (by omega)]; simp
    · have hjs : j ≤ s + 1 := by omega
      have hrec : ballCount Δ (s + 1) j ω =
          ballCount Δ s j ω + (if drawnColor (s + 1) ω = j then Δ (s + 1) else 0) := by
        rw [ballCount_succ, ite_eq_right_iff.mpr fun h ↦ (htop h).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hj, hjs⟩).elim]
      have hterm : (if drawnColor (s + 1) ω = j then Δ (s + 1) else 0) =
          Δ (s + 1) * drawIndicator (s + 1) j ω := by
        rw [drawIndicator_def]
        have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le _)
        simp only [hs1, true_and]; split_ifs <;> ring
      rw [hrec, ih hjs, Finset.sum_Icc_succ_top hjs, hterm]; ring
/-- Under constant `Δ = fun _ ↦ δ`, `ballCount` equals $1 + \delta N_{j,t}(\omega)$. -/
theorem ballCount_const_eq (δ : ℝ) {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) :
    ballCount (fun _ ↦ δ) t j ω = 1 + δ * (drawCount j t ω : ℝ) := by
  rw [ballCount_eq_one_add_sum (fun _ ↦ δ) hj hjt ω, cast_drawCount, Finset.mul_sum]
/-- Closed-form total ball count at time `t`: $(t + 1) + \sum_{k=1}^{t} \Delta_k$. -/
theorem totalBalls_eq (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    totalBalls Δ t ω = (t + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k := by
  induction t with
  | zero => simp [totalBalls]
  | succ s ih =>
    rw [totalBalls_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1 + 1), ballCount_top]
    have hsum : ∑ x ∈ Finset.Icc 1 (s + 1), ballCount Δ (s + 1) x ω =
        ∑ x ∈ Finset.Icc 1 (s + 1),
          (ballCount Δ s x ω + if drawnColor (s + 1) ω = x then Δ (s + 1) else 0) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hxs1⟩
        rw [ballCount_succ, ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hx1, hxs1⟩).elim]
    have hdraw : (∑ x ∈ Finset.Icc 1 (s + 1),
        if drawnColor (s + 1) ω = x then Δ (s + 1) else 0) = Δ (s + 1) := by
      rw [Finset.sum_ite_eq]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (drawnColor_mem_Icc (Nat.succ_pos s) ω)).elim
    rw [hsum, Finset.sum_add_distrib, ← totalBalls_def, ih, hdraw,
      Finset.sum_Icc_succ_top (Nat.succ_pos s)]
    push_cast; ring
/-- Closed-form expression for the urn ratio $U_{j,t}(\omega)$ for `1 ≤ j ≤ t + 1`. -/
theorem urnRatio_eq (Δ : ℕ → ℝ) {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) :
    urnRatio Δ j t ω = (1 + ∑ n ∈ Finset.Icc j t, Δ n * drawIndicator n j ω) /
      ((t + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k) := by
  rw [urnRatio_def, ballCount_eq_one_add_sum Δ hj hjt ω, totalBalls_eq]
/-- Closed-form expression for the top color proportion $U_{t+1,t}(\omega)$. -/
theorem urnRatio_top (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    urnRatio Δ (t + 1) t ω = 1 / ((t + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k) := by
  rw [urnRatio_def, ballCount_top, totalBalls_eq]
/-- Closed-form vector representation of $\mathbf{U}_t(\omega)$ in terms of draw indicators. -/
theorem urnRatioVec_eq (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    urnRatioVec Δ t ω = ((1 + (t : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k)⁻¹) •
      fun idx : Fin (t + 1) ↦
        1 + ∑ n ∈ Finset.Icc (idx.val + 1) t, Δ n * drawIndicator n (idx.val + 1) ω := by
  ext idx
  simp only [urnRatioVec_apply, Pi.smul_apply, smul_eq_mul,
    urnRatio_eq Δ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt idx.isLt) ω]
  ring
lemma urnRatioVec_last (Δ : ℕ → ℝ) (t : ℕ) (ω : UrnTraj) :
    urnRatioVec Δ t ω (Fin.last t) = 1 / ((t + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k) := by
  simp [urnRatioVec, urnRatio_top]
lemma urnRatioVec_penultimate (Δ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) :
    urnRatioVec Δ t ω ⟨t - 1, by omega⟩ =
      (1 + Δ t * drawIndicator t t ω) / ((t + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 t, Δ k) := by
  rw [urnRatioVec_apply]; dsimp only
  rw [Nat.sub_add_cancel ht, urnRatio_eq Δ ht (Nat.le_succ t) ω, Finset.Icc_self,
    Finset.sum_singleton]
@[simp] lemma urnRatio_one_zero (Δ : ℕ → ℝ) (ω : UrnTraj) : urnRatio Δ 1 0 ω = 1 := by
  rw [urnRatio_eq Δ le_rfl le_rfl ω]; simp
private lemma totalBalls_pos_of_Icc {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 t, 0 < Δ k)
    (ω : UrnTraj) : 0 < totalBalls Δ t ω := by
  rw [totalBalls_eq]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 t, Δ k := Finset.sum_nonneg fun k hk ↦ (hΔ k hk).le
  positivity
lemma urnRatio_pos_of_Icc {Δ : ℕ → ℝ} {t j : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 t, 0 < Δ k)
    (hj : 1 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) : 0 < urnRatio Δ j t ω := by
  refine div_pos ?_ (totalBalls_pos_of_Icc hΔ ω)
  rw [ballCount_eq_one_add_sum Δ hj hjt ω]
  have hsum : 0 ≤ ∑ n ∈ Finset.Icc j t, Δ n * drawIndicator n j ω :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg
      (hΔ n (Finset.mem_Icc.mpr ⟨hj.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)).le
      (drawIndicator_nonneg n j ω)
  linarith
lemma urnRatio_pos {Δ : ℕ → ℝ} {t j : ℕ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    (hj : 1 ≤ j) (hjt : j ≤ t + 1) (ω : UrnTraj) : 0 < urnRatio Δ j t ω :=
  urnRatio_pos_of_Icc (fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1) hj hjt ω
private lemma urnRatio_nonneg_of_Icc {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 t, 0 < Δ k)
    (j : ℕ) (ω : UrnTraj) : 0 ≤ urnRatio Δ j t ω := by
  by_cases hj0 : j = 0
  · subst hj0; simp [urnRatio]
  · by_cases hjt : j ≤ t + 1
    · exact (urnRatio_pos_of_Icc hΔ (Nat.pos_of_ne_zero hj0) hjt ω).le
    · rw [urnRatio_def, ballCount_eq_zero_of_gt Δ (not_le.mp hjt) ω, zero_div]
/-- Under positive reinforcements up to time `t`, the urn ratios across `1, …, t + 1` sum to `1`. -/
theorem sum_urnRatio_of_Icc {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 t, 0 < Δ k)
    (ω : UrnTraj) : ∑ j ∈ Finset.Icc 1 (t + 1), urnRatio Δ j t ω = 1 := by
  simp_rw [urnRatio_def, ← Finset.sum_div, ← totalBalls_def]
  exact div_self (totalBalls_pos_of_Icc hΔ ω).ne'
/-- Under `Δ k > 0` for all `k ≥ 1`, the components of $\mathbf{U}_t(\omega)$ sum to `1`. -/
theorem sum_urnRatio {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ≥ 1, 0 < Δ k) (ω : UrnTraj) :
    ∑ j ∈ Finset.Icc 1 (t + 1), urnRatio Δ j t ω = 1 :=
  sum_urnRatio_of_Icc (fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1) ω
lemma urnRatio_le_one_of_Icc {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 t, 0 < Δ k)
    (j : ℕ) (ω : UrnTraj) : urnRatio Δ j t ω ≤ 1 := by
  by_cases hj : j ∈ Finset.Icc 1 (t + 1)
  · rw [← sum_urnRatio_of_Icc hΔ ω]
    exact Finset.single_le_sum (fun i _ ↦ urnRatio_nonneg_of_Icc hΔ i ω) hj
  · rw [Finset.mem_Icc, not_and_or] at hj; rcases hj with hj1 | hjt
    · obtain rfl : j = 0 := by omega
      simp [urnRatio]
    · rw [urnRatio_def, ballCount_eq_zero_of_gt Δ (not_le.mp hjt) ω, zero_div]; exact zero_le_one
lemma urnRatio_le_one {Δ : ℕ → ℝ} {t : ℕ} (hΔ : ∀ k ≥ 1, 0 < Δ k) (j : ℕ) (ω : UrnTraj) :
    urnRatio Δ j t ω ≤ 1 :=
  urnRatio_le_one_of_Icc (fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1) j ω
/-- Sample trajectory realizing the draw sequence $c_1, c_2, c_1$ at times $t = 1, 2, 3$. -/
def sampleTrajTwo : UrnTraj
  | 2 => ⟨1, by decide⟩
  | _ => 0
lemma drawnColor_sampleTrajTwo :
    drawnColor 1 sampleTrajTwo = 1 ∧
      drawnColor 2 sampleTrajTwo = 2 ∧ drawnColor 3 sampleTrajTwo = 1 :=
  ⟨drawnColor_one sampleTrajTwo, by simp [drawnColor, sampleTrajTwo],
    by simp [drawnColor, sampleTrajTwo]⟩
/-- Sample-path verification for $\Delta_t = 2$ and draws $c_1, c_2, c_1$ at $t = 1, 2, 3$. -/
theorem urnRatioVec_samplePath_two {ω : UrnTraj}
    (h2 : drawnColor 2 ω = 2) (h3 : drawnColor 3 ω = 1) :
    let Δ : ℕ → ℝ := fun _ ↦ 2
    urnRatioVec Δ 0 ω = ![1] ∧ urnRatioVec Δ 1 ω = ![3 / 4, 1 / 4] ∧
      urnRatioVec Δ 2 ω = ![3 / 7, 3 / 7, 1 / 7] ∧
      urnRatioVec Δ 3 ω = ![5 / 10, 3 / 10, 1 / 10, 1 / 10] := by
  have h1 : drawnColor 1 ω = 1 := drawnColor_one ω
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
  refine ⟨by ext idx; fin_cases idx; simp, ?_, ?_, ?_⟩
  · ext idx; fin_cases idx <;> simp [urnRatioVec, urnRatio_eq, drawIndicator, h1] <;> norm_num
  · ext idx; fin_cases idx <;> simp [urnRatioVec, urnRatio_eq, hIcc2, drawIndicator, h1, h2] <;>
      norm_num
  · ext idx; fin_cases idx <;>
      simp [urnRatioVec, urnRatio_eq, hIcc3, hIcc23, drawIndicator, h1, h2, h3] <;> norm_num

/-! ### Prefix Extension, Transition Kernels, and Ionescu–Tulcea Measure -/

/-- Extend a trajectory prefix `x₀ : (i : Finset.Iic n) → UrnStep i` by `0` after time `n`. -/
def extendPrefix {n : ℕ} (x₀ : (i : Finset.Iic n) → UrnStep i) : UrnTraj :=
  fun m ↦ if hm : m ≤ n then x₀ ⟨m, Finset.mem_Iic.mpr hm⟩ else 0
lemma extendPrefix_def {n : ℕ} (x₀ : (i : Finset.Iic n) → UrnStep i) (m : ℕ) :
    extendPrefix x₀ m = if hm : m ≤ n then x₀ ⟨m, Finset.mem_Iic.mpr hm⟩ else 0 := by rfl
@[simp] lemma frestrictLe_extendPrefix {n : ℕ} (x₀ : (i : Finset.Iic n) → UrnStep i) :
    frestrictLe n (extendPrefix x₀) = x₀ := by
  ext ⟨m, hm⟩; simp [extendPrefix, Finset.mem_Iic.mp hm]
private lemma ballCount_eq_of_frestrictLe_eq (Δ : ℕ → ℝ) {t n : ℕ} (htn : t ≤ n) (j : ℕ)
    {ω ω' : UrnTraj} (h : frestrictLe n ω = frestrictLe n ω') :
    ballCount Δ t j ω = ballCount Δ t j ω' := by
  induction t with
  | zero => rfl
  | succ s ih =>
    simp only [ballCount_succ, ih (Nat.le_of_succ_le htn), drawnColor_eq_of_frestrictLe_eq htn h]
lemma urnRatio_eq_of_frestrictLe_eq (Δ : ℕ → ℝ) {t n : ℕ} (htn : t ≤ n) (j : ℕ)
    {ω ω' : UrnTraj} (h : frestrictLe n ω = frestrictLe n ω') :
    urnRatio Δ j t ω = urnRatio Δ j t ω' := by
  rw [urnRatio_def, urnRatio_def, ballCount_eq_of_frestrictLe_eq Δ htn j h,
    totalBalls_eq, totalBalls_eq]
@[simp] lemma urnRatio_extendPrefix_frestrictLe (Δ : ℕ → ℝ) (n j : ℕ) (ω : UrnTraj) :
    urnRatio Δ j n (extendPrefix (frestrictLe n ω)) = urnRatio Δ j n ω :=
  urnRatio_eq_of_frestrictLe_eq Δ le_rfl j (frestrictLe_extendPrefix (frestrictLe n ω))
@[fun_prop] lemma measurable_urnRatio (Δ : ℕ → ℝ) (j t : ℕ) : Measurable (urnRatio Δ j t) := by
  have h : urnRatio Δ j t = (fun x₀ ↦ urnRatio Δ j t (extendPrefix x₀)) ∘ frestrictLe t := by
    ext ω; exact (urnRatio_extendPrefix_frestrictLe Δ t j ω).symm
  rw [h]; exact Measurable.of_discrete.comp (measurable_frestrictLe t)
/-- One-step transition kernel at step `n` for the expanding-color Pólya urn process. -/
def urnKernel (Δ : ℕ → ℝ) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → UrnStep i) (UrnStep (n + 1)) where
  toFun :=
    if ∀ k ∈ Finset.Icc 1 n, 0 < Δ k then
      fun x₀ ↦ ∑ x : UrnStep (n + 1),
        ENNReal.ofReal (urnRatio Δ (x.val + 1) n (extendPrefix x₀)) • Measure.dirac x
    else fun _ ↦ Measure.dirac 0
  measurable' := Measurable.of_discrete
lemma urnKernel_def (Δ : ℕ → ℝ) (n : ℕ) :
    urnKernel Δ n =
      { toFun := if ∀ k ∈ Finset.Icc 1 n, 0 < Δ k then
          fun x₀ ↦ ∑ x : UrnStep (n + 1),
            ENNReal.ofReal (urnRatio Δ (x.val + 1) n (extendPrefix x₀)) • Measure.dirac x
        else fun _ ↦ Measure.dirac 0
        measurable' := Measurable.of_discrete } := by rfl
lemma urnKernel_apply (Δ : ℕ → ℝ) (n : ℕ) (x₀ : (i : Finset.Iic n) → UrnStep i) :
    urnKernel Δ n x₀ =
      if ∀ k ∈ Finset.Icc 1 n, 0 < Δ k then
        ∑ x : UrnStep (n + 1),
          ENNReal.ofReal (urnRatio Δ (x.val + 1) n (extendPrefix x₀)) • Measure.dirac x
      else Measure.dirac 0 := by
  rw [urnKernel_def]; dsimp only [Kernel.coe_mk]; split_ifs <;> rfl
lemma urnKernel_apply_of_pos {Δ : ℕ → ℝ} {n : ℕ} (hΔ : ∀ k ∈ Finset.Icc 1 n, 0 < Δ k)
    (x₀ : (i : Finset.Iic n) → UrnStep i) : urnKernel Δ n x₀ = ∑ x : UrnStep (n + 1),
      ENNReal.ofReal (urnRatio Δ (x.val + 1) n (extendPrefix x₀)) • Measure.dirac x := by
  rw [urnKernel_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot hΔ).elim]
/-- `urnKernel Δ n` is unconditionally a Markov kernel for every `Δ` and `n`. -/
instance instIsMarkovKernelUrnKernel (Δ : ℕ → ℝ) (n : ℕ) : IsMarkovKernel (urnKernel Δ n) := by
  refine ⟨fun x₀ ↦ ⟨?_⟩⟩
  by_cases hΔ : ∀ k ∈ Finset.Icc 1 n, 0 < Δ k
  · rw [urnKernel_apply_of_pos hΔ]
    simp only [_root_.sum_apply, _root_.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ urnRatio_nonneg_of_Icc hΔ (x.val + 1) (extendPrefix x₀)),
      sum_fin_eq_sum_Icc (max 1 (n + 1)) (fun j ↦ urnRatio Δ j n (extendPrefix x₀)),
      Nat.max_eq_right (Nat.succ_pos n), sum_urnRatio_of_Icc hΔ, ENNReal.ofReal_one]
  · rw [urnKernel]; dsimp only [Kernel.coe_mk]
    rw [ite_eq_right_iff.mpr fun hp ↦ (hΔ hp).elim]; simp
/-- Ionescu–Tulcea trajectory probability measure of the expanding-color Pólya urn on `UrnTraj`. -/
def polyaUrnMeasure (Δ : ℕ → ℝ) : Measure UrnTraj :=
  Kernel.trajMeasure (Measure.dirac 0) (urnKernel Δ)
lemma polyaUrnMeasure_def (Δ : ℕ → ℝ) :
    polyaUrnMeasure Δ = Kernel.trajMeasure (Measure.dirac 0) (urnKernel Δ) := by rfl
/-- `polyaUrnMeasure Δ` is unconditionally a probability measure for every sequence `Δ`. -/
instance instIsProbabilityMeasurePolyaUrnMeasure (Δ : ℕ → ℝ) :
    IsProbabilityMeasure (polyaUrnMeasure Δ) := by rw [polyaUrnMeasure]; infer_instance

/-! ### Prefix Disintegration Identities -/

/-- Finite-prefix disintegration identity under `Δ k > 0` for `1 ≤ k ≤ n`. -/
theorem measureReal_inter_drawnColor_eq_of_Icc {Δ : ℕ → ℝ} {n j : ℕ}
    (hΔ : ∀ k ∈ Finset.Icc 1 n, 0 < Δ k) (hj : 1 ≤ j) (hjn : j ≤ n + 1)
    {A : Set ((i : Finset.Iic n) → UrnStep i)} :
    (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω = j}) =
      ∫ ω in frestrictLe n ⁻¹' A, urnRatio Δ j n ω ∂(polyaUrnMeasure Δ) := by
  have hmax : max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_pos n)
  let xj : UrnStep (n + 1) := ⟨j - 1, by omega⟩
  have hxj : xj.val + 1 = j := by dsimp [xj]; omega
  have hpre : frestrictLe n ⁻¹' A ∩ {ω : UrnTraj | drawnColor (n + 1) ω = j} =
      (fun ω : UrnTraj ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (A ×ˢ ({xj} : Set _)) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_singleton_iff, drawnColor_of_pos (Nat.succ_pos n), Fin.ext_iff]
    exact ⟨fun ⟨hA, hcol⟩ ↦ ⟨hA, Nat.eq_sub_of_add_eq hcol⟩,
      fun ⟨hA, hval⟩ ↦ ⟨hA, by rw [hval, hxj]⟩⟩
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  have hmeas_enn : polyaUrnMeasure Δ (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω = j}) =
      ∫⁻ ω in frestrictLe n ⁻¹' A, ENNReal.ofReal (urnRatio Δ j n ω) ∂(polyaUrnMeasure Δ) := by
    rw [hpre, ← Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
      (hA_meas.prod (measurableSet_singleton xj)), polyaUrnMeasure_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod hA_meas (measurableSet_singleton xj)]
    have hkern : ∀ x₀ : (i : Finset.Iic n) → UrnStep i,
        urnKernel Δ n x₀ {xj} = ENNReal.ofReal (urnRatio Δ j n (extendPrefix x₀)) :=
      fun x₀ ↦ by rw [urnKernel_apply_of_pos hΔ, ← hxj]; simp [Pi.single_apply]
    simp_rw [hkern]
    rw [setLIntegral_map (f := fun x₀ ↦ ENNReal.ofReal (urnRatio Δ j n (extendPrefix x₀))) hA_meas
      Measurable.of_discrete (measurable_frestrictLe n), ← polyaUrnMeasure_def]
    simp_rw [urnRatio_extendPrefix_frestrictLe]
  rw [Measure.real, hmeas_enn, ← integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun ω ↦ urnRatio_nonneg_of_Icc hΔ j ω
  · exact (measurable_urnRatio Δ j n).aestronglyMeasurable

/-- Prefix disintegration identity under positive reinforcements `Δ k > 0` (`k ≥ 1`). -/
theorem measureReal_inter_drawnColor_eq {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n + 1) {A : Set ((i : Finset.Iic n) → UrnStep i)} :
    (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω = j}) =
      ∫ ω in frestrictLe n ⁻¹' A, urnRatio Δ j n ω ∂(polyaUrnMeasure Δ) :=
  measureReal_inter_drawnColor_eq_of_Icc (fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1) hj hjn

/-- Constant-ratio corollary: `ℙ(E ∩ {drawnColor (n + 1) = j}) = r * ℙ(E)`. -/
theorem measureReal_inter_drawnColor_eq_mul {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n + 1)
    {A : Set ((i : Finset.Iic n) → UrnStep i)} {r : ℝ}
    (hr : ∀ ω ∈ frestrictLe n ⁻¹' A, urnRatio Δ j n ω = r) :
    (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω = j}) =
      r * (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A) := by
  rw [measureReal_inter_drawnColor_eq hΔ hj hjn,
    setIntegral_congr_fun ((measurable_frestrictLe n) MeasurableSet.of_discrete) hr,
    setIntegral_const, smul_eq_mul, mul_comm]
/-- Complementary constant-ratio corollary: `ℙ(E ∩ {drawnColor (n + 1) ≠ j}) = (1 - r) * ℙ(E)`. -/
theorem measureReal_inter_drawnColor_ne_eq_mul {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n + 1)
    {A : Set ((i : Finset.Iic n) → UrnStep i)} {r : ℝ}
    (hr : ∀ ω ∈ frestrictLe n ⁻¹' A, urnRatio Δ j n ω = r) :
    (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω ≠ j}) =
      (1 - r) * (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A) := by
  have hsplit := measureReal_inter_add_sdiff (μ := polyaUrnMeasure Δ) (s := frestrictLe n ⁻¹' A)
    (measurableSet_eq_fun (measurable_drawnColor (n + 1)) (measurable_const (a := j)))
  change (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω = j}) +
      (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A ∩ {ω | drawnColor (n + 1) ω ≠ j}) =
    (polyaUrnMeasure Δ).real (frestrictLe n ⁻¹' A) at hsplit
  rw [measureReal_inter_drawnColor_eq_mul hΔ hj hjn hr] at hsplit; linarith

/-! ### Conditional Laws, Independence of $Z_{t,t}$, and Marginal Recursion -/

/-- History $\sigma$-algebra generated by past draw vectors $\mathbf{Z}_1, \dots, \mathbf{Z}_m$. -/
@[instance_reducible]
def historyMeasurableSpace (m : ℕ) : MeasurableSpace UrnTraj :=
  MeasurableSpace.comap (fun ω (r : Fin m) ↦ drawVec (r.val + 1) ω) inferInstance
lemma historyMeasurableSpace_def (m : ℕ) :
    historyMeasurableSpace m =
      MeasurableSpace.comap (fun ω (r : Fin m) ↦ drawVec (r.val + 1) ω) inferInstance := by rfl

private lemma drawIndicator_eq_one_iff {t : ℕ} (ht : 1 ≤ t) (j : ℕ) (ω : UrnTraj) :
    drawIndicator t j ω = 1 ↔ drawnColor t ω = j := by
  rw [drawIndicator_def]; simp only [ht, true_and]
  split_ifs with hcol <;> [simp [hcol]; norm_num [hcol]]
private lemma drawIndicator_eq_zero_iff {t : ℕ} (ht : 1 ≤ t) (j : ℕ) (ω : UrnTraj) :
    drawIndicator t j ω = 0 ↔ drawnColor t ω ≠ j := by
  rw [drawIndicator_def]; simp only [ht, true_and]
  split_ifs with hcol <;> [norm_num [hcol]; simp [hcol]]
private lemma setOf_drawIndicator_eq_one {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    {ω : UrnTraj | drawIndicator t j ω = 1} = {ω | drawnColor ((t - 1) + 1) ω = j} := by
  ext ω; simp only [Set.mem_ofPred_eq, drawIndicator_eq_one_iff ht, Nat.sub_add_cancel ht]
private lemma setOf_drawIndicator_zero_eq_compl (t j : ℕ) :
    {ω : UrnTraj | drawIndicator t j ω = 0} = {ω | drawIndicator t j ω = 1}ᶜ := by
  ext ω; rcases drawIndicator_eq_zero_or_one t j ω with h0 | h1 <;> [simp [h0]; simp [h1]]

private lemma drawVec_eq_single_iff {t : ℕ} (ht : 1 ≤ t) (idx₀ : Fin t) (ω : UrnTraj) :
    drawVec t ω = Pi.single idx₀ 1 ↔ drawnColor t ω = idx₀.val + 1 := by
  refine ⟨fun hvec ↦ (drawIndicator_eq_one_iff ht (idx₀.val + 1) ω).mp
    (by simpa [drawVec_apply, Pi.single_eq_same] using congrFun hvec idx₀), fun hcol ↦ ?_⟩
  ext idx; by_cases h : idx = idx₀
  · subst h; rw [drawVec_apply, Pi.single_eq_same]
    exact (drawIndicator_eq_one_iff ht (idx.val + 1) ω).mpr hcol
  · rw [drawVec_apply, Pi.single_eq_of_ne h, drawIndicator_eq_zero_iff ht, hcol]
    exact fun heq ↦ h (Fin.ext (Nat.succ.inj heq.symm))
private def decodeDrawVec (k : ℕ) (u : Fin (k + 1) → ℝ) : UrnStep (k + 1) :=
  ∑ idx : Fin (k + 1), if u idx = 1 then
    (⟨idx.val, by have := idx.isLt; have := Nat.max_eq_right (Nat.succ_pos k); omega⟩ :
      UrnStep (k + 1)) else 0
private def decodeHistory {m : ℕ} (v : (r : Fin m) → Fin (r.val + 1) → ℝ) :
    (i : Finset.Iic m) → UrnStep i
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hi⟩ => decodeDrawVec k (v ⟨k, Nat.lt_of_succ_le (Finset.mem_Iic.mp hi)⟩)
/-- `historyMeasurableSpace m` equals the prefix $\sigma$-algebra from `frestrictLe m`. -/
theorem historyMeasurableSpace_eq_comap_frestrictLe (m : ℕ) :
    historyMeasurableSpace m = MeasurableSpace.comap (frestrictLe m) inferInstance := by
  rw [historyMeasurableSpace_def]
  refine le_antisymm (Measurable.comap_le ?_) (Measurable.comap_le ?_)
  · have hcomp : (fun ω (r : Fin m) ↦ drawVec (r.val + 1) ω) =
        (fun x₀ (r : Fin m) ↦ drawVec (r.val + 1) (extendPrefix x₀)) ∘ frestrictLe m := by
      ext ω r idx
      exact (drawIndicator_eq_of_frestrictLe_eq (Nat.succ_le_of_lt r.isLt)
        (frestrictLe_extendPrefix (frestrictLe m ω))).symm
    rw [hcomp]; exact Measurable.of_discrete.comp (comap_measurable _)
  · have hdec_meas : Measurable (decodeHistory (m := m)) := by
      refine Measurable.of_eval fun (p : Finset.Iic m) ↦ ?_
      rcases p with ⟨i, hi⟩
      cases i with
      | zero => exact measurable_const
      | succ k =>
        refine (Finset.measurable_sum Finset.univ fun idx _ ↦
          Measurable.ite (measurableSet_eq_fun (measurable_pi_apply idx) measurable_const)
            measurable_const measurable_const).comp
          (measurable_pi_apply (⟨k, Nat.lt_of_succ_le (Finset.mem_Iic.mp hi)⟩ : Fin m))
    have hcomp : frestrictLe m =
        decodeHistory ∘ (fun ω (r : Fin m) ↦ drawVec (r.val + 1) ω) := by
      funext ω p; rcases p with ⟨i, hi⟩; cases i with
      | zero => exact Fin.ext (by simp [frestrictLe_apply, decodeHistory])
      | succ k =>
        have hmax : max 1 (k + 1) = k + 1 := Nat.max_eq_right (Nat.succ_pos k)
        let idx₀ : Fin (k + 1) := ⟨(ω (k + 1)).val, by have := (ω (k + 1)).isLt; omega⟩
        change ω (k + 1) = decodeDrawVec k (drawVec (k + 1) ω)
        rw [(drawVec_eq_single_iff (Nat.succ_pos k) idx₀ ω).mpr
          (drawnColor_of_pos (Nat.succ_pos k) ω)]
        simp [decodeDrawVec, Pi.single_apply, idx₀]
    rw [hcomp]; exact hdec_meas.comp (comap_measurable _)
lemma historyMeasurableSpace_le (m : ℕ) :
    historyMeasurableSpace m ≤ (inferInstance : MeasurableSpace UrnTraj) := by
  rw [historyMeasurableSpace_def]
  exact (Measurable.of_eval fun r ↦ measurable_drawVec (r.val + 1)).comap_le
private lemma integrable_drawIndicator (Δ : ℕ → ℝ) (t j : ℕ) :
    Integrable (drawIndicator t j) (polyaUrnMeasure Δ) :=
  Integrable.of_mem_Icc 0 1 (measurable_drawIndicator t j).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨drawIndicator_nonneg t j ω, drawIndicator_le_one t j ω⟩)
private lemma setIntegral_drawIndicator_eq_measureReal (Δ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ℕ)
    (S : Set UrnTraj) : ∫ ω in S, drawIndicator t j ω ∂(polyaUrnMeasure Δ) =
      (polyaUrnMeasure Δ).real (S ∩ {ω | drawnColor t ω = j}) := by
  have hind : drawIndicator t j =
      ({ω : UrnTraj | drawnColor t ω = j}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [drawIndicator, ht, Set.indicator_apply]
  rw [hind, setIntegral_indicator (measurableSet_eq_fun (measurable_drawnColor t) measurable_const),
    setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
/-- Conditional expectation of $Z_{j,t}$ given past draws equals `urnRatio Δ j (t - 1)`. -/
theorem condExp_drawIndicator_eq_urnRatio {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure Δ)
        (fun ω ↦ drawIndicator t j ω) =ᵐ[polyaUrnMeasure Δ] fun ω ↦ urnRatio Δ j (t - 1) ω := by
  have ht : 1 ≤ t := hj.trans hjt
  have hΔ' : ∀ k ∈ Finset.Icc 1 (t - 1), 0 < Δ k := fun k hk ↦ hΔ k (Finset.mem_Icc.mp hk).1
  have hint_u : Integrable (urnRatio Δ j (t - 1)) (polyaUrnMeasure Δ) :=
    Integrable.of_mem_Icc 0 1 (measurable_urnRatio Δ j (t - 1)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦
        ⟨urnRatio_nonneg_of_Icc hΔ' j ω, urnRatio_le_one_of_Icc hΔ' j ω⟩)
  have hg_meas : StronglyMeasurable[historyMeasurableSpace (t - 1)]
      (fun ω ↦ urnRatio Δ j (t - 1) ω) := by
    rw [historyMeasurableSpace_eq_comap_frestrictLe]
    have hcomp : (fun ω ↦ urnRatio Δ j (t - 1) ω) =
        (fun x₀ ↦ urnRatio Δ j (t - 1) (extendPrefix x₀)) ∘ frestrictLe (t - 1) := by
      ext ω; exact (urnRatio_extendPrefix_frestrictLe Δ (t - 1) j ω).symm
    rw [hcomp]; exact (Measurable.of_discrete.comp (comap_measurable _)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (historyMeasurableSpace_le (t - 1))
    (integrable_drawIndicator Δ t j) (fun _ _ _ ↦ hint_u.integrableOn) ?_
    hg_meas.aestronglyMeasurable).symm
  intro s hs _; rw [historyMeasurableSpace_eq_comap_frestrictLe] at hs; rcases hs with ⟨A, _, rfl⟩
  have hcol_eq : {ω : UrnTraj | drawnColor t ω = j} =
      {ω : UrnTraj | drawnColor ((t - 1) + 1) ω = j} := by simp [Nat.sub_add_cancel ht]
  rw [setIntegral_drawIndicator_eq_measureReal Δ ht j (frestrictLe (t - 1) ⁻¹' A), hcol_eq,
    measureReal_inter_drawnColor_eq hΔ hj (Nat.sub_add_cancel ht ▸ hjt)]
/-- Conditional expectation formula for $Z_{j,t}$ given $\mathbf{Z}_1, \dots, \mathbf{Z}_{t-1}$. -/
theorem condExp_drawIndicator {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure Δ)
        (fun ω ↦ drawIndicator t j ω) =ᵐ[polyaUrnMeasure Δ]
      fun ω ↦ (1 + ∑ n ∈ Finset.Icc j (t - 1), Δ n * drawIndicator n j ω) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have ht : 1 ≤ t := hj.trans hjt
  filter_upwards [condExp_drawIndicator_eq_urnRatio hΔ hj hjt] with ω hω
  rw [hω, urnRatio_eq Δ hj (Nat.sub_add_cancel ht ▸ hjt) ω]
  have ht_cast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
  rw [ht_cast]
/-- Cylinder event of trajectories realizing a prescribed draw-color tuple `c : Fin m → ℕ`. -/
def drawHistoryEvent {m : ℕ} (c : Fin m → ℕ) : Set UrnTraj :=
  {ω : UrnTraj | ∀ r : Fin m, drawnColor (r.val + 1) ω = c r}
lemma drawHistoryEvent_def {m : ℕ} (c : Fin m → ℕ) :
    drawHistoryEvent c = {ω : UrnTraj | ∀ r : Fin m, drawnColor (r.val + 1) ω = c r} := by rfl
@[simp] lemma mem_drawHistoryEvent {m : ℕ} {c : Fin m → ℕ} {ω : UrnTraj} :
    ω ∈ drawHistoryEvent c ↔ ∀ r : Fin m, drawnColor (r.val + 1) ω = c r := Iff.rfl
lemma drawHistoryEvent_eq_drawVec_event {m : ℕ} {c : Fin m → ℕ}
    (hc : ∀ r : Fin m, c r ∈ Finset.Icc 1 (r.val + 1)) :
    drawHistoryEvent c = {ω : UrnTraj | ∀ r : Fin m, drawVec (r.val + 1) ω =
      Pi.single ⟨c r - 1, by have := Finset.mem_Icc.mp (hc r); omega⟩ 1} := by
  ext ω; simp only [mem_drawHistoryEvent, Set.mem_ofPred_eq]; refine forall_congr' fun r ↦ ?_
  rw [drawVec_eq_single_iff (Nat.succ_pos r.val)]; dsimp only
  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp (hc r)).1]
lemma drawHistoryEvent_eq_preimage_frestrictLe {m : ℕ} (c : Fin m → ℕ) :
    drawHistoryEvent c = frestrictLe m ⁻¹' {x₀ : (i : Finset.Iic m) → UrnStep i |
      ∀ r : Fin m, drawnColor (r.val + 1) (extendPrefix x₀) = c r} := by
  ext ω; simp only [mem_drawHistoryEvent, Set.mem_preimage, Set.mem_ofPred_eq]
  exact forall_congr' fun r ↦ by
    rw [drawnColor_eq_of_frestrictLe_eq (Nat.succ_le_of_lt r.isLt)
      (frestrictLe_extendPrefix (frestrictLe m ω))]
lemma measurableSet_drawHistoryEvent {m : ℕ} (c : Fin m → ℕ) :
    MeasurableSet (drawHistoryEvent c) := by
  rw [drawHistoryEvent_eq_preimage_frestrictLe]
  exact (measurable_frestrictLe m) MeasurableSet.of_discrete
lemma urnRatio_eq_on_drawHistoryEvent (Δ : ℕ → ℝ) {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m + 1)
    {c : Fin m → ℕ} {ω : UrnTraj} (hω : ω ∈ drawHistoryEvent c) :
    urnRatio Δ j m ω = (1 + ∑ r : Fin m, if j ≤ r.val + 1 ∧ c r = j then Δ (r.val + 1) else 0) /
      ((m + 1 : ℝ) + ∑ k ∈ Finset.Icc 1 m, Δ k) := by
  rw [urnRatio_eq Δ hj hjm ω]; congr 2
  have hsplit : (∑ r : Fin m, if j ≤ r.val + 1 ∧ c r = j then Δ (r.val + 1) else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ j ≤ r.val + 1),
        if c r = j then Δ (r.val + 1) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hjr : j ≤ r.val + 1 <;> simp [hjr]
  rw [hsplit]; refine (Finset.sum_bij (fun (r : Fin m) _ ↦ r.val + 1) ?_ ?_ ?_ ?_).symm
  · exact fun r hr ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hr).2, Nat.succ_le_of_lt r.isLt⟩
  · exact fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj hab)
  · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hjn, hnm⟩; have hn1 : 1 ≤ n := hj.trans hjn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp only; omega⟩
  · intro r _; rw [drawIndicator_def, hω r]
    have hr1 : 1 ≤ r.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simp only [hr1, true_and]; split_ifs <;> ring
private lemma denom_pos {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k) {t : ℕ} (ht : 1 ≤ t) :
    0 < (t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k := by
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 (t - 1), Δ k :=
    Finset.sum_nonneg fun k hk ↦ (hΔ k (Finset.mem_Icc.mp hk).1).le
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  linarith
/-- Every valid finite draw history `c` has strictly positive real probability under `Δ k > 0`. -/
theorem measureReal_drawHistoryEvent_pos {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {m : ℕ} {c : Fin m → ℕ} (hc : ∀ r : Fin m, c r ∈ Finset.Icc 1 (r.val + 1)) :
    0 < (polyaUrnMeasure Δ).real (drawHistoryEvent c) := by
  induction m with
  | zero =>
    have huniv : drawHistoryEvent c = Set.univ := by ext ω; simp [drawHistoryEvent]
    rw [huniv, probReal_univ]; exact zero_lt_one
  | succ k ih =>
    have hpos_init := ih (c := Fin.init c) fun r ↦ hc r.castSucc
    obtain ⟨ω₀, hω₀⟩ : (drawHistoryEvent (Fin.init c)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he, Measure.real] at hpos_init
    have hdecomp : drawHistoryEvent c =
        drawHistoryEvent (Fin.init c) ∩ {ω : UrnTraj | drawnColor (k + 1) ω = c (Fin.last k)} := by
      ext ω; simp only [mem_drawHistoryEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init]
      exact ⟨fun h ↦ ⟨fun r ↦ h r.castSucc, h (Fin.last k)⟩,
        fun ⟨h1, h2⟩ r ↦ Fin.lastCases h2 (fun j ↦ h1 j) r⟩
    rcases Finset.mem_Icc.mp (hc (Fin.last k)) with ⟨hc1, hck⟩
    have hck' : c (Fin.last k) ≤ k + 1 := by simpa using hck
    rw [hdecomp, drawHistoryEvent_eq_preimage_frestrictLe (Fin.init c),
      measureReal_inter_drawnColor_eq_mul hΔ hc1 hck' (r := urnRatio Δ (c (Fin.last k)) k ω₀),
      ← drawHistoryEvent_eq_preimage_frestrictLe (Fin.init c)]
    · exact mul_pos (urnRatio_pos hΔ hc1 hck' ω₀) hpos_init
    · intro ω hω; rw [← drawHistoryEvent_eq_preimage_frestrictLe (Fin.init c)] at hω
      exact (urnRatio_eq_on_drawHistoryEvent Δ hc1 hck' hω).trans
        (urnRatio_eq_on_drawHistoryEvent Δ hc1 hck' hω₀).symm
/-- Every valid finite draw history `c` has nonzero measure under `polyaUrnMeasure Δ`. -/
theorem polyaUrnMeasure_drawHistoryEvent_ne_zero {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {m : ℕ} {c : Fin m → ℕ} (hc : ∀ r : Fin m, c r ∈ Finset.Icc 1 (r.val + 1)) :
    polyaUrnMeasure Δ (drawHistoryEvent c) ≠ 0 := by
  intro h0; have hpos := measureReal_drawHistoryEvent_pos hΔ hc; simp [Measure.real, h0] at hpos
/-- Conditional probability of `{drawIndicator t j ω = 1}` given `drawHistoryEvent c` as ratio. -/
theorem cond_drawIndicator_eq_urnRatio {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1))
    {ω₀ : UrnTraj} (hω₀ : ω₀ ∈ drawHistoryEvent c) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawIndicator t j ω = 1} = urnRatio Δ j (t - 1) ω₀ := by
  have ht : 1 ≤ t := hj.trans hjt
  have hH_ne' : (polyaUrnMeasure Δ).real (drawHistoryEvent c) ≠ 0 :=
    (measureReal_drawHistoryEvent_pos hΔ hc).ne'
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  rw [Measure.real, ProbabilityTheory.cond_apply (measurableSet_drawHistoryEvent c),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
    setOf_drawIndicator_eq_one ht]
  have hr₀ : ∀ ω ∈ drawHistoryEvent c, urnRatio Δ j (t - 1) ω = urnRatio Δ j (t - 1) ω₀ :=
    fun ω hω ↦ (urnRatio_eq_on_drawHistoryEvent Δ hj (ht1.symm ▸ hjt) hω).trans
      (urnRatio_eq_on_drawHistoryEvent Δ hj (ht1.symm ▸ hjt) hω₀).symm
  rw [drawHistoryEvent_eq_preimage_frestrictLe c] at hr₀ ⊢
  rw [measureReal_inter_drawnColor_eq_mul hΔ hj (ht1.symm ▸ hjt) hr₀,
    ← drawHistoryEvent_eq_preimage_frestrictLe c, mul_comm (urnRatio Δ j (t - 1) ω₀) _,
    inv_mul_cancel_left₀ hH_ne']
/-- Conditional probability of `{drawIndicator t j ω = 1}` given valid `drawHistoryEvent c`. -/
theorem cond_drawIndicator_eq {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {c : Fin (t - 1) → ℕ} (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1)) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawIndicator t j ω = 1} =
      (1 + ∑ r : Fin (t - 1), if j ≤ r.val + 1 ∧ c r = j then Δ (r.val + 1) else 0) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have hpos := measureReal_drawHistoryEvent_pos hΔ hc
  obtain ⟨ω₀, hω₀⟩ : (drawHistoryEvent c).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he, Measure.real] at hpos
  have ht : 1 ≤ t := hj.trans hjt
  rw [cond_drawIndicator_eq_urnRatio hΔ hj hjt hc hω₀,
    urnRatio_eq_on_drawHistoryEvent Δ hj (Nat.sub_add_cancel ht ▸ hjt) hω₀]
  have ht_cast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
  rw [ht_cast]
/-- Complement identity $P(Z_{j,t} = 1) = 1 - P(Z_{j,t} = 0)$ for draw indicators. -/
theorem measureReal_drawIndicator_eq_one_sub (Δ : ℕ → ℝ) (t j : ℕ) :
    (polyaUrnMeasure Δ).real {ω | drawIndicator t j ω = 1} =
      1 - (polyaUrnMeasure Δ).real {ω | drawIndicator t j ω = 0} := by
  rw [setOf_drawIndicator_zero_eq_compl,
    measureReal_compl (measurableSet_eq_fun (measurable_drawIndicator t j) measurable_const),
    probReal_univ, sub_sub_cancel]
private lemma urnRatio_self_pred (Δ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : UrnTraj) :
    urnRatio Δ t (t - 1) ω = 1 / ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have htop := urnRatio_top Δ (t - 1) ω; rw [ht1] at htop
  have ht_cast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by exact_mod_cast ht1
  rwa [ht_cast] at htop
/-- Marginal probability $P(Z_{t,t} = 1) = 1 / (t + \sum_{k=1}^{t-1} \Delta_k)$ for `t ≥ 1`. -/
theorem measureReal_drawIndicator_self_eq_one {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t : ℕ} (ht : 1 ≤ t) : (polyaUrnMeasure Δ).real {ω | drawIndicator t t ω = 1} =
      1 / ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  rw [setOf_drawIndicator_eq_one ht, ← Set.univ_inter {ω | drawnColor ((t - 1) + 1) ω = t},
    ← Set.preimage_univ (f := frestrictLe (t - 1)),
    measureReal_inter_drawnColor_eq_mul hΔ ht (Nat.sub_add_cancel ht ▸ le_rfl)
      (fun ω _ ↦ urnRatio_self_pred Δ ht ω)]
  simp [probReal_univ]
/-- Conditional expectation of $Z_{t,t}$ given past draw vectors is a deterministic constant. -/
theorem condExp_drawIndicator_self {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k) {t : ℕ} (ht : 1 ≤ t) :
    condExp (historyMeasurableSpace (t - 1)) (polyaUrnMeasure Δ)
        (fun ω ↦ drawIndicator t t ω) =ᵐ[polyaUrnMeasure Δ]
      fun _ ↦ 1 / ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  filter_upwards [condExp_drawIndicator hΔ ht le_rfl] with ω hω
  rw [hω, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
/-- Conditional probability $P(Z_{t,t} = 1 \mid \mathbf{Z}_{t-1}, \dots, \mathbf{Z}_1)$. -/
theorem cond_drawIndicator_self_eq_one {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t : ℕ} (ht : 1 ≤ t) {c : Fin (t - 1) → ℕ}
    (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1)) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawIndicator t t ω = 1} = 1 / ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  rw [cond_drawIndicator_eq hΔ ht le_rfl hc]
  have hsum : (∑ r : Fin (t - 1), if t ≤ r.val + 1 ∧ c r = t then Δ (r.val + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hr : ¬ (t ≤ r.val + 1) := by have := r.isLt; omega
      simp [hr]
  rw [hsum, add_zero]
/-- Marginal probability of not drawing color `c_t` at time `t` (`t ≥ 1`). -/
theorem measureReal_drawIndicator_self_eq_zero {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t : ℕ} (ht : 1 ≤ t) : (polyaUrnMeasure Δ).real {ω | drawIndicator t t ω = 0} =
      ((t - 1 : ℝ) + ∑ n ∈ Finset.Icc 1 (t - 1), Δ n) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have hsub := measureReal_drawIndicator_eq_one_sub Δ t t
  rw [measureReal_drawIndicator_self_eq_one hΔ ht] at hsub
  have heq : (polyaUrnMeasure Δ).real {ω | drawIndicator t t ω = 0} =
      1 - 1 / ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by linarith
  have hden := (denom_pos hΔ ht).ne'
  rw [heq]; field_simp [hden]; ring
/-- Conditional probability $P(Z_{t,t} = 0 \mid \mathbf{Z}_{t-1}, \dots, \mathbf{Z}_1)$. -/
theorem cond_drawIndicator_self_eq_zero {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t : ℕ} (ht : 1 ≤ t) {c : Fin (t - 1) → ℕ}
    (hc : ∀ r : Fin (t - 1), c r ∈ Finset.Icc 1 (r.val + 1)) :
    (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)).real
        {ω | drawIndicator t t ω = 0} =
      ((t - 1 : ℝ) + ∑ n ∈ Finset.Icc 1 (t - 1), Δ n) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have hprob : IsProbabilityMeasure
      (ProbabilityTheory.cond (polyaUrnMeasure Δ) (drawHistoryEvent c)) :=
    ProbabilityTheory.cond_isProbabilityMeasure (polyaUrnMeasure_drawHistoryEvent_ne_zero hΔ hc)
  have hden := (denom_pos hΔ ht).ne'
  rw [setOf_drawIndicator_zero_eq_compl,
    measureReal_compl (measurableSet_eq_fun (measurable_drawIndicator t t) measurable_const),
    probReal_univ, cond_drawIndicator_self_eq_one hΔ ht hc]
  field_simp [hden]; ring
private lemma preimage_zero_one {X : UrnTraj → ℝ} (hX : ∀ ω, X ω = 0 ∨ X ω = 1) (B : Set ℝ)
    [Decidable ((0 : ℝ) ∈ B)] [Decidable ((1 : ℝ) ∈ B)] : X ⁻¹' B =
      if (0 : ℝ) ∈ B then (if (1 : ℝ) ∈ B then Set.univ else {ω | X ω = 0})
      else (if (1 : ℝ) ∈ B then {ω | X ω = 1} else ∅) := by
  split_ifs with h0 h1 h1' <;> (ext ω; rcases hX ω with h | h <;> [simp [*]; simp [*]])
/-- Independence of $Z_{t,t}$ from past draw vectors $(\mathbf{Z}_1, \dots, \mathbf{Z}_{t-1})$. -/
theorem indepFun_drawIndicator_self_drawVec {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t : ℕ} (ht : 1 ≤ t) : IndepFun (fun ω ↦ drawIndicator t t ω)
      (fun ω (r : Fin (t - 1)) ↦ drawVec (r.val + 1) ω) (polyaUrnMeasure Δ) := by
  rw [IndepFun_iff]; intro t₁ t₂ ht₁ ht₂
  change MeasurableSet[historyMeasurableSpace (t - 1)] t₂ at ht₂
  rw [historyMeasurableSpace_eq_comap_frestrictLe] at ht₂
  rcases ht₁ with ⟨B, _, rfl⟩; rcases ht₂ with ⟨A, _, rfl⟩
  have ofReal_real (S : Set UrnTraj) :
      ENNReal.ofReal ((polyaUrnMeasure Δ).real S) = polyaUrnMeasure Δ S :=
    ENNReal.ofReal_toReal (measure_ne_top (polyaUrnMeasure Δ) S)
  suffices hreal : (polyaUrnMeasure Δ).real
        ((fun ω ↦ drawIndicator t t ω) ⁻¹' B ∩ frestrictLe (t - 1) ⁻¹' A) =
      (polyaUrnMeasure Δ).real ((fun ω ↦ drawIndicator t t ω) ⁻¹' B) *
        (polyaUrnMeasure Δ).real (frestrictLe (t - 1) ⁻¹' A) by
    rw [← ofReal_real, ← ofReal_real ((fun ω ↦ drawIndicator t t ω) ⁻¹' B),
      ← ofReal_real (frestrictLe (t - 1) ⁻¹' A), ← ENNReal.ofReal_mul measureReal_nonneg, hreal]
  have h1_ind : (polyaUrnMeasure Δ).real
        ({ω | drawIndicator t t ω = 1} ∩ frestrictLe (t - 1) ⁻¹' A) =
      (polyaUrnMeasure Δ).real {ω | drawIndicator t t ω = 1} *
        (polyaUrnMeasure Δ).real (frestrictLe (t - 1) ⁻¹' A) := by
    rw [measureReal_drawIndicator_self_eq_one hΔ ht, setOf_drawIndicator_eq_one ht, Set.inter_comm,
      measureReal_inter_drawnColor_eq_mul hΔ ht (Nat.sub_add_cancel ht ▸ le_rfl)
        (fun ω _ ↦ urnRatio_self_pred Δ ht ω)]
  classical
  rw [preimage_zero_one (drawIndicator_eq_zero_or_one t t) B]
  split_ifs with h0 h1 h1'
  · simp [probReal_univ]
  · have hsplit := measureReal_inter_add_sdiff (μ := polyaUrnMeasure Δ)
      (s := frestrictLe (t - 1) ⁻¹' A)
      (measurableSet_eq_fun (measurable_drawIndicator t t) (measurable_const (a := (1 : ℝ))))
    have hsdiff : frestrictLe (t - 1) ⁻¹' A \ {ω | drawIndicator t t ω = 1} =
        {ω | drawIndicator t t ω = 0} ∩ frestrictLe (t - 1) ⁻¹' A := by
      rw [setOf_drawIndicator_zero_eq_compl, Set.inter_comm]; rfl
    rw [Set.inter_comm _ {ω | drawIndicator t t ω = 1}, hsdiff, h1_ind,
      measureReal_drawIndicator_eq_one_sub] at hsplit
    linarith
  · exact h1_ind
  · simp
/-- Marginal draw probability $P(Z_{j,t} = 1) = \mathbb{E}[U_{j,t-1}]$ for `1 ≤ j ≤ t`. -/
theorem measureReal_drawIndicator_eq_integral_urnRatio {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | drawIndicator t j ω = 1} =
      ∫ ω, urnRatio Δ j (t - 1) ω ∂(polyaUrnMeasure Δ) := by
  have ht : 1 ≤ t := hj.trans hjt
  rw [setOf_drawIndicator_eq_one ht, ← Set.univ_inter {ω | drawnColor ((t - 1) + 1) ω = j},
    ← Set.preimage_univ (f := frestrictLe (t - 1)),
    measureReal_inter_drawnColor_eq hΔ hj (Nat.sub_add_cancel ht ▸ hjt)]; simp
/-- Recursive marginal probability formula for $P(Z_{j,t} = 1)$ (`1 ≤ j ≤ t`). -/
theorem measureReal_drawIndicator_eq_one_rec {Δ : ℕ → ℝ} (hΔ : ∀ k ≥ 1, 0 < Δ k)
    {t j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    (polyaUrnMeasure Δ).real {ω | drawIndicator t j ω = 1} =
      (1 + ∑ n ∈ Finset.Icc j (t - 1),
          Δ n * (polyaUrnMeasure Δ).real {ω | drawIndicator n j ω = 1}) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
  have ht : 1 ≤ t := hj.trans hjt
  rw [measureReal_drawIndicator_eq_integral_urnRatio hΔ hj hjt]
  have ht_cast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
  have hcongr : (fun ω ↦ urnRatio Δ j (t - 1) ω) =
      fun ω ↦ (1 + ∑ n ∈ Finset.Icc j (t - 1), Δ n * drawIndicator n j ω) /
        ((t : ℝ) + ∑ k ∈ Finset.Icc 1 (t - 1), Δ k) := by
    ext ω; rw [urnRatio_eq Δ hj (Nat.sub_add_cancel ht ▸ hjt) ω, ht_cast]
  rw [hcongr, integral_div]; congr 1
  have hint_sum : Integrable
      (fun ω ↦ ∑ n ∈ Finset.Icc j (t - 1), Δ n * drawIndicator n j ω) (polyaUrnMeasure Δ) :=
    integrable_finsetSum _ fun n _ ↦ (integrable_drawIndicator Δ n j).const_mul (Δ n)
  rw [integral_add (integrable_const 1) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun n _ ↦ (integrable_drawIndicator Δ n j).const_mul (Δ n))]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := hj.trans (Finset.mem_Icc.mp hn).1
  rw [integral_const_mul]; congr 1
  have hind := setIntegral_drawIndicator_eq_measureReal Δ hn1 j Set.univ
  rw [Measure.restrict_univ, Set.univ_inter] at hind; rw [hind]
  congr 1; ext ω; exact (drawIndicator_eq_one_iff hn1 j ω).symm

end Papers.arxiv_2308_10197
