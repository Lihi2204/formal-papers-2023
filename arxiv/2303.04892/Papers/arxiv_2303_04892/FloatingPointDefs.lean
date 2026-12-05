module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Gaussian Elimination Definitions and Pivoting Classes

Floating-point roundoff model, step-by-step elimination iterates, pivoting classes
(`floatPartialPivotedSet`, `floatCompletePivotedSet`), and floating-point growth factors
(`floatGrowthFactor`, `floatGrowthFactorSup`) for Section `\label{sec:float}` of Edelman and
Urschel, *Some New Results on the Maximum Growth Factor in Gaussian Elimination*
(`arXiv:2303.04892`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2303_04892.unitRoundoff`, `Papers.arxiv_2303_04892.FloatRoundoff`,
  `Papers.arxiv_2303_04892.FloatRoundoff.IsBounded`.
* `Papers.arxiv_2303_04892.floatGeStep`, `Papers.arxiv_2303_04892.floatGeIter`.
* `Papers.arxiv_2303_04892.floatPartialPivotedSet`,
  `Papers.arxiv_2303_04892.floatCompletePivotedSet`.
* `Papers.arxiv_2303_04892.floatGeMaxNorm`,
  `Papers.arxiv_2303_04892.floatGeTraceMaxNorm`,
  `Papers.arxiv_2303_04892.floatGrowthFactor`,
  `Papers.arxiv_2303_04892.floatGrowthFactorSup`.

## Source correspondence

Corresponds to the floating-point definitions in Section `\label{sec:float}` of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

private lemma le_ciSup_of_le_finite {α : Sort*} [Finite α] {f : α → ℝ} {c : ℝ} (i : α)
    (h : c ≤ f i) : c ≤ ⨆ j, f j := le_trans h (le_ciSup (Set.finite_range f).bddAbove i)

private lemma ciSup_nonneg_of_finite {α : Sort*} [Finite α] {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  cases isEmpty_or_nonempty α with | inl _ => simp | inr h => obtain ⟨i⟩ := h
                                                              exact le_ciSup_of_le_finite i (hf i)

private lemma ciSup_le_iff_of_nonneg {α : Sort*} [Finite α] {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    (⨆ i, f i) ≤ c ↔ ∀ i, f i ≤ c := by
  cases isEmpty_or_nonempty α with
  | inl _ => simp [hc] | inr _ => exact ciSup_le_iff (Set.finite_range f).bddAbove

/-! ### Section 1: Unit Roundoff and Floating-Point Roundoff Parameters -/
section UnitRoundoffAndErrors

/-- Unit roundoff `u = β ^ (1 - t) / 2` in base `β` with `t`-digit precision. -/
noncomputable def unitRoundoff (β t : ℕ) : ℝ := (β : ℝ) ^ (1 - (t : ℤ)) / 2
theorem unitRoundoff_def (β t : ℕ) : unitRoundoff β t = (β : ℝ) ^ (1 - (t : ℤ)) / 2 := rfl
theorem unitRoundoff_nonneg (β t : ℕ) : 0 ≤ unitRoundoff β t := by rw [unitRoundoff_def]; positivity
theorem unitRoundoff_pos {β : ℕ} (hβ : 0 < β) (t : ℕ) : 0 < unitRoundoff β t := by
  rw [unitRoundoff_def]; have : (0 : ℝ) < β := Nat.cast_pos.mpr hβ; positivity
theorem unitRoundoff_le_one_half {β t : ℕ} (hβ : 2 ≤ β) (ht : 1 ≤ t) :
    unitRoundoff β t ≤ 1 / 2 := by
  rw [unitRoundoff_def]
  have hβ1 : (1 : ℝ) ≤ β := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hβ
  linarith [zpow_le_one_of_nonpos₀ hβ1 (by omega : 1 - (t : ℤ) ≤ 0)]

/-- Per-operation relative rounding errors for Gaussian elimination on `n × n` matrices. -/
@[ext] structure FloatRoundoff (n : ℕ) where
  /-- Initial entrywise relative rounding error `|fl(A_{ij}) - A_{ij}| / |A_{ij}|`. -/
  initErr : Fin n → Fin n → ℝ
  /-- Multiplier relative rounding error at elimination step `k` on entry `(i, j)`. -/
  mulErr : Fin (n - 1) → Fin n → Fin n → ℝ
  /-- Subtraction/update relative rounding error at elimination step `k` on entry `(i, j)`. -/
  addErr : Fin (n - 1) → Fin n → Fin n → ℝ
  /-- Pivot division relative rounding error at elimination step `k` on row `i`. -/
  divErr : Fin (n - 1) → Fin n → ℝ

instance (n : ℕ) : Zero (FloatRoundoff n) where zero := ⟨0, 0, 0, 0⟩
@[simp] theorem FloatRoundoff.zero_initErr {n : ℕ} (i j : Fin n) :
    (0 : FloatRoundoff n).initErr i j = 0 := rfl
@[simp] theorem FloatRoundoff.zero_mulErr {n : ℕ} (k : Fin (n - 1)) (i j : Fin n) :
    (0 : FloatRoundoff n).mulErr k i j = 0 := rfl
@[simp] theorem FloatRoundoff.zero_addErr {n : ℕ} (k : Fin (n - 1)) (i j : Fin n) :
    (0 : FloatRoundoff n).addErr k i j = 0 := rfl
@[simp] theorem FloatRoundoff.zero_divErr {n : ℕ} (k : Fin (n - 1)) (i : Fin n) :
    (0 : FloatRoundoff n).divErr k i = 0 := rfl

/-- Predicate asserting every relative rounding error in `e : FloatRoundoff n` has `|·| ≤ u`. -/
def FloatRoundoff.IsBounded {n : ℕ} (e : FloatRoundoff n) (u : ℝ) : Prop :=
  (∀ i j, |e.initErr i j| ≤ u) ∧ (∀ k i j, |e.mulErr k i j| ≤ u) ∧
    (∀ k i j, |e.addErr k i j| ≤ u) ∧ (∀ k i, |e.divErr k i| ≤ u)
theorem FloatRoundoff.isBounded_def {n : ℕ} (e : FloatRoundoff n) (u : ℝ) :
    e.IsBounded u ↔ (∀ i j, |e.initErr i j| ≤ u) ∧ (∀ k i j, |e.mulErr k i j| ≤ u) ∧
      (∀ k i j, |e.addErr k i j| ≤ u) ∧ (∀ k i, |e.divErr k i| ≤ u) := Iff.rfl
theorem FloatRoundoff.isBounded_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (0 : FloatRoundoff n).IsBounded u :=
  ⟨fun _ _ ↦ by simpa using hu, fun _ _ _ ↦ by simpa using hu,
    fun _ _ _ ↦ by simpa using hu, fun _ _ ↦ by simpa using hu⟩
theorem FloatRoundoff.IsBounded.mono {n : ℕ} {e : FloatRoundoff n} {u v : ℝ} (huv : u ≤ v)
    (he : e.IsBounded u) : e.IsBounded v :=
  ⟨fun i j ↦ le_trans (he.1 i j) huv, fun k i j ↦ le_trans (he.2.1 k i j) huv,
    fun k i j ↦ le_trans (he.2.2.1 k i j) huv, fun k i ↦ le_trans (he.2.2.2 k i) huv⟩
end UnitRoundoffAndErrors

/-! ### Section 2: Floating-Point Gaussian Elimination Iterates -/
section FloatGE

/-- Single step of floating-point Gaussian elimination at index `k` with roundoff `e`. -/
noncomputable def floatGeStep {n : ℕ} (e : FloatRoundoff n) (k : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hk : k < n - 1 then
    let k' : Fin (n - 1) := ⟨k, hk⟩; let k₀ : Fin n := Fin.castLE (Nat.sub_le n 1) k'
    Matrix.of fun i j ↦ if k < i.val ∧ k < j.val then
      (M i j - (M i k₀ / M k₀ k₀) * (1 + e.divErr k' i) * M k₀ j * (1 + e.mulErr k' i j)) *
        (1 + e.addErr k' i j) else M i j
  else M

theorem floatGeStep_def {n : ℕ} (e : FloatRoundoff n) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    floatGeStep e k M = if hk : k < n - 1 then
      let k' : Fin (n - 1) := ⟨k, hk⟩; let k₀ : Fin n := Fin.castLE (Nat.sub_le n 1) k'
      Matrix.of fun i j ↦ if k < i.val ∧ k < j.val then
        (M i j - (M i k₀ / M k₀ k₀) * (1 + e.divErr k' i) * M k₀ j * (1 + e.mulErr k' i j)) *
          (1 + e.addErr k' i j) else M i j else M := rfl

theorem floatGeStep_apply {n : ℕ} (e : FloatRoundoff n) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : floatGeStep e k M i j = if hk : k < n - 1 then
      let k' : Fin (n - 1) := ⟨k, hk⟩; let k₀ : Fin n := Fin.castLE (Nat.sub_le n 1) k'
      if k < i.val ∧ k < j.val then
        (M i j - (M i k₀ / M k₀ k₀) * (1 + e.divErr k' i) * M k₀ j * (1 + e.mulErr k' i j)) *
          (1 + e.addErr k' i j) else M i j else M i j := by
  by_cases hk : k < n - 1 <;> simp [floatGeStep_def, hk]

@[simp] theorem floatGeStep_of_le {n : ℕ} (e : FloatRoundoff n) {k : ℕ} (hk : n - 1 ≤ k)
    (M : Matrix (Fin n) (Fin n) ℝ) : floatGeStep e k M = M := by
  simp [floatGeStep_def, not_lt.mpr hk]

theorem floatGeStep_apply_of_lt {n : ℕ} (e : FloatRoundoff n) {k : ℕ} (hk : k < n - 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : k < i.val) (hj : k < j.val) :
    floatGeStep e k M i j =
      (M i j - (M i ⟨k, lt_of_lt_of_le hk (Nat.sub_le n 1)⟩ /
          M ⟨k, lt_of_lt_of_le hk (Nat.sub_le n 1)⟩ ⟨k, lt_of_lt_of_le hk (Nat.sub_le n 1)⟩) *
          (1 + e.divErr ⟨k, hk⟩ i) * M ⟨k, lt_of_lt_of_le hk (Nat.sub_le n 1)⟩ j *
          (1 + e.mulErr ⟨k, hk⟩ i j)) * (1 + e.addErr ⟨k, hk⟩ i j) := by
  simp [floatGeStep_apply, hk, hi, hj]

theorem floatGeStep_apply_of_le_left {n : ℕ} (e : FloatRoundoff n) {k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (j : Fin n) (hi : i.val ≤ k) :
    floatGeStep e k M i j = M i j := by
  rw [floatGeStep_apply]; split_ifs with hk hlt; exacts [(not_lt_of_ge hi hlt.1).elim, rfl, rfl]

theorem floatGeStep_apply_of_le_right {n : ℕ} (e : FloatRoundoff n) {k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {j : Fin n} (hj : j.val ≤ k) :
    floatGeStep e k M i j = M i j := by
  rw [floatGeStep_apply]; split_ifs with hk hlt; exacts [(not_lt_of_ge hj hlt.2).elim, rfl, rfl]

@[simp] theorem floatGeStep_zero_roundoff {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    floatGeStep (0 : FloatRoundoff n) k M = Matrix.geStep M k := by
  ext i j; rw [floatGeStep_apply, Matrix.geStep_apply]; by_cases hk : k < n - 1
  · have hkn : k < n := lt_of_lt_of_le hk (Nat.sub_le n 1)
    simp only [hk, hkn, ↓reduceDIte, FloatRoundoff.zero_divErr, FloatRoundoff.zero_mulErr,
      FloatRoundoff.zero_addErr, add_zero, mul_one]
    split_ifs with hij
    · change M i j - M i ⟨k, hkn⟩ / M ⟨k, hkn⟩ ⟨k, hkn⟩ * M ⟨k, hkn⟩ j = _; ring
    · rfl
  · by_cases hkn : k < n
    · simp [hk, hkn, show ¬ (k < i.val ∧ k < j.val) by intro h; have := i.isLt; omega]
    · simp [hk, hkn]

/-- Sequence of floating-point Gaussian elimination iterates starting from `A` with roundoff `e`. -/
noncomputable def floatGeIter {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => Matrix.of fun i j ↦ A i j * (1 + e.initErr i j)
  | k + 1 => floatGeStep e k (floatGeIter e A k)
theorem floatGeIter_def {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    floatGeIter e A k = Nat.rec (Matrix.of fun i j ↦ A i j * (1 + e.initErr i j))
      (fun m M ↦ floatGeStep e m M) k := by
  induction k with | zero => rfl | succ k ih => change floatGeStep e k _ = _; rw [ih]
@[simp] theorem floatGeIter_zero {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGeIter e A 0 = Matrix.of fun i j ↦ A i j * (1 + e.initErr i j) := rfl
@[simp, grind =] theorem floatGeIter_zero_apply {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    floatGeIter e A 0 i j = A i j * (1 + e.initErr i j) := rfl
theorem floatGeIter_succ {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    floatGeIter e A (k + 1) = floatGeStep e k (floatGeIter e A k) := rfl
@[simp] theorem floatGeIter_zero_roundoff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    floatGeIter (0 : FloatRoundoff n) A k = Matrix.geIter A k := by
  induction k with | zero => ext i j; simp | succ k ih =>
    rw [floatGeIter_succ, Matrix.geIter_succ, ih, floatGeStep_zero_roundoff]

theorem floatGeIter_eq_self_of_le {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ)
    {k t : ℕ} (hkt : k ≤ t) {i j : Fin n} (hij : i.val ≤ k ∨ j.val ≤ k) :
    floatGeIter e A t i j = floatGeIter e A k i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt; induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, floatGeIter_succ]
      rcases hij with hi | hj
      · rw [floatGeStep_apply_of_le_left _ _ _ (le_trans hi (Nat.le_add_right k d)),
          ih (Nat.le_add_right k d)]
      · rw [floatGeStep_apply_of_le_right _ _ _ (le_trans hj (Nat.le_add_right k d)),
          ih (Nat.le_add_right k d)]
theorem floatGeIter_eq_min {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} {i j : Fin n} (hk : min i.val j.val ≤ k) :
    floatGeIter e A k i j = floatGeIter e A (min i.val j.val) i j := by
  refine floatGeIter_eq_self_of_le e A hk ?_
  rcases le_total i.val j.val with h | h; exacts [Or.inl (by simp [h]), Or.inr (by simp [h])]
theorem floatGeIter_eq_of_pred_le {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ)
    {t : ℕ} (ht : n - 1 ≤ t) : floatGeIter e A t = floatGeIter e A (n - 1) := by
  ext i j; exact floatGeIter_eq_self_of_le e A ht (Or.inl (Nat.le_pred_of_lt i.isLt))
end FloatGE

/-! ### Section 3: Floating-Point Pivoting Classes and Growth Factor -/
section FloatPivotingAndGrowth

/-- Floating-point partial pivoting class `\widehat{\mathbf{PP}}_n(S)` for unit roundoff `u`. -/
def floatPartialPivotedSet (n : ℕ) (u : ℝ) (S : Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n) :=
  {p | p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
    (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
    (∀ k i : Fin n, k ≤ i → |floatGeIter p.2 p.1 k.val i k| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
    (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
      let k₀ := Fin.castLE (Nat.sub_le n 1) k
      let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
        (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1)}

/-- Floating-point complete pivoting class `\widehat{\mathbf{CP}}_n(S)` for unit roundoff `u`. -/
def floatCompletePivotedSet (n : ℕ) (u : ℝ) (S : Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n) :=
  {p | p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
    (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
    (∀ k i j : Fin n, k ≤ i → k ≤ j →
      |floatGeIter p.2 p.1 k.val i j| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
    (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
      let k₀ := Fin.castLE (Nat.sub_le n 1) k
      let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
        (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1)}

theorem floatPartialPivotedSet_def (n : ℕ) (u : ℝ) (S : Set ℝ) :
    floatPartialPivotedSet n u S = {p | p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
      (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
      (∀ k i : Fin n, k ≤ i → |floatGeIter p.2 p.1 k.val i k| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
      (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
        let k₀ := Fin.castLE (Nat.sub_le n 1) k
        let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
          (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1)} := rfl
theorem mem_floatPartialPivotedSet_iff (n : ℕ) (u : ℝ) (S : Set ℝ)
    (p : Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n) :
    p ∈ floatPartialPivotedSet n u S ↔ p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
      (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
      (∀ k i : Fin n, k ≤ i → |floatGeIter p.2 p.1 k.val i k| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
      (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
        let k₀ := Fin.castLE (Nat.sub_le n 1) k
        let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
          (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1) := Iff.rfl
theorem floatCompletePivotedSet_def (n : ℕ) (u : ℝ) (S : Set ℝ) :
    floatCompletePivotedSet n u S = {p | p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
      (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
      (∀ k i j : Fin n, k ≤ i → k ≤ j →
        |floatGeIter p.2 p.1 k.val i j| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
      (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
        let k₀ := Fin.castLE (Nat.sub_le n 1) k
        let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
          (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1)} := rfl
theorem mem_floatCompletePivotedSet_iff (n : ℕ) (u : ℝ) (S : Set ℝ)
    (p : Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n) :
    p ∈ floatCompletePivotedSet n u S ↔ p.1.det ≠ 0 ∧ (∀ i j, p.1 i j ∈ S) ∧ p.2.IsBounded u ∧
      (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
      (∀ k i j : Fin n, k ≤ i → k ≤ j →
        |floatGeIter p.2 p.1 k.val i j| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
      (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
        let k₀ := Fin.castLE (Nat.sub_le n 1) k
        let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
          (1 + p.2.divErr k i); |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1) := Iff.rfl

theorem floatCompletePivotedSet_subset_floatPartialPivotedSet (n : ℕ) (u : ℝ) (S : Set ℝ) :
    floatCompletePivotedSet n u S ⊆ floatPartialPivotedSet n u S :=
  fun _ ⟨hd, hS, hb, hpiv, hcp, hm⟩ ↦ ⟨hd, hS, hb, hpiv, fun k i hik ↦ hcp k i k hik le_rfl, hm⟩

theorem zero_mem_floatPartialPivotedSet_of_mem {n : ℕ} {u : ℝ} (hu : 0 ≤ u) {S : Set ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.partialPivotedSet n S) :
    (A, (0 : FloatRoundoff n)) ∈ floatPartialPivotedSet n u S := by
  have hpiv := Matrix.hasNonzeroPivots_of_mem_partialPivotedSet hA
  refine ⟨hA.1, hA.2.1, FloatRoundoff.isBounded_zero hu, fun k ↦ by simpa using hpiv k,
    fun k i hik ↦ by simpa [Real.norm_eq_abs] using hA.2.2 k i hik, fun k i j hik _ ↦ ?_⟩
  simp only [floatGeIter_zero_roundoff, FloatRoundoff.zero_divErr, FloatRoundoff.zero_mulErr,
    add_zero, mul_one]; let k₀ := Fin.castLE (Nat.sub_le n 1) k
  have hdiv : |Matrix.geIter A k.val i k₀ / Matrix.geIter A k.val k₀ k₀| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr (by simpa [k₀] using hpiv k₀))]
    simpa [Real.norm_eq_abs, k₀] using hA.2.2 k₀ i (Nat.le_of_lt hik)
  exact ⟨hdiv, hdiv⟩

theorem zero_mem_floatCompletePivotedSet_of_mem {n : ℕ} {u : ℝ} (hu : 0 ≤ u) {S : Set ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.completePivotedSet n S) :
    (A, (0 : FloatRoundoff n)) ∈ floatCompletePivotedSet n u S := by
  have hpp := zero_mem_floatPartialPivotedSet_of_mem hu
    (Matrix.completePivotedSet_subset_partialPivotedSet n S hA)
  exact ⟨hA.1, hA.2.1, hpp.2.2.1, hpp.2.2.2.1,
    fun k i j hik hjk ↦ by simpa [Real.norm_eq_abs] using hA.2.2 k i j hik hjk, hpp.2.2.2.2.2⟩

/-- Initial max entry norm `⨆ i j, |floatGeIter e A 0 i j|`. -/
noncomputable def floatGeMaxNorm {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ (i : Fin n) (j : Fin n), |floatGeIter e A 0 i j|
theorem floatGeMaxNorm_def {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGeMaxNorm e A = ⨆ (i : Fin n) (j : Fin n), |floatGeIter e A 0 i j| := rfl
theorem floatGeMaxNorm_nonneg {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ floatGeMaxNorm e A :=
  ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦ abs_nonneg _
theorem abs_floatGeIter_zero_le_floatGeMaxNorm {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |floatGeIter e A 0 i j| ≤ floatGeMaxNorm e A :=
  le_ciSup_of_le_finite i (le_ciSup_of_le_finite j le_rfl)
theorem floatGeMaxNorm_le_iff {n : ℕ} {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : 0 ≤ r) : floatGeMaxNorm e A ≤ r ↔ ∀ i j : Fin n, |floatGeIter e A 0 i j| ≤ r := by
  simp only [floatGeMaxNorm_def, ciSup_le_iff_of_nonneg hr]

/-- Trace max norm `⨆ k i j, |floatGeIter e A k i j|` across all iterates `k : Fin n`. -/
noncomputable def floatGeTraceMaxNorm {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ (k : Fin n) (i : Fin n) (j : Fin n), |floatGeIter e A k.val i j|
theorem floatGeTraceMaxNorm_def {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGeTraceMaxNorm e A =
      ⨆ (k : Fin n) (i : Fin n) (j : Fin n), |floatGeIter e A k.val i j| := rfl
theorem floatGeTraceMaxNorm_nonneg {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ floatGeTraceMaxNorm e A := ciSup_nonneg_of_finite fun _ ↦
  ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦ abs_nonneg _
theorem abs_floatGeIter_le_floatGeTraceMaxNorm {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n) :
    |floatGeIter e A k.val i j| ≤ floatGeTraceMaxNorm e A :=
  le_ciSup_of_le_finite k <| le_ciSup_of_le_finite i <| le_ciSup_of_le_finite j le_rfl
theorem floatGeTraceMaxNorm_le_iff {n : ℕ} {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 ≤ r) :
    floatGeTraceMaxNorm e A ≤ r ↔ ∀ k i j : Fin n, |floatGeIter e A k.val i j| ≤ r := by
  simp only [floatGeTraceMaxNorm_def, ciSup_le_iff_of_nonneg hr]

theorem floatGeTraceMaxNorm_eq_sup_ge {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGeTraceMaxNorm e A = ⨆ (k : Fin n), ⨆ i ≥ k, ⨆ j ≥ k, |floatGeIter e A k.val i j| := by
  let R : ℝ := ⨆ (k : Fin n), ⨆ i ≥ k, ⨆ j ≥ k, |floatGeIter e A k.val i j|
  have hR_nn : 0 ≤ R := ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦
    ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦
      ciSup_nonneg_of_finite fun _ ↦ abs_nonneg _
  refine le_antisymm ?_ ?_
  · rw [floatGeTraceMaxNorm_le_iff hR_nn]; intro k i j; let m := min i j
    have hact : ∀ k₀ i₀ j₀ : Fin n, k₀ ≤ i₀ → k₀ ≤ j₀ → |floatGeIter e A k₀.val i₀ j₀| ≤ R :=
      fun k₀ i₀ j₀ hik hjk ↦ le_ciSup_of_le_finite k₀ <| le_ciSup_of_le_finite i₀ <|
        le_ciSup_of_le_finite hik <| le_ciSup_of_le_finite j₀ <| le_ciSup_of_le_finite hjk le_rfl
    by_cases hkm : m ≤ k
    · rw [show floatGeIter e A k.val i j = floatGeIter e A m.val i j by
        simpa [m, Fin.val_min] using floatGeIter_eq_min e A (by simpa [m, Fin.val_min] using hkm)]
      exact hact m i j (min_le_left i j) (min_le_right i j)
    · exact hact k i j (le_trans (lt_of_not_ge hkm).le (min_le_left i j))
        (le_trans (lt_of_not_ge hkm).le (min_le_right i j))
  · have hnn := floatGeTraceMaxNorm_nonneg e A
    exact Real.iSup_le (fun k ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun _ ↦
      Real.iSup_le (fun j ↦ Real.iSup_le (fun _ ↦
        abs_floatGeIter_le_floatGeTraceMaxNorm e A k i j) hnn) hnn) hnn) hnn) hnn

/-- Floating-point Gaussian elimination growth factor `G(A)`. -/
noncomputable def floatGrowthFactor {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ℝ := (⨆ (k : Fin n) (i : Fin n) (j : Fin n), |floatGeIter e A k.val i j|) /
      (⨆ (i : Fin n) (j : Fin n), |floatGeIter e A 0 i j|)
theorem floatGrowthFactor_def {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGrowthFactor e A = (⨆ (k : Fin n) (i : Fin n) (j : Fin n), |floatGeIter e A k.val i j|) /
      (⨆ (i : Fin n) (j : Fin n), |floatGeIter e A 0 i j|) := rfl
theorem floatGrowthFactor_eq_div {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGrowthFactor e A = floatGeTraceMaxNorm e A / floatGeMaxNorm e A := rfl
theorem floatGrowthFactor_nonneg {n : ℕ} (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ floatGrowthFactor e A :=
  div_nonneg (floatGeTraceMaxNorm_nonneg e A) (floatGeMaxNorm_nonneg e A)
@[simp] theorem floatGrowthFactor_zero_roundoff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    floatGrowthFactor (0 : FloatRoundoff n) A = Matrix.growthFactor A := by
  simp [floatGrowthFactor_def, Matrix.growthFactor_def, Real.norm_eq_abs]

/-- Worst-case floating-point growth factor over a set `X`. -/
noncomputable def floatGrowthFactorSup {n : ℕ}
    (X : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)) : ℝ :=
  sSup ((fun p ↦ floatGrowthFactor p.2 p.1) '' X)
theorem floatGrowthFactorSup_def {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)) :
    floatGrowthFactorSup X = sSup ((fun p ↦ floatGrowthFactor p.2 p.1) '' X) := rfl
theorem floatGrowthFactorSup_nonneg {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)) :
    0 ≤ floatGrowthFactorSup X :=
  Real.sSup_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ floatGrowthFactor_nonneg p.2 p.1
theorem floatGrowthFactorSup_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)}
    {c : ℝ} (hc : 0 ≤ c) (hX : ∀ p ∈ X, floatGrowthFactor p.2 p.1 ≤ c) :
    floatGrowthFactorSup X ≤ c := Real.sSup_le (fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hX p hp) hc
theorem le_floatGrowthFactorSup {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)}
    (hbdd : BddAbove ((fun p ↦ floatGrowthFactor p.2 p.1) '' X))
    {p : Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n} (hp : p ∈ X) :
    floatGrowthFactor p.2 p.1 ≤ floatGrowthFactorSup X := le_csSup hbdd (Set.mem_image_of_mem _ hp)
theorem floatGrowthFactorSup_mono {n : ℕ}
    {X Y : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n)} (hXY : X ⊆ Y)
    (hbdd : BddAbove ((fun p ↦ floatGrowthFactor p.2 p.1) '' Y)) :
    floatGrowthFactorSup X ≤ floatGrowthFactorSup Y := by
  by_cases hX : X.Nonempty
  · exact csSup_le_csSup hbdd (hX.image _) (Set.image_mono hXY)
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, floatGrowthFactorSup_def, Set.image_empty,
      Real.sSup_empty]
    exact floatGrowthFactorSup_nonneg Y

end FloatPivotingAndGrowth

end Papers.arxiv_2303_04892
