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
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_04892.Extrapolation
public import Papers.arxiv_2303_04892.FloatingPointDefs
public import Papers.arxiv_2303_04892.Stability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Gaussian Elimination Growth Factor and Backward Stability

Formalization of Section `\label{sec:float}` and Theorem `\label{thm:informal_float}` from
Alan Edelman and John Urschel, *Some New Results on the Maximum Growth Factor in Gaussian
Elimination* (`arXiv:2303.04892`), in Lean with standard axioms:

1. **Exponential worst-case bound (`finite_trivial`)**:
   `floatGrowthFactor e A ≤ (1 + (1 + u) ^ 2) ^ (n - 1)` for `(A, e) ∈ floatPartialPivotedSet`.
2. **Floating-point backward stability (`float_backward_stability`)**: matching exact
   pivoting rows/columns of some `B ∈ Matrix.partialPivotedSet n Set.univ` with cumulative
   entrywise perturbation bounds.
3. **Complete-pivoting floating-point growth (`float_growth` and `informal_float`)**:
   high-precision asymptotic equivalence between `G[CP_n(ℝ)]` and `g[CP_n(ℝ)]`.
4. **Non-vacuity witness (`floatCompletePivotedSet_fin_two_witness`)**: explicit `2 × 2` witness
   with nonzero roundoff `e ≠ 0`.

## Main declarations

* `Papers.arxiv_2303_04892.finite_trivial`,
  `Papers.arxiv_2303_04892.floatGrowthFactorSup_partialPivotedSet_le`.
* `Papers.arxiv_2303_04892.float_backward_stability`.
* `Papers.arxiv_2303_04892.float_growth`,
  `Papers.arxiv_2303_04892.informal_float`.
* `Papers.arxiv_2303_04892.floatCompletePivotedSet_fin_two_witness`.

## Source correspondence

Corresponds to `main.tex`:
* Inequality `\label{eqn:finite_trivial}`: `finite_trivial`.
* Lemma `\label{lm:float}`: `float_backward_stability`.
* Theorem `\label{thm:float}`: `float_growth`.
* Theorem `\label{thm:informal_float}`: `informal_float`.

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

private lemma unitRoundoff_mul_bound_of_log_le {β t : ℕ} (hβ : 2 ≤ β) (ht : 1 ≤ t) {M : ℝ}
    (hM : 0 < M) (hlog : (t : ℝ) ≥ 1 + Real.log M / Real.log β) : 2 * M * unitRoundoff β t ≤ 1 := by
  have hβ1 : (1 : ℝ) < β := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hβ
  have hpow : (0 : ℝ) < (β : ℝ) ^ (t - 1) := pow_pos (lt_trans zero_lt_one hβ1) (t - 1)
  have hM_le : M ≤ (β : ℝ) ^ (t - 1) := (Real.log_le_log_iff hM hpow).mp (by
    rw [Real.log_pow, Nat.cast_sub ht, Nat.cast_one]
    exact (div_le_iff₀ (Real.log_pos hβ1)).mp (by linarith))
  rw [unitRoundoff_def, show (β : ℝ) ^ (1 - (t : ℤ)) = ((β : ℝ) ^ (t - 1))⁻¹ by
      rw [show (1 - (t : ℤ)) = -((t - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast],
    show 2 * M * (((β : ℝ) ^ (t - 1))⁻¹ / 2) = M / (β : ℝ) ^ (t - 1) by ring]
  exact (div_le_one hpow).mpr hM_le

/-! ### Section 4: General Floating-Point Growth Bound (`finite_trivial`) -/
section FiniteTrivial

private def IsFloatPP {n : ℕ} (u : ℝ) (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  e.IsBounded u ∧ (∀ k : Fin n, floatGeIter e A k.val k k ≠ 0) ∧
    (∀ k i : Fin n, k ≤ i → |floatGeIter e A k.val i k| ≤ |floatGeIter e A k.val k k|) ∧
    (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
      let k₀ := Fin.castLE (Nat.sub_le n 1) k
      let s := (floatGeIter e A k.val i k₀ / floatGeIter e A k.val k₀ k₀) * (1 + e.divErr k i)
      |s| ≤ 1 ∧ |s * (1 + e.mulErr k i j)| ≤ 1)

private lemma isFloatPP_of_mem {n : ℕ} {u : ℝ} {S : Set ℝ}
    {p : Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n}
    (hp : p ∈ floatPartialPivotedSet n u S) : IsFloatPP u p.2 p.1 :=
  ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

private lemma floatGrowthFactor_le_of_isFloatPP {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ} (hPP : IsFloatPP u e A) :
    floatGrowthFactor e A ≤ (1 + (1 + u) ^ 2) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [floatGrowthFactor_def]
  have hmax_pos : 0 < floatGeMaxNorm e A := lt_of_lt_of_le (abs_pos.mpr (hPP.2.1 ⟨0, hn⟩))
    (abs_floatGeIter_zero_le_floatGeMaxNorm e A ⟨0, hn⟩ ⟨0, hn⟩)
  have hbase : 2 * (1 + u) ≤ 1 + (1 + u) ^ 2 := by nlinarith
  have hbase1 : 1 ≤ 1 + (1 + u) ^ 2 := by linarith [sq_nonneg (1 + u)]
  have hstep : ∀ (m : ℕ), m < n → ∀ i j : Fin n, m ≤ i.val → m ≤ j.val →
      |floatGeIter e A m i j| ≤ (1 + (1 + u) ^ 2) ^ m * floatGeMaxNorm e A := by
    intro m; induction m with
    | zero => intro _ i j _ _; simpa using abs_floatGeIter_zero_le_floatGeMaxNorm e A i j
    | succ m ih =>
        intro hm1 i j hi hj; have hm : m < n - 1 := by omega
        let k' : Fin (n - 1) := ⟨m, hm⟩; let k₀ := Fin.castLE (Nat.sub_le n 1) k'
        have ih_kj := ih (Nat.lt_of_succ_lt hm1) k₀ j le_rfl (Nat.le_of_succ_le hj)
        have ih_ij := ih (Nat.lt_of_succ_lt hm1) i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
        have hadd_bd : |1 + e.addErr k' i j| ≤ 1 + u :=
          le_trans (abs_add_le _ _) (by simpa using hPP.1.2.2.1 k' i j)
        have hupd : floatGeIter e A (m + 1) i j =
            (floatGeIter e A m i j - ((floatGeIter e A m i k₀ / floatGeIter e A m k₀ k₀) *
                (1 + e.divErr k' i) * (1 + e.mulErr k' i j)) * floatGeIter e A m k₀ j) *
              (1 + e.addErr k' i j) := by
          rw [floatGeIter_succ, floatGeStep_apply_of_lt e hm _ hi hj]
          change (floatGeIter e A m i j - (floatGeIter e A m i k₀ / floatGeIter e A m k₀ k₀) *
              (1 + e.divErr k' i) * floatGeIter e A m k₀ j * (1 + e.mulErr k' i j)) *
            (1 + e.addErr k' i j) = _; ring
        rw [hupd, abs_mul]
        have htri : |floatGeIter e A m i j - ((floatGeIter e A m i k₀ / floatGeIter e A m k₀ k₀) *
              (1 + e.divErr k' i) * (1 + e.mulErr k' i j)) * floatGeIter e A m k₀ j| ≤
            2 * ((1 + (1 + u) ^ 2) ^ m * floatGeMaxNorm e A) := by
          have h1 := abs_sub (floatGeIter e A m i j) (((floatGeIter e A m i k₀ /
            floatGeIter e A m k₀ k₀) * (1 + e.divErr k' i) * (1 + e.mulErr k' i j)) *
              floatGeIter e A m k₀ j)
          rw [abs_mul] at h1
          linarith [mul_le_mul (hPP.2.2.2 k' i j hi hj).2 ih_kj (abs_nonneg _) zero_le_one]
        calc _ ≤ (2 * ((1 + (1 + u) ^ 2) ^ m * floatGeMaxNorm e A)) * (1 + u) :=
              mul_le_mul htri hadd_bd (abs_nonneg _) (by positivity)
          _ ≤ (1 + (1 + u) ^ 2) * ((1 + (1 + u) ^ 2) ^ m * floatGeMaxNorm e A) :=
              le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right hbase (by positivity))
          _ = (1 + (1 + u) ^ 2) ^ (m + 1) * floatGeMaxNorm e A := by rw [pow_succ']; ring
  have hB : 0 ≤ (1 + (1 + u) ^ 2) ^ (n - 1) * floatGeMaxNorm e A := by positivity
  rw [floatGrowthFactor_eq_div, div_le_iff₀ hmax_pos, floatGeTraceMaxNorm_eq_sup_ge]
  exact Real.iSup_le (fun k ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun hik ↦
    Real.iSup_le (fun j ↦ Real.iSup_le (fun hjk ↦ le_trans (hstep k.val k.isLt i j hik hjk)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase1 (Nat.le_pred_of_lt k.isLt))
        (floatGeMaxNorm_nonneg e A))) hB) hB) hB) hB) hB

/-- General floating-point partial-pivoting growth bound. -/
theorem finite_trivial {n : ℕ} {u : ℝ} (hu : 0 ≤ u) {A : Matrix (Fin n) (Fin n) ℝ}
    {e : FloatRoundoff n} (hAe : (A, e) ∈ floatPartialPivotedSet n u (Set.univ : Set ℝ)) :
    floatGrowthFactor e A ≤ (1 + (1 + u) ^ 2) ^ (n - 1) :=
  floatGrowthFactor_le_of_isFloatPP hu (isFloatPP_of_mem hAe)
theorem floatGrowthFactorSup_partialPivotedSet_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    floatGrowthFactorSup (floatPartialPivotedSet n u (Set.univ : Set ℝ)) ≤
      (1 + (1 + u) ^ 2) ^ (n - 1) :=
  floatGrowthFactorSup_le (by positivity) fun _ hp ↦ finite_trivial hu hp
end FiniteTrivial

/-! ### Section 5: Trailing Submatrix Reduction and Backward Stability (`lm:float`) -/
section TrailingAndBackwardStability

private noncomputable def trailingMatrix {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (r m : ℕ) (hrm : m + r ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ floatGeIter e A r ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩

private def trailingFloatRoundoff {n : ℕ} (e : FloatRoundoff n) (r m : ℕ) (hrm : m + r ≤ n) :
    FloatRoundoff m where
  initErr := 0
  mulErr := fun t i j ↦
    e.mulErr ⟨t.val + r, by have := t.isLt; omega⟩ ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
  addErr := fun t i j ↦
    e.addErr ⟨t.val + r, by have := t.isLt; omega⟩ ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
  divErr := fun t i ↦ e.divErr ⟨t.val + r, by have := t.isLt; omega⟩ ⟨i.val + r, by omega⟩

private lemma floatGeIter_trailing_submatrix {n : ℕ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (r m : ℕ) (hrm : m + r ≤ n) :
    ∀ (t : ℕ) (i j : Fin m),
      floatGeIter (trailingFloatRoundoff e r m hrm) (trailingMatrix e A r m hrm) t i j =
        floatGeIter e A (t + r) ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
  | 0, i, j => by simp [trailingMatrix, trailingFloatRoundoff]
  | t + 1, i, j => by
      have ih := floatGeIter_trailing_submatrix e A r m hrm t
      rw [floatGeIter_succ, Nat.succ_add, floatGeIter_succ]
      by_cases ht : t < m - 1
      · have hrt : t + r < n - 1 := by omega
        by_cases hij : t < i.val ∧ t < j.val
        · rw [floatGeStep_apply_of_lt _ ht _ hij.1 hij.2, floatGeStep_apply_of_lt e hrt _
              (show t + r < (⟨i.val + r, by omega⟩ : Fin n).val by simp; omega)
              (show t + r < (⟨j.val + r, by omega⟩ : Fin n).val by simp; omega)]
          have ht_m : t < m := lt_of_lt_of_le ht (Nat.sub_le m 1)
          rw [ih i j, ih i ⟨t, ht_m⟩, ih ⟨t, ht_m⟩ j, ih ⟨t, ht_m⟩ ⟨t, ht_m⟩]; rfl
        · rcases not_and_or.mp hij with hi | hj
          · rw [floatGeStep_apply_of_le_left _ _ _ (not_lt.mp hi),
              floatGeStep_apply_of_le_left e _ _ (by simp; omega), ih i j]
          · rw [floatGeStep_apply_of_le_right _ _ _ (not_lt.mp hj),
              floatGeStep_apply_of_le_right e _ _ (by simp; omega), ih i j]
      · rw [floatGeStep_of_le _ (not_lt.mp ht),
          floatGeStep_apply_of_le_left e _ _ (by have := i.isLt; simp; omega), ih i j]

private lemma floatGeIter_shiftOne {m : ℕ} (e : FloatRoundoff (m + 1))
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℕ) (i j : Fin m) :
    floatGeIter (trailingFloatRoundoff e 1 m le_rfl) (trailingMatrix e A 1 m le_rfl) t i j =
      floatGeIter e A (t + 1) i.succ j.succ :=
  floatGeIter_trailing_submatrix e A 1 m le_rfl t i j

private lemma isFloatPP_shiftOne {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {e : FloatRoundoff (m + 1)} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hPP : IsFloatPP u e A) :
    IsFloatPP u (trailingFloatRoundoff e 1 m le_rfl) (trailingMatrix e A 1 m le_rfl) := by
  refine ⟨⟨fun _ _ ↦ by simpa [trailingFloatRoundoff] using hu,
      fun _ _ _ ↦ hPP.1.2.1 _ _ _, fun _ _ _ ↦ hPP.1.2.2.1 _ _ _, fun _ _ ↦ hPP.1.2.2.2 _ _⟩,
    fun k ↦ by rw [floatGeIter_shiftOne]; exact hPP.2.1 k.succ,
    fun k i hik ↦ by rw [floatGeIter_shiftOne, floatGeIter_shiftOne]
                     exact hPP.2.2.1 k.succ i.succ (Fin.succ_le_succ_iff.mpr hik),
    fun k i j hik hjk ↦ ?_⟩
  let k' : Fin ((m + 1) - 1) := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  have hs := hPP.2.2.2 k' i.succ j.succ (Nat.succ_lt_succ hik) (Nat.succ_lt_succ hjk)
  dsimp only; rw [floatGeIter_shiftOne, floatGeIter_shiftOne]; exact hs

private noncomputable def floatBackwardMatrix :
    ∀ {n : ℕ}, FloatRoundoff n → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, _, A => A
  | m + 1, e, A =>
      let M₀ := floatGeIter e A 0
      Matrix.geLift (M₀ 0 0) (fun i ↦ M₀ i.succ 0) (fun j ↦ M₀ 0 j.succ)
        (floatBackwardMatrix (trailingFloatRoundoff e 1 m le_rfl) (trailingMatrix e A 1 m le_rfl))

private lemma finset_Ico_succ_succ {m : ℕ} (a b : Fin m) :
    Finset.Ico a.succ b.succ = (Finset.Ico a b).image Fin.succ := by
  ext x; cases x using Fin.cases with
  | zero => simp | succ _ => simp only [Finset.mem_Ico, Finset.mem_image,
      Fin.succ_le_succ_iff, Fin.succ_lt_succ_iff, Fin.succ_inj, exists_eq_right]

private lemma finset_Ico_zero_succ {m : ℕ} (a : Fin m) :
    Finset.Ico (0 : Fin (m + 1)) a.succ =
      insert 0 ((Finset.Ico ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩ a).image Fin.succ) := by
  ext x; cases x using Fin.cases with
  | zero => simp [Fin.succ_pos]
  | succ _ =>
      simp only [Finset.mem_Ico, Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
        Fin.succ_lt_succ_iff, Fin.succ_inj, exists_eq_right]
      exact ⟨fun h ↦ ⟨Fin.le_iff_val_le_val.mpr (Nat.zero_le _), h.2⟩,
        fun h ↦ ⟨Fin.zero_le _, h.2⟩⟩

private lemma float_backward_step0_err {u d θ φ : ℝ} (M_ij M_0j M_i0 M_00 : ℝ) (hu : 0 ≤ u)
    (hφ : |φ| ≤ u) (hθ : |θ| ≤ u) (hd : |d| ≤ u)
    (hpp0 : |M_i0 / M_00| ≤ 1) (hs_bd : |(M_i0 / M_00) * (1 + d)| ≤ 1) :
    |-φ * M_ij + ((M_i0 / M_00) * (1 + d)) * M_0j * (θ + φ + θ * φ) +
        d * (M_i0 / M_00) * M_0j| ≤ u * (|M_ij| + |M_0j| * (3 + u)) := by
  let s := (M_i0 / M_00) * (1 + d)
  have htri1 := abs_add_le (-φ * M_ij + s * M_0j * (θ + φ + θ * φ)) (d * (M_i0 / M_00) * M_0j)
  have htri2 := abs_add_le (-φ * M_ij) (s * M_0j * (θ + φ + θ * φ))
  have h1 : |-φ * M_ij| ≤ u * |M_ij| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
  have hθφ : |θ + φ + θ * φ| ≤ u * (2 + u) := by
    have ht1 := abs_add_le (θ + φ) (θ * φ); have ht2 := abs_add_le θ φ; rw [abs_mul] at ht1
    linarith [mul_le_mul hθ hφ (abs_nonneg _) hu]
  have h2 : |s * M_0j * (θ + φ + θ * φ)| ≤ u * |M_0j| * (2 + u) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * |M_0j| * (u * (2 + u)) := mul_le_mul (mul_le_mul_of_nonneg_right hs_bd
            (abs_nonneg _)) hθφ (abs_nonneg _) (by positivity)
      _ = u * |M_0j| * (2 + u) := by ring
  have h3 : |d * (M_i0 / M_00) * M_0j| ≤ u * |M_0j| := by
    rw [abs_mul, abs_mul]
    calc _ ≤ u * 1 * |M_0j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hpp0 (abs_nonneg _) hu) (abs_nonneg _)
      _ = u * |M_0j| := by ring
  linarith

private lemma float_backward_stability_aux :
    ∀ {n : ℕ} {u : ℝ} (_ : 0 ≤ u) {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ}
      (_ : IsFloatPP u e A),
      Matrix.HasNonzeroPivots (floatBackwardMatrix e A) ∧
        ∀ k i j : Fin n, k ≤ i → k ≤ j →
          (i = k ∨ j = k →
            Matrix.geIter (floatBackwardMatrix e A) k.val i j = floatGeIter e A k.val i j) ∧
          |floatGeIter e A k.val i j - Matrix.geIter (floatBackwardMatrix e A) k.val i j| ≤
            u * ∑ ℓ ∈ Finset.Ico k (min i j),
              (|floatGeIter e A ℓ.val i j| + |floatGeIter e A ℓ.val ℓ j| * (3 + u))
  | 0, _, _, _, A, _ => ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | m + 1, u, hu, e, A, hPP => by
      let M₀ := floatGeIter e A 0; let A' := trailingMatrix e A 1 m le_rfl
      let e' := trailingFloatRoundoff e 1 m le_rfl; let B' := floatBackwardMatrix e' A'
      obtain ⟨hpivB', ih⟩ := float_backward_stability_aux hu (isFloatPP_shiftOne hu hPP)
      have hM00 : M₀ 0 0 ≠ 0 := hPP.2.1 0
      have hB_def : floatBackwardMatrix e A =
          Matrix.geLift (M₀ 0 0) (fun i ↦ M₀ i.succ 0) (fun j ↦ M₀ 0 j.succ) B' := rfl
      refine ⟨hB_def ▸ (Matrix.hasNonzeroPivots_geLift _ _ _ _).mpr ⟨hM00, hpivB'⟩,
        fun k i j hik hjk ↦ ?_⟩
      cases k using Fin.cases with
      | zero =>
          cases i using Fin.cases with
          | zero => refine ⟨fun _ ↦ by cases j using Fin.cases <;> simp [hB_def, M₀],
              by cases j using Fin.cases <;> simp [hB_def, M₀]⟩
          | succ i' => cases j using Fin.cases with
              | zero => refine ⟨fun _ ↦ by simp [hB_def, M₀], by simp [hB_def, M₀]⟩
              | succ j' =>
                  refine ⟨fun h ↦ by rcases h with h | h <;> simp at h, ?_⟩
                  have hm_pos : 0 < (m + 1) - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i'.isLt
                  let k₀' : Fin ((m + 1) - 1) := ⟨0, hm_pos⟩
                  let d := e.divErr k₀' i'.succ; let θ := e.mulErr k₀' i'.succ j'.succ
                  let φ := e.addErr k₀' i'.succ j'.succ
                  let s := (M₀ i'.succ 0 / M₀ 0 0) * (1 + d)
                  have hA'_eq : A' i' j' =
                      (M₀ i'.succ j'.succ - s * M₀ 0 j'.succ * (1 + θ)) * (1 + φ) := by
                    change floatGeIter e A 1 i'.succ j'.succ = _
                    rw [floatGeIter_succ, floatGeStep_apply_of_lt e hm_pos _
                      (Fin.succ_pos i') (Fin.succ_pos j')]; rfl
                  have hB_succ : Matrix.geIter (floatBackwardMatrix e A) 0 i'.succ j'.succ =
                      B' i' j' + M₀ i'.succ 0 * M₀ 0 j'.succ / M₀ 0 0 := by simp [hB_def]
                  have hsplit : M₀ i'.succ j'.succ -
                        Matrix.geIter (floatBackwardMatrix e A) 0 i'.succ j'.succ =
                      (-φ * M₀ i'.succ j'.succ + s * M₀ 0 j'.succ * (θ + φ + θ * φ) +
                        d * (M₀ i'.succ 0 / M₀ 0 0) * M₀ 0 j'.succ) + (A' i' j' - B' i' j') := by
                    rw [hB_succ, hA'_eq]; dsimp only [s]; ring
                  have hpp0 : |M₀ i'.succ 0 / M₀ 0 0| ≤ 1 := by
                    rw [abs_div, div_le_one (abs_pos.mpr hM00)]
                    exact hPP.2.2.1 0 i'.succ (Fin.zero_le _)
                  have hstep0 := float_backward_step0_err (M₀ i'.succ j'.succ) (M₀ 0 j'.succ)
                    (M₀ i'.succ 0) (M₀ 0 0) hu (hPP.1.2.2.1 k₀' i'.succ j'.succ)
                    (hPP.1.2.1 k₀' i'.succ j'.succ) (hPP.1.2.2.2 k₀' i'.succ) hpp0
                    (hPP.2.2.2 k₀' i'.succ j'.succ (Fin.succ_pos i') (Fin.succ_pos j')).1
                  let z : Fin m := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i'.isLt⟩
                  have htail := (ih z i' j' (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
                    (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).2
                  have htail' : |A' i' j' - B' i' j'| ≤ u * ∑ ℓ' ∈ Finset.Ico z (min i' j'),
                      (|floatGeIter e A ℓ'.succ.val i'.succ j'.succ| +
                        |floatGeIter e A ℓ'.succ.val ℓ'.succ j'.succ| * (3 + u)) := by
                    rw [Matrix.geIter_zero, show floatGeIter e' A' 0 i' j' = A' i' j' by
                      simp [e', trailingFloatRoundoff]] at htail
                    exact le_trans htail (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ' _ ↦
                      by rw [floatGeIter_shiftOne, floatGeIter_shiftOne]; exact le_rfl) hu)
                  have hmin : min i'.succ j'.succ = (min i' j').succ := by
                    rcases le_total i' j' with h | h <;> simp [h]
                  have hsum_eq : (∑ ℓ ∈ Finset.Ico (0 : Fin (m + 1)) (min i'.succ j'.succ),
                        (|floatGeIter e A ℓ.val i'.succ j'.succ| +
                          |floatGeIter e A ℓ.val ℓ j'.succ| * (3 + u))) =
                      (|M₀ i'.succ j'.succ| + |M₀ 0 j'.succ| * (3 + u)) +
                        ∑ ℓ' ∈ Finset.Ico z (min i' j'),
                          (|floatGeIter e A ℓ'.succ.val i'.succ j'.succ| +
                            |floatGeIter e A ℓ'.succ.val ℓ'.succ j'.succ| * (3 + u)) := by
                    rw [hmin, finset_Ico_zero_succ, Finset.sum_insert (by simp),
                      Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]; rfl
                  change |M₀ i'.succ j'.succ -
                    Matrix.geIter (floatBackwardMatrix e A) 0 i'.succ j'.succ| ≤ _
                  rw [hsplit, hsum_eq, mul_add u]
                  exact le_trans (abs_add_le _ _) (add_le_add hstep0 htail')
      | succ k' => cases i using Fin.cases with
          | zero => exact absurd hik (by simp)
          | succ i' => cases j using Fin.cases with
              | zero => exact absurd hjk (by simp)
              | succ j' =>
                  have hB_sub : Matrix.geIter (floatBackwardMatrix e A)
                      k'.succ.val i'.succ j'.succ = Matrix.geIter B' k'.val i' j' := by
                    change ((Matrix.geIter (floatBackwardMatrix e A) (k'.val + 1)).submatrix
                      Fin.succ Fin.succ) i' j' = _; rw [hB_def, Matrix.geIter_geLift_succ_submatrix]
                  have hA_sub : floatGeIter e A k'.succ.val i'.succ j'.succ =
                      floatGeIter e' A' k'.val i' j' := (floatGeIter_shiftOne e A k'.val i' j').symm
                  obtain ⟨ih_eq, ih_err⟩ :=
                    ih k' i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)
                  refine ⟨fun h ↦ ?_, ?_⟩
                  · rw [hB_sub, hA_sub]; rcases h with h | h
                    · exact ih_eq (Or.inl (Fin.succ_injective _ h))
                    · exact ih_eq (Or.inr (Fin.succ_injective _ h))
                  · have hmin : min i'.succ j'.succ = (min i' j').succ := by
                      rcases le_total i' j' with h | h <;> simp [h]
                    have hsum_eq : (∑ ℓ ∈ Finset.Ico k'.succ (min i'.succ j'.succ),
                          (|floatGeIter e A ℓ.val i'.succ j'.succ| +
                            |floatGeIter e A ℓ.val ℓ j'.succ| * (3 + u))) =
                        ∑ ℓ' ∈ Finset.Ico k' (min i' j'),
                          (|floatGeIter e' A' ℓ'.val i' j'| +
                            |floatGeIter e' A' ℓ'.val ℓ' j'| * (3 + u)) := by
                      rw [hmin, finset_Ico_succ_succ,
                        Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
                      refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
                      rw [floatGeIter_shiftOne, floatGeIter_shiftOne]; rfl
                    rw [hB_sub, hA_sub, hsum_eq]; exact ih_err

private lemma float_backward_stability_isFloatPP {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {A : Matrix (Fin n) (Fin n) ℝ} {e : FloatRoundoff n} (hPP : IsFloatPP u e A) :
    ∃ B ∈ Matrix.partialPivotedSet n (Set.univ : Set ℝ),
      ∀ k i j : Fin n, k ≤ i → k ≤ j →
        (i = k ∨ j = k → Matrix.geIter B k.val i j = floatGeIter e A k.val i j) ∧
        |floatGeIter e A k.val i j - Matrix.geIter B k.val i j| ≤
          u * ∑ ℓ ∈ Finset.Ico k (min i j),
            (|floatGeIter e A ℓ.val i j| + |floatGeIter e A ℓ.val ℓ j| * (3 + u)) := by
  obtain ⟨hpivB, hB⟩ := float_backward_stability_aux hu hPP
  refine ⟨floatBackwardMatrix e A, ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpivB).ne_zero,
    fun _ _ ↦ Set.mem_univ _, fun k i hik ↦ ?_⟩, hB⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, (hB k i k hik le_rfl).1 (Or.inr rfl),
    (hB k k k le_rfl le_rfl).1 (Or.inl rfl)]; exact hPP.2.2.1 k i hik

/-- Floating-point backward stability: every
`(A, e) ∈ floatPartialPivotedSet n u Set.univ` matches the pivot rows/columns of an exact
`B ∈ Matrix.partialPivotedSet n Set.univ` with cumulative perturbation bound. -/
theorem float_backward_stability {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {A : Matrix (Fin n) (Fin n) ℝ} {e : FloatRoundoff n}
    (hAe : (A, e) ∈ floatPartialPivotedSet n u (Set.univ : Set ℝ)) :
    ∃ B ∈ Matrix.partialPivotedSet n (Set.univ : Set ℝ),
      ∀ k i j : Fin n, k ≤ i → k ≤ j →
        (i = k ∨ j = k → Matrix.geIter B k.val i j = floatGeIter e A k.val i j) ∧
        |floatGeIter e A k.val i j - Matrix.geIter B k.val i j| ≤
          u * ∑ ℓ ∈ Finset.Ico k (min i j),
            (|floatGeIter e A ℓ.val i j| + |floatGeIter e A ℓ.val ℓ j| * (3 + u)) :=
  float_backward_stability_isFloatPP hu (isFloatPP_of_mem hAe)
end TrailingAndBackwardStability

/-! ### Section 6: Complete-Pivoting Floating-Point Growth Bounds (`thm:float`,
`thm:informal_float`) -/
section CompletePivotingGrowth

private lemma growthFactorSup_cp_one :
    Matrix.growthFactorSup (Matrix.completePivotedSet 1 (Set.univ : Set ℝ)) = 1 :=
  le_antisymm (by simpa using Matrix.growthFactorSup_completePivotedSet_le (K := ℝ) 1 Set.univ)
    (Matrix.one_le_growthFactorSup_completePivotedSet (K := ℝ) zero_lt_one)

private lemma sum_cp_prod_ge_one {n : ℕ} (hn2 : 2 ≤ n) :
    1 ≤ ∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1),
      Matrix.growthFactorSup (Matrix.completePivotedSet ℓ (Set.univ : Set ℝ)) *
      Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ)) := by
  let g := fun r ↦ Matrix.growthFactorSup (Matrix.completePivotedSet r (Set.univ : Set ℝ))
  have h1 : (1 : ℝ) ≤ ∑ ℓ ∈ Finset.Ico 1 (n - 1 + 1), g ℓ * g 1 := by
    simpa [g, growthFactorSup_cp_one] using Finset.single_le_sum (f := fun ℓ ↦ g ℓ * g 1)
      (fun _ _ ↦ mul_nonneg (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _))
      (show (1 : ℕ) ∈ Finset.Ico 1 (n - 1 + 1) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  exact le_trans h1 (Finset.single_le_sum (f := fun m ↦ ∑ ℓ ∈ Finset.Ico 1 (n - m + 1), g ℓ * g m)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _))
    (show (1 : ℕ) ∈ Finset.Ico 1 n from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))

private def floatCPAux (n : ℕ) (u : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n) :=
  {p | p.2.IsBounded u ∧ (∀ k : Fin n, floatGeIter p.2 p.1 k.val k k ≠ 0) ∧
    (∀ k i j : Fin n, k ≤ i → k ≤ j →
      |floatGeIter p.2 p.1 k.val i j| ≤ |floatGeIter p.2 p.1 k.val k k|) ∧
    (∀ (k : Fin (n - 1)) (i j : Fin n), k.val < i.val → k.val < j.val →
      let k₀ := Fin.castLE (Nat.sub_le n 1) k
      let s := (floatGeIter p.2 p.1 k.val i k₀ / floatGeIter p.2 p.1 k.val k₀ k₀) *
        (1 + p.2.divErr k i)
      |s| ≤ 1 ∧ |s * (1 + p.2.mulErr k i j)| ≤ 1)}

private lemma floatCPAux_isFloatPP {n : ℕ} {u : ℝ}
    {p : Matrix (Fin n) (Fin n) ℝ × FloatRoundoff n} (hp : p ∈ floatCPAux n u) :
    IsFloatPP u p.2 p.1 := ⟨hp.1, hp.2.1, fun k i hik ↦ hp.2.2.1 k i k hik le_rfl, hp.2.2.2⟩
private lemma floatCompletePivotedSet_subset_floatCPAux (n : ℕ) (u : ℝ) (S : Set ℝ) :
    floatCompletePivotedSet n u S ⊆ floatCPAux n u :=
  fun _ ⟨_, _, hb, hpiv, hcp, hm⟩ ↦ ⟨hb, hpiv, hcp, hm⟩
private lemma bddAbove_floatCPAux {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    BddAbove ((fun p ↦ floatGrowthFactor p.2 p.1) '' floatCPAux n u) :=
  ⟨(1 + (1 + u) ^ 2) ^ (n - 1), fun _ ⟨_, hp, heq⟩ ↦
    heq ▸ floatGrowthFactor_le_of_isFloatPP hu (floatCPAux_isFloatPP hp)⟩

private lemma floatGrowthFactorSup_floatCPAux_one {u : ℝ} (hu : 0 ≤ u) :
    floatGrowthFactorSup (floatCPAux 1 u) = 1 := by
  refine le_antisymm (floatGrowthFactorSup_le zero_le_one fun p hp ↦ ?_) ?_
  · have hnum : (⨆ (k : Fin 1) (i : Fin 1) (j : Fin 1), |floatGeIter p.2 p.1 k.val i j|) =
        |floatGeIter p.2 p.1 0 0 0| := le_antisymm (ciSup_le fun k ↦ ciSup_le fun i ↦
      ciSup_le fun j ↦ by fin_cases k; fin_cases i; fin_cases j; exact le_rfl)
      (le_ciSup_of_le_finite 0 <| le_ciSup_of_le_finite 0 <| le_ciSup_of_le_finite 0 le_rfl)
    have hden : (⨆ (i : Fin 1) (j : Fin 1), |floatGeIter p.2 p.1 0 i j|) =
        |floatGeIter p.2 p.1 0 0 0| := le_antisymm (ciSup_le fun i ↦ ciSup_le fun j ↦ by
        fin_cases i; fin_cases j; exact le_rfl)
      (le_ciSup_of_le_finite 0 <| le_ciSup_of_le_finite 0 le_rfl)
    rw [floatGrowthFactor_def, hnum, hden, div_self (abs_pos.mpr (by simpa using hp.2.1 0)).ne']
  · have hle := le_floatGrowthFactorSup (bddAbove_floatCPAux hu)
      (floatCompletePivotedSet_subset_floatCPAux 1 u Set.univ
        (zero_mem_floatCompletePivotedSet_of_mem hu
          (Matrix.one_mem_completePivotedSet (Set.mem_univ _) (Set.mem_univ _))))
    rwa [floatGrowthFactor_zero_roundoff, Matrix.growthFactor_one zero_lt_one] at hle

private lemma floatGeMaxNorm_eq_abs_zero_zero {n : ℕ} (hn : 0 < n) {u : ℝ}
    {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ} (hcp : (A, e) ∈ floatCPAux n u) :
    floatGeMaxNorm e A = |floatGeIter e A 0 ⟨0, hn⟩ ⟨0, hn⟩| :=
  le_antisymm ((floatGeMaxNorm_le_iff (abs_nonneg _)).mpr fun i j ↦
    hcp.2.2.1 ⟨0, hn⟩ i j (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
    (abs_floatGeIter_zero_le_floatGeMaxNorm e A ⟨0, hn⟩ ⟨0, hn⟩)

private lemma floatGrowthFactor_eq_sup_pivots_div {n : ℕ} (hn : 0 < n) {u : ℝ}
    {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ} (hcp : (A, e) ∈ floatCPAux n u) :
    floatGrowthFactor e A =
      (⨆ k : Fin n, |floatGeIter e A k.val k k|) / |floatGeIter e A 0 ⟨0, hn⟩ ⟨0, hn⟩| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnn : 0 ≤ ⨆ k : Fin n, |floatGeIter e A k.val k k| :=
    ciSup_nonneg_of_finite fun _ ↦ abs_nonneg _
  have hsup : floatGeTraceMaxNorm e A = ⨆ k : Fin n, |floatGeIter e A k.val k k| := by
    rw [floatGeTraceMaxNorm_eq_sup_ge]
    exact le_antisymm (ciSup_le fun k ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun hik ↦
        Real.iSup_le (fun j ↦ Real.iSup_le (fun hjk ↦ le_trans (hcp.2.2.1 k i j hik hjk)
          (le_ciSup_of_le_finite k le_rfl)) hnn) hnn) hnn) hnn)
      (ciSup_le fun k ↦ le_ciSup_of_le_finite k <| le_ciSup_of_le_finite k <|
        le_ciSup_of_le_finite le_rfl <| le_ciSup_of_le_finite k <|
          le_ciSup_of_le_finite le_rfl le_rfl)
  rw [floatGrowthFactor_eq_div, hsup, floatGeMaxNorm_eq_abs_zero_zero hn hcp]

private lemma trailing_mem_floatCPAux {n : ℕ} {u : ℝ} (hu : 0 ≤ u) {e : FloatRoundoff n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hcp : (A, e) ∈ floatCPAux n u) (r m : ℕ) (hrm : m + r ≤ n) :
    (trailingMatrix e A r m hrm, trailingFloatRoundoff e r m hrm) ∈ floatCPAux m u := by
  have hiter := floatGeIter_trailing_submatrix e A r m hrm
  have h3 : ∀ t i j : Fin m, t ≤ i → t ≤ j →
      |floatGeIter (trailingFloatRoundoff e r m hrm) (trailingMatrix e A r m hrm) t.val i j| ≤
        |floatGeIter (trailingFloatRoundoff e r m hrm) (trailingMatrix e A r m hrm)
          t.val t t| := by
    intro t i j hti htj
    rw [hiter, hiter]
    exact hcp.2.2.1 ⟨t.val + r, by omega⟩ ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
      (Fin.le_iff_val_le_val.mpr (Nat.add_le_add_right hti r))
      (Fin.le_iff_val_le_val.mpr (Nat.add_le_add_right htj r))
  refine ⟨⟨fun _ _ ↦ by simp [trailingFloatRoundoff, hu], fun _ _ _ ↦ hcp.1.2.1 _ _ _,
      fun _ _ _ ↦ hcp.1.2.2.1 _ _ _, fun _ _ ↦ hcp.1.2.2.2 _ _⟩,
    fun t ↦ by rw [hiter]; exact hcp.2.1 ⟨t.val + r, by omega⟩, h3, fun t i j hti htj ↦ ?_⟩
  let t' : Fin (n - 1) := ⟨t.val + r, by have := t.isLt; omega⟩
  have hcast : (⟨(Fin.castLE (Nat.sub_le m 1) t).val + r, by omega⟩ : Fin n) =
      Fin.castLE (Nat.sub_le n 1) t' := rfl
  have hs := hcp.2.2.2 t' ⟨i.val + r, by omega⟩ ⟨j.val + r, by omega⟩
    (Nat.add_lt_add_right hti r) (Nat.add_lt_add_right htj r)
  dsimp only at hs ⊢; rw [hiter, hiter, hcast]; simpa only [trailingFloatRoundoff] using hs

private lemma pivot_ratio_le_of_mem_floatCPAux {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hm : 0 < m)
    {e' : FloatRoundoff m} {A' : Matrix (Fin m) (Fin m) ℝ}
    (hM_mem : (A', e') ∈ floatCPAux m u) (tlast : Fin m) :
    |floatGeIter e' A' tlast.val tlast tlast| ≤
      floatGrowthFactorSup (floatCPAux m u) * |floatGeIter e' A' 0 ⟨0, hm⟩ ⟨0, hm⟩| := by
  have hgf := le_floatGrowthFactorSup (n := m) (p := (A', e')) (bddAbove_floatCPAux hu) hM_mem
  dsimp only at hgf
  rw [floatGrowthFactor_eq_div, floatGeMaxNorm_eq_abs_zero_zero hm hM_mem] at hgf
  exact le_trans (abs_floatGeIter_le_floatGeTraceMaxNorm e' A' tlast tlast tlast)
    ((div_le_iff₀ (abs_pos.mpr (hM_mem.2.1 ⟨0, hm⟩))).mp hgf)

private lemma pivot_ratio_le_floatCPAux {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {e : FloatRoundoff n} {A : Matrix (Fin n) (Fin n) ℝ} (hcp : (A, e) ∈ floatCPAux n u)
    {r s : Fin n} (hrs : r ≤ s) :
    |floatGeIter e A s.val s s| ≤
      floatGrowthFactorSup (floatCPAux (s.val - r.val + 1) u) * |floatGeIter e A r.val r r| := by
  have hrm : s.val - r.val + 1 + r.val ≤ n := by have := s.isLt; omega
  have hiter := floatGeIter_trailing_submatrix e A r.val (s.val - r.val + 1) hrm
  have h_eq : ∀ {t : ℕ} {x y : Fin n}, t = y.val → x = y →
      |floatGeIter e A t x x| = |floatGeIter e A y.val y y| := by rintro _ _ y rfl rfl; rfl
  let tlast : Fin (s.val - r.val + 1) := ⟨s.val - r.val, by omega⟩
  have hpr := pivot_ratio_le_of_mem_floatCPAux hu (Nat.succ_pos _)
    (trailing_mem_floatCPAux hu hcp r.val (s.val - r.val + 1) hrm) tlast
  have h00 : |floatGeIter (trailingFloatRoundoff e r.val (s.val - r.val + 1) hrm)
      (trailingMatrix e A r.val (s.val - r.val + 1) hrm)
      0 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩| = |floatGeIter e A r.val r r| := by
    rw [hiter]; exact h_eq (Nat.zero_add r.val) (Fin.ext (Nat.zero_add r.val))
  have hlast : |floatGeIter (trailingFloatRoundoff e r.val (s.val - r.val + 1) hrm)
      (trailingMatrix e A r.val (s.val - r.val + 1) hrm) tlast.val tlast tlast| =
      |floatGeIter e A s.val s s| := by
    rw [hiter]; exact h_eq (Nat.sub_add_cancel hrs) (Fin.ext (Nat.sub_add_cancel hrs))
  rwa [h00, hlast] at hpr

private lemma exists_floatGeTraceMaxNorm_eq {n : ℕ} (hn : 0 < n) (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ k₀ i₀ j₀ : Fin n, k₀ ≤ i₀ ∧ k₀ ≤ j₀ ∧
      floatGeTraceMaxNorm e A = |floatGeIter e A k₀.val i₀ j₀| := by
  classical
  let F := fun k : Fin n ↦ Finset.univ.filter (fun x ↦ k ≤ x)
  have hF : ∀ k : Fin n, (F k).Nonempty :=
    fun k ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let g (k i : Fin n) : ℝ := (F k).sup' (hF k) fun j ↦ |floatGeIter e A k.val i j|
  let f (k : Fin n) : ℝ := (F k).sup' (hF k) fun i ↦ g k i
  have hR_le : ∀ k i j : Fin n, k ≤ i → k ≤ j →
      |floatGeIter e A k.val i j| ≤ Finset.univ.sup' hne f := fun k i j hik hjk ↦
    le_trans (Finset.le_sup' (fun j ↦ |floatGeIter e A k.val i j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩))
      (le_trans (Finset.le_sup' (g k) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩))
        (Finset.le_sup' f (Finset.mem_univ k)))
  have heq : floatGeTraceMaxNorm e A = Finset.univ.sup' hne f := le_antisymm
    (by have hR_nn := le_trans (abs_nonneg _) (hR_le ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ le_rfl le_rfl)
        rw [floatGeTraceMaxNorm_eq_sup_ge]
        exact (ciSup_le_iff_of_nonneg hR_nn).mpr fun k ↦ (ciSup_le_iff_of_nonneg hR_nn).mpr fun i ↦
          (ciSup_le_iff_of_nonneg hR_nn).mpr fun hik ↦ (ciSup_le_iff_of_nonneg hR_nn).mpr fun j ↦
            (ciSup_le_iff_of_nonneg hR_nn).mpr fun hjk ↦ hR_le k i j hik hjk)
    (Finset.sup'_le _ _ fun k _ ↦ Finset.sup'_le _ _ fun i _ ↦ Finset.sup'_le _ _ fun j _ ↦
      abs_floatGeIter_le_floatGeTraceMaxNorm e A k i j)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne f
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_mem_eq_sup' (hF k₀) (fun i ↦ g k₀ i)
  obtain ⟨j₀, hj₀_mem, hj₀⟩ := Finset.exists_mem_eq_sup' (hF k₀)
    (fun j ↦ |floatGeIter e A k₀.val i₀ j|)
  change f k₀ = g k₀ i₀ at hi₀; change g k₀ i₀ = |floatGeIter e A k₀.val i₀ j₀| at hj₀
  exact ⟨k₀, i₀, j₀, (Finset.mem_filter.mp hi₀_mem).2, (Finset.mem_filter.mp hj₀_mem).2,
    by rw [heq, hk₀, hi₀, hj₀]⟩

private def mapFloatRoundoff {m n : ℕ} (hm : m ≤ n) (f g : Fin m → Fin n)
    (e : FloatRoundoff n) : FloatRoundoff m where
  initErr := fun i j ↦ e.initErr (f i) (g j)
  mulErr := fun k i j ↦ e.mulErr (Fin.castLE (Nat.sub_le_sub_right hm 1) k) (f i) (g j)
  addErr := fun k i j ↦ e.addErr (Fin.castLE (Nat.sub_le_sub_right hm 1) k) (f i) (g j)
  divErr := fun k i ↦ e.divErr (Fin.castLE (Nat.sub_le_sub_right hm 1) k) (f i)

private lemma floatGeIter_submatrix_of_fix {m n : ℕ} (hm : m ≤ n) (k₀ : Fin n)
    (hkm : m = k₀.val + 1) {f g : Fin m → Fin n}
    (hf_fix : ∀ x : Fin m, x.val < k₀.val → f x = Fin.castLE hm x)
    (hg_fix : ∀ x : Fin m, x.val < k₀.val → g x = Fin.castLE hm x)
    (hf_lt : ∀ r : ℕ, r < k₀.val → ∀ i : Fin m, r < (f i).val ↔ r < i.val)
    (hg_lt : ∀ r : ℕ, r < k₀.val → ∀ j : Fin m, r < (g j).val ↔ r < j.val) :
    ∀ r : ℕ, r ≤ k₀.val → ∀ (e : FloatRoundoff n) (A : Matrix (Fin n) (Fin n) ℝ),
      floatGeIter (mapFloatRoundoff hm f g e) (A.submatrix f g) r =
        (floatGeIter e A r).submatrix f g
  | 0, _, _, _ => by ext i j; simp [mapFloatRoundoff]
  | r + 1, hr, e, A => by
      have hrk : r < k₀.val := Nat.lt_of_succ_le hr; have hrm : r < m - 1 := by omega
      have hrn : r < n - 1 := by have := k₀.isLt; omega
      let r_m : Fin (m - 1) := ⟨r, hrm⟩; let rm₀ := Fin.castLE (Nat.sub_le m 1) r_m
      rw [floatGeIter_succ, floatGeIter_succ,
        floatGeIter_submatrix_of_fix hm k₀ hkm hf_fix hg_fix hf_lt hg_lt r hrk.le e A]
      ext i j; simp only [Matrix.submatrix_apply, floatGeStep_apply, hrm, hrn, ↓reduceDIte,
        hf_lt r hrk i, hg_lt r hrk j]
      split_ifs with h
      · change (floatGeIter e A r (f i) (g j) -
            (floatGeIter e A r (f i) (g rm₀) / floatGeIter e A r (f rm₀) (g rm₀)) *
              (1 + (mapFloatRoundoff hm f g e).divErr r_m i) * floatGeIter e A r (f rm₀) (g j) *
              (1 + (mapFloatRoundoff hm f g e).mulErr r_m i j)) *
            (1 + (mapFloatRoundoff hm f g e).addErr r_m i j) = _
        rw [hf_fix rm₀ hrk, hg_fix rm₀ hrk]; rfl
      · rfl

private lemma perm_castLE_mem_floatCPAux {n : ℕ} {u : ℝ} (e : FloatRoundoff n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hcp : (A, e) ∈ floatCPAux n u)
    {k₀ i₀ j₀ : Fin n} (hki : k₀ ≤ i₀) (hkj : k₀ ≤ j₀)
    (hlast_nz : floatGeIter e A k₀.val i₀ j₀ ≠ 0) :
    let m := k₀.val + 1; let hm : m ≤ n := k₀.isLt
    let f : Fin m → Fin n := fun x ↦ Equiv.swap k₀ i₀ (Fin.castLE hm x)
    let g : Fin m → Fin n := fun x ↦ Equiv.swap k₀ j₀ (Fin.castLE hm x)
    let A' := A.submatrix f g; let e' := mapFloatRoundoff hm f g e
    (A', e') ∈ floatCPAux m u ∧ (∀ r ≤ k₀.val, ∀ i j : Fin m,
        floatGeIter e' A' r i j = floatGeIter e A r (f i) (g j)) ∧
      floatGeIter e' A' (m - 1) ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
          ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ = floatGeIter e A k₀.val i₀ j₀ := by
  intro m hm f g A' e'
  have hσ : ∀ x, x < k₀ → Equiv.swap k₀ i₀ x = x :=
    fun _ hx ↦ Equiv.swap_apply_of_ne_of_ne hx.ne (lt_of_lt_of_le hx hki).ne
  have hτ : ∀ x, x < k₀ → Equiv.swap k₀ j₀ x = x :=
    fun _ hx ↦ Equiv.swap_apply_of_ne_of_ne hx.ne (lt_of_lt_of_le hx hkj).ne
  have hf_fix : ∀ x : Fin m, x.val < k₀.val → f x = Fin.castLE hm x :=
    fun x hx ↦ hσ _ (Fin.lt_def.mpr hx)
  have hg_fix : ∀ x : Fin m, x.val < k₀.val → g x = Fin.castLE hm x :=
    fun x hx ↦ hτ _ (Fin.lt_def.mpr hx)
  have hf_lt : ∀ r < k₀.val, ∀ i : Fin m, r < (f i).val ↔ r < i.val := fun r hr i ↦
    ⟨fun h ↦ by_contra fun hi ↦ by
        rw [hf_fix i (lt_of_le_of_lt (not_lt.mp hi) hr)] at h; exact hi h,
      fun h ↦ by_contra fun hfi ↦ by
        dsimp only [f] at hfi; rw [(Equiv.swap k₀ i₀).injective
          (hσ _ (Fin.lt_def.mpr (lt_of_le_of_lt (not_lt.mp hfi) hr)))] at hfi; exact hfi h⟩
  have hg_lt : ∀ r < k₀.val, ∀ j : Fin m, r < (g j).val ↔ r < j.val := fun r hr j ↦
    ⟨fun h ↦ by_contra fun hj ↦ by
        rw [hg_fix j (lt_of_le_of_lt (not_lt.mp hj) hr)] at h; exact hj h,
      fun h ↦ by_contra fun hgj ↦ by
        dsimp only [g] at hgj; rw [(Equiv.swap k₀ j₀).injective
          (hτ _ (Fin.lt_def.mpr (lt_of_le_of_lt (not_lt.mp hgj) hr)))] at hgj; exact hgj h⟩
  have hiter : ∀ r ≤ k₀.val, floatGeIter e' A' r = (floatGeIter e A r).submatrix f g :=
    fun r hr ↦ floatGeIter_submatrix_of_fix hm k₀ rfl hf_fix hg_fix hf_lt hg_lt r hr e A
  have hlast : floatGeIter e' A' (m - 1) ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
      ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ = floatGeIter e A k₀.val i₀ j₀ := by
    have hm1 : m - 1 = k₀.val := by simp [m]
    rw [hiter (m - 1) hm1.le]; simp only [Matrix.submatrix_apply, hm1]
    simp [f, g, show Fin.castLE hm ⟨k₀.val, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ = k₀ by
      ext; simp [m]]
  have hpiv : ∀ k : Fin m, floatGeIter e' A' k.val k k ≠ 0 := fun k ↦ by
    by_cases hk : k.val < k₀.val
    · rw [hiter k.val hk.le]; simp only [Matrix.submatrix_apply, hf_fix k hk, hg_fix k hk]
      exact hcp.2.1 (Fin.castLE hm k)
    · have hk_eq : k = ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ := by
        ext; have := k.isLt; simp only [m] at hk ⊢; omega
      subst hk_eq; simp only [m, add_tsub_cancel_right] at hlast ⊢; rw [hlast]; exact hlast_nz
  refine ⟨⟨⟨fun _ _ ↦ hcp.1.1 _ _, fun _ _ _ ↦ hcp.1.2.1 _ _ _,
        fun _ _ _ ↦ hcp.1.2.2.1 _ _ _, fun _ _ ↦ hcp.1.2.2.2 _ _⟩,
      hpiv, fun k i j hik hjk ↦ ?_, fun k i j hik hjk ↦ ?_⟩,
    fun r hr i j ↦ by rw [hiter r hr]; rfl, hlast⟩
  · by_cases hk : k.val < k₀.val
    · rw [hiter k.val hk.le]; simp only [Matrix.submatrix_apply, hf_fix k hk, hg_fix k hk]
      have hle_fg : ∀ (hπ : Fin m → Fin n),
          (∀ r < k₀.val, ∀ x : Fin m, r < (hπ x).val ↔ r < x.val) →
          ∀ x : Fin m, k ≤ x → ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ ≤ hπ x := fun hπ hlt x hx ↦
        Fin.le_iff_val_le_val.mpr (by
          rcases Nat.eq_zero_or_pos k.val with hk0 | _
          · simp [hk0]
          · have h1 := (hlt (k.val - 1) (by omega) x).mpr (by have : k.val ≤ x.val := hx; omega)
            change k.val ≤ _; omega)
      exact hcp.2.2.1 ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ _ _
        (hle_fg f hf_lt i hik) (hle_fg g hg_lt j hjk)
    · have hk_eq : k = ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ := by
        ext; have := k.isLt; simp only [m] at hk ⊢; omega
      have hi_eq : i = k := le_antisymm (Fin.le_iff_val_le_val.mpr (by
        have := i.isLt; simp only [hk_eq, m]; omega)) hik
      have hj_eq : j = k := le_antisymm (Fin.le_iff_val_le_val.mpr (by
        have := j.isLt; simp only [hk_eq, m]; omega)) hjk
      subst hi_eq; subst hj_eq; exact le_rfl
  · have hk_lt : k.val < k₀.val := by have := k.isLt; simp only [m] at this; omega
    let kn := Fin.castLE (Nat.sub_le_sub_right hm 1) k
    have hs := hcp.2.2.2 kn (f i) (g j) ((hf_lt k.val hk_lt i).mpr hik)
      ((hg_lt k.val hk_lt j).mpr hjk)
    dsimp only; rw [hiter k.val hk_lt.le]
    simpa [e', mapFloatRoundoff, Matrix.submatrix_apply, kn,
      hf_fix (Fin.castLE (Nat.sub_le m 1) k) hk_lt,
      hg_fix (Fin.castLE (Nat.sub_le m 1) k) hk_lt] using hs

private lemma floatBackward_mem_thresholdCP {k' : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {e' : FloatRoundoff k'} {A' : Matrix (Fin k') (Fin k') ℝ} (hA' : (A', e') ∈ floatCPAux k' u)
    {B : Matrix (Fin k') (Fin k') ℝ} (hB_pp : B ∈ Matrix.partialPivotedSet k' (Set.univ : Set ℝ))
    (hB_eq : ∀ k i j : Fin k', k ≤ i → k ≤ j →
      (i = k ∨ j = k → Matrix.geIter B k.val i j = floatGeIter e' A' k.val i j) ∧
      |floatGeIter e' A' k.val i j - Matrix.geIter B k.val i j| ≤ u * ∑ ℓ ∈ Finset.Ico k (min i j),
        (|floatGeIter e' A' ℓ.val i j| + |floatGeIter e' A' ℓ.val ℓ j| * (3 + u))) :
    let G := fun r ↦ floatGrowthFactorSup (floatCPAux r u)
    let ε : Fin (k' - 1) → ℝ := fun r ↦ (4 + u) * u * ∑ p ∈ Finset.Ico 1 (k' - r.val), G p
    B ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set ℝ) ε := by
  intro G ε
  have hε_nn : ∀ r : Fin (k' - 1), 0 ≤ ε r :=
    fun r ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ floatGrowthFactorSup_nonneg _)
  refine ⟨hB_pp.1, fun _ _ ↦ Set.mem_univ _, fun r i j hir hjr hij ↦ ?_⟩
  let r₀ := Fin.castLE (Nat.sub_le k' 1) r
  have hr0_piv : Matrix.geIter B r.val r₀ r₀ = floatGeIter e' A' r.val r₀ r₀ :=
    (hB_eq r₀ r₀ r₀ le_rfl le_rfl).1 (Or.inl rfl)
  rcases eq_or_lt_of_le hir with rfl | _
  · have hrow := (hB_eq r₀ r₀ j le_rfl hjr).1 (Or.inl rfl)
    rw [Fin.val_castLE] at hrow
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hr0_piv, hrow]
    exact le_trans (hA'.2.2.1 r₀ r₀ j le_rfl hjr)
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith [hε_nn r]))
  · rcases eq_or_lt_of_le hjr with rfl | _
    · have hcol := (hB_eq r₀ i r₀ hir le_rfl).1 (Or.inr rfl)
      rw [Fin.val_castLE] at hcol
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hr0_piv, hcol]
      exact le_trans (hA'.2.2.1 r₀ i r₀ hir le_rfl)
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith [hε_nn r]))
    · have hdiff := (hB_eq r₀ i j hir hjr).2
      rw [Fin.val_castLE] at hdiff
      have hB_tri : |Matrix.geIter B r.val i j| ≤ |floatGeIter e' A' r.val i j| +
          u * ∑ ℓ ∈ Finset.Ico r₀ (min i j),
            (|floatGeIter e' A' ℓ.val i j| + |floatGeIter e' A' ℓ.val ℓ j| * (3 + u)) := by
        have h1 := abs_add_le (Matrix.geIter B r.val i j - floatGeIter e' A' r.val i j)
          (floatGeIter e' A' r.val i j); rw [sub_add_cancel, abs_sub_comm] at h1; linarith
      have hterm : ∀ ℓ ∈ Finset.Ico r₀ (min i j),
          |floatGeIter e' A' ℓ.val i j| + |floatGeIter e' A' ℓ.val ℓ j| * (3 + u) ≤
            (4 + u) * |floatGeIter e' A' r.val r₀ r₀| * G (ℓ.val - r₀.val + 1) := fun ℓ hℓ ↦ by
        obtain ⟨hrℓ, hℓm⟩ := Finset.mem_Ico.mp hℓ
        have h1 := hA'.2.2.1 ℓ i j (lt_of_lt_of_le hℓm (min_le_left i j)).le
          (lt_of_lt_of_le hℓm (min_le_right i j)).le
        have h2 := mul_le_mul_of_nonneg_right
          (hA'.2.2.1 ℓ ℓ j le_rfl (lt_of_lt_of_le hℓm (min_le_right i j)).le)
          (by linarith : 0 ≤ 3 + u)
        have h3 := pivot_ratio_le_floatCPAux hu hA' hrℓ
        calc _ ≤ (4 + u) * |floatGeIter e' A' ℓ.val ℓ ℓ| := by linarith
          _ ≤ (4 + u) * (G (ℓ.val - r₀.val + 1) * |floatGeIter e' A' r.val r₀ r₀|) :=
              mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = (4 + u) * |floatGeIter e' A' r.val r₀ r₀| * G (ℓ.val - r₀.val + 1) := by ring
      let φ : Fin k' → ℕ := fun ℓ ↦ ℓ.val - r₀.val + 1
      have hφ_inj : Set.InjOn φ (Finset.Ico r₀ (min i j)) := fun a ha b hb hab ↦ Fin.ext (by
        have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1
        dsimp only [φ] at hab; omega)
      have hsum2 : (∑ ℓ ∈ Finset.Ico r₀ (min i j), G (ℓ.val - r₀.val + 1)) ≤
          ∑ p ∈ Finset.Ico 1 (k' - r.val), G p := by
        rw [← Finset.sum_image (f := G) hφ_inj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ floatGrowthFactorSup_nonneg _
        intro p hp; rcases Finset.mem_image.mp hp with ⟨ℓ, hℓ, rfl⟩
        obtain ⟨hrℓ, hℓm⟩ := Finset.mem_Ico.mp hℓ
        have : ℓ.val < min i.val j.val := by rcases le_total i j with h | h <;> simpa [h] using hℓm
        have := i.isLt; have := j.isLt
        exact Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by simp [φ, r₀]; omega⟩
      have hsum_piv : u * (∑ ℓ ∈ Finset.Ico r₀ (min i j),
            (|floatGeIter e' A' ℓ.val i j| + |floatGeIter e' A' ℓ.val ℓ j| * (3 + u))) ≤
          ε r * |floatGeIter e' A' r.val r₀ r₀| := calc
        u * _ ≤ u * ∑ ℓ ∈ Finset.Ico r₀ (min i j),
            (4 + u) * |floatGeIter e' A' r.val r₀ r₀| * G (ℓ.val - r₀.val + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hu
        _ = u * ((4 + u) * |floatGeIter e' A' r.val r₀ r₀| *
            ∑ ℓ ∈ Finset.Ico r₀ (min i j), G (ℓ.val - r₀.val + 1)) := by
          rw [← Finset.mul_sum]
        _ ≤ u * ((4 + u) * |floatGeIter e' A' r.val r₀ r₀| *
            ∑ p ∈ Finset.Ico 1 (k' - r.val), G p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 (by positivity)) hu
        _ = ε r * |floatGeIter e' A' r.val r₀ r₀| := by dsimp only [ε]; ring
      have hA'ij : |floatGeIter e' A' r.val i j| ≤ |floatGeIter e' A' r.val r₀ r₀| :=
        hA'.2.2.1 r₀ i j hir hjr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hr0_piv]; linarith

private lemma cpStableBound_float_le {n k' : ℕ} (hn2 : 2 ≤ n) (hk'pos : 0 < k') (hk'n : k' ≤ n)
    {u C M0 : ℝ} (hu : 0 < u) (hC0 : 0 < C) (hC1 : C < 1) (hM0_nn : 0 ≤ M0)
    (hS_bound : 2 * (1 + C) * (4 + 5 * C) / C *
      (∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1),
        Matrix.growthFactorSup (Matrix.completePivotedSet ℓ (Set.univ : Set ℝ)) *
        Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ))) * u ≤ 1)
    {G : ℕ → ℝ} (hG1 : G 1 = 1) (hG_nn : ∀ r, 0 ≤ G r)
    (hG_ih : ∀ p, 1 ≤ p → p < k' → G p ≤ (1 + C) *
      Matrix.growthFactorSup (Matrix.completePivotedSet p (Set.univ : Set ℝ)))
    {B : Matrix (Fin k') (Fin k') ℝ}
    (hB_piv : ∀ m : Fin (k' - 1), ‖Matrix.geIter B m.val (Fin.castLE (Nat.sub_le k' 1) m)
        (Fin.castLE (Nat.sub_le k' 1) m)‖ ≤ G (m.val + 1) * M0) :
    cpStableBound B (fun r ↦ (4 + u) * u * ∑ p ∈ Finset.Ico 1 (k' - r.val), G p) 0
      ⟨0, hk'pos⟩ ⟨0, hk'pos⟩ ≤ C * M0 := by
  let g : ℕ → ℝ := fun r ↦ Matrix.growthFactorSup (Matrix.completePivotedSet r (Set.univ : Set ℝ))
  let S : ℝ := ∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1), g ℓ * g m
  have hS_ge1 : 1 ≤ S := sum_cp_prod_ge_one hn2
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hu_le : u ≤ C / (2 * (1 + C) * (4 + 5 * C) * S) := by
    rw [le_div_iff₀ (by positivity), show u * (2 * (1 + C) * (4 + 5 * C) * S) =
      2 * (1 + C) * (4 + 5 * C) / C * S * u * C by field_simp [hC0.ne']]
    simpa [S, g] using mul_le_mul_of_nonneg_right hS_bound hC0.le
  have hu_le_C8 : u ≤ C / (8 * (1 + C)) := le_trans hu_le (div_le_div_of_nonneg_left hC0.le
    (by positivity) (calc 8 * (1 + C) = 8 * (1 + C) * 1 := (mul_one _).symm
      _ ≤ 2 * (1 + C) * (4 + 5 * C) * S := mul_le_mul (by nlinarith) hS_ge1 zero_le_one
        (by positivity)))
  have hu_le_C : u ≤ C := le_trans hu_le_C8 (div_le_self hC0.le (by linarith))
  let γ : ℝ := (4 + u) * u
  let ε : Fin (k' - 1) → ℝ := fun r ↦ γ * ∑ p ∈ Finset.Ico 1 (k' - r.val), G p
  have hγ_nn : 0 ≤ γ := by positivity
  have hε_nn : ∀ r : Fin (k' - 1), 0 ≤ ε r :=
    fun r ↦ mul_nonneg hγ_nn (Finset.sum_nonneg fun _ _ ↦ hG_nn _)
  have hsum_le_S : ∀ r : Fin (k' - 1), (∑ p ∈ Finset.Ico 1 (k' - r.val), G p) ≤ (1 + C) * S := by
    intro r
    calc _ ≤ ∑ p ∈ Finset.Ico 1 (k' - r.val), (1 + C) * g p := Finset.sum_le_sum fun p hp ↦
        hG_ih p (Finset.mem_Ico.mp hp).1 (by have := (Finset.mem_Ico.mp hp).2; omega)
      _ = (1 + C) * ∑ p ∈ Finset.Ico 1 (k' - r.val), g p * g 1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
            rw [show g 1 = 1 from growthFactorSup_cp_one, mul_one]
      _ ≤ (1 + C) * S := mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (by omega)) fun _ _ _ ↦
              mul_nonneg (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _))
            (Finset.single_le_sum (f := fun m ↦ ∑ p ∈ Finset.Ico 1 (n - m + 1), g p * g m)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
                (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _))
              (show (1 : ℕ) ∈ Finset.Ico 1 n from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)))
            (by linarith)
  rw [cpStableBound_def]; refine Real.iSup_le (fun ℓ ↦ ?_) (mul_nonneg hC0.le hM0_nn)
  dsimp only; simp only [min_self, Nat.zero_le, ↓reduceIte, Pi.zero_apply, add_zero, sub_zero,
    true_and, ite_self, Finset.prod_const_one, div_one]
  have h4u : (4 + u) * (1 + C) ≤ 4 + 5 * C := by
    have h := mul_le_mul_of_nonneg_right hu_le_C8 (by linarith : 0 ≤ 1 + C)
    rw [div_mul_eq_mul_div, show C * (1 + C) / (8 * (1 + C)) = C / 8 by
      field_simp [(by linarith : 1 + C ≠ 0)]] at h; linarith
  have hε_le_K : ε ℓ ≤ C / (2 * (1 + C)) := calc
    ε ℓ ≤ γ * ((1 + C) * S) := mul_le_mul_of_nonneg_left (hsum_le_S ℓ) hγ_nn
    _ = u * ((4 + u) * (1 + C)) * S := by dsimp only [γ]; ring
    _ ≤ C / (2 * (1 + C) * (4 + 5 * C) * S) * ((4 + 5 * C) * S) := by
        rw [mul_assoc]; exact mul_le_mul hu_le (mul_le_mul_of_nonneg_right h4u hS_pos.le)
          (by positivity) (by positivity)
    _ = C / (2 * (1 + C)) := by
        field_simp [hS_pos.ne', (by linarith : 1 + C ≠ 0), (by linarith : 4 + 5 * C ≠ 0)]
  let K : ℝ := 2 + C / (2 * (1 + C))
  have hK_eq : K = (4 + 5 * C) / (2 * (1 + C)) := by
    dsimp only [K]; field_simp [(by linarith : 1 + C ≠ 0)]; ring
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let A_sum : ℝ := (∑ p ∈ Finset.Ico 1 (k' - ℓ.val), G p) * G (ℓ.val + 1)
  let B_sum : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin (k' - 1) ↦ m.val < ℓ.val),
    (∑ p ∈ Finset.Ico 1 (k' - m.val), G p) * G (m.val + 1)
  have hA_sum_nn : 0 ≤ A_sum := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hG_nn _) (hG_nn _)
  have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hG_nn _) (hG_nn _)
  have hlead : ((1 + ε ℓ) ^ 2 - 1) * ‖Matrix.geIter B ℓ.val (Fin.castLE (Nat.sub_le k' 1) ℓ)
        (Fin.castLE (Nat.sub_le k' 1) ℓ)‖ ≤ K * (ε ℓ * G (ℓ.val + 1)) * M0 := by
    rw [show (1 + ε ℓ) ^ 2 - 1 = (2 + ε ℓ) * ε ℓ by ring]
    calc (2 + ε ℓ) * ε ℓ * _ ≤ K * ε ℓ * (G (ℓ.val + 1) * M0) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hε_le_K]) (hε_nn ℓ))
            (hB_piv ℓ) (norm_nonneg _) (mul_nonneg hK_nn (hε_nn ℓ))
      _ = K * (ε ℓ * G (ℓ.val + 1)) * M0 := by ring
  have hsum : (∑ m : Fin (k' - 1), if m.val < ℓ.val then ε m * ‖Matrix.geIter B m.val
        (Fin.castLE (Nat.sub_le k' 1) m) (Fin.castLE (Nat.sub_le k' 1) m)‖ else 0) ≤
      γ * B_sum * M0 := calc
    _ ≤ ∑ m : Fin (k' - 1), if m.val < ℓ.val then ε m * (G (m.val + 1) * M0) else 0 :=
        Finset.sum_le_sum fun m _ ↦ by
          split_ifs <;> [exact mul_le_mul_of_nonneg_left (hB_piv m) (hε_nn m); exact le_rfl]
    _ = ∑ m ∈ Finset.univ.filter (fun m : Fin (k' - 1) ↦ m.val < ℓ.val),
          ε m * (G (m.val + 1) * M0) := by rw [← Finset.sum_filter]
    _ = γ * B_sum * M0 := by
        rw [show γ * B_sum * M0 = ∑ m ∈ Finset.univ.filter (fun m : Fin (k' - 1) ↦
              m.val < ℓ.val), γ * ((∑ p ∈ Finset.Ico 1 (k' - m.val), G p) * G (m.val + 1)) * M0
          by dsimp only [B_sum]; rw [Finset.mul_sum, Finset.sum_mul]]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [ε]; ring
  have hterm_le : ((1 + ε ℓ) ^ 2 - 1) * ‖Matrix.geIter B ℓ.val (Fin.castLE (Nat.sub_le k' 1) ℓ)
          (Fin.castLE (Nat.sub_le k' 1) ℓ)‖ +
        ∑ m : Fin (k' - 1), (if m.val < ℓ.val then ε m * ‖Matrix.geIter B m.val
          (Fin.castLE (Nat.sub_le k' 1) m) (Fin.castLE (Nat.sub_le k' 1) m)‖ else 0) ≤
      γ * (K * A_sum + B_sum) * M0 := by
    have hfac : K * (ε ℓ * G (ℓ.val + 1)) * M0 + γ * B_sum * M0 =
        γ * (K * A_sum + B_sum) * M0 := by dsimp only [A_sum, ε]; ring
    linarith
  have hAB_le : A_sum + B_sum ≤ (1 + C) ^ 2 * S := by
    let F_set := Finset.univ.filter (fun m : Fin (k' - 1) ↦ m.val ≤ ℓ.val)
    have hsplit : F_set = insert ℓ
        (Finset.univ.filter (fun m : Fin (k' - 1) ↦ m.val < ℓ.val)) := by
      ext m; simp only [F_set, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    have hG_sum : ∀ m ∈ F_set, (∑ p ∈ Finset.Ico 1 (k' - m.val), G p) * G (m.val + 1) ≤
        (1 + C) ^ 2 * ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p * g (m.val + 1) := by
      intro m _; have hGm := hG_ih (m.val + 1) (Nat.succ_pos _) (by have := m.isLt; omega)
      have hGp : (∑ p ∈ Finset.Ico 1 (k' - m.val), G p) ≤
          (1 + C) * ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p := calc
        _ ≤ ∑ p ∈ Finset.Ico 1 (k' - m.val), (1 + C) * g p := Finset.sum_le_sum fun p hp ↦
            hG_ih p (Finset.mem_Ico.mp hp).1 (by have := (Finset.mem_Ico.mp hp).2; omega)
        _ = (1 + C) * ∑ p ∈ Finset.Ico 1 (k' - m.val), g p := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + C) * ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (by omega))
              fun _ _ _ ↦ Matrix.growthFactorSup_nonneg _) (by linarith)
      calc _ ≤ ((1 + C) * ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p) *
              ((1 + C) * g (m.val + 1)) := mul_le_mul hGp hGm (hG_nn _)
                (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦
                  Matrix.growthFactorSup_nonneg _))
        _ = (1 + C) ^ 2 * ((∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p) * g (m.val + 1)) := by
            ring
        _ = (1 + C) ^ 2 * ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p * g (m.val + 1) := by
            rw [Finset.sum_mul]
    let ψ : Fin (k' - 1) → ℕ := fun m ↦ m.val + 1
    have hψ_inj : Set.InjOn ψ F_set := fun a _ b _ hab ↦ Fin.ext (by dsimp only [ψ] at hab; omega)
    calc A_sum + B_sum = ∑ m ∈ F_set, (∑ p ∈ Finset.Ico 1 (k' - m.val), G p) * G (m.val + 1) :=
          by rw [hsplit, Finset.sum_insert (by simp)]
      _ ≤ (1 + C) ^ 2 * ∑ m ∈ F_set,
            ∑ p ∈ Finset.Ico 1 (n - (m.val + 1) + 1), g p * g (m.val + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hG_sum
      _ ≤ (1 + C) ^ 2 * S := mul_le_mul_of_nonneg_left (by
          rw [← Finset.sum_image (f := fun m₁ ↦
            ∑ p ∈ Finset.Ico 1 (n - m₁ + 1), g p * g m₁) hψ_inj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Matrix.growthFactorSup_nonneg _)
              (Matrix.growthFactorSup_nonneg _)
          intro m₁ hm₁; rcases Finset.mem_image.mp hm₁ with ⟨m, _, rfl⟩
          dsimp only [ψ]; exact Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by have := m.isLt; omega⟩)
          (sq_nonneg _)
  have h4u_K : 4 * u * (K * (1 + C) ^ 2 * S) ≤ C := by
    rw [show K * (1 + C) ^ 2 * S = (1 + C) * (4 + 5 * C) * S / 2 by
      rw [hK_eq]; field_simp [(by linarith : 1 + C ≠ 0)]]
    calc 4 * u * ((1 + C) * (4 + 5 * C) * S / 2) =
          u * (2 * (1 + C) * (4 + 5 * C) * S) := by ring
      _ ≤ C / (2 * (1 + C) * (4 + 5 * C) * S) * (2 * (1 + C) * (4 + 5 * C) * S) :=
          mul_le_mul_of_nonneg_right hu_le (by positivity)
      _ = C := by field_simp [(by positivity : 2 * (1 + C) * (4 + 5 * C) * S ≠ 0)]
  have hsplit_main : (1 + u / 4) * (K * A_sum + B_sum) ≤ K * (1 + C) ^ 2 * S := by
    rcases Nat.eq_zero_or_pos ℓ.val with hℓ0 | hℓ_pos
    · have hB0 : B_sum = 0 := by
        dsimp only [B_sum]
        rw [Finset.filter_eq_empty_iff.mpr (fun m _ ↦ by omega), Finset.sum_empty]
      have hA_le : A_sum ≤ (1 + C) * S := by
        simpa [A_sum, show ℓ.val + 1 = 1 by omega, hG1] using hsum_le_S ℓ
      rw [hB0, add_zero]
      calc (1 + u / 4) * (K * A_sum) ≤ (1 + C) * (K * ((1 + C) * S)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hA_le hK_nn)
              (mul_nonneg hK_nn hA_sum_nn) (by linarith)
        _ = K * (1 + C) ^ 2 * S := by ring
    · let m₀ : Fin (k' - 1) := ⟨0, by omega⟩
      have hm₀0 : m₀.val = 0 := rfl
      have hB_ge1 : 1 ≤ B_sum := by
        have hinner : 1 ≤ ∑ p ∈ Finset.Ico 1 (k' - m₀.val), G p := by
          rw [hm₀0]
          simpa [hG1] using Finset.single_le_sum (f := G) (fun _ _ ↦ hG_nn _)
            (show (1 : ℕ) ∈ Finset.Ico 1 (k' - 0) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        have hprod1 : 1 ≤ (∑ p ∈ Finset.Ico 1 (k' - m₀.val), G p) * G (m₀.val + 1) := by
          rw [show G (m₀.val + 1) = 1 by change G (0 + 1) = 1; rw [Nat.zero_add, hG1], mul_one]
          exact hinner
        exact le_trans hprod1 (Finset.single_le_sum
          (f := fun m : Fin (k' - 1) ↦ (∑ p ∈ Finset.Ico 1 (k' - m.val), G p) * G (m.val + 1))
          (fun m _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hG_nn _) (hG_nn _))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hℓ_pos⟩))
      have hKB_le : K * A_sum + B_sum ≤ K * (1 + C) ^ 2 * S - (K - 1) * B_sum := by
        have := mul_le_mul_of_nonneg_left hAB_le hK_nn; linarith
      have hK2 : 2 < K := by dsimp only [K]; linarith [show 0 < C / (2 * (1 + C)) by positivity]
      have hu4_bd : (u / 4) * (K * A_sum + B_sum) ≤ C / 16 := by
        have hKAB : K * A_sum + B_sum ≤ K * (1 + C) ^ 2 * S := by
          have : 0 ≤ (K - 1) * B_sum := mul_nonneg (by linarith) hB_sum_nn; linarith
        have h1 := mul_le_mul_of_nonneg_left hKAB (by linarith : 0 ≤ u / 4)
        rw [show (u / 4) * (K * (1 + C) ^ 2 * S) = (4 * u * (K * (1 + C) ^ 2 * S)) / 16 by ring]
          at h1; linarith
      have hC16 : C / 16 ≤ (K - 1) * B_sum := by
        have h1 : 1 ≤ (K - 1) * B_sum := by nlinarith
        linarith
      calc (1 + u / 4) * (K * A_sum + B_sum)
          = (K * A_sum + B_sum) + (u / 4) * (K * A_sum + B_sum) := by ring
        _ ≤ (K * (1 + C) ^ 2 * S - (K - 1) * B_sum) + C / 16 := add_le_add hKB_le hu4_bd
        _ ≤ K * (1 + C) ^ 2 * S := by linarith
  have hmain_le : γ * (K * A_sum + B_sum) ≤ C := calc
    γ * (K * A_sum + B_sum) = 4 * u * ((1 + u / 4) * (K * A_sum + B_sum)) := by
      dsimp only [γ]; ring
    _ ≤ 4 * u * (K * (1 + C) ^ 2 * S) := mul_le_mul_of_nonneg_left hsplit_main (by linarith)
    _ ≤ C := h4u_K
  exact le_trans hterm_le (mul_le_mul_of_nonneg_right hmain_le hM0_nn)

private lemma float_growth_bound_step {n : ℕ} (hn2 : 2 ≤ n) {u : ℝ} (hu : 0 < u)
    {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hS_bound : 2 * (1 + C) * (4 + 5 * C) / C *
      (∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1),
        Matrix.growthFactorSup (Matrix.completePivotedSet ℓ (Set.univ : Set ℝ)) *
        Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ))) * u ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      floatGrowthFactorSup (floatCPAux k u) ≤
        (1 + C) * Matrix.growthFactorSup (Matrix.completePivotedSet k (Set.univ : Set ℝ)) := by
  let g : ℕ → ℝ := fun r ↦ Matrix.growthFactorSup (Matrix.completePivotedSet r (Set.univ : Set ℝ))
  let G : ℕ → ℝ := fun r ↦ floatGrowthFactorSup (floatCPAux r u)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk1 hkn; rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [floatGrowthFactorSup_floatCPAux_one hu.le, growthFactorSup_cp_one]; linarith
      · refine floatGrowthFactorSup_le (mul_nonneg (by linarith) (Matrix.growthFactorSup_nonneg _))
          fun ⟨A, e⟩ hAe ↦ ?_
        have hk_pos : 0 < k := by omega
        have hM0_pos : 0 < floatGeMaxNorm e A := lt_of_lt_of_le (abs_pos.mpr (hAe.2.1 ⟨0, hk_pos⟩))
          (abs_floatGeIter_zero_le_floatGeMaxNorm e A ⟨0, hk_pos⟩ ⟨0, hk_pos⟩)
        have hM0_eq := floatGeMaxNorm_eq_abs_zero_zero hk_pos hAe
        obtain ⟨k₀, i₀, j₀, hki, hkj, htrace⟩ := exists_floatGeTraceMaxNorm_eq hk_pos e A
        rcases Nat.eq_zero_or_pos k₀.val with hk0 | hk0_pos
        · have hgf1 : floatGrowthFactor e A ≤ 1 := by
            rw [floatGrowthFactor_eq_div, div_le_one hM0_pos, htrace, hk0, hM0_eq]
            exact hAe.2.2.1 ⟨0, hk_pos⟩ i₀ j₀ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
              (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
          have hgk : 1 ≤ g k := Matrix.one_le_growthFactorSup_completePivotedSet hk_pos
          exact le_trans hgf1 (by nlinarith)
        · have hlast_nz : floatGeIter e A k₀.val i₀ j₀ ≠ 0 := fun h0 ↦ by
            rw [h0, abs_zero] at htrace
            have htr_ge : floatGeMaxNorm e A ≤ floatGeTraceMaxNorm e A :=
              (floatGeMaxNorm_le_iff (floatGeTraceMaxNorm_nonneg e A)).mpr fun i j ↦
                abs_floatGeIter_le_floatGeTraceMaxNorm e A ⟨0, hk_pos⟩ i j
            linarith
          let k' : ℕ := k₀.val + 1; have hk'_pos : 0 < k' := Nat.succ_pos _
          have hk'_le : k' ≤ k := k₀.isLt
          obtain ⟨hA'_mem, hA'_iter, hA'_last⟩ :=
            perm_castLE_mem_floatCPAux e A hAe hki hkj hlast_nz
          let f : Fin k' → Fin k := fun x ↦ Equiv.swap k₀ i₀ (Fin.castLE hk'_le x)
          let g' : Fin k' → Fin k := fun x ↦ Equiv.swap k₀ j₀ (Fin.castLE hk'_le x)
          let A' := A.submatrix f g'; let e' := mapFloatRoundoff hk'_le f g' e
          change (A', e') ∈ floatCPAux k' u at hA'_mem
          obtain ⟨B, hB_pp, hB_eq⟩ :=
            float_backward_stability_isFloatPP hu.le (floatCPAux_isFloatPP hA'_mem)
          let ε : Fin (k' - 1) → ℝ := fun r ↦ (4 + u) * u * ∑ p ∈ Finset.Ico 1 (k' - r.val), G p
          obtain ⟨Cmat, hCmat_cp, hCmat_last, hCmat_err⟩ := cp_eps_stable (K := ℝ) (n := k')
            (ε := ε) (δ := 0) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
            (fun r ↦ mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ floatGrowthFactorSup_nonneg _))
            (floatBackward_mem_thresholdCP hu.le hA'_mem hB_pp hB_eq)
          rw [Matrix.thresholdCompletePivotedSet_zero] at hCmat_cp
          let z' : Fin k' := ⟨0, hk'_pos⟩
          have h00_A : floatGeIter e' A' 0 z' z' = floatGeIter e A 0 ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ := by
            have h : floatGeIter e' A' 0 z' z' = floatGeIter e A 0 (f z') (g' z') :=
              hA'_iter 0 (Nat.zero_le _) z' z'
            dsimp only [f, g'] at h
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hk0_pos.ne)
                (Fin.ne_of_val_ne (lt_of_lt_of_le hk0_pos hki).ne),
              Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hk0_pos.ne)
                (Fin.ne_of_val_ne (lt_of_lt_of_le hk0_pos hkj).ne)] at h; exact h
          have hB00 : |B z' z'| = floatGeMaxNorm e A := by
            have h00_B : Matrix.geIter B 0 z' z' = floatGeIter e' A' 0 z' z' :=
              (hB_eq z' z' z' le_rfl le_rfl).1 (Or.inl rfl)
            rw [Matrix.geIter_zero] at h00_B; rw [h00_B, h00_A, hM0_eq]
          have hcpStable_le := cpStableBound_float_le hn2 hk'_pos (le_trans hk'_le hkn) hu hC0 hC1
            (floatGeMaxNorm_nonneg e A) hS_bound (floatGrowthFactorSup_floatCPAux_one hu.le)
            (fun _ ↦ floatGrowthFactorSup_nonneg _) (fun p hp1 hpk' ↦ ih p
              (lt_of_lt_of_le hpk' hk'_le) hp1 (le_trans hpk'.le (le_trans hk'_le hkn)))
            (fun m ↦ by
              let m₀ := Fin.castLE (Nat.sub_le k' 1) m
              have hm_eq : Matrix.geIter B m.val m₀ m₀ = floatGeIter e' A' m.val m₀ m₀ :=
                (hB_eq m₀ m₀ m₀ le_rfl le_rfl).1 (Or.inl rfl)
              rw [Real.norm_eq_abs, hm_eq]
              have hpr := pivot_ratio_le_floatCPAux hu.le hA'_mem
                (show z' ≤ m₀ from Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
              have h00_abs : |floatGeIter e' A' z'.val z' z'| = floatGeMaxNorm e A := by
                change |floatGeIter e' A' 0 z' z'| = _; rw [h00_A, hM0_eq]
              rwa [h00_abs] at hpr)
          have hCmat00_le : ‖Cmat z' z'‖ ≤ (1 + C) * floatGeMaxNorm e A := by
            have herr0 := hCmat_err z' z' z'; rw [Matrix.geIter_zero, Matrix.geIter_zero] at herr0
            have hadd : ‖Cmat z' z'‖ ≤ ‖B z' z'‖ + ‖Cmat z' z' - B z' z'‖ := by
              simpa only [add_sub_cancel] using norm_add_le (B z' z') (Cmat z' z' - B z' z')
            rw [Real.norm_eq_abs (B z' z')] at hadd; linarith [hadd, herr0, hcpStable_le, hB00]
          let last_k' : Fin k' := ⟨k' - 1, Nat.sub_lt hk'_pos zero_lt_one⟩
          have htr_eq : floatGeTraceMaxNorm e A =
              ‖Matrix.geIter Cmat last_k'.val last_k' last_k'‖ := by
            have hB_last : Matrix.geIter B last_k'.val last_k' last_k' =
                floatGeIter e' A' (k' - 1) last_k' last_k' :=
              (hB_eq last_k' last_k' last_k' le_rfl le_rfl).1 (Or.inl rfl)
            rw [Real.norm_eq_abs, hCmat_last hk'_pos last_k', hB_last, hA'_last, htrace]
          have hCmat_nz : Cmat ≠ 0 := fun h0 ↦
            hCmat_cp.1 (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero z' fun _ ↦ rfl)
          have hCmat_gf : Matrix.growthFactor Cmat ≤ g k := le_trans (Matrix.le_growthFactorSup
            ⟨(2 : ℝ) ^ (k' - 1), fun _ ⟨_, hM, heq⟩ ↦ heq ▸
              Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
                (Matrix.completePivotedSet_subset_partialPivotedSet k' Set.univ hM)⟩ hCmat_cp)
            (cp_extrap_mono hk'_le)
          have htr_le : floatGeTraceMaxNorm e A ≤ (1 + C) * g k * floatGeMaxNorm e A := calc
            _ = ‖Matrix.geIter Cmat last_k'.val last_k' last_k'‖ := htr_eq
            _ ≤ Matrix.geTraceMaxNorm Cmat :=
                Matrix.norm_geIter_le_geTraceMaxNorm Cmat last_k' last_k' last_k'
            _ = Matrix.growthFactor Cmat * Matrix.geMaxNorm Cmat := by
                rw [Matrix.growthFactor_eq_div,
                  div_mul_cancel₀ _ ((Matrix.geMaxNorm_pos_iff Cmat).mpr hCmat_nz).ne']
            _ = Matrix.growthFactor Cmat * ‖Cmat z' z'‖ := by
                rw [Matrix.geMaxNorm_eq_norm_zero_zero hk'_pos hCmat_cp]
            _ ≤ g k * ((1 + C) * floatGeMaxNorm e A) :=
                mul_le_mul hCmat_gf hCmat00_le (norm_nonneg _) (Matrix.growthFactorSup_nonneg _)
            _ = (1 + C) * g k * floatGeMaxNorm e A := by ring
          rw [floatGrowthFactor_eq_div, div_le_iff₀ hM0_pos]; exact htr_le

/-- High-precision complete-pivoting growth factor theorem. -/
theorem float_growth {β t n : ℕ} (hβ : 2 ≤ β) (ht : 1 ≤ t) (hn : 1 ≤ n)
    {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (ht_bound : (t : ℝ) ≥ 1 + Real.log ((1 + C) * (4 + 5 * C) / C *
      ∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1),
        Matrix.growthFactorSup (Matrix.completePivotedSet ℓ (Set.univ : Set ℝ)) *
        Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ))) / Real.log β) :
    floatGrowthFactorSup (floatCompletePivotedSet n (unitRoundoff β t) (Set.univ : Set ℝ)) ≤
      (1 + C) * Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  let u := unitRoundoff β t; have hu_pos : 0 < u := unitRoundoff_pos (by omega) t
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsub := floatGrowthFactorSup_mono
      (floatCompletePivotedSet_subset_floatCPAux 1 u Set.univ) (bddAbove_floatCPAux hu_pos.le)
    rw [floatGrowthFactorSup_floatCPAux_one hu_pos.le] at hsub; rw [growthFactorSup_cp_one]
    change floatGrowthFactorSup (floatCompletePivotedSet 1 u Set.univ) ≤ (1 + C) * 1; linarith
  · let S : ℝ := ∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1),
      Matrix.growthFactorSup (Matrix.completePivotedSet ℓ (Set.univ : Set ℝ)) *
      Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ))
    have hS_ge1 : 1 ≤ S := sum_cp_prod_ge_one hn2
    have hS_bound : 2 * (1 + C) * (4 + 5 * C) / C * S * u ≤ 1 := by
      rw [show 2 * (1 + C) * (4 + 5 * C) / C * S * u =
        2 * ((1 + C) * (4 + 5 * C) / C * S) * u by ring]
      exact unitRoundoff_mul_bound_of_log_le hβ ht (by positivity) ht_bound
    exact le_trans (floatGrowthFactorSup_mono
      (floatCompletePivotedSet_subset_floatCPAux n u Set.univ) (bddAbove_floatCPAux hu_pos.le))
      (float_growth_bound_step hn2 hu_pos hC0 hC1 hS_bound n hn le_rfl)

private lemma sum_Ico_sub_le_sq_div_two :
    ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Ico 1 n, ((n - m : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := sum_Ico_sub_le_sq_div_two (n + 1) (by omega)
      have hsplit : (∑ m ∈ Finset.Ico 1 (n + 2), ((n + 2 - m : ℕ) : ℝ)) =
          (∑ m ∈ Finset.Ico 1 (n + 1), (((n + 1 - m : ℕ) : ℝ) + 1)) + 1 := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), show n + 2 - (n + 1) = 1 by omega,
          Nat.cast_one]
        congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have := (Finset.mem_Ico.mp hm).2
        rw [show n + 2 - m = (n + 1 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hsplit, Finset.sum_add_distrib, show (∑ _m ∈ Finset.Ico 1 (n + 1), (1 : ℝ)) = n by
        simp [Nat.card_Ico]]
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at ih
      rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]; nlinarith

/-- Simplified complete-pivoting floating-point growth theorem. -/
theorem informal_float {β t n : ℕ} (hβ : 2 ≤ β) (hn : 1 ≤ n)
    (ht_bound : (t : ℝ) ≥ 1 + Real.log (5 * (n : ℝ) ^ 3 *
      (Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ))) ^ 2) /
      Real.log β) :
    floatGrowthFactorSup (floatCompletePivotedSet n (unitRoundoff β t) (Set.univ : Set ℝ)) ≤
      (1 + 1 / (n : ℝ)) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  let u := unitRoundoff β t; have hu_nn : 0 ≤ u := unitRoundoff_nonneg β t
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsub := floatGrowthFactorSup_mono
      (floatCompletePivotedSet_subset_floatCPAux 1 u Set.univ) (bddAbove_floatCPAux hu_nn)
    rw [floatGrowthFactorSup_floatCPAux_one hu_nn] at hsub
    rw [growthFactorSup_cp_one, Nat.cast_one]
    change floatGrowthFactorSup (floatCompletePivotedSet 1 u Set.univ) ≤ (1 + 1 / 1) * 1; linarith
  · let g : ℕ → ℝ := fun r ↦ Matrix.growthFactorSup (Matrix.completePivotedSet r (Set.univ : Set ℝ))
    have hgn : 1 ≤ g n := Matrix.one_le_growthFactorSup_completePivotedSet (by omega)
    have hgn2 : 1 ≤ g n ^ 2 := by nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hC0 : 0 < (1 : ℝ) / (n : ℝ) := by positivity
    have hC1 : (1 : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn2)
    have hlogβ : 0 < Real.log (β : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hβ)
    have hlog5_pos : 0 < Real.log (5 * (n : ℝ) ^ 3 * g n ^ 2) := by
      apply Real.log_pos
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n) 3
        norm_num at h; exact h
      nlinarith
    have ht_pos : 1 ≤ t := by
      exact_mod_cast (by linarith [div_pos hlog5_pos hlogβ] : (1 : ℝ) < t).le
    let S : ℝ := ∑ m ∈ Finset.Ico 1 n, ∑ ℓ ∈ Finset.Ico 1 (n - m + 1), g ℓ * g m
    have hS_le : S ≤ ((n : ℝ) ^ 2 / 2) * g n ^ 2 := calc
      S ≤ ∑ m ∈ Finset.Ico 1 n, ((n - m : ℕ) : ℝ) * g n ^ 2 := Finset.sum_le_sum fun m hm ↦ calc
        _ ≤ ∑ _ℓ ∈ Finset.Ico 1 (n - m + 1), g n ^ 2 := Finset.sum_le_sum fun ℓ hℓ ↦ by
            rw [sq]; exact mul_le_mul (cp_extrap_mono (by have := (Finset.mem_Ico.mp hℓ).2; omega))
              (cp_extrap_mono (Finset.mem_Ico.mp hm).2.le)
              (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _)
        _ = ((n - m : ℕ) : ℝ) * g n ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, show n - m + 1 - 1 = n - m by omega, nsmul_eq_mul]
      _ = (∑ m ∈ Finset.Ico 1 n, ((n - m : ℕ) : ℝ)) * g n ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((n : ℝ) ^ 2 / 2) * g n ^ 2 :=
          mul_le_mul_of_nonneg_right (sum_Ico_sub_le_sq_div_two n hn) (sq_nonneg _)
    have hconst_le : (1 + 1 / (n : ℝ)) * (4 + 5 * (1 / (n : ℝ))) / (1 / (n : ℝ)) ≤
        (39 / 4 : ℝ) * n := by
      have h1n : 1 / (n : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
      rw [div_div_eq_mul_div, div_one]; exact mul_le_mul_of_nonneg_right (by nlinarith) hn_pos.le
    have hM_le : (1 + 1 / (n : ℝ)) * (4 + 5 * (1 / (n : ℝ))) / (1 / (n : ℝ)) * S ≤
        5 * (n : ℝ) ^ 3 * g n ^ 2 := calc
      _ ≤ ((39 / 4 : ℝ) * n) * (((n : ℝ) ^ 2 / 2) * g n ^ 2) := mul_le_mul hconst_le hS_le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Matrix.growthFactorSup_nonneg _) (Matrix.growthFactorSup_nonneg _))
          (by positivity)
      _ = (39 / 8 : ℝ) * (n : ℝ) ^ 3 * g n ^ 2 := by ring
      _ ≤ 5 * (n : ℝ) ^ 3 * g n ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg _)
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (sum_cp_prod_ge_one hn2)
    have ht_float : (t : ℝ) ≥ 1 + Real.log ((1 + 1 / (n : ℝ)) *
        (4 + 5 * (1 / (n : ℝ))) / (1 / (n : ℝ)) * S) / Real.log β := by
      linarith [div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hM_le) hlogβ.le]
    exact float_growth hβ ht_pos hn hC0 hC1 ht_float
end CompletePivotingGrowth

/-! ### Section 7: Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- Concrete `[Nontrivial]` `Fin 2` witness over `ℝ` with nonzero roundoff `e ≠ 0`. -/
theorem floatCompletePivotedSet_fin_two_witness {u : ℝ} (hu : 0 < u) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
    let e : FloatRoundoff 2 := ⟨0, 0, fun _ i j ↦ if i = 1 ∧ j = 1 then u else 0, 0⟩
    e ≠ 0 ∧ (A, e) ∈ floatCompletePivotedSet 2 u (Set.univ : Set ℝ) ∧
      Matrix.growthFactor A < floatGrowthFactor e A ∧
      floatGrowthFactor e A ≤ 1 + (1 + u) ^ 2 := by
  intro A e
  have he_ne : e ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun (congrFun (congrArg FloatRoundoff.addErr h) 0) 1) 1
    simp [e] at h11; linarith
  have hiter0 : floatGeIter e A 0 = !![1, 1; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e]
  have hiter1 : floatGeIter e A 1 = !![1, 1; -1, 2 * (1 + u)] := by
    ext i j; fin_cases i <;> fin_cases j
    · rw [floatGeIter_succ, floatGeStep_apply_of_le_left _ _ _ (by decide), hiter0]; rfl
    · rw [floatGeIter_succ, floatGeStep_apply_of_le_left _ _ _ (by decide), hiter0]; rfl
    · rw [floatGeIter_succ, floatGeStep_apply_of_le_right _ _ _ (by decide), hiter0]; rfl
    · rw [floatGeIter_succ, floatGeStep_apply_of_lt e (by decide) _ (by decide) (by decide), hiter0]
      simp [e]; norm_num
  have hmem : (A, e) ∈ floatCompletePivotedSet 2 u (Set.univ : Set ℝ) := by
    refine ⟨by simp [A, Matrix.det_fin_two], fun _ _ ↦ Set.mem_univ _,
      ⟨fun _ _ ↦ by simpa [e] using hu.le, fun _ _ _ ↦ by simpa [e] using hu.le,
        fun _ i j ↦ by dsimp only [e]; split_ifs <;> simp [abs_of_pos hu, hu.le],
        fun _ _ ↦ by simpa [e] using hu.le⟩,
      fun k ↦ ?_, fun k i j hik hjk ↦ ?_, fun k i j hik hjk ↦ ?_⟩
    · fin_cases k <;> [rw [hiter0]; rw [hiter1]] <;> [norm_num; (dsimp; linarith)]
    · fin_cases k
      · rw [hiter0]; fin_cases i <;> fin_cases j <;> norm_num
      · have hi1 : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
        have hj1 : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
        subst hi1; subst hj1; exact le_rfl
    · fin_cases k
      have hi1 : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
      have hj1 : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
      subst hi1; subst hj1; rw [hiter0]; simp [e]
  have hgfA : Matrix.growthFactor A = 2 := by
    simpa [A] using Matrix.exists_lu_and_growthFactor_fin_two.2.2.2.2.2.2.2.2
  have hgf_eA : floatGrowthFactor e A = 2 * (1 + u) := by
    rw [floatGrowthFactor_eq_sup_pivots_div (by decide : 0 < 2)
      (floatCompletePivotedSet_subset_floatCPAux 2 u Set.univ hmem)]
    have hsup : (⨆ k : Fin 2, |floatGeIter e A k.val k k|) = 2 * (1 + u) := by
      refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
      · fin_cases k
        · rw [hiter0]; norm_num; linarith
        · rw [hiter1]; dsimp; rw [abs_of_pos (by linarith : 0 < 2 * (1 + u))]
      · have h1 := le_ciSup_of_le_finite (1 : Fin 2) le_rfl (f := fun k : Fin 2 ↦
          |floatGeIter e A k.val k k|)
        change |floatGeIter e A 1 1 1| ≤ _ at h1; rw [hiter1] at h1
        change |2 * (1 + u)| ≤ _ at h1
        rw [abs_of_pos (by linarith : 0 < 2 * (1 + u))] at h1; exact h1
    rw [hsup, hiter0]; norm_num
  refine ⟨he_ne, hmem, ?_, ?_⟩
  · rw [hgfA, hgf_eA]; linarith
  · rw [hgf_eA]; nlinarith [sq_nonneg u]
end Witness

end Papers.arxiv_2303_04892
