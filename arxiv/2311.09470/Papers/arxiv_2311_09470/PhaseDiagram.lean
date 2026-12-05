module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v1),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09470.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Co-Feasibility Phase Diagram, Size Bounds, and Variance-Ellipse Regimes

Formalization of the algebraic phase-diagram characterizations of Section 4 of `arXiv:2311.09470v1`:
* Critical-regime `κ`-matrix characterization `\label{eq:cond_kappa}` (`L851–863`) and homogeneous
  reduction `κ > √2`.
* Symmetric intra/inter-block phase transition (Remark 7, `L866–876`), with a sharp `max`
  characterization and explicit counterexample refuting the paper's `min` formula at unequal `β`.
* Isolated-community threshold (`Section 4.2`, `L896–904`), with a sharp formula under equal
  intra-community strengths and explicit counterexample refuting `1 / (√(2 log n) max(β₁, β₂))`.
* Admissible community-size upper and lower bounds (`Section 4.3`, `L924–933`).
* Ecosystem-scale variance constraint, co-feasibility ellipse semi-axes, and exact `γ₂₁²`
  co-feasibility range (`Section 4.4`, Remark 9, `L983–1044`).

## Formalization Notes
* Remark 7 (`L873`): writes `min` instead of `max` on the intra-community threshold for `ν₁`;
  refuted by `exists_counterexample_remark7_min` and repaired by `coFeas_symm_kappa_iff_gt_max`.
* Section 4.2 (`L903`): writes `s < 1 / (√(2 log n) max(β₁, β₂))` instead of
  `s < 1 / √(2 max(β₁, β₂) log n)`; refuted by
  `exists_counterexample_isolated_equal_strength_outside_sqrt` and repaired by
  `coFeas_isolated_equal_strength_iff`.

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_09470

noncomputable section

open scoped Matrix

private lemma linftyVecNorm_fin2_eq_max {f : Fin 2 → ℝ} (hf : ∀ i, 0 ≤ f i) :
    linftyVecNorm f = max (f 0) (f 1) := by
  rw [linftyVecNorm_eq_sup]
  have h0 : f 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |f i|) :=
    (abs_of_nonneg (hf 0)) ▸ Finset.le_sup' (fun i : Fin 2 ↦ |f i|) (Finset.mem_univ 0)
  have h1 : f 1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |f i|) :=
    (abs_of_nonneg (hf 1)) ▸ Finset.le_sup' (fun i : Fin 2 ↦ |f i|) (Finset.mem_univ 1)
  refine le_antisymm ?_ (max_le h0 h1)
  rw [Finset.sup'_le_iff]
  intro i _
  fin_cases i
  · exact (abs_of_nonneg (hf 0)).symm ▸ le_max_left _ _
  · exact (abs_of_nonneg (hf 1)).symm ▸ le_max_right _ _

/-! ### 1. Critical-Regime `κ`-Matrix Characterization and Homogeneous Threshold -/

/-- Exact equivalence `\label{eq:cond_kappa}` between the subcritical inequality
`‖(s ⊙ s) *ᵥ β‖_∞ < (s_n^*)^2` and the `2`-community `κ`-matrix inequality
`max (2 β₁ / κ₁₁² + 2 β₂ / κ₁₂², 2 β₁ / κ₂₁² + 2 β₂ / κ₂₂²) < 1`. -/
theorem coFeas_kappa_iff {n : ℕ} (hn : 2 ≤ n) {β : Fin 2 → ℝ} (hβ : ∀ i, 0 ≤ β i)
    {s : Matrix (Fin 2) (Fin 2) ℝ} (hs : ∀ i j, s i j ≠ 0) :
    linftyVecNorm (strengthSqBetaVec s β) < (critFeasThreshold n) ^ 2 ↔
      max (2 * β 0 / (coFeasKappaMatrix n s 0 0) ^ 2 +
            2 * β 1 / (coFeasKappaMatrix n s 0 1) ^ 2)
          (2 * β 0 / (coFeasKappaMatrix n s 1 0) ^ 2 +
            2 * β 1 / (coFeasKappaMatrix n s 1 1) ^ 2) < 1 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hnorm_eq :
      linftyVecNorm (strengthSqBetaVec s β) =
        max (β 0 * s 0 0 ^ 2 + β 1 * s 0 1 ^ 2) (β 0 * s 1 0 ^ 2 + β 1 * s 1 1 ^ 2) := by
    rw [linftyVecNorm_fin2_eq_max fun i ↦ by
      rw [strengthSqBetaVec_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hβ j)]
    simp only [strengthSqBetaVec_apply, Fin.sum_univ_two]
    congr 1 <;> ring
  have hterm (i j : Fin 2) :
      2 * β j / (coFeasKappaMatrix n s i j) ^ 2 = 2 * Real.log (n : ℝ) * (β j * s i j ^ 2) := by
    rw [coFeasKappaMatrix_apply, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hlog.le]
    have hsi : s i j ≠ 0 := hs i j
    field_simp [hlog.ne', hsi]
  have hcrit : (critFeasThreshold n) ^ 2 = (2 * Real.log (n : ℝ))⁻¹ := by
    rw [critFeasThreshold_apply, one_div, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hnorm_eq, hcrit, hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1,
    ← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * Real.log (n : ℝ))]
  constructor
  · intro h
    calc 2 * Real.log (n : ℝ) *
          max (β 0 * s 0 0 ^ 2 + β 1 * s 0 1 ^ 2) (β 0 * s 1 0 ^ 2 + β 1 * s 1 1 ^ 2)
        < 2 * Real.log (n : ℝ) * (2 * Real.log (n : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left h (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro h
    calc max (β 0 * s 0 0 ^ 2 + β 1 * s 0 1 ^ 2) (β 0 * s 1 0 ^ 2 + β 1 * s 1 1 ^ 2)
        = (2 * Real.log (n : ℝ))⁻¹ * (2 * Real.log (n : ℝ) *
            max (β 0 * s 0 0 ^ 2 + β 1 * s 0 1 ^ 2) (β 0 * s 1 0 ^ 2 + β 1 * s 1 1 ^ 2)) := by
          field_simp [hlog.ne']
      _ < (2 * Real.log (n : ℝ))⁻¹ * 1 := mul_lt_mul_of_pos_left h (by positivity)
      _ = (2 * Real.log (n : ℝ))⁻¹ := mul_one _

/-- Homogeneous equal-block reduction (`L863`): when `β₁ = β₂ = 1 / 2` and all entries of
`κ = coFeasKappaMatrix n s` equal a positive scalar `κ₀`, the co-feasibility inequality reduces
to `√2 < κ₀`. -/
theorem coFeas_kappa_homogeneous_iff {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    max (2 * (1 / 2 : ℝ) / κ₀ ^ 2 + 2 * (1 / 2 : ℝ) / κ₀ ^ 2)
        (2 * (1 / 2 : ℝ) / κ₀ ^ 2 + 2 * (1 / 2 : ℝ) / κ₀ ^ 2) < 1 ↔
      Real.sqrt 2 < κ₀ := by
  have hmax :
      max (2 * (1 / 2 : ℝ) / κ₀ ^ 2 + 2 * (1 / 2 : ℝ) / κ₀ ^ 2)
          (2 * (1 / 2 : ℝ) / κ₀ ^ 2 + 2 * (1 / 2 : ℝ) / κ₀ ^ 2) = 2 / κ₀ ^ 2 := by
    rw [max_self]; ring
  rw [hmax, div_lt_one (sq_pos_of_pos hκ₀)]
  constructor
  · intro h
    simpa [Real.sqrt_sq hκ₀.le] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) h
  · intro h
    have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg 2) two_ne_zero
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

/-! ### 2. Symmetric `κ`-Regime (Remark 7 and Counterexample) -/

/-- Repaired Remark 7 (`L866–876`): when `κ₁₁ = κ₂₂ = ν₁ > 0` and `κ₁₂ = κ₂₁ = ν₂ > 0` satisfy
`2 β_i / ν₂² < 1` for `i = 0, 1`, the co-feasibility inequality holds iff `ν₁` strictly exceeds the
**maximum** of the two community thresholds `√(β₁ / (1/2 - β₂ / ν₂²))` and
`√(β₂ / (1/2 - β₁ / ν₂²))`. -/
theorem coFeas_symm_kappa_iff_gt_max {β : Fin 2 → ℝ} (hβ_pos : ∀ i, 0 < β i)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hinter₀ : 0 < 1 / 2 - β 1 / ν₂ ^ 2) (hinter₁ : 0 < 1 / 2 - β 0 / ν₂ ^ 2) :
    max (2 * β 0 / ν₁ ^ 2 + 2 * β 1 / ν₂ ^ 2) (2 * β 0 / ν₂ ^ 2 + 2 * β 1 / ν₁ ^ 2) < 1 ↔
      max (Real.sqrt (β 0 / (1 / 2 - β 1 / ν₂ ^ 2)))
          (Real.sqrt (β 1 / (1 / 2 - β 0 / ν₂ ^ 2))) < ν₁ := by
  have hcomp (a b : ℝ) (ha : 0 < a) (hrem : 0 < 1 / 2 - b / ν₂ ^ 2) :
      2 * a / ν₁ ^ 2 + 2 * b / ν₂ ^ 2 < 1 ↔ Real.sqrt (a / (1 / 2 - b / ν₂ ^ 2)) < ν₁ := by
    have hlt_sq : 2 * a / ν₁ ^ 2 + 2 * b / ν₂ ^ 2 < 1 ↔ a / (1 / 2 - b / ν₂ ^ 2) < ν₁ ^ 2 := by
      calc 2 * a / ν₁ ^ 2 + 2 * b / ν₂ ^ 2 < 1
          ↔ 2 * a / ν₁ ^ 2 < 2 * (1 / 2 - b / ν₂ ^ 2) := by
            rw [show 2 * (1 / 2 - b / ν₂ ^ 2) = 1 - 2 * b / ν₂ ^ 2 by ring]
            constructor <;> intro h <;> linarith
        _ ↔ 2 * a < (2 * (1 / 2 - b / ν₂ ^ 2)) * ν₁ ^ 2 := div_lt_iff₀ (sq_pos_of_pos hν₁)
        _ ↔ a < ν₁ ^ 2 * (1 / 2 - b / ν₂ ^ 2) := by
            constructor <;> intro h <;> linarith
        _ ↔ a / (1 / 2 - b / ν₂ ^ 2) < ν₁ ^ 2 := (div_lt_iff₀ hrem).symm
    rw [hlt_sq]
    constructor
    · intro h
      simpa [Real.sqrt_sq hν₁.le] using Real.sqrt_lt_sqrt (div_nonneg ha.le hrem.le) h
    · intro h
      have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_nonneg ha.le hrem.le)] at hsq
  rw [max_lt_iff, max_lt_iff, hcomp (β 0) (β 1) (hβ_pos 0) hinter₀,
    add_comm (2 * β 0 / ν₂ ^ 2) (2 * β 1 / ν₁ ^ 2), hcomp (β 1) (β 0) (hβ_pos 1) hinter₁]

/-- Counterexample refuting Remark 7 (`L873`): for `β = ![1 / 4, 3 / 4]`, `ν₂ = 2`, and `ν₁ = 1`,
all domain assumptions hold and `ν₁` strictly exceeds the paper's `min(...)` threshold `√(4/5)`,
yet the second community violates `2 β₀ / ν₂² + 2 β₁ / ν₁² < 1`. -/
theorem exists_counterexample_remark7_min :
    ∃ (β : Fin 2 → ℝ) (ν₁ ν₂ : ℝ),
      (∀ i, 0 < β i) ∧ β 0 + β 1 = 1 ∧ 0 < ν₁ ∧ 0 < ν₂ ∧
      0 < 1 / 2 - β 1 / ν₂ ^ 2 ∧ 0 < 1 / 2 - β 0 / ν₂ ^ 2 ∧
      min (Real.sqrt (β 0 / (1 / 2 - β 1 / ν₂ ^ 2)))
          (Real.sqrt (β 1 / (1 / 2 - β 0 / ν₂ ^ 2))) < ν₁ ∧
      ¬ max (2 * β 0 / ν₁ ^ 2 + 2 * β 1 / ν₂ ^ 2)
            (2 * β 0 / ν₂ ^ 2 + 2 * β 1 / ν₁ ^ 2) < 1 := by
  refine ⟨(![1 / 4, 3 / 4] : Fin 2 → ℝ), (1 : ℝ), (2 : ℝ),
    fun i ↦ by fin_cases i <;> norm_num, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine min_lt_of_left_lt ?_
    rw [show (1 / 4 : ℝ) / (1 / 2 - (3 / 4 : ℝ) / (2 : ℝ) ^ 2) = 4 / 5 by norm_num,
      Real.sqrt_lt' (by norm_num)]
    norm_num
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### 3. Isolated-Community Thresholds (Section 4.2 and Counterexample) -/

/-- Exact isolated-community co-feasibility characterization (`s₁₂ = s₂₁ = 0`, `L896–900`):
`‖(s ⊙ s) *ᵥ β‖_∞ < (s_n^*)²` holds iff `s₁₁ < 1 / √(2 β₁ log n)` and
`s₂₂ < 1 / √(2 β₂ log n)` (for nonnegative `s₁₁, s₂₂`). -/
theorem coFeas_isolated_iff {n : ℕ} (hn : 2 ≤ n) {β : Fin 2 → ℝ} (hβ : ∀ i, 0 < β i)
    {s₁₁ s₂₂ : ℝ} (hs₁₁ : 0 ≤ s₁₁) (hs₂₂ : 0 ≤ s₂₂) :
    linftyVecNorm (strengthSqBetaVec (!![s₁₁, 0; 0, s₂₂] : Matrix (Fin 2) (Fin 2) ℝ) β) <
        (critFeasThreshold n) ^ 2 ↔
      s₁₁ < 1 / Real.sqrt (2 * β 0 * Real.log (n : ℝ)) ∧
        s₂₂ < 1 / Real.sqrt (2 * β 1 * Real.log (n : ℝ)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hnorm_eq :
      linftyVecNorm (strengthSqBetaVec (!![s₁₁, 0; 0, s₂₂] : Matrix (Fin 2) (Fin 2) ℝ) β) =
        max (s₁₁ ^ 2 * β 0) (s₂₂ ^ 2 * β 1) := by
    rw [linftyVecNorm_fin2_eq_max fun i ↦ by
      rw [strengthSqBetaVec_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hβ j).le]
    simp only [strengthSqBetaVec_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> ring
  have hcrit : (critFeasThreshold n) ^ 2 = 1 / (2 * Real.log (n : ℝ)) := by
    rw [critFeasThreshold_apply, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hcomp (u βi : ℝ) (hu : 0 ≤ u) (hβi : 0 < βi) :
      u ^ 2 * βi < 1 / (2 * Real.log (n : ℝ)) ↔
        u < 1 / Real.sqrt (2 * βi * Real.log (n : ℝ)) := by
    have hden_pos : 0 < 2 * βi * Real.log (n : ℝ) := by positivity
    have hmul_lt : u ^ 2 * βi < 1 / (2 * Real.log (n : ℝ)) ↔
        u ^ 2 < 1 / (2 * βi * Real.log (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity), lt_div_iff₀ hden_pos]
      constructor <;> intro h <;> linarith
    calc u ^ 2 * βi < 1 / (2 * Real.log (n : ℝ))
        ↔ u ^ 2 < 1 / (2 * βi * Real.log (n : ℝ)) := hmul_lt
      _ ↔ Real.sqrt (u ^ 2) < Real.sqrt (1 / (2 * βi * Real.log (n : ℝ))) := by
          constructor
          · exact fun h ↦ Real.sqrt_lt_sqrt (sq_nonneg u) h
          · intro h
            have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt (sq_nonneg u), Real.sq_sqrt (by positivity)] at hsq
      _ ↔ u < 1 / Real.sqrt (2 * βi * Real.log (n : ℝ)) := by
          rw [Real.sqrt_sq hu, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hnorm_eq, hcrit, max_lt_iff, hcomp s₁₁ (β 0) hs₁₁ (hβ 0), hcomp s₂₂ (β 1) hs₂₂ (hβ 1)]

/-- Repaired Section 4.2 equal-strength isolated formula (`L901–903`): when `s₁₁ = s₂₂ = s ≥ 0`
and `s₁₂ = s₂₁ = 0`, co-feasibility holds iff `s < 1 / √(2 max(β₁, β₂) log n)`, with
`max(β₁, β₂)` **inside** the square root. -/
theorem coFeas_isolated_equal_strength_iff {n : ℕ} (hn : 2 ≤ n) {β : Fin 2 → ℝ}
    (hβ : ∀ i, 0 < β i) {s : ℝ} (hs : 0 ≤ s) :
    linftyVecNorm (strengthSqBetaVec (!![s, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℝ) β) <
        (critFeasThreshold n) ^ 2 ↔
      s < 1 / Real.sqrt (2 * max (β 0) (β 1) * Real.log (n : ℝ)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h0_pos : 0 < Real.sqrt (2 * β 0 * Real.log (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (hβ 0)) hlog)
  have h1_pos : 0 < Real.sqrt (2 * β 1 * Real.log (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (hβ 1)) hlog)
  rw [coFeas_isolated_iff hn hβ hs hs]
  have hmin :
      min (1 / Real.sqrt (2 * β 0 * Real.log (n : ℝ)))
          (1 / Real.sqrt (2 * β 1 * Real.log (n : ℝ))) =
        1 / Real.sqrt (2 * max (β 0) (β 1) * Real.log (n : ℝ)) := by
    rcases le_total (β 0) (β 1) with h01 | h10
    · rw [max_eq_right h01, min_eq_right]
      exact one_div_le_one_div_of_le h0_pos (Real.sqrt_le_sqrt (by nlinarith))
    · rw [max_eq_left h10, min_eq_left]
      exact one_div_le_one_div_of_le h1_pos (Real.sqrt_le_sqrt (by nlinarith))
  rw [← lt_min_iff, hmin]

/-- Counterexample refuting Section 4.2 (`L903`): at equal proportions `β = ![1 / 2, 1 / 2]`,
isolated communities with `s = (Real.sqrt (Real.log n))⁻¹` (`n ≥ 2`) strictly satisfy the
paper's threshold `s < 1 / (√(2 log n) * max(β₁, β₂)) = √2 / √(log n)`, yet violate the
co-feasibility inequality `‖(s ⊙ s) *ᵥ β‖_∞ < (s_n^*)²`. -/
theorem exists_counterexample_isolated_equal_strength_outside_sqrt (n : ℕ) (hn : 2 ≤ n) :
    ∃ (β : Fin 2 → ℝ) (s : ℝ),
      (∀ i, 0 < β i) ∧ β 0 + β 1 = 1 ∧ 0 < s ∧
      s < 1 / (Real.sqrt (2 * Real.log (n : ℝ)) * max (β 0) (β 1)) ∧
      ¬ linftyVecNorm (strengthSqBetaVec (!![s, 0; 0, s] : Matrix (Fin 2) (Fin 2) ℝ) β) <
        (critFeasThreshold n) ^ 2 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt_log : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog
  let β : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let s : ℝ := 1 / Real.sqrt (Real.log (n : ℝ))
  refine ⟨β, s, fun i ↦ by fin_cases i <;> norm_num [β], ?_, div_pos zero_lt_one hsqrt_log,
    ?_, ?_⟩
  · norm_num [β, Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hmax : max (β 0) (β 1) = 1 / 2 := by
      norm_num [β, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsqrt_two : Real.sqrt (2 * Real.log (n : ℝ)) =
        Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul zero_le_two _
    rw [hmax, hsqrt_two]
    have hlt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_pos : 0 < Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) * (1 / 2 : ℝ) := by positivity
    rw [lt_div_iff₀ hden_pos]
    calc s * (Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) * (1 / 2 : ℝ))
        = Real.sqrt 2 / 2 := by dsimp [s]; field_simp [hsqrt_log.ne']
      _ < 1 := (div_lt_one zero_lt_two).mpr hlt2
  · rw [coFeas_isolated_equal_strength_iff hn (fun i ↦ by fin_cases i <;> norm_num [β])
      (div_nonneg zero_le_one hsqrt_log.le), not_lt]
    have hmax : max (β 0) (β 1) = 1 / 2 := by
      norm_num [β, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hmax, show (2 * (1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) by ring]

/-! ### 4. Admissible Community-Size Bounds (Section 4.3) -/

/-- First community upper bound (`L926–928`): when `β₂ = 1 - β₁` and `κ₁₁ < κ₁₂` (`κ₁₁, κ₁₂ > 0`),
the community-1 feasibility inequality `2 β₁ / κ₁₁² + 2 β₂ / κ₁₂² < 1` is equivalent to
`β₁ < (1 - 2 / κ₁₂²) / (2 / κ₁₁² - 2 / κ₁₂²)`. -/
theorem coFeas_beta_upper_bound_iff {κ₁₁ κ₁₂ : ℝ} (h11 : 0 < κ₁₁) (hlt : κ₁₁ < κ₁₂) (β₁ : ℝ) :
    2 * β₁ / κ₁₁ ^ 2 + 2 * (1 - β₁) / κ₁₂ ^ 2 < 1 ↔
      β₁ < (1 - 2 / κ₁₂ ^ 2) / (2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2) := by
  have h12 : 0 < κ₁₂ := h11.trans hlt
  have hcoeff : 0 < 2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2 :=
    sub_pos.mpr (div_lt_div_of_pos_left zero_lt_two (sq_pos_of_pos h11)
      (pow_lt_pow_left₀ hlt h11.le two_ne_zero))
  have hlhs : 2 * β₁ / κ₁₁ ^ 2 + 2 * (1 - β₁) / κ₁₂ ^ 2 =
      β₁ * (2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2) + 2 / κ₁₂ ^ 2 := by ring
  rw [hlhs]
  calc β₁ * (2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2) + 2 / κ₁₂ ^ 2 < 1
      ↔ β₁ * (2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2) < 1 - 2 / κ₁₂ ^ 2 := by
        constructor <;> intro h <;> linarith
    _ ↔ β₁ < (1 - 2 / κ₁₂ ^ 2) / (2 / κ₁₁ ^ 2 - 2 / κ₁₂ ^ 2) := (lt_div_iff₀ hcoeff).symm

/-- Second community lower bound (`L930–932`): when `β₂ = 1 - β₁` and `κ₂₂ < κ₂₁` (`κ₂₂, κ₂₁ > 0`),
the community-2 feasibility inequality `2 β₁ / κ₂₁² + 2 β₂ / κ₂₂² < 1` is equivalent to
`(1 - 2 / κ₂₂²) / (2 / κ₂₁² - 2 / κ₂₂²) < β₁`. -/
theorem coFeas_beta_lower_bound_iff {κ₂₁ κ₂₂ : ℝ} (h22 : 0 < κ₂₂) (hlt : κ₂₂ < κ₂₁) (β₁ : ℝ) :
    2 * β₁ / κ₂₁ ^ 2 + 2 * (1 - β₁) / κ₂₂ ^ 2 < 1 ↔
      (1 - 2 / κ₂₂ ^ 2) / (2 / κ₂₁ ^ 2 - 2 / κ₂₂ ^ 2) < β₁ := by
  have h21 : 0 < κ₂₁ := h22.trans hlt
  have hcoeff : 0 < 2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2 :=
    sub_pos.mpr (div_lt_div_of_pos_left zero_lt_two (sq_pos_of_pos h22)
      (pow_lt_pow_left₀ hlt h22.le two_ne_zero))
  have hlhs : 2 * β₁ / κ₂₁ ^ 2 + 2 * (1 - β₁) / κ₂₂ ^ 2 =
      2 / κ₂₂ ^ 2 - β₁ * (2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) := by ring
  have hrhs : (1 - 2 / κ₂₂ ^ 2) / (2 / κ₂₁ ^ 2 - 2 / κ₂₂ ^ 2) =
      (2 / κ₂₂ ^ 2 - 1) / (2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) := by
    rw [show 1 - 2 / κ₂₂ ^ 2 = -(2 / κ₂₂ ^ 2 - 1) by ring,
      show 2 / κ₂₁ ^ 2 - 2 / κ₂₂ ^ 2 = -(2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) by ring, neg_div_neg_eq]
  rw [hlhs, hrhs]
  calc 2 / κ₂₂ ^ 2 - β₁ * (2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) < 1
      ↔ 2 / κ₂₂ ^ 2 - 1 < β₁ * (2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) := by
        constructor <;> intro h <;> linarith
    _ ↔ (2 / κ₂₂ ^ 2 - 1) / (2 / κ₂₂ ^ 2 - 2 / κ₂₁ ^ 2) < β₁ := (div_lt_iff₀ hcoeff).symm

/-! ### 5. Fixed Ecosystem Variance, Ellipse Semi-Axes, and Co-Feasibility Range (Section 4.4) -/

/-- Exact ellipse form (`L1007–1014`) of the total-variance constraint
`β₁ γ₁₁² + β₂ γ₁₂² + β₁ γ₂₁² + β₂ γ₂₂² = Γ_n` with semi-axes `a = √(R / β₂)` and
`b = √(R / β₁)` where `R = Γ_n - β₁ γ₁₁² - β₂ γ₂₂² > 0`. -/
theorem coFeas_ellipse_iff {β₁ β₂ γ₁₁ γ₁₂ γ₂₁ γ₂₂ Γn : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hrem : 0 < Γn - β₁ * γ₁₁ ^ 2 - β₂ * γ₂₂ ^ 2) :
    let R := Γn - β₁ * γ₁₁ ^ 2 - β₂ * γ₂₂ ^ 2
    let a := Real.sqrt (R / β₂)
    let b := Real.sqrt (R / β₁)
    (β₁ * γ₁₁ ^ 2 + β₂ * γ₁₂ ^ 2 + β₁ * γ₂₁ ^ 2 + β₂ * γ₂₂ ^ 2 = Γn ↔
      γ₁₂ ^ 2 / a ^ 2 + γ₂₁ ^ 2 / b ^ 2 = 1) := by
  intro R a b
  have ha_sq : a ^ 2 = R / β₂ := Real.sq_sqrt (div_nonneg hrem.le hβ₂.le)
  have hb_sq : b ^ 2 = R / β₁ := Real.sq_sqrt (div_nonneg hrem.le hβ₁.le)
  rw [ha_sq, hb_sq]
  have h1 : γ₁₂ ^ 2 / (R / β₂) + γ₂₁ ^ 2 / (R / β₁) =
      (β₂ * γ₁₂ ^ 2 + β₁ * γ₂₁ ^ 2) / R := by
    field_simp [hrem.ne', hβ₁.ne', hβ₂.ne']
  rw [h1, div_eq_one_iff_eq hrem.ne']
  constructor <;> intro h <;> linarith

/-- Exact Section 4.4 / Remark 9 co-feasibility characterization (`\label{eq:cond_fea}`,
`L998–1042`): under the global-variance constraint
`β₁ γ₁₁² + β₂ γ₁₂² + β₁ γ₂₁² + β₂ γ₂₂² = Γ_n`, the two community feasibility inequalities
`2 β₁ γ₁₁² + 2 β₂ γ₁₂² < 1` and `2 β₁ γ₂₁² + 2 β₂ γ₂₂² < 1` hold simultaneously iff `γ₂₁²`
satisfies the two-sided bound `(Γ_n - β₂ γ₂₂² - 1 / 2) / β₁ < γ₂₁² < (1 - 2 β₂ γ₂₂²) / (2 β₁)`. -/
theorem coFeas_gamma21_sq_range_iff {β₁ β₂ γ₁₁ γ₁₂ γ₂₁ γ₂₂ Γn : ℝ}
    (hβ₁ : 0 < β₁)
    (hglob : β₁ * γ₁₁ ^ 2 + β₂ * γ₁₂ ^ 2 + β₁ * γ₂₁ ^ 2 + β₂ * γ₂₂ ^ 2 = Γn) :
    (2 * β₁ * γ₁₁ ^ 2 + 2 * β₂ * γ₁₂ ^ 2 < 1 ∧ 2 * β₁ * γ₂₁ ^ 2 + 2 * β₂ * γ₂₂ ^ 2 < 1) ↔
      ((Γn - β₂ * γ₂₂ ^ 2 - 1 / 2) / β₁ < γ₂₁ ^ 2 ∧
        γ₂₁ ^ 2 < (1 - 2 * β₂ * γ₂₂ ^ 2) / (2 * β₁)) := by
  have hc1 : 2 * β₁ * γ₁₁ ^ 2 + 2 * β₂ * γ₁₂ ^ 2 < 1 ↔
      (Γn - β₂ * γ₂₂ ^ 2 - 1 / 2) / β₁ < γ₂₁ ^ 2 := by
    rw [div_lt_iff₀ hβ₁]
    have h2 : 2 * β₁ * γ₁₁ ^ 2 + 2 * β₂ * γ₁₂ ^ 2 =
        2 * (Γn - β₂ * γ₂₂ ^ 2 - β₁ * γ₂₁ ^ 2) := by linarith
    rw [h2]
    constructor <;> intro h <;> linarith
  have hc2 : 2 * β₁ * γ₂₁ ^ 2 + 2 * β₂ * γ₂₂ ^ 2 < 1 ↔
      γ₂₁ ^ 2 < (1 - 2 * β₂ * γ₂₂ ^ 2) / (2 * β₁) := by
    rw [lt_div_iff₀ (mul_pos zero_lt_two hβ₁)]
    constructor <;> intro h <;> linarith
  exact and_congr hc1 hc2

end

end Papers.arxiv_2311_09470

end
