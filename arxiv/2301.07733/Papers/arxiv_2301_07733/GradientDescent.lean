module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v5),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_07733.AsymptoticConvergence
public import Papers.arxiv_2301_07733.CoreTheory
public import Papers.arxiv_2301_07733.NonAsymptotic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gradient Descent with D-Adaptation

Formalization of Gradient Descent with D-Adaptation, its inner-product and direction-norm
specializations, the integral comparison bound for logarithmic adaptive gradient sums, and both
asymptotic and non-asymptotic convergence guarantees in `opt2022.tex`
(`arXiv:2301.07733v5`). All results in this module are proved under standard Lean axioms.

## Main declarations

- **Gradient Descent with D-Adaptation sequences & recurrence API**:
  `Papers.arxiv_2301_07733.gdIterate`, `Papers.arxiv_2301_07733.gdGrad`,
  `Papers.arxiv_2301_07733.gdDir`, `Papers.arxiv_2301_07733.gdDistBound`,
  `Papers.arxiv_2301_07733.gdStepWeight`, `Papers.arxiv_2301_07733.gdDistCand`,
  `Papers.arxiv_2301_07733.gdAvgIterate`, `Papers.arxiv_2301_07733.gdIterate_eq_sub_gdDir`,
  `Papers.arxiv_2301_07733.gdIterate_eq_of_grad_zero`,
  `Papers.arxiv_2301_07733.gdAvgIterate_eq_weighted_avg`.
- **Gradient descent specializations of core D-Adaptation bounds**:
  `Papers.arxiv_2301_07733.gd_weighted_suboptimality_le_sub_inner_general`,
  `Papers.arxiv_2301_07733.gd_weighted_suboptimality_le_sub_inner`,
  `Papers.arxiv_2301_07733.gd_neg_sum_inner_eq`,
  `Papers.arxiv_2301_07733.gd_neg_sum_inner_le`,
  `Papers.arxiv_2301_07733.gdDistBound_le_dist`,
  `Papers.arxiv_2301_07733.norm_gdDir_succ_le`.
- **Integral comparison lemma & logarithmic gradient sum bound**:
  `Papers.arxiv_2301_07733.sum_Icc_mul_antitone_le_integral`,
  `Papers.arxiv_2301_07733.sum_Icc_mul_antitoneOn_Ioi_le_integral`,
  `Papers.arxiv_2301_07733.exists_counterexample_integral_neg_step`,
  `Papers.arxiv_2301_07733.sum_norm_sq_div_add_sum_le_log`.
- **Key weighted regret bound for D-Adapted Gradient Descent**:
  `Papers.arxiv_2301_07733.sum_gdStepWeight_mul_suboptimality_le_two_add_log`,
  `Papers.arxiv_2301_07733.sum_gdStepWeight_mul_suboptimality_le`.
- **Asymptotic and non-asymptotic convergence rates**:
  `Papers.arxiv_2301_07733.exists_gdAvgIterate_suboptimality_le`,
  `Papers.arxiv_2301_07733.gdAvgIterate_suboptimality_isBigO`,
  `Papers.arxiv_2301_07733.exists_gdAvgIterate_suboptimality_isBigO_euclidean`,
  `Papers.arxiv_2301_07733.gdAvgIterate_suboptimality_le_distRatio`,
  `Papers.arxiv_2301_07733.gdAvgIterate_minRatioStep_suboptimality_le`,
  `Papers.arxiv_2301_07733.exists_gdAvgIterate_minRatioStep_suboptimality_le_euclidean`.

## Source correspondence

- `alg:gdalg` (`opt2022.tex:190-193, 204-231`): `gdIterate`, `gdGrad`, `gdStepWeight`, `gdDir`,
  `gdDistCand`, `gdDistBound`, `gdAvgIterate`, `gdIterate_eq_sub_gdDir`,
  `gdIterate_eq_of_grad_zero`, `gdAvgIterate_eq_weighted_avg`.
- `thm:gd-main-thm` (`opt2022.tex:972-976`): `gd_weighted_suboptimality_le_sub_inner_general`,
  `gd_weighted_suboptimality_le_sub_inner`.
- `lem:ip-decomp-gd` (`opt2022.tex:976-982`): `gd_neg_sum_inner_eq`, `gd_neg_sum_inner_le`,
  `gdDistBound_le_dist`.
- `lem:simp-s-bound-gd` (`opt2022.tex:982-986`): `norm_gdDir_succ_le`.
- `lem:integral` (`opt2022.tex:987-993`): `sum_Icc_mul_antitone_le_integral`,
  `sum_Icc_mul_antitoneOn_Ioi_le_integral`, `exists_counterexample_integral_neg_step`.
- `cor:err-corr` (`opt2022.tex:993-1006`): `sum_norm_sq_div_add_sum_le_log`.
- `lem:gd-key` (`opt2022.tex:1008-1029`): `sum_gdStepWeight_mul_suboptimality_le_two_add_log`,
  `sum_gdStepWeight_mul_suboptimality_le`.
- `thm:gd-asym` (`opt2022.tex:195-201, 1033-1061`): `exists_gdAvgIterate_suboptimality_le`,
  `gdAvgIterate_suboptimality_isBigO`, `exists_gdAvgIterate_suboptimality_isBigO_euclidean`.
- Non-asymptotic gradient descent theorem (`opt2022.tex:1065-1094`):
  `gdAvgIterate_suboptimality_le_distRatio`, `gdAvgIterate_minRatioStep_suboptimality_le`,
  `exists_gdAvgIterate_minRatioStep_suboptimality_le_euclidean`.

## Formalization Notes

In `lem:integral` (`opt2022.tex:987-993`, `arXiv:2301.07733v5`), when quoting Lemma 4.13 of
Orabona (2019), the hypothesis `0 ≤ a_k` for all `k` is abbreviated to `0 ≤ a_0`. Without
`0 ≤ a_k` for `1 ≤ k ≤ n`, negative increments can move the partial sums outside `[0, ∞)` and
violate the inequality even for continuous `φ` (`exists_counterexample_integral_neg_step`).
Restoring `0 ≤ a_k` for `k ≤ n` yields `sum_Icc_mul_antitone_le_integral`, and
`sum_Icc_mul_antitoneOn_Ioi_le_integral` covers functions such as `φ(x) = 1 / x` that are
nonincreasing on `(0, ∞)` when `0 < a_0` (`cor:err-corr`).
-/

public section

open Finset Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_07733

/-! ### Gradient Descent with D-Adaptation iterates and recurrence API -/

section GradientDescentAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal state tuple `(x, s, d, sumGradSq, sumWeightedSq)` at step `k` of Gradient Descent
with D-Adaptation, storing `sumGradSq = ∑ i < k, ‖g_i‖ ^ 2` and
`sumWeightedSq = ∑ i < k, λ_i ^ 2 * ‖g_i‖ ^ 2`. -/
private structure GDRecState (E : Type*) where
  x : E
  s : E
  d : ℝ
  sumGradSq : ℝ
  sumWeightedSq : ℝ

private noncomputable def gdRec (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) : ℕ → GDRecState E
  | 0 => ⟨x₀, 0, d₀, 0, 0⟩
  | k + 1 =>
    let st := gdRec g G x₀ d₀ k
    let gₖ := g st.x
    let sumGradSqNext := st.sumGradSq + ‖gₖ‖ ^ 2
    let lamₖ := st.d / Real.sqrt (G ^ 2 + sumGradSqNext)
    let sumWeightedSqNext := st.sumWeightedSq + lamₖ ^ 2 * ‖gₖ‖ ^ 2
    let sNext := st.s + lamₖ • gₖ
    let dHat := (‖sNext‖ ^ 2 - sumWeightedSqNext) / (2 * ‖sNext‖)
    let dNext := max st.d dHat
    let xNext := st.x - lamₖ • gₖ
    ⟨xNext, sNext, dNext, sumGradSqNext, sumWeightedSqNext⟩

private lemma gdRec_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    gdRec g G x₀ d₀ 0 = ⟨x₀, 0, d₀, 0, 0⟩ := rfl

private lemma gdRec_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdRec g G x₀ d₀ (k + 1) =
      let st := gdRec g G x₀ d₀ k
      let gₖ := g st.x
      let sumGradSqNext := st.sumGradSq + ‖gₖ‖ ^ 2
      let lamₖ := st.d / Real.sqrt (G ^ 2 + sumGradSqNext)
      let sumWeightedSqNext := st.sumWeightedSq + lamₖ ^ 2 * ‖gₖ‖ ^ 2
      let sNext := st.s + lamₖ • gₖ
      let dHat := (‖sNext‖ ^ 2 - sumWeightedSqNext) / (2 * ‖sNext‖)
      let dNext := max st.d dHat
      let xNext := st.x - lamₖ • gₖ
      ⟨xNext, sNext, dNext, sumGradSqNext, sumWeightedSqNext⟩ := rfl

private lemma gdRec_sumGradSq (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (gdRec g G x₀ d₀ k).sumGradSq =
      ∑ i ∈ range k, ‖g (gdRec g G x₀ d₀ i).x‖ ^ 2 := by
  induction k with
  | zero => simp [gdRec_zero]
  | succ m ih =>
    change (gdRec g G x₀ d₀ m).sumGradSq + ‖g (gdRec g G x₀ d₀ m).x‖ ^ 2 = _
    rw [ih, sum_range_succ]

/-- Iterate `x_k` of Gradient Descent with D-Adaptation. -/
noncomputable def gdIterate (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (gdRec g G x₀ d₀ k).x

/-- Subgradient `g_k = g (x_k)` evaluated along Gradient Descent with D-Adaptation. -/
noncomputable def gdGrad (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  g (gdIterate g G x₀ d₀ k)

/-- Accumulated weighted gradient sum `s_k` of Gradient Descent with D-Adaptation. -/
noncomputable def gdDir (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (gdRec g G x₀ d₀ k).s

/-- Distance lower-bound estimate `d_k` of Gradient Descent with D-Adaptation. -/
noncomputable def gdDistBound (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (gdRec g G x₀ d₀ k).d

/-- Adaptive step weight `λ_k = d_k / √(G ^ 2 + ∑ i ≤ k, ‖g_i‖ ^ 2)` of Gradient Descent with
D-Adaptation. -/
noncomputable def gdStepWeight (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  gdDistBound g G x₀ d₀ k / Real.sqrt (G ^ 2 + ∑ i ∈ range (k + 1), ‖gdGrad g G x₀ d₀ i‖ ^ 2)

/-- Candidate distance lower bound `dHat_{k+1}` of Gradient Descent with D-Adaptation. -/
noncomputable def gdDistCand (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  distCand (gdDir g G x₀ d₀) (gdGrad g G x₀ d₀) (fun _ ↦ 1) (gdStepWeight g G x₀ d₀) k

/-- Weighted average iterate `xHat_n` returned by Gradient Descent with D-Adaptation, with early
exit at `x₀` when `g x₀ = 0`. -/
noncomputable def gdAvgIterate (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (n : ℕ) : E :=
  by
    classical
    exact if g x₀ = 0 then x₀
    else (∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k)⁻¹ •
      ∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k • gdIterate g G x₀ d₀ k

/-- Definitional unfolding of `gdGrad`. -/
theorem gdGrad_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdGrad g G x₀ d₀ k = g (gdIterate g G x₀ d₀ k) := by
  rw [gdGrad]

/-- Definitional unfolding of `gdStepWeight`. -/
theorem gdStepWeight_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdStepWeight g G x₀ d₀ k =
      gdDistBound g G x₀ d₀ k /
        Real.sqrt (G ^ 2 + ∑ i ∈ range (k + 1), ‖gdGrad g G x₀ d₀ i‖ ^ 2) := by
  rw [gdStepWeight]

/-- Definitional unfolding of `gdDistCand` in terms of `distCand` at unit scale `γ ≡ 1`. -/
theorem gdDistCand_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdDistCand g G x₀ d₀ k =
      distCand (gdDir g G x₀ d₀) (gdGrad g G x₀ d₀) (fun _ ↦ 1) (gdStepWeight g G x₀ d₀) k := by
  rw [gdDistCand]

/-- Explicit quotient formula for `gdDistCand`. -/
theorem gdDistCand_eq (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdDistCand g G x₀ d₀ k =
      (‖gdDir g G x₀ d₀ (k + 1)‖ ^ 2 -
          ∑ i ∈ range (k + 1), gdStepWeight g G x₀ d₀ i ^ 2 * ‖gdGrad g G x₀ d₀ i‖ ^ 2) /
        (2 * ‖gdDir g G x₀ d₀ (k + 1)‖) := by
  rw [gdDistCand_def, distCand_def]
  simp

/-- Definitional unfolding of `gdAvgIterate`. -/
theorem gdAvgIterate_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (n : ℕ) :
    gdAvgIterate g G x₀ d₀ n =
      by
        classical
        exact if g x₀ = 0 then x₀
        else (∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k)⁻¹ •
          ∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k • gdIterate g G x₀ d₀ k := by
  rw [gdAvgIterate]

private lemma gdRec_sumWeightedSq (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (gdRec g G x₀ d₀ k).sumWeightedSq =
      ∑ i ∈ range k, gdStepWeight g G x₀ d₀ i ^ 2 * ‖gdGrad g G x₀ d₀ i‖ ^ 2 := by
  induction k with
  | zero => simp [gdRec_zero]
  | succ m ih =>
    have hlam :
        (gdRec g G x₀ d₀ m).d /
            Real.sqrt (G ^ 2 + ((gdRec g G x₀ d₀ m).sumGradSq + ‖g (gdRec g G x₀ d₀ m).x‖ ^ 2)) =
          gdStepWeight g G x₀ d₀ m := by
      rw [gdStepWeight_def, gdDistBound, gdRec_sumGradSq, ← sum_range_succ]
      rfl
    have hg_eq : g (gdRec g G x₀ d₀ m).x = gdGrad g G x₀ d₀ m := rfl
    change (gdRec g G x₀ d₀ m).sumWeightedSq +
      ((gdRec g G x₀ d₀ m).d /
        Real.sqrt (G ^ 2 + ((gdRec g G x₀ d₀ m).sumGradSq + ‖g (gdRec g G x₀ d₀ m).x‖ ^ 2))) ^ 2 *
        ‖g (gdRec g G x₀ d₀ m).x‖ ^ 2 = _
    rw [ih, hlam, hg_eq, sum_range_succ]

/-- Initial iterate `gdIterate g G x₀ d₀ 0 = x₀`. -/
@[simp]
theorem gdIterate_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    gdIterate g G x₀ d₀ 0 = x₀ := by
  rw [gdIterate, gdRec_zero]

/-- Gradient-descent step update `x_{k+1} = x_k - λ_k • g_k` for `gdIterate`. -/
@[simp]
theorem gdIterate_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdIterate g G x₀ d₀ (k + 1) =
      gdIterate g G x₀ d₀ k - gdStepWeight g G x₀ d₀ k • gdGrad g G x₀ d₀ k := by
  rw [gdIterate, gdRec_succ]
  dsimp only
  rw [gdStepWeight_def, gdDistBound, gdRec_sumGradSq, ← sum_range_succ]
  rfl

/-- Initial direction `gdDir g G x₀ d₀ 0 = 0`. -/
@[simp]
theorem gdDir_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    gdDir g G x₀ d₀ 0 = 0 := by
  rw [gdDir, gdRec_zero]

/-- Direction accumulation `s_{k+1} = s_k + λ_k • g_k` for `gdDir`. -/
@[simp]
theorem gdDir_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdDir g G x₀ d₀ (k + 1) =
      gdDir g G x₀ d₀ k + gdStepWeight g G x₀ d₀ k • gdGrad g G x₀ d₀ k := by
  rw [gdDir, gdRec_succ]
  dsimp only
  rw [gdStepWeight_def, gdDistBound, gdRec_sumGradSq, ← sum_range_succ]
  rfl

/-- Initial distance lower bound `gdDistBound g G x₀ d₀ 0 = d₀`. -/
@[simp]
theorem gdDistBound_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    gdDistBound g G x₀ d₀ 0 = d₀ := by
  rw [gdDistBound, gdRec_zero]

/-- Monotone distance-bound update `d_{k+1} = max d_k dHat_{k+1}` for `gdDistBound`. -/
@[simp]
theorem gdDistBound_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdDistBound g G x₀ d₀ (k + 1) =
      max (gdDistBound g G x₀ d₀ k) (gdDistCand g G x₀ d₀ k) := by
  rw [gdDistCand_eq, gdDistBound, gdRec_succ]
  dsimp only
  congr 2
  have hsum :
      (gdRec g G x₀ d₀ k).sumWeightedSq +
          ((gdRec g G x₀ d₀ k).d /
            Real.sqrt (G ^ 2 +
              ((gdRec g G x₀ d₀ k).sumGradSq + ‖g (gdRec g G x₀ d₀ k).x‖ ^ 2))) ^ 2 *
            ‖g (gdRec g G x₀ d₀ k).x‖ ^ 2 =
        (gdRec g G x₀ d₀ (k + 1)).sumWeightedSq := rfl
  have hs :
      (gdRec g G x₀ d₀ k).s +
          ((gdRec g G x₀ d₀ k).d /
            Real.sqrt (G ^ 2 +
              ((gdRec g G x₀ d₀ k).sumGradSq + ‖g (gdRec g G x₀ d₀ k).x‖ ^ 2))) •
            g (gdRec g G x₀ d₀ k).x =
        gdDir g G x₀ d₀ (k + 1) := rfl
  rw [hsum, gdRec_sumWeightedSq, hs]

/-- **Dual-averaging representation of Gradient Descent with D-Adaptation**: every iterate satisfies
`gdIterate g G x₀ d₀ k = x₀ - gdDir g G x₀ d₀ k`, identifying `gdIterate` with unit-scale
(`γ_k ≡ 1`) weighted dual averaging. -/
theorem gdIterate_eq_sub_gdDir (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdIterate g G x₀ d₀ k = x₀ - gdDir g G x₀ d₀ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [gdIterate_succ, gdDir_succ, ih]
    abel

/-- One-step monotonicity `d_k ≤ d_{k+1}` of `gdDistBound`. -/
theorem gdDistBound_le_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    gdDistBound g G x₀ d₀ k ≤ gdDistBound g G x₀ d₀ (k + 1) := by
  rw [gdDistBound_succ]
  exact le_max_left _ _

/-- Monotonicity of `gdDistBound`. -/
theorem gdDistBound_mono (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    Monotone (gdDistBound g G x₀ d₀) :=
  monotone_nat_of_le_succ (gdDistBound_le_succ g G x₀ d₀)

/-- Nonnegativity of `gdDistBound` whenever `0 ≤ d₀`. -/
theorem gdDistBound_nonneg (g : E → E) (G : ℝ) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (k : ℕ) :
    0 ≤ gdDistBound g G x₀ d₀ k :=
  hd₀.trans (gdDistBound_mono g G x₀ d₀ (Nat.zero_le k))

/-- Strict positivity of `gdDistBound` whenever `0 < d₀`. -/
theorem gdDistBound_pos (g : E → E) (G : ℝ) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) (k : ℕ) :
    0 < gdDistBound g G x₀ d₀ k :=
  lt_of_lt_of_le hd₀ (gdDistBound_mono g G x₀ d₀ (Nat.zero_le k))

/-- Nonnegativity of `gdStepWeight` whenever `0 ≤ d₀`. -/
theorem gdStepWeight_nonneg (g : E → E) (G : ℝ) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (k : ℕ) :
    0 ≤ gdStepWeight g G x₀ d₀ k := by
  rw [gdStepWeight_def]
  exact div_nonneg (gdDistBound_nonneg g G x₀ hd₀ k) (Real.sqrt_nonneg _)

/-- Strict positivity of `gdStepWeight` whenever `0 < d₀` and `0 < G`. -/
theorem gdStepWeight_pos (g : E → E) {G : ℝ} (hG : 0 < G) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (k : ℕ) :
    0 < gdStepWeight g G x₀ d₀ k := by
  rw [gdStepWeight_def]
  have hsum_nn : 0 ≤ ∑ i ∈ range (k + 1), ‖gdGrad g G x₀ d₀ i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  exact div_pos (gdDistBound_pos g G x₀ hd₀ k) (Real.sqrt_pos.mpr (by positivity))

/-- When `g x₀ = 0`, every iterate `gdIterate g G x₀ d₀ k` remains at `x₀`. -/
theorem gdIterate_eq_of_grad_zero {g : E → E} (G : ℝ) {x₀ : E} (d₀ : ℝ)
    (hg₀ : g x₀ = 0) (k : ℕ) :
    gdIterate g G x₀ d₀ k = x₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [gdIterate_succ, gdGrad_def, ih, hg₀, smul_zero, sub_zero]

/-- **Consistency of the early-exit rule**: when `0 < d₀` and `0 < G`, `gdAvgIterate` agrees
identically with the normalized `gdStepWeight`-weighted average of `gdIterate` for all `n`
(including when `g x₀ = 0`). -/
theorem gdAvgIterate_eq_weighted_avg (g : E → E) {G : ℝ} (hG : 0 < G) (x₀ : E) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) :
    gdAvgIterate g G x₀ d₀ n =
      (∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k)⁻¹ •
        ∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k • gdIterate g G x₀ d₀ k := by
  classical
  rw [gdAvgIterate_def]
  split_ifs with hg₀
  · have hsum_pos : 0 < ∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k :=
      sum_pos (fun k _ ↦ gdStepWeight_pos g hG x₀ hd₀ k) nonempty_range_add_one
    have hconst :
        ∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k • gdIterate g G x₀ d₀ k =
          (∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k) • x₀ := by
      rw [sum_smul]
      exact sum_congr rfl fun k _ ↦ by rw [gdIterate_eq_of_grad_zero G d₀ hg₀ k]
    rw [hconst, smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
  · rfl

/-- At horizon `n = 0` with `0 < d₀` and `0 < G`, `gdAvgIterate` equals `x₀`. -/
theorem gdAvgIterate_zero (g : E → E) {G : ℝ} (hG : 0 < G) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    gdAvgIterate g G x₀ d₀ 0 = x₀ := by
  rw [gdAvgIterate_eq_weighted_avg g hG x₀ hd₀ 0, sum_range_one, sum_range_one, gdIterate_zero,
    smul_smul, inv_mul_cancel₀ (gdStepWeight_pos g hG x₀ hd₀ 0).ne', one_smul]

end GradientDescentAlgorithm

/-! ### Gradient descent inner-product and direction-norm specializations -/

section GradientDescentSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General gradient-descent iterate identity `x k = x₀ - s k` from `s 0 = 0`,
`s (k + 1) = s k + lam k • g k`, `x 0 = x₀`, and `x (k + 1) = x k - lam k • g k`. -/
private lemma iterate_eq_sub_dir {x s g : ℕ → E} {lam : ℕ → ℝ} {x₀ : E}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx0 : x 0 = x₀) (hx : ∀ k, x (k + 1) = x k - lam k • g k) (k : ℕ) :
    x k = x₀ - s k := by
  induction k with
  | zero => simp [hx0, hs0]
  | succ m ih =>
    rw [hx m, hs m, ih]
    abel

/-- Telescoping representation `s (n + 1) = ∑ k ≤ n, lam k • g k`. -/
private lemma dir_eq_sum_lam_smul {s g : ℕ → E} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    s (n + 1) = ∑ k ∈ range (n + 1), lam k • g k := by
  induction n with
  | zero => simp [hs 0, hs0]
  | succ m ih => rw [hs (m + 1), sum_range_succ, ih]

/-- **Weighted suboptimality bound for general gradient-descent iterates**: if `s 0 = 0`,
`s (k + 1) = s k + lam k • g k`, `x 0 = x₀`, `x (k + 1) = x k - lam k • g k`,
`g k ∈ hilbertSubdiff f (x k)`, and `0 ≤ lam k`, then
`∑ k ≤ n, lam k * (f (x k) - f xStar)
  ≤ ‖s (n + 1)‖ * ‖x₀ - xStar‖ - ∑ k ≤ n, lam k * ⟪g k, s k⟫_ℝ`. -/
theorem gd_weighted_suboptimality_le_sub_inner_general
    {f : E → ℝ} {x s g : ℕ → E} {lam : ℕ → ℝ} {x₀ xStar : E}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx0 : x 0 = x₀) (hx : ∀ k, x (k + 1) = x k - lam k • g k)
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k) (n : ℕ) :
    ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
      ‖s (n + 1)‖ * ‖x₀ - xStar‖ - ∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ := by
  have hx_eq : ∀ k, x k = x₀ - s k := iterate_eq_sub_dir hs0 hs hx0 hx
  have hsub :
      ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
        ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ := by
    refine sum_le_sum fun k _ ↦ ?_
    have hk := Optimization.mem_hilbertSubdiff_iff.mp (hg k) xStar
    have hneg : f (x k) - f xStar ≤ ⟪g k, x k - xStar⟫_ℝ := by
      have hsub_inner : ⟪g k, xStar - x k⟫_ℝ = -⟪g k, x k - xStar⟫_ℝ := by
        rw [← neg_sub (x k) xStar, inner_neg_right]
      linarith
    exact mul_le_mul_of_nonneg_left hneg (hlam k)
  have hsplit :
      ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ =
        ⟪s (n + 1), x₀ - xStar⟫_ℝ - ∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ := by
    rw [dir_eq_sum_lam_smul hs0 hs n, sum_inner]
    have hterm :
        ∀ k ∈ range (n + 1),
          lam k * ⟪g k, x k - xStar⟫_ℝ =
            ⟪lam k • g k, x₀ - xStar⟫_ℝ - lam k * ⟪g k, s k⟫_ℝ := by
      intro k _
      rw [hx_eq k, show x₀ - s k - xStar = (x₀ - xStar) - s k by abel,
        inner_sub_right, real_inner_smul_left]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib]
  have hcs : ⟪s (n + 1), x₀ - xStar⟫_ℝ ≤ ‖s (n + 1)‖ * ‖x₀ - xStar‖ :=
    real_inner_le_norm (s (n + 1)) (x₀ - xStar)
  linarith

/-- **Weighted suboptimality bound for Gradient Descent with D-Adaptation**: along the iterates of
Gradient Descent with D-Adaptation for `0 ≤ d₀`,
`∑ k ≤ n, λ_k * (f (x_k) - f xStar)
  ≤ ‖s_{n+1}‖ * ‖x₀ - xStar‖ - ∑ k ≤ n, λ_k * ⟪g_k, s_k⟫_ℝ`. -/
theorem gd_weighted_suboptimality_le_sub_inner
    {f : E → ℝ} {g : E → E} (G : ℝ) {x₀ xStar : E} {d₀ : ℝ}
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀ : 0 ≤ d₀) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        gdStepWeight g G x₀ d₀ k * (f (gdIterate g G x₀ d₀ k) - f xStar) ≤
      ‖gdDir g G x₀ d₀ (n + 1)‖ * ‖x₀ - xStar‖ -
        ∑ k ∈ range (n + 1),
          gdStepWeight g G x₀ d₀ k * ⟪gdGrad g G x₀ d₀ k, gdDir g G x₀ d₀ k⟫_ℝ :=
  gd_weighted_suboptimality_le_sub_inner_general
    (gdDir_zero g G x₀ d₀) (gdDir_succ g G x₀ d₀)
    (gdIterate_zero g G x₀ d₀) (gdIterate_succ g G x₀ d₀)
    (fun k ↦ hg (gdIterate g G x₀ d₀ k))
    (gdStepWeight_nonneg g G x₀ hd₀) n

/-- **Gradient-descent inner-product decomposition identity**: for any sequence satisfying
`s 0 = 0` and `s (k + 1) = s k + lam k • g k`,
`-(∑ k ≤ n, lam k * ⟪g k, s k⟫_ℝ)
  = (1 / 2) * ∑ k ≤ n, lam k ^ 2 * ‖g k‖ ^ 2 - (1 / 2) * ‖s (n + 1)‖ ^ 2`. -/
theorem gd_neg_sum_inner_eq {s g : ℕ → E} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    -(∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ) =
      (1 / 2 : ℝ) * (∑ k ∈ range (n + 1), lam k ^ 2 * ‖g k‖ ^ 2) -
        (1 / 2 : ℝ) * ‖s (n + 1)‖ ^ 2 := by
  have h := inner_sum_eq_of_const_step (γc := (1 : ℝ)) hs0 hs n
  linarith

/-- **Gradient-descent inner-product upper bound**: for any sequence satisfying `s 0 = 0` and
`s (k + 1) = s k + lam k • g k`,
`-(∑ k ≤ n, lam k * ⟪g k, s k⟫_ℝ) ≤ (1 / 2) * ∑ k ≤ n, lam k ^ 2 * ‖g k‖ ^ 2`. -/
theorem gd_neg_sum_inner_le {s g : ℕ → E} {lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    -(∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ) ≤
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), lam k ^ 2 * ‖g k‖ ^ 2 := by
  rw [gd_neg_sum_inner_eq hs0 hs n]
  linarith [sq_nonneg ‖s (n + 1)‖]

/-- **Distance lower bound for Gradient Descent with D-Adaptation**: when `xStar` minimizes `f`,
`g` selects Hilbert subgradients of `f`, `0 ≤ d₀`, and `d₀ ≤ ‖x₀ - xStar‖`, every adapted estimate
satisfies `gdDistBound g G x₀ d₀ k ≤ ‖x₀ - xStar‖`. -/
theorem gdDistBound_le_dist {f : E → ℝ} {g : E → E} (G : ℝ) {x₀ xStar : E} {d₀ : ℝ}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_nn : 0 ≤ d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (k : ℕ) :
    gdDistBound g G x₀ d₀ k ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => rw [gdDistBound_zero]; exact hd₀
  | succ m ih =>
    rw [gdDistBound_succ]
    refine max_le ih ?_
    rw [gdDistCand_def]
    exact distCand_le_dist hmin (gdDir_zero g G x₀ d₀) (gdDir_succ g G x₀ d₀)
      (fun j ↦ by simp [gdIterate_eq_sub_gdDir])
      (fun j ↦ hg (gdIterate g G x₀ d₀ j))
      (gdStepWeight_nonneg g G x₀ hd₀_nn)
      (fun _ ↦ le_rfl) m

/-- **Direction norm bound for Gradient Descent with D-Adaptation**: whenever `0 < d₀`,
`‖s_{n+1}‖ ≤ 2 * d_{n+1} + (∑ k ≤ n, λ_k ^ 2 * ‖g_k‖ ^ 2) / (2 * d_{n+1})`. -/
theorem norm_gdDir_succ_le (g : E → E) (G : ℝ) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) (n : ℕ) :
    ‖gdDir g G x₀ d₀ (n + 1)‖ ≤
      2 * gdDistBound g G x₀ d₀ (n + 1) +
        (∑ k ∈ range (n + 1), gdStepWeight g G x₀ d₀ k ^ 2 * ‖gdGrad g G x₀ d₀ k‖ ^ 2) /
          (2 * gdDistBound g G x₀ d₀ (n + 1)) := by
  have hd_pos : 0 < gdDistBound g G x₀ d₀ (n + 1) := gdDistBound_pos g G x₀ hd₀ (n + 1)
  have hdCand :
      distCand (gdDir g G x₀ d₀) (gdGrad g G x₀ d₀) (fun _ ↦ 1)
          (gdStepWeight g G x₀ d₀) n ≤
        gdDistBound g G x₀ d₀ (n + 1) := by
    rw [← gdDistCand_def, gdDistBound_succ]
    exact le_max_right _ _
  have h := norm_direction_succ_le (s := gdDir g G x₀ d₀) (g := gdGrad g G x₀ d₀)
    (γ := fun _ ↦ (1 : ℝ)) (lam := gdStepWeight g G x₀ d₀) n
    hd_pos zero_lt_one (fun _ _ ↦ zero_le_one) hdCand
  simpa using h

end GradientDescentSpecializations

/-! ### Integral comparison bound and logarithmic gradient sum inequality -/

section IntegralAndLogSum

/-- Core integral comparison on `Set.Ici (a 0)` for any sequence `a` with `0 ≤ a k` for
`1 ≤ k ≤ n`. -/
private lemma sum_Icc_mul_antitoneOn_Ici_a0_le_integral {a : ℕ → ℝ} {φ : ℝ → ℝ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ a k)
    (hφ : AntitoneOn φ (Set.Ici (a 0))) :
    ∑ k ∈ Finset.Icc 1 n, a k * φ (∑ i ∈ range (k + 1), a i) ≤
      ∫ x in a 0..(∑ k ∈ range (n + 1), a k), φ x := by
  induction n with
  | zero =>
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hempty, sum_empty, sum_range_one, intervalIntegral.integral_same]
  | succ m ih =>
    set S : ℕ → ℝ := fun r ↦ ∑ i ∈ range (r + 1), a i
    have ha_prev : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k := fun k hk1 hkm ↦
      ha k hk1 (Nat.le_succ_of_le hkm)
    have hih : ∑ k ∈ Finset.Icc 1 m, a k * φ (S k) ≤ ∫ x in a 0..S m, φ x := ih ha_prev
    have ha_ge : ∀ r ≤ m + 1, a 0 ≤ S r := by
      intro r hr
      induction r with
      | zero => simp [S]
      | succ j ihj =>
        have hj_le : j ≤ m + 1 := Nat.le_of_succ_le hr
        have haj_nn : 0 ≤ a (j + 1) := ha (j + 1) (Nat.succ_pos j) hr
        dsimp [S] at ihj ⊢
        rw [sum_range_succ]
        linarith [ihj hj_le]
    have ha_m1_nn : 0 ≤ a (m + 1) := ha (m + 1) (Nat.succ_pos m) le_rfl
    have hSm_ge : a 0 ≤ S m := ha_ge m (Nat.le_succ m)
    have hSm1_eq : S (m + 1) = S m + a (m + 1) := sum_range_succ a (m + 1)
    have hSm_le : S m ≤ S (m + 1) := by linarith
    have hint1 : IntervalIntegrable φ volume (a 0) (S m) := by
      refine (hφ.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hSm_ge]
      intro x hx
      exact hx.1
    have hint2 : IntervalIntegrable φ volume (S m) (S (m + 1)) := by
      refine (hφ.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hSm_le]
      intro x hx
      exact hSm_ge.trans hx.1
    have hstep : a (m + 1) * φ (S (m + 1)) ≤ ∫ x in S m..S (m + 1), φ x := by
      have hconst :
          ∫ _x in S m..S (m + 1), φ (S (m + 1)) = a (m + 1) * φ (S (m + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hSm1_eq]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hSm_le intervalIntegrable_const hint2 ?_
      intro x hx
      exact hφ (hSm_ge.trans hx.1) (hSm_ge.trans hSm_le) hx.2
    have hIcc_succ :
        ∑ k ∈ Finset.Icc 1 (m + 1), a k * φ (S k) =
          (∑ k ∈ Finset.Icc 1 m, a k * φ (S k)) + a (m + 1) * φ (S (m + 1)) := by
      have hdisj : Disjoint (Finset.Icc 1 m) {m + 1} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
      have hunion : Finset.Icc 1 (m + 1) = Finset.Icc 1 m ∪ {m + 1} := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      rw [hunion, sum_union hdisj, sum_singleton]
    change ∑ k ∈ Finset.Icc 1 (m + 1), a k * φ (S k) ≤ ∫ x in a 0..S (m + 1), φ x
    rw [hIcc_succ, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    exact add_le_add hih hstep

/-- **Integral comparison bound on `[0, ∞)`**: for any sequence `a` with `0 ≤ a k` for `k ≤ n` and
any function `φ` that is nonincreasing on `[0, ∞)`,
`∑ k ∈ Icc 1 n, a k * φ (∑ i ≤ k, a i) ≤ ∫ x in a 0..(∑ k ≤ n, a k), φ x`. -/
theorem sum_Icc_mul_antitone_le_integral {a : ℕ → ℝ} {φ : ℝ → ℝ} {n : ℕ}
    (ha : ∀ k ≤ n, 0 ≤ a k)
    (hφ : AntitoneOn φ (Set.Ici 0)) :
    ∑ k ∈ Finset.Icc 1 n, a k * φ (∑ i ∈ range (k + 1), a i) ≤
      ∫ x in a 0..(∑ k ∈ range (n + 1), a k), φ x := by
  have ha0 : 0 ≤ a 0 := ha 0 (Nat.zero_le n)
  exact sum_Icc_mul_antitoneOn_Ici_a0_le_integral
    (fun k _ hkn ↦ ha k hkn)
    (hφ.mono fun x (hx : a 0 ≤ x) ↦ ha0.trans hx)

/-- **Integral comparison bound on `(0, ∞)`**: for any sequence `a` with `0 < a 0` and `0 ≤ a k`
for `k ≤ n` and any function `φ` that is nonincreasing on `(0, ∞)`,
`∑ k ∈ Icc 1 n, a k * φ (∑ i ≤ k, a i) ≤ ∫ x in a 0..(∑ k ≤ n, a k), φ x`. -/
theorem sum_Icc_mul_antitoneOn_Ioi_le_integral {a : ℕ → ℝ} {φ : ℝ → ℝ} {n : ℕ}
    (ha0 : 0 < a 0) (ha : ∀ k ≤ n, 0 ≤ a k)
    (hφ : AntitoneOn φ (Set.Ioi 0)) :
    ∑ k ∈ Finset.Icc 1 n, a k * φ (∑ i ∈ range (k + 1), a i) ≤
      ∫ x in a 0..(∑ k ∈ range (n + 1), a k), φ x :=
  sum_Icc_mul_antitoneOn_Ici_a0_le_integral
    (fun k _ hkn ↦ ha k hkn)
    (hφ.mono fun x (hx : a 0 ≤ x) ↦ lt_of_lt_of_le ha0 hx)

/-- **Counterexample to the integral comparison inequality without step nonnegativity**: for
`n = 1`, `a 0 = 0`, `a 1 = -1`, and the continuous function `φ x = min 0 x` (which is constant `0`,
hence nonincreasing, on `[0, ∞)`), `0 ≤ a 0` holds, yet
`∫ x in a 0..(a 0 + a 1), φ x = 1 / 2 < 1 = ∑ k ∈ Icc 1 1, a k * φ (∑ i ≤ k, a i)`. -/
theorem exists_counterexample_integral_neg_step :
    ∃ (a : ℕ → ℝ) (φ : ℝ → ℝ) (n : ℕ),
      0 ≤ a 0 ∧
      Continuous φ ∧
      AntitoneOn φ (Set.Ici 0) ∧
      (∫ x in a 0..(∑ k ∈ range (n + 1), a k), φ x) <
        ∑ k ∈ Finset.Icc 1 n, a k * φ (∑ i ∈ range (k + 1), a i) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -1
  let φ : ℝ → ℝ := fun x ↦ min 0 x
  refine ⟨a, φ, 1, by simp [a], continuous_const.min continuous_id, ?_, ?_⟩
  · intro x hx y hy _
    simp [φ, min_eq_left (Set.mem_Ici.mp hx), min_eq_left (Set.mem_Ici.mp hy)]
  · have hsum_a : ∑ k ∈ range 2, a k = -1 := by
      rw [sum_range_succ, sum_range_one]
      norm_num [a]
    have hlhs : (∫ x in a 0..(∑ k ∈ range 2, a k), φ x) = 1 / 2 := by
      rw [hsum_a, show a 0 = 0 by simp [a], intervalIntegral.integral_symm]
      have hcongr : (∫ x in (-1 : ℝ)..0, φ x) = ∫ x in (-1 : ℝ)..0, x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        exact min_eq_right hx.2
      rw [hcongr, integral_id]
      norm_num
    have hrhs : ∑ k ∈ Finset.Icc 1 1, a k * φ (∑ i ∈ range (k + 1), a i) = 1 := by
      rw [Finset.Icc_self, sum_singleton, hsum_a]
      norm_num [a, φ]
    rw [hlhs, hrhs]
    norm_num

/-- **Logarithmic adaptive gradient-norm sum bound**: for any vectors `g 0, ..., g n` satisfying
`‖g k‖ ≤ G` for all `k ≤ n`,
`∑ k ≤ n, ‖g k‖ ^ 2 / (G ^ 2 + ∑ i ≤ k, ‖g i‖ ^ 2) ≤ Real.log ((n : ℝ) + 2)`. -/
theorem sum_norm_sq_div_add_sum_le_log {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → E} {G : ℝ} {n : ℕ}
    (hg : ∀ k ≤ n, ‖g k‖ ≤ G) :
    ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 / (G ^ 2 + ∑ i ∈ range (k + 1), ‖g i‖ ^ 2) ≤
      Real.log ((n : ℝ) + 2) := by
  have hG_nn : 0 ≤ G := (norm_nonneg (g 0)).trans (hg 0 (Nat.zero_le n))
  rcases eq_or_lt_of_le hG_nn with rfl | hG_pos
  · have hzero :
        ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 / ((0 : ℝ) ^ 2 + ∑ i ∈ range (k + 1), ‖g i‖ ^ 2) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hgk_zero : ‖g k‖ = 0 := le_antisymm (hg k hk_le) (norm_nonneg _)
      simp [hgk_zero]
    rw [hzero]
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · let a : ℕ → ℝ := fun k ↦ match k with
      | 0 => G ^ 2
      | j + 1 => ‖g j‖ ^ 2
    have ha0 : 0 < a 0 := by dsimp [a]; positivity
    have ha_nn : ∀ k ≤ n + 1, 0 ≤ a k := by
      intro k _
      cases k <;> dsimp [a] <;> positivity
    have hφ_anti : AntitoneOn (fun x : ℝ ↦ 1 / x) (Set.Ioi 0) :=
      fun x hx y _ hxy ↦ one_div_le_one_div_of_le hx hxy
    have hint := sum_Icc_mul_antitoneOn_Ioi_le_integral (a := a) (φ := fun x ↦ 1 / x)
      (n := n + 1) ha0 ha_nn hφ_anti
    have hpartial : ∀ k, ∑ i ∈ range (k + 2), a i = G ^ 2 + ∑ i ∈ range (k + 1), ‖g i‖ ^ 2 := by
      intro k
      rw [sum_range_succ' a (k + 1)]
      dsimp [a]
      ring
    have hlhs :
        ∑ k ∈ Finset.Icc 1 (n + 1), a k * (1 / ∑ i ∈ range (k + 1), a i) =
          ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 / (G ^ 2 + ∑ i ∈ range (k + 1), ‖g i‖ ^ 2) := by
      have hbij : Finset.Icc 1 (n + 1) = (range (n + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hm1, hmn⟩
          exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hbij, sum_map]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, hpartial k]
      dsimp [a]
      ring
    rw [hlhs, hpartial n] at hint
    have htot_pos : 0 < G ^ 2 + ∑ i ∈ range (n + 1), ‖g i‖ ^ 2 := by
      have hsum_nn : 0 ≤ ∑ i ∈ range (n + 1), ‖g i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hint_eq :
        (∫ x : ℝ in a 0..(G ^ 2 + ∑ i ∈ range (n + 1), ‖g i‖ ^ 2), 1 / x) =
          Real.log ((G ^ 2 + ∑ i ∈ range (n + 1), ‖g i‖ ^ 2) / G ^ 2) := by
      dsimp [a]
      exact integral_one_div_of_pos (sq_pos_of_pos hG_pos) htot_pos
    rw [hint_eq] at hint
    have hsum_le : ∑ i ∈ range (n + 1), ‖g i‖ ^ 2 ≤ ((n : ℝ) + 1) * G ^ 2 := by
      have h1 : ∑ i ∈ range (n + 1), ‖g i‖ ^ 2 ≤ ∑ _i ∈ range (n + 1), G ^ 2 :=
        sum_le_sum fun i hi ↦ by
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          nlinarith [norm_nonneg (g i), hg i hi_le]
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hdiv_pos : 0 < (G ^ 2 + ∑ i ∈ range (n + 1), ‖g i‖ ^ 2) / G ^ 2 :=
      div_pos htot_pos (sq_pos_of_pos hG_pos)
    have hdiv_le : (G ^ 2 + ∑ i ∈ range (n + 1), ‖g i‖ ^ 2) / G ^ 2 ≤ (n : ℝ) + 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hG_pos)]
      linarith
    exact hint.trans (Real.log_le_log hdiv_pos hdiv_le)

end IntegralAndLogSum

/-! ### Key weighted regret bound for D-Adapted Gradient Descent -/

section KeyRegretBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Refined weighted regret bound for Gradient Descent with D-Adaptation**: for a `G`-Lipschitz
function `f` with minimizer `xStar`, Hilbert subgradient selector `g`, and `0 < d₀ ≤ ‖x₀ - xStar‖`,
`∑ k ≤ n, λ_k * (f (x_k) - f xStar) ≤ d_{n+1} * ‖x₀ - xStar‖ * (2 + Real.log ((n : ℝ) + 2))`. -/
theorem sum_gdStepWeight_mul_suboptimality_le_two_add_log
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hlip : LipschitzWith G f) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        gdStepWeight g (G : ℝ) x₀ d₀ k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar) ≤
      gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ * (2 + Real.log ((n : ℝ) + 2)) := by
  set d := gdDistBound g (G : ℝ) x₀ d₀
  set lam := gdStepWeight g (G : ℝ) x₀ d₀
  set gk := gdGrad g (G : ℝ) x₀ d₀
  set s := gdDir g (G : ℝ) x₀ d₀
  set D := ‖x₀ - xStar‖
  have hmain := gd_weighted_suboptimality_le_sub_inner (f := f) (g := g) (G : ℝ) (x₀ := x₀)
    (xStar := xStar) hg hd₀_pos.le n
  have hip := gd_neg_sum_inner_le (gdDir_zero g (G : ℝ) x₀ d₀) (gdDir_succ g (G : ℝ) x₀ d₀) n
  have hdir := norm_gdDir_succ_le g (G : ℝ) x₀ hd₀_pos n
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hdNext_pos : 0 < d (n + 1) := gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (n + 1)
  have hd_le_D : d (n + 1) ≤ D := gdDistBound_le_dist (G : ℝ) hmin hg hd₀_pos.le hd₀ (n + 1)
  set S_lam : ℝ := ∑ k ∈ range (n + 1), lam k ^ 2 * ‖gk k‖ ^ 2
  have hstep1 :
      ∑ k ∈ range (n + 1), lam k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar) ≤
        (2 * d (n + 1) + S_lam / (2 * d (n + 1))) * D + (1 / 2 : ℝ) * S_lam := by
    have hmul_D : ‖s (n + 1)‖ * D ≤ (2 * d (n + 1) + S_lam / (2 * d (n + 1))) * D :=
      mul_le_mul_of_nonneg_right hdir hD_nn
    linarith
  have hgk_le : ∀ k ≤ n, ‖gk k‖ ≤ (G : ℝ) := fun k _ ↦ by
    rw [show gk k = gdGrad g (G : ℝ) x₀ d₀ k from rfl, gdGrad_def]
    exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
  have hSlam_le : S_lam ≤ d (n + 1) ^ 2 * Real.log ((n : ℝ) + 2) := by
    have hterm_le :
        S_lam ≤
          d (n + 1) ^ 2 *
            ∑ k ∈ range (n + 1),
              ‖gk k‖ ^ 2 / ((G : ℝ) ^ 2 + ∑ i ∈ range (k + 1), ‖gk i‖ ^ 2) := by
      dsimp [S_lam]
      rw [mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      have hdk_le : d k ≤ d (n + 1) := gdDistBound_mono g (G : ℝ) x₀ d₀ hk_le
      have hdk_nn : 0 ≤ d k := gdDistBound_nonneg g (G : ℝ) x₀ hd₀_pos.le k
      have hdk_sq : d k ^ 2 ≤ d (n + 1) ^ 2 := by nlinarith
      set A : ℝ := (G : ℝ) ^ 2 + ∑ i ∈ range (k + 1), ‖gk i‖ ^ 2
      have hA_nn : 0 ≤ A := by
        dsimp [A]
        have hsum_nn : 0 ≤ ∑ i ∈ range (k + 1), ‖gk i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity
      have hlam_sq : lam k ^ 2 = d k ^ 2 / A := by
        rw [show lam k = gdStepWeight g (G : ℝ) x₀ d₀ k from rfl, gdStepWeight_def, div_pow,
          Real.sq_sqrt hA_nn]
      rw [hlam_sq]
      calc (d k ^ 2 / A) * ‖gk k‖ ^ 2
          = d k ^ 2 * (‖gk k‖ ^ 2 / A) := by ring
        _ ≤ d (n + 1) ^ 2 * (‖gk k‖ ^ 2 / A) :=
            mul_le_mul_of_nonneg_right hdk_sq (div_nonneg (sq_nonneg _) hA_nn)
    exact hterm_le.trans
      (mul_le_mul_of_nonneg_left (sum_norm_sq_div_add_sum_le_log hgk_le) (sq_nonneg _))
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcoeff_nn : 0 ≤ D / (2 * d (n + 1)) + (1 / 2 : ℝ) := by positivity
  have hrew :
      (2 * d (n + 1) + S_lam / (2 * d (n + 1))) * D + (1 / 2 : ℝ) * S_lam =
        2 * d (n + 1) * D + (D / (2 * d (n + 1)) + (1 / 2 : ℝ)) * S_lam := by
    ring
  have hstep2 :
      2 * d (n + 1) * D + (D / (2 * d (n + 1)) + (1 / 2 : ℝ)) * S_lam ≤
        2 * d (n + 1) * D +
          (D / (2 * d (n + 1)) + (1 / 2 : ℝ)) * (d (n + 1) ^ 2 * Real.log ((n : ℝ) + 2)) := by
    linarith [mul_le_mul_of_nonneg_left hSlam_le hcoeff_nn]
  have hsimp :
      (D / (2 * d (n + 1)) + (1 / 2 : ℝ)) * (d (n + 1) ^ 2 * Real.log ((n : ℝ) + 2)) =
        (1 / 2 : ℝ) * d (n + 1) * (D + d (n + 1)) * Real.log ((n : ℝ) + 2) := by
    field_simp [hdNext_pos.ne']
  have hstep3 :
      (1 / 2 : ℝ) * d (n + 1) * (D + d (n + 1)) * Real.log ((n : ℝ) + 2) ≤
        d (n + 1) * D * Real.log ((n : ℝ) + 2) := by
    have hD_add : (1 / 2 : ℝ) * d (n + 1) * (D + d (n + 1)) ≤ d (n + 1) * D := by nlinarith
    exact mul_le_mul_of_nonneg_right hD_add hlog_nn
  linarith

/-- **Key weighted regret bound for Gradient Descent with D-Adaptation**: for a `G`-Lipschitz
function `f` with minimizer `xStar`, Hilbert subgradient selector `g`, and `0 < d₀ ≤ ‖x₀ - xStar‖`,
`∑ k ≤ n, λ_k * (f (x_k) - f xStar) ≤ 4 * d_{n+1} * ‖x₀ - xStar‖ * Real.log ((n : ℝ) + 2)`
for every `n : ℕ`. -/
theorem sum_gdStepWeight_mul_suboptimality_le
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hlip : LipschitzWith G f) (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        gdStepWeight g (G : ℝ) x₀ d₀ k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar) ≤
      4 * gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ * Real.log ((n : ℝ) + 2) := by
  have htight := sum_gdStepWeight_mul_suboptimality_le_two_add_log hlip hmin hg hd₀_pos hd₀ n
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htwo_add_le : 2 + Real.log ((n : ℝ) + 2) ≤ 4 * Real.log ((n : ℝ) + 2) := by linarith
  have hfac_nn : 0 ≤ gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ :=
    mul_nonneg (gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (n + 1)).le (norm_nonneg _)
  calc ∑ k ∈ range (n + 1),
          gdStepWeight g (G : ℝ) x₀ d₀ k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar)
      ≤ gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ * (2 + Real.log ((n : ℝ) + 2)) := htight
    _ ≤ gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ * (4 * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left htwo_add_le hfac_nn
    _ = 4 * gdDistBound g (G : ℝ) x₀ d₀ (n + 1) * ‖x₀ - xStar‖ * Real.log ((n : ℝ) + 2) := by ring

end KeyRegretBound

/-! ### Asymptotic and non-asymptotic convergence of Gradient Descent with D-Adaptation -/

section ConvergenceTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound `(∑ k ≤ m, d_k) / (G * √(m + 2)) ≤ ∑ k ≤ m, λ_k` when `0 < G` and `0 ≤ d₀`. -/
private lemma sum_gdStepWeight_ge
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} (x₀ : E) {d₀ : ℝ}
    (hlip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_nn : 0 ≤ d₀) (m : ℕ) :
    (∑ k ∈ range (m + 1), gdDistBound g (G : ℝ) x₀ d₀ k) /
        ((G : ℝ) * Real.sqrt ((m : ℝ) + 2)) ≤
      ∑ k ∈ range (m + 1), gdStepWeight g (G : ℝ) x₀ d₀ k := by
  rw [sum_div]
  refine sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hdk_nn : 0 ≤ gdDistBound g (G : ℝ) x₀ d₀ k :=
    gdDistBound_nonneg g (G : ℝ) x₀ hd₀_nn k
  set A : ℝ := (G : ℝ) ^ 2 + ∑ i ∈ range (k + 1), ‖gdGrad g (G : ℝ) x₀ d₀ i‖ ^ 2
  have hsum_nn : 0 ≤ ∑ i ∈ range (k + 1), ‖gdGrad g (G : ℝ) x₀ d₀ i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hsum_le : ∑ i ∈ range (k + 1), ‖gdGrad g (G : ℝ) x₀ d₀ i‖ ^ 2 ≤
      ((k : ℝ) + 1) * (G : ℝ) ^ 2 := by
    have h1 :
        ∑ i ∈ range (k + 1), ‖gdGrad g (G : ℝ) x₀ d₀ i‖ ^ 2 ≤
          ∑ _i ∈ range (k + 1), (G : ℝ) ^ 2 :=
      sum_le_sum fun i _ ↦ by
        have hgi : ‖gdGrad g (G : ℝ) x₀ d₀ i‖ ≤ (G : ℝ) := by
          rw [gdGrad_def]
          exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
        nlinarith [norm_nonneg (gdGrad g (G : ℝ) x₀ d₀ i)]
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hm2_nn : 0 ≤ (m : ℝ) + 2 := by positivity
  have hkm_cast : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
  have hA_le_sq : A ≤ ((G : ℝ) * Real.sqrt ((m : ℝ) + 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm2_nn]
    dsimp [A]
    nlinarith [sq_nonneg (G : ℝ)]
  have hsqrt_le : Real.sqrt A ≤ (G : ℝ) * Real.sqrt ((m : ℝ) + 2) := by
    calc Real.sqrt A
        ≤ Real.sqrt (((G : ℝ) * Real.sqrt ((m : ℝ) + 2)) ^ 2) := Real.sqrt_le_sqrt hA_le_sq
      _ = (G : ℝ) * Real.sqrt ((m : ℝ) + 2) := Real.sqrt_sq (by positivity)
  rw [gdStepWeight_def]
  exact div_le_div_of_nonneg_left hdk_nn (Real.sqrt_pos.mpr hA_pos) hsqrt_le

/-- Early-exit zero suboptimality when `(G : ℝ) = 0`: a `0`-Lipschitz function has zero subgradient
at `x₀`, so `gdAvgIterate` exits at `x₀` with zero suboptimality. -/
private lemma gdAvgIterate_suboptimality_eq_zero_of_G_zero
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} (d₀ : ℝ)
    (hlip : LipschitzWith G f) (hG0 : (G : ℝ) = 0)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x) (m : ℕ) :
    f (gdAvgIterate g (G : ℝ) x₀ d₀ m) - f xStar = 0 := by
  have hg₀_norm : ‖g x₀‖ ≤ 0 := by
    simpa [hG0] using norm_subgrad_le_of_lipschitzWith hlip (hg x₀)
  have hg₀ : g x₀ = 0 := norm_le_zero_iff.mp hg₀_norm
  have havg : gdAvgIterate g (G : ℝ) x₀ d₀ m = x₀ := by
    rw [gdAvgIterate_def]
    simp [hg₀]
  rw [havg]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg x₀) xStar
  rw [hg₀, inner_zero_left, add_zero] at hsub
  have hlow := isMinOn_iff.mp hmin x₀ (Set.mem_univ x₀)
  linarith

/-- **Quantitative asymptotic tail bound for Gradient Descent with D-Adaptation**: for any globally
convex `G`-Lipschitz function `f` with minimizer `xStar`, Hilbert subgradient selector `g`, and
`0 < d₀ ≤ ‖x₀ - xStar‖`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
`f (gdAvgIterate g G x₀ d₀ n) - f xStar
  ≤ 16 * ‖x₀ - xStar‖ * G / √(n + 2) * Real.log (n + 2)`. -/
theorem exists_gdAvgIterate_suboptimality_le
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar ≤
        16 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  rcases eq_or_lt_of_le (G : ℝ≥0).coe_nonneg with hG0 | hG
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [gdAvgIterate_suboptimality_eq_zero_of_G_zero d₀ hlip hG0.symm hmin hg n, ← hG0]
    simp
  · set d := gdDistBound g (G : ℝ) x₀ d₀
    set lam := gdStepWeight g (G : ℝ) x₀ d₀
    set D := ‖x₀ - xStar‖
    have hd0 : 0 < d 0 := by simpa [d] using hd₀_pos
    obtain ⟨N₀, htail⟩ := exists_tail_sum_ge_quarter_add_two
      (gdDistBound_mono g (G : ℝ) x₀ d₀) hd0
      (gdDistBound_le_dist (G : ℝ) hmin hg hd₀_pos.le hd₀)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hdNext_pos : 0 < d (n + 1) := gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (n + 1)
    have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hn2_pos
    have hsum_lam_pos : 0 < ∑ k ∈ range (n + 1), lam k :=
      sum_pos (fun k _ ↦ gdStepWeight_pos g hG x₀ hd₀_pos k) nonempty_range_add_one
    have hjensen :
        f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar ≤
          (∑ k ∈ range (n + 1), lam k)⁻¹ *
            ∑ k ∈ range (n + 1), lam k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar) := by
      rw [gdAvgIterate_eq_weighted_avg g hG x₀ hd₀_pos n]
      exact f_weightedAvg_sub_le hf (fun k _ ↦ gdStepWeight_nonneg g (G : ℝ) x₀ hd₀_pos.le k)
        hsum_lam_pos
    have hreg := sum_gdStepWeight_mul_suboptimality_le hlip hmin hg hd₀_pos hd₀ n
    have hlam_ge := sum_gdStepWeight_ge x₀ hlip hG hg hd₀_pos.le n
    have htail_n := htail n hn
    have hdenom_low :
        Real.sqrt ((n : ℝ) + 2) / (4 * (G : ℝ)) * d (n + 1) ≤ ∑ k ∈ range (n + 1), lam k := by
      have hdiv :
          ((1 / 4 : ℝ) * ((n : ℝ) + 2) * d (n + 1)) / ((G : ℝ) * Real.sqrt ((n : ℝ) + 2)) ≤
            (∑ k ∈ range (n + 1), d k) / ((G : ℝ) * Real.sqrt ((n : ℝ) + 2)) :=
        div_le_div_of_nonneg_right htail_n (by positivity)
      have hident :
          ((1 / 4 : ℝ) * ((n : ℝ) + 2) * d (n + 1)) / ((G : ℝ) * Real.sqrt ((n : ℝ) + 2)) =
            Real.sqrt ((n : ℝ) + 2) / (4 * (G : ℝ)) * d (n + 1) := by
        have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn2_pos.le
        field_simp [hG.ne', hsqrt_pos.ne']
        rw [hsq]
      rw [hident] at hdiv
      exact hdiv.trans hlam_ge
    have hdenom_pos : 0 < Real.sqrt ((n : ℝ) + 2) / (4 * (G : ℝ)) * d (n + 1) := by positivity
    have hnum_nn : 0 ≤ 4 * d (n + 1) * D * Real.log ((n : ℝ) + 2) := by
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity [norm_nonneg (x₀ - xStar)]
    calc f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar
        ≤ (∑ k ∈ range (n + 1), lam k)⁻¹ *
            (4 * d (n + 1) * D * Real.log ((n : ℝ) + 2)) :=
          hjensen.trans (mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hsum_lam_pos.le))
      _ ≤ (Real.sqrt ((n : ℝ) + 2) / (4 * (G : ℝ)) * d (n + 1))⁻¹ *
            (4 * d (n + 1) * D * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hdenom_pos hdenom_low) hnum_nn
      _ = 16 * D * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
          field_simp [hG.ne', hsqrt_pos.ne', hdNext_pos.ne']
          ring

/-- **Asymptotic convergence of Gradient Descent with D-Adaptation**: for any globally convex
`G`-Lipschitz function `f` with minimizer `xStar`, Hilbert subgradient selector `g`, and initial
lower bound `0 < d₀ ≤ ‖x₀ - xStar‖`,
`f (gdAvgIterate g G x₀ d₀ n) - f xStar = O(‖x₀ - xStar‖ * G / √(n + 2) * Real.log (n + 2))`
as `n → ∞`. -/
theorem gdAvgIterate_suboptimality_isBigO
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    (fun n : ℕ ↦ f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar) =O[Filter.atTop]
      (fun n : ℕ ↦
        ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
  obtain ⟨N₀, hN₀⟩ := exists_gdAvgIterate_suboptimality_le hf hlip hmin hg hd₀_pos hd₀
  refine Asymptotics.IsBigO.of_bound 16 (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  have hsub_nn : 0 ≤ f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar :=
    sub_nonneg.mpr (isMinOn_iff.mp hmin (gdAvgIterate g (G : ℝ) x₀ d₀ n) (Set.mem_univ _))
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hG_nn : 0 ≤ (G : ℝ) := (G : ℝ≥0).coe_nonneg
  have hrate_nn :
      0 ≤ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    positivity
  rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg hrate_nn]
  exact (hN₀ n hn).trans_eq (by ring)

/-- **Finite-dimensional Euclidean asymptotic convergence of Gradient Descent with D-Adaptation**:
on `EuclideanSpace ℝ (Fin p)`, every globally convex `G`-Lipschitz function `f` with minimizer
`xStar` and `0 < d₀ ≤ ‖x₀ - xStar‖` admits a subgradient selector whose D-Adapted Gradient Descent
iterates achieve `O(‖x₀ - xStar‖ * G / √(n + 2) * Real.log (n + 2))` suboptimality. -/
theorem exists_gdAvgIterate_suboptimality_isBigO_euclidean {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {G : ℝ≥0}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    ∃ g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      (fun n : ℕ ↦ f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar) =O[Filter.atTop]
        (fun n : ℕ ↦
          ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
  obtain ⟨g, hg⟩ := exists_subgrad_selector hf
  exact ⟨g, hg, gdAvgIterate_suboptimality_isBigO hf hlip hmin hg hd₀_pos hd₀⟩

/-- Per-horizon suboptimality bound for `gdAvgIterate` at an arbitrary index `t` in terms of
`distRatio (gdDistBound g G x₀ d₀) t`. -/
theorem gdAvgIterate_suboptimality_le_distRatio
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (t : ℕ) :
    f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      distRatio (gdDistBound g (G : ℝ) x₀ d₀) t * ‖x₀ - xStar‖ * (G : ℝ) *
        Real.sqrt ((t : ℝ) + 2) * (2 + Real.log ((t : ℝ) + 2)) := by
  rcases eq_or_lt_of_le (G : ℝ≥0).coe_nonneg with hG0 | hG
  · rw [gdAvgIterate_suboptimality_eq_zero_of_G_zero d₀ hlip hG0.symm hmin hg t, ← hG0]
    simp
  · set d := gdDistBound g (G : ℝ) x₀ d₀
    set lam := gdStepWeight g (G : ℝ) x₀ d₀
    set D := ‖x₀ - xStar‖
    have hsum_d_pos : 0 < ∑ k ∈ range (t + 1), d k :=
      sum_pos (fun k _ ↦ gdDistBound_pos g (G : ℝ) x₀ hd₀_pos k) nonempty_range_add_one
    have ht2_pos : 0 < (t : ℝ) + 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((t : ℝ) + 2) := Real.sqrt_pos.mpr ht2_pos
    have hsum_lam_pos : 0 < ∑ k ∈ range (t + 1), lam k :=
      sum_pos (fun k _ ↦ gdStepWeight_pos g hG x₀ hd₀_pos k) nonempty_range_add_one
    have hjensen :
        f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
          (∑ k ∈ range (t + 1), lam k)⁻¹ *
            ∑ k ∈ range (t + 1), lam k * (f (gdIterate g (G : ℝ) x₀ d₀ k) - f xStar) := by
      rw [gdAvgIterate_eq_weighted_avg g hG x₀ hd₀_pos t]
      exact f_weightedAvg_sub_le hf (fun k _ ↦ gdStepWeight_nonneg g (G : ℝ) x₀ hd₀_pos.le k)
        hsum_lam_pos
    have htight := sum_gdStepWeight_mul_suboptimality_le_two_add_log hlip hmin hg hd₀_pos hd₀ t
    have hlam_ge := sum_gdStepWeight_ge x₀ hlip hG hg hd₀_pos.le t
    have hlow_pos : 0 < (∑ k ∈ range (t + 1), d k) / ((G : ℝ) * Real.sqrt ((t : ℝ) + 2)) := by
      positivity
    have hlog_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hnum_nn : 0 ≤ d (t + 1) * D * (2 + Real.log ((t : ℝ) + 2)) := by
      positivity [gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (t + 1), norm_nonneg (x₀ - xStar)]
    calc f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar
        ≤ (∑ k ∈ range (t + 1), lam k)⁻¹ *
            (d (t + 1) * D * (2 + Real.log ((t : ℝ) + 2))) :=
          hjensen.trans (mul_le_mul_of_nonneg_left htight (inv_nonneg.mpr hsum_lam_pos.le))
      _ ≤ ((∑ k ∈ range (t + 1), d k) / ((G : ℝ) * Real.sqrt ((t : ℝ) + 2)))⁻¹ *
            (d (t + 1) * D * (2 + Real.log ((t : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hlow_pos hlam_ge) hnum_nn
      _ = distRatio d t * D * (G : ℝ) * Real.sqrt ((t : ℝ) + 2) *
            (2 + Real.log ((t : ℝ) + 2)) := by
          rw [distRatio_def]
          field_simp [hsum_d_pos.ne', hG.ne', hsqrt_pos.ne']

/-- Initial suboptimality bound `f x₀ - f xStar ≤ ‖x₀ - xStar‖ * G` for a `G`-Lipschitz function
with Hilbert subgradient selector `g`. -/
private lemma suboptimality_x0_le
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} (x₀ xStar : E)
    (hlip : LipschitzWith G f)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x) :
    f x₀ - f xStar ≤ ‖x₀ - xStar‖ * (G : ℝ) := by
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg x₀) xStar
  have hneg : f x₀ - f xStar ≤ ⟪g x₀, x₀ - xStar⟫_ℝ := by
    have hsub_inner : ⟪g x₀, xStar - x₀⟫_ℝ = -⟪g x₀, x₀ - xStar⟫_ℝ := by
      rw [← neg_sub x₀ xStar, inner_neg_right]
    linarith
  have hcs : ⟪g x₀, x₀ - xStar⟫_ℝ ≤ ‖g x₀‖ * ‖x₀ - xStar‖ :=
    real_inner_le_norm (g x₀) (x₀ - xStar)
  have hnorm : ‖g x₀‖ ≤ (G : ℝ) := norm_subgrad_le_of_lipschitzWith hlip (hg x₀)
  calc f x₀ - f xStar
      ≤ ‖g x₀‖ * ‖x₀ - xStar‖ := hneg.trans hcs
    _ ≤ (G : ℝ) * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖x₀ - xStar‖ * (G : ℝ) := mul_comm _ _

/-- **Non-asymptotic convergence of Gradient Descent with D-Adaptation**: for any globally convex
`G`-Lipschitz function `f` with minimizer `xStar`, Hilbert subgradient selector `g`, initial lower
bound `0 < d₀ ≤ ‖x₀ - xStar‖`, and horizon `2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ n`, choosing
`t = minRatioStep (gdDistBound g G x₀ d₀) n` guarantees
`f (gdAvgIterate g G x₀ d₀ t) - f xStar
  ≤ 12 * ‖x₀ - xStar‖ * G / √(n + 1) * Real.log (n + 2) * log2Plus (d_{n+1} / d₀)`. -/
theorem gdAvgIterate_minRatioStep_suboptimality_le
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    let d := gdDistBound g (G : ℝ) x₀ d₀
    let t := minRatioStep d n
    f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      12 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) *
        Real.log ((n : ℝ) + 2) * log2Plus (d (n + 1) / d₀) := by
  intro d t
  rcases eq_or_lt_of_le (G : ℝ≥0).coe_nonneg with hG0 | hG
  · rw [gdAvgIterate_suboptimality_eq_zero_of_G_zero d₀ hlip hG0.symm hmin hg t, ← hG0]
    simp
  · set D := ‖x₀ - xStar‖
    set L := log2Plus (d (n + 1) / d₀)
    have hD_nn : 0 ≤ D := norm_nonneg _
    have hDG_nn : 0 ≤ D * (G : ℝ) := mul_nonneg hD_nn hG.le
    have hL_ge_one : 1 ≤ L := one_le_log2Plus _
    have ht_le_n : t ≤ n := minRatioStep_le d n
    rcases n with _ | _ | m
    · -- Case `n = 0`: `t = 0`, `gdAvgIterate ... 0 = x₀`, and `1 ≤ 12 * log 2 * L`.
      have ht0 : t = 0 := Nat.le_zero.mp ht_le_n
      rw [ht0, gdAvgIterate_zero g hG x₀ hd₀_pos]
      have hx0 : f x₀ - f xStar ≤ D * (G : ℝ) := suboptimality_x0_le x₀ xStar hlip hg
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hc01 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
      have hc02 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
      have hscalar : 1 ≤ 12 / Real.sqrt (((0 : ℕ) : ℝ) + 1) * Real.log (((0 : ℕ) : ℝ) + 2) * L := by
        rw [hc01, hc02, Real.sqrt_one]
        nlinarith
      calc f x₀ - f xStar
          ≤ D * (G : ℝ) * 1 := by linarith
        _ ≤ D * (G : ℝ) *
              (12 / Real.sqrt (((0 : ℕ) : ℝ) + 1) * Real.log (((0 : ℕ) : ℝ) + 2) * L) :=
            mul_le_mul_of_nonneg_left hscalar hDG_nn
        _ = 12 * D * (G : ℝ) / Real.sqrt (((0 : ℕ) : ℝ) + 1) *
              Real.log (((0 : ℕ) : ℝ) + 2) * L := by ring
    · -- Case `n = 1`: split on `t = 0` vs `t = 1`.
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog3_ge_one : 1 ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) hexp.le
        rwa [Real.log_exp] at h
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hc12 : ((0 + 1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      have hc13 : ((0 + 1 : ℕ) : ℝ) + 2 = 3 := by norm_num
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le_n with ht0 | ht1
      · -- Subcase `n = 1, t = 0`.
        rw [ht0, gdAvgIterate_zero g hG x₀ hd₀_pos]
        have hx0 : f x₀ - f xStar ≤ D * (G : ℝ) := suboptimality_x0_le x₀ xStar hlip hg
        have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2
              ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        have hdiv_ge_six : 6 ≤ 12 / Real.sqrt 2 := by
          rw [le_div_iff₀ hsqrt2_pos]
          linarith
        have hscalar :
            1 ≤ 12 / Real.sqrt (((0 + 1 : ℕ) : ℝ) + 1) *
              Real.log (((0 + 1 : ℕ) : ℝ) + 2) * L := by
          rw [hc12, hc13]
          have h6 : 6 ≤ 12 / Real.sqrt 2 * Real.log 3 := by nlinarith
          nlinarith
        calc f x₀ - f xStar
            ≤ D * (G : ℝ) * 1 := by linarith
          _ ≤ D * (G : ℝ) *
                (12 / Real.sqrt (((0 + 1 : ℕ) : ℝ) + 1) *
                  Real.log (((0 + 1 : ℕ) : ℝ) + 2) * L) :=
              mul_le_mul_of_nonneg_left hscalar hDG_nn
          _ = 12 * D * (G : ℝ) / Real.sqrt (((0 + 1 : ℕ) : ℝ) + 1) *
                Real.log (((0 + 1 : ℕ) : ℝ) + 2) * L := by ring
      · -- Subcase `n = 1, t = 1`.
        have hbase := gdAvgIterate_suboptimality_le_distRatio hf hlip hmin hg hd₀_pos hd₀ t
        rw [ht1] at hbase ⊢
        have hD_pos : 0 < D := lt_of_lt_of_le hd₀_pos hd₀
        have hdiv_pos : 0 < D / d₀ := div_pos hD_pos hd₀_pos
        have hlogb_le_one : Real.logb 2 (D / d₀) ≤ 1 := by
          have hn' : 2 * Real.logb 2 (D / d₀) ≤ 1 := by simpa using hn
          linarith
        have hrpow : D / d₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          (Real.logb_le_iff_le_rpow one_lt_two hdiv_pos).mp hlogb_le_one
        have hD_le_two_d0 : D ≤ 2 * d₀ := by
          rw [Real.rpow_one] at hrpow
          exact (div_le_iff₀ hd₀_pos).mp hrpow
        have hd2_le : d 2 ≤ 2 * d₀ :=
          (gdDistBound_le_dist (G : ℝ) hmin hg hd₀_pos.le hd₀ 2).trans hD_le_two_d0
        have hd01_ge : 2 * d₀ ≤ ∑ k ∈ range 2, d k := by
          rw [sum_range_succ, sum_range_one]
          have hd0_eq : d 0 = d₀ := gdDistBound_zero g (G : ℝ) x₀ d₀
          have hd1_ge : d₀ ≤ d 1 := hd0_eq ▸ gdDistBound_le_succ g (G : ℝ) x₀ d₀ 0
          linarith
        have hratio_le_one : distRatio d 1 ≤ 1 := by
          rw [distRatio_def]
          have hsum_pos : 0 < ∑ k ∈ range 2, d k := by linarith
          rw [div_le_one hsum_pos]
          exact hd2_le.trans hd01_ge
        have ht13 : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
        rw [ht13] at hbase
        rw [hc12, hc13]
        have h3sqrt3_le : 3 * Real.sqrt 3 ≤ 12 / Real.sqrt 2 := by
          have hsq : (3 * Real.sqrt 3) ^ 2 ≤ (12 / Real.sqrt 2) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        have hscalar :
            Real.sqrt 3 * (2 + Real.log 3) ≤ 12 / Real.sqrt 2 * Real.log 3 * L := by
          have htwo_add : 2 + Real.log 3 ≤ 3 * Real.log 3 := by linarith
          calc Real.sqrt 3 * (2 + Real.log 3)
              ≤ Real.sqrt 3 * (3 * Real.log 3) :=
                mul_le_mul_of_nonneg_left htwo_add (Real.sqrt_nonneg _)
            _ = (3 * Real.sqrt 3) * Real.log 3 := by ring
            _ ≤ (12 / Real.sqrt 2) * Real.log 3 :=
                mul_le_mul_of_nonneg_right h3sqrt3_le (by linarith)
            _ ≤ (12 / Real.sqrt 2) * Real.log 3 * L :=
                le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) hL_ge_one
        have hstep1 :
            distRatio d 1 * D * (G : ℝ) * Real.sqrt 3 * (2 + Real.log 3) ≤
              D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3)) := by
          have hfac_nn : 0 ≤ D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3)) :=
            mul_nonneg hDG_nn (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
          calc distRatio d 1 * D * (G : ℝ) * Real.sqrt 3 * (2 + Real.log 3)
              = distRatio d 1 * (D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3))) := by ring
            _ ≤ 1 * (D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3))) :=
                mul_le_mul_of_nonneg_right hratio_le_one hfac_nn
            _ = D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3)) := one_mul _
        calc f (gdAvgIterate g (G : ℝ) x₀ d₀ 1) - f xStar
            ≤ D * (G : ℝ) * (Real.sqrt 3 * (2 + Real.log 3)) := hbase.trans hstep1
          _ ≤ D * (G : ℝ) * (12 / Real.sqrt 2 * Real.log 3 * L) :=
              mul_le_mul_of_nonneg_left hscalar hDG_nn
          _ = 12 * D * (G : ℝ) / Real.sqrt 2 * Real.log 3 * L := by ring
    · -- Case `n = m + 2 ≥ 2`.
      set N : ℕ := m + 2
      have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hbase := gdAvgIterate_suboptimality_le_distRatio hf hlip hmin hg hd₀_pos hd₀ t
      have hd0_eq : d 0 = d₀ := gdDistBound_zero g (G : ℝ) x₀ d₀
      have hd0_pos' : 0 < d 0 := hd0_eq ▸ hd₀_pos
      have hd_le_D : d (N + 1) ≤ D :=
        gdDistBound_le_dist (G : ℝ) hmin hg hd₀_pos.le hd₀ (N + 1)
      have hd_div_pos : 0 < d (N + 1) / d₀ :=
        div_pos (gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (N + 1)) hd₀_pos
      have hlogb_le : Real.logb 2 (d (N + 1) / d 0) ≤ Real.logb 2 (D / d₀) := by
        rw [hd0_eq]
        exact Real.logb_le_logb_of_le one_lt_two hd_div_pos
          (div_le_div_of_nonneg_right hd_le_D hd₀_pos.le)
      have hN_hor : 2 * Real.logb 2 (d (N + 1) / d 0) ≤ (N : ℝ) + 1 := by
        have hnN : 2 * Real.logb 2 (D / d₀) ≤ (N : ℝ) := hn
        linarith
      have hratio := distRatio_minRatioStep_le_four_mul_log2Plus hd0_pos'
        (fun k _ ↦ gdDistBound_le_succ g (G : ℝ) x₀ d₀ k) hN_hor
      rw [hd0_eq] at hratio
      have ht_cast : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht_le_n
      have hsqrt_t_le : Real.sqrt ((t : ℝ) + 2) ≤ Real.sqrt ((N : ℝ) + 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hlog_t_le : Real.log ((t : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_t_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
      have hlog_N_nn : 0 ≤ Real.log ((N : ℝ) + 2) := hlog_t_nn.trans hlog_t_le
      have hratio_nn : 0 ≤ distRatio d t := by
        rw [distRatio_def]
        exact div_nonneg (gdDistBound_pos g (G : ℝ) x₀ hd₀_pos (t + 1)).le
          (sum_pos (fun k _ ↦ gdDistBound_pos g (G : ℝ) x₀ hd₀_pos k) nonempty_range_add_one).le
      have hstep_tN :
          distRatio d t * D * (G : ℝ) * Real.sqrt ((t : ℝ) + 2) * (2 + Real.log ((t : ℝ) + 2)) ≤
            (4 * L / ((N : ℝ) + 1)) * D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) *
              (2 + Real.log ((N : ℝ) + 2)) := by
        have hprod_t_le :
            Real.sqrt ((t : ℝ) + 2) * (2 + Real.log ((t : ℝ) + 2)) ≤
              Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2)) :=
          mul_le_mul hsqrt_t_le (by linarith) (by linarith) (Real.sqrt_nonneg _)
        have hrDG_nn : 0 ≤ distRatio d t * D * (G : ℝ) :=
          mul_nonneg (mul_nonneg hratio_nn hD_nn) hG.le
        have hDG_prod_nn :
            0 ≤ D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2)) :=
          mul_nonneg (mul_nonneg hDG_nn (Real.sqrt_nonneg _)) (by linarith)
        calc distRatio d t * D * (G : ℝ) * Real.sqrt ((t : ℝ) + 2) * (2 + Real.log ((t : ℝ) + 2))
            = (distRatio d t * D * (G : ℝ)) *
                (Real.sqrt ((t : ℝ) + 2) * (2 + Real.log ((t : ℝ) + 2))) := by ring
          _ ≤ (distRatio d t * D * (G : ℝ)) *
                (Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hprod_t_le hrDG_nn
          _ = distRatio d t *
                (D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2))) := by ring
          _ ≤ (4 * L / ((N : ℝ) + 1)) *
                (D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_right hratio hDG_prod_nn
          _ = (4 * L / ((N : ℝ) + 1)) * D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) *
                (2 + Real.log ((N : ℝ) + 2)) := by ring
      have hlog4 : 2 * Real.log 2 ≤ Real.log ((N : ℝ) + 2) := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have h22 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h22, Real.log_mul two_ne_zero two_ne_zero]
          ring
        rw [← h4]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have htwo_add_le :
          2 + Real.log ((N : ℝ) + 2) ≤ (5 / 2 : ℝ) * Real.log ((N : ℝ) + 2) := by
        linarith
      have h10_sqrt_le :
          10 * Real.sqrt ((N : ℝ) + 2) ≤ 12 * Real.sqrt ((N : ℝ) + 1) := by
        have hsq : (10 * Real.sqrt ((N : ℝ) + 2)) ^ 2 ≤ (12 * Real.sqrt ((N : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
          linarith
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
      have hsqrtN1_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hN1_pos
      have hscalar :
          4 * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2)) / ((N : ℝ) + 1) ≤
            12 / Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2) := by
        rw [div_le_iff₀ hN1_pos]
        have hrhs_eq :
            12 / Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2) * ((N : ℝ) + 1) =
              12 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2) := by
          have hsq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN1_pos.le
          field_simp [hsqrtN1_pos.ne']
          rw [hsq]
        rw [hrhs_eq]
        calc 4 * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2))
            ≤ 4 * Real.sqrt ((N : ℝ) + 2) * ((5 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left htwo_add_le (by positivity)
          _ = (10 * Real.sqrt ((N : ℝ) + 2)) * Real.log ((N : ℝ) + 2) := by ring
          _ ≤ (12 * Real.sqrt ((N : ℝ) + 1)) * Real.log ((N : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right h10_sqrt_le hlog_N_nn
      have hfinal :
          (4 * L / ((N : ℝ) + 1)) * D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) *
              (2 + Real.log ((N : ℝ) + 2)) ≤
            12 * D * (G : ℝ) / Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2) * L := by
        have hDGL_nn : 0 ≤ D * (G : ℝ) * L := mul_nonneg hDG_nn (log2Plus_pos _).le
        calc (4 * L / ((N : ℝ) + 1)) * D * (G : ℝ) * Real.sqrt ((N : ℝ) + 2) *
                (2 + Real.log ((N : ℝ) + 2))
            = (D * (G : ℝ) * L) *
                (4 * Real.sqrt ((N : ℝ) + 2) * (2 + Real.log ((N : ℝ) + 2)) / ((N : ℝ) + 1)) := by
              ring
          _ ≤ (D * (G : ℝ) * L) *
                (12 / Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hscalar hDGL_nn
          _ = 12 * D * (G : ℝ) / Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 2) * L := by ring
      exact hbase.trans (hstep_tN.trans hfinal)

/-- **Finite-dimensional Euclidean non-asymptotic convergence of Gradient Descent with
D-Adaptation**: on `EuclideanSpace ℝ (Fin p)`, every globally convex `G`-Lipschitz function `f`
with minimizer `xStar`, `0 < d₀ ≤ ‖x₀ - xStar‖`, and `2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ n`
admits a subgradient selector achieving the `12 * D * G / √(n + 1) * log (n + 2) * log2Plus (...)`
non-asymptotic bound at `minRatioStep`. -/
theorem exists_gdAvgIterate_minRatioStep_suboptimality_le_euclidean {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {G : ℝ≥0}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    ∃ g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      let d := gdDistBound g (G : ℝ) x₀ d₀
      let t := minRatioStep d n
      f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
        12 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) *
          Real.log ((n : ℝ) + 2) * log2Plus (d (n + 1) / d₀) := by
  obtain ⟨g, hg⟩ := exists_subgrad_selector hf
  exact ⟨g, hg, gdAvgIterate_minRatioStep_suboptimality_le hf hlip hmin hg hd₀_pos hd₀ hn⟩

end ConvergenceTheorems

end Papers.arxiv_2301_07733
