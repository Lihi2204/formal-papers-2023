module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v2), https://arxiv.org/abs/2302.10429v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10429.StochasticLemmas

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Convergence Parameters, Mean Quasi-Gradient, Smooth Descent, and Step-Drift Bound

Stationarity-coefficient parameters `κ` (`convergenceKappa`, `repairedKappa`), conditional-mean
normalized quasi-gradient `stochRoundQuasiMean`, orthogonality to martingale-difference noise,
the one-step `L`-smooth expected descent bound, and the step-drift bound `R1.a` for
`arXiv:2302.10429v2` (`text/convergence_analysis.tex:30`, `text/appendix.tex:496-547, 635-636`).

## Main declarations

* `convergenceKappa`, `convergenceKappa_pos`, `three_mul_alpha_sq_lt_half`, `mul_eta_sq_lt_half`,
  `convergenceKappa_pos_of_sqrt_bounds`, `repairedKappa`, `one_sixth_le_repairedKappa`,
  `one_sixth_le_repairedKappa_of_abs`: Theorem 4.4 stationarity coefficients and lower bounds.
* `stochRoundQuasiMean`, `memLp_stochRoundQuasiMean`,
  `integral_inner_grad_stochQuasiGradNoise_eq_zero`: conditional-mean round quasi-gradient and
  noise orthogonality.
* `fedSpeed_smooth_descent_integral`: one-step `L`-smooth expected descent inequality along `z^t`.
* `step_drift_mean_condExp_le`, `step_drift_mean_integral_le`: conditional and unconditional
  step-drift bounds (`R1.a`).

## Source correspondence

* `text/convergence_analysis.tex:30`, `text/appendix.tex:635-636`: `convergenceKappa`,
  `convergenceKappa_pos`, `convergenceKappa_pos_of_sqrt_bounds`.
* `text/appendix.tex:496-517`: `stochRoundQuasiMean`,
  `integral_inner_grad_stochQuasiGradNoise_eq_zero`, `fedSpeed_smooth_descent_integral`.
* `text/appendix.tex:518-547` (`R1.a`): `step_drift_mean_condExp_le`, `step_drift_mean_integral_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary Hilbert-space and Bochner-integral helpers -/

section Helpers
private lemma norm_finAvg_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (v : Fin m → E) :
    ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v i‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖v i‖ ^ 2 := by
  have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i ↦ ‖v i‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hsq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), mul_pow]
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le _ v) 2).trans hsq) (sq_nonneg _)).trans_eq
    (by field_simp [Nat.cast_ne_zero.2 hm.ne'])
private lemma norm_sum_mul_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {w : ℕ → ℝ} (hw : ∀ j ∈ Finset.range k, 0 ≤ w j) (v : ℕ → E) :
    ‖∑ j ∈ Finset.range k, w j • v j‖ ^ 2 ≤
      (∑ j ∈ Finset.range k, w j) * ∑ j ∈ Finset.range k, w j * ‖v j‖ ^ 2 := by
  have hn : ‖∑ j ∈ Finset.range k, w j • v j‖ ≤
      ∑ j ∈ Finset.range k, Real.sqrt (w j) * (Real.sqrt (w j) * ‖v j‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw j hj), ← mul_assoc, Real.mul_self_sqrt (hw j hj)])
  exact ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq (congrArg₂ (· * ·) (Finset.sum_congr rfl
    fun j hj ↦ Real.sq_sqrt (hw j hj)) (Finset.sum_congr rfl fun j hj ↦ by
    rw [mul_pow, Real.sq_sqrt (hw j hj)]))
private lemma norm_weightedSum_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.range K, 0 ≤ w k)
    (hw_sum : ∑ k ∈ Finset.range K, w k = 1) (v : ℕ → E) :
    ‖∑ k ∈ Finset.range K, w k • v k‖ ^ 2 ≤ ∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2 :=
  (norm_sum_mul_sq_le hw v).trans_eq (by rw [hw_sum, one_mul])
private lemma memLp_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  hf.integrable_norm_pow (by norm_num)
private lemma integrable_sub_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ := (hf.sub hg).integrable_norm_pow (by norm_num)
private lemma integrable_inner_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ :=
  ((memLp_norm_sq hf).add (memLp_norm_sq hg)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (f ω) (g ω)).trans (by nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]))
private lemma integral_finsetSum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {w : ι → ℝ} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, w i * f i ω ∂μ = ∑ i ∈ s, w i * ∫ ω, f i ω ∂μ :=
  (integral_finsetSum s fun i hi ↦ (hf i hi).const_mul (w i)).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) (f i))
private lemma integrable_avg_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m K : ℕ} {w : ℕ → ℝ} {f : Fin m → ℕ → Ω → ℝ} (hf : ∀ i k, Integrable (f i k) μ) :
    Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, w k * f i k ω) μ :=
  (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum (Finset.range K)
    fun k _ ↦ (hf i k).const_mul _).const_mul _
private lemma integral_avg_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m K : ℕ} {w : ℕ → ℝ} {f : Fin m → ℕ → Ω → ℝ} (hf : ∀ i k, Integrable (f i k) μ) :
    ∫ ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, w k * f i k ω ∂μ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, w k * ∫ ω, f i k ω ∂μ := by
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum
    (Finset.range K) fun k _ ↦ (hf i k).const_mul _]
  exact congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum_mul (Finset.range K) fun k _ ↦ hf i k)
private lemma integral_le_lin2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f g : Ω → ℝ} {a b : ℝ} (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hpt : ∀ ω, h ω ≤ a * f ω + b * g ω) : ∫ ω, h ω ∂μ ≤ a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ :=
  (integral_mono hh ((hf.const_mul a).add (hg.const_mul b)) hpt).trans_eq (by
    rw [integral_add' (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul])
private lemma integral_le_lin3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f1 f2 f3 : Ω → ℝ} {a1 a2 a3 : ℝ} (hh : Integrable h μ) (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (hpt : ∀ ω, h ω ≤ a1 * f1 ω + a2 * f2 ω + a3 * f3 ω) :
    ∫ ω, h ω ∂μ ≤ a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ :=
  (integral_le_lin2 hh ((h1.const_mul a1).add (h2.const_mul a2)) h3 (a := 1) (b := a3)
    fun ω ↦ by simpa only [one_mul, Pi.add_apply] using hpt ω).trans_eq (by rw [one_mul,
      integral_add' (h1.const_mul a1) (h2.const_mul a2), integral_const_mul, integral_const_mul])
private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
private lemma norm_add₃_sq_le_three_mul {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_add_le (u + v) w, norm_add_le u v] :
    ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖) 2).trans
    (by nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)])
private lemma condExp_norm_condExp_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {Y : Ω → E} (hY_L2 : MemLp Y 2 μ) :
    (fun ω ↦ ‖μ[Y | m] ω‖ ^ 2) ≤ᵐ[μ] μ[(fun ω ↦ ‖Y ω‖ ^ 2) | m] := by
  let ℱc : Filtration ℕ mΩ := { seq := fun _ ↦ m, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ hm }
  have hYc := hY_L2.condExp (m := m) one_le_two
  have hidem := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
    (integrable_condExp (m := m) (μ := μ) (f := Y))
  have hzero : μ[fun ω ↦ Y ω - μ[Y | m] ω | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hY_L2.integrable one_le_two) integrable_condExp m] with ω hω
    change μ[Y - μ[Y | m] | m] ω = (0 : Ω → E) ω; rw [hω, Pi.sub_apply, hidem, sub_self]; rfl
  filter_upwards [ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero (ℱ := ℱc) (k := 0)
      stronglyMeasurable_condExp hYc (hY_L2.sub hYc) hzero
      (Filter.Eventually.of_forall fun ω ↦ show Y ω = μ[Y | m] ω + (Y ω - μ[Y | m] ω) by abel_nf),
    condExp_nonneg (m := m) (μ := μ)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖Y ω - μ[Y | m] ω‖)] with ω hω hnn
  exact (le_add_of_nonneg_right hnn).trans_eq hω.symm
private lemma condExp_mono_lin_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} {F X Y : Ω → ℝ} (a b : ℝ) (hF : Integrable F μ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hle : F ≤ᵐ[μ] fun ω ↦ a * X ω + b * Y ω) :
    μ[F | m] ≤ᵐ[μ] fun ω ↦ a * μ[X | m] ω + b * μ[Y | m] ω := by
  filter_upwards [condExp_mono hF ((hX.const_mul a).add (hY.const_mul b)) hle,
    condExp_add (hX.const_mul a) (hY.const_mul b) m, condExp_smul a X m,
    condExp_smul b Y m] with ω h1 ha hca hcb
  change μ[fun ω' ↦ a * X ω' | m] ω = a * μ[X | m] ω at hca
  change μ[fun ω' ↦ b * Y ω' | m] ω = b * μ[Y | m] ω at hcb
  exact h1.trans_eq (by rw [ha, Pi.add_apply]; exact congrArg₂ (· + ·) hca hcb)
private lemma integral_le_of_ae_add3_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L0 R1 R2 R3 : Ω → ℝ} {c : ℝ}
    (hL0 : Integrable L0 μ) (hR1 : Integrable R1 μ) (hR2 : Integrable R2 μ)
    (hR3 : Integrable R3 μ) (hae : ∀ᵐ ω ∂μ, L0 ω ≤ R1 ω + R2 ω + R3 ω + c) :
    ∫ ω, L0 ω ∂μ ≤ ∫ ω, R1 ω ∂μ + ∫ ω, R2 ω ∂μ + ∫ ω, R3 ω ∂μ + c := by
  refine (integral_mono_ae hL0 (((hR1.add hR2).add hR3).add (integrable_const c)) hae).trans_eq ?_
  rw [integral_add' ((hR1.add hR2).add hR3) (integrable_const c),
    integral_add' (hR1.add hR2) hR3, integral_add' hR1 hR2, integral_const, probReal_univ, one_smul]
end Helpers

/-! ### Convergence `κ` parameters, mean quasi-gradient, and smooth descent -/
section SmoothDescent
/-- Stationarity-coefficient parameter `κ = 1 / 2 - 3 α^2 L^2 ρ^2 - 1536 η_l^2 L^2 K`. -/
@[expose] noncomputable def convergenceKappa (α ρ η_l L : ℝ) (K : ℕ) : ℝ :=
  1 / 2 - 3 * α ^ 2 * L ^ 2 * ρ ^ 2 - 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ)
/-- Defining formula for `convergenceKappa`. -/
theorem convergenceKappa_def (α ρ η_l L : ℝ) (K : ℕ) : convergenceKappa α ρ η_l L K =
    1 / 2 - 3 * α ^ 2 * L ^ 2 * ρ ^ 2 - 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ) := rfl
@[simp, grind =] theorem convergenceKappa_apply (α ρ η_l L : ℝ) (K : ℕ) :
    convergenceKappa α ρ η_l L K =
      1 / 2 - 3 * α ^ 2 * L ^ 2 * ρ ^ 2 - 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ) := rfl
/-- Positivity of `convergenceKappa` under a split `c1 + c2 < 1 / 2` bound
(`text/appendix.tex:635`). -/
theorem convergenceKappa_pos {α ρ η_l L c1 c2 : ℝ} {K : ℕ}
    (hsum : c1 + c2 < 1 / 2) (hc1 : 3 * α ^ 2 * L ^ 2 * ρ ^ 2 < c1)
    (hc2 : 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ) < c2) : 0 < convergenceKappa α ρ η_l L K := by
  rw [convergenceKappa_def]; linarith
/-- Perturbation-rate bound `3 α^2 L^2 ρ^2 < 1 / 2` from `|α| * L * |ρ| < 1 / √6` and `0 ≤ L`. -/
theorem three_mul_alpha_sq_lt_half {α ρ L : ℝ} (hL : 0 ≤ L)
    (hρ : |α| * L * |ρ| < 1 / Real.sqrt 6) : 3 * α ^ 2 * L ^ 2 * ρ ^ 2 < 1 / 2 := by
  have hsq := pow_lt_pow_left₀ hρ (by positivity) two_ne_zero
  rw [mul_pow, mul_pow, sq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith
/-- Local-step bound `1536 η_l^2 L^2 K < 1 / 2` from `η_l * L * √K < 1 / (32 √3)`. -/
theorem mul_eta_sq_lt_half {η_l L : ℝ} {K : ℕ} (hη : 0 ≤ η_l) (hL : 0 ≤ L)
    (hηK : η_l * L * Real.sqrt (K : ℝ) < 1 / (32 * Real.sqrt 3)) :
    1536 * η_l ^ 2 * L ^ 2 * (K : ℝ) < 1 / 2 := by
  have hsq := pow_lt_pow_left₀ hηK (by positivity) two_ne_zero
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num)] at hsq; linarith
/-- Positivity of `convergenceKappa` from explicit square-root bounds matching `c1 + c2 ≤ 1 / 2`
(`text/appendix.tex:636`). -/
theorem convergenceKappa_pos_of_sqrt_bounds {α ρ η_l L c1 c2 : ℝ} {K : ℕ}
    (hη : 0 ≤ η_l) (hL : 0 ≤ L) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsum : c1 + c2 ≤ 1 / 2)
    (hρ : |α| * L * |ρ| < Real.sqrt c1 / Real.sqrt 3)
    (hηK : η_l * L * Real.sqrt (K : ℝ) < Real.sqrt c2 / (16 * Real.sqrt 6)) :
    0 < convergenceKappa α ρ η_l L K := by
  have h1 := pow_lt_pow_left₀ hρ (by positivity) two_ne_zero
  have h2 := pow_lt_pow_left₀ hηK (by positivity) two_ne_zero
  simp only [mul_pow, sq_abs, div_pow, Real.sq_sqrt hc1, Real.sq_sqrt hc2,
    Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h1 h2; rw [convergenceKappa_def]; linarith
/-- Repaired stationarity-coefficient parameter `κ_rep = 1 / 2 - 4 α^2 L^2 ρ^2`. -/
@[expose] noncomputable def repairedKappa (α ρ L : ℝ) : ℝ := 1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2
/-- Defining formula for `repairedKappa`. -/
theorem repairedKappa_def (α ρ L : ℝ) :
    repairedKappa α ρ L = 1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2 := rfl
@[simp, grind =] theorem repairedKappa_apply (α ρ L : ℝ) :
    repairedKappa α ρ L = 1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2 := rfl
/-- Uniform lower bound `1 / 6 ≤ repairedKappa α ρ L` when `α^2 L^2 ρ^2 ≤ 1 / 12`. -/
theorem one_sixth_le_repairedKappa {α ρ L : ℝ} (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) :
    1 / 6 ≤ repairedKappa α ρ L := by rw [repairedKappa_def]; linarith
/-- Uniform lower bound `1 / 6 ≤ repairedKappa α ρ L` from `|α| * L * |ρ| ≤ 1 / (2 √3)`. -/
theorem one_sixth_le_repairedKappa_of_abs {α ρ L : ℝ} (hL : 0 ≤ L)
    (hρ : |α| * L * |ρ| ≤ 1 / (2 * Real.sqrt 3)) : 1 / 6 ≤ repairedKappa α ρ L := by
  have hsq := pow_le_pow_left₀ (by positivity) hρ 2
  rw [mul_pow, mul_pow, sq_abs, sq_abs, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num)] at hsq; exact one_sixth_le_repairedKappa (by linarith)
/-- Mean normalized round quasi-gradient `m⁻¹ ∑_i ∑_{k < K} (γ_k / γ) E_k[g̃_{i,k}^t]`. -/
@[expose] noncomputable def stochRoundQuasiMean {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η_l lam α : ℝ) (K : ℕ)
    (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
    (proxWeight η_l lam K k / proxWeightSum η_l lam K) •
      stochQuasiGradMean ℱ μ α K g1 g2 t i k ω
/-- Defining formula for `stochRoundQuasiMean`. -/
theorem stochRoundQuasiMean_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η_l lam α : ℝ) (K : ℕ)
    (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    stochRoundQuasiMean ℱ μ η_l lam α K g1 g2 t ω =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) •
          stochQuasiGradMean ℱ μ α K g1 g2 t i k ω := rfl
@[simp, grind =] theorem stochRoundQuasiMean_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η_l lam α : ℝ) (K : ℕ)
    (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    stochRoundQuasiMean ℱ μ η_l lam α K g1 g2 t ω =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) •
          stochQuasiGradMean ℱ μ α K g1 g2 t i k ω := rfl

section DescentProps
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "FObj" => TauCeti.finiteSumObj F_loc
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "qNoise" => stochQuasiGradNoise ℱ μ α K g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "qAvg" => stochRoundQuasiAvg η_l lam α K g1 g2
local notation "qMeanAvg" => stochRoundQuasiMean ℱ μ η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
/-- Square-integrability `MemLp (stochRoundQuasiMean ... t) 2 μ`. -/
theorem memLp_stochRoundQuasiMean (hbdd : HB) (t : ℕ) :
    MemLp (qMeanAvg t) 2 μ :=
  (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum (Finset.range K) fun k _ ↦
    (memLp_stochQuasiGradMean hbdd t i k).const_smul (γWt k / γSum)).const_smul (m : ℝ)⁻¹
/-- Orthogonality between `gradient FObj (zIt t)` and martingale-difference noise
`stochQuasiGradNoise` at every step `k`. -/
theorem integral_inner_grad_stochQuasiGradNoise_eq_zero [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ⟪gradient FObj (zIt t ω), qNoise t i k ω⟫ ∂μ = 0 :=
  (isMartingaleDifference_stochQuasiGradNoise hbdd t i).integral_inner_left_eq_zero
    ((roundFiltration_apply ℱ K t k).symm ▸ (hsmooth.stronglyMeasurable_gradient_finiteSumObj_comp
      (stronglyMeasurable_stochZSeq hbdd t)).mono (ℱ.mono (Nat.le_add_right (t * K) k)))
    (hsmooth.memLp_gradient_finiteSumObj_comp (memLp_stochZSeq hbdd t))
    (memLp_stochQuasiGradNoise hbdd t i k)
/-- **One-Step `L`-Smooth Descent** (`text/appendix.tex:496-517`): expected decrease of
`TauCeti.finiteSumObj F_loc` along `stochZSeq` under `0 < η_l ≤ lam`, `lam / η_l ≤ K`,
`0 ≤ α ≤ 1`, and `α^2 L^2 ρ^2 ≤ 1 / 2`. -/
theorem fedSpeed_smooth_descent_integral [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hm : 0 < m)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) :
    ∫ ω, FObj (zIt (t + 1) ω) ∂μ - ∫ ω, FObj (zIt t ω) ∂μ ≤
      -(lam / 2) * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ +
        (lam / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (γWt k / γSum) * ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ) +
        (L * lam ^ 2 - lam / 2) * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ + 12 * L * η_l * lam * σ_l ^ 2 := by
  have hK_pos : 0 < K := Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK)
  have hγ_pos := proxWeightSum_pos hη hlam hle hK_pos; have hL := hsmooth.nonneg
  have hgZ_L2 := hsmooth.memLp_gradient_finiteSumObj_comp (memLp_stochZSeq hbdd t)
  have hqAvg_L2 := memLp_stochRoundQuasiAvg hbdd t
  have hqMean_L2 := memLp_stochRoundQuasiMean hbdd t
  have hint_desc : ∫ ω, FObj (zIt (t + 1) ω) ∂μ ≤ ∫ ω, FObj (zIt t ω) ∂μ -
      lam * ∫ ω, ⟪gradient FObj (zIt t ω), qAvg t ω⟫ ∂μ +
      L / 2 * lam ^ 2 * ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ :=
    (integral_le_lin3 (a1 := 1) (a2 := -lam) (a3 := L / 2 * lam ^ 2)
      (hsmooth.integrable_finiteSumObj_comp (memLp_stochZSeq hbdd (t + 1)))
      (hsmooth.integrable_finiteSumObj_comp (memLp_stochZSeq hbdd t))
      (integrable_inner_of_memLp hgZ_L2 hqAvg_L2) (memLp_norm_sq hqAvg_L2) fun ω ↦ by
        rw [stochZSeq_succ_eq hm hlam.ne' hγ_pos.ne' t ω]
        linarith [PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le
          hsmooth.hasLipschitzGrad_finiteSumObj (zIt t ω) (qAvg t ω) lam]).trans_eq (by ring)
  have h_inn_eq : ∫ ω, ⟪gradient FObj (zIt t ω), qAvg t ω⟫ ∂μ =
      ∫ ω, ⟪gradient FObj (zIt t ω), qMeanAvg t ω⟫ ∂μ := by
    have hni : ∀ i k, Integrable (fun ω ↦ ⟪gradient FObj (zIt t ω), qNoise t i k ω⟫) μ :=
      fun i k ↦ integrable_inner_of_memLp hgZ_L2 (memLp_stochQuasiGradNoise hbdd t i k)
    have hfun : (fun ω ↦ ⟪gradient FObj (zIt t ω), qAvg t ω⟫) = fun ω ↦
        ⟪gradient FObj (zIt t ω), qMeanAvg t ω⟫ + (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (γWt k / γSum) * ⟪gradient FObj (zIt t ω), qNoise t i k ω⟫ := funext fun ω ↦ by
      simp_rw [← real_inner_smul_right, ← inner_sum]
      rw [← real_inner_smul_right, ← inner_add_right]; congr 1
      simp only [stochRoundQuasiAvg_apply, stochRoundQuasiMean_apply, ← smul_add,
        ← Finset.sum_add_distrib]
      exact congrArg ((m : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
        fun k hk ↦ by rw [stochQuasiGrad_eq_mean_add_noise ℱ μ α K g1 g2 t i
          (Finset.mem_range.1 hk) ω, smul_add])
    rw [hfun, integral_add (integrable_inner_of_memLp hgZ_L2 hqMean_L2) (integrable_avg_sum hni),
      integral_avg_sum_mul hni, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_inner_grad_stochQuasiGradNoise_eq_zero hsmooth hbdd t i k, mul_zero],
      mul_zero, add_zero]
  have hint_eq : -lam * ∫ ω, ⟪gradient FObj (zIt t ω), qMeanAvg t ω⟫ ∂μ ≤
      (lam / 2) * ∫ ω, ‖qMeanAvg t ω - gradient FObj (zIt t ω)‖ ^ 2 ∂μ -
      (lam / 2) * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ -
      (lam / 2) * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ :=
    (integral_const_mul (-lam) _).symm.trans_le ((integral_le_lin3 (a1 := lam / 2)
      (a2 := -(lam / 2)) (a3 := -(lam / 2)) ((integrable_inner_of_memLp hgZ_L2
        hqMean_L2).const_mul (-lam)) (integrable_sub_norm_sq hqMean_L2 hgZ_L2)
      (memLp_norm_sq hgZ_L2) (memLp_norm_sq hqMean_L2) fun ω ↦ by
        rw [norm_sub_sq_real, real_inner_comm]; linarith).trans_eq (by ring))
  have h_diff_int : ∀ i k, Integrable (fun ω ↦
      ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2) μ := fun i k ↦ integrable_sub_norm_sq
    (memLp_stochQuasiGradMean hbdd t i k) (hsmooth.memLp_gradient_comp i (memLp_stochZSeq hbdd t))
  have hmono : ∫ ω, ‖qMeanAvg t ω - gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∑ k ∈ Finset.range K, (γWt k / γSum) *
        ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ :=
    (integral_mono (integrable_sub_norm_sq hqMean_L2 hgZ_L2) (integrable_avg_sum h_diff_int)
      fun ω ↦ by
      rw [show qMeanAvg t ω - gradient FObj (zIt t ω) = (m : ℝ)⁻¹ • ∑ i : Fin m,
          ∑ k ∈ Finset.range K, (γWt k / γSum) • (qMean t i k ω - gradient (F_loc i) (zIt t ω))
          from by
        rw [stochRoundQuasiMean_apply, hsmooth.gradient_finiteSumObj, ← smul_sub,
          ← Finset.sum_sub_distrib]
        exact congrArg ((m : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            sum_proxWeight_div_eq_one hγ_pos.ne', one_smul])]
      exact (norm_finAvg_sq_le hm _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        norm_weightedSum_sq_le (fun k _ ↦ div_nonneg (proxWeight_nonneg hη.le hlam hle K k)
          hγ_pos.le) (sum_proxWeight_div_eq_one hγ_pos.ne') _)
        (inv_nonneg.2 (by positivity)))).trans_eq (integral_avg_sum_mul h_diff_int)
  have hvar : ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ +
      24 * (η_l / lam) * σ_l ^ 2 :=
    integral_norm_stochRoundQuasiAvg_sq_le hsmooth hbdd hm hη hlam hle hK hα0 hα1 hρ t
  have hvar_sc : L / 2 * lam ^ 2 * ∫ ω, ‖qAvg t ω‖ ^ 2 ∂μ ≤
      L * lam ^ 2 * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ + 12 * L * η_l * lam * σ_l ^ 2 :=
    (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq (by field_simp [hlam.ne']; ring)
  rw [h_inn_eq] at hint_desc
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ lam / 2)]
end DescentProps

section StepDrift
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_g σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "FObj" => TauCeti.finiteSumObj F_loc
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "xGlob" => stochGlobal η_l lam α K x0 g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K

private lemma norm_gradient_client_sq_le
    (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m) (x x0 z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (F_loc i) x‖ ^ 2 ≤ 6 * L ^ 2 * ‖x - x0‖ ^ 2 + 6 * L ^ 2 * ‖x0 - z‖ ^ 2 +
      3 * ‖gradient (F_loc i) z - gradient FObj z‖ ^ 2 + 3 * ‖gradient FObj z‖ ^ 2 := by
  have h3 := (show ‖gradient (F_loc i) x‖ ^ 2 = ‖(gradient (F_loc i) x - gradient (F_loc i) z) +
      (gradient (F_loc i) z - gradient FObj z) + gradient FObj z‖ ^ 2 by congr 1; abel_nf) ▸
    norm_add₃_sq_le_three_mul (gradient (F_loc i) x - gradient (F_loc i) z)
      (gradient (F_loc i) z - gradient FObj z) (gradient FObj z)
  have hlip_sq := (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth.client i).lipschitz x z) 2).trans_eq
    (by ring : _ = L ^ 2 * ‖x - z‖ ^ 2)
  have hxz : ‖x - z‖ ^ 2 ≤ 2 * ‖x - x0‖ ^ 2 + 2 * ‖x0 - z‖ ^ 2 :=
    (show ‖x - z‖ ^ 2 = ‖(x - x0) + (x0 - z)‖ ^ 2 by congr 1; abel_nf) ▸ norm_add_sq_le_two_mul _ _
  nlinarith [sq_nonneg L]
private lemma round_base_drift_reg [IsFiniteMeasure μ] (hsmooth : IsSmoothClientFamily L F_loc)
    (hbdd : HB) (t : ℕ) (i : Fin m) (c_trk c_het c_grad c_var : ℝ) :
    StronglyMeasurable[ℱ (t * K)] (fun ω ↦ c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) ∧
    Integrable (fun ω ↦ c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) μ := by
  have hx0_m := stronglyMeasurable_stochGlobal hbdd t; have hz_m :=
    stronglyMeasurable_stochZSeq hbdd t
  have hgi_m := hsmooth.stronglyMeasurable_gradient_comp i hz_m
  have hgF_m := hsmooth.stronglyMeasurable_gradient_finiteSumObj_comp hz_m
  have hx0_l2 := memLp_stochGlobal hbdd t; have hz_l2 := memLp_stochZSeq hbdd t
  have hgi_l2 := hsmooth.memLp_gradient_comp i hz_l2
  have hgF_l2 := hsmooth.memLp_gradient_finiteSumObj_comp hz_l2
  exact ⟨(((((hx0_m.sub hz_m).norm.pow 2).const_mul _).add (((hgi_m.sub hgF_m).norm.pow 2).const_mul
      _)).add ((hgF_m.norm.pow 2).const_mul _)).add stronglyMeasurable_const,
    ((((integrable_sub_norm_sq hx0_l2 hz_l2).const_mul _).add ((integrable_sub_norm_sq hgi_l2
      hgF_l2).const_mul _)).add ((memLp_norm_sq hgF_l2).const_mul _)).add (integrable_const _)⟩
private lemma round_client_drift_condExp_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    {t : ℕ} {c_loc c_trk c_het c_grad c_var : ℝ} (hc_het : 0 ≤ c_het) {F : Fin m → ℕ → Ω → ℝ}
    (hstep : ∀ (i : Fin m) {k : ℕ} (_hk : k < K), μ[F i k | ℱ (t * K + k)] ≤ᵐ[μ] fun ω ↦
      c_loc * ‖xLoc t i k ω - xGlob t ω‖ ^ 2 + c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      c_het * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
      c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var) :
    ∀ᵐ ω ∂μ, (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) *
      μ[F i k | ℱ (t * K)] ω ≤ c_loc * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γSum) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | ℱ (t * K)] ω) +
      (c_trk * lam ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2) *
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 +
      c_het * σ_g ^ 2 + c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var := by
  set γ := γSum; let m0 := ℱ (t * K); have hγ_pos : 0 < γ := proxWeightSum_pos hη hlam hle hK
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'; let B : Fin m → Ω → ℝ := fun i ω ↦
    c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 + c_het * ‖gradient (F_loc i) (zIt t ω) -
      gradient FObj (zIt t ω)‖ ^ 2 + c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var
  have hB_reg := fun i ↦ round_base_drift_reg hsmooth hbdd t i c_trk c_het c_grad c_var
  have hm0_step : ∀ (i : Fin m) {k : ℕ} (hk : k < K), μ[F i k | m0] ≤ᵐ[μ] fun ω ↦
      c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + B i ω := fun i {k} hk ↦ by
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _) (hB_reg i).1 (hB_reg i).2
    have hmono := condExp_mono_lin_add (m := m0) c_loc 1 integrable_condExp
      (integrable_sub_norm_sq (memLp_stochLocal hbdd t i hk.le) (memLp_stochGlobal hbdd t))
      (hB_reg i).2 ((hstep i hk).mono fun ω hω ↦ by dsimp only [B]; linarith)
    filter_upwards [(ℱ.condExp_condExp (F i k) (Nat.le_add_right (t * K) k)).symm, hmono]
      with ω ht hm1
    have ht' : μ[F i k | m0] ω = μ[μ[F i k | ℱ (t * K + k)] | m0] ω := ht
    have hidem' : μ[B i | m0] ω = B i ω := congrFun hidem ω
    have hm1' : μ[μ[F i k | ℱ (t * K + k)] | m0] ω ≤
        c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + 1 * μ[B i | m0] ω := hm1
    linarith
  have hall : ∀ᵐ ω ∂μ, ∀ (i : Fin m) (k : ℕ), k < K →
      μ[F i k | m0] ω ≤ c_loc * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + B i ω :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ if hk : k < K then
      (hm0_step i hk).mono fun _ h _ ↦ h else Filter.Eventually.of_forall fun _ h ↦ (hk h).elim
  filter_upwards [hall] with ω hst
  have hk_sum : ∀ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γ) * μ[F i k | m0] ω ≤
      c_loc * ∑ k ∈ Finset.range K, (γWt k / γ) *
        μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω + B i ω := fun i ↦ by
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (hst i k (Finset.mem_range.1 hk))
      (div_nonneg (proxWeight_nonneg hη.le hlam hle K k) hγ_pos.le)).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, mul_left_comm]
    dsimp only [γ]; rw [sum_proxWeight_div_eq_one hγ_pos.ne', one_mul]
  have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    hk_sum i) (inv_nonneg.2 (Nat.cast_nonneg m))
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at havg
  have hB_avg : (m : ℝ)⁻¹ * ∑ i : Fin m, B i ω ≤
      (c_trk * lam ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2) * ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 +
      c_het * σ_g ^ 2 + c_grad * ‖gradient FObj (zIt t ω)‖ ^ 2 + c_var := by
    dsimp only [B]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hmc : ∀ a c : ℝ, (m : ℝ)⁻¹ * (a * ((m : ℝ) * c)) = a * c := fun a c ↦ by field_simp [hmR]
    have h_track : c_trk * ‖xGlob t ω - zIt t ω‖ ^ 2 = (c_trk * lam ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2) *
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 := by
      rw [stochGlobal_sub_stochZSeq_eq hm hlam.ne' hγ_pos.ne' t ω, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; dsimp only [γ]; ring
    rw [hmc, hmc, (by field_simp [hmR] : (m : ℝ)⁻¹ * ((m : ℝ) * c_var) = c_var), h_track]
    linarith [mul_le_mul_of_nonneg_left (hhetero.bound (zIt t ω)) hc_het]
  nlinarith [show (m : ℝ)⁻¹ * (c_loc * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γ) *
    μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω) = c_loc * ((m : ℝ)⁻¹ * ∑ i : Fin m,
    ∑ k ∈ Finset.range K, (γWt k / γ) *
      μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | m0] ω) by ring]
private lemma step_drift_client_step_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 3) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun ω ↦ 8 * L ^ 2 * ‖xLoc t i k ω - xGlob t ω‖ ^ 2 +
        8 * L ^ 2 * ‖xGlob t ω - zIt t ω‖ ^ 2 +
        6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
        6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient FObj (zIt t ω)‖ ^ 2 +
        2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 := by
  let mk := ℱ (t * K + k); let x := xLoc t i k; let xe := xExt t i k
  let Rbase : Ω → ℝ := fun ω ↦ 8 * L ^ 2 * ‖xGlob t ω - zIt t ω‖ ^ 2 +
    6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 +
    6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient FObj (zIt t ω)‖ ^ 2 + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2
  let Rfull : Ω → ℝ := fun ω ↦ 8 * L ^ 2 * ‖x ω - xGlob t ω‖ ^ 2 + Rbase ω
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i
    (stronglyMeasurable_stochLocal hbdd t i hk.le)
  have hgx_l2 := hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le)
  have hgxE_l2 := hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)
  have hg1_l2 := hbdd.memLp_g1 t i hk
  have hidem_gx := condExp_of_stronglyMeasurable (ℱ.le _) hgx_m (hgx_l2.integrable one_le_two)
  have he1_zero : μ[fun ω ↦ g1 t i k ω - gradient (F_loc i) (x ω) | mk] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hg1_l2.integrable one_le_two) (hgx_l2.integrable one_le_two) mk,
      hbdd.condExp_g1 t i hk] with ω hsub hunb
    change μ[g1 t i k - fun ω' ↦ gradient (F_loc i) (x ω') | mk] ω = 0
    dsimp only [mk, x] at hsub hunb hidem_gx ⊢; rw [hsub, Pi.sub_apply, hunb, hidem_gx, sub_self]
  have hg1_sq := ProbabilityTheory.condExp_norm_add_sq_ae_le_of_condExp_zero
    (ℱ := roundFiltration ℱ K t) (k := k) hgx_m hgx_l2 (hg1_l2.sub hgx_l2) he1_zero
    (Filter.Eventually.of_forall fun ω ↦ show g1 t i k ω = gradient (F_loc i) (x ω) +
      (g1 t i k ω - gradient (F_loc i) (x ω)) by abel_nf) (hbdd.condVar_g1 t i hk)
  have hdiff_l2 := hgxE_l2.sub hgx_l2
  have hdiff_mono := condExp_mono (m := mk) (μ := μ) (hdiff_l2.integrable_norm_pow (by norm_num))
    ((memLp_norm_sq hg1_l2).const_mul (L ^ 2 * ρ ^ 2)) (Filter.Eventually.of_forall fun ω ↦ by
      have hlip := ((hsmooth.client i).lipschitz (xe ω) (x ω)).trans (by
        rw [show xe ω - x ω = ρ • g1 t i k ω by
          simp [xe, x, stochExtraPoint_apply, fedSpeedExtraPoint_apply], norm_smul,
            Real.norm_eq_abs])
      exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq
        (by rw [mul_pow, mul_pow, sq_abs, ← mul_assoc]))
  have hmk_ae : (fun ω ↦ ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2) ≤ᵐ[μ] Rfull := by
    filter_upwards [stochQuasiGradMean_ae_eq hsmooth hbdd t i hk,
      condExp_sub (hgxE_l2.integrable one_le_two) (hgx_l2.integrable one_le_two) mk,
      condExp_norm_condExp_sq_le mk (ℱ.le _) hdiff_l2, hdiff_mono,
      condExp_smul (L ^ 2 * ρ ^ 2) (fun ω ↦ ‖g1 t i k ω‖ ^ 2) mk, hg1_sq] with
        ω hM_eq h_sub hj hdm hsm hg1
    have hdm' : μ[fun ω' ↦ ‖gradient (F_loc i) (xe ω') - gradient (F_loc i) (x ω')‖ ^ 2 | mk] ω ≤
        L ^ 2 * ρ ^ 2 * μ[fun ω' ↦ ‖g1 t i k ω'‖ ^ 2 | mk] ω := by
      change μ[fun ω' ↦ (L ^ 2 * ρ ^ 2) * ‖g1 t i k ω'‖ ^ 2 | mk] ω = _ at hsm; rwa [hsm] at hdm
    have h_eb : 2 * α ^ 2 * ‖μ[fun ω' ↦ gradient (F_loc i) (xe ω') -
        gradient (F_loc i) (x ω') | mk] ω‖ ^ 2 ≤
        2 * α ^ 2 * L ^ 2 * ρ ^ 2 * (‖gradient (F_loc i) (x ω)‖ ^ 2 + σ_l ^ 2) :=
      (mul_le_mul_of_nonneg_left (hj.trans (hdm'.trans (mul_le_mul_of_nonneg_left
        (hg1 : μ[fun ω' ↦ ‖g1 t i k ω'‖ ^ 2 | mk] ω ≤
          ‖gradient (F_loc i) (x ω)‖ ^ 2 + σ_l ^ 2) (by positivity)))) (by positivity)).trans_eq
        (by dsimp only [Pi.add_apply]; ring)
    have h_sub' : μ[fun ω' ↦ gradient (F_loc i) (xe ω') - gradient (F_loc i) (x ω') | mk] ω =
        μ[fun ω' ↦ gradient (F_loc i) (xe ω') | mk] ω - gradient (F_loc i) (x ω) := by
      change μ[(fun ω' ↦ gradient (F_loc i) (xe ω')) - (fun ω' ↦ gradient (F_loc i) (x ω')) | mk] ω
        = _; rw [h_sub, Pi.sub_apply, hidem_gx]
    have h2 := norm_add_sq_le_two_mul (gradient (F_loc i) (x ω) - gradient (F_loc i) (zIt t ω))
      (α • μ[fun ω' ↦ gradient (F_loc i) (xe ω') - gradient (F_loc i) (x ω') | mk] ω)
    rw [show (gradient (F_loc i) (x ω) - gradient (F_loc i) (zIt t ω)) + α • μ[fun ω' ↦
        gradient (F_loc i) (xe ω') - gradient (F_loc i) (x ω') | mk] ω =
        qMean t i k ω - gradient (F_loc i) (zIt t ω) by
      rw [hM_eq, h_sub', sub_smul, one_smul, smul_sub]; dsimp only [mk, x, xe]; abel_nf,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    have hlip_sq := (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth.client i).lipschitz
      (x ω) (zIt t ω)) 2).trans_eq (by ring : _ = L ^ 2 * ‖x ω - zIt t ω‖ ^ 2)
    have hxz := (show ‖x ω - zIt t ω‖ ^ 2 =
      ‖(x ω - xGlob t ω) + (xGlob t ω - zIt t ω)‖ ^ 2 by congr 1; abel_nf) ▸
      norm_add_sq_le_two_mul (x ω - xGlob t ω) (xGlob t ω - zIt t ω)
    dsimp only [Rfull, Rbase]
    nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left (norm_gradient_client_sq_le hsmooth i
        (x ω) (xGlob t ω) (zIt t ω)) (by positivity : (0 : ℝ) ≤ 2 * α ^ 2 * L ^ 2 * ρ ^ 2),
      mul_le_mul_of_nonneg_right (show 12 * α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 4 by linarith)
        (show 0 ≤ L ^ 2 * ‖x ω - xGlob t ω‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_right (show 12 * α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 4 by linarith)
        (show 0 ≤ L ^ 2 * ‖xGlob t ω - zIt t ω‖ ^ 2 by positivity)]
  have hB_reg := round_base_drift_reg hsmooth hbdd t i (8 * L ^ 2)
    (6 * α ^ 2 * L ^ 2 * ρ ^ 2) (6 * α ^ 2 * L ^ 2 * ρ ^ 2) (2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2)
  have hRfull_m : StronglyMeasurable[mk] Rfull :=
    ((((stronglyMeasurable_stochLocal hbdd t i hk.le).sub
    ((stronglyMeasurable_stochGlobal hbdd t).mono (ℱ.mono (Nat.le_add_right (t * K) k)))).norm.pow
      2).const_mul _).add (hB_reg.1.mono (ℱ.mono (Nat.le_add_right (t * K) k)))
  have hRfull_i : Integrable Rfull μ := ((integrable_sub_norm_sq (memLp_stochLocal hbdd t i hk.le)
    (memLp_stochGlobal hbdd t)).const_mul _).add hB_reg.2
  have hidem := condExp_of_stronglyMeasurable (ℱ.le _) hRfull_m hRfull_i
  filter_upwards [condExp_mono (m := mk) (μ := μ) (integrable_sub_norm_sq
    (memLp_stochQuasiGradMean hbdd t i k) (hsmooth.memLp_gradient_comp i (memLp_stochZSeq hbdd t)))
    hRfull_i hmk_ae] with ω hm1
  have hm1' : μ[fun ω' ↦ ‖qMean t i k ω' - gradient (F_loc i) (zIt t ω')‖ ^ 2 | mk] ω ≤
      μ[Rfull | mk] ω := hm1
  rw [hidem] at hm1'; dsimp only [Rfull, Rbase, x] at hm1'; linarith
/-- **Step-drift bound `R1.a`** (`text/appendix.tex:526-547`, conditional form). -/
theorem step_drift_mean_condExp_le [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 3) (t : ℕ) :
    (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) *
      μ[fun ω' ↦ ‖qMean t i k ω' - gradient (F_loc i) (zIt t ω')‖ ^ 2 | ℱ (t * K)] ω) ≤ᵐ[μ]
      fun ω ↦ 8 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
          (γWt k / γSum) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | ℱ (t * K)] ω) +
        (8 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2) *
          ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 +
        2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 6 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_g ^ 2 +
        6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient FObj (zIt t ω)‖ ^ 2 := by
  filter_upwards [round_client_drift_condExp_le hsmooth hhetero hbdd hm hη hlam hle hK
    (t := t) (c_loc := 8 * L ^ 2) (c_trk := 8 * L ^ 2)
    (c_het := 6 * α ^ 2 * L ^ 2 * ρ ^ 2) (c_grad := 6 * α ^ 2 * L ^ 2 * ρ ^ 2)
    (c_var := 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2) (by positivity)
    (F := fun i k ω ↦ ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2)
    (fun i {k} hk ↦ step_drift_client_step_le hsmooth hbdd hρ t i hk)] with ω hω
  change _ ≤ _ at hω; rw [show 8 * L ^ 2 * lam ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 =
      8 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 by ring] at hω; linarith
/-- **Step-drift bound `R1.a`** (`text/appendix.tex:526-547`, unconditional integral form). -/
theorem step_drift_mean_integral_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 0 < K)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 3) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (γWt k / γSum) * ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ ≤
      8 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γSum) * ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ) +
      (8 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2) *
        ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2 ∂μ +
      2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 6 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_g ^ 2 +
      6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ := by
  let L0 : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) *
    μ[fun ω' ↦ ‖qMean t i k ω' - gradient (F_loc i) (zIt t ω')‖ ^ 2 | ℱ (t * K)] ω
  let R1 : Ω → ℝ := fun ω ↦ 8 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
    (γWt k / γSum) * μ[fun ω' ↦ ‖xLoc t i k ω' - xGlob t ω'‖ ^ 2 | ℱ (t * K)] ω)
  let R2 : Ω → ℝ := fun ω ↦ (8 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2) *
    ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2
  let R3 : Ω → ℝ := fun ω ↦ 6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ‖gradient FObj (zIt t ω)‖ ^ 2
  have hG : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gHat t i ω‖ ^ 2) μ :=
    ((memLp_finsetSum Finset.univ fun i _ ↦ memLp_stochProxControl hbdd t i).const_smul
      (m : ℝ)⁻¹).integrable_norm_pow (by norm_num)
  have hint := integral_le_of_ae_add3_const (integrable_avg_sum fun _ _ ↦ integrable_condExp :
      Integrable L0 μ)
    ((integrable_avg_sum fun _ _ ↦ integrable_condExp).const_mul (8 * L ^ 2) : Integrable R1 μ)
    (hG.const_mul _ : Integrable R2 μ)
    ((memLp_norm_sq
      (hsmooth.memLp_gradient_finiteSumObj_comp (memLp_stochZSeq hbdd t))).const_mul _ :
      Integrable R3 μ)
    (c := 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 6 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_g ^ 2)
    ((step_drift_mean_condExp_le hsmooth hhetero hbdd hm hη hlam hle hK hρ t).mono fun ω hω ↦ by
      change L0 ω ≤ R1 ω + R2 ω + R3 ω + _; linarith)
  rw [integral_avg_sum_mul fun _ _ ↦ integrable_condExp, integral_const_mul (8 * L ^ 2) _,
    integral_avg_sum_mul fun _ _ ↦ integrable_condExp, integral_const_mul,
    integral_const_mul] at hint
  simp_rw [integral_condExp (ℱ.le _)] at hint; linarith
end StepDrift
end SmoothDescent
end Papers.arxiv_2302_10429
