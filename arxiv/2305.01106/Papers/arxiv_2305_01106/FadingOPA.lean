module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01106.FadingAlgorithm
public import Papers.arxiv_2305_01106.FixedOrthogonal
public import Papers.arxiv_2305_01106.RayleighTwoByN

import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fading MIMO Capacity Theorems (Propositions 3–6) and Example 2

This module formalizes the i.i.d. fading orthogonal MIMO capacity theorem (Section IV Proposition 3
and Appendix C Lemma 1, under sharp logarithmic integrability `Integrable (fun ω ↦ log (1 + g i ω))`
on any finite/probability measure space, plus Special Cases 1–2), the i.i.d. Rayleigh fading MISO,
$2 \times n$ MIMO, and general $n \times m$ MIMO capacity theorems (Propositions 4, 5, and 6), and
the 8-antenna, 3-group fading benchmark (Section V Example 2) from Khojastehnia, Lambadaris,
Gohary, and Loyka (`arXiv:2305.01106v1`), under standard Lean axioms.

## Main declarations

* **Proposition 3 & Appendix C Lemma 1 (Fading Orthogonal MIMO)**:
  `fadingOrthogonalObj`, `fadingOrthogonalCovObj`, `integrable_log_one_add_of_integrable`,
  `integrable_sum_log_fadingOrthogonal`, `fadingOrthogonalObj_eq_sum_integral`,
  `fadingOrthogonalObj_comp_perm`, `concaveOn_fadingOrthogonalObj`, `fadingOrthogonalObj_mono`,
  `isSchurConcaveOn_fadingOrthogonalObj`, `isMaxOn_fadingOrthogonalObj_fadingOPA`,
  `isMaxOn_fadingOrthogonalCovObj_fadingOptimalCov`,
  `fadingOrthogonalObj_fadingOPA_eq_tpc`, `fadingOrthogonalObj_fadingOPA_eq_pgpc`.
* **Propositions 4, 5, and 6 (Rayleigh Fading MISO, $2 \times n$, and General MIMO)**:
  `ergodicMisoRate`, `ergodicMisoDiagRate`, `ergodicMisoRate_eq_ergodicMimoRate_one`,
  `ergodicMisoDiagRate_eq_ergodicMisoRate`, `ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one`,
  `isSchurConcaveOn_ergodicMisoDiagRate`, `isMaxOn_ergodicMisoDiagRate_fadingOPA`,
  `isMaxOn_ergodicMisoRate_fadingOptimalCov`, `isMaxOn_ergodicMimoDiagRate_fin2_fadingOPA`,
  `isMaxOn_ergodicMimoRate_fin2_fadingOptimalCov`, `isMaxOn_ergodicMimoDiagRate_fadingOPA`,
  `isMaxOn_ergodicMimoRate_fadingOptimalCov`, `isMaxOn_tpcCovSet_ergodicMimoRate_isotropic`,
  `isMaxOn_pgpcCovSet_ergodicMimoRate_groupAvgPower`.
* **Section V Example 2 (8-Antenna, 3-Group Fading Benchmark)**:
  `ex2Groups`, `ex2GroupPower`, `ex2Partition`, `ex2Partition_fadingOPA_of_le_six`,
  `ex2Partition_fadingOPA_of_twenty_four_le`, `ex2_isMaxOn_ergodicMimoRate`,
  `ex2_fadingOrthogonalObj_expMeasure_eq`, `ex2_fadingOrthogonalObj_expMeasure_eq_neg_ei`,
  `ex2_fadingOrthogonalObj_le_jensen`.

## Source correspondence

- Section IV Proposition 3 & Special Cases 1–2 (`\label{eq.C^*-fading-orthogonal}`, lines 250–328):
  `fadingOrthogonalObj`, `isMaxOn_fadingOrthogonalObj_fadingOPA`,
  `isMaxOn_fadingOrthogonalCovObj_fadingOptimalCov`,
  `fadingOrthogonalObj_fadingOPA_eq_tpc`, `fadingOrthogonalObj_fadingOPA_eq_pgpc`.
- Appendix C Lemma 1 (`\label{lemma.Schur-concave}`, lines 570–597):
  `isSchurConcaveOn_fadingOrthogonalObj`.
- Section IV Propositions 4–6 (`\label{prop.MISO-fading}`, lines 330–381):
  `isMaxOn_ergodicMisoRate_fadingOptimalCov`, `isMaxOn_ergodicMimoRate_fin2_fadingOptimalCov`,
  `isMaxOn_ergodicMimoRate_fadingOptimalCov`.
- Section V Example 2 (`\label{eq.Ex2PGPC}`–`\label{eq.uppC}`, lines 409–433):
  `ex2Partition`, `ex2Partition_fadingOPA_of_le_six`, `ex2Partition_fadingOPA_of_twenty_four_le`,
  `ex2_fadingOrthogonalObj_expMeasure_eq`, `ex2_fadingOrthogonalObj_expMeasure_eq_neg_ei`,
  `ex2_fadingOrthogonalObj_le_jensen`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III errata.
-/

public section

noncomputable section

open Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2305_01106

/-! ### 1. Proposition 3 & Appendix C Lemma 1: Fading Orthogonal MIMO Channel -/

/-- Ergodic mutual-information rate `C({p_i}) = E[∑_{i=1}^m ln(1 + g_i p_i)]` of a fading
orthogonal MIMO channel. -/
def fadingOrthogonalObj {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Fin m → Ω → ℝ) (p : Fin m → ℝ) : ℝ :=
  ∫ ω, (∑ i : Fin m, Real.log (1 + g i ω * p i)) ∂μ

theorem fadingOrthogonalObj_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Fin m → Ω → ℝ) (p : Fin m → ℝ) :
    fadingOrthogonalObj μ g p = ∫ ω, (∑ i : Fin m, Real.log (1 + g i ω * p i)) ∂μ := by rfl

/-- Covariance-level ergodic rate `E[ln|I + D(g_i(ω)) R|]` of a fading orthogonal MIMO channel. -/
def fadingOrthogonalCovObj {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Fin m → Ω → ℝ) (R : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∫ ω, fixedMimoRate (Matrix.diagonal fun i ↦ (g i ω : ℂ)) R ∂μ

theorem fadingOrthogonalCovObj_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Fin m → Ω → ℝ) (R : Matrix (Fin m) (Fin m) ℂ) :
    fadingOrthogonalCovObj μ g R =
      ∫ ω, fixedMimoRate (Matrix.diagonal fun i ↦ (g i ω : ℂ)) R ∂μ := by rfl

/-- Convenience bridge: any nonnegative integrable random variable `g` satisfies the logarithmic
integrability condition `Integrable (fun ω ↦ Real.log (1 + g ω)) μ`. -/
theorem integrable_log_one_add_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ ω, 0 ≤ g ω) :
    Integrable (fun ω ↦ Real.log (1 + g ω)) μ := by
  simpa only [mul_one] using integrable_log_one_add_mul_of_nonneg hg_int hg_nn zero_le_one

/-- Integrability of `ω ↦ ∑_i ln(1 + g_i(ω) p_i)` under sharp logarithmic integrability
`Integrable (fun ω ↦ log (1 + g i ω)) μ` on any finite measure space. -/
theorem integrable_sum_log_fadingOrthogonal {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} {p : Fin m → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (hp : ∀ i, 0 ≤ p i) :
    Integrable (fun ω ↦ ∑ i : Fin m, Real.log (1 + g i ω * p i)) μ :=
  integrable_finsetSum _ fun i _ ↦
    integrable_log_one_add_mul_of_integrable_log (hg_meas i) (hg_log i) (hg_nn i) (hp i)

theorem fadingOrthogonalObj_eq_sum_integral {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} {p : Fin m → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (hp : ∀ i, 0 ≤ p i) :
    fadingOrthogonalObj μ g p = ∑ i : Fin m, ∫ ω, Real.log (1 + g i ω * p i) ∂μ :=
  integral_finsetSum _ fun i _ ↦
    integrable_log_one_add_mul_of_integrable_log (hg_meas i) (hg_log i) (hg_nn i) (hp i)

/-- Permutation invariance of `fadingOrthogonalObj` under identically distributed channel gains
and sharp logarithmic integrability. -/
theorem fadingOrthogonalObj_comp_perm {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (σ : Equiv.Perm (Fin m)) :
    fadingOrthogonalObj μ g (p ∘ σ) = fadingOrthogonalObj μ g p := by
  have hpσ : ∀ i : Fin m, 0 ≤ (p ∘ σ) i := fun i ↦ hp (σ i)
  rw [fadingOrthogonalObj_eq_sum_integral hg_meas hg_log hg_nn hpσ,
    fadingOrthogonalObj_eq_sum_integral hg_meas hg_log hg_nn hp]
  have hterm : ∀ i : Fin m,
      (∫ ω, Real.log (1 + g i ω * (p ∘ σ) i) ∂μ) =
        ∫ ω, Real.log (1 + g (σ i) ω * p (σ i)) ∂μ := fun i ↦ by
    have hmeas : Measurable (fun x : ℝ ↦ Real.log (1 + x * p (σ i))) := by fun_prop
    exact ((hg_id i (σ i)).comp hmeas).integral_eq
  simp_rw [hterm]; exact Equiv.sum_comp σ fun j ↦ ∫ ω, Real.log (1 + g j ω * p j) ∂μ

private lemma log_one_add_mul_concave_comb {c x y a b : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log (1 + c * x) + b * Real.log (1 + c * y) ≤
      Real.log (1 + c * (a * x + b * y)) := by
  set u := 1 + c * x; set v := 1 + c * y; set w := 1 + c * (a * x + b * y)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hw : 0 < w := by positivity
  have hcomb : a * u + b * v = w := by dsimp only [u, v, w]; linear_combination hab
  have h1 : a * (Real.log u - Real.log w) ≤ a * (u / w - 1) := by
    rw [← Real.log_div hu.ne' hw.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hw)) ha
  have h2 : b * (Real.log v - Real.log w) ≤ b * (v / w - 1) := by
    rw [← Real.log_div hv.ne' hw.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hw)) hb
  have h3 : a * (u / w - 1) + b * (v / w - 1) = 0 := by
    calc a * (u / w - 1) + b * (v / w - 1) = (a * u + b * v) / w - (a + b) := by ring
      _ = 0 := by rw [hcomb, hab, div_self hw.ne', sub_self]
  have h4 : a * (Real.log u - Real.log w) + b * (Real.log v - Real.log w) =
      a * Real.log u + b * Real.log v - (a + b) * Real.log w := by ring
  linarith [add_le_add h1 h2, show (a + b) * Real.log w = Real.log w by rw [hab, one_mul]]

/-- Concavity of `fadingOrthogonalObj` on `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}` under sharp
logarithmic integrability. -/
theorem concaveOn_fadingOrthogonalObj {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) :
    ConcaveOn ℝ {p : Fin m → ℝ | ∀ i, 0 ≤ p i} (fadingOrthogonalObj μ g) := by
  refine ⟨fun p hp q hq a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)), ?_⟩
  intro p hp q hq a b ha hb hab
  have hpq : ∀ i : Fin m, 0 ≤ (a • p + b • q) i := fun i ↦
    add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))
  have hint_p := integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hp
  have hint_q := integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hq
  have hint_pq := integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hpq
  simp only [fadingOrthogonalObj_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_p.const_mul a) (hint_q.const_mul b)]
  refine integral_mono ((hint_p.const_mul a).add (hint_q.const_mul b)) hint_pq fun ω ↦ ?_
  dsimp only; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    log_one_add_mul_concave_comb (hg_nn i ω) (hp i) (hq i) ha hb hab

/-- Coordinatewise monotonicity of `fadingOrthogonalObj` on nonnegative power vectors under sharp
logarithmic integrability. -/
theorem fadingOrthogonalObj_mono {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (hpq : p ≤ q) :
    fadingOrthogonalObj μ g p ≤ fadingOrthogonalObj μ g q := by
  have hq : ∀ i, 0 ≤ q i := fun i ↦ (hp i).trans (hpq i)
  refine integral_mono (integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hp)
    (integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hq)
    fun ω ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < 1 + g i ω * p i := by linarith [mul_nonneg (hg_nn i ω) (hp i)]
  exact Real.log_le_log hpos
    (add_le_add_right (mul_le_mul_of_nonneg_left (hpq i) (hg_nn i ω)) 1)

/-- **Appendix C Lemma 1**: `fadingOrthogonalObj μ g` is
Schur-concave on `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}` under sharp logarithmic integrability and
identical marginal distributions (proved via canonical
`ConcaveOn.isSchurConcaveOn_of_isPermInvariantOn`). -/
theorem isSchurConcaveOn_fadingOrthogonalObj {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ) :
    TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} (fadingOrthogonalObj μ g) :=
  (concaveOn_fadingOrthogonalObj hg_meas hg_log hg_nn).isSchurConcaveOn_of_isPermInvariantOn
    TauCeti.isSymmetricSet_nonneg
    (TauCeti.isPermInvariantOn_iff.mpr fun _ hp σ ↦
      fadingOrthogonalObj_comp_perm hg_meas hg_log hg_nn hg_id hp σ)

/-- **Proposition 3 (`\label{prop.algorithm}`, power-vector level)**: under sharp logarithmic
integrability and identically distributed nonnegative channel gains, Algorithm 1's `cfg.fadingOPA`
maximizes `fadingOrthogonalObj μ g` over `cfg.feasiblePowerSet`. -/
theorem isMaxOn_fadingOrthogonalObj_fadingOPA {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} (cfg : AntennaGroupPartition m s)
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ) :
    IsMaxOn (fadingOrthogonalObj μ g) cfg.feasiblePowerSet cfg.fadingOPA :=
  isMaxOn_fadingOPA_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_fadingOrthogonalObj hg_meas hg_log hg_nn hg_id)
    (fun _ _ hp hpq ↦ fadingOrthogonalObj_mono hg_meas hg_log hg_nn hp hpq)

private theorem integrable_fixedMimoRate_diagonal {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ}
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    Integrable (fun ω ↦ fixedMimoRate (Matrix.diagonal fun i ↦ (g i ω : ℂ)) R) μ := by
  have hdiag_nn : ∀ i : Fin m, 0 ≤ (R i i).re := fun i ↦ by
    simpa [diagVec_apply] using diagVec_nonneg_of_posSemidef hR i
  have hdom := integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hdiag_nn
  have hmeas_rate : Measurable (fun v : Fin m → ℝ ↦
      fixedMimoRate (Matrix.diagonal fun i ↦ (v i : ℂ)) R) := by
    have hmat : Continuous (fun v : Fin m → ℝ ↦
        (1 : Matrix (Fin m) (Fin m) ℂ) +
          (Matrix.diagonal fun i ↦ (v i : ℂ)) * R) := by
      refine continuous_const.add (Continuous.matrix_mul (continuous_matrix fun i j ↦ ?_)
        continuous_const)
      dsimp only [Matrix.diagonal_apply]; split_ifs
      · exact Complex.continuous_ofReal.comp (continuous_apply i)
      · exact continuous_const
    simp_rw [fixedMimoRate_def]
    exact Real.measurable_log.comp (Complex.continuous_re.comp hmat.matrix_det).measurable
  have hae_g : AEMeasurable (fun ω ↦ fun i : Fin m ↦ g i ω) μ := AEMeasurable.of_eval hg_meas
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ fixedMimoRate (Matrix.diagonal fun i ↦ (g i ω : ℂ)) R) μ :=
    (hmeas_rate.comp_aemeasurable hae_g).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  have hle := fixedMimoRate_diagonal_le_fixedOrthogonalObj (fun i ↦ hg_nn i ω) hR
  rw [fixedOrthogonalObj_def] at hle
  have h0 : 0 ≤ fixedMimoRate (Matrix.diagonal fun i ↦ (g i ω : ℂ)) R := by
    let D_half : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal fun i ↦ (Real.sqrt (g i ω) : ℂ)
    have hconj : D_halfᴴ = D_half := by
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [D_half]
      · simp [D_half, Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ (Ne.symm hrc)]
    have hsq : D_half * D_half = Matrix.diagonal fun i ↦ (g i ω : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal
        (funext fun i ↦ by exact_mod_cast Real.mul_self_sqrt (hg_nn i ω))
    have hdet : (1 + (Matrix.diagonal fun i ↦ (g i ω : ℂ)) * R).det =
        (1 + D_half * R * D_halfᴴ).det := by
      rw [hconj, ← hsq, Matrix.mul_assoc, Matrix.det_one_add_mul_comm D_half (D_half * R),
        Matrix.mul_assoc]
    rw [fixedMimoRate_def, hdet]; exact log_det_re_nonneg_one_add_mul_conjTranspose D_half hR
  rw [Real.norm_of_nonneg h0]; exact hle

/-- For any diagonal transmit covariance `diagComplex p` with `0 ≤ p`,
`fadingOrthogonalCovObj μ g (diagComplex p) = fadingOrthogonalObj μ g p`. -/
theorem fadingOrthogonalCovObj_diagComplex {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Fin m → Ω → ℝ} {p : Fin m → ℝ}
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (hp : ∀ i, 0 ≤ p i) :
    fadingOrthogonalCovObj μ g (diagComplex p) = fadingOrthogonalObj μ g p := by
  rw [fadingOrthogonalCovObj_def, fadingOrthogonalObj_def, diagComplex_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [fixedMimoRate_diagonal_diagonal (fun i ↦ hg_nn i ω) hp, fixedOrthogonalObj_def]

/-- **Proposition 3 (`\label{prop.algorithm}`, covariance level)**: under sharp logarithmic
integrability and identically distributed nonnegative channel gains, the diagonal covariance
`cfg.fadingOptimalCov` maximizes `fadingOrthogonalCovObj μ g` over `cfg.feasibleCovSet`. -/
theorem isMaxOn_fadingOrthogonalCovObj_fadingOptimalCov {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} (cfg : AntennaGroupPartition m s)
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ) :
    IsMaxOn (fadingOrthogonalCovObj μ g) cfg.feasibleCovSet cfg.fadingOptimalCov := by
  intro R hR
  change fadingOrthogonalCovObj μ g R ≤ fadingOrthogonalCovObj μ g cfg.fadingOptimalCov
  rw [AntennaGroupPartition.fadingOptimalCov_def,
    fadingOrthogonalCovObj_diagComplex hg_nn cfg.fadingOPA_nonneg]
  have hdiag_mem : (fun i ↦ (R i i).re) ∈ cfg.feasiblePowerSet :=
    cfg.diag_mem_feasiblePowerSet_of_mem_feasibleCovSet hR
  have hR_psd : R.PosSemidef := (cfg.mem_feasibleCovSet_iff.mp hR).1
  have hdiag_nn : ∀ i : Fin m, 0 ≤ (R i i).re := (cfg.mem_feasiblePowerSet_iff.mp hdiag_mem).1
  have hhad : fadingOrthogonalCovObj μ g R ≤ fadingOrthogonalObj μ g (fun i ↦ (R i i).re) := by
    refine integral_mono (integrable_fixedMimoRate_diagonal hg_meas hg_log hg_nn hR_psd)
      (integrable_sum_log_fadingOrthogonal hg_meas hg_log hg_nn hdiag_nn) fun ω ↦ ?_
    have h := fixedMimoRate_diagonal_le_fixedOrthogonalObj (fun i ↦ hg_nn i ω) hR_psd
    rw [fixedOrthogonalObj_def] at h
    exact h
  exact hhad.trans
    (isMaxOn_fadingOrthogonalObj_fadingOPA cfg hg_meas hg_log hg_nn hg_id hdiag_mem)

/-- **Section IV Special Case 1 (`\label{eq.special1}`, lines 315–321)**: when
`P_T / m ≤ P_j / |I(j)|` for all groups `j` (`0 < m`), the joint TPC+PGPC optimal fading
orthogonal capacity coincides with the TPC-only capacity `C({P_T / m})` and is achieved by
`cfg.fadingOPA = uniformPower m cfg.totalPower`. -/
theorem fadingOrthogonalObj_fadingOPA_eq_tpc {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} (cfg : AntennaGroupPartition m s)
    (hm : 0 < m) (hle : ∀ j : Fin s, cfg.totalPower / (m : ℝ) ≤ cfg.groupAvgPower j)
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ) :
    fadingOrthogonalObj μ g cfg.fadingOPA =
        fadingOrthogonalObj μ g (uniformPower m cfg.totalPower) ∧
      IsMaxOn (fadingOrthogonalObj μ g) cfg.tpcPowerSet cfg.fadingOPA := by
  have heq := cfg.fadingOPA_eq_uniform_of_le_groupAvgPower hm hle
  refine ⟨congrArg (fadingOrthogonalObj μ g) heq, ?_⟩
  rw [heq]
  exact isMaxOn_tpcPowerSet_uniformPower_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_fadingOrthogonalObj hg_meas hg_log hg_nn hg_id)
    (fun _ _ hp hpq ↦ fadingOrthogonalObj_mono hg_meas hg_log hg_nn hp hpq)

/-- **Section IV Special Case 2 (`\label{eq.special1}`, lines 322–327)**: when
`∑_{j=1}^s P_j ≤ P_T`, the joint TPC+PGPC optimal fading orthogonal capacity coincides with the
PGPC-only capacity and is achieved by `cfg.fadingOPA i = P_{groupOf i} / |I(groupOf i)|`. -/
theorem fadingOrthogonalObj_fadingOPA_eq_pgpc {m s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin m → Ω → ℝ} (cfg : AntennaGroupPartition m s)
    (hsum : (∑ j : Fin s, cfg.groupPower j) ≤ cfg.totalPower)
    (hg_meas : ∀ i, AEMeasurable (g i) μ)
    (hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω)
    (hg_id : ∀ i j : Fin m, IdentDistrib (g i) (g j) μ μ) :
    fadingOrthogonalObj μ g cfg.fadingOPA =
        fadingOrthogonalObj μ g (fun i ↦ cfg.groupAvgPower (cfg.groupOf i)) ∧
      IsMaxOn (fadingOrthogonalObj μ g) cfg.pgpcPowerSet cfg.fadingOPA := by
  have heq : cfg.fadingOPA = fun i ↦ cfg.groupAvgPower (cfg.groupOf i) :=
    funext (cfg.fadingOPA_eq_groupAvgPower_of_sum_le hsum)
  refine ⟨congrArg (fadingOrthogonalObj μ g) heq, ?_⟩
  rw [heq]
  exact isMaxOn_pgpcPowerSet_groupAvgPower_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_fadingOrthogonalObj hg_meas hg_log hg_nn hg_id)
    (fun _ _ hp hpq ↦ fadingOrthogonalObj_mono hg_meas hg_log hg_nn hp hpq)

/-! ### 2. Propositions 4, 5, and 6: Rayleigh Fading MISO, $2 \times n$, and General MIMO -/

/-- Ergodic MISO rate `E_h[ln(1 + h R hᴴ)]` under `rayleighRowMeasure m`. -/
def ergodicMisoRate (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∫ h, Real.log (1 + (∑ i : Fin m, ∑ j : Fin m, h i * R i j * star (h j)).re)
    ∂(rayleighRowMeasure m)

theorem ergodicMisoRate_def (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) :
    ergodicMisoRate m R =
      ∫ h, Real.log (1 + (∑ i : Fin m, ∑ j : Fin m, h i * R i j * star (h j)).re)
        ∂(rayleighRowMeasure m) := by rfl

/-- Diagonal-covariance ergodic MISO rate `E_h[ln(1 + ∑_{i=1}^m |h_i|² p_i)]`. -/
def ergodicMisoDiagRate (m : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∫ h, Real.log (1 + ∑ i : Fin m, ‖h i‖ ^ 2 * p i) ∂(rayleighRowMeasure m)

theorem ergodicMisoDiagRate_def (m : ℕ) (p : Fin m → ℝ) :
    ergodicMisoDiagRate m p =
      ∫ h, Real.log (1 + ∑ i : Fin m, ‖h i‖ ^ 2 * p i) ∂(rayleighRowMeasure m) := by rfl

/-- `ergodicMisoRate m R` coincides with the `1 × m` MIMO ergodic rate `ergodicMimoRate 1 m R`. -/
theorem ergodicMisoRate_eq_ergodicMimoRate_one {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :
    ergodicMisoRate m R = ergodicMimoRate 1 m R := by
  let row0 : Matrix (Fin 1) (Fin m) ℂ → (Fin m → ℂ) := fun H ↦ H 0
  have hmp : MeasurePreserving row0 (rayleighMimoMeasure 1 m) (rayleighRowMeasure m) := by
    rw [rayleighMimoMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ rayleighRowMeasure m) 0
  let φ : (Fin m → ℂ) → ℝ := fun h ↦
    Real.log (1 + (∑ i : Fin m, ∑ j : Fin m, h i * R i j * star (h j)).re)
  have hmeas : Measurable φ := by
    refine Real.measurable_log.comp
      (measurable_const.add (Complex.continuous_re.measurable.comp ?_))
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((measurable_pi_apply i).mul measurable_const).mul
      (Complex.continuous_conj.measurable.comp (measurable_pi_apply j))
  have hInt : (∫ H, φ (row0 H) ∂(rayleighMimoMeasure 1 m)) = ergodicMisoRate m R := by
    rw [ergodicMisoRate_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  rw [← hInt, ergodicMimoRate_def]; refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
  dsimp only [φ, row0]; refine congrArg Real.log ?_; rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.add_re, Complex.one_re, add_right_inj]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- `ergodicMisoDiagRate m p` coincides with `ergodicMisoRate m (diagComplex p)`. -/
theorem ergodicMisoDiagRate_eq_ergodicMisoRate {m : ℕ} (p : Fin m → ℝ) :
    ergodicMisoDiagRate m p = ergodicMisoRate m (diagComplex p) := by
  rw [ergodicMisoDiagRate_def, ergodicMisoRate_def, diagComplex_def]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only; congr 2
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : h i * (p i : ℂ) * star (h i) = ((‖h i‖ ^ 2 * p i : ℝ) : ℂ) := by
    calc h i * (p i : ℂ) * star (h i) = (h i * star (h i)) * (p i : ℂ) := by ring
      _ = ((‖h i‖ ^ 2 : ℝ) : ℂ) * (p i : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((‖h i‖ ^ 2 * p i : ℝ) : ℂ) := by push_cast; ring
  rw [hnorm, Complex.ofReal_re]

/-- `ergodicMisoDiagRate m p` coincides with `ergodicMimoDiagRate 1 m p`. -/
theorem ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one {m : ℕ} (p : Fin m → ℝ) :
    ergodicMisoDiagRate m p = ergodicMimoDiagRate 1 m p := by
  rw [ergodicMisoDiagRate_eq_ergodicMisoRate, ergodicMisoRate_eq_ergodicMimoRate_one,
    ergodicMimoDiagRate_def]

/-- Schur-concavity of `ergodicMisoDiagRate` on `{p : Fin m → ℝ | ∀ i, 0 ≤ p i}`. -/
theorem isSchurConcaveOn_ergodicMisoDiagRate (m : ℕ) :
    TauCeti.IsSchurConcaveOn {p : Fin m → ℝ | ∀ i, 0 ≤ p i} (ergodicMisoDiagRate m) := by
  rw [funext ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one]
  exact isSchurConcaveOn_ergodicMimoDiagRate 1 m

/-- **Proposition 4 (`\label{prop.MISO-fading}`, diagonal level)**: `cfg.fadingOPA` maximizes
`ergodicMisoDiagRate m` over `cfg.feasiblePowerSet`. -/
theorem isMaxOn_ergodicMisoDiagRate_fadingOPA {m s : ℕ} (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMisoDiagRate m) cfg.feasiblePowerSet cfg.fadingOPA := by
  rw [funext ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one]
  exact isMaxOn_fadingOPA_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_ergodicMimoDiagRate 1 m)
    (fun _ _ hp hpq ↦ ergodicMimoDiagRate_mono hp hpq)

/-- **Proposition 4 (`\label{prop.MISO-fading}`, covariance level)**: `cfg.fadingOptimalCov`
maximizes `ergodicMisoRate m` over `cfg.feasibleCovSet`. -/
theorem isMaxOn_ergodicMisoRate_fadingOptimalCov {m s : ℕ} (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMisoRate m) cfg.feasibleCovSet cfg.fadingOptimalCov := by
  intro R hR; change ergodicMisoRate m R ≤ ergodicMisoRate m cfg.fadingOptimalCov
  have hR_psd : R.PosSemidef := (cfg.mem_feasibleCovSet_iff.mp hR).1
  rw [ergodicMisoRate_eq_ergodicMimoRate_one, AntennaGroupPartition.fadingOptimalCov_def,
    ← ergodicMisoDiagRate_eq_ergodicMisoRate, ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one]
  have h1 := ergodicMimoRate_le_ergodicMimoDiagRate_diagVec (n := 1) hR_psd
  rw [diagVec_def] at h1
  have h2 := isMaxOn_ergodicMisoDiagRate_fadingOPA cfg
    (cfg.diag_mem_feasiblePowerSet_of_mem_feasibleCovSet hR)
  change ergodicMisoDiagRate m (fun i ↦ (R i i).re) ≤ ergodicMisoDiagRate m cfg.fadingOPA at h2
  rw [ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one,
    ergodicMisoDiagRate_eq_ergodicMimoDiagRate_one] at h2
  exact h1.trans h2

/-- **Proposition 5 (`\label{prop.2.n.MIMO}`, diagonal level)**: for `m = 2` transmit antennas
and `n` receive antennas, `cfg.fadingOPA` maximizes `ergodicMimoDiagRate n 2` over
`cfg.feasiblePowerSet`. -/
theorem isMaxOn_ergodicMimoDiagRate_fin2_fadingOPA {s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition 2 s) :
    IsMaxOn (ergodicMimoDiagRate n 2) cfg.feasiblePowerSet cfg.fadingOPA :=
  isMaxOn_fadingOPA_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_ergodicMimoDiagRate n 2)
    (fun _ _ hp hpq ↦ ergodicMimoDiagRate_mono hp hpq)

/-- **Proposition 5 (`\label{prop.2.n.MIMO}`, covariance level)**: for `m = 2` transmit antennas
and `n` receive antennas, `cfg.fadingOptimalCov` maximizes `ergodicMimoRate n 2` over
`cfg.feasibleCovSet`, proved via Appendix D Lemma 4 (`ergodicMimoRate_fin2_le_diagonal`). -/
theorem isMaxOn_ergodicMimoRate_fin2_fadingOptimalCov {s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition 2 s) :
    IsMaxOn (ergodicMimoRate n 2) cfg.feasibleCovSet cfg.fadingOptimalCov := by
  intro R hR; change ergodicMimoRate n 2 R ≤ ergodicMimoRate n 2 cfg.fadingOptimalCov
  have hR_psd : R.PosSemidef := (cfg.mem_feasibleCovSet_iff.mp hR).1
  rw [AntennaGroupPartition.fadingOptimalCov_def, ← ergodicMimoDiagRate_def]
  have hdiag_eq : (![(R 0 0).re, (R 1 1).re] : Fin 2 → ℝ) = fun i ↦ (R i i).re := by
    ext i; fin_cases i <;> rfl
  have hle : ergodicMimoRate n 2 R ≤ ergodicMimoDiagRate n 2 (fun i ↦ (R i i).re) := by
    rw [← hdiag_eq]; exact ergodicMimoRate_fin2_le_diagonal hR_psd
  exact hle.trans (isMaxOn_ergodicMimoDiagRate_fin2_fadingOPA n cfg
    (cfg.diag_mem_feasiblePowerSet_of_mem_feasibleCovSet hR))

/-- **Proposition 6 (`\label{prop.MIMO.general}`, diagonal level)**: for arbitrary `n` receive and
`m` transmit antennas, `cfg.fadingOPA` maximizes `ergodicMimoDiagRate n m` over
`cfg.feasiblePowerSet`. -/
theorem isMaxOn_ergodicMimoDiagRate_fadingOPA {m s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMimoDiagRate n m) cfg.feasiblePowerSet cfg.fadingOPA :=
  isMaxOn_fadingOPA_of_isSchurConcaveOn_mono cfg
    (isSchurConcaveOn_ergodicMimoDiagRate n m)
    (fun _ _ hp hpq ↦ ergodicMimoDiagRate_mono hp hpq)

/-- **Proposition 6 (`\label{prop.MIMO.general}`, covariance level)**: for arbitrary `n` receive
and `m` transmit antennas, `cfg.fadingOptimalCov` globally maximizes `ergodicMimoRate n m` over
`cfg.feasibleCovSet`. -/
theorem isMaxOn_ergodicMimoRate_fadingOptimalCov {m s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMimoRate n m) cfg.feasibleCovSet cfg.fadingOptimalCov := by
  intro R hR; change ergodicMimoRate n m R ≤ ergodicMimoRate n m cfg.fadingOptimalCov
  have hR_psd : R.PosSemidef := (cfg.mem_feasibleCovSet_iff.mp hR).1
  rw [AntennaGroupPartition.fadingOptimalCov_def, ← ergodicMimoDiagRate_def]
  have h1 := ergodicMimoRate_le_ergodicMimoDiagRate_diagVec (n := n) hR_psd
  rw [diagVec_def] at h1
  exact h1.trans (isMaxOn_ergodicMimoDiagRate_fadingOPA n cfg
    (cfg.diag_mem_feasiblePowerSet_of_mem_feasibleCovSet hR))

/-- Isotropic covariance optimality for Rayleigh fading MIMO under a total power constraint. -/
theorem isMaxOn_tpcCovSet_ergodicMimoRate_isotropic {m s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMimoRate n m) cfg.tpcCovSet
      (diagComplex (uniformPower m cfg.totalPower)) := by
  intro R hR
  change ergodicMimoRate n m R ≤ ergodicMimoRate n m (diagComplex (uniformPower m cfg.totalPower))
  have hR' := cfg.mem_tpcCovSet_iff.mp hR
  rw [← ergodicMimoDiagRate_def]
  have hdiag : diagVec R ∈ cfg.tpcPowerSet := by
    rw [cfg.mem_tpcPowerSet_iff]
    refine ⟨fun i ↦ diagVec_nonneg_of_posSemidef hR'.1 i, ?_⟩
    simpa [diagVec_def, Matrix.trace, Matrix.diag] using hR'.2
  exact (ergodicMimoRate_le_ergodicMimoDiagRate_diagVec hR'.1).trans
    (isMaxOn_tpcPowerSet_uniformPower_of_isSchurConcaveOn_mono cfg
      (isSchurConcaveOn_ergodicMimoDiagRate n m)
      (fun _ _ hp hpq ↦ ergodicMimoDiagRate_mono hp hpq) hdiag)

/-- Group-uniform covariance optimality for Rayleigh fading MIMO under per-group power
constraints. -/
theorem isMaxOn_pgpcCovSet_ergodicMimoRate_groupAvgPower {m s : ℕ} (n : ℕ)
    (cfg : AntennaGroupPartition m s) :
    IsMaxOn (ergodicMimoRate n m) cfg.pgpcCovSet
      (diagComplex (fun i ↦ cfg.groupAvgPower (cfg.groupOf i))) := by
  intro R hR
  change ergodicMimoRate n m R ≤
    ergodicMimoRate n m (diagComplex (fun i ↦ cfg.groupAvgPower (cfg.groupOf i)))
  have hR' := cfg.mem_pgpcCovSet_iff.mp hR
  rw [← ergodicMimoDiagRate_def]
  have hdiag : diagVec R ∈ cfg.pgpcPowerSet := by
    rw [cfg.mem_pgpcPowerSet_iff]
    refine ⟨fun i ↦ diagVec_nonneg_of_posSemidef hR'.1 i, ?_⟩
    simpa [diagVec_def] using hR'.2
  exact (ergodicMimoRate_le_ergodicMimoDiagRate_diagVec hR'.1).trans
    (isMaxOn_pgpcPowerSet_groupAvgPower_of_isSchurConcaveOn_mono cfg
      (isSchurConcaveOn_ergodicMimoDiagRate n m)
      (fun _ _ hp hpq ↦ ergodicMimoDiagRate_mono hp hpq) hdiag)

/-! ### 3. Section V Example 2: Concrete 8-Antenna, 3-Group Fading Benchmark -/

/-- The 3 antenna groups `I(1) = {0, 1, 2}`, `I(2) = {3, 4, 5, 6}`, `I(3) = {7}` of the 8-antenna
fading MIMO benchmark. -/
def ex2Groups : Fin 3 → Finset (Fin 8) := ![{0, 1, 2}, {3, 4, 5, 6}, {7}]

/-- Per-group power constraints `P_1 = 15`, `P_2 = 3`, `P_3 = 6`. -/
def ex2GroupPower : Fin 3 → ℝ := ![15, 3, 6]

theorem ex2GroupPower_pos (j : Fin 3) : 0 < ex2GroupPower j := by
  fin_cases j <;> norm_num [ex2GroupPower]

/-- Concrete 8-antenna, 3-group `AntennaGroupPartition` parameterized by `P_T > 0`. -/
def ex2Partition (P_T : ℝ) (hP_T : 0 < P_T) : AntennaGroupPartition 8 3 where
  groups := ex2Groups
  groupPower := ex2GroupPower
  totalPower := P_T
  groups_nonempty := by intro j; fin_cases j <;> decide
  pairwise_disjoint := by
    intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | contradiction | decide
  biUnion_groups := by decide
  groupPower_pos := ex2GroupPower_pos
  totalPower_pos := hP_T

@[simp] theorem ex2Partition_groups (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).groups = ex2Groups := by rfl

@[simp] theorem ex2Partition_groupPower (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).groupPower = ex2GroupPower := by rfl

@[simp] theorem ex2Partition_totalPower (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).totalPower = P_T := by rfl

/-- The sum of the per-group power budgets in `ex2Partition` is `P_1 + P_2 + P_3 = 24`. -/
theorem sum_ex2GroupPower (P_T : ℝ) (hP_T : 0 < P_T) :
    (∑ j : Fin 3, (ex2Partition P_T hP_T).groupPower j) = 24 := by
  rw [Fin.sum_univ_three]; norm_num [ex2Partition_groupPower, ex2GroupPower]

/-- The per-group average power budgets `P_j / |I(j)|` in `ex2Partition` are `5`, `3 / 4`, `6`. -/
theorem ex2Partition_groupAvgPower (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).groupAvgPower = ![5, 3 / 4, 6] := by
  ext j; fin_cases j <;>
    simp [AntennaGroupPartition.groupAvgPower_def, ex2Partition_groups, ex2Partition_groupPower,
      ex2GroupPower, ex2Groups]
  norm_num

/-- Explicit group assignment `![0, 0, 0, 1, 1, 1, 1, 2]` for the 8 antennas in `ex2Partition`. -/
theorem ex2Partition_groupOf (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).groupOf = ![0, 0, 0, 1, 1, 1, 1, 2] := by
  funext i; rw [AntennaGroupPartition.groupOf_eq_iff, ex2Partition_groups]
  fin_cases i <;> decide

/-- Low-SNR regime (`0 < P_T ≤ 6`): `fadingOPA` allocates uniform power `P_T / 8` to all 8
antennas. -/
theorem ex2Partition_fadingOPA_of_le_six {P_T : ℝ} (hP_T : 0 < P_T) (h6 : P_T ≤ 6) :
    (ex2Partition P_T hP_T).fadingOPA = fun _ ↦ P_T / 8 := by
  have hle : ∀ j : Fin 3,
      (ex2Partition P_T hP_T).totalPower / (8 : ℝ) ≤
        (ex2Partition P_T hP_T).groupAvgPower j := by
    intro j; rw [ex2Partition_groupAvgPower, ex2Partition_totalPower]
    change P_T / 8 ≤ (![5, 3 / 4, 6] : Fin 3 → ℝ) j; fin_cases j <;> simp <;> linarith
  simpa [uniformPower_def, ex2Partition_totalPower] using
    (ex2Partition P_T hP_T).fadingOPA_eq_uniform_of_le_groupAvgPower (by decide) hle

/-- High-SNR regime (`24 ≤ P_T`): `fadingOPA` allocates `![5, 5, 5, 3/4, 3/4, 3/4, 3/4, 6]`. -/
theorem ex2Partition_fadingOPA_of_twenty_four_le {P_T : ℝ} (hP_T : 0 < P_T) (h24 : 24 ≤ P_T) :
    (ex2Partition P_T hP_T).fadingOPA = ![5, 5, 5, 3 / 4, 3 / 4, 3 / 4, 3 / 4, 6] := by
  have hsum : (∑ j : Fin 3, (ex2Partition P_T hP_T).groupPower j) ≤
      (ex2Partition P_T hP_T).totalPower := by
    rw [sum_ex2GroupPower, ex2Partition_totalPower]; exact h24
  ext i
  rw [(ex2Partition P_T hP_T).fadingOPA_eq_groupAvgPower_of_sum_le hsum i,
    ex2Partition_groupAvgPower, ex2Partition_groupOf]
  fin_cases i <;> rfl

/-- Global optimality of `(ex2Partition P_T hP_T).fadingOPA` and
`(ex2Partition P_T hP_T).fadingOptimalCov` on the 8-antenna, 3-group benchmark. -/
theorem ex2_isMaxOn_ergodicMimoRate (n : ℕ) (P_T : ℝ) (hP_T : 0 < P_T) :
    (ex2Partition P_T hP_T).fadingOPA ∈ (ex2Partition P_T hP_T).feasiblePowerSet ∧
      (ex2Partition P_T hP_T).fadingOptimalCov ∈ (ex2Partition P_T hP_T).feasibleCovSet ∧
      IsMaxOn (ergodicMimoDiagRate n 8) (ex2Partition P_T hP_T).feasiblePowerSet
        (ex2Partition P_T hP_T).fadingOPA ∧
      IsMaxOn (ergodicMimoRate n 8) (ex2Partition P_T hP_T).feasibleCovSet
        (ex2Partition P_T hP_T).fadingOptimalCov :=
  ⟨(ex2Partition P_T hP_T).fadingOPA_mem_feasiblePowerSet,
    (ex2Partition P_T hP_T).fadingOptimalCov_mem_feasibleCovSet,
    isMaxOn_ergodicMimoDiagRate_fadingOPA n (ex2Partition P_T hP_T),
    isMaxOn_ergodicMimoRate_fadingOptimalCov n (ex2Partition P_T hP_T)⟩

/-- Closed-form exponential-integral rate formula
`C(p*) = ∑_{i=1}^8 e^{1 / p_i*} E₁(1 / p_i*)` for the 8-antenna, 3-group fading orthogonal
benchmark under unit-mean exponential channel gains `g_i ~ expMeasure 1`, using canonical
`Real.expIntegralE1`. -/
theorem ex2_fadingOrthogonalObj_expMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin 8 → Ω → ℝ}
    (hg_law : ∀ i : Fin 8, μ.map (g i) = expMeasure 1)
    (hg_int : ∀ i : Fin 8, Integrable (g i) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (P_T : ℝ) (hP_T : 0 < P_T) :
    let p := (ex2Partition P_T hP_T).fadingOPA
    fadingOrthogonalObj μ g p =
      ∑ i : Fin 8, Real.exp (1 / p i) * Real.expIntegralE1 (1 / p i) := by
  intro p
  have hg_meas : ∀ i, AEMeasurable (g i) μ := fun i ↦ (hg_int i).aestronglyMeasurable.aemeasurable
  have hg_log : ∀ i, Integrable (fun ω ↦ Real.log (1 + g i ω)) μ :=
    fun i ↦ integrable_log_one_add_of_integrable (hg_int i) (hg_nn i)
  rw [fadingOrthogonalObj_eq_sum_integral hg_meas hg_log hg_nn
    (ex2Partition P_T hP_T).fadingOPA_nonneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : 0 < p i := (ex2Partition P_T hP_T).fadingOPA_pos i
  have hmeas : Measurable (fun x : ℝ ↦ Real.log (1 + x * p i)) := by fun_prop
  have hmap : (∫ ω, Real.log (1 + g i ω * p i) ∂μ) =
      ∫ x, Real.log (1 + x * p i) ∂(expMeasure 1) := by
    rw [← hg_law i, integral_map (hg_meas i) hmeas.aestronglyMeasurable]
  rw [hmap, integral_log_one_add_mul_expMeasure_one hpi]

/-- Exact Section V `\eqref{eq.Ei}` form of Example 2 using canonical `Real.cauchyExpIntegral`:
`C(p*) = ∑_{i=1}^8 -e^{1 / p_i*} Ei(-1 / p_i*)`. -/
theorem ex2_fadingOrthogonalObj_expMeasure_eq_neg_ei {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Fin 8 → Ω → ℝ}
    (hg_law : ∀ i : Fin 8, μ.map (g i) = expMeasure 1)
    (hg_int : ∀ i : Fin 8, Integrable (g i) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (P_T : ℝ) (hP_T : 0 < P_T) :
    let p := (ex2Partition P_T hP_T).fadingOPA
    fadingOrthogonalObj μ g p =
      ∑ i : Fin 8, -Real.exp (1 / p i) * Real.cauchyExpIntegral (-1 / p i) := by
  intro p
  rw [ex2_fadingOrthogonalObj_expMeasure_eq hg_law hg_int hg_nn P_T hP_T]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < 1 / p i := one_div_pos.mpr ((ex2Partition P_T hP_T).fadingOPA_pos i)
  rw [neg_div, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hpos]
  ring

/-- Section V `\eqref{eq.uppC}` Jensen upper bound instantiated on Example 2. -/
theorem ex2_fadingOrthogonalObj_le_jensen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Fin 8 → Ω → ℝ}
    (hg_int : ∀ i : Fin 8, Integrable (g i) μ)
    (hg_nn : ∀ i ω, 0 ≤ g i ω) (P_T : ℝ) (hP_T : 0 < P_T) :
    let p := (ex2Partition P_T hP_T).fadingOPA
    fadingOrthogonalObj μ g p ≤
      ∑ i : Fin 8, Real.log (1 + (∫ ω, g i ω ∂μ) * p i) :=
  integral_sum_log_one_add_mul_le hg_int hg_nn (ex2Partition P_T hP_T).fadingOPA_nonneg

end Papers.arxiv_2305_01106
