module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.QuasiPower
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_07877.SpectralSlopeCurvature

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Quasi-Power Expansions and Gaussian Limit Laws

This module formalizes the real and complex quasi-power expansions of Section 4 and Section 5 of
Massimiliano Goldwurm and Marco Vignati, *Large deviation properties for pattern statistics
in primitive rational models* (`arXiv:2306.07877`), together with the mean, variance, and
Gaussian central limit theorems for the untwisted and exponentially tilted models:

1. **Real and complex quasi-power expansions**:
   - Real quasi-power expansion (`exists_mgf_real_quasiPower_bound`):
     `Ψ_n(t) = r(t) * (y(t) / λ)^n * (1 + err_n)` with `|err_n| ≤ K * ε^n` (`ε ∈ (0, 1)`).
   - Complex quasi-power expansion (`exists_mgf_complex_quasiPower_bound`):
     around `t₀ : ℝ`, uniformly on `Metric.closedBall (0 : ℂ) r`,
     `((R.tilt t₀).mgf n z) = q(z) * (y(t₀ + z) / y(t₀))^n * (1 + err_n(z))` with
     `‖err_n(z)‖ ≤ K * ε^n` and `q(0) = 1`.
2. **Mean, variance, and Gaussian CLT** (items **1)–3)**):
   applying Hwang's Quasi-Powers Theorem (`Combinatorics.Analytic.hwang_quasiPower_rate`) to
   `(R.tilt t).symbolMeasure n`, we establish `E(Y_n(t)) = β(t) n + c_t + O(ε_t^n)`,
   `Var(Y_n(t)) = γ(t) n + O(1)`, and convergence in distribution of
   `(Y_n(t) - β(t) n) / √(γ(t) n)` to `gaussianReal 0 1`.

## Main declarations

* `RationalLinearRep.exists_mgf_real_quasiPower_bound`,
  `RationalLinearRep.exists_mgf_complex_quasiPower_bound`
* `RationalLinearRep.exists_tilt_mean_asymptotics`, `RationalLinearRep.tilt_mean_isEquivalent`,
  `RationalLinearRep.tilt_variance_sub_isBigO`, `RationalLinearRep.tilt_tendsto_cdf_gaussianReal`,
  `RationalLinearRep.tendsto_cdf_gaussianReal`,
  `RationalLinearRep.tilt_tendstoInDistribution_gaussianReal`

## Source correspondence

Corresponds to Section 4 (lines 429–469, equations `\label{quasiplocale}` and
`\label{quasipreale}`) and Section 5 (lines 487–551, equation `\label{convergenzaydit}`) of
`main.tex`:
* Real and complex quasi-power expansions:
  `exists_mgf_real_quasiPower_bound`, `exists_mgf_complex_quasiPower_bound`.
* Mean/variance asymptotics & Gaussian CLT (items 1)–3)):
  `exists_tilt_mean_asymptotics`, `tilt_mean_isEquivalent`, `tilt_variance_sub_isBigO`,
  `tilt_tendsto_cdf_gaussianReal`, `tendsto_cdf_gaussianReal`,
  `tilt_tendstoInDistribution_gaussianReal`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Combinatorics.Analytic Filter Matrix
open MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2306_07877.RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-! ### 2. Real and Complex Quasi-Power Expansions -/

section QuasiPowerExpansions

private lemma dotProduct_ofReal_pos {v η : Fin m → ℝ}
    (hv : ∀ i, 0 < v i) (hη_nn : ∀ i, 0 ≤ η i) (hη_ne : η ≠ 0) :
    0 < v ⬝ᵥ η := by
  have hex : ∃ i₀ : Fin m, η i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hη_ne (funext hnone)
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos (hv i₀) (lt_of_le_of_ne (hη_nn i₀) hi₀.symm))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv i).le (hη_nn i)) (Finset.mem_univ i₀))

private lemma real_bilinear_pow_err_bound {M : Matrix (Fin m) (Fin m) ℝ} {y₀ : ℝ} (hy₀ : 0 < y₀)
    {u v : Fin m → ℝ} {C ε : ℝ} {n : ℕ}
    (hpow : ∀ i j, |((y₀⁻¹ • M) ^ n) i j - Matrix.vecMulVec u v i j| ≤ C * ε ^ n)
    {c : ℝ} (hc_eq : c = (R.init ⬝ᵥ u) * (v ⬝ᵥ R.final)) (hc_pos : 0 < c) :
    |(R.init ⬝ᵥ ((M ^ n) *ᵥ R.final)) / (y₀ ^ n * c) - 1| ≤
      ((∑ i : Fin m, R.init i) * (∑ j : Fin m, R.final j) * C / c) * ε ^ n := by
  have hpow_smul : (y₀⁻¹ • M) ^ n = (y₀ ^ n)⁻¹ • (M ^ n) := by rw [smul_pow, inv_pow]
  have hdiff : (R.init ⬝ᵥ ((M ^ n) *ᵥ R.final)) / (y₀ ^ n * c) - 1 =
      (∑ i : Fin m, ∑ j : Fin m,
        R.init i * (((y₀⁻¹ • M) ^ n) i j - Matrix.vecMulVec u v i j) * R.final j) / c := by
    rw [hpow_smul]
    have hlam_ne : y₀ ^ n ≠ 0 := pow_ne_zero n hy₀.ne'
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, R.init i * (((y₀ ^ n)⁻¹ • (M ^ n)) i j) * R.final j =
        (y₀ ^ n)⁻¹ * (R.init ⬝ᵥ ((M ^ n) *ᵥ R.final)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 : ∑ i : Fin m, ∑ j : Fin m, R.init i * Matrix.vecMulVec u v i j * R.final j = c := by
      rw [hc_eq, dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vecMulVec_apply]; ring
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, R.init i *
          (((y₀ ^ n)⁻¹ • (M ^ n)) i j - Matrix.vecMulVec u v i j) * R.final j =
        (∑ i : Fin m, ∑ j : Fin m, R.init i * (((y₀ ^ n)⁻¹ • (M ^ n)) i j) * R.final j) -
        (∑ i : Fin m, ∑ j : Fin m, R.init i * Matrix.vecMulVec u v i j * R.final j) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hsum1, hsum2]
    field_simp [hlam_ne, hc_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hc_pos]
  have hnum_le : |∑ i : Fin m, ∑ j : Fin m,
      R.init i * (((y₀⁻¹ • M) ^ n) i j - Matrix.vecMulVec u v i j) * R.final j| ≤
      ((∑ i : Fin m, R.init i) * (∑ j : Fin m, R.final j)) * (C * ε ^ n) := by
    calc |∑ i : Fin m, ∑ j : Fin m,
            R.init i * (((y₀⁻¹ • M) ^ n) i j - Matrix.vecMulVec u v i j) * R.final j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, R.init i * (C * ε ^ n) * R.final j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg (R.init_nonneg i), abs_of_nonneg (R.final_nonneg j)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow i j) (R.init_nonneg i)) (R.final_nonneg j)
      _ = ((∑ i : Fin m, R.init i) * (∑ j : Fin m, R.final j)) * (C * ε ^ n) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact (div_le_div_of_nonneg_right hnum_le hc_pos.le).trans_eq (by ring)

private lemma complex_vecMulVec_norm_bound {u v : Fin m → ℂ} {ξ η : Fin m → ℝ} :
    ∀ M : Matrix (Fin m) (Fin m) ℂ,
      let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      ‖((Complex.ofReal ∘ ξ) ⬝ᵥ (M *ᵥ (Complex.ofReal ∘ η))) -
        ((Complex.ofReal ∘ ξ) ⬝ᵥ u) * (v ⬝ᵥ (Complex.ofReal ∘ η))‖ ≤
      (∑ i : Fin m, |ξ i|) * (∑ j : Fin m, |η j|) * ‖M - Matrix.vecMulVec u v‖ := by
  intro M
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  have hdiff : ((Complex.ofReal ∘ ξ) ⬝ᵥ (M *ᵥ (Complex.ofReal ∘ η))) -
      ((Complex.ofReal ∘ ξ) ⬝ᵥ u) * (v ⬝ᵥ (Complex.ofReal ∘ η)) =
      ∑ i : Fin m, (ξ i : ℂ) * ∑ j : Fin m, (M - Matrix.vecMulVec u v) i j * (η j : ℂ) := by
    have hprod : ((Complex.ofReal ∘ ξ) ⬝ᵥ u) * (v ⬝ᵥ (Complex.ofReal ∘ η)) =
        ∑ i : Fin m, ∑ j : Fin m, (ξ i : ℂ) * (u i * v j * (η j : ℂ)) := by
      rw [dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply]; ring
    have hMsum : ((Complex.ofReal ∘ ξ) ⬝ᵥ (M *ᵥ (Complex.ofReal ∘ η))) =
        ∑ i : Fin m, ∑ j : Fin m, (ξ i : ℂ) * (M i j * (η j : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum]
    rw [hMsum, hprod, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]; ring
  rw [hdiff]
  calc ‖∑ i : Fin m, (ξ i : ℂ) * ∑ j : Fin m, (M - Matrix.vecMulVec u v) i j * (η j : ℂ)‖
      ≤ ∑ i : Fin m, |ξ i| * ‖∑ j : Fin m, (M - Matrix.vecMulVec u v) i j * (η j : ℂ)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    _ ≤ ∑ i : Fin m, |ξ i| * ((∑ j : Fin m, |η j|) * ‖M - Matrix.vecMulVec u v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hrow : ∑ j : Fin m, ‖(M - Matrix.vecMulVec u v) i j‖ ≤ ‖M - Matrix.vecMulVec u v‖ := by
          rw [Matrix.linfty_opNorm_def]
          have hsup := Finset.le_sup
            (f := fun a : Fin m ↦ ∑ j : Fin m, ‖(M - Matrix.vecMulVec u v) a j‖₊)
            (Finset.mem_univ i)
          simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hsup
        calc ‖∑ j : Fin m, (M - Matrix.vecMulVec u v) i j * (η j : ℂ)‖
            ≤ ∑ j : Fin m, |η j| * ‖(M - Matrix.vecMulVec u v) i j‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm])
          _ ≤ ∑ j : Fin m, |η j| * ‖M - Matrix.vecMulVec u v‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans hrow)
                (abs_nonneg _)
          _ = (∑ j : Fin m, |η j|) * ‖M - Matrix.vecMulVec u v‖ := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin m, |ξ i|) * (∑ j : Fin m, |η j|) * ‖M - Matrix.vecMulVec u v‖ := by
        rw [← Finset.sum_mul]; ring

/-- **Real quasi-power expansion**:
for every `t : ℝ`, `Ψ_n(t) = r(t) * (y(t) / λ)^n * (1 + err_n(t))` where
`r(t) = (ξ' u_t) (v_t' η) / ((ξ' u_0) (v_0' η))` and `|err_n(t)| ≤ K * ε^n` with `ε ∈ (0, 1)`. -/
theorem exists_mgf_real_quasiPower_bound (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    ∃ (u₀ v₀ u_t v_t : Fin m → ℝ) (ε : ℝ) (K : ℝ),
      (∀ i, 0 < u₀ i) ∧ (∀ i, 0 < v₀ i) ∧ v₀ ⬝ᵥ u₀ = 1 ∧
      R.totalMatrix *ᵥ u₀ = R.perronEig 0 • u₀ ∧ v₀ ᵥ* R.totalMatrix = R.perronEig 0 • v₀ ∧
      (∀ i, 0 < u_t i) ∧ (∀ i, 0 < v_t i) ∧ v_t ⬝ᵥ u_t = 1 ∧
      R.realWeightedMatrix t *ᵥ u_t = R.perronEig t • u_t ∧
      v_t ᵥ* R.realWeightedMatrix t = R.perronEig t • v_t ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < K ∧
      ∀ n ≥ 1, ∃ err : ℝ, |err| ≤ K * ε ^ n ∧
        (R.mgf n (t : ℂ)).re =
          ((R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) / ((R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final))) *
            (R.perronEig t / R.perronEig 0) ^ n * (1 + err) := by
  obtain ⟨u₀, v₀, ε₀, hε₀, C₀, hC₀, hu₀, hv₀, hvu₀, hMu₀, hvM₀, hpow₀⟩ :=
    R.exists_realWeightedMatrix_pow_exp_bound hR hprim 0
  obtain ⟨u_t, v_t, ε_t, hε_t, C_t, hC_t, hu_t, hv_t, hvu_t, hMu_t, hvM_t, hpow_t⟩ :=
    R.exists_realWeightedMatrix_pow_exp_bound hR hprim t
  rw [realWeightedMatrix_zero] at hMu₀ hvM₀
  let ε : ℝ := max ε₀ ε_t
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀.1 (le_max_left _ _)
  have hε_lt1 : ε < 1 := max_lt hε₀.2 hε_t.2
  have hc₀_pos : 0 < (R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final) :=
    mul_pos (by rw [dotProduct_comm]; exact dotProduct_ofReal_pos hu₀ R.init_nonneg hR.init_ne_zero)
      (dotProduct_ofReal_pos hv₀ R.final_nonneg hR.final_ne_zero)
  have hct_pos : 0 < (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) :=
    mul_pos
      (by rw [dotProduct_comm]; exact dotProduct_ofReal_pos hu_t R.init_nonneg hR.init_ne_zero)
      (dotProduct_ofReal_pos hv_t R.final_nonneg hR.final_ne_zero)
  let c₀ : ℝ := (R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final)
  let c_t : ℝ := (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final)
  let S_ξη : ℝ := (∑ i : Fin m, R.init i) * (∑ j : Fin m, R.final j)
  have hS_ξη_nn : 0 ≤ S_ξη :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ R.init_nonneg i)
      (Finset.sum_nonneg fun j _ ↦ R.final_nonneg j)
  let A₀ : ℝ := S_ξη * C₀ / c₀
  let A_t : ℝ := S_ξη * C_t / c_t
  have herr₀_bound : ∀ n ≥ 1, |R.totalWeight n / (R.perronEig 0 ^ n * c₀) - 1| ≤ A₀ * ε ^ n :=
    fun n hn ↦ R.real_bilinear_pow_err_bound (R.perronEig_pos hR hprim 0)
      (fun i j ↦ by
        have hb := (hpow₀ n hn).2 i j
        rw [realWeightedMatrix_zero] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hε₀.1.le (le_max_left _ _) n) hC₀.le)) rfl hc₀_pos
  have herrt_bound : ∀ n ≥ 1, |R.hFunReal n t / (R.perronEig t ^ n * c_t) - 1| ≤ A_t * ε ^ n :=
    fun n hn ↦ R.real_bilinear_pow_err_bound (R.perronEig_pos hR hprim t)
      (fun i j ↦ ((hpow_t n hn).2 i j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε_t.1.le (le_max_right _ _) n) hC_t.le)) rfl hct_pos
  have hlim_zero : Tendsto (fun n : ℕ ↦ A₀ * ε ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε_pos.le hε_lt1).const_mul A₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B₀ : Finset ℕ := (Finset.range (N₀ + 2)).filter (fun n ↦ 1 ≤ n)
  have h1_B₀ : B₀.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩⟩
  let errFn : ℕ → ℝ := fun n ↦
    |R.hFunReal n t / (R.perronEig t ^ n * c_t) /
      (R.totalWeight n / (R.perronEig 0 ^ n * c₀)) - 1| / ε ^ n
  let prefixMax : ℝ := B₀.sup' h1_B₀ errFn
  let K : ℝ := max (max (2 * (A_t + A₀)) prefixMax) 1
  refine ⟨u₀, v₀, u_t, v_t, ε, K, hu₀, hv₀, hvu₀, hMu₀, hvM₀, hu_t, hv_t, hvu_t, hMu_t, hvM_t,
    ⟨hε_pos, hε_lt1⟩, by positivity, fun n hn ↦ ?_⟩
  let r₀ : ℝ := R.totalWeight n / (R.perronEig 0 ^ n * c₀)
  let r_t : ℝ := R.hFunReal n t / (R.perronEig t ^ n * c_t)
  have hr₀_pos : 0 < r₀ := by
    have hw : 0 < R.totalWeight n := hR.totalWeight_pos hn
    have hl : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
    positivity
  let err : ℝ := r_t / r₀ - 1
  refine ⟨err, ?_, ?_⟩
  · by_cases hnN : N₀ ≤ n
    · have hAε : A₀ * ε ^ n < 1 / 2 := hN₀ n hnN
      have hr₀_ge : 1 / 2 ≤ r₀ := by linarith [(abs_le.mp (herr₀_bound n hn)).1]
      have hnum : |r_t - r₀| ≤ (A_t + A₀) * ε ^ n := by
        calc |r_t - r₀| = |(r_t - 1) - (r₀ - 1)| := by ring_nf
          _ ≤ |r_t - 1| + |r₀ - 1| := abs_sub _ _
          _ ≤ (A_t + A₀) * ε ^ n :=
              (add_le_add (herrt_bound n hn) (herr₀_bound n hn)).trans_eq (by ring)
      rw [show err = (r_t - r₀) / r₀ by dsimp [err]; field_simp [hr₀_pos.ne'],
        abs_div, abs_of_pos hr₀_pos]
      calc |r_t - r₀| / r₀ ≤ ((A_t + A₀) * ε ^ n) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hr₀_ge
        _ = 2 * (A_t + A₀) * ε ^ n := by ring
        _ ≤ K * ε ^ n := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    · have hmem : n ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
      have herr_eq : |err| / ε ^ n = errFn n := rfl
      have hle_sup : |err| / ε ^ n ≤ prefixMax := herr_eq.symm ▸ Finset.le_sup' errFn hmem
      calc |err| ≤ prefixMax * ε ^ n := (div_le_iff₀ (pow_pos hε_pos n)).mp hle_sup
        _ ≤ K * ε ^ n := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [mgf_def, hFun_ofReal, hFun_zero, ← Complex.ofReal_div, Complex.ofReal_re]
    have hlam0_pos : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
    have hlamt_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
    have hw_ne : R.totalWeight n ≠ 0 := (hR.totalWeight_pos hn).ne'
    have h1_ne : R.init ⬝ᵥ u_t ≠ 0 := left_ne_zero_of_mul hct_pos.ne'
    have h2_ne : v_t ⬝ᵥ R.final ≠ 0 := right_ne_zero_of_mul hct_pos.ne'
    have h3_ne : R.init ⬝ᵥ u₀ ≠ 0 := left_ne_zero_of_mul hc₀_pos.ne'
    have h4_ne : v₀ ⬝ᵥ R.final ≠ 0 := right_ne_zero_of_mul hc₀_pos.ne'
    have h1_err : 1 + err = r_t / r₀ := by dsimp [err]; ring
    rw [h1_err, div_pow]
    dsimp only [r_t, r₀, c_t, c₀]
    field_simp [hlam0_pos.ne', hlamt_pos.ne', h1_ne, h2_ne, h3_ne, h4_ne, hw_ne]

/-- **Complex quasi-power expansion (`\label{quasiplocale}` and line 541)** around `t₀ : ℝ`:
uniformly on `Metric.closedBall (0 : ℂ) r`, the shifted/tilted complex MGF `(R.tilt t₀).mgf n z`
satisfies `(R.tilt t₀).mgf n z = q(z) * (y(t₀ + z) / y(t₀))^n * (1 + err_n(z))` with
`‖err_n(z)‖ ≤ K * ε^n` (`ε ∈ (0, 1)`), `q` analytic on `Metric.ball 0 (2 * r)` and `q 0 = 1`. -/
theorem exists_mgf_complex_quasiPower_bound (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t₀ : ℝ) :
    ∃ (r : ℝ) (y q : ℂ → ℂ) (ε : ℝ) (K : ℝ),
      0 < r ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < K ∧
      AnalyticOnNhd ℂ y (Metric.ball (t₀ : ℂ) (2 * r)) ∧
      AnalyticOnNhd ℂ q (Metric.ball (0 : ℂ) (2 * r)) ∧
      y (t₀ : ℂ) = (R.perronEig t₀ : ℂ) ∧
      q 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * r), y ((t₀ : ℂ) + z) ≠ 0 ∧ q z ≠ 0) ∧
      (∀ t : ℝ, ((t : ℂ) ∈ Metric.ball (t₀ : ℂ) (2 * r)) → y (t : ℂ) = (R.perronEig t : ℂ)) ∧
      ∀ n ≥ 1, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ‖(R.tilt t₀).mgf n z / (q z * (y ((t₀ : ℂ) + z) / y (t₀ : ℂ)) ^ n) - 1‖ ≤ K * ε ^ n := by
  obtain ⟨δ, y, u, v, ε, C, hδ, hε, hC, hy_an, hu_an, hv_an, hprop, hy_real, huv_real,
    hpow_bound⟩ := R.exists_holomorphic_perron_branch hR hprim t₀
  have hlam₀_pos : 0 < R.perronEig t₀ := R.perronEig_pos hR hprim t₀
  have hy_t₀ : y (t₀ : ℂ) = (R.perronEig t₀ : ℂ) := hy_real t₀ (Metric.mem_ball_self hδ)
  let φ : ℂ → ℂ := fun z ↦
    ((Complex.ofReal ∘ R.init) ⬝ᵥ u z) * (v z ⬝ᵥ (Complex.ofReal ∘ R.final))
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (t₀ : ℂ) δ) := fun z hz ↦ by
    have h1 : AnalyticAt ℂ (fun w ↦ (Complex.ofReal ∘ R.init) ⬝ᵥ u w) z := by
      simp only [dotProduct]
      exact Finset.analyticAt_fun_sum _ fun i _ ↦
        analyticAt_const.mul ((analyticAt_pi_iff.mp (hu_an z hz)) i)
    have h2 : AnalyticAt ℂ (fun w ↦ v w ⬝ᵥ (Complex.ofReal ∘ R.final)) z := by
      simp only [dotProduct]
      exact Finset.analyticAt_fun_sum _ fun j _ ↦
        ((analyticAt_pi_iff.mp (hv_an z hz)) j).mul analyticAt_const
    exact h1.mul h2
  have hφ_t₀_pos : 0 < (φ (t₀ : ℂ)).re ∧ (φ (t₀ : ℂ)).im = 0 := by
    obtain ⟨hu0_r, hv0_r⟩ := huv_real t₀ (Metric.mem_ball_self hδ)
    let uR₀ : Fin m → ℝ := fun i ↦ (u (t₀ : ℂ) i).re
    let vR₀ : Fin m → ℝ := fun i ↦ (v (t₀ : ℂ) i).re
    have huC0 : u (t₀ : ℂ) = Complex.ofReal ∘ uR₀ := funext fun i ↦ Complex.ext rfl (hu0_r i).2
    have hvC0 : v (t₀ : ℂ) = Complex.ofReal ∘ vR₀ := funext fun i ↦ Complex.ext rfl (hv0_r i).2
    have hφ_eq : φ (t₀ : ℂ) = (((R.init ⬝ᵥ uR₀) * (vR₀ ⬝ᵥ R.final) : ℝ) : ℂ) := by
      simp only [φ, huC0, hvC0, dotProduct, Function.comp_apply]; push_cast; rfl
    have h1 : 0 < R.init ⬝ᵥ uR₀ := by
      rw [dotProduct_comm]
      exact dotProduct_ofReal_pos (fun i ↦ (hu0_r i).1) R.init_nonneg hR.init_ne_zero
    have h2 : 0 < vR₀ ⬝ᵥ R.final :=
      dotProduct_ofReal_pos (fun i ↦ (hv0_r i).1) R.final_nonneg hR.final_ne_zero
    rw [hφ_eq]
    exact ⟨by simpa using mul_pos h1 h2, Complex.ofReal_im _⟩
  have hφ_t₀_ne : φ (t₀ : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hφ_t₀_pos; exact lt_irrefl 0 hφ_t₀_pos.1
  let c₀ : ℝ := (φ (t₀ : ℂ)).re
  have hc₀_pos : 0 < c₀ := hφ_t₀_pos.1
  have hφ_t₀_norm : ‖φ (t₀ : ℂ)‖ = c₀ := by
    have heq : φ (t₀ : ℂ) = (c₀ : ℂ) := Complex.ext rfl hφ_t₀_pos.2
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
  have hφ_low_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), c₀ / 2 < ‖φ z‖ :=
    ((hφ_an (t₀ : ℂ) (Metric.mem_ball_self hδ)).continuousAt.norm).eventually
      (Ioi_mem_nhds (by dsimp only; rw [hφ_t₀_norm]; linarith))
  obtain ⟨rφ, hrφ_pos, hrφ_ball⟩ := Metric.eventually_nhds_iff.mp hφ_low_ev
  set r : ℝ := min (δ / 4) (rφ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have h2r_lt_δ : 2 * r < δ := by linarith [min_le_left (δ / 4) (rφ / 3)]
  have h2r_lt_rφ : 2 * r < rφ := by linarith [min_le_right (δ / 4) (rφ / 3)]
  have hr_le_δ2 : r ≤ δ / 2 := by linarith [min_le_left (δ / 4) (rφ / 3)]
  let q : ℂ → ℂ := fun z ↦ φ ((t₀ : ℂ) + z) / φ (t₀ : ℂ)
  have hq_an : AnalyticOnNhd ℂ q (Metric.ball (0 : ℂ) (2 * r)) := fun z hz ↦ by
    have hnorm_z : ‖z‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hmem : (t₀ : ℂ) + z ∈ Metric.ball (t₀ : ℂ) δ := by
      rw [Metric.mem_ball, dist_self_add_left]; exact hnorm_z.trans h2r_lt_δ
    exact ((hφ_an _ hmem).comp (analyticAt_const.add analyticAt_id)).div analyticAt_const hφ_t₀_ne
  have hq0 : q 0 = 1 := by simp [q, div_self hφ_t₀_ne]
  let S_ξη : ℝ := (∑ i : Fin m, |R.init i|) * (∑ j : Fin m, |R.final j|)
  have hS_ξη_nn : 0 ≤ S_ξη := by positivity
  let A_err : ℝ := 2 * S_ξη * C / c₀
  have hA_err_nn : 0 ≤ A_err := by positivity
  have hh_err : ∀ n ≥ 1, ∀ w ∈ Metric.closedBall (t₀ : ℂ) r,
      ‖R.hFun n w / (y w ^ n * φ w) - 1‖ ≤ A_err * ε ^ n := fun n hn w hw ↦ by
    have hw_δ2 : w ∈ Metric.closedBall (t₀ : ℂ) (δ / 2) :=
      Metric.closedBall_subset_closedBall hr_le_δ2 hw
    have hw_δ : w ∈ Metric.ball (t₀ : ℂ) δ :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith))
    have hw_rφ : dist w (t₀ : ℂ) < rφ := (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
    have hyw_ne : y w ≠ 0 := (hprop w hw_δ).1
    have hφw_gt : c₀ / 2 < ‖φ w‖ := hrφ_ball hw_rφ
    have hφw_ne : φ w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφw_gt; linarith
    have hpow_smul : ((y w)⁻¹ • R.complexWeightedMatrix w) ^ n =
        (y w ^ n)⁻¹ • (R.complexWeightedMatrix w ^ n) := by rw [smul_pow, inv_pow]
    have hdiff_id : R.hFun n w / (y w ^ n * φ w) - 1 =
        (((Complex.ofReal ∘ R.init) ⬝ᵥ
          ((((y w)⁻¹ • R.complexWeightedMatrix w) ^ n) *ᵥ (Complex.ofReal ∘ R.final))) -
          φ w) / φ w := by
      have hy_pow_ne : y w ^ n ≠ 0 := pow_ne_zero n hyw_ne
      rw [hFun_def, hpow_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      field_simp [hy_pow_ne, hφw_ne]
    rw [hdiff_id, norm_div]
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    have hnum_le :
        ‖((Complex.ofReal ∘ R.init) ⬝ᵥ
          ((((y w)⁻¹ • R.complexWeightedMatrix w) ^ n) *ᵥ (Complex.ofReal ∘ R.final))) -
          φ w‖ ≤ S_ξη * (C * ε ^ n) :=
      (complex_vecMulVec_norm_bound (u := u w) (v := v w) (ξ := R.init) (η := R.final)
        (((y w)⁻¹ • R.complexWeightedMatrix w) ^ n)).trans
        (mul_le_mul_of_nonneg_left (hpow_bound w hw_δ2 n hn) hS_ξη_nn)
    have hnum_nn : 0 ≤ S_ξη * (C * ε ^ n) :=
      mul_nonneg hS_ξη_nn (mul_nonneg hC.le (pow_nonneg hε.1.le n))
    have hc2_pos : 0 < c₀ / 2 := by positivity
    calc ‖((Complex.ofReal ∘ R.init) ⬝ᵥ
            ((((y w)⁻¹ • R.complexWeightedMatrix w) ^ n) *ᵥ (Complex.ofReal ∘ R.final))) -
            φ w‖ / ‖φ w‖
        ≤ (S_ξη * (C * ε ^ n)) / (c₀ / 2) := div_le_div₀ hnum_nn hnum_le hc2_pos hφw_gt.le
      _ = A_err * ε ^ n := by dsimp [A_err]; ring
  have hlim_zero : Tendsto (fun n : ℕ ↦ A_err * ε ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2).const_mul A_err
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B₀ : Finset ℕ := (Finset.range (N₀ + 2)).filter (fun n ↦ 1 ≤ n)
  have hB₀_ne : B₀.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩⟩
  let minDenom : ℝ := min (1 / 2)
    (B₀.inf' hB₀_ne fun n ↦ ‖R.hFun n (t₀ : ℂ) / (y (t₀ : ℂ) ^ n * φ (t₀ : ℂ))‖)
  have hminDenom_pos : 0 < minDenom := by
    refine lt_min (by norm_num) ((Finset.lt_inf'_iff hB₀_ne).mpr fun n hn_mem ↦ ?_)
    have hn1 : 1 ≤ n := (Finset.mem_filter.mp hn_mem).2
    have hpos_wt : 0 < (R.tilt t₀).totalWeight n := (hR.tilt t₀).totalWeight_pos hn1
    have hh_ne : R.hFun n (t₀ : ℂ) ≠ 0 := by
      rw [hFun_ofReal, ← tilt_totalWeight]; exact Complex.ofReal_ne_zero.mpr hpos_wt.ne'
    have hy0_ne : y (t₀ : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (by rw [hy_t₀]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne')
    exact norm_pos_iff.mpr (div_ne_zero hh_ne (mul_ne_zero hy0_ne hφ_t₀_ne))
  let K : ℝ := 2 * A_err / minDenom + 1
  refine ⟨r, y, q, ε, K, hr_pos, hε, by positivity,
    hy_an.mono (Metric.ball_subset_ball h2r_lt_δ.le), hq_an, hy_t₀, hq0, ?_, ?_, ?_⟩
  · intro z hz
    have hdist_z : ‖z‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hw_δ : (t₀ : ℂ) + z ∈ Metric.ball (t₀ : ℂ) δ := by
      rw [Metric.mem_ball, dist_self_add_left]; exact hdist_z.trans h2r_lt_δ
    have hw_rφ : dist ((t₀ : ℂ) + z) (t₀ : ℂ) < rφ := by
      rw [dist_self_add_left]; exact hdist_z.trans h2r_lt_rφ
    have hφz_gt : c₀ / 2 < ‖φ ((t₀ : ℂ) + z)‖ := hrφ_ball hw_rφ
    have hφz_ne : φ ((t₀ : ℂ) + z) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφz_gt; linarith
    exact ⟨(hprop ((t₀ : ℂ) + z) hw_δ).1, div_ne_zero hφz_ne hφ_t₀_ne⟩
  · exact fun t ht ↦ hy_real t (Metric.ball_subset_ball h2r_lt_δ.le ht)
  · intro n hn z hz
    have hnorm_z : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hw_r : (t₀ : ℂ) + z ∈ Metric.closedBall (t₀ : ℂ) r := by
      rw [Metric.mem_closedBall, dist_self_add_left]; exact hnorm_z
    have ht0_r : (t₀ : ℂ) ∈ Metric.closedBall (t₀ : ℂ) r := Metric.mem_closedBall_self hr_pos.le
    let d_z : ℂ := R.hFun n ((t₀ : ℂ) + z) / (y ((t₀ : ℂ) + z) ^ n * φ ((t₀ : ℂ) + z))
    let d_0 : ℂ := R.hFun n (t₀ : ℂ) / (y (t₀ : ℂ) ^ n * φ (t₀ : ℂ))
    have hd_z_err : ‖d_z - 1‖ ≤ A_err * ε ^ n := hh_err n hn ((t₀ : ℂ) + z) hw_r
    have hd_0_err : ‖d_0 - 1‖ ≤ A_err * ε ^ n := hh_err n hn (t₀ : ℂ) ht0_r
    have hd_0_ge : minDenom ≤ ‖d_0‖ := by
      by_cases hnN : N₀ ≤ n
      · have hAε : A_err * ε ^ n < 1 / 2 := hN₀ n hnN
        have htri : ‖(1 : ℂ)‖ ≤ ‖d_0‖ + ‖1 - d_0‖ := by
          simpa using norm_add_le d_0 (1 - d_0)
        rw [norm_one, norm_sub_rev] at htri
        exact (min_le_left _ _).trans (by linarith)
      · have hmem : n ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
        exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
    have hd_0_ne : d_0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd_0_ge; linarith
    have hratio_eq :
        (R.tilt t₀).mgf n z / (q z * (y ((t₀ : ℂ) + z) / y (t₀ : ℂ)) ^ n) = d_z / d_0 := by
      have hw_δ : (t₀ : ℂ) + z ∈ Metric.ball (t₀ : ℂ) δ := by
        rw [Metric.mem_ball, dist_self_add_left]; exact hnorm_z.trans_lt (by linarith)
      have hw_rφ : dist ((t₀ : ℂ) + z) (t₀ : ℂ) < rφ := by
        rw [dist_self_add_left]; exact hnorm_z.trans_lt (by linarith)
      have hyz_ne : y ((t₀ : ℂ) + z) ≠ 0 := (hprop ((t₀ : ℂ) + z) hw_δ).1
      have hy0_ne : y (t₀ : ℂ) ≠ 0 := by
        rw [hy_t₀]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
      have hφz_gt : c₀ / 2 < ‖φ ((t₀ : ℂ) + z)‖ := hrφ_ball hw_rφ
      have hφz_ne : φ ((t₀ : ℂ) + z) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφz_gt; linarith
      have hh0_ne : R.hFun n (t₀ : ℂ) ≠ 0 := fun h0 ↦ hd_0_ne (by simp [d_0, h0])
      rw [R.tilt_mgf t₀ n z, div_pow]
      dsimp only [q, d_z, d_0]
      field_simp [hyz_ne, hy0_ne, hφz_ne, hφ_t₀_ne, hh0_ne,
        pow_ne_zero n hyz_ne, pow_ne_zero n hy0_ne]
    rw [hratio_eq, show d_z / d_0 - 1 = (d_z - d_0) / d_0 by field_simp [hd_0_ne], norm_div]
    have hnum : ‖d_z - d_0‖ ≤ 2 * A_err * ε ^ n := by
      calc ‖d_z - d_0‖ = ‖(d_z - 1) - (d_0 - 1)‖ := by ring_nf
        _ ≤ ‖d_z - 1‖ + ‖d_0 - 1‖ := norm_sub_le _ _
        _ ≤ 2 * A_err * ε ^ n := (add_le_add hd_z_err hd_0_err).trans_eq (by ring)
    have hnum_nn : 0 ≤ 2 * A_err * ε ^ n := mul_nonneg (mul_nonneg zero_le_two hA_err_nn)
      (pow_nonneg hε.1.le n)
    calc ‖d_z - d_0‖ / ‖d_0‖ ≤ (2 * A_err * ε ^ n) / minDenom :=
          div_le_div₀ hnum_nn hnum hminDenom_pos hd_0_ge
      _ = (2 * A_err / minDenom) * ε ^ n := by ring
      _ ≤ K * ε ^ n :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg hε.1.le n)

end QuasiPowerExpansions

/-! ### 3. Mean, Variance, and Gaussian Central Limit Theorem via Hwang Quasi-Powers -/

section HwangAsymptoticsAndCLT

private lemma complexPgf_tilt_eq_mgf_clog {t₀ : ℝ} {n : ℕ} {w : ℂ} (hw : w ≠ 0) :
    complexPgf ((R.tilt t₀).symbolMeasure n) w = (R.tilt t₀).mgf n (Complex.log w) := by
  rw [complexPgf_def, mgf_eq_sum]
  have hzero : ∀ k ∉ Finset.range (n + 1),
      (((R.tilt t₀).symbolMeasure n).real {k} : ℂ) * w ^ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [symbolMeasure_real_singleton, (R.tilt t₀).symbolProb_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
    simp
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symbolMeasure_real_singleton, mul_comm (Complex.log w) (k : ℂ), Complex.exp_nat_mul,
    Complex.exp_log hw]

private lemma hwang_setup_tilt (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t₀ : ℝ) :
    ∃ (δ₁ : ℝ) (A L : ℂ → ℂ) (ε : ℝ) (C : ℝ),
      0 < δ₁ ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < C ∧
      AnalyticOnNhd ℂ A (Metric.ball 1 δ₁) ∧
      AnalyticOnNhd ℂ L (Metric.ball 1 δ₁) ∧
      A 1 = 1 ∧ L 1 = 0 ∧
      (deriv L 1).re = R.logPerronSlope t₀ ∧ (deriv L 1).im = 0 ∧
      (deriv (deriv L) 1).im = 0 ∧
      (deriv (deriv L) 1 + deriv L 1).re = R.logPerronCurvature t₀ ∧
      (∀ᶠ n : ℕ in atTop,
        AnalyticOnNhd ℂ (complexPgf ((R.tilt t₀).symbolMeasure n)) (Metric.ball 1 δ₁)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ w ∈ Metric.closedBall (1 : ℂ) δ₁,
        ‖complexPgf ((R.tilt t₀).symbolMeasure n) w /
          (A w * Complex.exp ((n : ℂ) * L w)) - 1‖ ≤ C / (ε⁻¹) ^ n) := by
  obtain ⟨r, y, q, ε, K, hr_pos, hε, hK, hy_an, hq_an, hy_t₀, hq0, _, hy_real, hmgf_err⟩ :=
    R.exists_mgf_complex_quasiPower_bound hR hprim t₀
  have hlam₀_pos : 0 < R.perronEig t₀ := R.perronEig_pos hR hprim t₀
  have hlog_cont : ContinuousAt Complex.log (1 : ℂ) :=
    (analyticAt_clog Complex.one_mem_slitPlane).continuousAt
  have hlog_ball : ∀ᶠ w in 𝓝 (1 : ℂ), ‖Complex.log w‖ < r :=
    hlog_cont.norm.eventually_lt_const (by simpa using hr_pos)
  have hratio_slit_ev : ∀ᶠ w in 𝓝 (1 : ℂ),
      y ((t₀ : ℂ) + Complex.log w) / y (t₀ : ℂ) ∈ Complex.slitPlane := by
    have hy0_ne : y (t₀ : ℂ) ≠ 0 := by rw [hy_t₀]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
    have hcont : ContinuousAt (fun w ↦ y ((t₀ : ℂ) + Complex.log w) / y (t₀ : ℂ)) (1 : ℂ) := by
      have hy1 : ContinuousAt y ((t₀ : ℂ) + Complex.log 1) := by
        rw [Complex.log_one, add_zero]
        exact (hy_an (t₀ : ℂ) (Metric.mem_ball_self (by positivity))).continuousAt
      have hcomp : ContinuousAt (fun w ↦ y ((t₀ : ℂ) + Complex.log w)) (1 : ℂ) :=
        hy1.comp (x := (1 : ℂ)) (continuousAt_const.add hlog_cont)
      exact hcomp.div continuousAt_const hy0_ne
    have hat1 : y ((t₀ : ℂ) + Complex.log 1) / y (t₀ : ℂ) = 1 := by
      simp [div_self hy0_ne]
    exact hcont.tendsto.eventually
      (by rw [hat1]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨s₀, hs₀_pos, hs₀_ball⟩ := Metric.eventually_nhds_iff.mp (hlog_ball.and hratio_slit_ev)
  set δ₁ : ℝ := min (s₀ / 2) (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hcb_sub : ∀ w ∈ Metric.closedBall (1 : ℂ) δ₁, dist w 1 < s₀ := fun w hw ↦
    (Metric.mem_closedBall.mp hw).trans_lt
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀_pos))
  have hw_slit : ∀ w ∈ Metric.closedBall (1 : ℂ) δ₁, w ∈ Complex.slitPlane := fun w hw ↦ by
    have hlt : ‖w - 1‖ < 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hw).trans_lt
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [show w = 1 + (w - 1) by ring]
    exact Complex.mem_slitPlane_of_norm_lt_one hlt
  let A : ℂ → ℂ := fun w ↦ q (Complex.log w)
  let L : ℂ → ℂ := fun w ↦ Complex.log (y ((t₀ : ℂ) + Complex.log w) / y (t₀ : ℂ))
  have hA_an : AnalyticOnNhd ℂ A (Metric.ball 1 δ₁) := fun w hw ↦ by
    have hw_cb : w ∈ Metric.closedBall (1 : ℂ) δ₁ := Metric.ball_subset_closedBall hw
    have hlog_r : ‖Complex.log w‖ < r := (hs₀_ball (hcb_sub w hw_cb)).1
    have hmem : Complex.log w ∈ Metric.ball (0 : ℂ) (2 * r) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (hq_an (Complex.log w) hmem).comp (analyticAt_clog (hw_slit w hw_cb))
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 δ₁) := fun w hw ↦ by
    have hw_cb : w ∈ Metric.closedBall (1 : ℂ) δ₁ := Metric.ball_subset_closedBall hw
    have ⟨hlog_r, hslit⟩ := hs₀_ball (hcb_sub w hw_cb)
    have hmem : (t₀ : ℂ) + Complex.log w ∈ Metric.ball (t₀ : ℂ) (2 * r) := by
      rw [Metric.mem_ball, dist_self_add_left]; linarith
    have hy0_ne : y (t₀ : ℂ) ≠ 0 := by rw [hy_t₀]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
    have hlog_an : AnalyticAt ℂ (fun z ↦ Complex.log z) w := analyticAt_clog (hw_slit w hw_cb)
    have hshift_an : AnalyticAt ℂ (fun z ↦ (t₀ : ℂ) + Complex.log z) w :=
      analyticAt_const.add hlog_an
    have hinner : AnalyticAt ℂ (fun z ↦ y ((t₀ : ℂ) + Complex.log z) / y (t₀ : ℂ)) w :=
      (AnalyticAt.comp (g := y) (f := fun z ↦ (t₀ : ℂ) + Complex.log z)
        (hy_an _ hmem) hshift_an).div analyticAt_const hy0_ne
    exact AnalyticAt.comp (g := Complex.log)
      (f := fun z ↦ y ((t₀ : ℂ) + Complex.log z) / y (t₀ : ℂ)) (analyticAt_clog hslit) hinner
  have hA1 : A 1 = 1 := by simp [A, hq0]
  have hL1 : L 1 = 0 := by
    have hy0_ne : y (t₀ : ℂ) ≠ 0 := by rw [hy_t₀]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
    simp [L, div_self hy0_ne]
  have hL_real_ev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ),
      L (x : ℂ) = ((Real.log (R.perronEig (t₀ + Real.log x) / R.perronEig t₀) : ℝ) : ℂ) := by
    have hx_pos : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < x := Ioi_mem_nhds zero_lt_one
    have hx_ball : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), (x : ℂ) ∈ Metric.ball (1 : ℂ) δ₁ :=
      Complex.continuous_ofReal.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (1 : ℂ) hδ₁_pos)
    filter_upwards [hx_pos, hx_ball] with x hx0 hxb
    have hx_cb : (x : ℂ) ∈ Metric.closedBall (1 : ℂ) δ₁ := Metric.ball_subset_closedBall hxb
    have hlog_r : ‖Complex.log (x : ℂ)‖ < r := (hs₀_ball (hcb_sub (x : ℂ) hx_cb)).1
    have hlog_eq : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have ht_mem : ((t₀ + Real.log x : ℝ) : ℂ) ∈ Metric.ball (t₀ : ℂ) (2 * r) := by
      rw [Complex.ofReal_add, Metric.mem_ball, dist_self_add_left, ← hlog_eq]; linarith
    have hy_eq := hy_real (t₀ + Real.log x) ht_mem
    rw [Complex.ofReal_add, ← hlog_eq] at hy_eq
    have hpos_div : 0 < R.perronEig (t₀ + Real.log x) / R.perronEig t₀ :=
      div_pos (R.perronEig_pos hR hprim _) hlam₀_pos
    simp only [L, hy_eq, hy_t₀, ← Complex.ofReal_div]
    rw [Complex.ofReal_log hpos_div.le]
  have hL_im₁ : (deriv L 1).im = 0 := by
    simpa only [iteratedDeriv_one, Complex.ofReal_one] using
      im_iteratedDeriv_eq_zero_of_real (c := 1)
        (by simpa using hL_an 1 (Metric.mem_ball_self hδ₁_pos))
        (hL_real_ev.mono fun x hx ↦ by rw [hx, Complex.ofReal_im]) 1
  have hL_im₂ : (deriv (deriv L) 1).im = 0 := by
    have h2 := im_iteratedDeriv_eq_zero_of_real (c := 1)
      (by simpa using hL_an 1 (Metric.mem_ball_self hδ₁_pos))
      (hL_real_ev.mono fun x hx ↦ by rw [hx, Complex.ofReal_im]) 2
    rwa [iteratedDeriv_succ, iteratedDeriv_one, Complex.ofReal_one] at h2
  let fR : ℝ → ℝ := fun s ↦ Real.log (R.perronEig (t₀ + s) / R.perronEig t₀)
  have hfR_d1 : ∀ s : ℝ, HasDerivAt fR (R.logPerronSlope (t₀ + s)) s := fun s ↦ by
    have hy_diff := (R.analyticAt_perronEig hR hprim (t₀ + s)).differentiableAt.hasDerivAt
    have hshift : HasDerivAt (fun u : ℝ ↦ R.perronEig (t₀ + u))
        (deriv R.perronEig (t₀ + s)) s := by
      have hc := HasDerivAt.comp s hy_diff ((hasDerivAt_id s).const_add t₀)
      simpa [Function.comp_def] using hc
    have hdiv := hshift.div_const (R.perronEig t₀)
    have hpos : R.perronEig (t₀ + s) / R.perronEig t₀ ≠ 0 :=
      (div_pos (R.perronEig_pos hR hprim _) hlam₀_pos).ne'
    refine (hdiv.log hpos).congr_deriv ?_
    rw [logPerronSlope_def]
    field_simp [(R.perronEig_pos hR hprim (t₀ + s)).ne', hlam₀_pos.ne']
  have hfR_d2 : HasDerivAt (deriv fR) (R.logPerronCurvature t₀) 0 := by
    have heq : deriv fR = fun s ↦ R.logPerronSlope (t₀ + s) := funext fun s ↦ (hfR_d1 s).deriv
    rw [heq, logPerronCurvature_def]
    have hd : HasDerivAt R.logPerronSlope (deriv R.logPerronSlope (t₀ + id (0 : ℝ)))
        (t₀ + id (0 : ℝ)) := by
      simpa using (R.analyticAt_logPerronSlope hR hprim t₀).differentiableAt.hasDerivAt
    have hc := HasDerivAt.comp (0 : ℝ) hd ((hasDerivAt_id (0 : ℝ)).const_add t₀)
    simpa [Function.comp_def] using hc
  have hcomp_ev : (fun s : ℝ ↦ L (Complex.exp (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ (fR s : ℂ) := by
    have hexp_tend : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using Real.continuous_exp.continuousAt.tendsto (x := 0)
    filter_upwards [hexp_tend.eventually hL_real_ev] with s hs
    rw [← Complex.ofReal_exp, hs]
    simp [fR, Real.log_exp]
  have hLc_d1 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ L (Complex.exp (u : ℂ)))
        (deriv L (Complex.exp (s : ℂ)) * Complex.exp (s : ℂ)) s := by
    have hexp_ball : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
        Complex.exp (s : ℂ) ∈ Metric.ball (1 : ℂ) δ₁ := by
      have hc : ContinuousAt (fun s : ℝ ↦ Complex.exp (s : ℂ)) 0 :=
        Complex.continuous_exp.continuousAt.comp Complex.continuous_ofReal.continuousAt
      have hmem1 : Metric.ball (1 : ℂ) δ₁ ∈ 𝓝 (Complex.exp ((0 : ℝ) : ℂ)) := by
        simpa using Metric.ball_mem_nhds (1 : ℂ) hδ₁_pos
      exact hc.tendsto.eventually hmem1
    filter_upwards [hexp_ball] with s hs
    have hdL : HasDerivAt L (deriv L (Complex.exp (s : ℂ))) (Complex.exp (s : ℂ)) :=
      (hL_an _ hs).differentiableAt.hasDerivAt
    have hdexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (u : ℂ)) (Complex.exp (s : ℂ)) s := by
      simpa using (Complex.hasDerivAt_exp (s : ℂ)).comp_ofReal
    exact hdL.comp s hdexp
  have hm_eq : (deriv L 1).re = R.logPerronSlope t₀ := by
    have hd_lhs : HasDerivAt (fun u : ℝ ↦ L (Complex.exp (u : ℂ))) (deriv L 1) 0 := by
      simpa using hLc_d1.self_of_nhds
    have hd_rhs : HasDerivAt (fun u : ℝ ↦ (fR u : ℂ)) (R.logPerronSlope t₀ : ℂ) 0 := by
      simpa using (hfR_d1 0).ofReal_comp
    exact congrArg Complex.re ((hd_lhs.congr_of_eventuallyEq hcomp_ev.symm).unique hd_rhs)
  have hv_eq : (deriv (deriv L) 1 + deriv L 1).re = R.logPerronCurvature t₀ := by
    have hd1_eq : deriv (fun u : ℝ ↦ L (Complex.exp (u : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ deriv L (Complex.exp (s : ℂ)) * Complex.exp (s : ℂ) :=
      hLc_d1.mono fun s hs ↦ hs.deriv
    have hd1_rhs : deriv (fun u : ℝ ↦ (fR u : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ ((deriv fR s : ℝ) : ℂ) := by
      filter_upwards with s
      have h1 : deriv fR s = R.logPerronSlope (t₀ + s) := (hfR_d1 s).deriv
      rw [h1]
      exact ((hfR_d1 s).ofReal_comp).deriv
    have hd2_lhs : HasDerivAt (fun s : ℝ ↦ deriv L (Complex.exp (s : ℂ)) * Complex.exp (s : ℂ))
        (deriv (deriv L) 1 + deriv L 1) 0 := by
      have han1 : AnalyticAt ℂ (deriv L) 1 := (hL_an 1 (Metric.mem_ball_self hδ₁_pos)).deriv
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s : ℂ)) 1 0 := by
        simpa using (Complex.hasDerivAt_exp (0 : ℂ)).comp_ofReal
      have hd_dL : HasDerivAt (fun s : ℝ ↦ deriv L (Complex.exp (s : ℂ)))
          (deriv (deriv L) 1 * 1) 0 := by
        have hd_outer : HasDerivAt (deriv L) (deriv (deriv L) 1) (Complex.exp ((0 : ℝ) : ℂ)) := by
          simpa using han1.differentiableAt.hasDerivAt
        exact HasDerivAt.comp (h₂ := deriv L) (h := fun s : ℝ ↦ Complex.exp (s : ℂ))
          (0 : ℝ) hd_outer hd_exp
      simpa using hd_dL.fun_mul hd_exp
    have hd2_rhs : HasDerivAt (fun s : ℝ ↦ ((deriv fR s : ℝ) : ℂ))
        (R.logPerronCurvature t₀ : ℂ) 0 := hfR_d2.ofReal_comp
    have hev_d1 : (fun s : ℝ ↦ deriv L (Complex.exp (s : ℂ)) * Complex.exp (s : ℂ)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ((deriv fR s : ℝ) : ℂ) :=
      hd1_eq.symm.trans (hcomp_ev.deriv.trans hd1_rhs)
    exact congrArg Complex.re ((hd2_lhs.congr_of_eventuallyEq hev_d1.symm).unique hd2_rhs)
  have hP_an : ∀ᶠ n : ℕ in atTop,
      AnalyticOnNhd ℂ (complexPgf ((R.tilt t₀).symbolMeasure n)) (Metric.ball 1 δ₁) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    exact (analyticOnNhd_complexPgf_of_finite_support ⟨n, fun k hk ↦ by
      rw [symbolMeasure_real_singleton, (R.tilt t₀).symbolProb_eq_zero_of_lt hk]⟩).mono
        (Set.subset_univ _)
  have h_err : ∀ᶠ n : ℕ in atTop, ∀ w ∈ Metric.closedBall (1 : ℂ) δ₁,
      ‖complexPgf ((R.tilt t₀).symbolMeasure n) w /
        (A w * Complex.exp ((n : ℂ) * L w)) - 1‖ ≤ K / (ε⁻¹) ^ n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn w hw
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero (hw_slit w hw)
    have ⟨hlog_r, hslit⟩ := hs₀_ball (hcb_sub w hw)
    have hlog_cb : Complex.log w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hlog_r.le
    have hratio_ne : y ((t₀ : ℂ) + Complex.log w) / y (t₀ : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero hslit
    rw [R.complexPgf_tilt_eq_mgf_clog hw_ne]
    have hexp_pow : Complex.exp ((n : ℂ) * L w) =
        (y ((t₀ : ℂ) + Complex.log w) / y (t₀ : ℂ)) ^ n := by
      rw [Complex.exp_nat_mul]
      dsimp only [L]
      rw [Complex.exp_log hratio_ne]
    rw [hexp_pow, inv_pow, div_inv_eq_mul]
    exact hmgf_err n hn (Complex.log w) hlog_cb
  exact ⟨δ₁, A, L, ε, K, hδ₁_pos, hε, hK, hA_an, hL_an, hA1, hL1, hm_eq, hL_im₁, hL_im₂,
    hv_eq, hP_an, h_err⟩

private noncomputable def tiltProbSeq (t₀ : ℝ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | n + 1 => (R.tilt t₀).symbolMeasure (n + 1)

private lemma isProbabilityMeasure_tiltProbSeq (hR : R.IsAdmissible) (t₀ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (R.tiltProbSeq t₀ n) := by
  cases n with
  | zero => dsimp [tiltProbSeq]; infer_instance
  | succ k =>
    dsimp [tiltProbSeq]
    exact (R.tilt t₀).isProbabilityMeasure_symbolMeasure
      ((hR.tilt t₀).totalWeight_pos (Nat.succ_pos k))

private lemma tendsto_inv_pow_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ (ε⁻¹) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hε0).mpr hε1)

private lemma hwang_setup_tilt_nat (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    ∃ (A _L : ℂ → ℂ) (ε : ℝ),
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ᶠ n : ℕ in atTop,
        ∫ k : ℕ, (k : ℝ) ∂(R.tiltProbSeq t n) =
          ∫ k : ℕ, (k : ℝ) ∂((R.tilt t).symbolMeasure n)) ∧
      (∀ᶠ n : ℕ in atTop,
        variance (Nat.cast : ℕ → ℝ) (R.tiltProbSeq t n) =
          variance (Nat.cast : ℕ → ℝ) ((R.tilt t).symbolMeasure n)) ∧
      (fun n : ℕ ↦ (∫ k : ℕ, (k : ℝ) ∂(R.tiltProbSeq t n)) -
        (R.logPerronSlope t * (n : ℝ) + (deriv A 1).re)) =O[atTop] (fun n : ℕ ↦ ((ε⁻¹) ^ n)⁻¹) ∧
      (fun n : ℕ ↦ variance (Nat.cast : ℕ → ℝ) (R.tiltProbSeq t n) -
        R.logPerronCurvature t * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∃ C_BE > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        |ProbabilityTheory.cdf ((R.tiltProbSeq t n).map (fun k : ℕ ↦
            ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(R.tiltProbSeq t n)) /
              Real.sqrt (variance (Nat.cast : ℕ → ℝ) (R.tiltProbSeq t n)))) x -
          ProbabilityTheory.cdf (gaussianReal 0 1) x| ≤
          C_BE * (((ε⁻¹) ^ n)⁻¹ + (Real.sqrt (n : ℝ))⁻¹) := by
  have hprob : ∀ n, IsProbabilityMeasure (R.tiltProbSeq t n) :=
    R.isProbabilityMeasure_tiltProbSeq hR t
  obtain ⟨δ₁, A, L, ε, C, hδ₁, hε, hC, hA_an, hL_an, hA1, hL1, hm_eq, hL_im₁, hL_im₂, hv_eq,
    hP_an, h_err⟩ := R.hwang_setup_tilt hR hprim t
  have hv_pos : 0 < (deriv (deriv L) 1 + deriv L 1).re := by
    rw [hv_eq]; exact R.logPerronCurvature_pos hR hprim t
  have hP_an' : ∀ᶠ n : ℕ in atTop,
      AnalyticOnNhd ℂ (complexPgf (R.tiltProbSeq t n)) (Metric.ball 1 δ₁) := by
    filter_upwards [hP_an, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hn
  have h_err' : ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ w ∈ Metric.closedBall (1 : ℂ) δ₁,
      ‖complexPgf (R.tiltProbSeq t n) w / (A w * Complex.exp ((n : ℂ) * L w)) - 1‖ ≤
        C / (ε⁻¹) ^ n := ⟨C, hC, by
    filter_upwards [h_err, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hn⟩
  obtain ⟨hmean, hvar, C_BE, hC_BE, h_be⟩ :=
    @hwang_quasiPower_rate (R.tiltProbSeq t) hprob δ₁ hδ₁ A L hA_an hL_an hA1 hL1
      hL_im₁ hL_im₂ hv_pos _ _ tendsto_natCast_atTop_atTop (tendsto_inv_pow_atTop hε.1 hε.2)
      hP_an' h_err'
  refine ⟨A, L, ε, hε, ?_, ?_, ?_, ?_, C_BE, hC_BE, h_be⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rfl
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rfl
  · simpa [hm_eq] using hmean
  · simpa [hv_eq] using hvar

/-- **Section 4 item 1) & Section 5 mean asymptotics** (lines 433, 489):
for every `t : ℝ`, there exist `c_t : ℝ` and `ε_t ∈ (0, 1)` such that
`E(Y_n(t)) - (β(t) n + c_t) = O(ε_t ^ n)`. -/
theorem exists_tilt_mean_asymptotics (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    ∃ (c : ℝ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (fun n : ℕ ↦ (∫ k : ℕ, (k : ℝ) ∂((R.tilt t).symbolMeasure n)) -
        (R.logPerronSlope t * (n : ℝ) + c)) =O[atTop] (fun n : ℕ ↦ ε ^ n) := by
  obtain ⟨A, _, ε, hε, hmean_eq, _, hmean_O, _, _, _, _⟩ := R.hwang_setup_tilt_nat hR hprim t
  refine ⟨(deriv A 1).re, ε, hε, hmean_O.congr' ?_ ?_⟩
  · filter_upwards [hmean_eq] with n hn; rw [hn]
  · filter_upwards with n; rw [inv_pow, inv_inv]

/-- Asymptotic equivalence `E(Y_n(t)) ~ β(t) * n` as `n → ∞`. -/
theorem tilt_mean_isEquivalent (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    (fun n : ℕ ↦ ∫ x : ℝ, x ∂(((R.tilt t).symbolMeasure n).map (Nat.cast : ℕ → ℝ))) ~[atTop]
      fun n : ℕ ↦ R.logPerronSlope t * (n : ℝ) := by
  obtain ⟨c, ε, hε, hO⟩ := R.exists_tilt_mean_asymptotics hR hprim t
  have hβ_pos : 0 < R.logPerronSlope t := (R.logPerronSlope_mem_Ioo hR hprim t).1
  have hβ_top : Tendsto (fun n : ℕ ↦ ‖R.logPerronSlope t * (n : ℝ)‖) atTop atTop := by
    have h1 := Filter.Tendsto.const_mul_atTop hβ_pos tendsto_natCast_atTop_atTop
    exact h1.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg hβ_pos.le (Nat.cast_nonneg n))).symm
  have hε_o : (fun n : ℕ ↦ ε ^ n) =o[atTop] fun n : ℕ ↦ R.logPerronSlope t * (n : ℝ) :=
    ((isLittleO_one_iff ℝ).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2)).trans
      (isLittleO_const_left.mpr (Or.inr hβ_top))
  have hc_o : (fun _ : ℕ ↦ c) =o[atTop] fun n : ℕ ↦ R.logPerronSlope t * (n : ℝ) :=
    isLittleO_const_left.mpr (Or.inr hβ_top)
  have hdiff : (fun n : ℕ ↦ (∫ k : ℕ, (k : ℝ) ∂((R.tilt t).symbolMeasure n)) -
      R.logPerronSlope t * (n : ℝ)) =o[atTop] fun n : ℕ ↦ R.logPerronSlope t * (n : ℝ) := by
    refine ((hO.trans_isLittleO hε_o).add hc_o).congr'
      (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl
  refine (IsLittleO.isEquivalent hdiff).congr_left ?_
  filter_upwards with n
  rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]

/-- **Section 4 item 2) & Section 5 variance asymptotics** (lines 436, 509):
`Var(Y_n(t)) - γ(t) n = O(1)`. -/
theorem tilt_variance_sub_isBigO (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    (fun n : ℕ ↦ variance (Nat.cast : ℕ → ℝ) ((R.tilt t).symbolMeasure n) -
      R.logPerronCurvature t * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨_, _, _, _, _, hvar_eq, _, hvar_O, _, _, _⟩ := R.hwang_setup_tilt_nat hR hprim t
  refine hvar_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [hvar_eq] with n hn; rw [hn]

/-- **Pointwise Gaussian CDF limit** for
`(Y_n(t) - β(t) n) / √(γ(t) n)`: for every `t : ℝ` and every `x : ℝ`,
`Pr((Y_n(t) - β(t) n) / √(γ(t) n) ≤ x) → cdf (gaussianReal 0 1) x`. -/
theorem tilt_tendsto_cdf_gaussianReal (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (((R.tilt t).symbolMeasure n).map (fun k : ℕ ↦
        ((k : ℝ) - R.logPerronSlope t * (n : ℝ)) /
          Real.sqrt (R.logPerronCurvature t * (n : ℝ)))).real (Set.Iic x))
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) x)) := by
  have hprob : ∀ n, IsProbabilityMeasure (R.tiltProbSeq t n) :=
    R.isProbabilityMeasure_tiltProbSeq hR t
  obtain ⟨A, _, ε, hε, _, _, hmean_O, hvar_O, C_BE, _, h_be⟩ :=
    R.hwang_setup_tilt_nat hR hprim t
  have hγ_pos : 0 < R.logPerronCurvature t := R.logPerronCurvature_pos hR hprim t
  let Φ : ℝ → ℝ := ProbabilityTheory.cdf (gaussianReal 0 1)
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun u ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).continuousAt
  let μ_seq : ℕ → ℝ := fun n ↦ ∫ j : ℕ, (j : ℝ) ∂(R.tiltProbSeq t n)
  let σ2_seq : ℕ → ℝ := fun n ↦ variance (Nat.cast : ℕ → ℝ) (R.tiltProbSeq t n)
  let x_seq : ℕ → ℝ := fun n ↦
    (x * Real.sqrt (R.logPerronCurvature t * (n : ℝ)) +
      (R.logPerronSlope t * (n : ℝ) - μ_seq n)) / Real.sqrt (σ2_seq n)
  have hγn_top : Tendsto (fun n : ℕ ↦ R.logPerronCurvature t * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hγ_pos tendsto_natCast_atTop_atTop
  have hγn_norm : Tendsto (fun n : ℕ ↦ ‖R.logPerronCurvature t * (n : ℝ)‖) atTop atTop :=
    hγn_top.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg hγ_pos.le (Nat.cast_nonneg n))).symm
  have hvar_o : (fun n : ℕ ↦ σ2_seq n - R.logPerronCurvature t * (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ R.logPerronCurvature t * (n : ℝ) :=
    hvar_O.trans_isLittleO (isLittleO_const_left.mpr (Or.inr hγn_norm))
  have hσ2_ratio : Tendsto (fun n : ℕ ↦ σ2_seq n / (R.logPerronCurvature t * (n : ℝ)))
      atTop (𝓝 1) := by
    have hadd := hvar_o.tendsto_div_nhds_zero.add_const (1 : ℝ)
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hpos : R.logPerronCurvature t * (n : ℝ) ≠ 0 :=
      (mul_pos hγ_pos (Nat.cast_pos.mpr hn0)).ne'
    field_simp [hpos]; ring
  have hσ2_half_ev : ∀ᶠ n : ℕ in atTop,
      1 / 2 < σ2_seq n / (R.logPerronCurvature t * (n : ℝ)) :=
    hσ2_ratio.eventually (Ioi_mem_nhds (by norm_num))
  have hσ2_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < σ2_seq n := by
    filter_upwards [hσ2_half_ev, eventually_gt_atTop (0 : ℕ)] with n hrat hn0
    have hden_pos : 0 < R.logPerronCurvature t * (n : ℝ) := mul_pos hγ_pos (Nat.cast_pos.mpr hn0)
    exact (div_pos_iff_of_pos_right hden_pos).mp (by linarith)
  have hsqrt_ratio : Tendsto
      (fun n : ℕ ↦ Real.sqrt (R.logPerronCurvature t * (n : ℝ)) / Real.sqrt (σ2_seq n))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (σ2_seq n / (R.logPerronCurvature t * (n : ℝ)))⁻¹)
        atTop (𝓝 1⁻¹) := hσ2_ratio.inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hinv
    rw [Function.comp_def, Real.sqrt_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [hσ2_pos_ev] with n _
    rw [inv_div, Real.sqrt_div (mul_nonneg hγ_pos.le (Nat.cast_nonneg n))]
  have hmean_bdd : (fun n : ℕ ↦ R.logPerronSlope t * (n : ℝ) - μ_seq n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hb : (fun n : ℕ ↦ ((ε⁻¹) ^ n)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards with n
      rw [inv_pow, inv_inv, Real.norm_of_nonneg (pow_nonneg hε.1.le n), norm_one, one_mul]
      exact pow_le_one₀ hε.1.le hε.2.le
    have h1 := hmean_O.trans hb
    have h2 : (fun _ : ℕ ↦ (deriv A 1).re) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    exact (h1.add h2).neg_left.congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl
  have hσ_top : Tendsto (fun n : ℕ ↦ ‖Real.sqrt (σ2_seq n)‖) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (R.logPerronCurvature t * (n : ℝ) / 2))
        atTop atTop := Real.tendsto_sqrt_atTop.comp (hγn_top.atTop_div_const two_pos)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hσ2_half_ev, eventually_gt_atTop (0 : ℕ)] with n hrat hn0
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hden_pos : 0 < R.logPerronCurvature t * (n : ℝ) := mul_pos hγ_pos (Nat.cast_pos.mpr hn0)
    have hmul := (lt_div_iff₀ hden_pos).mp hrat
    linarith
  have hshift_zero : Tendsto
      (fun n : ℕ ↦ (R.logPerronSlope t * (n : ℝ) - μ_seq n) / Real.sqrt (σ2_seq n))
      atTop (𝓝 0) :=
    (hmean_bdd.trans_isLittleO (isLittleO_const_left.mpr (Or.inr hσ_top))).tendsto_div_nhds_zero
  have hx_tend : Tendsto x_seq atTop (𝓝 x) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ x * (Real.sqrt (R.logPerronCurvature t * (n : ℝ)) / Real.sqrt (σ2_seq n)) +
          (R.logPerronSlope t * (n : ℝ) - μ_seq n) / Real.sqrt (σ2_seq n))
        atTop (𝓝 (x * 1 + 0)) :=
      (tendsto_const_nhds.mul hsqrt_ratio).add hshift_zero
    rw [mul_one, add_zero] at h1
    exact h1.congr fun n ↦ by dsimp [x_seq]; ring
  have hΦ_tend : Tendsto (fun n : ℕ ↦ Φ (x_seq n)) atTop (𝓝 (Φ x)) :=
    (hΦ_cont.tendsto x).comp hx_tend
  have hbe_zero : Tendsto
      (fun n : ℕ ↦ C_BE * (((ε⁻¹) ^ n)⁻¹ + (Real.sqrt (n : ℝ))⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((ε⁻¹) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_inv_pow_atTop hε.1 hε.2)
    have h2 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (h1.add h2).const_mul C_BE
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ (((R.tilt t).symbolMeasure n).map (fun k : ℕ ↦
        ((k : ℝ) - R.logPerronSlope t * (n : ℝ)) /
          Real.sqrt (R.logPerronCurvature t * (n : ℝ)))).real (Set.Iic x) - Φ (x_seq n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbe_zero
    filter_upwards [h_be, hσ2_pos_ev, eventually_ge_atTop (1 : ℕ)] with n hben hσpos hn1
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hγm_pos : 0 < Real.sqrt (R.logPerronCurvature t * ((m0 + 1 : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hγ_pos (Nat.cast_pos.mpr (Nat.succ_pos m0)))
    have hσm_pos : 0 < Real.sqrt (σ2_seq (m0 + 1)) := Real.sqrt_pos.mpr hσpos
    have hpre :
        ((fun k : ℕ ↦ ((k : ℝ) - R.logPerronSlope t * ((m0 + 1 : ℕ) : ℝ)) /
          Real.sqrt (R.logPerronCurvature t * ((m0 + 1 : ℕ) : ℝ))) ⁻¹' Set.Iic x) =
        ((fun k : ℕ ↦ ((k : ℝ) - μ_seq (m0 + 1)) / Real.sqrt (σ2_seq (m0 + 1))) ⁻¹'
          Set.Iic (x_seq (m0 + 1))) := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hγm_pos, div_le_iff₀ hσm_pos]
      dsimp only [x_seq]
      rw [div_mul_cancel₀ _ hσm_pos.ne']
      constructor <;> intro h <;> linarith
    have hlhs_eq :
        (((R.tilt t).symbolMeasure (m0 + 1)).map (fun k : ℕ ↦
          ((k : ℝ) - R.logPerronSlope t * ((m0 + 1 : ℕ) : ℝ)) /
            Real.sqrt (R.logPerronCurvature t * ((m0 + 1 : ℕ) : ℝ)))).real (Set.Iic x) =
        ProbabilityTheory.cdf ((R.tiltProbSeq t (m0 + 1)).map (fun k : ℕ ↦
          ((k : ℝ) - μ_seq (m0 + 1)) / Real.sqrt (σ2_seq (m0 + 1)))) (x_seq (m0 + 1)) := by
      have : IsProbabilityMeasure (R.tiltProbSeq t (m0 + 1)) := hprob (m0 + 1)
      rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real,
        Measure.map_apply (by fun_prop) measurableSet_Iic,
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      change (((R.tilt t).symbolMeasure (m0 + 1)) _).toReal =
        (((R.tilt t).symbolMeasure (m0 + 1)) _).toReal
      rw [hpre]
    rw [hlhs_eq, Real.norm_eq_abs]
    exact hben (x_seq (m0 + 1))
  simpa using hdiff_zero.add hΦ_tend

/-- Untwisted Gaussian CDF limit (Section 4 item **3)**, lines 445–446):
`(Y_n - β n) / √(γ n)` converges in CDF to `N(0, 1)`. -/
theorem tendsto_cdf_gaussianReal (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ((R.symbolMeasure n).map (fun k : ℕ ↦
        ((k : ℝ) - R.logPerronSlope 0 * (n : ℝ)) /
          Real.sqrt (R.logPerronCurvature 0 * (n : ℝ)))).real (Set.Iic x))
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) x)) := by
  have htilt0 : R.tilt 0 = R := by ext <;> simp
  simpa [htilt0] using R.tilt_tendsto_cdf_gaussianReal hR hprim 0 x

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of the standardized
tilted sequence `(Y_n(t) - β(t) n) / √(γ(t) n)` to `gaussianReal 0 1` (Section 5, lines 543–551).
At `n = 0`, we use `Measure.dirac 0` so every measure in the sequence is a probability measure;
for all `n ≥ 1` the law is `(R.tilt t).symbolMeasure n`. -/
theorem tilt_tendstoInDistribution_gaussianReal (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    ∃ μ : ℕ → Measure ℕ, (∀ n ≥ 1, μ n = (R.tilt t).symbolMeasure n) ∧
      ∃ _ : ∀ n, IsProbabilityMeasure (μ n),
        TendstoInDistribution
          (fun (n : ℕ) (k : ℕ) ↦ ((k : ℝ) - R.logPerronSlope t * (n : ℝ)) /
            Real.sqrt (R.logPerronCurvature t * (n : ℝ)))
          atTop id μ (gaussianReal 0 1) := by
  have hprob : ∀ n, IsProbabilityMeasure (R.tiltProbSeq t n) :=
    R.isProbabilityMeasure_tiltProbSeq hR t
  refine ⟨R.tiltProbSeq t, fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rfl, hprob, ?_⟩
  let _ : ∀ n, IsProbabilityMeasure (R.tiltProbSeq t n) := hprob
  refine TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ Measurable.aemeasurable .of_discrete) measurable_id.aemeasurable fun x ↦ ?_
  rw [Measure.map_id]
  refine (R.tilt_tendsto_cdf_gaussianReal hR hprim t x).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [ProbabilityTheory.cdf_eq_real]
  rfl

end HwangAsymptoticsAndCLT


end Papers.arxiv_2306_07877.RationalLinearRep
