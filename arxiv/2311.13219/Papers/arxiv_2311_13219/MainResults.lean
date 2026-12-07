module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.CoreRecovery
public import Papers.arxiv_2311_13219.DualCertificate
public import Papers.arxiv_2311_13219.ROBCConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2311_13219.ROBCAlgebra

/-!
# Main Recovery Guarantees for Robust-PhaseLift

Synthesis of the global stable and exact recovery guarantees under `s`-ROBC, upper nuclear-norm
RIP, and uniform Rademacher-sign dual certificates:

1. Topological closedness and measurability of the uniform cone events (`HasUpperNuclearRIP`,
   `HasROBC`), explicit constants `thm2SampleConst`, `thm2RateConst`, `thm2ErrC1`, `thm2ErrC2`,
   and the quantitative lower bound `criticalOutlierRatio_ge_one_div_million`.
2. `theorem2_stable_recovery`: simultaneous Frobenius matrix bound, unconditional `O(√noise)`
   eigenvector bound, nonzero-signal `O(noise / ‖x₀‖₂)` bound, and bounded-SNR `min` bound with
   joint probability at least `1 - 20 * exp (-thm2RateConst * m * γ²)`.
3. `theorem1_exact_recovery`: noiseless (`ξ = 0`) specialization establishing uniqueness of
   `rankOneLift x₀` as the global Robust-PhaseLift minimizer and exact phase recovery up to sign.
4. `theorem1_nonvacuous_witness`, `theorem2_nonvacuous_witness`, and
   `theorem2_erratum_nonvacuous_witness`: joint satisfiability on non-degenerate instances (`n = 2`,
   nonempty outlier support in Theorem 2) with strictly positive probability lower bounds.
5. `not_unconditional_eigenvector_min_bound`: full-ensemble (`phaseLiftJointMeasure m n`)
   probability-`1` refutation of the unrestricted `min(‖x₀‖₂, ‖ξ‖₁ / (m ‖x₀‖₂))` eigenvector
   bound whenever `‖ξ‖₁ / m > ‖x₀‖₂²` and `x₀ ≠ 0`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 2
(`Theorem 1` at `Adversarial_PhaseLift.tex:239`, `Theorem 2` at `Adversarial_PhaseLift.tex:249`)
and Section 5.2 of `arXiv:2311.13219v1`.

## Formalization Notes

In `arXiv:2311.13219v1` Section 2, the leading-eigenvector bound states
`min(‖x₀‖₂, ‖ξ‖₁ / (m ‖x₀‖₂))` unconditionally; `theorem2_stable_recovery` establishes the
unconditional two-regime bounds (`O(√noise)` and `O(noise / ‖x₀‖₂)`) together with the
bounded-SNR `min` bound under `‖ξ‖₁ / m ≤ K_err * ‖x₀‖₂²`, while
`not_unconditional_eigenvector_min_bound` refutes the unrestricted `min` formula with
probability `1` under all standing assumptions of Theorem 2 and arbitrary `x₀ ≠ 0`.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Measurability of Uniform Cone Events and Explicit Theorem 2 Parameters -/

/-- Continuity of `a ↦ measureL1On a S X` on the Gaussian sensing space `Fin m → Fin n → ℝ`. -/
theorem continuous_measureL1On {m n : ℕ} (S : Finset (Fin m)) (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun a : Fin m → Fin n → ℝ ↦ measureL1On a S X) := by
  simp only [measureL1On_def, measureOp_apply, dotProduct, Matrix.mulVec]
  refine continuous_finsetSum S fun i _ ↦ Continuous.abs ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  refine ((continuous_apply j : Continuous (fun v : Fin n → ℝ ↦ v j)).comp
    (continuous_apply i : Continuous (fun a : Fin m → Fin n → ℝ ↦ a i))).mul ?_
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k : Continuous (fun v : Fin n → ℝ ↦ v k)).comp
      (continuous_apply i : Continuous (fun a : Fin m → Fin n → ℝ ↦ a i))).const_mul _

/-- Closedness of the uniform one-sided upper nuclear-norm RIP event on `Fin m → Fin n → ℝ`. -/
theorem isClosed_hasUpperNuclearRIP (m n : ℕ) (C₀ : ℝ) :
    IsClosed {a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a C₀} := by
  rw [show {a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a C₀} =
      ⋂ X : Matrix (Fin n) (Fin n) ℝ, ⋂ (_ : X.IsSymm),
        {a | (1 / (m : ℝ)) * measureL1 a X ≤ C₀ * Matrix.traceNorm X} by
    ext a; simp [hasUpperNuclearRIP_iff]]
  refine isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
  simpa only [measureL1_def, ← measureL1On_def] using
    (continuous_measureL1On Finset.univ X).const_mul (1 / (m : ℝ))

/-- Measurability of the uniform one-sided upper nuclear-norm RIP event. -/
theorem measurableSet_hasUpperNuclearRIP (m n : ℕ) (C₀ : ℝ) :
    MeasurableSet {a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a C₀} :=
  (isClosed_hasUpperNuclearRIP m n C₀).measurableSet

/-- Closedness of the uniform `s`-ROBC event on `bilinearCone n`. -/
theorem isClosed_hasROBC (m n : ℕ) (s c : ℝ) :
    IsClosed {a : Fin m → Fin n → ℝ | HasROBC a s c} := by
  rw [show {a : Fin m → Fin n → ℝ | HasROBC a s c} =
      ⋂ X : Matrix (Fin n) (Fin n) ℝ, ⋂ (_ : X ∈ bilinearCone n), ⋂ S : Finset (Fin m),
        ⋂ (_ : (S.card : ℝ) ≤ s * (m : ℝ)),
          {a | c * frobeniusNorm X ≤
            (1 / (m : ℝ)) * (measureL1On a Sᶜ X - measureL1On a S X)} by
    ext a; simp [hasROBC_iff, hasROBCOn_iff]]
  refine isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun S ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  exact ((continuous_measureL1On Sᶜ X).sub (continuous_measureL1On S X)).const_mul (1 / (m : ℝ))

/-- Measurability of the uniform `s`-ROBC event on `bilinearCone n`. -/
theorem measurableSet_hasROBC (m n : ℕ) (s c : ℝ) :
    MeasurableSet {a : Fin m → Fin n → ℝ | HasROBC a s c} :=
  (isClosed_hasROBC m n s c).measurableSet

/-- Explicit positive lower bound `1 / 10 ^ 6 ≤ criticalOutlierRatio`. -/
theorem criticalOutlierRatio_ge_one_div_million :
    (1 / 10 ^ 6 : ℝ) ≤ criticalOutlierRatio := by
  have hmem := criticalOutlierRatio_mem_Ioo
  have hsub := minBalanceFun_sub_le_mul_sqrt (s₁ := 0) (s₂ := criticalOutlierRatio)
    le_rfl hmem.1.le hmem.2.le
  rw [minBalanceFun_zero, minBalanceFun_criticalOutlierRatio, sub_zero, sub_zero] at hsub
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have h2_pi : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hdiv : 2 / Real.pi ≤ (2 + 256 * Real.sqrt 2) * Real.sqrt criticalOutlierRatio := by
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hsqrt2_pos.le)
    have h1 : (Real.sqrt 2)⁻¹ * (2 * Real.sqrt 2 / Real.pi) = 2 / Real.pi := by
      field_simp [hsqrt2_pos.ne', Real.pi_pos.ne']
    have h2 : (Real.sqrt 2)⁻¹ *
        (Real.sqrt 2 * (2 + 256 * Real.sqrt 2) * Real.sqrt criticalOutlierRatio) =
        (2 + 256 * Real.sqrt 2) * Real.sqrt criticalOutlierRatio := by
      field_simp [hsqrt2_pos.ne']
    linarith
  have h386 : (1 / 2 : ℝ) < 386 * Real.sqrt criticalOutlierRatio := by
    have : (2 + 256 * Real.sqrt 2) * Real.sqrt criticalOutlierRatio ≤
        386 * Real.sqrt criticalOutlierRatio :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hsqrt_c : (1 / 772 : ℝ) < Real.sqrt criticalOutlierRatio := by linarith
  have hsq := pow_lt_pow_left₀ hsqrt_c (by norm_num) (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt hmem.1.le] at hsq
  linarith

/-- Sample-complexity constant for Theorems 1 and 2. -/
def thm2SampleConst : ℝ :=
  max (16 * upperNuclearRIPConstC) (max thm4SampleConst (7680000 * dualCertSampleConst))

theorem thm2SampleConst_def :
    thm2SampleConst =
      max (16 * upperNuclearRIPConstC) (max thm4SampleConst (7680000 * dualCertSampleConst)) := by
  rfl

@[simp] theorem thm2SampleConst_pos : 0 < thm2SampleConst := by
  rw [thm2SampleConst_def]
  exact lt_max_of_lt_left (mul_pos (by norm_num) upperNuclearRIPConstC_pos)

/-- Exponential tail-rate constant for Theorems 1 and 2. -/
def thm2RateConst : ℝ :=
  min (upperNuclearRIPConstc / 16) (min thm4RateConst (dualCertRateConst / 640000))

theorem thm2RateConst_def :
    thm2RateConst =
      min (upperNuclearRIPConstc / 16) (min thm4RateConst (dualCertRateConst / 640000)) := by
  rfl

@[simp] theorem thm2RateConst_pos : 0 < thm2RateConst := by
  rw [thm2RateConst_def]
  exact lt_min (div_pos upperNuclearRIPConstc_pos (by norm_num))
    (lt_min thm4RateConst_pos (div_pos dualCertRateConst_pos (by norm_num)))

/-- First stability error coefficient `C₁ = 80 / robcSlopeConst` in Theorem 2. -/
def thm2ErrC1 : ℝ := 80 / robcSlopeConst

theorem thm2ErrC1_def : thm2ErrC1 = 80 / robcSlopeConst := by rfl

@[simp] theorem thm2ErrC1_pos : 0 < thm2ErrC1 := by
  rw [thm2ErrC1_def]; exact div_pos (by norm_num) robcSlopeConst_pos

/-- Second stability error coefficient `C₂ = 12` in Theorem 2. -/
def thm2ErrC2 : ℝ := 12

theorem thm2ErrC2_def : thm2ErrC2 = 12 := by rfl

@[simp] theorem thm2ErrC2_pos : 0 < thm2ErrC2 := by rw [thm2ErrC2_def]; norm_num

/-! ### 2. Factored Parameter, Probability, and Deterministic Recovery Helpers -/

private lemma p_measureReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ : Set Ω} (hE₁m : MeasurableSet E₁)
    (hE₂m : MeasurableSet E₂) (hE₃m : MeasurableSet E₃) {p₁ p₂ p₃ : ℝ}
    (hp₁ : 1 - p₁ ≤ μ.real E₁) (hp₂ : 1 - p₂ ≤ μ.real E₂) (hp₃ : 1 - p₃ ≤ μ.real E₃) :
    1 - (p₁ + p₂ + p₃) ≤ μ.real (E₁ ∩ E₂ ∩ E₃) := by
  have hm : MeasurableSet (E₁ ∩ E₂ ∩ E₃) := (hE₁m.inter hE₂m).inter hE₃m
  have hcomp : (E₁ ∩ E₂ ∩ E₃)ᶜ = E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := by
    ext ω; simp [or_assoc]
  have hc1 : μ.real E₁ᶜ ≤ p₁ := by rw [measureReal_compl hE₁m, probReal_univ]; linarith
  have hc2 : μ.real E₂ᶜ ≤ p₂ := by rw [measureReal_compl hE₂m, probReal_univ]; linarith
  have hc3 : μ.real E₃ᶜ ≤ p₃ := by rw [measureReal_compl hE₃m, probReal_univ]; linarith
  have hunion : μ.real (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) ≤ p₁ + p₂ + p₃ := by
    have h1 := measureReal_union_le (μ := μ) (E₁ᶜ ∪ E₂ᶜ) E₃ᶜ
    have h2 := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
    linarith
  rw [← hcomp] at hunion
  rw [measureReal_compl hm, probReal_univ] at hunion
  linarith

private lemma p_one_lt_log_inv_gamma {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_lt : γ < criticalOutlierRatio) : 1 < Real.log (γ⁻¹) := by
  have h1 : γ < (20 / 3 : ℝ)⁻¹ :=
    (hγ_lt.trans criticalOutlierRatio_lt_three_twentieths).trans_eq (by norm_num)
  have h2 : (20 / 3 : ℝ) < γ⁻¹ := (lt_inv_comm₀ (by norm_num) hγ0).mpr h1
  have h3 : rexp 1 < γ⁻¹ := by linarith [Real.exp_one_lt_d9]
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (inv_pos.mpr hγ0)]

private lemma p_vecNorm_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < vecNorm x := by
  refine lt_of_le_of_ne (by rw [vecNorm_def]; exact Real.sqrt_nonneg _) (Ne.symm fun h0 ↦ hx ?_)
  have hsq : dotProduct x x = 0 := by rw [← vecNorm_sq, h0, sq, mul_zero]
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

private lemma p_thm2_lam_bounds :
    let lam := (1 - criticalOutlierRatio) * (beta0 - alpha0) - 5 / 4
    1 / 10 < lam ∧ lam < 1 := by
  intro lam
  obtain ⟨_, hα_hi⟩ := alpha0_bounds
  obtain ⟨hβ_lo, _⟩ := beta0_bounds
  have hcs := criticalOutlierRatio_mem_Ioo
  have h54 := (five_quarters_lt_mul_beta0_sub_alpha0 criticalOutlierRatio_lt_three_twentieths.le).2
  have h17 : (17 / 20 : ℝ) < 1 - criticalOutlierRatio := by
    linarith [criticalOutlierRatio_lt_three_twentieths]
  have hba_pos : 0 < beta0 - alpha0 := by linarith
  refine ⟨?_, ?_⟩
  · dsimp [lam]; nlinarith [h17, hba_pos]
  · dsimp [lam]; nlinarith [hcs.1]

private lemma p_thm2_C0_le {γ c_robc : ℝ} (hγ0 : 0 < γ)
    (hγ_lt : γ < criticalOutlierRatio) (hc : robcSlopeConst * γ / 2 ≤ c_robc) :
    let δ : ℝ := 1 / 4
    let lam₀ : ℝ := 5 / 4
    let Δ : ℝ := robcSlopeConst * γ / 4
    let Ω : ℝ := lam₀ * (c_robc / (1 + δ)) - Δ
    0 < Ω ∧
      ((18 - 2 * beta0 + 2 * lam₀) * (1 + Δ / lam₀) / Ω + (18 - 2 * beta0) / lam₀ ≤
        thm2ErrC1 / γ + thm2ErrC2) := by
  intro δ lam₀ Δ Ω
  have hγ_lt1 : γ < 1 := hγ_lt.trans criticalOutlierRatio_lt_one
  have hsl := robcSlopeConst_bounds
  have hΩ_eq : Ω = c_robc - Δ := by dsimp [Ω, lam₀, δ]; ring
  have hΩ_ge : robcSlopeConst * γ / 4 ≤ Ω := by dsimp [Δ] at hΩ_eq ⊢; linarith
  have hΩ_pos : 0 < Ω := (div_pos (mul_pos robcSlopeConst_pos hγ0) (by norm_num)).trans_le hΩ_ge
  refine ⟨hΩ_pos, ?_⟩
  obtain ⟨hβ_lo, _⟩ := beta0_bounds
  have hΔ_pos : 0 < Δ := div_pos (mul_pos robcSlopeConst_pos hγ0) (by norm_num)
  have hΔ_le : Δ < 1 / 512 := by dsimp [Δ]; nlinarith [hsl.2, hγ0, hγ_lt1]
  have h18_lt : 18 - 2 * beta0 < 1276 / 100 := by linarith
  have hpart2 : (18 - 2 * beta0) / lam₀ ≤ thm2ErrC2 := by
    rw [thm2ErrC2_def]; dsimp [lam₀]; linarith
  have hnum_lt : (18 - 2 * beta0 + 2 * lam₀) * (1 + Δ / lam₀) ≤ 20 := by
    dsimp [lam₀]; nlinarith [h18_lt, hΔ_pos, hΔ_le]
  have hpart1 : (18 - 2 * beta0 + 2 * lam₀) * (1 + Δ / lam₀) / Ω ≤ thm2ErrC1 / γ := by
    rw [thm2ErrC1_def]
    calc (18 - 2 * beta0 + 2 * lam₀) * (1 + Δ / lam₀) / Ω
        ≤ 20 / (robcSlopeConst * γ / 4) := div_le_div₀ (by norm_num) hnum_lt
            (div_pos (mul_pos robcSlopeConst_pos hγ0) (by norm_num)) hΩ_ge
      _ = 80 / robcSlopeConst / γ := by ring
  linarith

private lemma p_thm2_sample_bounds {m n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hγ_lt : γ < criticalOutlierRatio)
    (hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ)) :
    let δ : ℝ := 1 / 4
    let lam : ℝ := (1 - criticalOutlierRatio) * (beta0 - alpha0) - 5 / 4
    let Δ : ℝ := robcSlopeConst * γ / 4
    (1 / 10 < lam ∧ lam < 1) ∧
    (0 < Δ ∧ Δ < lam) ∧
    (γ / 800 ≤ Δ ∧ Δ⁻¹ ≤ 800 * γ⁻¹) ∧
    upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ) ∧
    thm4SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) ∧
    dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) ≤ (m : ℝ) := by
  intro δ lam Δ
  obtain ⟨hlam_lo, hlam_lt1⟩ := p_thm2_lam_bounds
  change 1 / 10 < lam at hlam_lo
  change lam < 1 at hlam_lt1
  have hγ_lt1 : γ < 1 := hγ_lt.trans criticalOutlierRatio_lt_one
  have hlog_gt1 : 1 < Real.log (γ⁻¹) := p_one_lt_log_inv_gamma hγ hγ_lt
  have hsl := robcSlopeConst_bounds
  have hΔ_pos : 0 < Δ := div_pos (mul_pos robcSlopeConst_pos hγ) (by norm_num)
  have hΔ_lt_lam : Δ < lam := by
    have hΔ_lt10 : Δ < 1 / 10 := by dsimp [Δ]; nlinarith [hsl.2, hγ, hγ_lt1]
    linarith
  have hΔ_ge : γ / 800 ≤ Δ := by dsimp [Δ]; nlinarith [hsl.1, hγ]
  have hΔ_inv_le : Δ⁻¹ ≤ 800 * γ⁻¹ := by
    calc Δ⁻¹ ≤ (γ / 800)⁻¹ := inv_anti₀ (by positivity) hΔ_ge
      _ = 800 * γ⁻¹ := by ring
  have hm_rip : upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ) := by
    have h1_le : 1 ≤ Real.log (γ⁻¹) / γ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hγ)]; nlinarith [hγ, hγ_lt1]
    have hC : 16 * upperNuclearRIPConstC ≤ thm2SampleConst := by
      rw [thm2SampleConst_def]; exact le_max_left _ _
    rw [show upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 =
        (16 * upperNuclearRIPConstC) * 1 * (n : ℝ) by dsimp [δ]; ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hC h1_le zero_le_one thm2SampleConst_pos.le) (Nat.cast_nonneg n)).trans hm_ge
  have hm_robc : thm4SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) := by
    have hC : thm4SampleConst ≤ thm2SampleConst := by
      rw [thm2SampleConst_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (div_nonneg (by linarith) (sq_nonneg γ))) (Nat.cast_nonneg n)).trans hm_ge
  have hm_dc : dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) ≤ (m : ℝ) := by
    have hlam_le_Δ : lam⁻¹ ≤ Δ⁻¹ := inv_anti₀ hΔ_pos hΔ_lt_lam.le
    have hmax_eq : max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) = Δ⁻¹ ^ 2 :=
      max_eq_right (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hlam_le_Δ 2)
    have hΔ_sq : Δ⁻¹ ^ 2 ≤ 640000 / γ ^ 2 := by
      calc Δ⁻¹ ^ 2 ≤ (800 * γ⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hΔ_pos.le) hΔ_inv_le 2
        _ = 640000 / γ ^ 2 := by rw [mul_pow, inv_pow]; ring
    have hlog_Δ : 1 + Real.log ((min lam Δ)⁻¹) ≤ 12 * Real.log (γ⁻¹) := by
      rw [min_eq_right hΔ_lt_lam.le]
      have hlog800 : Real.log 800 ≤ 10 := by
        rw [← Real.log_exp 10]; refine Real.log_le_log (by norm_num) ?_
        have h210 : (2 : ℝ) ^ 10 ≤ rexp 10 := by
          rw [show rexp 10 = (rexp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
        linarith [show (800 : ℝ) ≤ 2 ^ 10 by norm_num]
      have hle_log := Real.log_le_log (inv_pos.mpr hΔ_pos) hΔ_inv_le
      rw [Real.log_mul (by norm_num) (inv_pos.mpr hγ).ne'] at hle_log
      linarith
    have hC : 7680000 * dualCertSampleConst ≤ thm2SampleConst := by
      rw [thm2SampleConst_def]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hlog_pos : 0 < 1 + Real.log ((min lam Δ)⁻¹) := by
      rw [min_eq_right hΔ_lt_lam.le]
      have h1 : (1 : ℝ) < Δ⁻¹ := one_lt_inv_iff₀.mpr ⟨hΔ_pos, by linarith⟩
      linarith [Real.log_pos h1]
    have hmul := mul_le_mul hΔ_sq hlog_Δ hlog_pos.le (by positivity)
    rw [show (640000 / γ ^ 2) * (12 * Real.log (γ⁻¹)) =
        7680000 * (Real.log (γ⁻¹) / γ ^ 2) by ring, ← hmax_eq] at hmul
    have h1 : dualCertSampleConst * (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) *
        (n : ℝ) ≤
        (7680000 * dualCertSampleConst) * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul dualCertSampleConst_pos.le) (Nat.cast_nonneg n)
      linarith
    have h3 : (7680000 * dualCertSampleConst) * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤
        thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (div_nonneg (by linarith) (sq_nonneg γ))) (Nat.cast_nonneg n)
    exact (h1.trans h3).trans hm_ge
  exact ⟨⟨hlam_lo, hlam_lt1⟩, ⟨hΔ_pos, hΔ_lt_lam⟩, ⟨hΔ_ge, hΔ_inv_le⟩, hm_rip, hm_robc, hm_dc⟩

private lemma p_thm2_exp_rate_bounds {m : ℕ} (hm_pos : (0 : ℝ) < m) {γ lam Δ : ℝ}
    (hγ : 0 < γ) (hγ_lt1 : γ < 1) (hΔ_ge : γ / 800 ≤ Δ) (hΔ_lt_lam : Δ < lam) :
    rexp (-upperNuclearRIPConstc * (m : ℝ) * (1 / 4 : ℝ) ^ 2) ≤
      rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ∧
    rexp (-thm4RateConst * (m : ℝ) * γ ^ 2) ≤
      rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ∧
    rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2) ≤
      rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ∧
    rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) ≤
      rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) := by
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_le1 : γ ^ 2 ≤ 1 := by nlinarith
  have hmγ2_nn : 0 ≤ (m : ℝ) * γ ^ 2 := mul_nonneg hm_pos.le hγ2_nn
  have hc1 : thm2RateConst ≤ upperNuclearRIPConstc / 16 := by
    rw [thm2RateConst_def]; exact min_le_left _ _
  have hc2 : thm2RateConst ≤ thm4RateConst := by
    rw [thm2RateConst_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : thm2RateConst ≤ dualCertRateConst / 640000 := by
    rw [thm2RateConst_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hΔ_sq_ge : γ ^ 2 / 640000 ≤ Δ ^ 2 := by
    calc γ ^ 2 / 640000 = (γ / 800) ^ 2 := by ring
      _ ≤ Δ ^ 2 := pow_le_pow_left₀ (by positivity) hΔ_ge 2
  have hlam_sq_ge : γ ^ 2 / 640000 ≤ lam ^ 2 :=
    hΔ_sq_ge.trans (pow_le_pow_left₀ (by linarith) hΔ_lt_lam.le 2)
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_,
    Real.exp_le_exp.mpr ?_⟩
  · have ha : thm2RateConst * ((m : ℝ) * γ ^ 2) ≤ (upperNuclearRIPConstc / 16) * (m : ℝ) := by
      calc thm2RateConst * ((m : ℝ) * γ ^ 2)
          ≤ (upperNuclearRIPConstc / 16) * ((m : ℝ) * γ ^ 2) :=
            mul_le_mul_of_nonneg_right hc1 hmγ2_nn
        _ ≤ (upperNuclearRIPConstc / 16) * ((m : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ2_le1 hm_pos.le)
              (div_nonneg upperNuclearRIPConstc_pos.le (by norm_num))
        _ = (upperNuclearRIPConstc / 16) * (m : ℝ) := by ring
    linarith
  · have ha := mul_le_mul_of_nonneg_right hc2 hmγ2_nn
    linarith
  · have ha : thm2RateConst * ((m : ℝ) * γ ^ 2) ≤
        dualCertRateConst * (m : ℝ) * (γ ^ 2 / 640000) := by
      have hmul := mul_le_mul_of_nonneg_right hc3 hmγ2_nn
      linarith
    have hb : dualCertRateConst * (m : ℝ) * (γ ^ 2 / 640000) ≤
        dualCertRateConst * (m : ℝ) * Δ ^ 2 :=
      mul_le_mul_of_nonneg_left hΔ_sq_ge (mul_nonneg dualCertRateConst_pos.le hm_pos.le)
    linarith
  · have ha : thm2RateConst * ((m : ℝ) * γ ^ 2) ≤
        dualCertRateConst * (m : ℝ) * (γ ^ 2 / 640000) := by
      have hmul := mul_le_mul_of_nonneg_right hc3 hmγ2_nn
      linarith
    have hb : dualCertRateConst * (m : ℝ) * (γ ^ 2 / 640000) ≤
        dualCertRateConst * (m : ℝ) * lam ^ 2 :=
      mul_le_mul_of_nonneg_left hlam_sq_ge (mul_nonneg dualCertRateConst_pos.le hm_pos.le)
    linarith

private lemma p_thm2_zero_signal {m n : ℕ} {S : Finset (Fin m)} {a : Fin m → Fin n → ℝ}
    {ε η ξ b : Fin m → ℝ} {X_hat : Matrix (Fin n) (Fin n) ℝ}
    {lam Δ c_robc γ : ℝ} (hm_pos : (0 : ℝ) < m) (hγ : 0 < γ)
    (hγ_lt : γ < criticalOutlierRatio) (hc_margin : robcSlopeConst * γ / 2 ≤ c_robc)
    (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift (0 : Fin n → ℝ)) - b))
    (hη_supp : ∀ i ∉ S, η i = 0) (halign : ∀ i ∈ S, ε i * η i = |η i|)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) 0) ^ 2 + η i + ξ i)
    (hdc0 : ∃ y : Fin m → ℝ,
      (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * ε i) ∧
      (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
      let Y := measureAdjoint a y
      frobeniusNorm (projTangent (unitDir (0 : Fin n → ℝ)) Y) ≤ Δ ∧
      (∀ w : Fin n → ℝ, dotProduct w 0 = 0 →
        ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam) * dotProduct w w ≤
          dotProduct w (Y.mulVec w)))
    (hlam_def : lam = (1 - criticalOutlierRatio) * (beta0 - alpha0) - 5 / 4) :
    frobeniusNorm (X_hat - rankOneLift (0 : Fin n → ℝ)) ≤
      (thm2ErrC1 / γ + thm2ErrC2) * (vecL1 ξ / (m : ℝ)) := by
  obtain ⟨hΩ_pos, hC₀_le⟩ := p_thm2_C0_le hγ hγ_lt hc_margin
  obtain ⟨y, hy_S, hy_bound, _, hY_perp⟩ := hdc0
  set Y := measureAdjoint a y
  set lam₀ : ℝ := 5 / 4
  have hlam₀_spec : lam₀ = (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam := by
    rw [hlam_def]; dsimp [lam₀]; ring
  rw [← hlam₀_spec] at hY_perp
  have hHY : matInner (X_hat - rankOneLift 0) Y ≤ 2 * ((9 - beta0) / (m : ℝ)) * vecL1 ξ :=
    matInner_measureAdjoint_le_two_mul_vecL1_of_subgradient hη_supp hb hopt
      (dualCert_subgradient_align_of_eq hy_S halign) hy_bound
  have hrank0 : rankOneLift (0 : Fin n → ℝ) = 0 := by ext i j; simp
  rw [hrank0, sub_zero] at hHY ⊢
  have hperp := matInner_ge_of_posSemidef_of_quadForm_ge_on_perp hX_psd (Matrix.mulVec_zero X_hat)
    (fun u hu ↦ hY_perp u hu)
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; norm_num
  have hX_symm : X_hat.IsSymm := by
    rw [Matrix.IsSymm]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hX_psd.isHermitian
  have htr_le : Matrix.traceNorm X_hat ≤ ((18 - 2 * beta0) / lam₀) * (vecL1 ξ / (m : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hlam₀_pos]
    calc lam₀ * Matrix.traceNorm X_hat
        ≤ matInner X_hat Y := hperp
      _ ≤ 2 * ((9 - beta0) / (m : ℝ)) * vecL1 ξ := hHY
      _ = (18 - 2 * beta0) * (vecL1 ξ / (m : ℝ)) := by ring
  have hpart1_nn : 0 ≤ (18 - 2 * beta0 + 2 * lam₀) * (1 + (robcSlopeConst * γ / 4) / lam₀) /
      (lam₀ * (c_robc / (1 + 1 / 4)) - (robcSlopeConst * γ / 4)) := by
    obtain ⟨_, hβ_hi⟩ := beta0_bounds
    have hΔ_nn : 0 ≤ robcSlopeConst * γ / 4 :=
      div_nonneg (mul_nonneg robcSlopeConst_pos.le hγ.le) (by norm_num)
    exact div_nonneg (mul_nonneg (by linarith)
      (add_nonneg zero_le_one (div_nonneg hΔ_nn hlam₀_pos.le))) hΩ_pos.le
  have hfull := (frobeniusNorm_le_traceNorm hX_symm).trans htr_le
  have hK_ge : (18 - 2 * beta0) / lam₀ ≤ thm2ErrC1 / γ + thm2ErrC2 := by
    dsimp [lam₀] at hC₀_le hpart1_nn ⊢; linarith
  exact hfull.trans (mul_le_mul_of_nonneg_right hK_ge (div_nonneg (vecL1_nonneg ξ) hm_pos.le))

private lemma p_thm2_nonzero_signal {m n : ℕ} (hm1 : 1 ≤ m) {S : Finset (Fin m)}
    {a : Fin m → Fin n → ℝ} {ε : Fin m → ℝ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0)
    {η ξ b : Fin m → ℝ} {X_hat : Matrix (Fin n) (Fin n) ℝ} {s lam Δ c_robc γ : ℝ}
    (hγ : 0 < γ) (hγ_lt : γ < criticalOutlierRatio)
    (hc_margin : robcSlopeConst * γ / 2 ≤ c_robc) (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    (hrip : HasUpperNuclearRIP a (1 + 1 / 4)) (hrobc : HasROBC a s c_robc)
    (hX_psd : X_hat.PosSemidef)
    (hopt : vecL1 (measureOp a X_hat - b) ≤ vecL1 (measureOp a (rankOneLift x₀) - b))
    (hη_supp : ∀ i ∉ S, η i = 0) (halign : ∀ i ∈ S, ε i * η i = |η i|)
    (hb : ∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i + ξ i)
    (hdc_u : ∃ y : Fin m → ℝ,
      (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * ε i) ∧
      (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
      let Y := measureAdjoint a y
      frobeniusNorm (projTangent (unitDir (unitDir x₀)) Y) ≤ Δ ∧
      (∀ w : Fin n → ℝ, dotProduct w (unitDir x₀) = 0 →
        ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam) * dotProduct w w ≤
          dotProduct w (Y.mulVec w)))
    (hlam_def : lam = (1 - criticalOutlierRatio) * (beta0 - alpha0) - 5 / 4)
    (hΔ_def : Δ = robcSlopeConst * γ / 4) :
    frobeniusNorm (X_hat - rankOneLift x₀) ≤
      (thm2ErrC1 / γ + thm2ErrC2) * (vecL1 ξ / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  obtain ⟨hΩ_pos, hC₀_le⟩ := p_thm2_C0_le hγ hγ_lt hc_margin
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; exact div_pos (mul_pos robcSlopeConst_pos hγ) (by norm_num)
  set r : ℝ := vecNorm x₀
  have hr_pos : 0 < r := p_vecNorm_pos hx₀
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hr2_inv_pos : 0 < (r ^ 2)⁻¹ := inv_pos.mpr hr2_pos
  set u₀ : Fin n → ℝ := unitDir x₀
  have hu₀ : dotProduct u₀ u₀ = 1 := dotProduct_unitDir_self hx₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
  have hvec_u₀ : vecNorm u₀ = 1 := by rw [vecNorm_def, hu₀, Real.sqrt_one]
  have hunit_u₀ : unitDir u₀ = u₀ := by rw [unitDir_of_ne_zero hu₀_ne, hvec_u₀, inv_one, one_smul]
  set X_hat' : Matrix (Fin n) (Fin n) ℝ := (r ^ 2)⁻¹ • X_hat
  set η' : Fin m → ℝ := (r ^ 2)⁻¹ • η
  set ξ' : Fin m → ℝ := (r ^ 2)⁻¹ • ξ
  set b' : Fin m → ℝ := (r ^ 2)⁻¹ • b
  have hX'_psd : X_hat'.PosSemidef := hX_psd.smul hr2_inv_pos.le
  have hη'_supp : ∀ i ∉ S, η' i = 0 := fun i hi ↦ by simp [η', hη_supp i hi]
  have halign' : ∀ i ∈ S, ε i * η' i = |η' i| := fun i hi ↦ by
    simp only [η', Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr2_inv_pos]
    rw [mul_left_comm, halign i hi]
  have hb' : ∀ i : Fin m, b' i = (dotProduct (a i) u₀) ^ 2 + η' i + ξ' i := fun i ↦ by
    have hdot : (dotProduct (a i) u₀) ^ 2 = (r ^ 2)⁻¹ * (dotProduct (a i) x₀) ^ 2 := by
      simp only [u₀, unitDir_of_ne_zero hx₀, dotProduct_smul, smul_eq_mul, mul_pow, r]
      rw [inv_pow]
    simp only [b', η', ξ', Pi.smul_apply, smul_eq_mul, hb i, hdot]; ring
  have hrank_sc : rankOneLift u₀ = (r ^ 2)⁻¹ • rankOneLift x₀ := by
    ext i j; simp only [u₀, unitDir_of_ne_zero hx₀, rankOneLift_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, r]; ring
  have hopt' : vecL1 (measureOp a X_hat' - b') ≤ vecL1 (measureOp a (rankOneLift u₀) - b') := by
    have hL : measureOp a X_hat' - b' = (r ^ 2)⁻¹ • (measureOp a X_hat - b) := by
      rw [measureOp_smul]; ext i; simp [b', Pi.smul_apply, smul_eq_mul]; ring
    have hR : measureOp a (rankOneLift u₀) - b' =
        (r ^ 2)⁻¹ • (measureOp a (rankOneLift x₀) - b) := by
      rw [hrank_sc, measureOp_smul]; ext i; simp [b', Pi.smul_apply, smul_eq_mul]; ring
    have hvec_smul (v : Fin m → ℝ) : vecL1 ((r ^ 2)⁻¹ • v) = (r ^ 2)⁻¹ * vecL1 v := by
      simp only [vecL1_def, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr2_inv_pos,
        ← Finset.mul_sum]
    rw [hL, hR, hvec_smul, hvec_smul]
    exact mul_le_mul_of_nonneg_left hopt hr2_inv_pos.le
  obtain ⟨y, hy_S, hy_bound, hY_T, hY_perp⟩ := hdc_u
  rw [hunit_u₀] at hY_T
  set lam₀ : ℝ := 5 / 4
  have hlam₀_spec : lam₀ = (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam := by
    rw [hlam_def]; dsimp [lam₀]; ring
  rw [← hlam₀_spec] at hY_perp
  have hcore := lemma6_core_recovery_of_hasPSDUpperNuclearRIP hη'_supp hb' hu₀
    (hrobc.hasTangentROBC u₀) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by dsimp [lam₀]; norm_num)
    hΔ_pos.le hS hm1 hX'_psd hopt' hrip.hasPSDUpperNuclearRIP
    (dualCert_subgradient_align_of_eq hy_S halign') hy_bound hY_T hY_perp
    (by rw [hΔ_def]; exact hΩ_pos)
  have hdiff_eq : X_hat - rankOneLift x₀ = r ^ 2 • (X_hat' - rankOneLift u₀) := by
    rw [hrank_sc, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul, one_smul]
  have hξ_eq : vecL1 ξ' = (r ^ 2)⁻¹ * vecL1 ξ := by
    simp only [ξ', vecL1_def, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr2_inv_pos,
      ← Finset.mul_sum]
  set C_val : ℝ :=
    (18 - 2 * beta0 + 2 * lam₀) * (1 + Δ / lam₀) / (lam₀ * (c_robc / (1 + 1 / 4)) - Δ) +
      (18 - 2 * beta0) / lam₀
  have hcore2 : frobeniusNorm (X_hat - rankOneLift x₀) ≤ C_val * (vecL1 ξ / (m : ℝ)) := by
    calc frobeniusNorm (X_hat - rankOneLift x₀)
        = r ^ 2 * frobeniusNorm (X_hat' - rankOneLift u₀) := by
          rw [hdiff_eq, frobeniusNorm_smul, abs_of_pos hr2_pos]
      _ ≤ r ^ 2 * (C_val * (vecL1 ξ' / (m : ℝ))) := mul_le_mul_of_nonneg_left hcore hr2_pos.le
      _ = C_val * (vecL1 ξ / (m : ℝ)) := by
          rw [hξ_eq]; field_simp [hr2_pos.ne', hm_pos.ne']
  have hC_le : C_val ≤ thm2ErrC1 / γ + thm2ErrC2 := by
    dsimp [C_val]; rw [hΔ_def]; exact hC₀_le
  exact hcore2.trans (mul_le_mul_of_nonneg_right hC_le (div_nonneg (vecL1_nonneg ξ) hm_pos.le))

private lemma p_thm2_dim_zero {m : ℕ} {S : Finset (Fin m)} {γ : ℝ} (hγ_nn : 0 ≤ γ) :
    let K_err : ℝ := thm2ErrC1 / γ + thm2ErrC2
    1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m 0).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ (x₀ : Fin 0 → ℝ) (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin 0) (Fin 0) ℝ),
          (∀ i ∉ S, η i = 0) → (∀ i ∈ S, p.2 i * η i = |η i|) →
          (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) →
          IsRobustPhaseLiftSuboptimal p.1 b x₀ X_hat →
          let x_hat := leadingEigenvectorEstimate X_hat
          let noise_ratio := vecL1 ξ / (m : ℝ)
          frobeniusNorm (X_hat - rankOneLift x₀) ≤ K_err * noise_ratio ∧
          min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
            4 * Real.sqrt (K_err * noise_ratio) ∧
          (x₀ ≠ 0 → min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
            4 * K_err * (noise_ratio / vecNorm x₀)) ∧
          (x₀ ≠ 0 → noise_ratio ≤ K_err * (vecNorm x₀) ^ 2 →
            min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
              4 * K_err * min (vecNorm x₀) (noise_ratio / vecNorm x₀))} := by
  intro K_err
  have hK_nn : 0 ≤ K_err := by
    dsimp [K_err]; exact add_nonneg (div_nonneg thm2ErrC1_pos.le hγ_nn) thm2ErrC2_pos.le
  let R : Set ((Fin m → Fin 0 → ℝ) × (Fin m → ℝ)) :=
    {p | ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1}
  have huniv : R ⊆ {p : (Fin m → Fin 0 → ℝ) × (Fin m → ℝ) |
      (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
      ∀ (x₀ : Fin 0 → ℝ) (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin 0) (Fin 0) ℝ),
        (∀ i ∉ S, η i = 0) → (∀ i ∈ S, p.2 i * η i = |η i|) →
        (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) →
        IsRobustPhaseLiftSuboptimal p.1 b x₀ X_hat →
        let x_hat := leadingEigenvectorEstimate X_hat
        let noise_ratio := vecL1 ξ / (m : ℝ)
        frobeniusNorm (X_hat - rankOneLift x₀) ≤ K_err * noise_ratio ∧
        min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
          4 * Real.sqrt (K_err * noise_ratio) ∧
        (x₀ ≠ 0 → min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
          4 * K_err * (noise_ratio / vecNorm x₀)) ∧
        (x₀ ≠ 0 → noise_ratio ≤ K_err * (vecNorm x₀) ^ 2 →
          min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
            4 * K_err * min (vecNorm x₀) (noise_ratio / vecNorm x₀))} := by
    intro p hp
    refine ⟨hp, fun x₀ _ ξ _ X_hat _ _ _ _ ↦ ?_⟩
    have hx0 : x₀ = 0 := Subsingleton.elim _ _
    have hX0 : X_hat - rankOneLift x₀ = 0 := Subsingleton.elim _ _
    have hxh0 : leadingEigenvectorEstimate X_hat = 0 := Subsingleton.elim _ _
    have hnr : 0 ≤ vecL1 ξ / (m : ℝ) := div_nonneg (vecL1_nonneg ξ) (Nat.cast_nonneg m)
    have hmin0 : min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
        (vecNorm (leadingEigenvectorEstimate X_hat + x₀)) = 0 := by
      rw [hx0, hxh0, sub_zero, add_zero]; simp [vecNorm_def]
    refine ⟨by rw [hX0, frobeniusNorm_zero]; positivity,
      by rw [hmin0]; positivity, fun hne ↦ (hne hx0).elim, fun hne _ ↦ (hne hx0).elim⟩
  let B : Set ((Fin m → Fin 0 → ℝ) × (Fin m → ℝ)) :=
    ⋃ i : Fin m, {p | ¬ (p.2 i = 1 ∨ p.2 i = -1)}
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun i ↦
    ((measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)).compl
  have hB : phaseLiftJointMeasure m 0 B = 0 := measure_iUnion_null fun i ↦ by
    have hmap_i : (phaseLiftJointMeasure m 0).map
        (fun p : (Fin m → Fin 0 → ℝ) × (Fin m → ℝ) ↦ p.2 i) =
        TauCeti.Probability.rademacherMeasure := by
      change (phaseLiftJointMeasure m 0).map ((fun ε : Fin m → ℝ ↦ ε i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, map_snd_phaseLiftJointMeasure,
        map_eval_stdRademacherVecMeasure]
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap_i
    rwa [ae_iff] at hae
  have hBc : Bᶜ = R := by
    ext p; simp only [B, R, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
      not_not]
  have hrad_one : (phaseLiftJointMeasure m 0).real R = 1 := by
    rw [← hBc, measureReal_compl hBm, probReal_univ, Measure.real, hB, ENNReal.toReal_zero,
      sub_zero]
  exact ((by linarith [Real.exp_pos (-thm2RateConst * (m : ℝ) * γ ^ 2)] :
    1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤ 1).trans_eq hrad_one.symm).trans
    (measureReal_mono huniv)

/-! ### 3. Main Recovery Guarantees: Theorems 2 and 1 -/

/-- **Stable PhaseLift Recovery with Adversarial Sparse Outliers and Bounded Noise**: for `0 ≤
s`, `0 < γ`, `s + 2 γ ≤ criticalOutlierRatio`, fixed outlier
support `S` with `|S| ≤ s m`, and `m ≥ thm2SampleConst * (log (γ⁻¹) / γ²) * n`, with
`phaseLiftJointMeasure m n`-probability at least `1 - 20 * exp (-thm2RateConst * m * γ²)`, the sign
vector `ε` has all coordinates `±1`, and for EVERY signal `x₀`, EVERY adversarial outlier `η`
supported on `S` with `εᵢ ηᵢ = |ηᵢ|` on `S`, EVERY dense noise `ξ`, and EVERY `X_hat ⪰ 0` with
objective value at most that of `x₀ x₀ᵀ`:
1. `‖X_hat - x₀ x₀ᵀ‖_F ≤ (thm2ErrC1 / γ + thm2ErrC2) * (‖ξ‖₁ / m)`,
2. unconditional `min(‖x_hat - x₀‖₂, ‖x_hat + x₀‖₂) ≤ 4 √((thm2ErrC1 / γ + thm2ErrC2) (‖ξ‖₁ / m))`,
3. for `x₀ ≠ 0`,
   `min(‖x_hat - x₀‖₂, ‖x_hat + x₀‖₂) ≤ 4 (thm2ErrC1 / γ + thm2ErrC2) (‖ξ‖₁ / (m ‖x₀‖₂))`,
4. under bounded SNR (`x₀ ≠ 0` and `‖ξ‖₁ / m ≤ (thm2ErrC1 / γ + thm2ErrC2) * ‖x₀‖₂²`),
   `min(‖x_hat - x₀‖₂, ‖x_hat + x₀‖₂) ≤ 4 (thm2ErrC1 / γ + thm2ErrC2) min(‖x₀‖₂, ‖ξ‖₁ / (m ‖x₀‖₂))`.
-/
theorem theorem2_stable_recovery {m n : ℕ} {s γ : ℝ} (hs0 : 0 ≤ s) (hγ : 0 < γ)
    (hsγ : s + 2 * γ ≤ criticalOutlierRatio) {S : Finset (Fin m)}
    (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    (hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ)) :
    let K_err : ℝ := thm2ErrC1 / γ + thm2ErrC2
    1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ (x₀ : Fin n → ℝ) (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ),
          (∀ i ∉ S, η i = 0) →
          (∀ i ∈ S, p.2 i * η i = |η i|) →
          (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) →
          IsRobustPhaseLiftSuboptimal p.1 b x₀ X_hat →
          let x_hat := leadingEigenvectorEstimate X_hat
          let noise_ratio := vecL1 ξ / (m : ℝ)
          frobeniusNorm (X_hat - rankOneLift x₀) ≤ K_err * noise_ratio ∧
          min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
            4 * Real.sqrt (K_err * noise_ratio) ∧
          (x₀ ≠ 0 →
            min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
              4 * K_err * (noise_ratio / vecNorm x₀)) ∧
          (x₀ ≠ 0 → noise_ratio ≤ K_err * (vecNorm x₀) ^ 2 →
            min (vecNorm (x_hat - x₀)) (vecNorm (x_hat + x₀)) ≤
              4 * K_err * min (vecNorm x₀) (noise_ratio / vecNorm x₀))} := by
  intro K_err
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact p_thm2_dim_zero hγ.le
  have hK_ge1 : 1 ≤ K_err := by
    dsimp [K_err]; linarith [thm2ErrC1_pos, div_nonneg thm2ErrC1_pos.le hγ.le, thm2ErrC2_def]
  have hK_nn : 0 ≤ K_err := by linarith
  have hγ_lt : γ < criticalOutlierRatio := by linarith
  have hs_lt : s < criticalOutlierRatio := by linarith
  have hγ_lt1 : γ < 1 := hγ_lt.trans criticalOutlierRatio_lt_one
  have hlog_gt1 : 1 < Real.log (γ⁻¹) := p_one_lt_log_inv_gamma hγ hγ_lt
  have hm_pos_real : (0 : ℝ) < m := (mul_pos (mul_pos thm2SampleConst_pos
    (div_pos (zero_lt_one.trans hlog_gt1) (sq_pos_of_pos hγ))) (Nat.cast_pos.mpr hn_pos)).trans_le
    hm_ge
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at hm_pos_real
  set lam : ℝ := (1 - criticalOutlierRatio) * (beta0 - alpha0) - 5 / 4
  set Δ : ℝ := robcSlopeConst * γ / 4
  set c_robc : ℝ := minBalanceFun (s + γ) - robcSlopeConst * γ / 2
  obtain ⟨⟨hlam_lo, hlam_lt1⟩, ⟨hΔ_pos, hΔ_lt_lam⟩, ⟨hΔ_ge, _⟩, hm_rip, hm_robc, hm_dc⟩ :=
    p_thm2_sample_bounds hγ hγ_lt hm_ge
  change 1 / 10 < lam at hlam_lo; change lam < 1 at hlam_lt1
  change 0 < Δ at hΔ_pos; change Δ < lam at hΔ_lt_lam; change γ / 800 ≤ Δ at hΔ_ge
  have hlam_mem : lam ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hlam_lt1.le⟩
  have hΔ_mem : Δ ∈ Ioc (0 : ℝ) 1 := ⟨hΔ_pos, (hΔ_lt_lam.trans hlam_lt1).le⟩
  have hc_margin : robcSlopeConst * γ / 2 ≤ c_robc :=
    robcSlopeConst_half_le_minBalanceFun_margin hs0 hγ hsγ
  obtain ⟨hexp_rip, hexp_robc, hexp_Δ, hexp_lam⟩ :=
    p_thm2_exp_rate_bounds hm_pos_real hγ hγ_lt1 hΔ_ge hΔ_lt_lam
  let E₁ : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    Prod.fst ⁻¹' {a | HasUpperNuclearRIP a (1 + 1 / 4)}
  let E₂ : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    Prod.fst ⁻¹' {a | HasROBC a s c_robc}
  have hE₁m : MeasurableSet E₁ :=
    (measurableSet_hasUpperNuclearRIP m n (1 + 1 / 4)).preimage measurable_fst
  have hE₂m : MeasurableSet E₂ := (measurableSet_hasROBC m n s c_robc).preimage measurable_fst
  have hE₁_prob : 1 - 2 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m n).real E₁ := by
    have hrip := lemma11_upperNuclearRIP hm1 ⟨by norm_num, by norm_num⟩ hm_rip
    rw [show E₁ = Prod.fst ⁻¹' {a | HasUpperNuclearRIP a (1 + 1 / 4)} from rfl,
      ← map_measureReal_apply measurable_fst (measurableSet_hasUpperNuclearRIP m n (1 + 1 / 4)),
      map_fst_phaseLiftJointMeasure]
    linarith
  have hE₂_prob : 1 - 7 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m n).real E₂ := by
    have hrobc := theorem4_robc (s := s) ⟨hγ, hγ_lt⟩ hm_robc
    rw [show E₂ = Prod.fst ⁻¹' {a | HasROBC a s c_robc} from rfl,
      ← map_measureReal_apply measurable_fst (measurableSet_hasROBC m n s c_robc),
      map_fst_phaseLiftJointMeasure]
    linarith
  obtain ⟨E₃, hE₃m, hE₃_raw, hE₃_spec⟩ :=
    exists_measurableSet_dual_certificate hs_lt hS hlam_mem hΔ_mem hm_dc
  have hE₃_prob : 1 - 11 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m n).real E₃ := by linarith
  have hinter_prob := p_measureReal_inter_three_ge hE₁m hE₂m hE₃m hE₁_prob hE₂_prob hE₃_prob
  rw [show 2 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) +
      7 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) +
      11 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) =
      20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) by ring] at hinter_prob
  refine hinter_prob.trans (measureReal_mono ?_)
  rintro ⟨a, ε⟩ ⟨⟨hrip, hrobc⟩, hdc⟩
  obtain ⟨hrad, hdc_all⟩ := hE₃_spec (a, ε) hdc
  refine ⟨hrad, fun x₀ η ξ b X_hat hη_supp halign hb hsub ↦ ?_⟩
  obtain ⟨hX_psd, hopt⟩ := isRobustPhaseLiftSuboptimal_iff.mp hsub
  have hfrob : frobeniusNorm (X_hat - rankOneLift x₀) ≤ K_err * (vecL1 ξ / (m : ℝ)) := by
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      exact p_thm2_zero_signal hm_pos_real hγ hγ_lt hc_margin hX_psd hopt hη_supp halign hb
        (hdc_all 0) rfl
    · exact p_thm2_nonzero_signal hm1 hx₀ hγ hγ_lt hc_margin hS hrip hrobc hX_psd hopt hη_supp
        halign hb (hdc_all (unitDir x₀)) rfl rfl
  have hrank1 := (frobeniusNorm_rankOneLift_leadingEigenvectorEstimate_sub_le hX_psd x₀).trans
    (mul_le_mul_of_nonneg_left hfrob (by positivity))
  have hvec := min_vecNorm_sub_or_add_le_of_rankOneLift_sub hrank1
  refine ⟨hfrob, hvec.1.trans ?_, fun hx₀ ↦ ?_, fun hx₀ hSNR ↦ ?_⟩
  · have hnr : 0 ≤ K_err * (vecL1 ξ / (m : ℝ)) :=
      mul_nonneg hK_nn (div_nonneg (vecL1_nonneg ξ) hm_pos_real.le)
    rw [Real.sqrt_mul (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (2 * Real.sqrt 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    linarith
  · refine (hvec.2 hx₀).trans_eq ?_
    calc Real.sqrt 2 * (2 * Real.sqrt 2 * (K_err * (vecL1 ξ / (m : ℝ)))) / vecNorm x₀
        = 2 * (Real.sqrt 2 * Real.sqrt 2) * K_err * (vecL1 ξ / (m : ℝ) / vecNorm x₀) := by ring
      _ = 4 * K_err * (vecL1 ξ / (m : ℝ) / vecNorm x₀) := by
          rw [Real.mul_self_sqrt zero_le_two]; ring
  · have hsnr := leadingEigenvectorEstimate_error_le_min hX_psd hx₀
      (div_nonneg (vecL1_nonneg ξ) hm_pos_real.le)
      (by rwa [max_eq_left hK_ge1]) hfrob
    rwa [max_eq_left hK_ge1] at hsnr

/-- **Exact Noiseless PhaseLift Recovery with Adversarial Sparse Outliers**:
specializing `theorem2_stable_recovery` at `ξ = 0`, with `phaseLiftJointMeasure m n`-probability
at least `1 - 20 * exp (-thm2RateConst * m * γ²)`, for every `x₀`, every `η` supported on `S`
with `εᵢ ηᵢ = |ηᵢ|`, and `bᵢ = ⟨aᵢ, x₀⟩² + ηᵢ`, `rankOneLift x₀` is the unique global
Robust-PhaseLift minimizer and `leadingEigenvectorEstimate X_hat` recovers `±x₀` exactly. -/
theorem theorem1_exact_recovery {m n : ℕ} {s γ : ℝ} (hs0 : 0 ≤ s) (hγ : 0 < γ)
    (hsγ : s + 2 * γ ≤ criticalOutlierRatio) {S : Finset (Fin m)}
    (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    (hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ)) :
    1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ (x₀ : Fin n → ℝ) (η b : Fin m → ℝ),
          (∀ i ∉ S, η i = 0) →
          (∀ i ∈ S, p.2 i * η i = |η i|) →
          (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i) →
          IsRobustPhaseLiftMinimizer p.1 b (rankOneLift x₀) ∧
          ∀ X_hat : Matrix (Fin n) (Fin n) ℝ,
            IsRobustPhaseLiftSuboptimal p.1 b x₀ X_hat →
              X_hat = rankOneLift x₀ ∧
              (leadingEigenvectorEstimate X_hat = x₀ ∨
                leadingEigenvectorEstimate X_hat = -x₀)} := by
  refine (theorem2_stable_recovery hs0 hγ hsγ hS hm_ge).trans (measureReal_mono ?_)
  rintro p ⟨hp_rad, hp_rec⟩
  refine ⟨hp_rad, fun x₀ η b hη_supp halign hb ↦ ?_⟩
  have hzero_vec : ∀ X_hat : Matrix (Fin n) (Fin n) ℝ,
      IsRobustPhaseLiftSuboptimal p.1 b x₀ X_hat →
        X_hat = rankOneLift x₀ ∧
          (leadingEigenvectorEstimate X_hat = x₀ ∨ leadingEigenvectorEstimate X_hat = -x₀) := by
    intro X_hat hsub
    obtain ⟨hfrob, hmin, _⟩ := hp_rec x₀ η 0 b X_hat hη_supp halign
      (fun i ↦ by simpa using hb i) hsub
    have hL0 : vecL1 (0 : Fin m → ℝ) / (m : ℝ) = 0 := by simp [vecL1_def]
    rw [hL0, mul_zero] at hfrob hmin
    have hX_eq : X_hat = rankOneLift x₀ := sub_eq_zero.mp <|
      frobeniusNorm_eq_zero_iff.mp (le_antisymm hfrob (frobeniusNorm_nonneg _))
    have hvec_zero {v : Fin n → ℝ} (hv : vecNorm v ≤ 0) : v = 0 := by
      have hv0 : vecNorm v = 0 := le_antisymm hv (by rw [vecNorm_def]; exact Real.sqrt_nonneg _)
      have hsq : dotProduct v v = 0 := by rw [← vecNorm_sq, hv0, sq, mul_zero]
      rw [dotProduct_self_eq_sum_sq,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
      ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
    rw [Real.sqrt_zero, mul_zero] at hmin
    rcases min_le_iff.mp hmin with h1 | h2
    · exact ⟨hX_eq, Or.inl (sub_eq_zero.mp (hvec_zero h1))⟩
    · exact ⟨hX_eq, Or.inr (eq_neg_of_add_eq_zero_left (hvec_zero h2))⟩
  rw [isRobustPhaseLiftMinimizer_iff]
  refine ⟨⟨posSemidef_rankOneLift x₀, fun X hX ↦ ?_⟩, hzero_vec⟩
  by_contra hlt; push Not at hlt
  have hXeq := (hzero_vec X (isRobustPhaseLiftSuboptimal_iff.mpr ⟨hX, hlt.le⟩)).1
  rw [hXeq] at hlt
  exact lt_irrefl _ hlt

/-! ### 4. Joint Non-Vacuity Witnesses for Theorems 1 and 2 -/

private lemma p_twenty_mul_exp_neg_four_lt_one : 20 * rexp (-4) < 1 := by
  have he1 : (5 / 2 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (20 : ℝ) < rexp 4 := by
    have h1 : (5 / 2 : ℝ) ^ 4 < (rexp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith
  have hmul := mul_lt_mul_of_pos_right he4 (Real.exp_pos (-4))
  rw [← Real.exp_add, show (4 : ℝ) + -4 = 0 by norm_num, Real.exp_zero] at hmul
  linarith

/-- Joint non-vacuity witness for `theorem1_exact_recovery` at `n = 2`, `γ = 1 / 10 ^ 7`, `s = 0`,
`S = ∅`, and explicit `m` giving strictly positive probability lower bound. -/
theorem theorem1_nonvacuous_witness :
    ∃ (m n : ℕ) (s γ : ℝ) (S : Finset (Fin m)),
      0 ≤ s ∧ 0 < γ ∧ s + 2 * γ ≤ criticalOutlierRatio ∧
      (S.card : ℝ) ≤ s * (m : ℝ) ∧
      thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) ∧
      0 < 1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) := by
  let γ : ℝ := 1 / 10 ^ 7
  have hγ : 0 < γ := by norm_num [γ]
  have hsγ : 0 + 2 * γ ≤ criticalOutlierRatio :=
    (by norm_num [γ] : (0 : ℝ) + 2 * γ ≤ 1 / 10 ^ 6).trans criticalOutlierRatio_ge_one_div_million
  let m : ℕ := Nat.ceil (max (thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ))
    (4 / (thm2RateConst * γ ^ 2)))
  have hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ) ≤ (m : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hm_exp : 4 / (thm2RateConst * γ ^ 2) ≤ (m : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hexp4 : rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤ rexp (-4) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hm_exp (mul_pos thm2RateConst_pos (sq_pos_of_pos hγ)).le
    have hid : 4 / (thm2RateConst * γ ^ 2) * (thm2RateConst * γ ^ 2) = 4 := by
      field_simp [thm2RateConst_pos.ne', hγ.ne']
    rw [hid] at hmul; linarith
  have hexp_neg4 := p_twenty_mul_exp_neg_four_lt_one
  refine ⟨m, 2, 0, γ, ∅, le_rfl, hγ, hsγ, by simp, hm_ge, by linarith⟩

/-- Joint non-vacuity witness for `theorem2_stable_recovery` at `n = 2`, positive outlier
fraction `s = 1 / 10 ^ 7`, `γ = 1 / 10 ^ 7`, nonempty singleton outlier support `S`, and explicit
`m` verifying all hypotheses and strictly positive probability lower bound. -/
theorem theorem2_nonvacuous_witness :
    ∃ (m n : ℕ) (s γ : ℝ) (S : Finset (Fin m)),
      S.Nonempty ∧ 0 < s ∧ 0 < γ ∧ s + 2 * γ ≤ criticalOutlierRatio ∧
      (S.card : ℝ) ≤ s * (m : ℝ) ∧
      thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) ∧
      0 < 1 - 20 * rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) := by
  let s : ℝ := 1 / 10 ^ 7
  let γ : ℝ := 1 / 10 ^ 7
  have hs : 0 < s := by norm_num [s]
  have hγ : 0 < γ := by norm_num [γ]
  have hsγ : s + 2 * γ ≤ criticalOutlierRatio :=
    (by norm_num [s, γ] : s + 2 * γ ≤ 1 / 10 ^ 6).trans criticalOutlierRatio_ge_one_div_million
  let m : ℕ := Nat.ceil (max (thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ))
    (max (4 / (thm2RateConst * γ ^ 2)) (1 / s)))
  have hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ) ≤ (m : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hm_exp : 4 / (thm2RateConst * γ ^ 2) ≤ (m : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  have hm_s : 1 / s ≤ (m : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  have hm_pos : 0 < m := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_s
    exact Nat.cast_pos.mp hm_pos_r
  let S : Finset (Fin m) := {⟨0, hm_pos⟩}
  have hS_ne : S.Nonempty := Finset.singleton_nonempty _
  have hS_card : (S.card : ℝ) ≤ s * (m : ℝ) := by
    rw [Finset.card_singleton, Nat.cast_one]
    calc (1 : ℝ) = s * (1 / s) := by field_simp [hs.ne']
      _ ≤ s * (m : ℝ) := mul_le_mul_of_nonneg_left hm_s hs.le
  have hexp4 : rexp (-thm2RateConst * (m : ℝ) * γ ^ 2) ≤ rexp (-4) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hm_exp (mul_pos thm2RateConst_pos (sq_pos_of_pos hγ)).le
    have hid : 4 / (thm2RateConst * γ ^ 2) * (thm2RateConst * γ ^ 2) = 4 := by
      field_simp [thm2RateConst_pos.ne', hγ.ne']
    rw [hid] at hmul; linarith
  have hexp_neg4 := p_twenty_mul_exp_neg_four_lt_one
  refine ⟨m, 2, s, γ, S, hS_ne, hs, hγ, hsγ, hS_card, hm_ge, by linarith⟩

/-! ### 5. Full-Ensemble Refutation of the Unrestricted `min` Eigenvector Bound -/

private lemma p_vec_eq_zero_of_vecNorm_le_zero {n : ℕ} {v : Fin n → ℝ} (hv : vecNorm v ≤ 0) :
    v = 0 := by
  have hv0 : vecNorm v = 0 := le_antisymm hv (by rw [vecNorm_def]; exact Real.sqrt_nonneg _)
  have hsq : dotProduct v v = 0 := by rw [← vecNorm_sq, hv0, sq, mul_zero]
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

private lemma p_vecNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    vecNorm (c • x) = |c| * vecNorm x := by
  rw [vecNorm_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← vecNorm_def]

/-- **Full-ensemble refutation of the unrestricted `min(‖x₀‖₂, ‖ξ‖₁ / (m ‖x₀‖₂))` eigenvector
bound**: under **all** standing hypotheses of `theorem2_stable_recovery`
(`0 ≤ s`, `0 < γ`, `s + 2 γ ≤ criticalOutlierRatio`, `|S| ≤ s m`,
`m ≥ thm2SampleConst * (log (γ⁻¹) / γ²) * n`) and **every** nonzero ground-truth signal
`x₀ ≠ 0`, for every constant `C_bound > 0`, with `phaseLiftJointMeasure m n`-probability `1`,
there exist sparse outlier `η` supported on `S` (nonzero on `S` with `εᵢ ηᵢ = |ηᵢ|`), dense
noise `ξ`, observation `b`, and an exact global Robust-PhaseLift minimizer `X_hat`
(`IsRobustPhaseLiftMinimizer p.1 b X_hat`) exceeding `‖x₀‖₂² < ‖ξ‖₁ / m` and violating
`min(‖x_hat - x₀‖₂, ‖x_hat + x₀‖₂) ≤ C_bound * min(‖x₀‖₂, ‖ξ‖₁ / (m ‖x₀‖₂))`. -/
theorem not_unconditional_eigenvector_min_bound {m n : ℕ} {s γ : ℝ} (hs0 : 0 ≤ s)
    (hγ : 0 < γ) (hsγ : s + 2 * γ ≤ criticalOutlierRatio) {S : Finset (Fin m)}
    (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    (hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0) {C_bound : ℝ} (hC : 0 < C_bound) :
    (phaseLiftJointMeasure m n).real {p |
      (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
      ∃ (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ),
        (∀ i ∉ S, η i = 0) ∧
        (∀ i ∈ S, p.2 i * η i = |η i|) ∧
        (∀ i ∈ S, η i ≠ 0) ∧
        (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) ∧
        IsRobustPhaseLiftMinimizer p.1 b X_hat ∧
        (vecNorm x₀) ^ 2 < vecL1 ξ / (m : ℝ) ∧
        C_bound * min (vecNorm x₀) (vecL1 ξ / ((m : ℝ) * vecNorm x₀)) <
          min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
              (vecNorm (leadingEigenvectorEstimate X_hat + x₀))} = 1 := by
  have hn_pos : 0 < n := by
    by_contra h0
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h0
    exact hx₀ (Subsingleton.elim x₀ 0)
  have hγ_lt : γ < criticalOutlierRatio := by linarith
  have hlog_gt1 : 1 < Real.log (γ⁻¹) := p_one_lt_log_inv_gamma hγ hγ_lt
  have hm_pos_real : (0 : ℝ) < m := (mul_pos (mul_pos thm2SampleConst_pos
    (div_pos (zero_lt_one.trans hlog_gt1) (sq_pos_of_pos hγ))) (Nat.cast_pos.mpr hn_pos)).trans_le
    hm_ge
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at hm_pos_real
  let i₀ : Fin m := ⟨0, hm1⟩
  let u₀ : Fin n → ℝ := unitDir x₀
  have hu₀ : dotProduct u₀ u₀ = 1 := dotProduct_unitDir_self hx₀
  have hmeas_dot : Measurable (fun v : Fin n → ℝ ↦ dotProduct v u₀) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  have hmeas_proj : Measurable
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dotProduct (p.1 i₀) u₀) :=
    hmeas_dot.comp ((measurable_pi_apply i₀).comp measurable_fst)
  have hmap_gauss : (phaseLiftJointMeasure m n).map
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dotProduct (p.1 i₀) u₀) =
      gaussianReal 0 1 := by
    change (phaseLiftJointMeasure m n).map
      (((fun v : Fin n → ℝ ↦ dotProduct v u₀) ∘ (fun a : Fin m → Fin n → ℝ ↦ a i₀)) ∘
        Prod.fst) = _
    rw [← Measure.map_map (hmeas_dot.comp (measurable_pi_apply i₀)) measurable_fst,
      map_fst_phaseLiftJointMeasure, ← Measure.map_map hmeas_dot (measurable_pi_apply i₀),
      map_row_stdGaussianMatrixMeasure, map_dotProduct_stdGaussianVecMeasure_of_unit hu₀]
  let Z0 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) := {p | dotProduct (p.1 i₀) u₀ = 0}
  have hZ0m : MeasurableSet Z0 := measurableSet_eq_fun hmeas_proj measurable_const
  have hZ0_null : phaseLiftJointMeasure m n Z0 = 0 := by
    have hpre : Z0 = (fun p ↦ dotProduct (p.1 i₀) u₀) ⁻¹' {(0 : ℝ)} := by ext p; simp [Z0]
    rw [hpre, ← Measure.map_apply hmeas_proj (measurableSet_singleton (0 : ℝ)), hmap_gauss]
    have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton (0 : ℝ)
  let B : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    ⋃ i : Fin m, {p | ¬ (p.2 i = 1 ∨ p.2 i = -1)}
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun i ↦
    ((measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)).compl
  have hB_null : phaseLiftJointMeasure m n B = 0 := measure_iUnion_null fun i ↦ by
    have hmap_i : (phaseLiftJointMeasure m n).map
        (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 i) =
        TauCeti.Probability.rademacherMeasure := by
      change (phaseLiftJointMeasure m n).map ((fun ε : Fin m → ℝ ↦ ε i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, map_snd_phaseLiftJointMeasure,
        map_eval_stdRademacherVecMeasure]
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap_i
    rwa [ae_iff] at hae
  let G : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) := (B ∪ Z0)ᶜ
  have hBZ_null : phaseLiftJointMeasure m n (B ∪ Z0) = 0 :=
    le_antisymm ((measure_union_le B Z0).trans (by simp [hB_null, hZ0_null])) zero_le
  have hG_prob : (phaseLiftJointMeasure m n).real G = 1 := by
    rw [measureReal_compl (hBm.union hZ0m), probReal_univ, Measure.real, hBZ_null,
      ENNReal.toReal_zero, sub_zero]
  have hGE : G ⊆ {p |
      (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
      ∃ (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ),
        (∀ i ∉ S, η i = 0) ∧
        (∀ i ∈ S, p.2 i * η i = |η i|) ∧
        (∀ i ∈ S, η i ≠ 0) ∧
        (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) ∧
        IsRobustPhaseLiftMinimizer p.1 b X_hat ∧
        (vecNorm x₀) ^ 2 < vecL1 ξ / (m : ℝ) ∧
        C_bound * min (vecNorm x₀) (vecL1 ξ / ((m : ℝ) * vecNorm x₀)) <
          min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
              (vecNorm (leadingEigenvectorEstimate X_hat + x₀))} := by
    intro p hpG
    have hp_not_B : p ∉ B := fun h ↦ hpG (Or.inl h)
    have hp_not_Z0 : p ∉ Z0 := fun h ↦ hpG (Or.inr h)
    have hp_rad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
      by_contra hi
      exact hp_not_B (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hdot_u0 : dotProduct (p.1 i₀) u₀ ≠ 0 := by simpa [Z0] using hp_not_Z0
    have hx₀_pos : 0 < vecNorm x₀ := p_vecNorm_pos hx₀
    have hdot_x0 : dotProduct (p.1 i₀) x₀ ≠ 0 := by
      intro hzero
      apply hdot_u0
      simp only [u₀, unitDir_of_ne_zero hx₀, dotProduct_smul, smul_eq_mul, hzero, mul_zero]
    have hsum_pos : 0 < ∑ i : Fin m, (dotProduct (p.1 i) x₀) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hdot_x0)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (dotProduct (p.1 i) x₀)) (Finset.mem_univ i₀))
    let avg_sq : ℝ := (∑ i : Fin m, (dotProduct (p.1 i) x₀) ^ 2) / (m : ℝ)
    have havg_pos : 0 < avg_sq := div_pos hsum_pos hm_pos_real
    let M : ℝ := max ((C_bound + 2) ^ 2) (1 + (2 * (vecNorm x₀) ^ 2 + s) / avg_sq)
    have hM_ge_C : (C_bound + 2) ^ 2 ≤ M := le_max_left _ _
    have hM_ge_snr : 1 + (2 * (vecNorm x₀) ^ 2 + s) / avg_sq ≤ M := le_max_right _ _
    have hM_gt4 : 4 < M := lt_of_lt_of_le (by nlinarith [hC]) hM_ge_C
    have hM_pos : 0 < M := by linarith
    have hsqrtM_ge : C_bound + 2 ≤ Real.sqrt M :=
      (Real.sqrt_sq (by linarith : 0 ≤ C_bound + 2)).symm.trans_le (Real.sqrt_le_sqrt hM_ge_C)
    let η : Fin m → ℝ := fun i ↦ if i ∈ S then p.2 i else 0
    let ξ : Fin m → ℝ := fun i ↦ (M - 1) * (dotProduct (p.1 i) x₀) ^ 2 - η i
    let b : Fin m → ℝ := fun i ↦ M * (dotProduct (p.1 i) x₀) ^ 2
    let X_hat : Matrix (Fin n) (Fin n) ℝ := M • rankOneLift x₀
    have hX_psd : X_hat.PosSemidef := (posSemidef_rankOneLift x₀).smul hM_pos.le
    have hmin_opt : IsRobustPhaseLiftMinimizer p.1 b X_hat := by
      rw [isRobustPhaseLiftMinimizer_iff]
      refine ⟨hX_psd, fun _ _ ↦ ?_⟩
      have hzero : measureOp p.1 X_hat - b = 0 := by
        ext i
        simp only [X_hat, b, Pi.sub_apply, Pi.zero_apply, measureOp_smul, Pi.smul_apply,
          smul_eq_mul, measureOp_rankOneLift, sub_self]
      rw [hzero, show vecL1 (0 : Fin m → ℝ) = 0 by simp [vecL1_def]]
      exact vecL1_nonneg _
    have hη_l1 : vecL1 η = (S.card : ℝ) := by
      rw [vecL1_def]
      calc ∑ i : Fin m, |η i|
          = ∑ i : Fin m, if i ∈ S then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S
            · simp only [η, hi, ↓reduceIte]
              rcases hp_rad i with h | h <;> simp [h]
            · simp [η, hi]
        _ = (S.card : ℝ) := by simp
    have hξ_lower :
        (M - 1) * (∑ i : Fin m, (dotProduct (p.1 i) x₀) ^ 2) - vecL1 η ≤ vecL1 ξ := by
      rw [vecL1_def, vecL1_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri := abs_add_le ((M - 1) * (dotProduct (p.1 i) x₀) ^ 2 - η i) (η i)
      rw [sub_add_cancel] at htri
      have hnn : (M - 1) * (dotProduct (p.1 i) x₀) ^ 2 ≤
          |(M - 1) * (dotProduct (p.1 i) x₀) ^ 2| := le_abs_self _
      dsimp [ξ]
      linarith
    have hξ_avg_ge : (M - 1) * avg_sq - s ≤ vecL1 ξ / (m : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hξ_lower hm_pos_real.le
      rw [sub_div, mul_div_assoc, hη_l1] at hdiv
      have hS_div : (S.card : ℝ) / (m : ℝ) ≤ s := (div_le_iff₀ hm_pos_real).mpr hS
      change (M - 1) * avg_sq - (S.card : ℝ) / (m : ℝ) ≤ vecL1 ξ / (m : ℝ) at hdiv
      linarith
    have hsnr_lt : (vecNorm x₀) ^ 2 < vecL1 ξ / (m : ℝ) := by
      have h2 : (2 * (vecNorm x₀) ^ 2 + s) / avg_sq ≤ M - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h2 havg_pos.le
      rw [div_mul_cancel₀ _ havg_pos.ne'] at hmul
      have hx₀2_pos : 0 < (vecNorm x₀) ^ 2 := sq_pos_of_pos hx₀_pos
      linarith
    let z : Fin n → ℝ := Real.sqrt M • x₀
    have hXz : X_hat = rankOneLift z := by
      ext i j
      simp only [X_hat, z, Matrix.smul_apply, smul_eq_mul, rankOneLift_apply]
      calc M * (x₀ i * x₀ j) = (Real.sqrt M * Real.sqrt M) * (x₀ i * x₀ j) := by
            rw [Real.mul_self_sqrt hM_pos.le]
        _ = (Real.sqrt M * x₀ i) * (Real.sqrt M * x₀ j) := by ring
    have hrank_zero :
        frobeniusNorm (rankOneLift (leadingEigenvectorEstimate X_hat) - rankOneLift z) ≤ 0 := by
      simpa [← hXz, frobeniusNorm_zero, mul_zero] using
        frobeniusNorm_rankOneLift_leadingEigenvectorEstimate_sub_le hX_psd z
    have hmin_z : min (vecNorm (leadingEigenvectorEstimate X_hat - z))
        (vecNorm (leadingEigenvectorEstimate X_hat + z)) ≤ 0 := by
      simpa [Real.sqrt_zero, mul_zero] using
        (min_vecNorm_sub_or_add_le_of_rankOneLift_sub hrank_zero).1
    have hmin_val : min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
        (vecNorm (leadingEigenvectorEstimate X_hat + x₀)) = (Real.sqrt M - 1) * vecNorm x₀ := by
      rcases min_le_iff.mp hmin_z with hsub0 | hadd0
      · have hxhat : leadingEigenvectorEstimate X_hat = z :=
          sub_eq_zero.mp (p_vec_eq_zero_of_vecNorm_le_zero hsub0)
        have hsub : leadingEigenvectorEstimate X_hat - x₀ = (Real.sqrt M - 1) • x₀ := by
          rw [hxhat]; dsimp [z]; rw [sub_smul, one_smul]
        have hadd : leadingEigenvectorEstimate X_hat + x₀ = (Real.sqrt M + 1) • x₀ := by
          rw [hxhat]; dsimp [z]; rw [add_smul, one_smul]
        rw [hsub, hadd, p_vecNorm_smul, p_vecNorm_smul,
          abs_of_pos (by linarith), abs_of_pos (by linarith),
          min_eq_left (mul_le_mul_of_nonneg_right (by linarith) hx₀_pos.le)]
      · have hxhat : leadingEigenvectorEstimate X_hat = -z :=
          eq_neg_of_add_eq_zero_left (p_vec_eq_zero_of_vecNorm_le_zero hadd0)
        have hsub : leadingEigenvectorEstimate X_hat - x₀ = (-(Real.sqrt M + 1)) • x₀ := by
          rw [hxhat]; dsimp [z]; ext i; simp; ring
        have hadd : leadingEigenvectorEstimate X_hat + x₀ = (-(Real.sqrt M - 1)) • x₀ := by
          rw [hxhat]; dsimp [z]; ext i; simp; ring
        rw [hsub, hadd, p_vecNorm_smul, p_vecNorm_smul, abs_neg, abs_neg,
          abs_of_pos (by linarith), abs_of_pos (by linarith),
          min_eq_right (mul_le_mul_of_nonneg_right (by linarith) hx₀_pos.le)]
    have hviol : C_bound * min (vecNorm x₀) (vecL1 ξ / ((m : ℝ) * vecNorm x₀)) <
        min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
            (vecNorm (leadingEigenvectorEstimate X_hat + x₀)) := by
      have h1 : C_bound * min (vecNorm x₀) (vecL1 ξ / ((m : ℝ) * vecNorm x₀)) ≤
          C_bound * vecNorm x₀ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
      have h2 : C_bound * vecNorm x₀ < (Real.sqrt M - 1) * vecNorm x₀ :=
        mul_lt_mul_of_pos_right (by linarith) hx₀_pos
      linarith
    have hη_supp : ∀ i ∉ S, η i = 0 := fun i hi ↦ by simp [η, hi]
    have hη_align : ∀ i ∈ S, p.2 i * η i = |η i| := fun i hi ↦ by
      simp only [η, hi, ↓reduceIte]
      rcases hp_rad i with h | h <;> simp [h]
    have hη_nz : ∀ i ∈ S, η i ≠ 0 := fun i hi ↦ by
      simp only [η, hi, ↓reduceIte]
      rcases hp_rad i with h | h <;> norm_num [h]
    exact ⟨hp_rad, η, ξ, b, X_hat, hη_supp, hη_align, hη_nz,
      fun i ↦ by dsimp [b, η, ξ]; ring, hmin_opt, hsnr_lt, hviol⟩
  exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (hG_prob.symm.trans_le (measureReal_mono hGE))

/-- Joint non-vacuity witness for `not_unconditional_eigenvector_min_bound` at `n = 2`, nonempty
outlier support `S`, positive `s = γ = 1 / 10 ^ 7`, nonzero signal `x₀ = ![1, 0]`, and every
`C_bound > 0`. -/
theorem theorem2_erratum_nonvacuous_witness {C_bound : ℝ} (hC : 0 < C_bound) :
    ∃ (m n : ℕ) (s γ : ℝ) (S : Finset (Fin m)) (x₀ : Fin n → ℝ),
      2 ≤ n ∧ S.Nonempty ∧ 0 < s ∧ 0 < γ ∧ s + 2 * γ ≤ criticalOutlierRatio ∧
      (S.card : ℝ) ≤ s * (m : ℝ) ∧
      thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (n : ℝ) ≤ (m : ℝ) ∧
      x₀ ≠ 0 ∧
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∃ (η ξ b : Fin m → ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ),
          (∀ i ∉ S, η i = 0) ∧
          (∀ i ∈ S, p.2 i * η i = |η i|) ∧
          (∀ i ∈ S, η i ≠ 0) ∧
          (∀ i : Fin m, b i = (dotProduct (p.1 i) x₀) ^ 2 + η i + ξ i) ∧
          IsRobustPhaseLiftMinimizer p.1 b X_hat ∧
          (vecNorm x₀) ^ 2 < vecL1 ξ / (m : ℝ) ∧
          C_bound * min (vecNorm x₀) (vecL1 ξ / ((m : ℝ) * vecNorm x₀)) <
            min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
                (vecNorm (leadingEigenvectorEstimate X_hat + x₀))} = 1 := by
  let s : ℝ := 1 / 10 ^ 7
  let γ : ℝ := 1 / 10 ^ 7
  have hs : 0 < s := by norm_num [s]
  have hγ : 0 < γ := by norm_num [γ]
  have hsγ : s + 2 * γ ≤ criticalOutlierRatio :=
    (by norm_num [s, γ] : s + 2 * γ ≤ 1 / 10 ^ 6).trans criticalOutlierRatio_ge_one_div_million
  let m : ℕ := Nat.ceil (max (thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ)) (1 / s))
  have hm_ge : thm2SampleConst * (Real.log (γ⁻¹) / γ ^ 2) * (2 : ℝ) ≤ (m : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hm_s : 1 / s ≤ (m : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_s)
  let S : Finset (Fin m) := {⟨0, hm_pos⟩}
  have hS_ne : S.Nonempty := Finset.singleton_nonempty _
  have hS_card : (S.card : ℝ) ≤ s * (m : ℝ) := by
    rw [Finset.card_singleton, Nat.cast_one]
    calc (1 : ℝ) = s * (1 / s) := by field_simp [hs.ne']
      _ ≤ s * (m : ℝ) := mul_le_mul_of_nonneg_left hm_s hs.le
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by simpa [x₀] using congrFun h 0
  exact ⟨m, 2, s, γ, S, x₀, le_rfl, hS_ne, hs, hγ, hsγ, hS_card, hm_ge, hx₀,
    not_unconditional_eigenvector_min_bound hs.le hγ hsγ hS_card hm_ge hx₀ hC⟩

end Papers.arxiv_2311_13219
end
