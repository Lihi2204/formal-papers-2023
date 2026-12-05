module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2303_05627.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Wavelet, Resolution, Copula-Density, and Besov Regularity Hypotheses

This module states the wavelet regularity and localization hypotheses (`WaveletH1`, `WaveletH2`,
`WaveletH3`, `WaveletH3Fin`), resolution growth assumption (`ResolutionH4`), polynomial
reproduction (`HasPolyReproduction`), weak-derivative compact-support regularity (`Condition1N`),
multivariate copula density predicate (`IsCopulaDensity`), Besov/Hölder class (`InBesovInfInf`),
and supremum norm (`copulaSupNorm`) with their structural properties.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_05627

/-! ### 4. Wavelet, Resolution, Copula-Density, and Besov Hypotheses -/

/-- Father wavelet regularity and compact support hypothesis on `[0, B]`. -/
def WaveletH1 (φ : ℝ → ℝ) (B : ℕ) : Prop := 1 ≤ B ∧ Differentiable ℝ φ ∧
  (∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ (∀ x, |φ x| ≤ M₀) ∧ (∀ x, |deriv φ x| ≤ M₁)) ∧
  (∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0)

/-- Definitional unfolding of `WaveletH1`. -/
theorem WaveletH1_def (φ : ℝ → ℝ) (B : ℕ) : WaveletH1 φ B ↔ 1 ≤ B ∧ Differentiable ℝ φ ∧
    (∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ (∀ x, |φ x| ≤ M₀) ∧ (∀ x, |deriv φ x| ≤ M₁)) ∧
    (∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) := Iff.rfl

/-- Logical equivalence characterization of `WaveletH1`. -/
@[simp] theorem WaveletH1_iff (φ : ℝ → ℝ) (B : ℕ) : WaveletH1 φ B ↔ 1 ≤ B ∧ Differentiable ℝ φ ∧
    (∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ (∀ x, |φ x| ≤ M₀) ∧ (∀ x, |deriv φ x| ≤ M₁)) ∧
    (∀ x, ¬ (0 ≤ x ∧ x ≤ (B : ℝ)) → φ x = 0) := by simp [WaveletH1_def]

namespace WaveletH1

/-- Positivity of the support bound `B` under `WaveletH1`. -/
theorem pos_B {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) : 1 ≤ B := h.1

/-- Global differentiability of `φ` under `WaveletH1`. -/
theorem differentiable {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) : Differentiable ℝ φ := h.2.1

/-- Continuity of `φ` under `WaveletH1`. -/
theorem continuous {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) : Continuous φ :=
  h.differentiable.continuous

/-- Uniform bound on `|φ|` under `WaveletH1`. -/
theorem bounded {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, |φ x| ≤ M₀ := by
  obtain ⟨M₀, _, h0, _, hφ, _⟩ := h.2.2.1; exact ⟨M₀, h0, hφ⟩

/-- Uniform bound on `|deriv φ|` under `WaveletH1`. -/
theorem deriv_bounded {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x, |deriv φ x| ≤ M₁ := by
  obtain ⟨_, M₁, _, h1, _, hd⟩ := h.2.2.1; exact ⟨M₁, h1, hd⟩

/-- Compact support containment in `[0, B]` under `WaveletH1`. -/
theorem support {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0 := h.2.2.2

/-- Global Lipschitz continuity of `φ` under `WaveletH1`. -/
theorem lipschitzWith {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  obtain ⟨M₁, hM₁, hd⟩ := h.deriv_bounded; let K : ℝ≥0 := ⟨M₁, hM₁⟩
  refine ⟨K, lipschitzWith_of_nnNorm_deriv_le h.differentiable fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hd x

/-- Global uniform continuity of `φ` under `WaveletH1`. -/
theorem uniformContinuous {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) : UniformContinuous φ :=
  let ⟨_, hK⟩ := h.lipschitzWith; hK.uniformContinuous

end WaveletH1

/-- Kernel envelope and localization hypothesis for `waveletKernelZ φ`. -/
def WaveletH2 (φ Φ : ℝ → ℝ) : Prop := Measurable Φ ∧ (∀ x, 0 ≤ Φ x) ∧
  (∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ (∀ x, Φ x ≤ M) ∧ (∀ x, R < |x| → Φ x = 0)) ∧
  (∀ x y, |waveletKernelZ φ x y| ≤ Φ (x - y)) ∧
  (∃ Mθ : ℝ, ∀ x, (∑' l : ℤ, |φ (x - (l : ℝ))|) ≤ Mθ)

/-- Definitional unfolding of `WaveletH2`. -/
theorem WaveletH2_def (φ Φ : ℝ → ℝ) : WaveletH2 φ Φ ↔ Measurable Φ ∧ (∀ x, 0 ≤ Φ x) ∧
    (∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ (∀ x, Φ x ≤ M) ∧ (∀ x, R < |x| → Φ x = 0)) ∧
    (∀ x y, |waveletKernelZ φ x y| ≤ Φ (x - y)) ∧
    (∃ Mθ : ℝ, ∀ x, (∑' l : ℤ, |φ (x - (l : ℝ))|) ≤ Mθ) := Iff.rfl

/-- Logical equivalence characterization of `WaveletH2`. -/
@[simp] theorem WaveletH2_iff (φ Φ : ℝ → ℝ) : WaveletH2 φ Φ ↔ Measurable Φ ∧ (∀ x, 0 ≤ Φ x) ∧
    (∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ (∀ x, Φ x ≤ M) ∧ (∀ x, R < |x| → Φ x = 0)) ∧
    (∀ x y, |waveletKernelZ φ x y| ≤ Φ (x - y)) ∧
    (∃ Mθ : ℝ, ∀ x, (∑' l : ℤ, |φ (x - (l : ℝ))|) ≤ Mθ) := Iff.rfl

/-- Every father wavelet satisfying `WaveletH1 φ B` admits a kernel envelope `Φ` with
`WaveletH2 φ Φ`. -/
theorem WaveletH1.exists_waveletH2 {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∃ Φ : ℝ → ℝ, WaveletH2 φ Φ := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := h.bounded
  let M : ℝ := ((B : ℝ) + 1) * M₀ ^ 2; let Φ : ℝ → ℝ := fun z ↦ if |z| ≤ (B : ℝ) then M else 0
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (sq_nonneg M₀)
  refine ⟨Φ, Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const, fun z ↦ by dsimp [Φ]; split_ifs <;> linarith,
    ⟨M, (B : ℝ), hM_nn, by exact_mod_cast h.pos_B, fun z ↦ by dsimp [Φ]; split_ifs <;> linarith,
      fun z hz ↦ by dsimp [Φ]; simp [not_le.mpr hz]⟩, fun x y ↦ ?_,
    ⟨((B : ℝ) + 2) * M₀, fun x ↦ thetaPhi_bdd h.support hM₀ x⟩⟩
  by_cases hxy : |x - y| ≤ (B : ℝ)
  · rw [show Φ (x - y) = M from ite_eq_left_iff.mpr fun hn ↦ (hn hxy).elim,
      waveletKernelZ_eq_sum_Icc h.support]
    calc |∑ l ∈ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋, φ (x - (l : ℝ)) * φ (y - (l : ℝ))|
        ≤ ∑ l ∈ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋, |φ (x - (l : ℝ)) * φ (y - (l : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋, M₀ ^ 2 := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, sq]; exact mul_le_mul (hM₀ _) (hM₀ _) (abs_nonneg _) hM₀_nn
      _ ≤ M := by
          simpa [M] using mul_le_mul_of_nonneg_right
            (card_Icc_ceil_sub_floor_le B y) (sq_nonneg M₀)
  · rw [waveletKernelZ_eq_zero_of_abs_sub_gt h.support (lt_of_not_ge hxy), abs_zero]
    exact (ite_eq_right_iff.mpr fun hle ↦ (hxy hle).elim).symm.le

/-- Uniform Lipschitz continuity of `y ↦ waveletKernelZ φ x y` under `WaveletH1`. -/
theorem waveletKernelZ_lipschitz_snd {φ : ℝ → ℝ} {B : ℕ} (h : WaveletH1 φ B) :
    ∃ K : ℝ≥0, ∀ x : ℝ, LipschitzWith K (fun y ↦ waveletKernelZ φ x y) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := h.bounded; obtain ⟨M₁, hM₁_nn, hM₁⟩ := h.deriv_bounded
  let K₀ : ℝ≥0 := ⟨M₁, hM₁_nn⟩
  have hφ_lip : LipschitzWith K₀ φ := lipschitzWith_of_nnNorm_deriv_le h.differentiable fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hM₁ x
  let Kval : ℝ := ((B : ℝ) + 1) * M₀ * M₁
  refine ⟨⟨Kval, mul_nonneg (mul_nonneg (by positivity) hM₀_nn) hM₁_nn⟩,
    fun x ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, waveletKernelZ_eq_sum_Icc_fst h.support x y₁,
    waveletKernelZ_eq_sum_Icc_fst h.support x y₂, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  calc |∑ l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋,
        φ (x - (l : ℝ)) * (φ (y₁ - (l : ℝ)) - φ (y₂ - (l : ℝ)))|
      ≤ ∑ l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋,
          |φ (x - (l : ℝ)) * (φ (y₁ - (l : ℝ)) - φ (y₂ - (l : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋, M₀ * (M₁ * |y₁ - y₂|) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul]; have hd := hφ_lip.dist_le_mul (y₁ - (l : ℝ)) (y₂ - (l : ℝ))
        simp only [Real.dist_eq, sub_sub_sub_cancel_right] at hd
        exact mul_le_mul (hM₀ _) hd (abs_nonneg _) hM₀_nn
    _ ≤ Kval * |y₁ - y₂| := by
        simpa [Kval, mul_assoc] using mul_le_mul_of_nonneg_right
          (card_Icc_ceil_sub_floor_le B x)
          (mul_nonneg hM₀_nn (mul_nonneg hM₁_nn (abs_nonneg _)))

/-- Unit-integral hypothesis for the translation-invariant kernel: `∫ x, K(x, y) dx = 1`. -/
def WaveletH3 (φ : ℝ → ℝ) : Prop := ∀ y : ℝ, ∫ x : ℝ, waveletKernelZ φ x y = 1

/-- Definitional unfolding of `WaveletH3`. -/
theorem WaveletH3_def (φ : ℝ → ℝ) :
    WaveletH3 φ ↔ ∀ y : ℝ, ∫ x : ℝ, waveletKernelZ φ x y = 1 := Iff.rfl

/-- Logical equivalence characterization of `WaveletH3`. -/
@[simp] theorem WaveletH3_iff (φ : ℝ → ℝ) :
    WaveletH3 φ ↔ ∀ y : ℝ, ∫ x : ℝ, waveletKernelZ φ x y = 1 := Iff.rfl

/-- Under `WaveletH3 φ`, `x ↦ waveletKernelZ φ x y` is Lebesgue integrable for all `y`. -/
theorem WaveletH3.integrable {φ : ℝ → ℝ} (h : WaveletH3 φ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ waveletKernelZ φ x y) := by
  by_contra hnot; linarith [integral_undef hnot, h y]

/-- Unit-integral predicate for the truncated finite-sum kernel `waveletKernelFin φ j`. -/
def WaveletH3Fin (φ : ℝ → ℝ) (j : ℕ) : Prop := ∀ y : ℝ, ∫ x : ℝ, waveletKernelFin φ j x y = 1

/-- Definitional unfolding of `WaveletH3Fin`. -/
theorem WaveletH3Fin_def (φ : ℝ → ℝ) (j : ℕ) :
    WaveletH3Fin φ j ↔ ∀ y : ℝ, ∫ x : ℝ, waveletKernelFin φ j x y = 1 := Iff.rfl

/-- Logical equivalence characterization of `WaveletH3Fin`. -/
@[simp] theorem WaveletH3Fin_iff (φ : ℝ → ℝ) (j : ℕ) :
    WaveletH3Fin φ j ↔ ∀ y : ℝ, ∫ x : ℝ, waveletKernelFin φ j x y = 1 := Iff.rfl

/-- Uniform positive lower and upper bounds on `kernelSqIntegral d φ j u` independent of `j` and
`u`, derived from `WaveletH2 φ Φ` and `WaveletH3 φ`. -/
theorem kernelSqIntegral_bounds {d : ℕ} {φ Φ : ℝ → ℝ} (h2 : WaveletH2 φ Φ)
    (h3 : WaveletH3 φ) : ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ D₁ ≤ D₂ ∧ ∀ (j : ℕ) (u : Fin d → ℝ),
      D₁ ≤ kernelSqIntegral d φ j u ∧ kernelSqIntegral d φ j u ≤ D₂ := by
  obtain ⟨_, _, ⟨M, R, _, hR_pos, hΦM, hΦ_supp⟩, hdom, _⟩ := h2
  let D₁1 : ℝ := (2 * R)⁻¹; let D₂1 : ℝ := 2 * R * M ^ 2
  have hD₁1_pos : 0 < D₁1 := inv_pos.mpr (by positivity)
  have h1D (y : ℝ) : D₁1 ≤ (∫ x : ℝ, (waveletKernelZ φ x y) ^ 2) ∧
      (∫ x : ℝ, (waveletKernelZ φ x y) ^ 2) ≤ D₂1 := by
    let S : Set ℝ := Set.Icc (y - R) (y + R)
    have hS_lt : volume S < ⊤ := isCompact_Icc.measure_lt_top
    have hS_vol : (volume S).toReal = 2 * R := by
      dsimp [S]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hzero_out : ∀ x ∉ S, waveletKernelZ φ x y = 0 := fun x hx ↦ abs_nonpos_iff.mp
      ((hdom x y).trans_eq (hΦ_supp (x - y) (not_le.mp fun hle ↦ by
        rw [abs_sub_le_iff] at hle; exact hx ⟨by linarith, by linarith⟩)))
    have hint_w := h3.integrable y
    have hbd_w (x : ℝ) : |waveletKernelZ φ x y| ≤ M := (hdom x y).trans (hΦM (x - y))
    have hint_sq_on : IntegrableOn (fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2) S :=
      Integrable.mono' (integrableOn_const (C := M ^ 2) (hs := hS_lt.ne))
        (hint_w.aestronglyMeasurable.pow 2).restrict (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (waveletKernelZ φ x y)), sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (hbd_w x) 2)
    have h_set_w : (∫ x in S, waveletKernelZ φ x y) = 1 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).trans (h3 y)
    have h_set_sq : (∫ x in S, (waveletKernelZ φ x y) ^ 2) = ∫ x, (waveletKernelZ φ x y) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero_out x hx]
    refine ⟨?_, ?_⟩
    · have hnonneg : 0 ≤ ∫ x in S, (waveletKernelZ φ x y - D₁1) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h_lin : ∫ x in S, (waveletKernelZ φ x y - D₁1) ^ 2 =
          (∫ x in S, waveletKernelZ φ x y ^ 2) -
            (2 * D₁1) * (∫ x in S, waveletKernelZ φ x y) +
            (volume S).toReal * D₁1 ^ 2 := by
        have hsub : IntegrableOn
            (fun x : ℝ ↦ waveletKernelZ φ x y ^ 2 - (2 * D₁1) * waveletKernelZ φ x y) S :=
          hint_sq_on.sub (hint_w.integrableOn.const_mul (2 * D₁1))
        calc ∫ x in S, (waveletKernelZ φ x y - D₁1) ^ 2
            = ∫ x in S, (waveletKernelZ φ x y ^ 2 - (2 * D₁1) * waveletKernelZ φ x y) +
                (fun _ : ℝ ↦ D₁1 ^ 2) x := by congr 1; ext x; ring
          _ = (∫ x in S, waveletKernelZ φ x y ^ 2 - (2 * D₁1) * waveletKernelZ φ x y) +
                ∫ _x in S, D₁1 ^ 2 :=
              integral_add hsub (integrableOn_const (C := D₁1 ^ 2) (hs := hS_lt.ne))
          _ = ((∫ x in S, waveletKernelZ φ x y ^ 2) -
                ∫ x in S, (2 * D₁1) * waveletKernelZ φ x y) + (volume S).toReal * D₁1 ^ 2 := by
              rw [integral_sub hint_sq_on (hint_w.integrableOn.const_mul (2 * D₁1))]
              simp [Measure.real]
          _ = _ := by rw [integral_const_mul]
      rw [h_lin, h_set_w, h_set_sq, hS_vol] at hnonneg
      linarith [show (2 * D₁1) * 1 - (2 * R) * D₁1 ^ 2 = D₁1 by dsimp [D₁1]; field_simp; ring]
    · rw [← h_set_sq]
      exact (setIntegral_mono_on hint_sq_on (integrableOn_const (C := M ^ 2) (hs := hS_lt.ne))
        measurableSet_Icc fun x _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd_w x) 2).trans_eq
        (by simp [Measure.real, hS_vol, D₂1])
  refine ⟨D₁1 ^ d, D₂1 ^ d, pow_pos hD₁1_pos d,
    pow_le_pow_left₀ hD₁1_pos.le ((h1D 0).1.trans (h1D 0).2) d, fun j u ↦ ?_⟩
  rw [kernelSqIntegral_eq_prod]
  exact ⟨(by simp : D₁1 ^ d = ∏ _m : Fin d, D₁1).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ hD₁1_pos.le) (fun m _ ↦ (h1D _).1)),
    (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun m _ ↦ (h1D _).2)).trans_eq (by simp)⟩

/-- Resolution-level growth hypothesis for `j : ℕ → ℕ`. -/
def ResolutionH4 (d : ℕ) (j : ℕ → ℕ) : Prop :=
  Monotone j ∧ Tendsto j atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n))) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (j n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop

/-- Definitional unfolding of `ResolutionH4`. -/
theorem ResolutionH4_def (d : ℕ) (j : ℕ → ℕ) : ResolutionH4 d j ↔
    Monotone j ∧ Tendsto j atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (j n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := Iff.rfl

/-- Logical equivalence characterization of `ResolutionH4`. -/
@[simp] theorem ResolutionH4_iff (d : ℕ) (j : ℕ → ℕ) : ResolutionH4 d j ↔
    Monotone j ∧ Tendsto j atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (j n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := Iff.rfl

/-- Polynomial reproduction up to degree `N` for `waveletKernelZ φ`. -/
def HasPolyReproduction (φ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ y : ℝ, ∀ m : ℕ, m ≤ N →
    ∫ x : ℝ, waveletKernelZ φ x y * (x - y) ^ m = if m = 0 then 1 else 0

/-- Definitional unfolding of `HasPolyReproduction`. -/
theorem HasPolyReproduction_def (φ : ℝ → ℝ) (N : ℕ) : HasPolyReproduction φ N ↔
    ∀ y : ℝ, ∀ m : ℕ, m ≤ N →
      ∫ x : ℝ, waveletKernelZ φ x y * (x - y) ^ m = if m = 0 then 1 else 0 := Iff.rfl

/-- Logical equivalence characterization of `HasPolyReproduction`. -/
@[simp] theorem HasPolyReproduction_iff (φ : ℝ → ℝ) (N : ℕ) : HasPolyReproduction φ N ↔
    ∀ y : ℝ, ∀ m : ℕ, m ≤ N →
      ∫ x : ℝ, waveletKernelZ φ x y * (x - y) ^ m = if m = 0 then 1 else 0 := Iff.rfl

/-- Polynomial reproduction of order `0` is equivalent to `WaveletH3`. -/
theorem hasPolyReproduction_zero_iff (φ : ℝ → ℝ) : HasPolyReproduction φ 0 ↔ WaveletH3 φ := by
  simp [HasPolyReproduction_iff, WaveletH3_iff]

/-- Any `HasPolyReproduction φ N` implies `WaveletH3 φ`. -/
theorem HasPolyReproduction.waveletH3 {φ : ℝ → ℝ} {N : ℕ} (h : HasPolyReproduction φ N) :
    WaveletH3 φ := fun y ↦ by simpa using h y 0 (Nat.zero_le N)

/-- Compactly supported weak-derivative regularity `W^{N,∞}([0, B])`. -/
def Condition1N (φ : ℝ → ℝ) (B N : ℕ) : Prop :=
  1 ≤ B ∧ (∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) ∧ (N = 0 → ∃ M : ℝ, ∀ x, |φ x| ≤ M) ∧
    (∀ k : ℕ, k + 1 < N → Differentiable ℝ (iteratedDeriv k φ)) ∧
    (0 < N → ∃ M : ℝ, ∀ x y : ℝ,
      |iteratedDeriv (N - 1) φ x - iteratedDeriv (N - 1) φ y| ≤ M * |x - y|)

/-- Definitional unfolding of `Condition1N`. -/
theorem Condition1N_def (φ : ℝ → ℝ) (B N : ℕ) : Condition1N φ B N ↔
    1 ≤ B ∧ (∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) ∧ (N = 0 → ∃ M : ℝ, ∀ x, |φ x| ≤ M) ∧
      (∀ k : ℕ, k + 1 < N → Differentiable ℝ (iteratedDeriv k φ)) ∧
      (0 < N → ∃ M : ℝ, ∀ x y : ℝ,
        |iteratedDeriv (N - 1) φ x - iteratedDeriv (N - 1) φ y| ≤ M * |x - y|) := Iff.rfl

/-- Logical equivalence characterization of `Condition1N`. -/
@[simp] theorem Condition1N_iff (φ : ℝ → ℝ) (B N : ℕ) : Condition1N φ B N ↔
    1 ≤ B ∧ (∀ x, ¬ (0 ≤ x ∧ x ≤ (B : ℝ)) → φ x = 0) ∧
      (N = 0 → ∃ M : ℝ, ∀ x, |φ x| ≤ M) ∧
      (∀ k : ℕ, k + 1 < N → Differentiable ℝ (iteratedDeriv k φ)) ∧
      (0 < N → ∃ M : ℝ, ∀ x y : ℝ,
        |iteratedDeriv (N - 1) φ x - iteratedDeriv (N - 1) φ y| ≤ M * |x - y|) := by
  simp [Condition1N_def]

/-- Vanishing of `iteratedDeriv k φ x` outside `[0, B]` when `φ` vanishes outside `[0, B]`. -/
theorem iteratedDeriv_eq_zero_of_notMem_Icc {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (k : ℕ) {x : ℝ}
    (hx : x < 0 ∨ (B : ℝ) < x) : iteratedDeriv k φ x = 0 := by
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hsupp x fun hm ↦ by rcases hx with h | h <;> linarith [hm.1, hm.2]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hloc : iteratedDeriv k φ =ᶠ[𝓝 x] 0 := by
      rcases hx with h | h
      · filter_upwards [isOpen_Iio.mem_nhds h] with z hz; exact ih (Or.inl hz)
      · filter_upwards [isOpen_Ioi.mem_nhds h] with z hz; exact ih (Or.inr hz)
    simp [hloc.deriv_eq]

/-- Uniform boundedness of a continuous function vanishing outside `[0, B]`. -/
theorem bounded_of_continuous_of_support {g : ℝ → ℝ} {B : ℕ} (hg : Continuous g)
    (hsupp : ∀ x, x < 0 ∨ (B : ℝ) < x → g x = 0) : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) (B : ℝ)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left M 0)
  · rw [hsupp x ((not_and_or.mp hx).imp lt_of_not_ge lt_of_not_ge), abs_zero]
    exact le_max_right M 0

/-- Continuity of `g` from a global Lipschitz-type bound `|g x - g y| ≤ L * |x - y|`. -/
theorem continuous_of_bound_sub_abs {g : ℝ → ℝ} {L : ℝ}
    (hL : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨max L 0, le_max_right L 0⟩) fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact (hL a b).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))).continuous

/-- Monotonicity of `Condition1N` in the regularity order `M ≤ N`. -/
theorem Condition1N.mono {φ : ℝ → ℝ} {B M N : ℕ} (h : Condition1N φ B N) (hMN : M ≤ N) :
    Condition1N φ B M := by
  obtain ⟨hB, hsupp, hN0, hdiff, hLip⟩ := h
  refine ⟨hB, hsupp, fun hM0 ↦ ?_, fun k hk ↦ hdiff k (lt_of_lt_of_le hk hMN), fun hMpos ↦ ?_⟩
  · subst hM0; rcases eq_or_ne N 0 with rfl | hNpos; · exact hN0 rfl
    have hcont : Continuous φ := by
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hNpos) with h1 | _
      · obtain ⟨L, hL⟩ := hLip (Nat.pos_of_ne_zero hNpos)
        exact continuous_of_bound_sub_abs (h1 ▸ hL)
      · exact (hdiff 0 (by omega)).continuous
    exact bounded_of_continuous_of_support hcont fun x hx ↦ by
      simpa [iteratedDeriv_zero] using iteratedDeriv_eq_zero_of_notMem_Icc hsupp 0 hx
  · have hNpos : 0 < N := lt_of_lt_of_le hMpos hMN
    rcases eq_or_lt_of_le hMN with rfl | hMlt; · exact hLip hNpos
    have hcont_M : Continuous (iteratedDeriv M φ) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hMlt) with _ | hMlt2
      · obtain ⟨L, hL⟩ := hLip hNpos
        exact continuous_of_bound_sub_abs (by rwa [show N - 1 = M by omega] at hL)
      · exact (hdiff M hMlt2).continuous
    obtain ⟨C, hC⟩ := bounded_of_continuous_of_support hcont_M fun x hx ↦
      iteratedDeriv_eq_zero_of_notMem_Icc hsupp M hx
    let K : ℝ≥0 := ⟨C, (abs_nonneg _).trans (hC 0)⟩
    have hlip_M : LipschitzWith K (iteratedDeriv (M - 1) φ) :=
      lipschitzWith_of_nnNorm_deriv_le (hdiff (M - 1) (by omega)) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, ← iteratedDeriv_succ,
          Nat.sub_add_cancel hMpos]; exact hC x
    exact ⟨K, fun x y ↦ by simpa only [Real.dist_eq] using hlip_M.dist_le_mul x y⟩

/-- Predicate asserting `c` is a Borel density on `(0, 1)ᵈ` for `C.measure`. -/
def IsCopulaDensity (d : ℕ) [NeZero d] (C : ProbabilityTheory.MultivariateCopula d)
    (c : (Fin d → ℝ) → ℝ) : Prop := Measurable c ∧ (∀ u, 0 ≤ c u) ∧
  C.measure = (volume.restrict (unitOpenCube d)).withDensity (fun u ↦ ENNReal.ofReal (c u))

/-- Definitional unfolding of `IsCopulaDensity`. -/
theorem IsCopulaDensity_def (d : ℕ) [NeZero d] (C : ProbabilityTheory.MultivariateCopula d)
    (c : (Fin d → ℝ) → ℝ) : IsCopulaDensity d C c ↔ Measurable c ∧ (∀ u, 0 ≤ c u) ∧
      C.measure =
        (volume.restrict (unitOpenCube d)).withDensity (fun u ↦ ENNReal.ofReal (c u)) :=
  Iff.rfl

/-- Logical equivalence characterization of `IsCopulaDensity`. -/
@[simp] theorem IsCopulaDensity_iff (d : ℕ) [NeZero d]
    (C : ProbabilityTheory.MultivariateCopula d) (c : (Fin d → ℝ) → ℝ) : IsCopulaDensity d C c ↔
      Measurable c ∧ (∀ u, 0 ≤ c u) ∧ C.measure =
        (volume.restrict (unitOpenCube d)).withDensity (fun u ↦ ENNReal.ofReal (c u)) := Iff.rfl

namespace IsCopulaDensity

/-- Measurability of a copula density `c`. -/
theorem measurable {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) : Measurable c := h.1

/-- Nonnegativity of a copula density `c`. -/
theorem nonneg {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) (u : Fin d → ℝ) : 0 ≤ c u := h.2.1 u

/-- Measure identity `C.measure = (volume.restrict (unitOpenCube d)).withDensity (ofReal ∘ c)`. -/
theorem measure_eq {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) :
    C.measure = (volume.restrict (unitOpenCube d)).withDensity (fun u ↦ ENNReal.ofReal (c u)) :=
  h.2.2

/-- Exact expectation formula `∫ u, g u ∂C.measure = ∫ u in unitOpenCube d, g u * c u`. -/
theorem integral_eq {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) (g : (Fin d → ℝ) → ℝ) :
    ∫ u, g u ∂C.measure = ∫ u in unitOpenCube d, g u * c u := by
  rw [h.measure_eq, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (h.nonneg u), mul_comm])

/-- Integrability of `g * c` on `unitOpenCube d` whenever `g` is `C.measure`-integrable. -/
theorem integrable_mul {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g C.measure) : IntegrableOn (fun u ↦ g u * c u) (unitOpenCube d) := by
  rw [h.measure_eq] at hg
  exact ((integrable_withDensity_iff_integrable_smul₀' h.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hg).congr (Eventually.of_forall
      fun u ↦ by dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (h.nonneg u), mul_comm])

/-- Integrability of a copula density `c` on `unitOpenCube d`. -/
theorem integrableOn {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (h : IsCopulaDensity d C c) : IntegrableOn c (unitOpenCube d) := by
  simpa using h.integrable_mul (integrable_const (1 : ℝ))

/-- Total mass identity `∫ u in unitOpenCube d, c u = 1`. -/
theorem setIntegral_unitOpenCube_eq_one {d : ℕ} [NeZero d]
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (h : IsCopulaDensity d C c) : ∫ u in unitOpenCube d, c u = 1 := by
  have h1 : (∫ _u : Fin d → ℝ, (1 : ℝ) ∂C.measure) = 1 := by simp
  simpa using (h.integral_eq (fun _ ↦ 1)).symm.trans h1

end IsCopulaDensity

/-- Membership in the Besov/Hölder space `B^{N + α}_{∞,∞}((0, 1)ᵈ)` with `0 < α ≤ 1`. -/
def InBesovInfInf (d N : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ContDiffOn ℝ N f (unitOpenCube d) ∧
    (∃ M : ℝ, ∀ u ∈ unitOpenCube d, |f u| ≤ M) ∧
    ∀ k ≤ N, ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ unitOpenCube d, ∀ v ∈ unitOpenCube d,
      ‖iteratedFDeriv ℝ k f u - iteratedFDeriv ℝ k f v‖ ≤ L * ‖u - v‖ ^ α

/-- Definitional unfolding of `InBesovInfInf`. -/
theorem InBesovInfInf_def (d N : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : InBesovInfInf d N α f ↔
    0 < α ∧ α ≤ 1 ∧ ContDiffOn ℝ N f (unitOpenCube d) ∧
      (∃ M : ℝ, ∀ u ∈ unitOpenCube d, |f u| ≤ M) ∧
      ∀ k ≤ N, ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ unitOpenCube d, ∀ v ∈ unitOpenCube d,
        ‖iteratedFDeriv ℝ k f u - iteratedFDeriv ℝ k f v‖ ≤ L * ‖u - v‖ ^ α := Iff.rfl

/-- Logical equivalence characterization of `InBesovInfInf`. -/
theorem InBesovInfInf_iff (d N : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : InBesovInfInf d N α f ↔
    0 < α ∧ α ≤ 1 ∧ ContDiffOn ℝ N f (unitOpenCube d) ∧
      (∃ M : ℝ, ∀ u ∈ unitOpenCube d, |f u| ≤ M) ∧
      ∀ k ≤ N, ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ unitOpenCube d, ∀ v ∈ unitOpenCube d,
        ‖iteratedFDeriv ℝ k f u - iteratedFDeriv ℝ k f v‖ ≤ L * ‖u - v‖ ^ α := Iff.rfl

namespace InBesovInfInf

/-- Positivity of the Hölder exponent `α`. -/
theorem alpha_pos {d N : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} (h : InBesovInfInf d N α f) : 0 < α :=
  h.1

/-- Upper bound `α ≤ 1` on the Hölder exponent. -/
theorem alpha_le_one {d N : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} (h : InBesovInfInf d N α f) :
    α ≤ 1 := h.2.1

/-- `C^N` regularity on `unitOpenCube d`. -/
theorem contDiffOn {d N : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} (h : InBesovInfInf d N α f) :
    ContDiffOn ℝ N f (unitOpenCube d) := h.2.2.1

/-- Uniform boundedness of `|f|` on `unitOpenCube d`. -/
theorem bounded {d N : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} (h : InBesovInfInf d N α f) :
    ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |f u| ≤ M := h.2.2.2.1

/-- `α`-Hölder continuity of `k`-th iterated Fréchet derivatives (`k ≤ N`) on `unitOpenCube d`. -/
theorem holder {d N : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} (h : InBesovInfInf d N α f)
    {k : ℕ} (hk : k ≤ N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ unitOpenCube d, ∀ v ∈ unitOpenCube d,
      ‖iteratedFDeriv ℝ k f u - iteratedFDeriv ℝ k f v‖ ≤ L * ‖u - v‖ ^ α := h.2.2.2.2 k hk

end InBesovInfInf

/-- Supremum norm `‖c‖_∞ = sup_{u ∈ (0, 1)ᵈ} |c(u)|` on the open unit cube. -/
def copulaSupNorm (d : ℕ) (c : (Fin d → ℝ) → ℝ) : ℝ := sSup ((fun u ↦ |c u|) '' unitOpenCube d)

/-- Definitional unfolding of `copulaSupNorm`. -/
theorem copulaSupNorm_def (d : ℕ) (c : (Fin d → ℝ) → ℝ) :
    copulaSupNorm d c = sSup ((fun u ↦ |c u|) '' unitOpenCube d) := (rfl)

/-- Pointwise formula for `copulaSupNorm`. -/
@[simp] theorem copulaSupNorm_apply (d : ℕ) (c : (Fin d → ℝ) → ℝ) :
    copulaSupNorm d c = sSup ((fun u ↦ |c u|) '' unitOpenCube d) := (rfl)

/-- Nonnegativity of `copulaSupNorm d c`. -/
theorem copulaSupNorm_nonneg (d : ℕ) (c : (Fin d → ℝ) → ℝ) : 0 ≤ copulaSupNorm d c := by
  rw [copulaSupNorm_apply]; exact Real.sSup_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _)

/-- Pointwise bound `|c u| ≤ copulaSupNorm d c` for `u ∈ unitOpenCube d`. -/
theorem le_copulaSupNorm {d : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) {u : Fin d → ℝ} (hu : u ∈ unitOpenCube d) :
    |c u| ≤ copulaSupNorm d c := by
  obtain ⟨M, hM⟩ := hbdd; rw [copulaSupNorm_apply]
  exact le_csSup ⟨M, by rintro _ ⟨v, hv, rfl⟩; exact hM v hv⟩ ⟨u, hu, rfl⟩

/-- Lower bound `1 ≤ copulaSupNorm d c` for any bounded copula density `c`. -/
theorem one_le_copulaSupNorm {d : ℕ} [NeZero d] {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (hc : IsCopulaDensity d C c)
    (hbdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) : 1 ≤ copulaSupNorm d c :=
  hc.setIntegral_unitOpenCube_eq_one ▸ (setIntegral_mono_on hc.integrableOn
    (integrableOn_const (hs := by rw [volume_unitOpenCube]; exact ENNReal.one_ne_top))
    (measurableSet_unitOpenCube d) fun u hu ↦
      (abs_of_nonneg (hc.nonneg u)).symm.trans_le (le_copulaSupNorm hbdd hu)).trans_eq
    (by simp [Measure.real, volume_unitOpenCube])

end Papers.arxiv_2303_05627
