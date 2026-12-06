module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16178.StabilityRegion

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# HEC Real Pseudospectrum Baseline and Second-Order Swing Power System Model

This module formalizes the two Section 5 additions introduced in `arXiv:2307.16178v5` by MirSaleh
Bahavarnia and Ahmad F. Taha, *"Quick Updates for the Perturbed Static Output Feedback Control
Problem in Linear Systems with Applications to Power Systems"*, under standard Lean axioms:

1. **Real `ε`-pseudospectrum and HEC baseline comparison** (`Section 5.1`, `root.tex:360-374`,
   Equations `(25)`–`(26)`):
   - `realPseudospectrum` (`Λ_ε^ℝ(M)`) and `realPseudospectralAbscissa` (`α_ε(M)`), with closed
     unit-ball spectral-abscissa attainment
     (`exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa`), monotonicity in `ε ≥ 0`
     (`realPseudospectralAbscissa_mono`), and continuity on `ℝ`
     (`continuous_realPseudospectralAbscissa`).
   - Exact characterizations of MDRP via Equation `(25)` (`realPseudospectralAbscissa_lt_zero_iff`,
     `realPseudospectralAbscissa_le_zero_iff`, `realPseudospectralAbscissa_eq_zero_iff`) and
     unit-sphere attainment Equation `(26)` (`realPseudospectralAbscissa_eq_zero_iff_unit_sphere`).
   - Strict upper-bound certificate `mdrp_lt_of_norm_le_one_spectralAbscissa_pos` matching
     `root.tex:449-450` and comparison with `auxMaxSpectralAbscissa`
     (`auxMaxSpectralAbscissa_le_realPseudospectralAbscissa`).
2. **Second-order swing dynamics power systems** (`Section 5.3.2`, `root.tex:521-653`):
   - Block-coordinate transformation `swingTransform`, unreduced dynamics `swingStateBar`,
     `swingInputBar`, `swingPerturbBar`, and reduced dynamics `swingStateMatrix`,
     `swingInputMatrix`, and `swingPerturbMatrix`.
   - Orthogonality preservation (`swingTransform_transpose_mul_self`), additive link-removal
     decomposition (`swingStateMatrix_add`), full column rank of `B` (`swingInputMatrix_rank`),
     Assumption 1 / Proposition 1 dimension bounds (`swing_dimensions_valid`,
     `swing_ieee14_dimensions`), exact structural residual cancellation
     `optUpdateCost_swingPerturbMatrix` / `swingPerturbMatrix_cancel` /
     `updatedClosedLoopMatrix_swing` explaining `‖B G* C + Δ‖_F = 0` (`root.tex:609`), and a
     concrete Hurwitz-stable `N = 2` joint non-vacuity witness (`swing_concrete_nonvacuity`).

## Main declarations

- `Papers.arxiv_2307_16178.realPseudospectrum`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa`,
  `Papers.arxiv_2307_16178.exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa_mono`,
  `Papers.arxiv_2307_16178.continuous_realPseudospectralAbscissa`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa_lt_zero_iff`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa_le_zero_iff`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa_eq_zero_iff`,
  `Papers.arxiv_2307_16178.realPseudospectralAbscissa_eq_zero_iff_unit_sphere`,
  `Papers.arxiv_2307_16178.mdrp_lt_of_norm_le_one_spectralAbscissa_pos`,
  `Papers.arxiv_2307_16178.auxMaxSpectralAbscissa_le_realPseudospectralAbscissa`.
- `Papers.arxiv_2307_16178.swingStateBar`, `Papers.arxiv_2307_16178.swingInputBar`,
  `Papers.arxiv_2307_16178.swingPerturbBar`, `Papers.arxiv_2307_16178.swingTransform`,
  `Papers.arxiv_2307_16178.swingStateMatrix`, `Papers.arxiv_2307_16178.swingInputMatrix`,
  `Papers.arxiv_2307_16178.swingPerturbMatrix`,
  `Papers.arxiv_2307_16178.swingTransform_transpose_mul_self`,
  `Papers.arxiv_2307_16178.swingStateMatrix_add`, `Papers.arxiv_2307_16178.swingInputMatrix_rank`,
  `Papers.arxiv_2307_16178.swing_dimensions_valid`,
  `Papers.arxiv_2307_16178.swing_ieee14_dimensions`,
  `Papers.arxiv_2307_16178.optUpdateCost_swingPerturbMatrix`,
  `Papers.arxiv_2307_16178.swingPerturbMatrix_cancel`,
  `Papers.arxiv_2307_16178.updatedClosedLoopMatrix_swing`,
  `Papers.arxiv_2307_16178.swing_concrete_nonvacuity`.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 5.1 (`root.tex:360-374`, Equations `(25)`–`(26)`),
  Section 5.2 (`root.tex:449-450`), and Section 5.3.2 (`root.tex:521-653`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open Filter Metric Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Real Pseudospectrum and HEC Baseline Comparison -/

section HECPseudospectrum

/-- Real `ε`-pseudospectrum `Λ_ε^ℝ(M) := { z ∈ ℂ | ∃ E, ‖E‖_F ≤ 1 ∧ z ∈ Λ(M + ε E) }`. -/
@[expose, nolint defsWithUnderscore]
def realPseudospectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Set ℂ :=
  { z : ℂ | ∃ E : Matrix (Fin n) (Fin n) ℝ, ‖E‖ ≤ 1 ∧ z ∈ spectrum ℂ (M + ε • E).toComplex }

/-- Definitional expansion of `realPseudospectrum`. -/
theorem realPseudospectrum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    realPseudospectrum M ε =
      { z : ℂ | ∃ E : Matrix (Fin n) (Fin n) ℝ, ‖E‖ ≤ 1 ∧ z ∈ spectrum ℂ (M + ε • E).toComplex } :=
  rfl

/-- At `ε = 0`, `realPseudospectrum M 0` coincides with the spectrum of `M`. -/
@[simp]
theorem realPseudospectrum_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    realPseudospectrum M 0 = spectrum ℂ M.toComplex := by
  ext z
  simp only [realPseudospectrum_def, zero_smul, add_zero]
  exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ⟨0, by simp, hz⟩⟩

/-- Real `ε`-pseudospectral abscissa `α_ε(M) := sup { Re(z) | z ∈ Λ_ε^ℝ(M) }`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def realPseudospectralAbscissa {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : ℝ :=
  sSup (Complex.re '' realPseudospectrum M ε)

/-- Definitional expansion of `realPseudospectralAbscissa`. -/
theorem realPseudospectralAbscissa_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    realPseudospectralAbscissa M ε = sSup (Complex.re '' realPseudospectrum M ε) :=
  rfl

private lemma continuous_spectralAbscissa_pert {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Continuous (fun E : Matrix (Fin n) (Fin n) ℝ ↦ (M + ε • E).spectralAbscissa) :=
  continuous_spectralAbscissa.comp (continuous_const.add (continuous_id.const_smul ε))

/-- In positive dimension `n > 0`, `realPseudospectralAbscissa M ε` is attained at some real
matrix `E` in the Frobenius closed unit ball `‖E‖ ≤ 1` and bounds `(M + ε • E').spectralAbscissa`
for all `‖E'‖ ≤ 1`. -/
theorem exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, ‖E‖ ≤ 1 ∧
      (M + ε • E).spectralAbscissa = realPseudospectralAbscissa M ε ∧
      ∀ E' : Matrix (Fin n) (Fin n) ℝ, ‖E'‖ ≤ 1 →
        (M + ε • E').spectralAbscissa ≤ realPseudospectralAbscissa M ε := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := Metric.closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1).exists_isMaxOn
      hK_ne (continuous_spectralAbscissa_pert M ε).continuousOn
  have hE₀_norm : ‖E₀‖ ≤ 1 := by simpa [K, dist_zero_right] using hE₀_mem
  obtain ⟨z₀, hz₀, hz₀_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (M + ε • E₀)
  have hmem : (M + ε • E₀).spectralAbscissa ∈ Complex.re '' realPseudospectrum M ε :=
    ⟨z₀, ⟨E₀, hE₀_norm, hz₀⟩, hz₀_re⟩
  have hne : (Complex.re '' realPseudospectrum M ε).Nonempty := ⟨_, hmem⟩
  have hub : ∀ r ∈ Complex.re '' realPseudospectrum M ε, r ≤ (M + ε • E₀).spectralAbscissa := by
    rintro r ⟨z, ⟨E, hE, hz⟩, rfl⟩
    have hE_mem : E ∈ K := by simpa [K, dist_zero_right] using hE
    exact (Matrix.re_le_spectralAbscissa hz).trans (hE₀_max hE_mem)
  have hsup : realPseudospectralAbscissa M ε = (M + ε • E₀).spectralAbscissa := by
    rw [realPseudospectralAbscissa_def]
    exact le_antisymm (csSup_le hne hub) (le_csSup ⟨_, hub⟩ hmem)
  refine ⟨E₀, hE₀_norm, hsup.symm, fun E' hE' ↦ ?_⟩
  rw [hsup]
  exact hE₀_max (by simpa [K, dist_zero_right] using hE')

/-- At `ε = 0` in positive dimension `n > 0`, `realPseudospectralAbscissa M 0 = M.spectralAbscissa`.
-/
@[simp]
theorem realPseudospectralAbscissa_zero {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    realPseudospectralAbscissa M 0 = M.spectralAbscissa := by
  obtain ⟨_, _, hEq, _⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M 0
  simpa using hEq.symm

/-- Inclusion monotonicity of `realPseudospectrum`: for `0 ≤ ε₁ ≤ ε₂`,
`realPseudospectrum M ε₁ ⊆ realPseudospectrum M ε₂`. -/
theorem realPseudospectrum_mono {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    realPseudospectrum M ε₁ ⊆ realPseudospectrum M ε₂ := by
  rintro z ⟨E, hE, hz⟩
  by_cases hε₂ : ε₂ = 0
  · have hε₁0 : ε₁ = 0 := le_antisymm (h₁₂.trans hε₂.le) hε₁
    exact ⟨E, hE, by simpa [hε₁0, hε₂] using hz⟩
  · have hpos : 0 < ε₂ := lt_of_le_of_ne (hε₁.trans h₁₂) (Ne.symm hε₂)
    refine ⟨(ε₁ / ε₂) • E, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε₁ hpos.le)]
      exact (mul_le_mul_of_nonneg_left hE (div_nonneg hε₁ hpos.le)).trans
        (by rw [mul_one]; exact (div_le_one hpos).mpr h₁₂)
    · rwa [smul_smul, mul_div_cancel₀ _ hε₂]

/-- Monotonicity of `realPseudospectralAbscissa`: for `0 < n` and `0 ≤ ε₁ ≤ ε₂`,
`realPseudospectralAbscissa M ε₁ ≤ realPseudospectralAbscissa M ε₂`. -/
theorem realPseudospectralAbscissa_mono {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    realPseudospectralAbscissa M ε₁ ≤ realPseudospectralAbscissa M ε₂ := by
  obtain ⟨E₁, hE₁, hEq₁, _⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M ε₁
  obtain ⟨_, _, _, hle₂⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M ε₂
  by_cases hε₂ : ε₂ = 0
  · have hε₁0 : ε₁ = 0 := le_antisymm (h₁₂.trans hε₂.le) hε₁
    simp [hε₁0, hε₂]
  · have hpos : 0 < ε₂ := lt_of_le_of_ne (hε₁.trans h₁₂) (Ne.symm hε₂)
    have hE₂ : ‖(ε₁ / ε₂) • E₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε₁ hpos.le)]
      exact (mul_le_mul_of_nonneg_left hE₁ (div_nonneg hε₁ hpos.le)).trans
        (by rw [mul_one]; exact (div_le_one hpos).mpr h₁₂)
    have hsmul : ε₂ • ((ε₁ / ε₂) • E₁) = ε₁ • E₁ := by
      rw [smul_smul, mul_div_cancel₀ _ hε₂]
    calc realPseudospectralAbscissa M ε₁
        = (M + ε₁ • E₁).spectralAbscissa := hEq₁.symm
      _ = (M + ε₂ • ((ε₁ / ε₂) • E₁)).spectralAbscissa := by rw [hsmul]
      _ ≤ realPseudospectralAbscissa M ε₂ := hle₂ _ hE₂

/-- Continuity of `ε ↦ realPseudospectralAbscissa M ε` in positive dimension `n > 0`. -/
theorem continuous_realPseudospectralAbscissa {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (realPseudospectralAbscissa M) := by
  rw [Metric.continuous_iff]
  intro ε₀ η hη
  let K₁ : Set ℝ := Set.Icc (ε₀ - 1) (ε₀ + 1)
  let K₂ : Set (Matrix (Fin n) (Fin n) ℝ) := Metric.closedBall 0 1
  have huc : UniformContinuousOn
      (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ (M + p.1 • p.2).spectralAbscissa)
      (K₁ ×ˢ K₂) :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1))
      |>.uniformContinuousOn_of_continuous
      (continuous_spectralAbscissa.comp (continuous_const.add
        (continuous_fst.smul continuous_snd))).continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun ε hε ↦ ?_⟩
  have hε_abs : |ε - ε₀| < min δ 1 := by simpa [Real.dist_eq] using hε
  have hε_K₁ : ε ∈ K₁ := ⟨by linarith [(abs_lt.mp hε_abs).1, min_le_right δ 1],
    by linarith [(abs_lt.mp hε_abs).2, min_le_right δ 1]⟩
  have hε₀_K₁ : ε₀ ∈ K₁ := ⟨by linarith, by linarith⟩
  obtain ⟨E, hE, hE_eq, hE_le⟩ :=
    exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M ε
  obtain ⟨E₀, hE₀, hE₀_eq, hE₀_le⟩ :=
    exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M ε₀
  have hE_K₂ : E ∈ K₂ := by simpa [K₂, dist_zero_right] using hE
  have hE₀_K₂ : E₀ ∈ K₂ := by simpa [K₂, dist_zero_right] using hE₀
  have hdiff₁ : dist (M + ε • E).spectralAbscissa (M + ε₀ • E).spectralAbscissa < η := by
    refine hdist (ε, E) ⟨hε_K₁, hE_K₂⟩ (ε₀, E) ⟨hε₀_K₁, hE_K₂⟩ ?_
    rw [Prod.dist_eq, dist_self]
    exact max_lt (lt_of_lt_of_le hε (min_le_left δ 1)) hδ
  have hdiff₂ : dist (M + ε₀ • E₀).spectralAbscissa (M + ε • E₀).spectralAbscissa < η := by
    refine hdist (ε₀, E₀) ⟨hε₀_K₁, hE₀_K₂⟩ (ε, E₀) ⟨hε_K₁, hE₀_K₂⟩ ?_
    rw [Prod.dist_eq, dist_self, dist_comm]
    exact max_lt (lt_of_lt_of_le hε (min_le_left δ 1)) hδ
  have hu : realPseudospectralAbscissa M ε - realPseudospectralAbscissa M ε₀ < η := by
    have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hdiff₁)).2
    have h2 := hE₀_le E hE
    linarith
  have hl : realPseudospectralAbscissa M ε₀ - realPseudospectralAbscissa M ε < η := by
    have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hdiff₂)).2
    have h2 := hE_le E₀ hE₀
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, hu⟩

/-- Strict pseudospectral stability criterion: for a Hurwitz-stable matrix `M` in positive
dimension `n > 0` and `0 < β`, `realPseudospectralAbscissa M β < 0 ↔ β < mdrp M`. -/
theorem realPseudospectralAbscissa_lt_zero_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    realPseudospectralAbscissa M β < 0 ↔ β < mdrp M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro hlt
    by_contra hnot
    have hle : mdrp M ≤ β := not_lt.mp hnot
    obtain ⟨X₀, hX₀_spec, hX₀_norm⟩ := exists_frobenius_norm_eq_mdrp hn M
    let E : Matrix (Fin n) (Fin n) ℝ := β⁻¹ • X₀
    have hE_norm : ‖E‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ), hX₀_norm]
      exact (inv_mul_le_one₀ hβ).mpr hle
    have hsmul : β • E = X₀ := by rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    obtain ⟨_, _, _, hball⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    have h0 : 0 ≤ realPseudospectralAbscissa M β := by
      calc (0 : ℝ) = (M + X₀).spectralAbscissa := hX₀_spec.symm
        _ = (M + β • E).spectralAbscissa := by rw [hsmul]
        _ ≤ realPseudospectralAbscissa M β := hball E hE_norm
    linarith
  · intro hβ_lt
    obtain ⟨E₀, hE₀_norm, hE₀_eq, _⟩ :=
      exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    have hX_norm : ‖β • E₀‖ < mdrp M := by
      calc ‖β • E₀‖ = β * ‖E₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left hE₀_norm hβ.le
        _ = β := mul_one β
        _ < mdrp M := hβ_lt
    have hstab : (M + β • E₀).IsHurwitzStable :=
      isHurwitzStable_of_frobenius_norm_lt_mdrp hn hM hX_norm
    rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, hE₀_eq] at hstab
    exact hstab

/-- Nonpositive pseudospectral criterion: for a Hurwitz-stable matrix `M` in positive dimension
`n > 0` and `0 < β`, `realPseudospectralAbscissa M β ≤ 0 ↔ β ≤ mdrp M`. -/
theorem realPseudospectralAbscissa_le_zero_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    realPseudospectralAbscissa M β ≤ 0 ↔ β ≤ mdrp M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro hle
    by_contra hnot
    have hlt : mdrp M < β := not_le.mp hnot
    obtain ⟨X₀, hX₀_spec, hX₀_norm⟩ := exists_frobenius_norm_eq_mdrp hn M
    let δ : ℝ := (β - mdrp M) / (2 * Real.sqrt n)
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let X : Matrix (Fin n) (Fin n) ℝ := X₀ + δ • 1
    have hX_norm : ‖X‖ < β := by
      have htri : ‖X‖ ≤ ‖X₀‖ + ‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_add_le _ _
      have h1 : ‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = (β - mdrp M) / 2 := by
        rw [Matrix.frobenius_norm_smul_one, Fintype.card_fin, Real.norm_eq_abs, abs_of_pos hδ_pos]
        dsimp [δ]
        field_simp [hsqn_pos.ne']
      linarith [hX₀_norm]
    let E : Matrix (Fin n) (Fin n) ℝ := β⁻¹ • X
    have hE_norm : ‖E‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
      exact (inv_mul_le_one₀ hβ).mpr hX_norm.le
    have hspec : (M + β • E).spectralAbscissa = δ := by
      rw [show β • E = X by rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul],
        show M + X = (M + X₀) + δ • 1 by dsimp [X]; abel]
      simpa [hX₀_spec] using Matrix.spectralAbscissa_add_ofReal_smul_one (M + X₀) δ
    obtain ⟨_, _, _, hball⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    linarith [hball E hE_norm]
  · intro hle
    obtain ⟨E₀, hE₀_norm, hE₀_eq, _⟩ :=
      exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    by_contra hnot
    have hpos : 0 < realPseudospectralAbscissa M β := not_le.mp hnot
    have hE₀_pos : 0 < (M + β • E₀).spectralAbscissa := hE₀_eq.symm ▸ hpos
    let f : ℝ → ℝ := fun t ↦ (M + t • (β • E₀)).spectralAbscissa
    have hf : Continuous f :=
      continuous_spectralAbscissa.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hf0 : f 0 < 0 := by
      simpa [f] using (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero M).mp hM
    have hf1 : 0 < f 1 := by simpa [f] using hE₀_pos
    obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn ⟨hf0, hf1⟩
    have ht_norm : ‖t • (β • E₀)‖ < mdrp M := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos hβ]
      calc t * (β * ‖E₀‖) ≤ t * (β * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₀_norm hβ.le) ht.1.le
        _ < 1 * β := by rw [mul_one]; exact mul_lt_mul_of_pos_right ht.2 hβ
        _ ≤ mdrp M := by linarith
    have hmdrp := mdrp_le_of_spectralAbscissa_eq_zero hft
    linarith

/-- HEC equation `(25)` (`α_β(M) = 0 ↔ β = mdrp M`) for Hurwitz-stable `M` in positive
dimension `n > 0` and `0 < β`. -/
theorem realPseudospectralAbscissa_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    realPseudospectralAbscissa M β = 0 ↔ β = mdrp M := by
  have h1 := realPseudospectralAbscissa_le_zero_iff hn hM hβ
  have h2 := realPseudospectralAbscissa_lt_zero_iff hn hM hβ
  constructor
  · intro h0; exact le_antisymm (h1.mp h0.le) (not_lt.mp fun hlt ↦ (h2.mpr hlt).ne h0)
  · intro h0; exact le_antisymm (h1.mpr h0.le) (not_lt.mp fun hlt ↦ (h2.mp hlt).ne h0)

/-- Equivalence between HEC equation `(25)` (`α_β(M) = 0`) and unit-sphere attainment Equation
`(26)` (`∃ E, ‖E‖ = 1 ∧ α(M + β E) = 0 ∧ ∀ E', ‖E'‖ ≤ 1 → α(M + β E') ≤ 0`). -/
theorem realPseudospectralAbscissa_eq_zero_iff_unit_sphere {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) {β : ℝ} (hβ : 0 < β) :
    realPseudospectralAbscissa M β = 0 ↔
      ∃ E : Matrix (Fin n) (Fin n) ℝ, ‖E‖ = 1 ∧
        (M + β • E).spectralAbscissa = 0 ∧
        ∀ E' : Matrix (Fin n) (Fin n) ℝ, ‖E'‖ ≤ 1 → (M + β • E').spectralAbscissa ≤ 0 := by
  constructor
  · intro h0
    have hβ_eq : β = mdrp M := (realPseudospectralAbscissa_eq_zero_iff hn hM hβ).mp h0
    obtain ⟨E, hE_le, hE_eq, hball⟩ :=
      exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    have hE_spec : (M + β • E).spectralAbscissa = 0 := hE_eq.trans h0
    have hmdrp := mdrp_le_of_spectralAbscissa_eq_zero hE_spec
    have hnorm_ge : β ≤ β * ‖E‖ := by
      have h1 : ‖β • E‖ = β * ‖E‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      linarith
    have hE_ge : 1 ≤ ‖E‖ := by nlinarith
    exact ⟨E, le_antisymm hE_le hE_ge, hE_spec, fun E' hE' ↦ (hball E' hE').trans_eq h0⟩
  · rintro ⟨E, hE, hspec, hball⟩
    obtain ⟨E₀, hE₀_le, hE₀_eq, _⟩ :=
      exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    have hle0 : realPseudospectralAbscissa M β ≤ 0 := hE₀_eq ▸ hball E₀ hE₀_le
    obtain ⟨_, _, _, hle_sup⟩ :=
      exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
    have hge0 : 0 ≤ realPseudospectralAbscissa M β := hspec ▸ hle_sup E hE.le
    exact le_antisymm hle0 hge0

/-- HEC upper-bound certificate (`root.tex:449-450`): if a perturbation `E` with `‖E‖ ≤ 1` achieves
strictly positive spectral abscissa `0 < (M + β_hec • E).spectralAbscissa`, then `mdrp M < β_hec`.
-/
theorem mdrp_lt_of_norm_le_one_spectralAbscissa_pos {n : ℕ} (hn : 0 < n)
    {M E : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) {β_hec : ℝ} (hβ : 0 < β_hec)
    (hE : ‖E‖ ≤ 1) (hpos : 0 < (M + β_hec • E).spectralAbscissa) :
    mdrp M < β_hec := by
  obtain ⟨_, _, _, hball⟩ :=
    exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β_hec
  have hps : 0 < realPseudospectralAbscissa M β_hec := lt_of_lt_of_le hpos (hball E hE)
  rw [← not_le, realPseudospectralAbscissa_le_zero_iff hn hM hβ, not_le] at hps
  exact hps

/-- Comparison between the heuristic unit-sphere supremum `auxMaxSpectralAbscissa` (Equation `(23)`)
and `realPseudospectralAbscissa`: `auxMaxSpectralAbscissa M β ≤ realPseudospectralAbscissa M β` for
`0 < n`. -/
theorem auxMaxSpectralAbscissa_le_realPseudospectralAbscissa {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    auxMaxSpectralAbscissa M β ≤ realPseudospectralAbscissa M β := by
  obtain ⟨v, hv, hv_eq⟩ := exists_unit_vec_eq_auxMaxSpectralAbscissa hn M β
  let E : Matrix (Fin n) (Fin n) ℝ := (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).symm v
  have hE_norm : ‖E‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg E) zero_le_one).mp ?_
    have hvec : E.vec = v := by
      rw [← Matrix.coe_vecLinearEquiv]
      exact (Matrix.vecLinearEquiv ℝ (Fin n) (Fin n)).apply_symm_apply v
    rw [frobenius_norm_sq_eq_vec_dotProduct, hvec, one_pow]
    have hsq := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  obtain ⟨_, _, _, hball⟩ := exists_ball_spectralAbscissa_eq_realPseudospectralAbscissa hn M β
  exact hv_eq ▸ hball E hE_norm.le

end HECPseudospectrum

/-! ### 2. Second-Order Swing Dynamics Power System Model -/

section SecondOrderSwingDynamics

/-- Unreduced second-order swing state matrix `bar A(L) = [[0, I_N], [-M⁻¹ L, -M⁻¹ D]]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingStateBar {N : ℕ} (M D L : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 1 (-(M⁻¹ * L)) (-(M⁻¹ * D)))

/-- Definitional expansion of `swingStateBar`. -/
theorem swingStateBar_def {N : ℕ} (M D L : Matrix (Fin N) (Fin N) ℝ) :
    swingStateBar M D L = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 1 (-(M⁻¹ * L)) (-(M⁻¹ * D))) :=
  rfl

/-- Unreduced second-order swing input matrix `bar B = [0; M⁻¹]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingInputBar {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + N)) (Fin N) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N))
    (Matrix.of (Sum.elim (fun _ _ ↦ (0 : ℝ)) fun i j ↦ M⁻¹ i j))

/-- Definitional expansion of `swingInputBar`. -/
theorem swingInputBar_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    swingInputBar M = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N))
      (Matrix.of (Sum.elim (fun _ _ ↦ (0 : ℝ)) fun i j ↦ M⁻¹ i j)) :=
  rfl

/-- Unreduced second-order swing link-removal perturbation
`[[0, 0], [-M⁻¹ δL, 0]]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingPerturbBar {N : ℕ} (M δL : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + N)) (Fin (N + N)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 (-(M⁻¹ * δL)) 0)

/-- Definitional expansion of `swingPerturbBar`. -/
theorem swingPerturbBar_def {N : ℕ} (M δL : Matrix (Fin N) (Fin N) ℝ) :
    swingPerturbBar M δL = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℝ) 0 (-(M⁻¹ * δL)) 0) :=
  rfl

/-- Block-orthogonal coordinate reduction matrix `T = [[U, 0], [0, I_N]]` mapping `2N - 1` reduced
swing states to `2N` unreduced generator angles and frequencies. -/
@[expose, nolint defsWithUnderscore]
def swingTransform {N : ℕ} (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    Matrix (Fin (N + N)) (Fin ((N - 1) + N)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks U (0 : Matrix (Fin N) (Fin N) ℝ) 0 1)

/-- Definitional expansion of `swingTransform`. -/
theorem swingTransform_def {N : ℕ} (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingTransform U = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks U (0 : Matrix (Fin N) (Fin N) ℝ) 0 1) :=
  rfl

/-- Reduced second-order swing state matrix `A(L) = Tᵀ * bar A(L) * T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingStateMatrix {N : ℕ} (M D L : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    Matrix (Fin ((N - 1) + N)) (Fin ((N - 1) + N)) ℝ :=
  (swingTransform U)ᵀ * swingStateBar M D L * swingTransform U

/-- Definitional expansion of `swingStateMatrix`. -/
theorem swingStateMatrix_def {N : ℕ} (M D L : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingStateMatrix M D L U = (swingTransform U)ᵀ * swingStateBar M D L * swingTransform U :=
  rfl

/-- Reduced second-order swing input matrix `B = Tᵀ * bar B`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingInputMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) : Matrix (Fin ((N - 1) + N)) (Fin N) ℝ :=
  (swingTransform U)ᵀ * swingInputBar M

/-- Definitional expansion of `swingInputMatrix`. -/
theorem swingInputMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingInputMatrix M U = (swingTransform U)ᵀ * swingInputBar M :=
  rfl

/-- Reduced second-order swing link-removal perturbation `Δ = Tᵀ * bar Δ * T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swingPerturbMatrix {N : ℕ} (M δL : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    Matrix (Fin ((N - 1) + N)) (Fin ((N - 1) + N)) ℝ :=
  (swingTransform U)ᵀ * swingPerturbBar M δL * swingTransform U

/-- Definitional expansion of `swingPerturbMatrix`. -/
theorem swingPerturbMatrix_def {N : ℕ} (M δL : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingPerturbMatrix M δL U = (swingTransform U)ᵀ * swingPerturbBar M δL * swingTransform U :=
  rfl

private lemma reindex_mul' {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e₂ _ _ fun j ↦ by simp).symm

private lemma reindex_transpose' {α β α' β' : Type*}
    (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β ℝ) :
    (Matrix.reindex e₁ e₂ A)ᵀ = Matrix.reindex e₂ e₁ Aᵀ := by
  ext i j; simp [Matrix.reindex_apply]

private lemma rank_reindex' {α β α' β' : Type*} [Finite α] [Fintype β] [Finite α']
    [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β ℝ) :
    (Matrix.reindex e₁ e₂ A).rank = A.rank := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite α'
  refine le_antisymm (A.rank_submatrix_le e₁.symm e₂.symm) ?_
  have hA : A = (Matrix.reindex e₁ e₂ A).submatrix e₁ e₂ := by ext i j; simp [Matrix.reindex_apply]
  conv_lhs => rw [hA]
  exact (Matrix.reindex e₁ e₂ A).rank_submatrix_le e₁ e₂

/-- If `Uᵀ * U = 1`, then the coordinate-reduction matrix `T = swingTransform U` has orthonormal
columns: `Tᵀ * T = 1`. -/
theorem swingTransform_transpose_mul_self {N : ℕ} {U : Matrix (Fin N) (Fin (N - 1)) ℝ}
    (hU : Uᵀ * U = 1) :
    (swingTransform U)ᵀ * swingTransform U = 1 := by
  rw [swingTransform_def, reindex_transpose', Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, reindex_mul', Matrix.fromBlocks_multiply]
  simp [hU, Matrix.fromBlocks_one]

/-- Link-removal perturbation identity: `A(L + δL) = A(L) + Δ`. -/
theorem swingStateMatrix_add {N : ℕ} (M D L δL : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingStateMatrix M D (L + δL) U = swingStateMatrix M D L U + swingPerturbMatrix M δL U := by
  have hbar : swingStateBar M D (L + δL) = swingStateBar M D L + swingPerturbBar M δL := by
    rw [swingStateBar_def, swingStateBar_def, swingPerturbBar_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
      simp [Matrix.mul_add, add_comm]
  rw [swingStateMatrix_def, hbar, Matrix.mul_add, Matrix.add_mul,
    swingStateMatrix_def, swingPerturbMatrix_def]

/-- Simplified block form of the reduced swing input matrix `B = [0; M⁻¹]`. -/
theorem swingInputMatrix_eq_fromRows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingInputMatrix M U = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N))
      (Matrix.of (Sum.elim (fun _ _ ↦ (0 : ℝ)) fun i j ↦ M⁻¹ i j)) := by
  rw [swingInputMatrix_def, swingTransform_def, swingInputBar_def, reindex_transpose',
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one, reindex_mul']
  congr 1
  ext (a | a) j <;> simp [Matrix.mul_apply, Sum.elim, Matrix.one_apply]

/-- Simplified block form of the reduced swing perturbation `Δ = [[0, 0], [-M⁻¹ δL U, 0]]`. -/
theorem swingPerturbMatrix_eq_fromBlocks {N : ℕ} (M δL : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingPerturbMatrix M δL U = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) 0 (-(M⁻¹ * δL * U)) 0) := by
  rw [swingPerturbMatrix_def, swingTransform_def, swingPerturbBar_def, reindex_transpose',
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one, reindex_mul',
    Matrix.fromBlocks_multiply, reindex_mul', Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Simplified block form of the reduced swing state matrix `A(L) = [[0, Uᵀ], [-M⁻¹ L U, -M⁻¹ D]]`.
-/
theorem swingStateMatrix_eq_fromBlocks {N : ℕ} (M D L : Matrix (Fin N) (Fin N) ℝ)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    swingStateMatrix M D L U = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) Uᵀ
        (-(M⁻¹ * L * U)) (-(M⁻¹ * D))) := by
  rw [swingStateMatrix_def, swingTransform_def, swingStateBar_def, reindex_transpose',
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one, reindex_mul',
    Matrix.fromBlocks_multiply, reindex_mul', Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Under invertible inertia `IsUnit M.det`, the reduced swing input matrix
`B = swingInputMatrix M U` has full column rank `N` (Assumption 1). -/
theorem swingInputMatrix_rank {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M.det)
    (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    (swingInputMatrix M U).rank = N := by
  let B₀ : Matrix (Fin (N - 1) ⊕ Fin N) (Fin N) ℝ :=
    Matrix.of (Sum.elim (fun _ _ ↦ (0 : ℝ)) fun i j ↦ M⁻¹ i j)
  rw [swingInputMatrix_eq_fromRows, rank_reindex']
  refine le_antisymm (by simpa using B₀.rank_le_card_width) ?_
  let S : Matrix (Fin N) (Fin (N - 1) ⊕ Fin N) ℝ :=
    Matrix.of fun i x ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (fun k ↦ M i k) x
  have hmul : S * B₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [S, B₀, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv M hM]
  calc N = (1 : Matrix (Fin N) (Fin N) ℝ).rank := by simp
    _ = (S * B₀).rank := by rw [hmul]
    _ ≤ B₀.rank := Matrix.rank_mul_le_right S B₀

/-- Dimension preconditions (`0 < m`, `0 < p`, `p * m < n * n`) for second-order swing dynamics
with `N ≥ 2` generators, `n = 2 * N - 1`, `m = N`, `p = N`. -/
theorem swing_dimensions_valid (N : ℕ) (hN : 2 ≤ N) :
    let n : ℕ := (N - 1) + N
    let m : ℕ := N
    let p : ℕ := N
    0 < m ∧ 0 < p ∧ p * m < n * n := by
  intro n m p
  have hm : 0 < m := by omega
  have hp : 0 < p := by omega
  have hmn : N < (N - 1) + N := by omega
  exact ⟨hm, hp, Nat.mul_lt_mul'' hmn hmn⟩

/-- IEEE 14-bus second-order swing dynamics dimensions (`N = 5`, `n = 9`, `m = 5`, `p = 5`) and
full row rank of `C = ieeeOutputMatrix 9 5`. -/
theorem swing_ieee14_dimensions :
    0 < (5 : ℕ) ∧ 0 < (5 : ℕ) ∧ 5 * 5 < 9 * 9 ∧ (ieeeOutputMatrix 9 5).rank = 5 := by
  have h := swing_dimensions_valid 5 (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2, ieeeOutputMatrix_rank (by norm_num)⟩

/-- Exact link-removal cost vanishing (`root.tex:609`): for any inertia matrix `M : Matrix (Fin N)
(Fin N) ℝ`, `optUpdateCost (swingInputMatrix M U) (ieeeOutputMatrix ((N - 1) + N) N)
(swingPerturbMatrix M δL U) = 0`. -/
theorem optUpdateCost_swingPerturbMatrix {N : ℕ}
    (M δL : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    optUpdateCost (swingInputMatrix M U) (ieeeOutputMatrix ((N - 1) + N) N)
      (swingPerturbMatrix M δL U) = 0 := by
  let B := swingInputMatrix M U
  let C := ieeeOutputMatrix ((N - 1) + N) N
  let Δ := swingPerturbMatrix M δL U
  let G : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ if h : (j : ℕ) < N - 1 then (δL * U) i ⟨j, h⟩ else 0
  have hBGC : B * G * C + Δ = 0 := by
    let B₀ : Matrix (Fin (N - 1) ⊕ Fin N) (Fin N) ℝ :=
      Matrix.of (Sum.elim (fun _ _ ↦ (0 : ℝ)) fun i j ↦ M⁻¹ i j)
    let C₀ : Matrix (Fin N) (Fin (N - 1) ⊕ Fin N) ℝ :=
      Matrix.of fun k b' ↦ match b' with
        | Sum.inl j => if (k : ℕ) = (j : ℕ) then 1 else 0
        | Sum.inr j => if (k : ℕ) = (N - 1) + (j : ℕ) then 1 else 0
    let Δ₀ : Matrix (Fin (N - 1) ⊕ Fin N) (Fin (N - 1) ⊕ Fin N) ℝ :=
      Matrix.fromBlocks (0 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) 0 (-(M⁻¹ * δL * U)) 0
    have hB_eq : B = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N)) B₀ :=
      swingInputMatrix_eq_fromRows M U
    have hC_eq : C = Matrix.reindex (Equiv.refl (Fin N)) finSumFinEquiv C₀ := by
      ext i j
      rcases finSumFinEquiv.surjective j with ⟨j', rfl⟩
      simp only [C, C₀, Matrix.reindex_apply, Equiv.refl_symm, ieeeOutputMatrix_apply]
      cases j' with
      | inl j0 => simp [finSumFinEquiv_apply_left]; rfl
      | inr j0 => simp [finSumFinEquiv_apply_right]; rfl
    have hG_eq : G = Matrix.reindex (Equiv.refl (Fin N)) (Equiv.refl (Fin N)) G := by
      ext i j; simp [Matrix.reindex_apply]
    have hΔ_eq : Δ = Matrix.reindex finSumFinEquiv finSumFinEquiv Δ₀ :=
      swingPerturbMatrix_eq_fromBlocks M δL U
    have hsum : B₀ * G * C₀ + Δ₀ = 0 := by
      ext (a | a) (b | b)
      · simp [B₀, C₀, Δ₀, Matrix.mul_apply]
      · simp [B₀, C₀, Δ₀, Matrix.mul_apply]
      · have hidx : (b : ℕ) < N := Nat.lt_of_lt_of_le b.2 (Nat.sub_le N 1)
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, B₀, C₀, Δ₀,
          Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inr]
        have hcol : ∀ k : Fin N, (∑ x : Fin N, M⁻¹ a x * G x k) *
            (if (k : ℕ) = (b : ℕ) then (1 : ℝ) else 0) =
            if k = ⟨(b : ℕ), hidx⟩ then ∑ x : Fin N, M⁻¹ a x * G x k else 0 := fun k ↦ by
          by_cases hk : k = ⟨(b : ℕ), hidx⟩
          · subst hk; simp
          · have hne : (k : ℕ) ≠ (b : ℕ) := fun h ↦ hk (Fin.ext h)
            simp [hk, hne]
        simp_rw [hcol]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hGcol : ∑ x : Fin N, M⁻¹ a x * G x ⟨(b : ℕ), hidx⟩ = (M⁻¹ * (δL * U)) a b := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [G, b.2]
        rw [hGcol, Matrix.neg_apply, Matrix.mul_assoc, add_neg_cancel]
      · simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, B₀, C₀, Δ₀,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inr, add_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : (k : ℕ) = N - 1 + (b : ℕ)
        · have hk_not : ¬ (k : ℕ) < N - 1 := by omega
          have hGk : ∀ x : Fin N, G x k = 0 := fun x ↦ by simp [G, hk_not]
          simp [hk, hGk]
        · simp [hk]
    have hBG_eq : B * G = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin N)) (B₀ * G) := by
      rw [hB_eq, ← reindex_mul' finSumFinEquiv (Equiv.refl (Fin N)) (Equiv.refl (Fin N)) B₀ G,
        ← hG_eq]
    have hBGC_eq : B * G * C = Matrix.reindex finSumFinEquiv finSumFinEquiv (B₀ * G * C₀) := by
      rw [hBG_eq, hC_eq, reindex_mul']
    rw [hBGC_eq, hΔ_eq]
    ext i j
    have h0 := congrFun (congrFun hsum (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    simpa [Matrix.add_apply, Matrix.zero_apply, Matrix.reindex_apply] using h0
  have hle : optUpdateCost B C Δ ≤ sofUpdateObjective B C Δ G :=
    isMinOn_sofUpdateObjective_gainUpdateOpt B C Δ G
  have hobj0 : sofUpdateObjective B C Δ G = 0 := by
    rw [sofUpdateObjective_def, hBGC, norm_zero, sq, zero_mul]
  have hnn : 0 ≤ optUpdateCost B C Δ := by
    rw [optUpdateCost_def, sofUpdateObjective_def]; positivity
  exact le_antisymm (hle.trans_eq hobj0) hnn

/-- Exact cancellation `B * gainUpdateOpt B C Δ * C + Δ = 0` for any second-order swing
link-removal perturbation. -/
theorem swingPerturbMatrix_cancel {N : ℕ}
    (M δL : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    let B := swingInputMatrix M U
    let C := ieeeOutputMatrix ((N - 1) + N) N
    let Δ := swingPerturbMatrix M δL U
    B * gainUpdateOpt B C Δ * C + Δ = 0 := by
  intro B C Δ
  have h0 := optUpdateCost_swingPerturbMatrix M δL U
  rw [optUpdateCost_def, sofUpdateObjective_def, sq_eq_zero_iff, norm_eq_zero] at h0
  exact h0

/-- Closed-loop invariance under second-order swing link-removal gain update:
`updatedClosedLoopMatrix (swingStateMatrix M D L U) Δ B C F (gainUpdateOpt B C Δ)` equals the
nominal closed-loop matrix `closedLoopMatrix (swingStateMatrix M D L U) B C F`. -/
theorem updatedClosedLoopMatrix_swing {N : ℕ}
    (M D L δL : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) :
    let A := swingStateMatrix M D L U
    let B := swingInputMatrix M U
    let C := ieeeOutputMatrix ((N - 1) + N) N
    let Δ := swingPerturbMatrix M δL U
    updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ) = closedLoopMatrix A B C F := by
  intro A B C Δ
  rw [updatedClosedLoopMatrix_eq_add, swingPerturbMatrix_cancel M δL U, add_zero]

/-- Concrete joint non-vacuity witness for second-order swing dynamics (`N = 2`, `n = 3`, `m = 2`,
`p = 2`): exhibits orthogonal `U` (`Uᵀ U = I₁`, `U Uᵀ = I₂ - 1/2 · 1 1ᵀ`, `Uᵀ 1 = 0`), full
column-rank `B`, full row-rank `C`, Hurwitz-stable nominal closed-loop `A(L) + B F C`,
destabilizing link-removal perturbation `δL` (`A(L + δL)` not Hurwitz stable), exact cancellation
`optUpdateCost B C Δ = 0`, and Hurwitz-stable updated closed-loop system. -/
theorem swing_concrete_nonvacuity :
    ∃ (M D L δL : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ)
      (F : Matrix (Fin 2) (Fin 2) ℝ),
      let A := swingStateMatrix M D L U
      let B := swingInputMatrix M U
      let C := ieeeOutputMatrix 3 2
      let Δ := swingPerturbMatrix M δL U
      Uᵀ * U = 1 ∧
      U * Uᵀ = 1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1) ∧
      Uᵀ *ᵥ (fun _ ↦ 1) = 0 ∧
      B.rank = 2 ∧ C.rank = 2 ∧
      (closedLoopMatrix A B C F).IsHurwitzStable ∧
      ¬ (swingStateMatrix M D (L + δL) U + B * F * C).IsHurwitzStable ∧
      optUpdateCost B C Δ = 0 ∧
      (updatedClosedLoopMatrix A Δ B C F (gainUpdateOpt B C Δ)).IsHurwitzStable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  let δL : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 2], ![2, -2]]
  let s2 : ℝ := 1 / Real.sqrt 2
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![s2], ![-s2]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hs2 : s2 * s2 = 1 / 2 := by
    dsimp [s2]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hUTU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [hs2]
  have hs2sq : s2 ^ 2 = 1 / 2 := by rw [sq, hs2]
  have hUUT : U * Uᵀ = 1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply] <;> linarith [hs2]
  have hUone : Uᵀ *ᵥ (fun _ ↦ 1) = 0 := by
    ext i; fin_cases i
    simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM : IsUnit M.det := by simp [M]
  have hB : (swingInputMatrix M U).rank = 2 := swingInputMatrix_rank hM U
  have hC : (ieeeOutputMatrix 3 2).rank = 2 := ieeeOutputMatrix_rank (by norm_num)
  have h0 : finSumFinEquiv.symm (0 : Fin ((2 - 1) + 2)) = Sum.inl 0 := rfl
  have h1 : finSumFinEquiv.symm (1 : Fin ((2 - 1) + 2)) = Sum.inr 0 := rfl
  have h2 : finSumFinEquiv.symm (2 : Fin ((2 - 1) + 2)) = Sum.inr 1 := rfl
  have hA_entries : swingStateMatrix M D L U =
      Matrix.of ![![0, s2, -s2], ![-2 * s2, -1, 0], ![2 * s2, 0, -1]] := by
    rw [swingStateMatrix_eq_fromBlocks]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, h0, h1, h2, M, D, L, U] <;> ring
  have hnom : (closedLoopMatrix (swingStateMatrix M D L U) (swingInputMatrix M U)
      (ieeeOutputMatrix 3 2) F).IsHurwitzStable := by
    rw [closedLoopMatrix_def, show F = 0 from rfl, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      hA_entries, Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
      Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · ring_nf; linarith [hs2sq]
    · ring_nf; linarith [hs2sq]
    · ring_nf; linarith [hs2sq]
  have hAdL_entries : swingStateMatrix M D (L + δL) U =
      Matrix.of ![![0, s2, -s2], ![2 * s2, -1, 0], ![-2 * s2, 0, -1]] := by
    rw [swingStateMatrix_eq_fromBlocks]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, h0, h1, h2, M, D, L, δL, U] <;> ring
  have hunstab : ¬ (swingStateMatrix M D (L + δL) U + swingInputMatrix M U * F *
      ieeeOutputMatrix 3 2).IsHurwitzStable := by
    rw [show F = 0 from rfl, Matrix.mul_zero, Matrix.zero_mul, add_zero, hAdL_entries,
      Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rintro ⟨_, _, hdet, _⟩
    have hpos : -2 * s2 * -1 * s2 + 2 * s2 * -s2 * -1 = 2 := by
      have : -2 * s2 * -1 * s2 + 2 * s2 * -s2 * -1 = 4 * s2 ^ 2 := by ring
      rw [this, hs2sq]; norm_num
    linarith
  have hcost : optUpdateCost (swingInputMatrix M U) (ieeeOutputMatrix 3 2)
      (swingPerturbMatrix M δL U) = 0 :=
    optUpdateCost_swingPerturbMatrix M δL U
  have hupd : (updatedClosedLoopMatrix (swingStateMatrix M D L U) (swingPerturbMatrix M δL U)
      (swingInputMatrix M U) (ieeeOutputMatrix 3 2) F
      (gainUpdateOpt (swingInputMatrix M U) (ieeeOutputMatrix 3 2)
        (swingPerturbMatrix M δL U))).IsHurwitzStable := by
    rw [updatedClosedLoopMatrix_swing M D L δL U F]
    exact hnom
  exact ⟨M, D, L, δL, U, F, hUTU, hUUT, hUone, hB, hC, hnom, hunstab, hcost, hupd⟩

end SecondOrderSwingDynamics

end Papers.arxiv_2307_16178

end
