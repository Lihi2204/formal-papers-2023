module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2305_14954.Defs
public import Papers.arxiv_2305_14954.TopHat
public import Papers.arxiv_2305_14954.WeaklyNonlinearOps
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderTwo
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderThree
public import Papers.arxiv_2305_14954.PatternStability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Sharp Repairs for Boundary Regimes and Harmonic Terms

Formalizes concrete counterexamples on canonical system carriers satisfying every standing
assumption of the two-species nonlocal advection-diffusion system (`arXiv:2305.14954`), together
with the corresponding sharp repaired theorems, for four analytical edge cases:

1. **Mutual-attraction stability indicator (`γ < 0`, Equation (86))**: for `γ < 0` (`γ_c = γ_c⁻`),
   `μ` and `Λ` change signs relative to the `γ > 0` formula, yielding `Γ⁻ < 0` for all `L > 2`
   (witnessed at `L = 4`, `ū₁ = ū₂ = 1` where `Γ⁻ < -1 < 0`).
2. **Unequal-density lower transition (`γ > 0`, `ū₁ ≠ ū₂`)**: the lower root `L₁` of `Λ⁺(L)`
   lies strictly in `(8 / 3, 3)` whenever `ū₁ ≠ ū₂`, so `Λ⁺ > 0` on `(L₁, 3]` (witnessed at
   `L = 2.9` for `ū₁ = 0.1`, `ū₂ = 10`).
3. **Equal-density stability cutoff (`γ > 0`, `ū₁ = ū₂`)**: the unique root `L_*` of `Γ⁺(L)` on
   `(2, ∞)` lies strictly in `(3.48, 3.49)`; at `L = 3.49`, `Λ⁺ > 0`, `Γ⁺ > 0`, and all nonzero
   spatial perturbation eigenvalues are strictly negative.
4. **Order-`ε³` second-harmonic coefficient (Equation (61))**: the multiple-scale expansion yields
   `-8 i q_c L_sym(2 q_c) ψ - 4 i q_c γ_c K̂(q_c) ρ₂ ![1, 1]`, which cancels identically to zero
   (`G₂ = 0`).
-/

@[expose] public section

noncomputable section

open Complex Matrix

namespace Papers.arxiv_2305_14954

/-! ### 1. Equation `\eqref{eq:Gamma_th}` (`γ < 0` Branch Discrepancy, lines 1024–1028) -/

/-- The literal published right-hand side of Equation `\eqref{eq:Gamma_th}` (`main.tex` line 1026),
which coincides with `stabilityGamma` when `γ > 0` (`γc = γc⁺`) but omits the sign change for
`γ < 0` (`γc = γc⁻`). -/
def publishedStabilityGammaFormula (K₁ K₂ : ℝ) : ℝ :=
  (1 + K₁) * (2 * K₂ + K₁) / (2 * K₁ * (K₂ + K₁)) - 1

/-- Definitional unfolding of `publishedStabilityGammaFormula`. -/
theorem publishedStabilityGammaFormula_def (K₁ K₂ : ℝ) :
    publishedStabilityGammaFormula K₁ K₂ =
      (1 + K₁) * (2 * K₂ + K₁) / (2 * K₁ * (K₂ + K₁)) - 1 := rfl

/-- Counterexample to `\eqref{eq:Gamma_th}` (`main.tex` lines 1024–1028) in the mutual-attraction
regime (`γ < 0`) at `L = 4`, `ū₁ = ū₂ = 1`, satisfying every standing assumption
(`IsSymmetricCompactKernel 1 ndTopHatKernel`, `2 < L`, `0 < ū₁`, `0 < Λ⁻`, `γc < 0`): the true
stability indicator `Γ⁻ < -1 < 0`, whereas the published formula `\eqref{eq:Gamma_th}` is strictly
positive (`> 0`), hence unequal. -/
theorem erratum_eq_Gamma_th_neg_counterexample :
    let L : ℝ := 4
    let u₁ : ℝ := 1
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁ u₁ ndTopHatKernel q₁
    let K₁ := kernelFourierCos ndTopHatKernel q₁
    let K₂ := kernelFourierCos ndTopHatKernel (2 * q₁)
    let G := stabilityGamma (stuartLandauLambda γc u₁ u₁ ndTopHatKernel q₁)
      (zeroModeMu γc u₁ ndTopHatKernel) (amplitudeEta u₁) (amplitudeNu u₁ q₁)
    (2 < L ∧ 0 < u₁ ∧ γc < 0 ∧ 0 < stuartLandauLambda γc u₁ u₁ ndTopHatKernel q₁) ∧
      G < -1 ∧ 0 < publishedStabilityGammaFormula K₁ K₂ ∧
      G ≠ publishedStabilityGammaFormula K₁ K₂ := by
  intro L u₁ q₁ γc K₁ K₂ G
  have hL : (2 : ℝ) < L := by norm_num [L]
  have hu₁ : (0 : ℝ) < u₁ := by norm_num [u₁]
  have hthresh := instabilityThreshold_ndTopHatKernel hL hu₁ hu₁
  have hlam : 0 < stuartLandauLambda γc u₁ u₁ ndTopHatKernel q₁ :=
    (stuartLandauLambda_ndTopHat_equal_neg_signs hL hu₁).1 (by norm_num [L])
  obtain ⟨_, _, hK₁_pos, hK₁_lt⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hq₁ : q₁ = Real.pi / 2 := by
    simp only [q₁, L, admissibleWavenumber_def, Nat.cast_one, mul_one]; ring
  have hcos : Real.cos q₁ = 0 := by rw [hq₁, Real.cos_pi_div_two]
  have hK₂ : K₂ = 0 := by
    dsimp only [K₂]; rw [kernelFourierCos_ndTopHatKernel_two_mul q₁, hcos, mul_zero]
  have hG_eq := (stabilityGamma_ndTopHat_neg_eq hL hu₁).2
  have hG_val : G = -((1 - K₁) / (2 * K₁)) - 1 := by
    change G = -((1 - K₁) * (1 - 2 * Real.cos q₁)) / (2 * K₁ * (1 - Real.cos q₁)) - 1 at hG_eq
    rw [hcos] at hG_eq; rw [hG_eq]; field_simp [hK₁_pos.ne']; ring
  have hpub_val : publishedStabilityGammaFormula K₁ K₂ = (1 - K₁) / (2 * K₁) := by
    rw [publishedStabilityGammaFormula_def, hK₂]
    dsimp only [K₁, q₁]; field_simp [hK₁_pos.ne']; ring
  have hfrac_pos : 0 < (1 - K₁) / (2 * K₁) := div_pos (by linarith) (by positivity)
  have hG_lt : G < -1 := by linarith
  have hpub_pos : 0 < publishedStabilityGammaFormula K₁ K₂ := by linarith
  exact ⟨⟨hL, hu₁, hthresh.2.2.2.1, hlam⟩, hG_lt, hpub_pos, by linarith⟩

/-- Sharp repair for `\eqref{eq:Gamma_th}` in the mutual-attraction regime (`γ < 0`): for every
`L > 2` and `ū₁ = ū₂ > 0`, `Γ⁻` equals `-((1 - K̂₁(q₁))(K̂₁(q₁) - 2 K̂₁(2 q₁))) /
(2 K̂₁(q₁)(K̂₁(q₁) - K̂₁(2 q₁))) - 1 < 0`. -/
theorem erratum_eq_Gamma_th_neg_repair {L u₁bar : ℝ} (hL : 2 < L) (hu₁ : 0 < u₁bar) :
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdMinus u₁bar u₁bar ndTopHatKernel q₁
    let K₁ := kernelFourierCos ndTopHatKernel q₁
    let K₂ := kernelFourierCos ndTopHatKernel (2 * q₁)
    let G := stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
      (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁)
    G = -((1 - K₁) * (K₁ - 2 * K₂)) / (2 * K₁ * (K₁ - K₂)) - 1 ∧ G < 0 :=
  ⟨(stabilityGamma_ndTopHat_neg_eq hL hu₁).1, stabilityGamma_ndTopHat_neg_lt_zero hL hu₁⟩

/-! ### 2. Unequal-Density Lower Sign Transition (`main.tex` line 1018) -/

/-- Counterexample to `main.tex` line 1018 (`Λ < 0` for `2 < L < 3` when `γ > 0`, `ū₁ ≠ ū₂`):
with the paper's unequal-density benchmark parameters `ū₁ = 0.1`, `ū₂ = 10` at `L = 2.9 ∈ (2, 3)`,
the cubic Stuart–Landau coefficient `Λ⁺` is already strictly positive (supercritical). -/
theorem erratum_unequal_pos_below_three_counterexample :
    let L : ℝ := 29 / 10
    let u₁ : ℝ := 1 / 10
    let u₂ : ℝ := 10
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁ u₂ ndTopHatKernel q₁
    (2 < L ∧ L < 3 ∧ 0 < u₁ ∧ 0 < u₂ ∧ u₁ ≠ u₂ ∧ 0 < γc) ∧
      0 < stuartLandauLambda γc u₁ u₂ ndTopHatKernel q₁ := by
  intro L u₁ u₂ q₁ γc
  have hL2 : (2 : ℝ) < L := by norm_num [L]
  have hL3 : L < 3 := by norm_num [L]
  have hu₁ : (0 : ℝ) < u₁ := by norm_num [u₁]
  have hu₂ : (0 : ℝ) < u₂ := by norm_num [u₂]
  have hne : u₁ ≠ u₂ := by norm_num [u₁, u₂]
  have hthresh := instabilityThreshold_ndTopHatKernel hL2 hu₁ hu₂
  have hr : Real.sqrt (u₂ / u₁) = 10 := by
    have : u₂ / u₁ = 10 ^ 2 := by norm_num [u₁, u₂]
    rw [this, Real.sqrt_sq (by norm_num)]
  have hq₁ := admissibleWavenumber_one_mem_Ioo hL2
  have hsin_pos : 0 < Real.sin q₁ := Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2
  have hden_pos : 0 < 4 * u₁ ^ 2 * 10 * Real.sin q₁ ^ 2 := by positivity
  let θ : ℝ := 2 * Real.pi / 87
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < 8 / 100 := by dsimp only [θ]; linarith [Real.pi_lt_d2]
  have hq_eq : q₁ = 2 * Real.pi / 3 + θ := by
    simp only [q₁, L, θ, admissibleWavenumber_def, Nat.cast_one, mul_one]; ring
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin_23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos_q : Real.cos q₁ = -(1 / 2) * Real.cos θ - (Real.sqrt 3 / 2) * Real.sin θ := by
    rw [hq_eq, Real.cos_add, hcos_23, hsin_23]
  have hcos_θ_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_θ_gt : 996 / 1000 < Real.cos θ := by
    have hc := Real.one_sub_sq_div_two_lt_cos hθ_pos.ne'
    have hθ_sq : θ ^ 2 < (8 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hθ_lt hθ_pos.le (by norm_num)
    linarith
  have hsin_θ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt (by linarith [Real.pi_gt_three]))
  have hsin_θ_lt : Real.sin θ < 8 / 100 := lt_trans (Real.sin_lt hθ_pos) hθ_lt
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hcos_lo : -(58 / 100 : ℝ) < Real.cos q₁ := by rw [hcos_q]; nlinarith
  have hcos_hi : Real.cos q₁ < -(49 / 100 : ℝ) := by rw [hcos_q]; nlinarith
  have hnum_pos : 0 < 2 * Real.cos q₁ + (10 + (10 : ℝ)⁻¹) * (1 - 2 * Real.cos q₁ ^ 2) := by
    nlinarith
  have hlam := stuartLandauLambda_ndTopHat_eq hL2 hu₁ hu₂ (Or.inl rfl) hthresh.1
  dsimp only at hlam
  refine ⟨⟨hL2, hL3, hu₁, hu₂, hne, hthresh.2.2.1⟩, ?_⟩
  rw [hlam, hr]
  have hnum_pos' : 0 < 2 * 1 * Real.cos (admissibleWavenumber L 1) +
      (10 + (10 : ℝ)⁻¹) * (1 - 2 * Real.cos (admissibleWavenumber L 1) ^ 2) := by
    simpa only [mul_one] using hnum_pos
  exact div_pos (mul_pos (sq_pos_of_pos hq₁.1) hnum_pos') hden_pos

/-- General unequal-density refutation and sharp repair of `main.tex` line 1018: for every
`0 < ū₁`, `0 < ū₂` with `ū₁ ≠ ū₂`, the true transition length `L₁` lies strictly in
`(8 / 3, 3)`, so there always exist `L ∈ (2, 3)` with `0 < Λ⁺(L)`, `0 < Λ⁺(3)`, and an exact
sign partition `(2, L₁)`, `(L₁, L₂)`, `(L₂, ∞)` (`L₂ > 8`). -/
theorem erratum_unequal_pos_sharp_repair {u₁bar u₂bar : ℝ} (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar)
    (hne : u₁bar ≠ u₂bar) :
    let lam : ℝ → ℝ := fun L ↦ stuartLandauLambda
      (instabilityThresholdPlus u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1))
      u₁bar u₂bar ndTopHatKernel (admissibleWavenumber L 1)
    (∃ L ∈ Set.Ioo (2 : ℝ) 3, 0 < lam L) ∧ 0 < lam 3 ∧
      ∃ L₁ ∈ Set.Ioo (8 / 3 : ℝ) 3, ∃ L₂ > (8 : ℝ),
        lam L₁ = 0 ∧ lam L₂ = 0 ∧
        (∀ L ∈ Set.Ioo 2 L₁, lam L < 0) ∧
        (∀ L ∈ Set.Ioo L₁ L₂, 0 < lam L) ∧
        (∀ L : ℝ, L₂ < L → lam L < 0) := by
  intro lam
  obtain ⟨L₁, hL₁, L₂, hL₂, hz₁, hz₂, hneg₁, hpos, hneg₂⟩ :=
    exists_roots_stuartLandauLambda_ndTopHat_pos_unequal hu₁ hu₂ hne
  refine ⟨⟨(L₁ + 3) / 2, ⟨by linarith [hL₁.1], by linarith [hL₁.2]⟩,
    hpos _ ⟨by linarith [hL₁.2], by linarith [hL₁.2, hL₂]⟩⟩,
    stuartLandauLambda_ndTopHat_pos_unequal_pos_of_mem_Icc ⟨le_rfl, by norm_num⟩ hu₁ hu₂ hne,
    L₁, hL₁, L₂, hL₂, hz₁, hz₂, hneg₁, hpos, hneg₂⟩

/-! ### 3. Equal-Density Stability Cutoff (`main.tex` lines 1028 and 1122) -/

/-- Counterexample to `main.tex` lines 1028 and 1122 (claiming supercritical small-amplitude
patterns are unstable for all `3 < L < 3.5` when `γ > 0`, `ū₁ = ū₂`): at `L = 3.49 ∈ (3, 3.5)`
and `ū₁ = ū₂ = 1`, we have `Λ⁺ > 0`, `Γ⁺ > 0`, and strictly negative stability eigenvalues
`λ̄⁺(Q) < 0` and `λ̄⁻(Q) < 0` for every spatial perturbation mode `Q ≠ 0`. -/
theorem erratum_equal_pos_stability_below_3_5_counterexample {σ Q : ℝ} (hσ : 0 < σ) (hQ : Q ≠ 0) :
    let L : ℝ := 349 / 100
    let u₁ : ℝ := 1
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁ u₁ ndTopHatKernel q₁
    let Λ := stuartLandauLambda γc u₁ u₁ ndTopHatKernel q₁
    let nu := amplitudeNu u₁ q₁
    let mu := zeroModeMu γc u₁ ndTopHatKernel
    let eta := amplitudeEta u₁
    let a₀ := Real.sqrt (σ / Λ)
    (3 < L ∧ L < 7 / 2 ∧ 0 < u₁ ∧ 0 < γc) ∧
      0 < Λ ∧ 0 < stabilityGamma Λ mu eta nu ∧
      patternGrowthRatePlus σ nu a₀ eta mu Q < 0 ∧
      patternGrowthRateMinus σ nu a₀ eta mu Q < 0 ∧
      ∀ r ∈ spectrum ℝ (patternStabilityMatrix σ nu a₀ eta mu Q), r = 0 ∨ r < 0 := by
  intro L u₁ q₁ γc Λ nu mu eta a₀
  have hL2 : (2 : ℝ) < L := by norm_num [L]
  have hL3 : (3 : ℝ) < L := by norm_num [L]
  have hL35 : L < 7 / 2 := by norm_num [L]
  have hu₁ : (0 : ℝ) < u₁ := by norm_num [u₁]
  have hq₁_ne : q₁ ≠ 0 := (admissibleWavenumber_one_mem_Ioo hL2).1.ne'
  have hthresh := instabilityThreshold_ndTopHatKernel hL2 hu₁ hu₁
  have hΛ : 0 < Λ := (stuartLandauLambda_ndTopHat_equal_pos_signs hL2 hu₁).2.2 hL3
  have hΓ : 0 < stabilityGamma Λ mu eta nu :=
    stabilityGamma_ndTopHat_pos_pos_of_le (le_refl _) hu₁
  have ha₀ : a₀ ^ 2 = σ / Λ := Real.sq_sqrt (div_pos hσ hΛ).le
  have hstab := (ndSystem_small_amplitude_stability hu₁ hq₁_ne hσ hΛ ha₀ hQ).2 hΓ
  exact ⟨⟨hL3, hL35, hu₁, hthresh.2.2.1⟩, hΛ, hΓ, hstab.1, hstab.2.1, hstab.2.2⟩

/-- Parameter-free concrete instantiation of `erratum_equal_pos_stability_below_3_5_counterexample`
at `σ = 1` and `Q = 1`. -/
theorem erratum_equal_pos_stability_below_3_5_witness :
    let L : ℝ := 349 / 100
    let u₁ : ℝ := 1
    let q₁ := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁ u₁ ndTopHatKernel q₁
    let Λ := stuartLandauLambda γc u₁ u₁ ndTopHatKernel q₁
    let nu := amplitudeNu u₁ q₁
    let mu := zeroModeMu γc u₁ ndTopHatKernel
    let eta := amplitudeEta u₁
    let a₀ := Real.sqrt (1 / Λ)
    (3 < L ∧ L < 7 / 2 ∧ 0 < u₁ ∧ 0 < γc) ∧
      0 < Λ ∧ 0 < stabilityGamma Λ mu eta nu ∧
      patternGrowthRatePlus 1 nu a₀ eta mu 1 < 0 ∧
      patternGrowthRateMinus 1 nu a₀ eta mu 1 < 0 ∧
      ∀ r ∈ spectrum ℝ (patternStabilityMatrix 1 nu a₀ eta mu 1), r = 0 ∨ r < 0 :=
  erratum_equal_pos_stability_below_3_5_counterexample zero_lt_one one_ne_zero

/-- Sharp repair for `main.tex` lines 1028 and 1122: for every `ū₁ = ū₂ > 0`, the unique root
`L_*` of `Γ⁺` satisfies `L_* ∈ (3.48, 3.49)`, with `Γ⁺ < 0` on `(3, L_*)` and `Γ⁺ > 0` on
`(L_*, ∞)`. -/
theorem erratum_equal_pos_stability_sharp_repair {u₁bar : ℝ} (hu₁ : 0 < u₁bar) :
    ∃ Lstar ∈ Set.Ioo (348 / 100 : ℝ) (349 / 100),
      let q₁ := admissibleWavenumber Lstar 1
      let γc := instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel q₁
      stabilityGamma (stuartLandauLambda γc u₁bar u₁bar ndTopHatKernel q₁)
        (zeroModeMu γc u₁bar ndTopHatKernel) (amplitudeEta u₁bar) (amplitudeNu u₁bar q₁) = 0 ∧
      (∀ L ∈ Set.Ioo 3 Lstar,
        stabilityGamma (stuartLandauLambda
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
          (zeroModeMu
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar ndTopHatKernel)
          (amplitudeEta u₁bar) (amplitudeNu u₁bar (admissibleWavenumber L 1)) < 0) ∧
      (∀ L : ℝ, Lstar < L →
        0 < stabilityGamma (stuartLandauLambda
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
          (zeroModeMu
            (instabilityThresholdPlus u₁bar u₁bar ndTopHatKernel (admissibleWavenumber L 1))
            u₁bar ndTopHatKernel)
          (amplitudeEta u₁bar) (amplitudeNu u₁bar (admissibleWavenumber L 1))) :=
  exists_root_stabilityGamma_ndTopHat_pos hu₁

/-! ### 4. Order-`ε³` Second-Harmonic Coefficient (`\eqref{eq:G}`, lines 753 and 765) -/

/-- The literal published second-harmonic `(A A_X e^{2 i q_c x} - A^* A_X^* e^{-2 i q_c x})` term
in Equation `\eqref{eq:G}` (`main.tex` lines 753 and 765), containing the `+8 i q_c` sign flip and
omitting the `γ_c` factor in `-4 i q_c K̂(q_c) ρ₂ ![1, 1]`. -/
def publishedOrderThreeSecondHarmonic (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ)
    (A A_X : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  let e2 := Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let em2 := Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let diff := A * A_X * e2 - star A * star A_X * em2
  fun i ↦
    (8 * Complex.I * (qc : ℂ) *
        ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
          harmonicVectorPsi γc u₁bar u₂bar K qc) i : ℂ) -
      4 * Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) *
        (modeVectorRho₂ γc u₁bar K qc : ℂ)) * diff

/-- Counterexample to `\eqref{eq:G}` (`main.tex` lines 753 and 765): at the genuine critical point
`L = 4`, `ū₁ = ū₂ = 1`, `K = ndTopHatKernel`, `q_c = π / 2`, `γ_c = π / 2`, the true order-`ε³`
multiple-scale second-harmonic `G₂` from `orderThreeRhs_from_pde_derivs` vanishes identically
(`forcingCoeffG₂_eq_zero`), whereas the published expression on lines 753 and 765 evaluates to a
nonzero vector at `A = 1`, `A_X = 1`, `x = 1 / 2`. -/
theorem erratum_eq_G_second_harmonic_counterexample :
    let L : ℝ := 4
    let u₁ : ℝ := 1
    let qc := admissibleWavenumber L 1
    let γc := instabilityThresholdPlus u₁ u₁ ndTopHatKernel qc
    let x : ℝ := 1 / 2
    forcingCoeffG₂ γc u₁ u₁ ndTopHatKernel qc = 0 ∧
      publishedOrderThreeSecondHarmonic γc u₁ u₁ ndTopHatKernel qc 1 1 x ≠ 0 := by
  intro L u₁ qc γc x
  have hL : (2 : ℝ) < L := by norm_num [L]
  have hu₁ : (0 : ℝ) < u₁ := by norm_num [u₁]
  have hthresh := instabilityThreshold_ndTopHatKernel hL hu₁ hu₁
  obtain ⟨hq_pos, _, hK₁_pos, _⟩ := kernelFourierCos_ndTopHatKernel_pos_lt_one hL
  have hcrit : γc ^ 2 * u₁ * u₁ * kernelFourierCos ndTopHatKernel qc ^ 2 = 1 := by
    dsimp only [γc, qc]
    rw [hthresh.1, show Real.sqrt (u₁ * u₁) = u₁ from Real.sqrt_mul_self hu₁.le]
    field_simp [hK₁_pos.ne', hu₁.ne']
  have h2qc : 1 - γc ^ 2 * u₁ * u₁ * kernelFourierCos ndTopHatKernel (2 * qc) ^ 2 ≠ 0 :=
    (harmonic_denom_pos hL hcrit).1 ▸ (harmonic_denom_pos hL hcrit).2.ne'
  have hg2_zero : forcingCoeffG₂ γc u₁ u₁ ndTopHatKernel qc = 0 :=
    forcingCoeffG₂_eq_zero hu₁.ne' hthresh.2.2.1.ne' hK₁_pos.ne' h2qc
  have hq : qc = Real.pi / 2 := by
    simp only [qc, L, admissibleWavenumber_def, Nat.cast_one, mul_one]; ring
  have h2qx : (2 * qc : ℂ) * (x : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hq]; push_cast; norm_num [x]; ring
  have hdiff : (1 : ℂ) * 1 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) -
      star (1 : ℂ) * star (1 : ℂ) * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ)) =
      2 * Complex.I := by
    have ha : Complex.I * (2 * qc : ℂ) * (x : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [mul_assoc, h2qx, mul_comm]
    have hb : -Complex.I * (2 * qc : ℂ) * (x : ℂ) = (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
      rw [mul_assoc (-Complex.I), h2qx]; ring
    rw [one_mul, one_mul, star_one, one_mul, one_mul, ha, hb,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp; ring
  have hpsi0 : (linearSymbolAt γc u₁ u₁ ndTopHatKernel (2 * qc) *ᵥ
      harmonicVectorPsi γc u₁ u₁ ndTopHatKernel qc) 0 = 1 / 2 := by
    have h := congr_fun (linearSymbolAt_two_mulVec_harmonicVectorPsi h2qc) 0
    simpa [u₁] using h
  have hkrho : kernelFourierCos ndTopHatKernel qc * modeVectorRho₂ γc u₁ ndTopHatKernel qc =
      -(1 / γc) := by
    rw [modeVectorRho₂_def]; dsimp only [qc, u₁]; field_simp [hthresh.2.2.1.ne', hK₁_pos.ne']
  have hval0 : publishedOrderThreeSecondHarmonic γc u₁ u₁ ndTopHatKernel qc 1 1 x 0 =
      -(8 * (qc : ℂ) + 8 * (qc / γc : ℝ)) := by
    simp only [publishedOrderThreeSecondHarmonic, hpsi0]
    rw [hdiff]
    have hkrhoC : (kernelFourierCos ndTopHatKernel qc : ℂ) *
        (modeVectorRho₂ γc u₁ ndTopHatKernel qc : ℂ) = (-(1 / γc) : ℝ) := by
      exact_mod_cast hkrho
    calc (8 * Complex.I * (qc : ℂ) * ((1 / 2 : ℝ) : ℂ) -
          4 * Complex.I * (qc : ℂ) * (kernelFourierCos ndTopHatKernel qc : ℂ) *
            (modeVectorRho₂ γc u₁ ndTopHatKernel qc : ℂ)) * (2 * Complex.I)
        = (4 * (qc : ℂ) + 4 * (qc : ℂ) * ((1 / γc : ℝ) : ℂ)) * (2 * (Complex.I * Complex.I)) := by
            rw [mul_assoc _ (kernelFourierCos ndTopHatKernel qc : ℂ), hkrhoC]
            push_cast; ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hne0 : publishedOrderThreeSecondHarmonic γc u₁ u₁ ndTopHatKernel qc 1 1 x 0 ≠ 0 := by
    rw [hval0]
    have hpos : 0 < 8 * qc + 8 * (qc / γc) :=
      add_pos (by positivity) (mul_pos (by norm_num) (div_pos hq_pos hthresh.2.2.1))
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  exact ⟨hg2_zero, fun h0 ↦ hne0 (congrFun h0 0)⟩

/-- Sharp repair for `\eqref{eq:G}` lines 753 and 765: with the corrected `-8 i q_c` sign and
restored `γ_c` factor in `-4 i q_c γ_c K̂(q_c) ρ₂ ![1, 1]`, the full second-harmonic coefficient
`forcingCoeffG₂` vanishes identically under the critical and nonresonance hypotheses. -/
theorem erratum_eq_G_second_harmonic_repair {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    forcingCoeffG₂ γc u₁bar u₂bar K qc = 0 := by
  obtain ⟨hγc, hu₁, _, hKqc⟩ := critical_ne_zero hc
  exact forcingCoeffG₂_eq_zero hu₁ hγc hKqc h2qc

end Papers.arxiv_2305_14954
