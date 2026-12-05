module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Sardellitti, Glen Takahara, Fady
   Alajaji, "Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA",
   arXiv:2305.19462 (v1), https://arxiv.org/abs/2305.19462. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_19462.PlanarBound
import Mathlib.Topology.MetricSpace.Basic

/-!
# High-SNR Asymptotics and Limiting Voronoi Decision Regions

This module formalizes the geometric signal-to-noise ratio definitions of Section IV and the
complete high-SNR asymptotic analysis of Section V
(`\label{hignSNRSect}`, Fig. 3 `\label{HighSNRDecisionRegion}`) of Sardellitti,
Takahara, and Alajaji, *Optimized Constellation Design for Two User Binary Sensor Networks Using
NOMA* (`arXiv:2305.19462v1`).

## Main declarations

* `geometricSNR`, `geometricSNRdB`: geometric-mean signal-to-noise ratio
  $\mathrm{SNR} = \sqrt{P_1 P_2} / N_0$ and decibel value
  $\mathrm{SNR\ (dB)} = 10 \log_{10}(\mathrm{SNR})$ (Section IV).
* `pcf_eq_div_geometricSNR`: identity
  $\mathrm{pcf} = \ln((1 - \epsilon_2 - \epsilon_1)/(\epsilon_2 - \epsilon_1)) / (4\,\mathrm{SNR})$.
* `tendsto_pcf_nhdsGT_zero`, `tendsto_arccos_min_pcf_nhdsGT_zero`,
  `tendsto_planarErrorBound_optimal_nhdsGT_zero`: high-SNR limits
  $\lim_{N_0 \to 0^+} \mathrm{pcf} = 0$, $\lim_{N_0 \to 0^+} \theta_{\mathrm{ub}}^* = \pi/2$, and
  $\lim_{N_0 \to 0^+} P_e^{\mathrm{ub}}(\theta_{\mathrm{ub}}^*) = \epsilon_1$ (Section V-A).
* `highSNRDecisionRegion1`: nearest-neighbor Voronoi union for bit $X_1 = 1$ (Section V-B, Fig. 3).
* `mem_highSNRDecisionRegion1_iff_of_sin_pos`, `mem_highSNRDecisionRegion1_zero_iff_of_lt`,
  `mem_highSNRDecisionRegion1_zero_iff_of_gt`, `mem_highSNRDecisionRegion1_zero_iff_of_eq`:
  explicit piecewise-linear boundary characterizations for $\theta \in (0, \pi/2]$ and $\theta = 0$.
* `eventually_mem_decisionRegion1_of_mem_highSNR`, `eventually_notMem_decisionRegion1_of_lt`:
  pointwise high-SNR convergence $\mathcal{D}_1(\theta) \to
  \mathcal{D}_{1,\mathrm{Voronoi}}(\theta)$.
* `tendsto_mlErrorProb_nhdsGT_zero_of_ne`: $\lim_{N_0 \to 0^+} P_e(\theta) = \epsilon_1$ whenever
  $\theta \in (0, \pi/2]$ or $P_1 \ne P_2$.
* `erratum_equalPower_zeroAngle_lowerBound`, `erratum_equalPower_zeroAngle_tendsto`: exact
  boundary counterexample at $P_1 = P_2 = P > 0$ and $\theta = 0$, where $a_{10}(0) = a_{01}(0) = 0$
  forces $P_e(D_1; 0) \ge (\epsilon_1 + \epsilon_2)/2 > \epsilon_1$ and
  $\lim_{N_0 \to 0^+} P_e(0) = (\epsilon_1 + \epsilon_2)/2$.
* `tendsto_iInf_mlErrorProb_nhdsGT_zero`: unconditional asymptotic optimality
  $\lim_{N_0 \to 0^+} \inf_{\theta \in [0, \pi/2]} P_e(\theta) = \epsilon_1$.

## Source correspondence

* `arXiv:2305.19462v1`, Section IV.
* `arXiv:2305.19462v1`, Section V-A, Eq. (17).
* `arXiv:2305.19462v1`, Section V-B, Fig. 3.

## Formalization Notes

* In `arXiv:2305.19462v1`, Section V-B asserts that for any fixed $\theta$, the ML error probability
  $P_e(\theta)$ approaches $\epsilon_1$ as $N_0 \to 0$. When $P_1 = P_2 = P > 0$ and $\theta = 0$,
  the symbols $a_{10}(0) = \sqrt{P_1} - \sqrt{P_2} = 0$ and $a_{01}(0) = -\sqrt{P_1} + \sqrt{P_2}
  = 0$ coincide at the origin, so every measurable decision region incurs error probability at
  least $(\epsilon_1 + \epsilon_2)/2 > \epsilon_1$ and $\lim_{N_0 \to 0^+} P_e(0) =
  (\epsilon_1 + \epsilon_2)/2$ (`erratum_equalPower_zeroAngle_lowerBound`,
  `erratum_equalPower_zeroAngle_tendsto`).
-/

public section

namespace Papers.arxiv_2305_19462

open scoped NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### Geometric SNR and Power-Correlation-Factor (Section IV) -/

/-- Geometric-mean signal-to-noise ratio $\mathrm{SNR} = \frac{\sqrt{P_1 P_2}}{N_0}$ defined in
Section IV of `arXiv:2305.19462v1`. -/
noncomputable def geometricSNR (P₁ P₂ N₀ : ℝ) : ℝ :=
  Real.sqrt (P₁ * P₂) / N₀

/-- Definitional unfolding of `geometricSNR`. -/
theorem geometricSNR_def (P₁ P₂ N₀ : ℝ) :
    geometricSNR P₁ P₂ N₀ = Real.sqrt (P₁ * P₂) / N₀ := by
  unfold geometricSNR; rfl

/-- Geometric-mean signal-to-noise ratio in decibels
$\mathrm{SNR\ (dB)} = 10 \log_{10}(\mathrm{SNR})$ in Section IV. -/
noncomputable def geometricSNRdB (P₁ P₂ N₀ : ℝ) : ℝ :=
  10 * Real.logb 10 (geometricSNR P₁ P₂ N₀)

/-- Definitional unfolding of `geometricSNRdB`. -/
theorem geometricSNRdB_def (P₁ P₂ N₀ : ℝ) :
    geometricSNRdB P₁ P₂ N₀ = 10 * Real.logb 10 (geometricSNR P₁ P₂ N₀) := by
  unfold geometricSNRdB; rfl

/-- Relation between the power-correlation-factor and the geometric SNR:
$\mathrm{pcf} = \ln((1 - \epsilon_2 - \epsilon_1)/(\epsilon_2 - \epsilon_1)) / (4\,\mathrm{SNR})$
for $P_1, P_2, N_0 > 0$. -/
theorem pcf_eq_div_geometricSNR (ε₁ ε₂ : ℝ) {P₁ P₂ N₀ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    pcf ε₁ ε₂ P₁ P₂ N₀ =
      Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) / (4 * geometricSNR P₁ P₂ N₀) := by
  rw [pcf_def, geometricSNR_def]
  have hs : Real.sqrt (P₁ * P₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂)).ne'
  field_simp [hs, hN₀.ne']

/-! ### High-SNR Limits of the Planar Upper Bound (Section V-A) -/

private lemma qFunction_nonneg (x : ℝ) : 0 ≤ qFunction x := by
  rw [qFunction_def]
  exact measureReal_nonneg

private lemma tendsto_qFunction_const_div_noiseStdDev {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N₀ ↦ qFunction (c / noiseStdDev N₀)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hhalf0 : Tendsto (fun N₀ : ℝ ↦ N₀ / 2) (nhds 0) (nhds (0 / 2)) :=
    tendsto_id.div_const (2 : ℝ)
  rw [zero_div] at hhalf0
  have hhalf : Tendsto (fun N₀ : ℝ ↦ N₀ / 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    hhalf0.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto noiseStdDev (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hfun : noiseStdDev = fun N₀ ↦ Real.sqrt (N₀ / 2) := funext noiseStdDev_def
    rw [hfun]
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hhalf
    rwa [Real.sqrt_zero] at hc
  have hpos : ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0), 0 < noiseStdDev N₀ := by
    filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    exact noiseStdDev_pos hN₀
  have hnhds : Tendsto noiseStdDev (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt hpos
  have hdiv : Tendsto (fun N₀ ↦ c / noiseStdDev N₀) (nhdsWithin 0 (Ioi 0)) atTop :=
    (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero).comp hnhds
  exact tendsto_qFunction_atTop.comp hdiv

/-- High-SNR limit `\label{limitPcf}` of `arXiv:2305.19462v1`:
$\lim_{N_0 \to 0^+} \mathrm{pcf} = 0$. -/
theorem tendsto_pcf_nhdsGT_zero (ε₁ ε₂ P₁ P₂ : ℝ) :
    Tendsto (fun N₀ ↦ pcf ε₁ ε₂ P₁ P₂ N₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set c := Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) / (4 * Real.sqrt (P₁ * P₂))
  have hfun : (fun N₀ ↦ pcf ε₁ ε₂ P₁ P₂ N₀) = fun N₀ ↦ N₀ * c := by
    funext N₀
    rw [pcf_def]
    dsimp [c]
    ring
  rw [hfun]
  have h0 : Tendsto (fun N₀ : ℝ ↦ N₀ * c) (nhds 0) (nhds (0 * c)) :=
    tendsto_id.mul_const c
  rw [zero_mul] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- High-SNR limit of the optimal planar rotation angle:
$\lim_{N_0 \to 0^+} \arccos(\min(\mathrm{pcf}, 1)) = \pi / 2$. -/
theorem tendsto_arccos_min_pcf_nhdsGT_zero (ε₁ ε₂ P₁ P₂ : ℝ) :
    Tendsto (fun N₀ ↦ Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.pi / 2)) := by
  have hmin : Tendsto (fun N₀ ↦ min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (min 0 1)) :=
    (tendsto_pcf_nhdsGT_zero ε₁ ε₂ P₁ P₂).min tendsto_const_nhds
  have hlim : Real.arccos (min (0 : ℝ) 1) = Real.pi / 2 := by
    norm_num [Real.arccos_zero]
  rw [← hlim]
  exact Real.continuous_arccos.continuousAt.tendsto.comp hmin

/-- Equation (17) of `arXiv:2305.19462v1`: the optimal planar error upper bound converges to
$\epsilon_1$ as $N_0 \to 0^+$. -/
theorem tendsto_planarErrorBound_optimal_nhdsGT_zero {ε₁ ε₂ P₁ P₂ : ℝ}
    (_hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Tendsto
      (fun N₀ ↦ planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds ε₁) := by
  set θ : ℝ → ℝ := fun N₀ ↦ Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr hP₁
  have hs₂ : 0 < Real.sqrt P₂ := Real.sqrt_pos.mpr hP₂
  have hcos_lim : Tendsto (fun N₀ ↦ Real.sqrt P₂ * Real.cos (θ N₀))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Tendsto (fun N₀ ↦ Real.cos (θ N₀))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.cos (Real.pi / 2))) :=
      Real.continuous_cos.continuousAt.tendsto.comp (tendsto_arccos_min_pcf_nhdsGT_zero ε₁ ε₂ P₁ P₂)
    rw [Real.cos_pi_div_two] at hc
    simpa using tendsto_const_nhds.mul hc
  have hcos_small : ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0),
      Real.sqrt P₂ * Real.cos (θ N₀) < Real.sqrt P₁ / 2 :=
    hcos_lim.eventually (gt_mem_nhds (half_pos hs₁))
  have hcos_nonneg : ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0), 0 ≤ Real.sqrt P₂ * Real.cos (θ N₀) := by
    filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    have hpc : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
    have hmin_ge : -1 ≤ min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 := le_min (by linarith) (by norm_num)
    have hmin_le : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 ≤ 1 := min_le_right _ _
    have hcos_eq : Real.cos (θ N₀) = min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 :=
      Real.cos_arccos hmin_ge hmin_le
    rw [hcos_eq]
    exact mul_nonneg hs₂.le (le_min hpc.le zero_le_one)
  have hq_base : Tendsto (fun N₀ ↦ qFunction ((Real.sqrt P₁ / 2) / noiseStdDev N₀))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_qFunction_const_div_noiseStdDev (half_pos hs₁)
  have hq₁ : Tendsto
      (fun N₀ ↦ qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos (θ N₀)) / noiseStdDev N₀))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_base ?_ ?_
    · exact Eventually.of_forall fun N₀ ↦ qFunction_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hcos_nonneg] with N₀ hN₀ hcn
      refine strictAnti_qFunction.antitone ?_
      exact div_le_div_of_nonneg_right (by linarith) (noiseStdDev_pos hN₀).le
  have hq₂ : Tendsto
      (fun N₀ ↦ qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos (θ N₀)) / noiseStdDev N₀))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_base ?_ ?_
    · exact Eventually.of_forall fun N₀ ↦ qFunction_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hcos_small] with N₀ hN₀ hcs
      refine strictAnti_qFunction.antitone ?_
      exact div_le_div_of_nonneg_right (by linarith) (noiseStdDev_pos hN₀).le
  have hfun :
      (fun N₀ ↦ planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (θ N₀)) =
      fun N₀ ↦ ε₁ +
        (1 - ε₁ - ε₂) *
          qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos (θ N₀)) / noiseStdDev N₀) +
        (ε₂ - ε₁) *
          qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos (θ N₀)) / noiseStdDev N₀) := by
    funext N₀
    exact planarErrorBound_def ε₁ ε₂ P₁ P₂ N₀ (θ N₀)
  rw [hfun]
  convert (tendsto_const_nhds.add (tendsto_const_nhds.mul hq₁)).add
    (tendsto_const_nhds.mul hq₂) using 2
  ring

/-! ### High-SNR Limiting Voronoi Decision Regions (Section V-B, Fig. 3) -/

/-- High-SNR limiting Voronoi decision region $\mathcal{D}_{1,\mathrm{Voronoi}}(\theta)$ for
bit $X_1 = 1$ (Section V-B and Fig. 3 `\label{HighSNRDecisionRegion}` of `arXiv:2305.19462v1`):
received points strictly closer to $\{a_{11}(\theta), a_{10}(\theta)\}$ than to
$\{a_{01}(\theta), a_{00}(\theta)\}$. -/
def highSNRDecisionRegion1 (P₁ P₂ θ : ℝ) : Set ℂ :=
  {r : ℂ |
    min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
        (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false)) <
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false))}

/-- Definitional unfolding of `highSNRDecisionRegion1`. -/
theorem highSNRDecisionRegion1_def (P₁ P₂ θ : ℝ) :
    highSNRDecisionRegion1 P₁ P₂ θ =
      {r : ℂ |
        min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
            (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false)) <
          min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
              (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false))} := by
  unfold highSNRDecisionRegion1; rfl

@[simp]
theorem mem_highSNRDecisionRegion1 (P₁ P₂ θ : ℝ) (r : ℂ) :
    r ∈ highSNRDecisionRegion1 P₁ P₂ θ ↔
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false)) <
        min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
            (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false)) := by
  rw [highSNRDecisionRegion1_def]; rfl

private lemma min_lt_min_iff {a b c d : ℝ} :
    min a b < min c d ↔ (a < c ∧ a < d) ∨ (b < c ∧ b < d) := by
  simp only [lt_min_iff, min_lt_iff]
  constructor
  · rintro ⟨hac | hbc, had | hbd⟩
    · exact Or.inl ⟨hac, had⟩
    · by_cases hbc' : b < c
      · exact Or.inr ⟨hbc', hbd⟩
      · by_cases had' : a < d
        · exact Or.inl ⟨hac, had'⟩
        · linarith
    · by_cases hac' : a < c
      · exact Or.inl ⟨hac', had⟩
      · by_cases hbd' : b < d
        · exact Or.inr ⟨hbc, hbd'⟩
        · linarith
    · exact Or.inr ⟨hbc, hbd⟩
  · rintro (⟨hac, had⟩ | ⟨hbc, hbd⟩)
    · exact ⟨Or.inl hac, Or.inl had⟩
    · exact ⟨Or.inr hbc, Or.inr hbd⟩

private lemma normSq_sub_tt_sub_ft (P₁ P₂ θ : ℝ) (r : ℂ) :
    Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) -
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) =
      -4 * Real.sqrt P₁ * (r.re - Real.sqrt P₂ * Real.cos θ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    combinedSymbol_true_true_re, combinedSymbol_true_true_im,
    combinedSymbol_false_true_re, combinedSymbol_false_true_im]
  ring

private lemma normSq_sub_tf_sub_ff (P₁ P₂ θ : ℝ) (r : ℂ) :
    Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) -
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) =
      -4 * Real.sqrt P₁ * (r.re + Real.sqrt P₂ * Real.cos θ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    combinedSymbol_true_false_re, combinedSymbol_true_false_im,
    combinedSymbol_false_false_re, combinedSymbol_false_false_im]
  ring

private lemma normSq_sub_tt_sub_ff (P₁ P₂ θ : ℝ) (r : ℂ) :
    Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) -
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) =
      -4 * ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) * r.re +
        Real.sqrt P₂ * Real.sin θ * r.im) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    combinedSymbol_true_true_re, combinedSymbol_true_true_im,
    combinedSymbol_false_false_re, combinedSymbol_false_false_im]
  ring

private lemma normSq_sub_tf_sub_ft (P₁ P₂ θ : ℝ) (r : ℂ) :
    Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) -
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) =
      4 * ((Real.sqrt P₂ * Real.cos θ - Real.sqrt P₁) * r.re +
        Real.sqrt P₂ * Real.sin θ * r.im) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    combinedSymbol_true_false_re, combinedSymbol_true_false_im,
    combinedSymbol_false_true_re, combinedSymbol_false_true_im]
  ring

/-- Piecewise-linear geometric characterization of the high-SNR Voronoi region for
$\theta \in (0, \pi/2]$ (Section V-B and Fig. 3 `\label{HighSNRDecisionRegion}`): bounded by the
two vertical lines $x = \pm\sqrt{P_2}\cos\theta$ and the diagonal line
$y = \frac{\sqrt{P_1} - \sqrt{P_2}\cos\theta}{\sqrt{P_2}\sin\theta} x$. -/
theorem mem_highSNRDecisionRegion1_iff_of_sin_pos {P₁ P₂ θ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) (r : ℂ) :
    r ∈ highSNRDecisionRegion1 P₁ P₂ θ ↔
      Real.sqrt P₂ * Real.cos θ < r.re ∨
        (-Real.sqrt P₂ * Real.cos θ < r.re ∧
          r.im <
            ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) /
              (Real.sqrt P₂ * Real.sin θ)) * r.re) := by
  rw [mem_highSNRDecisionRegion1, min_lt_min_iff]
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr hP₁
  have hs₂ : 0 < Real.sqrt P₂ := Real.sqrt_pos.mpr hP₂
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hden : 0 < Real.sqrt P₂ * Real.sin θ := mul_pos hs₂ hsin
  have h1 : Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) ↔
      Real.sqrt P₂ * Real.cos θ < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ft]
    constructor <;> intro h <;> nlinarith
  have h2 : Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) ↔
      -Real.sqrt P₂ * Real.cos θ < r.re := by
    rw [← sub_neg, normSq_sub_tf_sub_ff]
    constructor <;> intro h <;> nlinarith
  have h3 : Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) ↔
      0 < (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) * r.re +
        Real.sqrt P₂ * Real.sin θ * r.im := by
    rw [← sub_neg, normSq_sub_tt_sub_ff]
    constructor <;> intro h <;> linarith
  have h4 : Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) ↔
      r.im < ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) /
        (Real.sqrt P₂ * Real.sin θ)) * r.re := by
    rw [← sub_neg, normSq_sub_tf_sub_ft, div_mul_eq_mul_div, lt_div_iff₀' hden]
    constructor <;> intro h <;> linarith
  rw [h1, h3, h4, h2]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hy, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hy⟩
  · rintro (hx | ⟨hx, hy⟩)
    · by_cases hy0 : 0 < (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) * r.re +
          Real.sqrt P₂ * Real.sin θ * r.im
      · exact Or.inl ⟨hx, hy0⟩
      · push Not at hy0
        have hx0 : 0 < r.re := lt_of_le_of_lt (mul_nonneg hs₂.le hcos) hx
        have hdiag : (Real.sqrt P₂ * Real.cos θ - Real.sqrt P₁) * r.re +
            Real.sqrt P₂ * Real.sin θ * r.im < 0 := by nlinarith
        have hy' : r.im < ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) /
            (Real.sqrt P₂ * Real.sin θ)) * r.re := by
          rw [div_mul_eq_mul_div, lt_div_iff₀' hden]
          linarith
        have hx' : -Real.sqrt P₂ * Real.cos θ < r.re := by nlinarith
        exact Or.inr ⟨hy', hx'⟩
    · exact Or.inr ⟨hy, hx⟩

/-- High-SNR Voronoi decision region at $\theta = 0$ when $P_1 < P_2$: bounded by the three
vertical lines $x = -\sqrt{P_2}$, $x = 0$, and $x = \sqrt{P_2}$ (Section V-B). -/
theorem mem_highSNRDecisionRegion1_zero_iff_of_lt {P₁ P₂ : ℝ}
    (hP₁ : 0 < P₁) (hP₁₂ : P₁ < P₂) (r : ℂ) :
    r ∈ highSNRDecisionRegion1 P₁ P₂ 0 ↔
      (-Real.sqrt P₂ < r.re ∧ r.re < 0) ∨ Real.sqrt P₂ < r.re := by
  rw [mem_highSNRDecisionRegion1, min_lt_min_iff]
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr hP₁
  have hs₂ : 0 < Real.sqrt P₂ := Real.sqrt_pos.mpr (hP₁.trans hP₁₂)
  have hs₁₂ : Real.sqrt P₁ < Real.sqrt P₂ := Real.sqrt_lt_sqrt hP₁.le hP₁₂
  have h1 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false true) ↔ Real.sqrt P₂ < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ft, Real.cos_zero, mul_one]
    constructor <;> intro h <;> nlinarith
  have h2 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false false) ↔ -Real.sqrt P₂ < r.re := by
    rw [← sub_neg, normSq_sub_tf_sub_ff, Real.cos_zero, mul_one]
    constructor <;> intro h <;> nlinarith
  have h3 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false false) ↔ 0 < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ff, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_mul, add_zero]
    constructor <;> intro h <;> nlinarith
  have h4 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false true) ↔ r.re < 0 := by
    rw [← sub_neg, normSq_sub_tf_sub_ft, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_mul, add_zero]
    constructor <;> intro h <;> nlinarith
  rw [h1, h3, h4, h2]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx0, hx2⟩)
    · exact Or.inr hx
    · exact Or.inl ⟨hx2, hx0⟩
  · rintro (⟨hx2, hx0⟩ | hx)
    · exact Or.inr ⟨hx0, hx2⟩
    · exact Or.inl ⟨hx, hs₂.trans hx⟩

/-- High-SNR Voronoi decision region at $\theta = 0$ when $P_2 < P_1$: single vertical line
$x = 0$, i.e., the right open half-plane $\mathrm{Re}(r) > 0$. -/
theorem mem_highSNRDecisionRegion1_zero_iff_of_gt {P₁ P₂ : ℝ}
    (hP₂ : 0 < P₂) (hP₂₁ : P₂ < P₁) (r : ℂ) :
    r ∈ highSNRDecisionRegion1 P₁ P₂ 0 ↔ 0 < r.re := by
  rw [mem_highSNRDecisionRegion1, min_lt_min_iff]
  have hs₂ : 0 < Real.sqrt P₂ := Real.sqrt_pos.mpr hP₂
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr (hP₂.trans hP₂₁)
  have hs₂₁ : Real.sqrt P₂ < Real.sqrt P₁ := Real.sqrt_lt_sqrt hP₂.le hP₂₁
  have h1 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false true) ↔ Real.sqrt P₂ < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ft, Real.cos_zero, mul_one]
    constructor <;> intro h <;> nlinarith
  have h2 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false false) ↔ -Real.sqrt P₂ < r.re := by
    rw [← sub_neg, normSq_sub_tf_sub_ff, Real.cos_zero, mul_one]
    constructor <;> intro h <;> nlinarith
  have h3 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false false) ↔ 0 < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ff, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_mul, add_zero]
    constructor <;> intro h <;> nlinarith
  have h4 : Complex.normSq (r - combinedSymbol P₁ P₂ 0 true false) <
      Complex.normSq (r - combinedSymbol P₁ P₂ 0 false true) ↔ 0 < r.re := by
    rw [← sub_neg, normSq_sub_tf_sub_ft, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_mul, add_zero]
    constructor <;> intro h <;> nlinarith
  rw [h1, h3, h4, h2]
  constructor
  · rintro (⟨_, hx0⟩ | ⟨hx0, _⟩) <;> exact hx0
  · intro hx0
    exact Or.inr ⟨hx0, by linarith⟩

/-- High-SNR Voronoi decision region at $\theta = 0$ when $P_1 = P_2 > 0$: because
$a_{10}(0) = a_{01}(0) = 0$ and $a_{11}(0) = 2\sqrt{P_1}$, the Voronoi region for $X_1 = 1$
reduces to the half-plane $\mathrm{Re}(r) > \sqrt{P_1}$. -/
theorem mem_highSNRDecisionRegion1_zero_iff_of_eq {P₁ : ℝ} (hP₁ : 0 < P₁) (r : ℂ) :
    r ∈ highSNRDecisionRegion1 P₁ P₁ 0 ↔ Real.sqrt P₁ < r.re := by
  rw [mem_highSNRDecisionRegion1, min_lt_min_iff]
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr hP₁
  have h1 : Complex.normSq (r - combinedSymbol P₁ P₁ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₁ 0 false true) ↔ Real.sqrt P₁ < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ft, Real.cos_zero, mul_one]
    constructor <;> intro h <;> nlinarith
  have h3 : Complex.normSq (r - combinedSymbol P₁ P₁ 0 true true) <
      Complex.normSq (r - combinedSymbol P₁ P₁ 0 false false) ↔ 0 < r.re := by
    rw [← sub_neg, normSq_sub_tt_sub_ff, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      zero_mul, add_zero]
    constructor <;> intro h <;> nlinarith
  have h4 : Complex.normSq (r - combinedSymbol P₁ P₁ 0 true false) <
      Complex.normSq (r - combinedSymbol P₁ P₁ 0 false true) ↔ False := by
    rw [← sub_neg, normSq_sub_tf_sub_ft, Real.cos_zero, Real.sin_zero]
    simp
  rw [h1, h3, h4]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hfalse, _⟩)
    · exact hx
    · exact False.elim hfalse
  · intro hx
    exact Or.inl ⟨hx, hs₁.trans hx⟩

/-! ### Pointwise High-SNR Convergence of ML Decision Regions -/

private lemma condReceivedDensity_sub_eq {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hN₀ : 0 < N₀) (θ : ℝ) (r : ℂ) :
    condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r -
      condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r =
      (Real.pi * N₀)⁻¹ *
        ((1 - ε₁ - ε₂) *
          (Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) / N₀) -
            Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) / N₀)) +
         (ε₂ - ε₁) *
          (Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) / N₀) -
            Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) / N₀))) := by
  have _ := hN₀
  simp only [condReceivedDensity_def, Fintype.sum_bool, ← mul_sub]
  congr 1
  have hp11 := condSymbolProb_true_true_sub ε₁ ε₂
  have hp10 := condSymbolProb_true_false_sub ε₁ ε₂
  have hp00 : condSymbolProb ε₁ ε₂ false false true - condSymbolProb ε₁ ε₂ false false false =
      -(1 - ε₁ - ε₂) := by simp [condSymbolProb_def]; ring
  have hp01 : condSymbolProb ε₁ ε₂ false true true - condSymbolProb ε₁ ε₂ false true false =
      -(ε₂ - ε₁) := by simp [condSymbolProb_def]; ring
  calc
    (condSymbolProb ε₁ ε₂ true true true *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) / N₀) +
      condSymbolProb ε₁ ε₂ true false true *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) / N₀) +
      (condSymbolProb ε₁ ε₂ false true true *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) / N₀) +
       condSymbolProb ε₁ ε₂ false false true *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) / N₀))) -
    (condSymbolProb ε₁ ε₂ true true false *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) / N₀) +
      condSymbolProb ε₁ ε₂ true false false *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) / N₀) +
      (condSymbolProb ε₁ ε₂ false true false *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) / N₀) +
       condSymbolProb ε₁ ε₂ false false false *
        Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) / N₀)))
      = (condSymbolProb ε₁ ε₂ true true true - condSymbolProb ε₁ ε₂ true true false) *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true true) / N₀) +
        (condSymbolProb ε₁ ε₂ false false true - condSymbolProb ε₁ ε₂ false false false) *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false false) / N₀) +
        (condSymbolProb ε₁ ε₂ true false true - condSymbolProb ε₁ ε₂ true false false) *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ true false) / N₀) +
        (condSymbolProb ε₁ ε₂ false true true - condSymbolProb ε₁ ε₂ false true false) *
          Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ false true) / N₀) := by ring
    _ = _ := by rw [hp11, hp00, hp10, hp01]; ring

private lemma tendsto_exp_neg_div_nhdsGT_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N₀ ↦ Real.exp (-δ / N₀)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hneg : Tendsto (fun N₀ ↦ (-δ) * N₀⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_inv_nhdsGT_zero
  have hfun : (fun N₀ ↦ Real.exp (-δ / N₀)) = fun N₀ ↦ Real.exp ((-δ) * N₀⁻¹) := by
    funext N₀; rw [div_eq_mul_inv]
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp hneg

/-- Every interior point of the high-SNR Voronoi region $\mathcal{D}_{1,\mathrm{Voronoi}}(\theta)$
eventually belongs to the ML decoding region $\mathcal{D}_1(\theta)$ as $N_0 \to 0^+$. -/
theorem eventually_mem_decisionRegion1_of_mem_highSNR {ε₁ ε₂ P₁ P₂ θ : ℝ}
    (_hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) {r : ℂ}
    (hr : r ∈ highSNRDecisionRegion1 P₁ P₂ θ) :
    ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0), r ∈ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [mem_highSNRDecisionRegion1] at hr
  set d₁₁ := Complex.normSq (r - combinedSymbol P₁ P₂ θ true true)
  set d₁₀ := Complex.normSq (r - combinedSymbol P₁ P₂ θ true false)
  set d₀₁ := Complex.normSq (r - combinedSymbol P₁ P₂ θ false true)
  set d₀₀ := Complex.normSq (r - combinedSymbol P₁ P₂ θ false false)
  set M₁ := min d₁₁ d₁₀
  set M₀ := min d₀₁ d₀₀
  have hδ : 0 < M₀ - M₁ := sub_pos.mpr hr
  set w₁ := 1 - ε₁ - ε₂
  set w₂ := ε₂ - ε₁
  have hw₁ : 0 < w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 < w₂ := sub_pos.mpr hε₁₂
  set wmin := min w₁ w₂
  set wsum := w₁ + w₂
  have hwmin : 0 < wmin := lt_min hw₁ hw₂
  have hexp_lim := tendsto_exp_neg_div_nhdsGT_zero hδ
  have hev : ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0),
      wsum * Real.exp (-(M₀ - M₁) / N₀) < wmin :=
    (tendsto_const_nhds.mul hexp_lim).eventually (gt_mem_nhds (by simpa using hwmin))
  filter_upwards [self_mem_nhdsWithin, hev] with N₀ hN₀ hsmall
  rw [decisionRegion1_def, Set.mem_ofPred_eq, mlDecode_def, decide_eq_true_iff, ← sub_pos,
    condReceivedDensity_sub_eq hN₀]
  have hpiN : 0 < (Real.pi * N₀)⁻¹ := inv_pos.mpr (mul_pos Real.pi_pos hN₀)
  rw [mul_pos_iff_of_pos_left hpiN]
  have hpos_ge : wmin * Real.exp (-M₁ / N₀) ≤
      w₁ * Real.exp (-d₁₁ / N₀) + w₂ * Real.exp (-d₁₀ / N₀) := by
    rcases le_total d₁₁ d₁₀ with hle | hle
    · have hM₁ : M₁ = d₁₁ := min_eq_left hle
      rw [hM₁]
      have h1 : wmin * Real.exp (-d₁₁ / N₀) ≤ w₁ * Real.exp (-d₁₁ / N₀) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      have h2 : 0 ≤ w₂ * Real.exp (-d₁₀ / N₀) := mul_nonneg hw₂.le (Real.exp_pos _).le
      linarith
    · have hM₁ : M₁ = d₁₀ := min_eq_right hle
      rw [hM₁]
      have h1 : 0 ≤ w₁ * Real.exp (-d₁₁ / N₀) := mul_nonneg hw₁.le (Real.exp_pos _).le
      have h2 : wmin * Real.exp (-d₁₀ / N₀) ≤ w₂ * Real.exp (-d₁₀ / N₀) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      linarith
  have hneg_le :
      w₁ * Real.exp (-d₀₀ / N₀) + w₂ * Real.exp (-d₀₁ / N₀) ≤
        wsum * Real.exp (-M₀ / N₀) := by
    have hd₀₀ : -d₀₀ / N₀ ≤ -M₀ / N₀ :=
      div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) hN₀.le
    have hd₀₁ : -d₀₁ / N₀ ≤ -M₀ / N₀ :=
      div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) hN₀.le
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd₀₀) hw₁.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd₀₁) hw₂.le
    dsimp [wsum]
    linarith
  have hfactor :
      wsum * Real.exp (-M₀ / N₀) =
        (wsum * Real.exp (-(M₀ - M₁) / N₀)) * Real.exp (-M₁ / N₀) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hstrict : wsum * Real.exp (-M₀ / N₀) < wmin * Real.exp (-M₁ / N₀) := by
    rw [hfactor]
    exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
  dsimp only [w₁, w₂, d₁₁, d₁₀, d₀₁, d₀₀] at hpos_ge hneg_le hstrict ⊢
  linarith

/-- Every point strictly closer to $\{a_{01}(\theta), a_{00}(\theta)\}$ than to
$\{a_{11}(\theta), a_{10}(\theta)\}$ is eventually excluded from $\mathcal{D}_1(\theta)$ as
$N_0 \to 0^+$. -/
theorem eventually_notMem_decisionRegion1_of_lt {ε₁ ε₂ P₁ P₂ θ : ℝ}
    (_hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) {r : ℂ}
    (hr : min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
              (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false)) <
          min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
              (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false))) :
    ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0), r ∉ decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ := by
  set d₁₁ := Complex.normSq (r - combinedSymbol P₁ P₂ θ true true)
  set d₁₀ := Complex.normSq (r - combinedSymbol P₁ P₂ θ true false)
  set d₀₁ := Complex.normSq (r - combinedSymbol P₁ P₂ θ false true)
  set d₀₀ := Complex.normSq (r - combinedSymbol P₁ P₂ θ false false)
  set M₁ := min d₁₁ d₁₀
  set M₀ := min d₀₁ d₀₀
  have hδ : 0 < M₁ - M₀ := sub_pos.mpr hr
  set w₁ := 1 - ε₁ - ε₂
  set w₂ := ε₂ - ε₁
  have hw₁ : 0 < w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 < w₂ := sub_pos.mpr hε₁₂
  set wmin := min w₁ w₂
  set wsum := w₁ + w₂
  have hwmin : 0 < wmin := lt_min hw₁ hw₂
  have hexp_lim := tendsto_exp_neg_div_nhdsGT_zero hδ
  have hev : ∀ᶠ N₀ in nhdsWithin 0 (Ioi 0),
      wsum * Real.exp (-(M₁ - M₀) / N₀) < wmin :=
    (tendsto_const_nhds.mul hexp_lim).eventually (gt_mem_nhds (by simpa using hwmin))
  filter_upwards [self_mem_nhdsWithin, hev] with N₀ hN₀ hsmall
  rw [decisionRegion1_def, Set.mem_ofPred_eq, mlDecode_def, decide_eq_true_iff, not_lt,
    ← sub_nonpos, condReceivedDensity_sub_eq hN₀]
  have hpiN : 0 < (Real.pi * N₀)⁻¹ := inv_pos.mpr (mul_pos Real.pi_pos hN₀)
  refine mul_nonpos_of_nonneg_of_nonpos hpiN.le ?_
  have hneg_ge : wmin * Real.exp (-M₀ / N₀) ≤
      w₁ * Real.exp (-d₀₀ / N₀) + w₂ * Real.exp (-d₀₁ / N₀) := by
    rcases le_total d₀₁ d₀₀ with hle | hle
    · have hM₀ : M₀ = d₀₁ := min_eq_left hle
      rw [hM₀]
      have h1 : 0 ≤ w₁ * Real.exp (-d₀₀ / N₀) := mul_nonneg hw₁.le (Real.exp_pos _).le
      have h2 : wmin * Real.exp (-d₀₁ / N₀) ≤ w₂ * Real.exp (-d₀₁ / N₀) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      linarith
    · have hM₀ : M₀ = d₀₀ := min_eq_right hle
      rw [hM₀]
      have h1 : wmin * Real.exp (-d₀₀ / N₀) ≤ w₁ * Real.exp (-d₀₀ / N₀) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      have h2 : 0 ≤ w₂ * Real.exp (-d₀₁ / N₀) := mul_nonneg hw₂.le (Real.exp_pos _).le
      linarith
  have hpos_le :
      w₁ * Real.exp (-d₁₁ / N₀) + w₂ * Real.exp (-d₁₀ / N₀) ≤
        wsum * Real.exp (-M₁ / N₀) := by
    have hd₁₁ : -d₁₁ / N₀ ≤ -M₁ / N₀ :=
      div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) hN₀.le
    have hd₁₀ : -d₁₀ / N₀ ≤ -M₁ / N₀ :=
      div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) hN₀.le
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd₁₁) hw₁.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd₁₀) hw₂.le
    dsimp [wsum]
    linarith
  have hfactor :
      wsum * Real.exp (-M₁ / N₀) =
        (wsum * Real.exp (-(M₁ - M₀) / N₀)) * Real.exp (-M₀ / N₀) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hstrict : wsum * Real.exp (-M₁ / N₀) < wmin * Real.exp (-M₀ / N₀) := by
    rw [hfactor]
    exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
  dsimp only [w₁, w₂, d₁₁, d₁₀, d₀₁, d₀₀] at hneg_ge hpos_le hstrict ⊢
  linarith

/-! ### Asymptotic Optimality and $P_1 = P_2, \theta = 0$ Counterexample (Section V-B) -/

private def toComplex (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

private lemma measurable_toComplex : Measurable toComplex := by
  have hcont : Continuous toComplex := by
    have heq : toComplex = fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [toComplex]
    rw [heq]
    fun_prop
  exact hcont.measurable

private lemma isProbabilityMeasure_complexGaussianNoise (N₀ : ℝ) :
    IsProbabilityMeasure (complexGaussianNoise N₀) := by
  rw [complexGaussianNoise_def]
  have hdef : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = toComplex := rfl
  rw [hdef]
  exact (Measure.isProbabilityMeasure_map_iff measurable_toComplex.aemeasurable).mpr inferInstance

private lemma map_neg_I_mul_complexGaussianNoise (N₀ : ℝ) :
    Measure.map (fun z : ℂ ↦ -Complex.I * z) (complexGaussianNoise N₀) =
      complexGaussianNoise N₀ := by
  have hdef : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = toComplex := rfl
  rw [complexGaussianNoise_def, hdef, Measure.map_map
    (measurable_const_mul (-Complex.I)) measurable_toComplex]
  have hswap : ((fun z : ℂ ↦ -Complex.I * z) ∘ toComplex) =
      toComplex ∘ (fun p : ℝ × ℝ ↦ (p.2, -p.1)) := by
    funext p; apply Complex.ext <;> simp [toComplex]
  rw [hswap, ← Measure.map_map (g := toComplex) (f := fun p : ℝ × ℝ ↦ (p.2, -p.1))
    measurable_toComplex (measurable_snd.prodMk measurable_fst.neg)]
  congr 1
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, -p.1))
      ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀)))
      ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))) := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀)))
        ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))) :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2))
        ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀)))
        ((gaussianReal 0 (halfNoiseVar N₀)).prod (gaussianReal 0 (halfNoiseVar N₀))) :=
      (MeasurePreserving.id _).prod (by
        have hneg : Measure.map Neg.neg (gaussianReal (0 : ℝ) (halfNoiseVar N₀)) =
            gaussianReal (-0) (halfNoiseVar N₀) := gaussianReal_map_neg
        rw [neg_zero] at hneg
        exact ⟨measurable_neg, hneg⟩)
    exact h2.comp h1
  exact hmp.map_eq

private lemma complexGaussianNoise_real_norm_ge_le {N₀ δ : ℝ} (hN₀ : 0 < N₀) (hδ : 0 < δ) :
    (complexGaussianNoise N₀).real {z : ℂ | δ ≤ ‖z‖} ≤
      4 * qFunction ((δ / 3) / noiseStdDev N₀) := by
  have := isProbabilityMeasure_complexGaussianNoise N₀
  set S₁ := {z : ℂ | ((δ / 3 : ℂ) + z).re ≤ 0}
  set S₂ := {z : ℂ | 0 < (-(δ / 3 : ℂ) + z).re}
  set S₃ := {z : ℂ | ((δ / 3 : ℂ) + (-Complex.I * z)).re ≤ 0}
  set S₄ := {z : ℂ | 0 < (-(δ / 3 : ℂ) + (-Complex.I * z)).re}
  have hsub : {z : ℂ | δ ≤ ‖z‖} ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hnsq : δ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
      have h1 : δ ^ 2 ≤ ‖z‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_of_nonneg (norm_nonneg z)]; exact hz)
      have h2 : ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
      rw [h2, Complex.normSq_apply] at h1
      linarith [sq z.re, sq z.im]
    by_cases hre : δ / 3 < |z.re|
    · rcases lt_abs.mp hre with hpos | hneg
      · left; left; right
        simp [S₂]; linarith
      · left; left; left
        simp [S₁]; linarith
    · push Not at hre
      have hre_sq : z.re ^ 2 ≤ (δ / 3) ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
      have him_sq : (δ / 3) ^ 2 < z.im ^ 2 := by nlinarith
      have him : δ / 3 < |z.im| := by nlinarith [abs_nonneg z.im, sq_abs z.im]
      rcases lt_abs.mp him with hpos | hneg
      · right
        simp [S₄]; linarith
      · left; right
        simp [S₃]; linarith
  have h1 : (complexGaussianNoise N₀).real S₁ = qFunction ((δ / 3) / noiseStdDev N₀) := by
    simpa [S₁] using real_complexGaussianNoise_re_le hN₀ (δ / 3 : ℂ)
  have h2 : (complexGaussianNoise N₀).real S₂ = qFunction ((δ / 3) / noiseStdDev N₀) := by
    simpa [S₂] using real_complexGaussianNoise_re_gt hN₀ (-(δ / 3 : ℂ))
  have h3 : (complexGaussianNoise N₀).real S₃ = qFunction ((δ / 3) / noiseStdDev N₀) := by
    have hmeasS : MeasurableSet S₁ :=
      (isClosed_le (Complex.continuous_re.comp (continuous_const.add continuous_id))
        continuous_const).measurableSet
    calc
      (complexGaussianNoise N₀).real S₃
        = (complexGaussianNoise N₀).real ((fun z : ℂ ↦ -Complex.I * z) ⁻¹' S₁) := rfl
      _ = (Measure.map (fun z : ℂ ↦ -Complex.I * z) (complexGaussianNoise N₀)).real S₁ := by
          rw [map_measureReal_apply (measurable_const_mul (-Complex.I)) hmeasS]
      _ = (complexGaussianNoise N₀).real S₁ := by rw [map_neg_I_mul_complexGaussianNoise]
      _ = qFunction ((δ / 3) / noiseStdDev N₀) := h1
  have h4 : (complexGaussianNoise N₀).real S₄ = qFunction ((δ / 3) / noiseStdDev N₀) := by
    have hmeasS : MeasurableSet S₂ :=
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_const.add continuous_id))).measurableSet
    calc
      (complexGaussianNoise N₀).real S₄
        = (complexGaussianNoise N₀).real ((fun z : ℂ ↦ -Complex.I * z) ⁻¹' S₂) := rfl
      _ = (Measure.map (fun z : ℂ ↦ -Complex.I * z) (complexGaussianNoise N₀)).real S₂ := by
          rw [map_measureReal_apply (measurable_const_mul (-Complex.I)) hmeasS]
      _ = (complexGaussianNoise N₀).real S₂ := by rw [map_neg_I_mul_complexGaussianNoise]
      _ = qFunction ((δ / 3) / noiseStdDev N₀) := h2
  have hunion_le : (complexGaussianNoise N₀).real (S₁ ∪ S₂ ∪ S₃ ∪ S₄) ≤
      (complexGaussianNoise N₀).real S₁ + (complexGaussianNoise N₀).real S₂ +
        (complexGaussianNoise N₀).real S₃ + (complexGaussianNoise N₀).real S₄ := by
    have u1 := measureReal_union_le (μ := complexGaussianNoise N₀) (S₁ ∪ S₂ ∪ S₃) S₄
    have u2 := measureReal_union_le (μ := complexGaussianNoise N₀) (S₁ ∪ S₂) S₃
    have u3 := measureReal_union_le (μ := complexGaussianNoise N₀) S₁ S₂
    linarith
  calc
    (complexGaussianNoise N₀).real {z : ℂ | δ ≤ ‖z‖}
      ≤ (complexGaussianNoise N₀).real (S₁ ∪ S₂ ∪ S₃ ∪ S₄) := measureReal_mono hsub
    _ ≤ (complexGaussianNoise N₀).real S₁ + (complexGaussianNoise N₀).real S₂ +
          (complexGaussianNoise N₀).real S₃ + (complexGaussianNoise N₀).real S₄ := hunion_le
    _ = 4 * qFunction ((δ / 3) / noiseStdDev N₀) := by linarith

private lemma measurableSet_highSNRDecisionRegion1 (P₁ P₂ θ : ℝ) :
    MeasurableSet (highSNRDecisionRegion1 P₁ P₂ θ) := by
  rw [highSNRDecisionRegion1_def]
  have hcont_lhs : Continuous (fun r : ℂ ↦
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false))) := by
    fun_prop
  have hcont_rhs : Continuous (fun r : ℂ ↦
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false))) := by
    fun_prop
  exact (isOpen_lt hcont_lhs hcont_rhs).measurableSet

private lemma isOpen_highSNRDecisionRegion1 (P₁ P₂ θ : ℝ) :
    IsOpen (highSNRDecisionRegion1 P₁ P₂ θ) := by
  rw [highSNRDecisionRegion1_def]
  have hcont_lhs : Continuous (fun r : ℂ ↦
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false))) := by
    fun_prop
  have hcont_rhs : Continuous (fun r : ℂ ↦
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false))) := by
    fun_prop
  exact isOpen_lt hcont_lhs hcont_rhs

private lemma combinedSymbol_ne_of_ne {P₁ P₂ θ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hne : θ ∈ Ioc 0 (Real.pi / 2) ∨ P₁ ≠ P₂) :
    combinedSymbol P₁ P₂ θ true true ≠ combinedSymbol P₁ P₂ θ false true ∧
    combinedSymbol P₁ P₂ θ true true ≠ combinedSymbol P₁ P₂ θ false false ∧
    combinedSymbol P₁ P₂ θ true false ≠ combinedSymbol P₁ P₂ θ false true ∧
    combinedSymbol P₁ P₂ θ true false ≠ combinedSymbol P₁ P₂ θ false false := by
  have hs₁ : 0 < Real.sqrt P₁ := Real.sqrt_pos.mpr hP₁
  have hs₂ : 0 < Real.sqrt P₂ := Real.sqrt_pos.mpr hP₂
  have h1 : combinedSymbol P₁ P₂ θ true true ≠ combinedSymbol P₁ P₂ θ false true := by
    intro h
    have hre := congrArg Complex.re h
    simp only [combinedSymbol_true_true_re, combinedSymbol_false_true_re] at hre
    linarith
  have h4 : combinedSymbol P₁ P₂ θ true false ≠ combinedSymbol P₁ P₂ θ false false := by
    intro h
    have hre := congrArg Complex.re h
    simp only [combinedSymbol_true_false_re, combinedSymbol_false_false_re] at hre
    linarith
  have h2 : combinedSymbol P₁ P₂ θ true true ≠ combinedSymbol P₁ P₂ θ false false := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [combinedSymbol_true_true_re, combinedSymbol_false_false_re,
      combinedSymbol_true_true_im, combinedSymbol_false_false_im] at hre him
    have hsin0 : Real.sin θ = 0 := by nlinarith
    have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hsin0] at this
      linarith
    rcases sq_eq_one_iff.mp hcos_sq with hc1 | hcm1
    · rw [hc1] at hre; linarith
    · rcases hne with hθ | hPne
      · have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
        linarith
      · rw [hcm1] at hre
        have hsq_eq : Real.sqrt P₁ = Real.sqrt P₂ := by linarith
        exact hPne ((Real.sqrt_inj hP₁.le hP₂.le).mp hsq_eq)
  have h3 : combinedSymbol P₁ P₂ θ true false ≠ combinedSymbol P₁ P₂ θ false true := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [combinedSymbol_true_false_re, combinedSymbol_false_true_re,
      combinedSymbol_true_false_im, combinedSymbol_false_true_im] at hre him
    have hsin0 : Real.sin θ = 0 := by nlinarith
    have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hsin0] at this
      linarith
    rcases sq_eq_one_iff.mp hcos_sq with hc1 | hcm1
    · rw [hc1] at hre
      have hsq_eq : Real.sqrt P₁ = Real.sqrt P₂ := by linarith
      rcases hne with hθ | hPne
      · have hsin_pos : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
        linarith
      · exact hPne ((Real.sqrt_inj hP₁.le hP₂.le).mp hsq_eq)
    · rw [hcm1] at hre; linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Asymptotic optimality for fixed $\theta$: whenever $\theta \in (0, \pi/2]$ or $P_1 \ne P_2$,
the four constellation points are pairwise separated between $X_1 = 1$ and $X_1 = 0$, so
$\lim_{N_0 \to 0^+} P_e(\theta) = \epsilon_1$ (Section V-B of `arXiv:2305.19462v1`). -/
theorem tendsto_mlErrorProb_nhdsGT_zero_of_ne {ε₁ ε₂ P₁ P₂ θ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hne : θ ∈ Ioc 0 (Real.pi / 2) ∨ P₁ ≠ P₂) :
    Tendsto (fun N₀ ↦ mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ) (nhdsWithin 0 (Ioi 0)) (nhds ε₁) := by
  set V₁ := highSNRDecisionRegion1 P₁ P₂ θ
  set V₀ : Set ℂ :=
    {r : ℂ |
      min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
          (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false)) <
        min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
            (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false))}
  have hV₁_open : IsOpen V₁ := isOpen_highSNRDecisionRegion1 P₁ P₂ θ
  have hV₀_open : IsOpen V₀ := by
    have hcont_lhs : Continuous (fun r : ℂ ↦
        min (Complex.normSq (r - combinedSymbol P₁ P₂ θ false true))
            (Complex.normSq (r - combinedSymbol P₁ P₂ θ false false))) := by
      fun_prop
    have hcont_rhs : Continuous (fun r : ℂ ↦
        min (Complex.normSq (r - combinedSymbol P₁ P₂ θ true true))
            (Complex.normSq (r - combinedSymbol P₁ P₂ θ true false))) := by
      fun_prop
    exact isOpen_lt hcont_lhs hcont_rhs
  have hV₀_sub : V₀ ⊆ V₁ᶜ := by
    intro r hr0 hr1
    rw [mem_highSNRDecisionRegion1] at hr1
    exact lt_asymm hr0 hr1
  obtain ⟨h11_01, h11_00, h10_01, h10_00⟩ := combinedSymbol_ne_of_ne hP₁ hP₂ hne
  have ha11 : combinedSymbol P₁ P₂ θ true true ∈ V₁ := by
    rw [mem_highSNRDecisionRegion1, sub_self, Complex.normSq_zero,
      min_eq_left (Complex.normSq_nonneg _)]
    exact lt_min (Complex.normSq_pos.mpr (sub_ne_zero.mpr h11_01))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr h11_00))
  have ha10 : combinedSymbol P₁ P₂ θ true false ∈ V₁ := by
    rw [mem_highSNRDecisionRegion1, sub_self, Complex.normSq_zero,
      min_eq_right (Complex.normSq_nonneg _)]
    exact lt_min (Complex.normSq_pos.mpr (sub_ne_zero.mpr h10_01))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr h10_00))
  have ha01 : combinedSymbol P₁ P₂ θ false true ∈ V₀ := by
    change min _ _ < min _ _
    rw [sub_self, Complex.normSq_zero, min_eq_left (Complex.normSq_nonneg _)]
    exact lt_min (Complex.normSq_pos.mpr (sub_ne_zero.mpr h11_01.symm))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr h10_01.symm))
  have ha00 : combinedSymbol P₁ P₂ θ false false ∈ V₀ := by
    change min _ _ < min _ _
    rw [sub_self, Complex.normSq_zero, min_eq_right (Complex.normSq_nonneg _)]
    exact lt_min (Complex.normSq_pos.mpr (sub_ne_zero.mpr h11_00.symm))
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr h10_00.symm))
  obtain ⟨δ₁₁, hδ₁₁, hball11⟩ := Metric.isOpen_iff.mp hV₁_open _ ha11
  obtain ⟨δ₁₀, hδ₁₀, hball10⟩ := Metric.isOpen_iff.mp hV₁_open _ ha10
  obtain ⟨δ₀₁, hδ₀₁, hball01⟩ := Metric.isOpen_iff.mp hV₀_open _ ha01
  obtain ⟨δ₀₀, hδ₀₀, hball00⟩ := Metric.isOpen_iff.mp hV₀_open _ ha00
  have hprob_nn : ∀ l m i : Bool, 0 ≤ condSymbolProb ε₁ ε₂ l m i := by
    intro l m i
    cases l <;> cases m <;> cases i <;> simp only [condSymbolProb_def] <;>
      exact mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have hprob_le1 : ∀ l m i : Bool, condSymbolProb ε₁ ε₂ l m i ≤ 1 := by
    intro l m i
    cases l <;> cases m <;> cases i <;> simp only [condSymbolProb_def] <;>
      exact (mul_le_mul (by split_ifs <;> linarith) (by split_ifs <;> linarith)
        (by split_ifs <;> linarith) zero_le_one).trans_eq (one_mul 1)
  have hmeas_le1 : ∀ (N₀ : ℝ) (S : Set ℂ),
      IsProbabilityMeasure (complexGaussianNoise N₀) →
      (complexGaussianNoise N₀).real S ≤ 1 := by
    intro N₀ S _
    calc
      (complexGaussianNoise N₀).real S ≤ (complexGaussianNoise N₀).real univ :=
        measureReal_mono (subset_univ S)
      _ = 1 := by simp [measureReal_def]
  set ub : ℝ → ℝ := fun N₀ ↦
    ε₁ + 2 * qFunction ((δ₁₁ / 3) / noiseStdDev N₀) +
      2 * qFunction ((δ₁₀ / 3) / noiseStdDev N₀) +
      2 * qFunction ((δ₀₁ / 3) / noiseStdDev N₀) +
      2 * qFunction ((δ₀₀ / 3) / noiseStdDev N₀)
  have hub_lim : Tendsto ub (nhdsWithin 0 (Ioi 0)) (nhds ε₁) := by
    have q1 := tendsto_qFunction_const_div_noiseStdDev (show 0 < δ₁₁ / 3 by linarith)
    have q2 := tendsto_qFunction_const_div_noiseStdDev (show 0 < δ₁₀ / 3 by linarith)
    have q3 := tendsto_qFunction_const_div_noiseStdDev (show 0 < δ₀₁ / 3 by linarith)
    have q4 := tendsto_qFunction_const_div_noiseStdDev (show 0 < δ₀₀ / 3 by linarith)
    dsimp [ub]
    convert ((((tendsto_const_nhds.add (tendsto_const_nhds.mul q1)).add
      (tendsto_const_nhds.mul q2)).add (tendsto_const_nhds.mul q3)).add
      (tendsto_const_nhds.mul q4)) using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    exact eps1_le_mlErrorProb hε₁.le hε₁₂.le hε₂.le hN₀ θ
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    have hprobN := isProbabilityMeasure_complexGaussianNoise N₀
    have hml_le : mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ ≤ decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ V₁ :=
      mlErrorProb_le_decisionErrorProb hN₀ θ (measurableSet_highSNRDecisionRegion1 P₁ P₂ θ)
    have hesc11 : (complexGaussianNoise N₀).real
        {z : ℂ | combinedSymbol P₁ P₂ θ true true + z ∈ V₁ᶜ} ≤
        4 * qFunction ((δ₁₁ / 3) / noiseStdDev N₀) := by
      have hsub : {z : ℂ | combinedSymbol P₁ P₂ θ true true + z ∈ V₁ᶜ} ⊆
          {z : ℂ | δ₁₁ ≤ ‖z‖} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        by_contra hlt
        push Not at hlt
        have hmem : combinedSymbol P₁ P₂ θ true true + z ∈
            Metric.ball (combinedSymbol P₁ P₂ θ true true) δ₁₁ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hlt
        exact hz (hball11 hmem)
      exact (measureReal_mono hsub).trans (complexGaussianNoise_real_norm_ge_le hN₀ hδ₁₁)
    have hesc10 : (complexGaussianNoise N₀).real
        {z : ℂ | combinedSymbol P₁ P₂ θ true false + z ∈ V₁ᶜ} ≤
        4 * qFunction ((δ₁₀ / 3) / noiseStdDev N₀) := by
      have hsub : {z : ℂ | combinedSymbol P₁ P₂ θ true false + z ∈ V₁ᶜ} ⊆
          {z : ℂ | δ₁₀ ≤ ‖z‖} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        by_contra hlt
        push Not at hlt
        have hmem : combinedSymbol P₁ P₂ θ true false + z ∈
            Metric.ball (combinedSymbol P₁ P₂ θ true false) δ₁₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hlt
        exact hz (hball10 hmem)
      exact (measureReal_mono hsub).trans (complexGaussianNoise_real_norm_ge_le hN₀ hδ₁₀)
    have hesc01 : (complexGaussianNoise N₀).real
        {z : ℂ | combinedSymbol P₁ P₂ θ false true + z ∈ V₁} ≤
        4 * qFunction ((δ₀₁ / 3) / noiseStdDev N₀) := by
      have hsub : {z : ℂ | combinedSymbol P₁ P₂ θ false true + z ∈ V₁} ⊆
          {z : ℂ | δ₀₁ ≤ ‖z‖} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        by_contra hlt
        push Not at hlt
        have hmem : combinedSymbol P₁ P₂ θ false true + z ∈
            Metric.ball (combinedSymbol P₁ P₂ θ false true) δ₀₁ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hlt
        exact hV₀_sub (hball01 hmem) hz
      exact (measureReal_mono hsub).trans (complexGaussianNoise_real_norm_ge_le hN₀ hδ₀₁)
    have hesc00 : (complexGaussianNoise N₀).real
        {z : ℂ | combinedSymbol P₁ P₂ θ false false + z ∈ V₁} ≤
        4 * qFunction ((δ₀₀ / 3) / noiseStdDev N₀) := by
      have hsub : {z : ℂ | combinedSymbol P₁ P₂ θ false false + z ∈ V₁} ⊆
          {z : ℂ | δ₀₀ ≤ ‖z‖} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        by_contra hlt
        push Not at hlt
        have hmem : combinedSymbol P₁ P₂ θ false false + z ∈
            Metric.ball (combinedSymbol P₁ P₂ θ false false) δ₀₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hlt
        exact hV₀_sub (hball00 hmem) hz
      exact (measureReal_mono hsub).trans (complexGaussianNoise_real_norm_ge_le hN₀ hδ₀₀)
    have ht11 : condSymbolProb ε₁ ε₂ true true true *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ true true + z ∈ V₁ᶜ} ≤
        4 * qFunction ((δ₁₁ / 3) / noiseStdDev N₀) := by
      calc
        _ ≤ 1 * (4 * qFunction ((δ₁₁ / 3) / noiseStdDev N₀)) :=
          mul_le_mul (hprob_le1 true true true) hesc11 measureReal_nonneg zero_le_one
        _ = _ := one_mul _
    have ht10 : condSymbolProb ε₁ ε₂ true false true *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ true false + z ∈ V₁ᶜ} ≤
        4 * qFunction ((δ₁₀ / 3) / noiseStdDev N₀) := by
      calc
        _ ≤ 1 * (4 * qFunction ((δ₁₀ / 3) / noiseStdDev N₀)) :=
          mul_le_mul (hprob_le1 true false true) hesc10 measureReal_nonneg zero_le_one
        _ = _ := one_mul _
    have hf01 : condSymbolProb ε₁ ε₂ false true false *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ false true + z ∈ V₁} ≤
        4 * qFunction ((δ₀₁ / 3) / noiseStdDev N₀) := by
      calc
        _ ≤ 1 * (4 * qFunction ((δ₀₁ / 3) / noiseStdDev N₀)) :=
          mul_le_mul (hprob_le1 false true false) hesc01 measureReal_nonneg zero_le_one
        _ = _ := one_mul _
    have hf00 : condSymbolProb ε₁ ε₂ false false false *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ false false + z ∈ V₁} ≤
        4 * qFunction ((δ₀₀ / 3) / noiseStdDev N₀) := by
      calc
        _ ≤ 1 * (4 * qFunction ((δ₀₀ / 3) / noiseStdDev N₀)) :=
          mul_le_mul (hprob_le1 false false false) hesc00 measureReal_nonneg zero_le_one
        _ = _ := one_mul _
    have he01 : condSymbolProb ε₁ ε₂ false true true *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ false true + z ∈ V₁ᶜ} ≤
        ε₁ * (1 - ε₂) := by
      calc
        _ ≤ condSymbolProb ε₁ ε₂ false true true * 1 :=
          mul_le_mul_of_nonneg_left (hmeas_le1 N₀ _ hprobN) (hprob_nn false true true)
        _ = ε₁ * (1 - ε₂) := by simp [condSymbolProb_def]
    have he00 : condSymbolProb ε₁ ε₂ false false true *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ false false + z ∈ V₁ᶜ} ≤
        ε₁ * ε₂ := by
      calc
        _ ≤ condSymbolProb ε₁ ε₂ false false true * 1 :=
          mul_le_mul_of_nonneg_left (hmeas_le1 N₀ _ hprobN) (hprob_nn false false true)
        _ = ε₁ * ε₂ := by simp [condSymbolProb_def]
    have he11 : condSymbolProb ε₁ ε₂ true true false *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ true true + z ∈ V₁} ≤
        ε₁ * ε₂ := by
      calc
        _ ≤ condSymbolProb ε₁ ε₂ true true false * 1 :=
          mul_le_mul_of_nonneg_left (hmeas_le1 N₀ _ hprobN) (hprob_nn true true false)
        _ = ε₁ * ε₂ := by simp [condSymbolProb_def]
    have he10 : condSymbolProb ε₁ ε₂ true false false *
        (complexGaussianNoise N₀).real {z : ℂ | combinedSymbol P₁ P₂ θ true false + z ∈ V₁} ≤
        ε₁ * (1 - ε₂) := by
      calc
        _ ≤ condSymbolProb ε₁ ε₂ true false false * 1 :=
          mul_le_mul_of_nonneg_left (hmeas_le1 N₀ _ hprobN) (hprob_nn true false false)
        _ = ε₁ * (1 - ε₂) := by simp [condSymbolProb_def]
    have hdec : decisionErrorProb ε₁ ε₂ P₁ P₂ N₀ θ V₁ ≤ ub N₀ := by
      rw [decisionErrorProb_def, condDecisionErrorProb_def, condDecisionErrorProb_def]
      simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool]
      dsimp [ub]
      linarith
    exact hml_le.trans hdec

/-- Boundary counterexample at $P_1 = P_2 = P > 0$ and $\theta = 0$: because
$a_{10}(0) = a_{01}(0) = 0$, every measurable decision region $D_1 \subseteq \mathbb{C}$ incurs
average error probability at least $(\epsilon_1 + \epsilon_2)/2 > \epsilon_1$, refuting the
unrestricted $\theta = 0$ claim in Section V-B of `arXiv:2305.19462v1`. -/
theorem erratum_equalPower_zeroAngle_lowerBound {ε₁ ε₂ P N₀ : ℝ}
    (_hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2)
    (_hP : 0 < P) (_hN₀ : 0 < N₀) {D₁ : Set ℂ} (hD₁ : MeasurableSet D₁) :
    (ε₁ + ε₂) / 2 ≤ decisionErrorProb ε₁ ε₂ P P N₀ 0 D₁ ∧
      ε₁ < (ε₁ + ε₂) / 2 := by
  refine ⟨?_, by linarith⟩
  have := isProbabilityMeasure_complexGaussianNoise N₀
  rw [decisionErrorProb_def, condDecisionErrorProb_def, condDecisionErrorProb_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool]
  have ha10 : combinedSymbol P P 0 true false = 0 := by
    apply Complex.ext
    · simp [combinedSymbol_true_false_re]
    · simp [combinedSymbol_true_false_im]
  have ha01 : combinedSymbol P P 0 false true = 0 := by
    apply Complex.ext
    · simp [combinedSymbol_false_true_re]
    · simp [combinedSymbol_false_true_im]
  have hS10_D : {z : ℂ | combinedSymbol P P 0 true false + z ∈ D₁} = D₁ := by
    ext z; simp [ha10]
  have hS01_D : {z : ℂ | combinedSymbol P P 0 false true + z ∈ D₁} = D₁ := by
    ext z; simp [ha01]
  have hS10_Dc : {z : ℂ | combinedSymbol P P 0 true false + z ∈ D₁ᶜ} = D₁ᶜ := by
    ext z; simp [ha10]
  have hS01_Dc : {z : ℂ | combinedSymbol P P 0 false true + z ∈ D₁ᶜ} = D₁ᶜ := by
    ext z; simp [ha01]
  rw [hS10_D, hS01_D, hS10_Dc, hS01_Dc, probReal_compl_eq_one_sub hD₁]
  have hp10_0 : condSymbolProb ε₁ ε₂ true false false = ε₁ * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have hp01_0 : condSymbolProb ε₁ ε₂ false true false = (1 - ε₁) * ε₂ := by
    simp [condSymbolProb_def]
  have hp10_1 : condSymbolProb ε₁ ε₂ true false true = (1 - ε₁) * ε₂ := by
    simp [condSymbolProb_def]
  have hp01_1 : condSymbolProb ε₁ ε₂ false true true = ε₁ * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have hp11_0 : condSymbolProb ε₁ ε₂ true true false = ε₁ * ε₂ := by
    simp [condSymbolProb_def]
  have hp11_1 : condSymbolProb ε₁ ε₂ true true true = (1 - ε₁) * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have hp00_0 : condSymbolProb ε₁ ε₂ false false false = (1 - ε₁) * (1 - ε₂) := by
    simp [condSymbolProb_def]
  have hp00_1 : condSymbolProb ε₁ ε₂ false false true = ε₁ * ε₂ := by
    simp [condSymbolProb_def]
  rw [hp10_0, hp01_0, hp10_1, hp01_1, hp11_0, hp11_1, hp00_0, hp00_1]
  have hle_prod : ε₁ * ε₂ ≤ (1 - ε₁) * (1 - ε₂) := by nlinarith
  have h11_bound :
      ε₁ * ε₂ ≤
        ε₁ * ε₂ * (complexGaussianNoise N₀).real
          {z : ℂ | combinedSymbol P P 0 true true + z ∈ D₁} +
        (1 - ε₁) * (1 - ε₂) * (complexGaussianNoise N₀).real
          {z : ℂ | combinedSymbol P P 0 true true + z ∈ D₁ᶜ} := by
    set a := combinedSymbol P P 0 true true
    have hS0 : MeasurableSet {z : ℂ | a + z ∈ D₁ᶜ} := (measurable_const_add a) hD₁.compl
    have hunion : {z : ℂ | a + z ∈ D₁} ∪ {z : ℂ | a + z ∈ D₁ᶜ} = univ := by ext z; simp [em]
    have hdisj : Disjoint {z : ℂ | a + z ∈ D₁} {z : ℂ | a + z ∈ D₁ᶜ} := by
      rw [Set.disjoint_left]; intro z hz1 hz0; exact hz0 hz1
    have hsum1 : (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
        (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} = 1 := by
      rw [← measureReal_union hdisj hS0, hunion]
      simp [measureReal_def]
    have hq0_nn : 0 ≤ (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := measureReal_nonneg
    calc
      ε₁ * ε₂ = ε₁ * ε₂ * ((complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ}) := by rw [hsum1, mul_one]
      _ = ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := by ring
      _ ≤ ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          (1 - ε₁) * (1 - ε₂) * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} :=
        add_le_add_right (mul_le_mul_of_nonneg_right hle_prod hq0_nn) _
  have h00_bound :
      ε₁ * ε₂ ≤
        (1 - ε₁) * (1 - ε₂) * (complexGaussianNoise N₀).real
          {z : ℂ | combinedSymbol P P 0 false false + z ∈ D₁} +
        ε₁ * ε₂ * (complexGaussianNoise N₀).real
          {z : ℂ | combinedSymbol P P 0 false false + z ∈ D₁ᶜ} := by
    set a := combinedSymbol P P 0 false false
    have hS0 : MeasurableSet {z : ℂ | a + z ∈ D₁ᶜ} := (measurable_const_add a) hD₁.compl
    have hunion : {z : ℂ | a + z ∈ D₁} ∪ {z : ℂ | a + z ∈ D₁ᶜ} = univ := by ext z; simp [em]
    have hdisj : Disjoint {z : ℂ | a + z ∈ D₁} {z : ℂ | a + z ∈ D₁ᶜ} := by
      rw [Set.disjoint_left]; intro z hz1 hz0; exact hz0 hz1
    have hsum1 : (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
        (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} = 1 := by
      rw [← measureReal_union hdisj hS0, hunion]
      simp [measureReal_def]
    have hq1_nn : 0 ≤ (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} := measureReal_nonneg
    calc
      ε₁ * ε₂ = ε₁ * ε₂ * ((complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ}) := by rw [hsum1, mul_one]
      _ = ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} := by ring
      _ ≤ (1 - ε₁) * (1 - ε₂) * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁} +
          ε₁ * ε₂ * (complexGaussianNoise N₀).real {z : ℂ | a + z ∈ D₁ᶜ} :=
        add_le_add_left (mul_le_mul_of_nonneg_right hle_prod hq1_nn) _
  linarith

private lemma measurableSet_decisionRegion1_local (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    MeasurableSet (decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ) := by
  have hcont : ∀ i : Bool, Continuous (condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i) := by
    intro i
    have hfun : condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ i = fun r : ℂ ↦
        (Real.pi * N₀)⁻¹ *
          ∑ l : Bool, ∑ m : Bool,
            condSymbolProb ε₁ ε₂ l m i *
              Real.exp (-Complex.normSq (r - combinedSymbol P₁ P₂ θ l m) / N₀) := by
      funext r; exact condReceivedDensity_def ε₁ ε₂ P₁ P₂ N₀ θ i r
    rw [hfun]
    fun_prop
  have heq : decisionRegion1 ε₁ ε₂ P₁ P₂ N₀ θ =
      {r : ℂ | condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ false r <
        condReceivedDensity ε₁ ε₂ P₁ P₂ N₀ θ true r} := by
    ext r
    simp [decisionRegion1_def, mlDecode_def]
  rw [heq]
  exact (isOpen_lt (hcont false) (hcont true)).measurableSet

/-- Exact high-SNR limit at $P_1 = P_2 = P > 0$ and $\theta = 0$:
$\lim_{N_0 \to 0^+} P_e(0) = (\epsilon_1 + \epsilon_2)/2 > \epsilon_1$. -/
theorem erratum_equalPower_zeroAngle_tendsto {ε₁ ε₂ P : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP : 0 < P) :
    Tendsto (fun N₀ ↦ mlErrorProb ε₁ ε₂ P P N₀ 0)
      (nhdsWithin 0 (Ioi 0)) (nhds ((ε₁ + ε₂) / 2)) := by
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hq_lim := tendsto_qFunction_const_div_noiseStdDev (mul_pos two_pos hs)
  have hub_lim :
      Tendsto (fun N₀ ↦ ε₁ + (1 - ε₁ - ε₂) * qFunction ((2 * Real.sqrt P) / noiseStdDev N₀) +
        (ε₂ - ε₁) * (1 / 2)) (nhdsWithin 0 (Ioi 0)) (nhds ((ε₁ + ε₂) / 2)) := by
    convert (tendsto_const_nhds.add (tendsto_const_nhds.mul hq_lim)).add tendsto_const_nhds using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    rw [mlErrorProb_def]
    exact (erratum_equalPower_zeroAngle_lowerBound hε₁ hε₁₂ hε₂ hP hN₀
      (measurableSet_decisionRegion1_local ε₁ ε₂ P P N₀ 0)).1
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    have hle : mlErrorProb ε₁ ε₂ P P N₀ 0 ≤
        decisionErrorProb ε₁ ε₂ P P N₀ 0 planarDecisionRegion1 :=
      mlErrorProb_le_decisionErrorProb hN₀ 0 measurableSet_planarDecisionRegion1
    rw [decisionErrorProb_planarDecisionRegion1 ε₁ ε₂ P P hN₀ 0, planarErrorBound_def,
      Real.cos_zero, mul_one, sub_self, zero_div, qFunction_zero] at hle
    have h2 : Real.sqrt P + Real.sqrt P = 2 * Real.sqrt P := by ring
    rwa [h2] at hle

/-- Unconditional asymptotic optimality of the planar upper-bound angle
$\theta_{\mathrm{ub}}^* = \arccos(\min(\mathrm{pcf}, 1))$ across all $P_1, P_2 > 0$:
$\lim_{N_0 \to 0^+} \inf_{\theta \in [0, \pi/2]} P_e(\theta) = \epsilon_1$. -/
theorem tendsto_iInf_mlErrorProb_nhdsGT_zero {ε₁ ε₂ P₁ P₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Tendsto
      (fun N₀ ↦ ⨅ θ : Icc (0 : ℝ) (Real.pi / 2), mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ)
      (nhdsWithin 0 (Ioi 0)) (nhds ε₁) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_planarErrorBound_optimal_nhdsGT_zero hε₁ hε₁₂ hε₂ hP₁ hP₂) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    have : Nonempty (Icc (0 : ℝ) (Real.pi / 2)) := ⟨⟨0, left_mem_Icc.mpr (by positivity)⟩⟩
    exact le_ciInf fun ⟨θ, _⟩ ↦ eps1_le_mlErrorProb hε₁.le hε₁₂.le hε₂.le hN₀ θ
  · filter_upwards [self_mem_nhdsWithin] with N₀ hN₀
    have hbdd : BddBelow
        (range fun θ : Icc (0 : ℝ) (Real.pi / 2) ↦ mlErrorProb ε₁ ε₂ P₁ P₂ N₀ θ.1) :=
      ⟨ε₁, by rintro _ ⟨⟨θ, _⟩, rfl⟩; exact eps1_le_mlErrorProb hε₁.le hε₁₂.le hε₂.le hN₀ θ⟩
    obtain ⟨hmem, _, _, herr⟩ := planar_decisionRegion_at_arccos_min_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀
    exact (ciInf_le hbdd
      ⟨Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1), hmem⟩).trans_eq herr

end Papers.arxiv_2305_19462
