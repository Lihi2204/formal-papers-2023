module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.BandlimitedApproximation
public import Papers.arxiv_2301_04605.AnalyticBandlimited
public import Papers.arxiv_2301_04605.SobolevEmbedding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximation of Sobolev-Type Functions by Multiplicative and Deep ReLU Networks

This module formalizes Theorems 4 and 5 of `arXiv:2301.04605v1` under standard Lean axioms,
establishing `L^2([0, 1]^d)` approximation bounds on the Sobolev-type ball
`SobolevTypeBall d (2 * r) 2` without exponential dependence on ambient dimension `d`:

1. **Frequency bandlimiting operator `bandlimitFn`**: truncates the angular Fourier transform of
   `f ∈ L^2(ℝ^d)` to `[-M, M]^d`, producing a real-valued generalized bandlimited function
   `bandlimitFn d M f ∈ MemGenBandlimited d (fun t ↦ Complex.exp (t * I)) M` with spectral
   representative `bandlimitSpectrum d M f` satisfying `∫_{[-M, M]^d} ‖F_M‖ ≤ 1` when
   `f ∈ SobolevTypeBall d (2 * r) 2`.
2. **Bandlimiting truncation error**: for `f ∈ SobolevTypeBall d (2 * r) 2` (`1 ≤ r`, `0 < M`),
   `l2CubeNorm (f - bandlimitFn d M f) ≤ M ^ (-r)`, reducing to `ε / 2` at `M = (2 / ε) ^ (1 / r)`.
3. **Theorem 5 (`strict_sobolev_ms`, `strict_sobolev_ms_isBigO`)**: approximation on
   `SobolevTypeBall d (2 * r) 2` by `MultiplicativeNet` with depth `O(d * ε ^ (-1 / r))` and
   hidden-neuron count `O(d * ε ^ (-(2 + 1 / r)))`.
4. **Theorem 4 (`strict_sobolev_rs`, `strict_sobolev_rs_mlp`, `strict_sobolev_rs_isBigO`)**:
   approximation on `SobolevTypeBall d (2 * r) 2` by deep ReLU `ANN` (and canonical `MLPSpec`)
   with depth `O(d^2 * ε ^ (-2 / r))` and hidden-neuron count `O(d^2 * ε ^ (-(2 + 2 / r)))`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Section 4 & Appendix (, lines 491–555):
    `bandlimitFn`, `bandlimitSpectrum`, `l2CubeNorm_sub_bandlimitFn_le`,
    `strict_sobolev_ms_of_one_le`, `strict_sobolev_ms`, `strict_sobolev_ms_isBigO`.
  * Section 4 & Appendix (, lines 487–489, 927–980):
    `mlpNeuronCount_eq_neuronCount`, `realizeEuclidScalar_eq_annToMLPSpec`,
    `strict_sobolev_rs_of_one_le`, `strict_sobolev_rs`, `strict_sobolev_rs_mlp`,
    `strict_sobolev_rs_isBigO`.

## Formalization notes

No discrepancies in the proved approximation bounds (see `Papers/arxiv_2301_04605/README.md`
(`## Formalization Notes`) for minor prose slips in Section 4 mentioning ReLU/quadratic `d^2` in
narrative summaries of Theorem 5).
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex Asymptotics NeuralNetwork
open scoped BigOperators ENNReal InnerProductSpace Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃𝔽[" d ", " M "]" => Lp ℂ 2 (volume.restrict (freqCube d M))

/-! ### 1. Frequency Bandlimiting Operator and Spectral Representation -/

/-- Frequency-bandlimited truncation
`f_M(x) = (2π)^{-d} Re ∫_{[-M, M]^d} (𝓕 f)(ω) exp(i ⟪ω, x⟫) dω`. -/
noncomputable def bandlimitFn (d : ℕ) (M : ℝ) (f : 𝔼[d] → ℝ) (x : 𝔼[d]) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    (∫ ω in freqCube d M, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re

theorem bandlimitFn_def (d : ℕ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    bandlimitFn d M f = fun x ↦ (2 * Real.pi) ^ (-(d : ℝ)) *
      (∫ ω in freqCube d M,
        angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re := by rfl

@[simp, grind =]
theorem bandlimitFn_apply (d : ℕ) (M : ℝ) (f : 𝔼[d] → ℝ) (x : 𝔼[d]) :
    bandlimitFn d M f x = (2 * Real.pi) ^ (-(d : ℝ)) *
      (∫ ω in freqCube d M,
        angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re := by rfl

/-- Restricted `L^2([-M, M]^d; ℂ)` spectral representative `(2π)^{-d} (𝓕 f)|_{[-M, M]^d}` for
`bandlimitFn d M f`. -/
noncomputable def bandlimitSpectrum (d : ℕ) (M : ℝ) (f : 𝔼[d] → ℝ) : 𝕃𝔽[d, M] :=
  @dite _ (MemLp f 2 volume) (Classical.propDecidable _)
    (fun hf ↦ ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
      ((memLp_angularFourier hf).restrict (freqCube d M)).toLp (angularFourier f))
    (fun _ ↦ 0)

theorem bandlimitSpectrum_def (d : ℕ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    bandlimitSpectrum d M f =
      @dite _ (MemLp f 2 volume) (Classical.propDecidable _)
        (fun hf ↦ ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
          ((memLp_angularFourier hf).restrict (freqCube d M)).toLp (angularFourier f))
        (fun _ ↦ 0) := by rfl

theorem bandlimitSpectrum_eq {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    bandlimitSpectrum d M f = ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
      ((memLp_angularFourier hf).restrict (freqCube d M)).toLp (angularFourier f) := by
  rw [bandlimitSpectrum_def]; split_ifs; rfl

theorem bandlimitSpectrum_coeFn_ae {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    (⇑(bandlimitSpectrum d M f) : 𝔼[d] → ℂ) =ᵐ[volume.restrict (freqCube d M)]
      fun ω ↦ (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * angularFourier f ω := by
  rw [bandlimitSpectrum_eq hf]
  have hmem := (memLp_angularFourier hf).restrict (freqCube d M)
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) (hmem.toLp (angularFourier f)),
    hmem.coeFn_toLp] with ω h1 h2
  rw [h1, Pi.smul_apply, h2, Complex.real_smul]

/-- For real-valued `f ∈ L^2(ℝ^d)`, the truncated inverse Fourier integral over `[-M, M]^d` has
zero imaginary part by Hermitian symmetry. -/
theorem im_setIntegral_freqCube_angularFourier_mul_exp_eq_zero {d : ℕ} {M : ℝ}
    {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) (x : 𝔼[d]) :
    (∫ ω in freqCube d M,
      angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← integral_conj]
  have hsymm :
      (fun ω ↦ starRingEnd ℂ
        (angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I))) =ᵐ[
          volume.restrict (freqCube d M)]
      fun ω ↦ angularFourier f (-ω) * Complex.exp ((⟪-ω, x⟫_ℝ : ℂ) * Complex.I) := by
    filter_upwards [ae_restrict_of_ae (angularFourier_neg_ae_eq_conj hf)] with ω hω
    simp [map_mul, ← hω, ← Complex.exp_conj, inner_neg_left]
  rw [integral_congr_ae hsymm]
  let g : 𝔼[d] → ℂ := fun ω ↦ angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)
  calc ∫ ω in freqCube d M, g (-ω)
      = ∫ ω, (freqCube d M).indicator (fun ω ↦ g (-ω)) ω :=
        (integral_indicator (measurableSet_freqCube d M)).symm
    _ = ∫ ω, (freqCube d M).indicator g (-ω) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ freqCube d M
        · have hneg : -ω ∈ freqCube d M := neg_mem_freqCube hω
          simp [Set.indicator_of_mem hω, Set.indicator_of_mem hneg]
        · have hneg : -ω ∉ freqCube d M := fun h ↦ hω (by simpa using neg_mem_freqCube h)
          simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hneg]
    _ = ∫ ω, (freqCube d M).indicator g ω :=
        integral_neg_eq_self ((freqCube d M).indicator g) volume
    _ = ∫ ω in freqCube d M, g ω := integral_indicator (measurableSet_freqCube d M)

/-- Pointwise spectral identity
`(bandlimitFn d M f x : ℂ) = ∫_{[-M, M]^d} F_M(ω) exp(i ⟪ω, x⟫) dω`. -/
theorem ofReal_bandlimitFn_eq_setIntegral {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume) (x : 𝔼[d]) :
    (bandlimitFn d M f x : ℂ) =
      ∫ ω in freqCube d M,
        bandlimitSpectrum d M f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
  let I₀ : ℂ :=
    ∫ ω in freqCube d M, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)
  have him : I₀.im = 0 := im_setIntegral_freqCube_angularFourier_mul_exp_eq_zero hf x
  have hre : ((I₀.re : ℝ) : ℂ) = I₀ := Complex.ext rfl him.symm
  rw [bandlimitFn_apply, Complex.ofReal_mul, hre, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [bandlimitSpectrum_coeFn_ae (M := M) hf] with ω hω
  rw [hω]
  ring

theorem bandlimitSpectrum_mem_spectralRetrievalSet {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume) :
    bandlimitSpectrum d M f ∈
      spectralRetrievalSet d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M
        (bandlimitFn d M f) :=
  mem_spectralRetrievalSet_iff.mpr fun x _ ↦ ofReal_bandlimitFn_eq_setIntegral hf x

theorem memGenBandlimited_bandlimitFn {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume) :
    MemGenBandlimited d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M (bandlimitFn d M f) :=
  memGenBandlimited_iff.mpr ⟨bandlimitSpectrum d M f, bandlimitSpectrum_mem_spectralRetrievalSet hf⟩

theorem integral_norm_bandlimitSpectrum_le_one {d : ℕ} {M r : ℝ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ SobolevTypeBall d r 2) :
    ∫ ω in freqCube d M, ‖bandlimitSpectrum d M f ω‖ ≤ 1 := by
  rw [mem_sobolevTypeBall_iff] at hf
  obtain ⟨hf₂, hF_int, -, hL1, -⟩ := hf
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) := by positivity
  have hcongr : ∫ ω in freqCube d M, ‖bandlimitSpectrum d M f ω‖ =
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω in freqCube d M, ‖angularFourier f ω‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bandlimitSpectrum_coeFn_ae (M := M) hf₂] with ω hω
    rw [hω, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  rw [hcongr]
  refine (mul_le_mul_of_nonneg_left ?_ hpos).trans hL1
  exact setIntegral_le_integral hF_int.norm (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _)

/-! ### 2. Bandlimiting `L^2(B)` Truncation Error and Band Selection -/

private lemma integrable_angularFourier_mul_exp {d : ℕ} {f : 𝔼[d] → ℝ}
    (hF_int : Integrable (angularFourier f) volume) (x : 𝔼[d]) :
    Integrable (fun ω ↦ angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I))
      volume := by
  refine hF_int.norm.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact hF_int.aestronglyMeasurable.mul
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul_const Complex.I)).aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma bandlimit_tail_parseval {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (hf₂ : MemLp f 2 volume) (hF_int : Integrable (angularFourier f) volume) :
    MemLp (fun x ↦ f x - bandlimitFn d M f x) 2 volume ∧
      ∫ x, (f x - bandlimitFn d M f x) ^ 2 =
        (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω in (freqCube d M)ᶜ, ‖angularFourier f ω‖ ^ 2 := by
  let Ψ : 𝔼[d] → ℂ := (freqCube d M)ᶜ.indicator (angularFourier f)
  have hΨ_lp : MemLp Ψ 2 volume :=
    (memLp_angularFourier hf₂).indicator (measurableSet_freqCube d M).compl.nullMeasurableSet
  have hΨ_int : Integrable Ψ volume := hF_int.indicator (measurableSet_freqCube d M).compl
  have hherm : (fun ω ↦ Ψ (-ω)) =ᵐ[volume] fun ω ↦ starRingEnd ℂ (Ψ ω) := by
    filter_upwards [angularFourier_neg_ae_eq_conj hf₂] with ω hω
    by_cases hmem : ω ∈ freqCube d M
    · have hneg : -ω ∈ freqCube d M := neg_mem_freqCube hmem
      simp [Ψ, hmem, hneg]
    · have hneg : -ω ∉ freqCube d M := fun h ↦ hmem (by simpa using neg_mem_freqCube h)
      simp [Ψ, hmem, hneg, hω]
  obtain ⟨g, hg_lp⟩ := exists_lp_real_of_hermitian hΨ_lp hherm
  let g_fun : 𝔼[d] → ℝ := (g : 𝔼[d] → ℝ)
  have hg₂ : MemLp g_fun 2 volume := Lp.memLp g
  have hg_toLp : hg₂.toLp g_fun = g := Lp.toLp_coeFn g hg₂
  have hg_F : angularFourier g_fun =ᵐ[volume] Ψ := by
    rw [angularFourier_eq_angularFourierLp hg₂, hg_toLp, hg_lp]
    exact hΨ_lp.coeFn_toLp
  have hg_F_int : Integrable (angularFourier g_fun) volume := hΨ_int.congr hg_F.symm
  have hdiff_ae : (fun x ↦ f x - bandlimitFn d M f x) =ᵐ[volume] g_fun := by
    filter_upwards [ae_eq_inv_angularFourier_of_integrable hf₂ hF_int,
      ae_eq_inv_angularFourier_of_integrable hg₂ hg_F_int] with x hfx hgx
    rw [hfx, hgx, bandlimitFn_apply]
    have hsplit := integral_add_compl (measurableSet_freqCube d M)
      (integrable_angularFourier_mul_exp hF_int x)
    have hcompl_eq :
        ∫ ω in (freqCube d M)ᶜ,
          angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) =
        ∫ ω, angularFourier g_fun ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
      rw [← integral_indicator (measurableSet_freqCube d M).compl]
      refine integral_congr_ae ?_
      filter_upwards [hg_F] with ω hω
      rw [hω]
      by_cases hmem : ω ∈ (freqCube d M)ᶜ <;> simp [Ψ, hmem]
    have hre : (∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re -
        (∫ ω in freqCube d M,
          angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re =
        (∫ ω, angularFourier g_fun ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re := by
      rw [← hsplit, Complex.add_re, hcompl_eq]
      ring
    rw [← mul_sub, hre]
  refine ⟨hg₂.ae_eq hdiff_ae.symm, ?_⟩
  have h1 : ∫ x, (f x - bandlimitFn d M f x) ^ 2 = ∫ x, (g_fun x) ^ 2 :=
    integral_congr_ae (hdiff_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have h2 : ∫ ω, ‖angularFourier g_fun ω‖ ^ 2 =
      ∫ ω in (freqCube d M)ᶜ, ‖angularFourier f ω‖ ^ 2 := by
    rw [← integral_indicator (measurableSet_freqCube d M).compl]
    refine integral_congr_ae (hg_F.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
    by_cases hmem : ω ∈ (freqCube d M)ᶜ <;> simp [Ψ, hmem]
  rw [h1, ← integral_norm_sq_angularFourier hg₂, h2]

/-- Tail function `f - bandlimitFn d M f` belongs to `L^2(ℝ^d; ℝ)` whenever `f ∈ L^2(ℝ^d)` and
`𝓕 f ∈ L^1(ℝ^d)`. -/
theorem memLp_sub_bandlimitFn {d : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (hf₂ : MemLp f 2 volume) (hF_int : Integrable (angularFourier f) volume) :
    MemLp (fun x ↦ f x - bandlimitFn d M f x) 2 volume :=
  (bandlimit_tail_parseval hf₂ hF_int).1

/-- Bandlimiting `L^2(B)` truncation bound: for `1 ≤ r`, `0 < M`, and `f ∈ ℬ_{2r, 2}`,
`‖f - f_M‖_{L^2(B)} ≤ M^{-r}`. -/
theorem l2CubeNorm_sub_bandlimitFn_le {d r : ℕ} {M : ℝ} {f : 𝔼[d] → ℝ}
    (_hr : 1 ≤ r) (hM : 0 < M) (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    l2CubeNorm (fun x ↦ f x - bandlimitFn d M f x) ≤ M ^ (-(r : ℝ)) := by
  rw [mem_sobolevTypeBall_iff] at hf
  obtain ⟨hf₂, hF_int, hmom_int, -, hmom_le⟩ := hf
  obtain ⟨hdiff_lp, hparseval⟩ := bandlimit_tail_parseval (M := M) hf₂ hF_int
  have hF_sq : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2) volume :=
    (memLp_angularFourier hf₂).norm.integrable_sq
  have hmom_sq : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume :=
    hmom_int.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_two])
  have htail_le : ∫ ω in (freqCube d M)ᶜ, ‖angularFourier f ω‖ ^ 2 ≤
      M ^ (-(2 * (r : ℝ))) * ∫ ω, ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2 := by
    have hmono : ∫ ω in (freqCube d M)ᶜ, ‖angularFourier f ω‖ ^ 2 ≤
        ∫ ω in (freqCube d M)ᶜ,
          M ^ (-(2 * (r : ℝ))) * (‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) := by
      refine setIntegral_mono_on hF_sq.integrableOn (hmom_sq.const_mul _).integrableOn
        (measurableSet_freqCube d M).compl fun ω hω ↦ ?_
      have hm_pos : 0 < M ^ (2 * (r : ℝ)) := Real.rpow_pos_of_pos hM _
      have hpow : M ^ (2 * (r : ℝ)) ≤ ‖ω‖ ^ (2 * (r : ℝ)) :=
        Real.rpow_le_rpow hM.le (lt_norm_of_notMem_freqCube hω).le (by positivity)
      have hinv : 1 ≤ M ^ (-(2 * (r : ℝ))) * ‖ω‖ ^ (2 * (r : ℝ)) := by
        rw [Real.rpow_neg hM.le, inv_mul_eq_div, one_le_div hm_pos]
        exact hpow
      calc ‖angularFourier f ω‖ ^ 2
          ≤ (M ^ (-(2 * (r : ℝ))) * ‖ω‖ ^ (2 * (r : ℝ))) * ‖angularFourier f ω‖ ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hinv
        _ = M ^ (-(2 * (r : ℝ))) * (‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) := by ring
    rw [integral_const_mul] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM.le _))
    exact setIntegral_le_integral hmom_sq (Filter.Eventually.of_forall fun ω ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
  have hpow2 : M ^ (-(2 * (r : ℝ))) = (M ^ (-(r : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM.le]; congr 1; push_cast; ring
  have hsq_le : ∫ x, (f x - bandlimitFn d M f x) ^ 2 ≤ (M ^ (-(r : ℝ))) ^ 2 := by
    have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) := by positivity
    rw [hparseval, ← hpow2]
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω in (freqCube d M)ᶜ, ‖angularFourier f ω‖ ^ 2
        ≤ M ^ (-(2 * (r : ℝ))) * ((2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ ω, ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left htail_le hpi_nn]
      _ ≤ M ^ (-(2 * (r : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_two] using hmom_le)
            (Real.rpow_nonneg hM.le _)
      _ = M ^ (-(2 * (r : ℝ))) := mul_one _
  exact (l2CubeNorm_le_sqrt_integral_sq hdiff_lp).trans
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hM.le _)))

/-- Bandchoice `M = (2 / ε) ^ (1 / r)` exceeds `1` whenever `1 ≤ r` and `ε ∈ (0, 2)`. -/
theorem one_lt_bandChoice {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 2) :
    1 < (2 / ε) ^ (1 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  exact Real.one_lt_rpow ((one_lt_div hε.1).mpr hε.2) (by positivity)

/-- At `M = (2 / ε) ^ (1 / r)`, the truncation bound `M^{-r}` equals `ε / 2`. -/
theorem bandChoice_rpow_neg_eq {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ((2 / ε) ^ (1 / (r : ℝ))) ^ (-(r : ℝ)) = ε / 2 := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul (by positivity),
    show (1 / (r : ℝ)) * (-(r : ℝ)) = (-1 : ℝ) by field_simp [hr_ne],
    Real.rpow_neg_one, inv_div]

private lemma bandChoice_le_two_mul_rpow {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    (2 / ε) ^ (1 / (r : ℝ)) ≤ 2 * ε ^ (-(1 / (r : ℝ))) := by
  have h1_le : 1 / (r : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hr)
  rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le),
    Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_le).trans_eq (Real.rpow_one 2))
    (Real.rpow_nonneg hε.le _)

private lemma one_le_rpow_neg_inv {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ ε ^ (-(1 / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Real.rpow_neg hε.1.le, ← Real.inv_rpow hε.1.le, ← one_div]
  exact (Real.one_lt_rpow ((one_lt_div hε.1).mpr hε.2) (by positivity)).le

private lemma logb_two_div_le {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Real.logb 2 (2 / ε) ≤ (1 + 2 * (r : ℝ)) * ε ^ (-(1 / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_eq : Real.log (1 / ε) = (r : ℝ) * Real.log (ε ^ (-(1 / (r : ℝ)))) := by
    rw [Real.rpow_neg hε.1.le, ← Real.inv_rpow hε.1.le, ← one_div,
      Real.log_rpow (one_div_pos.mpr hε.1)]
    field_simp [hr_pos.ne']
  have hlog_le : Real.log (ε ^ (-(1 / (r : ℝ)))) ≤ ε ^ (-(1 / (r : ℝ))) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε.1 (-(1 / (r : ℝ))))]
  have hlogb_inv : Real.logb 2 (1 / ε) ≤ 2 * (r : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
    rw [Real.logb, div_le_iff₀ (by positivity), hlog_eq]
    calc (r : ℝ) * Real.log (ε ^ (-(1 / (r : ℝ))))
        ≤ (r : ℝ) * ε ^ (-(1 / (r : ℝ))) := mul_le_mul_of_nonneg_left hlog_le hr_pos.le
      _ = 2 * (r : ℝ) * ε ^ (-(1 / (r : ℝ))) * (1 / 2) := by ring
      _ ≤ 2 * (r : ℝ) * ε ^ (-(1 / (r : ℝ))) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_gt.le
            (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (Real.rpow_nonneg hε.1.le _))
  have hmul : Real.logb 2 (2 / ε) = 1 + Real.logb 2 (1 / ε) := by
    rw [show 2 / ε = 2 * (1 / ε) by ring,
      Real.logb_mul two_ne_zero (one_div_pos.mpr hε.1).ne', Real.logb_self_eq_one one_lt_two]
  rw [hmul]
  linarith [one_le_rpow_neg_inv hr hε]

private lemma inv_sq_eq_rpow_neg_two {ε : ℝ} (hε : 0 ≤ ε) : (ε ^ 2)⁻¹ = ε ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast ε 2, ← Real.rpow_neg hε]; rfl

private lemma l2CubeNorm_approx_sub_le {d r : ℕ} {ε : ℝ} {f g : 𝔼[d] → ℝ}
    (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) (hg_cont : Continuous g)
    (hg_err : l2CubeNorm (fun x ↦ g x - bandlimitFn d ((2 / ε) ^ (1 / (r : ℝ))) f x) ≤ ε / 2) :
    l2CubeNorm (fun x ↦ g x - f x) ≤ ε := by
  let M : ℝ := (2 / ε) ^ (1 / (r : ℝ))
  have hM_pos : 0 < M := zero_lt_one.trans (one_lt_bandChoice hr ⟨hε.1, hε.2.trans (by norm_num)⟩)
  have hf_mem := mem_sobolevTypeBall_iff.mp hf
  have hg_lp : MemLp g 2 (volume.restrict (unitCube d)) := by
    obtain ⟨B, hB⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hg_cont.continuousOn
    exact memLp_unitCube_of_forall_abs_le
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x hx) hg_cont.aestronglyMeasurable
  have hsub_lp := (memLp_sub_bandlimitFn (M := M) hf_mem.1 hf_mem.2.1).restrict (unitCube d)
  have htail_lp : MemLp (fun x ↦ bandlimitFn d M f x - f x) 2 (volume.restrict (unitCube d)) :=
    hsub_lp.neg.ae_eq (Filter.Eventually.of_forall fun x ↦ by simp [Pi.neg_apply, neg_sub])
  have hfM_lp : MemLp (bandlimitFn d M f) 2 (volume.restrict (unitCube d)) :=
    ((hf_mem.1.restrict (unitCube d)).sub hsub_lp).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by simp [Pi.sub_apply, sub_sub_cancel])
  have htail_err : l2CubeNorm (fun x ↦ bandlimitFn d M f x - f x) ≤ ε / 2 := by
    have heq : l2CubeNorm (fun x ↦ bandlimitFn d M f x - f x) =
        l2CubeNorm (fun x ↦ f x - bandlimitFn d M f x) := by
      simp only [l2CubeNorm_def]; congr 2; ext x; ring
    rw [heq, ← bandChoice_rpow_neg_eq hr hε.1]
    exact l2CubeNorm_sub_bandlimitFn_le hr hM_pos hf
  have htri := l2CubeNorm_sub_le (hg_lp.sub hfM_lp) htail_lp
  change l2CubeNorm (fun x ↦ g x - f x) ≤
      l2CubeNorm (fun x ↦ g x - bandlimitFn d M f x) +
        l2CubeNorm (fun x ↦ bandlimitFn d M f x - f x) at htri
  dsimp only [M] at htri htail_err
  linarith

/-! ### 3. Theorem 5: Multiplicative Sobolev Approximation -/

/-- Uniform `L^2(B)` norm bound `‖0 - f‖_{L^2(B)} ≤ 1` for every `f ∈ ℬ_{r, 2}`. -/
theorem l2CubeNorm_neg_le_one_of_mem_sobolevTypeBall {d : ℕ} {r : ℝ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ SobolevTypeBall d r 2) :
    l2CubeNorm (fun x ↦ 0 - f x) ≤ 1 := by
  rw [mem_sobolevTypeBall_iff] at hf
  obtain ⟨hf₂, hF_int, -, hL1, -⟩ := hf
  have hae_bd : ∀ᵐ x ∂volume, |f x| ≤ 1 := by
    filter_upwards [ae_eq_inv_angularFourier_of_integrable hf₂ hF_int] with x hx
    rw [hx, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)))]
    have hnorm_le :
        |(∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re| ≤
          ∫ ω, ‖angularFourier f ω‖ := by
      calc |(∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re|
          ≤ ‖∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∫ ω, ‖angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ω, ‖angularFourier f ω‖ :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
              dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans hL1
  have : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have hint_le : ∫ x in unitCube d, (0 - f x) ^ 2 ≤ 1 := by
    calc ∫ x in unitCube d, (0 - f x) ^ 2
        ≤ ∫ _x in unitCube d, (1 : ℝ) := by
          refine integral_mono_ae ((hf₂.restrict (unitCube d)).neg.integrable_sq.congr
            (Filter.Eventually.of_forall fun x ↦ by simp [zero_sub])) (integrable_const _) ?_
          filter_upwards [ae_restrict_of_ae hae_bd] with x hx
          rw [zero_sub, neg_sq, ← sq_abs]
          nlinarith [abs_nonneg (f x)]
      _ = 1 := by rw [setIntegral_const, volume_real_unitCube, smul_eq_mul, mul_one]
  rw [l2CubeNorm_def]
  exact (Real.sqrt_le_sqrt hint_le).trans_eq Real.sqrt_one

/-- Trivial `1 ≤ ε` regime of Theorem 5: the single-layer zero multiplicative network (`L = 1`,
`G = 0`) achieves `‖Φ - f‖_{L^2(B)} ≤ 1 ≤ ε`. -/
theorem strict_sobolev_ms_of_one_le {d r : ℕ} {ε : ℝ} {f : 𝔼[d] → ℝ}
    (_hd : 2 ≤ d) (_hr : 1 ≤ r) (hε : 1 ≤ ε) (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 1 ∧ Φ.neuronCount = 0 ∧
      l2CubeNorm (fun x ↦ Φ.realizeEuclid hin hout x - f x) ≤ ε := by
  let L₀ : MultiplicativeLayer d 1 := ⟨0, 0, fun _ ↦ none, 0⟩
  let Φ₀ : MultiplicativeNet := ⟨d, 1, .single L₀⟩
  have hin₀ : Φ₀.inDim = d := rfl
  have hout₀ : Φ₀.outDim = 1 := rfl
  refine ⟨Φ₀, hin₀, hout₀, by simp [Φ₀], by simp [Φ₀], ?_⟩
  have hzero : ∀ x : 𝔼[d], Φ₀.realizeEuclid hin₀ hout₀ x = 0 := fun x ↦ by
    rw [MultiplicativeNet.realizeEuclid_def, MultiplicativeNet.realizeScalar_def,
      MultiplicativeNet.realizeAt_rfl, MultiplicativeNet.realize_mk,
      MultiplicativeChain.realize_single, MultiplicativeLayer.eval_apply,
      MultiplicativeLayer.quadTerm_def]
    simp [L₀]
  simp_rw [hzero]
  exact (l2CubeNorm_neg_le_one_of_mem_sobolevTypeBall hf).trans hε

/-- **Theorem 5** (, non-asymptotic form for `ε ∈ (0, 1)`):
for `d ≥ 2`, `r ≥ 1`, `ε ∈ (0, 1)`, and `f ∈ ℬ_{2r, 2}`, there exists a multiplicative network
`Φ : ℝ^d → ℝ^1` satisfying `‖Φ - f‖_{L^2(B)} ≤ ε`, depth
`≤ 9 * (r + 5) * d * ε ^ (-(1 / r))`, and hidden-neuron count
`≤ 4488 * (r + 5) * d * ε ^ (-(2 + 1 / r))`. -/
theorem strict_sobolev_ms {d r : ℕ} {ε : ℝ} {f : 𝔼[d] → ℝ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦ Φ.realizeEuclid hin hout x - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤ (9 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) ∧
      (Φ.neuronCount : ℝ) ≤ (4488 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(2 + 1 / (r : ℝ))) := by
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) 2 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  let M : ℝ := (2 / ε) ^ (1 / (r : ℝ))
  have hM : 1 < M := one_lt_bandChoice hr hε2
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hf_mem := mem_sobolevTypeBall_iff.mp hf
  have hf₂ : MemLp f 2 volume := hf_mem.1
  have hε_half : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨Φ, hin, hout, hbl_err, hlen, hnc⟩ :=
    multiplicative_approx_exp_bandlimited hd hM (by norm_num : (2 : ℝ) < 4) hε_half
      (memGenBandlimited_bandlimitFn hf₂) (bandlimitSpectrum_mem_spectralRetrievalSet hf₂)
  set C_F := ∫ ω in freqCube d M, ‖bandlimitSpectrum d M f ω‖
  have hCF_nn : 0 ≤ C_F := integral_nonneg fun ω ↦ norm_nonneg _
  have hCF_le1 : C_F ≤ 1 := integral_norm_bandlimitSpectrum_le_one hf
  have herr : l2CubeNorm (fun x ↦ Φ.realizeEuclid hin hout x - f x) ≤ ε :=
    l2CubeNorm_approx_sub_le hr hε hf (Φ.continuous_realizeEuclid hin hout) hbl_err
  have hlog_bd : max 0 (Real.logb 2 (C_F / (ε / 2))) ≤
      (1 + 2 * (r : ℝ)) * ε ^ (-(1 / (r : ℝ))) := by
    have hlog2 : Real.logb 2 (2 / ε) ≤ (1 + 2 * (r : ℝ)) * ε ^ (-(1 / (r : ℝ))) :=
      logb_two_div_le hr hε
    refine max_le (mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _)) ?_
    rcases eq_or_lt_of_le hCF_nn with hCF0 | hCF_pos
    · rw [← hCF0, zero_div, Real.logb_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _)
    · have hle : C_F / (ε / 2) ≤ 2 / ε := by
        rw [div_div_eq_mul_div, mul_comm C_F 2]
        exact div_le_div_of_nonneg_right (by linarith) hε.1.le
      exact (Real.logb_le_logb_of_le one_lt_two (div_pos hCF_pos hε_half.1) hle).trans hlog2
  have hM_bd : M ≤ 2 * ε ^ (-(1 / (r : ℝ))) := bandChoice_le_two_mul_rpow hr hε.1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hcore : (d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) + max 0 (Real.logb 2 (C_F / (ε / 2))) ≤
      ((r : ℝ) + 5) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
    have h1 : (d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) ≤
        (17 / 4 : ℝ) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
      have hss : (4 + (4 : ℝ)⁻¹) / 2 = 17 / 8 := by norm_num
      rw [hss]
      have hmul := mul_le_mul_of_nonneg_left hM_bd (by positivity : 0 ≤ (d : ℝ))
      nlinarith
    have h2 : (1 + 2 * (r : ℝ)) * ε ^ (-(1 / (r : ℝ))) ≤
        (1 / 2 + (r : ℝ)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
      have hcoef : 1 + 2 * (r : ℝ) ≤ (1 / 2 + (r : ℝ)) * (d : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ r by positivity]
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hε.1.le _)
    have hnn : 0 ≤ (d : ℝ) * ε ^ (-(1 / (r : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg hε.1.le _)
    calc (d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) + max 0 (Real.logb 2 (C_F / (ε / 2)))
        ≤ (17 / 4 : ℝ) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) +
            (1 / 2 + (r : ℝ)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) :=
          add_le_add h1 (hlog_bd.trans h2)
      _ = ((r : ℝ) + 19 / 4) * ((d : ℝ) * ε ^ (-(1 / (r : ℝ)))) := by ring
      _ ≤ ((r : ℝ) + 5) * ((d : ℝ) * ε ^ (-(1 / (r : ℝ)))) := by nlinarith
      _ = ((r : ℝ) + 5) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by ring
  refine ⟨Φ, hin, hout, herr, ?_, ?_⟩
  · rw [hlog4] at hlen
    calc (Φ.length : ℝ)
        ≤ 18 * (((d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) +
            max 0 (Real.logb 2 (C_F / (ε / 2)))) / 2) := hlen
      _ = 9 * ((d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) +
            max 0 (Real.logb 2 (C_F / (ε / 2)))) := by ring
      _ ≤ 9 * (((r : ℝ) + 5) * (d : ℝ) * ε ^ (-(1 / (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = (9 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by ring
  · rw [hlog4] at hnc
    have hcf_fac : C_F ^ 2 / ((ε / 2) ^ 2 * 2) ≤ 2 * ε ^ (-2 : ℝ) := by
      have hCF_sq : C_F ^ 2 ≤ 1 := by nlinarith
      rw [← inv_sq_eq_rpow_neg_two hε.1.le]
      calc C_F ^ 2 / ((ε / 2) ^ 2 * 2)
          = 2 * C_F ^ 2 / ε ^ 2 := by field_simp [hε.1.ne']
        _ ≤ 2 * 1 / ε ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
        _ = 2 * (ε ^ 2)⁻¹ := by ring
    have hterm_nn : 0 ≤ (d : ℝ) * M * ((4 + (4 : ℝ)⁻¹) / 2) +
        max 0 (Real.logb 2 (C_F / (ε / 2))) :=
      add_nonneg (by positivity) (le_max_left _ _)
    have hnc1 : (Φ.neuronCount : ℝ) ≤
        2244 * (2 * ε ^ (-2 : ℝ)) * (((r : ℝ) + 5) * (d : ℝ) * ε ^ (-(1 / (r : ℝ)))) :=
      hnc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcf_fac (by norm_num)) hcore
        hterm_nn (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
          (Real.rpow_nonneg hε.1.le _))))
    have hexp : ε ^ (-2 : ℝ) * ε ^ (-(1 / (r : ℝ))) = ε ^ (-(2 + 1 / (r : ℝ))) := by
      rw [← Real.rpow_add hε.1]
      congr 1; ring
    refine hnc1.trans_eq ?_
    calc 2244 * (2 * ε ^ (-2 : ℝ)) * (((r : ℝ) + 5) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))))
        = (4488 * ((r : ℝ) + 5)) * (d : ℝ) * (ε ^ (-2 : ℝ) * ε ^ (-(1 / (r : ℝ)))) := by ring
      _ = (4488 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(2 + 1 / (r : ℝ))) := by rw [hexp]

/-- **Theorem 5** (, asymptotic form as `ε → 0⁺`):
for `d ≥ 2`, `r ≥ 1`, and `f ∈ ℬ_{2r, 2}`, there exists a family `Φ ε` of multiplicative networks
achieving `‖Φ ε - f‖_{L^2(B)} ≤ ε` for every `ε > 0`, with depth `O(d * ε^{-1/r})` and
hidden-neuron count `O(d * ε^{-(2 + 1/r)})` as `ε → 0⁺`. -/
theorem strict_sobolev_ms_isBigO {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : ℝ → MultiplicativeNet) (hin : ∀ ε, (Φ ε).inDim = d) (hout : ∀ ε, (Φ ε).outDim = 1),
      (∀ ε, 0 < ε → l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε) ∧
      (fun ε ↦ ((Φ ε).length : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (d : ℝ) * ε ^ (-(1 / (r : ℝ)))) ∧
      (fun ε ↦ ((Φ ε).neuronCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (d : ℝ) * ε ^ (-(2 + 1 / (r : ℝ)))) := by
  let L₀ : MultiplicativeLayer d 1 := ⟨0, 0, fun _ ↦ none, 0⟩
  let defaultNet : MultiplicativeNet := ⟨d, 1, .single L₀⟩
  let hex := fun (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) ↦ strict_sobolev_ms hd hr hε hf
  let Φ : ℝ → MultiplicativeNet := fun ε ↦
    @dite _ (ε ∈ Set.Ioo (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hε ↦ (hex ε hε).choose) (fun _ ↦ defaultNet)
  have hin : ∀ ε, (Φ ε).inDim = d := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose
    · rfl
  have hout : ∀ ε, (Φ ε).outDim = 1 := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose_spec.choose
    · rfl
  have hspec : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1),
      l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε ∧
      ((Φ ε).length : ℝ) ≤ (9 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) ∧
      ((Φ ε).neuronCount : ℝ) ≤
        (4488 * ((r : ℝ) + 5)) * (d : ℝ) * ε ^ (-(2 + 1 / (r : ℝ))) := by
    intro ε hε
    have hΦ : Φ ε = (hex ε hε).choose := by dsimp only [Φ]; split_ifs; rfl
    obtain ⟨herr, hlen, hnc⟩ := (hex ε hε).choose_spec.choose_spec.choose_spec
    refine ⟨?_, hΦ ▸ hlen, hΦ ▸ hnc⟩
    convert herr using 2
    ext x
    have hsub : ∀ {Φ₁ Φ₂ : MultiplicativeNet} (hEq : Φ₁ = Φ₂)
        (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
        (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
        Φ₁.realizeEuclid hi₁ ho₁ x = Φ₂.realizeEuclid hi₂ ho₂ x := by
      rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
    exact congrArg (· - f x) (hsub hΦ (hin ε) (hout ε) _ _)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos)
  refine ⟨Φ, hin, hout, ?_, ?_, ?_⟩
  · intro ε hε
    by_cases hε1 : ε < 1
    · exact (hspec ε ⟨hε, hε1⟩).1
    · push Not at hε1
      have hΦ : Φ ε = defaultNet := by
        dsimp only [Φ]; split_ifs with hmem
        · exact (hε1.not_gt hmem.2).elim
        · rfl
      have hzero : ∀ x : 𝔼[d], (Φ ε).realizeEuclid (hin ε) (hout ε) x = 0 := fun x ↦ by
        have hsub : ∀ {Φ₁ Φ₂ : MultiplicativeNet} (hEq : Φ₁ = Φ₂)
            (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
            (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
            Φ₁.realizeEuclid hi₁ ho₁ x = Φ₂.realizeEuclid hi₂ ho₂ x := by
          rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
        rw [hsub hΦ (hin ε) (hout ε) (rfl : defaultNet.inDim = d) (rfl : defaultNet.outDim = 1)]
        rw [MultiplicativeNet.realizeEuclid_def, MultiplicativeNet.realizeScalar_def,
          MultiplicativeNet.realizeAt_rfl, MultiplicativeNet.realize_mk,
          MultiplicativeChain.realize_single, MultiplicativeLayer.eval_apply,
          MultiplicativeLayer.quadTerm_def]
        simp [L₀]
      simp_rw [hzero]
      exact (l2CubeNorm_neg_le_one_of_mem_sobolevTypeBall hf).trans hε1
  · refine IsBigO.of_bound (9 * ((r : ℝ) + 5)) (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, hlen, -⟩ := hspec ε hε
    have hrhs_nn : 0 ≤ (d : ℝ) * ε ^ (-(1 / (r : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg hε.1.le _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith
  · refine IsBigO.of_bound (4488 * ((r : ℝ) + 5)) (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, -, hnc⟩ := hspec ε hε
    have hrhs_nn : 0 ≤ (d : ℝ) * ε ^ (-(2 + 1 / (r : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg d) (Real.rpow_nonneg hε.1.le _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith

/-! ### 4. Theorem 4: Deep ReLU Sobolev Approximation and `MLPSpec` Bridge -/

/-- Exact identification between the paper's `mlpNeuronCount` (`Architectures.lean`) and
`NeuralNetwork.ANN.neuronCount`. -/
@[grind =]
theorem mlpNeuronCount_eq_neuronCount (Φ : ANN) : mlpNeuronCount Φ = Φ.neuronCount :=
  (mlpNeuronCount_def Φ).trans (ANN.neuronCount_def Φ).symm

/-- Bridge expressing `Φ.realizeEuclidScalar relu hin hout x` directly via `(annToMLPSpec Φ relu)`
and `annToMLPParameters Φ relu`. -/
theorem realizeEuclidScalar_eq_annToMLPSpec (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : 𝔼[d]) :
    Φ.realizeEuclidScalar relu hin hout x =
      castVec (hout.symm.trans Φ.dimAt_length.symm)
        ((annToMLPSpec Φ relu).realize (annToMLPParameters Φ relu) (castVec hin x.ofLp)) 0 := by
  rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply, ← realize_annToMLPSpec Φ relu]
  rfl

private lemma exists_ann_bandlimited_freqCube {d : ℕ} (hd : 1 ≤ d) {M ρ C_K D_K ε : ℝ}
    (hM : 0 < M) (hρ : 2 < ρ) (hCK : 0 < C_K) (hDK : 0 < D_K) (hDK1 : D_K ≤ 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {K : ℝ → ℂ} {F_ext : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F_ext (Complex.scaledBernsteinEllipse ((d : ℝ) * M) ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), F_ext (t : ℂ) = K t)
    (hF_bound : ∀ z ∈ Complex.scaledBernsteinEllipse ((d : ℝ) * M) ρ, ‖F_ext z‖ ≤ C_K)
    (hK_bound : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), ‖K t‖ ≤ D_K)
    (F : 𝕃𝔽[d, M]) {f : 𝔼[d] → ℝ}
    (hf_eq : ∀ x ∈ unitCube d, (f x : ℂ) = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦ Φ.realizeEuclidScalar relu hin hout x - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤
        576 * (max 1 (Real.logb 2 ((∫ ω in freqCube d M, ‖F ω‖) * C_K / ε))) ^ 2 ∧
      (Φ.neuronCount : ℝ) ≤
        430848 * ((∫ ω in freqCube d M, ‖F ω‖) ^ 2 / ε ^ 2) *
          (max 1 (Real.logb 2 ((∫ ω in freqCube d M, ‖F ω‖) * C_K / ε))) ^ 2 := by
  have hΩ : freqCube d M = {ω : 𝔼[d] | ∀ i : Fin d, ω i ∈ Set.Icc (-M) M} := freqCube_def d M
  have hB : unitCube d = {x : 𝔼[d] | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := unitCube_def d
  simp_rw [l2CubeNorm_def, hB]
  revert F hf_eq
  rw [hΩ, hB]
  intro F hf_eq
  exact exists_ann_bandlimited_scaledBernsteinEllipse hd hM hρ hCK hDK hDK1 hε
    hF_diff hF_ext hF_bound hK_bound F hf_eq

/-- Trivial `1 ≤ ε` regime of Theorem 4: the single-layer zero ReLU network (`L = 1`, `G = 0`)
achieves `‖Φ - f‖_{L^2(B)} ≤ 1 ≤ ε`. -/
theorem strict_sobolev_rs_of_one_le {d r : ℕ} {ε : ℝ} {f : 𝔼[d] → ℝ}
    (_hd : 2 ≤ d) (_hr : 1 ≤ r) (hε : 1 ≤ ε) (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 1 ∧ Φ.neuronCount = 0 ∧ mlpNeuronCount Φ = 0 ∧
      l2CubeNorm (fun x ↦ Φ.realizeEuclidScalar relu hin hout x - f x) ≤ ε := by
  let L₀ : AffineLayer d 1 := ⟨0, 0⟩
  let Φ₀ : ANN := ANN.single L₀
  have hin₀ : Φ₀.inDim = d := ANN.inDim_single L₀
  have hout₀ : Φ₀.outDim = 1 := ANN.outDim_single L₀
  refine ⟨Φ₀, hin₀, hout₀, rfl, ANN.neuronCount_single L₀, mlpNeuronCount_single L₀, ?_⟩
  have hzero : ∀ x : 𝔼[d], Φ₀.realizeEuclidScalar relu hin₀ hout₀ x = 0 := fun x ↦ by
    rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
    dsimp only [Φ₀]
    simp [L₀, ANN.realize_single, AffineLayer.eval_apply]
  simp_rw [hzero]
  exact (l2CubeNorm_neg_le_one_of_mem_sobolevTypeBall hf).trans hε

/-- **Theorem 4** (, non-asymptotic form for `ε ∈ (0, 1)`):
for `d ≥ 2`, `r ≥ 1`, `ε ∈ (0, 1)`, and `f ∈ ℬ_{2r, 2}`, there exists a deep ReLU network
`Φ : ℝ^d → ℝ^1` satisfying `‖Φ - f‖_{L^2(B)} ≤ ε`, depth
`≤ 576 * (r + 9)^2 * d^2 * ε ^ (-(2 / r))`, and hidden-neuron count
`≤ 1723392 * (r + 9)^2 * d^2 * ε ^ (-(2 + 2 / r))`. -/
theorem strict_sobolev_rs {d r : ℕ} {ε : ℝ} {f : 𝔼[d] → ℝ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦ Φ.realizeEuclidScalar relu hin hout x - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤ (576 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) ∧
      (Φ.neuronCount : ℝ) ≤
        (1723392 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) 2 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  let M : ℝ := (2 / ε) ^ (1 / (r : ℝ))
  have hM : 1 < M := one_lt_bandChoice hr hε2
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hf_mem := mem_sobolevTypeBall_iff.mp hf
  have hf₂ : MemLp f 2 volume := hf_mem.1
  have hε_half : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  let C_K : ℝ := Real.exp ((d : ℝ) * M * (17 / 8))
  have hCK_pos : 0 < C_K := Real.exp_pos _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdM_pos : 0 < (d : ℝ) * M := mul_pos hd_pos hM_pos
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (Complex.scaledBernsteinEllipse ((d : ℝ) * M) 4) :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const Complex.I)).differentiableOn
  have hF_bd : ∀ z ∈ Complex.scaledBernsteinEllipse ((d : ℝ) * M) 4,
      ‖Complex.exp (z * Complex.I)‖ ≤ C_K := fun z hz ↦ by
    have h1 := Complex.norm_exp_mul_I_le_of_mem_scaledBernsteinEllipse hdM_pos (by norm_num) hz
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [Complex.bernsteinSemiMinor_def]
    have hb : ((4 : ℝ) - (4 : ℝ)⁻¹) / 2 ≤ 17 / 8 := by norm_num
    exact mul_le_mul_of_nonneg_left hb hdM_pos.le
  have hK_bd : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M),
      ‖Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨Φ, hin, hout, hbl_err, hlen, hnc⟩ :=
    exists_ann_bandlimited_freqCube hd1 hM_pos (by norm_num : (2 : ℝ) < 4)
      hCK_pos zero_lt_one le_rfl hε_half hF_diff (fun _ _ ↦ rfl) hF_bd hK_bd
      (bandlimitSpectrum d M f) (fun x _ ↦ ofReal_bandlimitFn_eq_setIntegral hf₂ x)
  set C_F := ∫ ω in freqCube d M, ‖bandlimitSpectrum d M f ω‖
  have hCF_nn : 0 ≤ C_F := integral_nonneg fun ω ↦ norm_nonneg _
  have hCF_le1 : C_F ≤ 1 := integral_norm_bandlimitSpectrum_le_one hf
  have herr : l2CubeNorm (fun x ↦ Φ.realizeEuclidScalar relu hin hout x - f x) ≤ ε :=
    l2CubeNorm_approx_sub_le hr hε hf
      (Φ.continuous_realizeEuclidScalar continuous_relu hin hout) hbl_err
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by positivity
  have hΛ_bd : max 1 (Real.logb 2 (C_F * C_K / (ε / 2))) ≤
      ((r : ℝ) + 9) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
    have hM_bd : M ≤ 2 * ε ^ (-(1 / (r : ℝ))) := bandChoice_le_two_mul_rpow hr hε.1
    have hlog_CK : Real.logb 2 C_K ≤ (17 / 2 : ℝ) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
      have h1 : Real.logb 2 C_K = ((d : ℝ) * M * (17 / 8)) / Real.log 2 := by
        dsimp only [C_K]; rw [Real.logb, Real.log_exp]
      have h2 : ((d : ℝ) * M * (17 / 8)) / Real.log 2 ≤ 2 * ((d : ℝ) * M * (17 / 8)) := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [mul_nonneg hdM_pos.le (by norm_num : (0 : ℝ) ≤ 17 / 8)]
      have h3 : 2 * ((d : ℝ) * M * (17 / 8)) ≤
          (17 / 2 : ℝ) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hM_bd hd_pos.le
        nlinarith
      exact h1.le.trans (h2.trans h3)
    have hlog_eps : Real.logb 2 (2 / ε) ≤
        (1 / 2 + (r : ℝ)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 := logb_two_div_le hr hε
      have hcoef : 1 + 2 * (r : ℝ) ≤ (1 / 2 + (r : ℝ)) * (d : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ r by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hε.1.le _))
    have hrhs_ge1 : 1 ≤ ((r : ℝ) + 9) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [show (0 : ℝ) ≤ r by positivity])
          (by exact_mod_cast hd1))
        (one_le_rpow_neg_inv hr hε)
    refine max_le hrhs_ge1 ?_
    rcases eq_or_lt_of_le hCF_nn with hCF0 | hCF_pos
    · rw [← hCF0, zero_mul, zero_div, Real.logb_zero]
      exact zero_le_one.trans hrhs_ge1
    · have hle : C_F * C_K / (ε / 2) ≤ C_K * (2 / ε) := by
        rw [show C_F * C_K / (ε / 2) = C_F * (C_K * (2 / ε)) by ring]
        exact (mul_le_mul_of_nonneg_right hCF_le1
          (mul_nonneg hCK_pos.le (div_pos two_pos hε.1).le)).trans_eq (one_mul _)
      calc Real.logb 2 (C_F * C_K / (ε / 2))
          ≤ Real.logb 2 (C_K * (2 / ε)) :=
            Real.logb_le_logb_of_le one_lt_two
              (div_pos (mul_pos hCF_pos hCK_pos) hε_half.1) hle
        _ = Real.logb 2 C_K + Real.logb 2 (2 / ε) :=
            Real.logb_mul hCK_pos.ne' (div_pos two_pos hε.1).ne'
        _ ≤ ((r : ℝ) + 9) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by
            calc Real.logb 2 C_K + Real.logb 2 (2 / ε)
                ≤ (17 / 2 : ℝ) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) +
                    (1 / 2 + (r : ℝ)) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) :=
                  add_le_add hlog_CK hlog_eps
              _ = ((r : ℝ) + 9) * (d : ℝ) * ε ^ (-(1 / (r : ℝ))) := by ring
  have hΛ_sq : (max 1 (Real.logb 2 (C_F * C_K / (ε / 2)))) ^ 2 ≤
      ((r : ℝ) + 9) ^ 2 * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) := by
    have h0 : 0 ≤ max 1 (Real.logb 2 (C_F * C_K / (ε / 2))) := zero_le_one.trans (le_max_left _ _)
    have hsq := pow_le_pow_left₀ h0 hΛ_bd 2
    have hexp : (ε ^ (-(1 / (r : ℝ)))) ^ 2 = ε ^ (-(2 / (r : ℝ))) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.1.le]
      congr 1; push_cast; ring
    calc (max 1 (Real.logb 2 (C_F * C_K / (ε / 2)))) ^ 2
        ≤ (((r : ℝ) + 9) * (d : ℝ) * ε ^ (-(1 / (r : ℝ)))) ^ 2 := hsq
      _ = ((r : ℝ) + 9) ^ 2 * (d : ℝ) ^ 2 * (ε ^ (-(1 / (r : ℝ)))) ^ 2 := by ring
      _ = ((r : ℝ) + 9) ^ 2 * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) := by rw [hexp]
  refine ⟨Φ, hin, hout, herr, ?_, ?_⟩
  · calc (Φ.length : ℝ)
        ≤ 576 * (max 1 (Real.logb 2 (C_F * C_K / (ε / 2)))) ^ 2 := hlen
      _ ≤ 576 * (((r : ℝ) + 9) ^ 2 * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hΛ_sq (by norm_num)
      _ = (576 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) := by ring
  · have hcf_fac : C_F ^ 2 / (ε / 2) ^ 2 ≤ 4 * ε ^ (-2 : ℝ) := by
      have hCF_sq : C_F ^ 2 ≤ 1 := by nlinarith
      rw [← inv_sq_eq_rpow_neg_two hε.1.le]
      calc C_F ^ 2 / (ε / 2) ^ 2
          = 4 * C_F ^ 2 / ε ^ 2 := by ring
        _ ≤ 4 * 1 / ε ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
        _ = 4 * (ε ^ 2)⁻¹ := by ring
    have hexp : ε ^ (-2 : ℝ) * ε ^ (-(2 / (r : ℝ))) = ε ^ (-(2 + 2 / (r : ℝ))) := by
      rw [← Real.rpow_add hε.1]
      congr 1; ring
    calc (Φ.neuronCount : ℝ)
        ≤ 430848 * (C_F ^ 2 / (ε / 2) ^ 2) *
            (max 1 (Real.logb 2 (C_F * C_K / (ε / 2)))) ^ 2 := hnc
      _ ≤ 430848 * (4 * ε ^ (-2 : ℝ)) *
            (((r : ℝ) + 9) ^ 2 * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcf_fac (by norm_num)) hΛ_sq
            (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
              (Real.rpow_nonneg hε.1.le _)))
      _ = (1723392 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 *
            (ε ^ (-2 : ℝ) * ε ^ (-(2 / (r : ℝ)))) := by ring
      _ = (1723392 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ))) := by
          rw [hexp]

/-- Canonical `MLPSpec` form of Theorem 4, exposing the
`annToMLPSpec` realization and `mlpNeuronCount` directly. -/
theorem strict_sobolev_rs_mlp {d r : ℕ} {ε : ℝ} {f : 𝔼[d] → ℝ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦
        castVec (hout.symm.trans Φ.dimAt_length.symm)
          ((annToMLPSpec Φ relu).realize (annToMLPParameters Φ relu)
            (castVec hin x.ofLp)) 0 - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤ (576 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) ∧
      (mlpNeuronCount Φ : ℝ) ≤
        (1723392 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ))) := by
  obtain ⟨Φ, hin, hout, herr, hlen, hnc⟩ := strict_sobolev_rs hd hr hε hf
  refine ⟨Φ, hin, hout, ?_, hlen, ?_⟩
  · simpa only [realizeEuclidScalar_eq_annToMLPSpec] using herr
  · simpa only [mlpNeuronCount_eq_neuronCount] using hnc

/-- **Theorem 4** (, asymptotic form as `ε → 0⁺`):
for `d ≥ 2`, `r ≥ 1`, and `f ∈ ℬ_{2r, 2}`, there exists a family `Φ ε` of deep ReLU networks
achieving `‖Φ ε - f‖_{L^2(B)} ≤ ε` for every `ε > 0`, with depth `O(d^2 * ε^{-2/r})` and
hidden-neuron count `O(d^2 * ε^{-(2 + 2/r)})` as `ε → 0⁺`. -/
theorem strict_sobolev_rs_isBigO {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) :
    ∃ (Φ : ℝ → ANN) (hin : ∀ ε, (Φ ε).inDim = d) (hout : ∀ ε, (Φ ε).outDim = 1),
      (∀ ε, 0 < ε →
        l2CubeNorm (fun x ↦ (Φ ε).realizeEuclidScalar relu (hin ε) (hout ε) x - f x) ≤ ε) ∧
      (fun ε ↦ ((Φ ε).length : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ)))) ∧
      (fun ε ↦ ((Φ ε).neuronCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ)))) := by
  let L₀ : AffineLayer d 1 := ⟨0, 0⟩
  let defaultANN : ANN := ANN.single L₀
  let hex := fun (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) ↦ strict_sobolev_rs hd hr hε hf
  let Φ : ℝ → ANN := fun ε ↦
    @dite _ (ε ∈ Set.Ioo (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hε ↦ (hex ε hε).choose) (fun _ ↦ defaultANN)
  have hin : ∀ ε, (Φ ε).inDim = d := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose
    · exact ANN.inDim_single L₀
  have hout : ∀ ε, (Φ ε).outDim = 1 := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose_spec.choose
    · exact ANN.outDim_single L₀
  have hspec : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1),
      l2CubeNorm (fun x ↦ (Φ ε).realizeEuclidScalar relu (hin ε) (hout ε) x - f x) ≤ ε ∧
      ((Φ ε).length : ℝ) ≤ (576 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) ∧
      ((Φ ε).neuronCount : ℝ) ≤
        (1723392 * ((r : ℝ) + 9) ^ 2) * (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ))) := by
    intro ε hε
    have hΦ : Φ ε = (hex ε hε).choose := by dsimp only [Φ]; split_ifs; rfl
    obtain ⟨herr, hlen, hnc⟩ := (hex ε hε).choose_spec.choose_spec.choose_spec
    refine ⟨?_, hΦ ▸ hlen, hΦ ▸ hnc⟩
    convert herr using 2
    ext x
    have hsub : ∀ {Φ₁ Φ₂ : ANN} (hEq : Φ₁ = Φ₂)
        (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
        (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
        Φ₁.realizeEuclidScalar relu hi₁ ho₁ x = Φ₂.realizeEuclidScalar relu hi₂ ho₂ x := by
      rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
    exact congrArg (· - f x) (hsub hΦ (hin ε) (hout ε) _ _)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds one_pos)
  refine ⟨Φ, hin, hout, ?_, ?_, ?_⟩
  · intro ε hε
    by_cases hε1 : ε < 1
    · exact (hspec ε ⟨hε, hε1⟩).1
    · push Not at hε1
      have hΦ : Φ ε = defaultANN := by
        dsimp only [Φ]; split_ifs with hmem
        · exact (hε1.not_gt hmem.2).elim
        · rfl
      have hzero : ∀ x : 𝔼[d], (Φ ε).realizeEuclidScalar relu (hin ε) (hout ε) x = 0 := fun x ↦ by
        have hsub : ∀ {Φ₁ Φ₂ : ANN} (hEq : Φ₁ = Φ₂)
            (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
            (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
            Φ₁.realizeEuclidScalar relu hi₁ ho₁ x = Φ₂.realizeEuclidScalar relu hi₂ ho₂ x := by
          rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
        rw [hsub hΦ (hin ε) (hout ε) (ANN.inDim_single L₀) (ANN.outDim_single L₀)]
        rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
        dsimp only [defaultANN]
        simp [L₀, ANN.realize_single, AffineLayer.eval_apply]
      simp_rw [hzero]
      exact (l2CubeNorm_neg_le_one_of_mem_sobolevTypeBall hf).trans hε1
  · refine IsBigO.of_bound (576 * ((r : ℝ) + 9) ^ 2) (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, hlen, -⟩ := hspec ε hε
    have hrhs_nn : 0 ≤ (d : ℝ) ^ 2 * ε ^ (-(2 / (r : ℝ))) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hε.1.le _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith
  · refine IsBigO.of_bound (1723392 * ((r : ℝ) + 9) ^ 2) (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, -, hnc⟩ := hspec ε hε
    have hrhs_nn : 0 ≤ (d : ℝ) ^ 2 * ε ^ (-(2 + 2 / (r : ℝ))) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hε.1.le _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith

end Papers.arxiv_2301_04605
