module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import Papers.arxiv_2311_04696.Asymmetry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Noise-Perturbed GEM Robustness and Entropy Power Bounds (Section 4)

This module formalizes Section 4 of Purkayastha and Song (`arXiv:2311.04696v7`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `IsNoisePerturbedGEM` and additive convolution laws for independent perturbations (`eq:ANM_eps`).
* De Bruijn strict monotonicity of Gaussian-smoothed differential entropy, the Gaussian comparison
  upper bound `toReal_diffEntropy_conv_gaussianReal_le`, Theorem 1
  (`robustness_entropy_upper_bound`), and unconditional existence of the dominating Gaussian noise
  variance `σ'` (`exists_gaussian_entropy_upper_param`).
* The Fisher-information signal-to-noise criterion (`eq:s2n`,
  `asymmetryCoeff_noisy_pos_of_fisherInfo_lt`, `asymmetryCoeff_noisy_pos_of_contracting`).
* Section 4.2 Entropy Power Inequality bounds under expanding dynamics
  (`diffEntropy_conv_ge_max_of_hasLocationScore`, `asymmetryCoeff_noisy_neg_of_expanding`).
* Concrete contracting Gaussian and expanding non-Gaussian bimodal NPGEM witnesses.
-/

public section

namespace Papers.arxiv_2311_04696

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Noise-perturbed GEMs and convolution laws -/

section NPGEM

/-- Noise-perturbed generative exposure mapping: on a probability space `(Ω, P)`,
`Y_star = g(X) + ε` where the additive noise `ε` lies in `L²(P)` with zero mean `E[ε] = 0` and
variance `Var[ε; P] = σ`. -/
def IsNoisePerturbedGEM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (g : ℝ → ℝ) (ε Y_star : Ω → ℝ) (σ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ω, Y_star ω = g (X ω) + ε ω) ∧ MemLp ε 2 P ∧
    (∫ ω, ε ω ∂P = 0) ∧ Var[ε; P] = σ

/-- Unapplied definitional equality for `IsNoisePerturbedGEM`. -/
theorem isNoisePerturbedGEM_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    IsNoisePerturbedGEM (Ω := Ω) P = fun X g ε Y_star σ ↦
      IsProbabilityMeasure P ∧ (∀ ω, Y_star ω = g (X ω) + ε ω) ∧ MemLp ε 2 P ∧
        (∫ ω, ε ω ∂P = 0) ∧ Var[ε; P] = σ := by
  rfl

/-- Characterization of `IsNoisePerturbedGEM`. -/
@[simp, grind =]
theorem isNoisePerturbedGEM_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ} {σ : ℝ} :
    IsNoisePerturbedGEM P X g ε Y_star σ ↔
      IsProbabilityMeasure P ∧ (∀ ω, Y_star ω = g (X ω) + ε ω) ∧ MemLp ε 2 P ∧
        (∫ ω, ε ω ∂P = 0) ∧ Var[ε; P] = σ := by
  rfl

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ} {σ : ℝ}

theorem IsNoisePerturbedGEM.isProbabilityMeasure (h : IsNoisePerturbedGEM P X g ε Y_star σ) :
    IsProbabilityMeasure P := h.1

theorem IsNoisePerturbedGEM.output_eq (h : IsNoisePerturbedGEM P X g ε Y_star σ) (ω : Ω) :
    Y_star ω = g (X ω) + ε ω := h.2.1 ω

theorem IsNoisePerturbedGEM.memLp_noise (h : IsNoisePerturbedGEM P X g ε Y_star σ) :
    MemLp ε 2 P := h.2.2.1

theorem IsNoisePerturbedGEM.integral_noise_eq_zero (h : IsNoisePerturbedGEM P X g ε Y_star σ) :
    ∫ ω, ε ω ∂P = 0 := h.2.2.2.1

theorem IsNoisePerturbedGEM.variance_noise_eq (h : IsNoisePerturbedGEM P X g ε Y_star σ) :
    Var[ε; P] = σ := h.2.2.2.2

theorem IsNoisePerturbedGEM.variance_noise_nonneg (h : IsNoisePerturbedGEM P X g ε Y_star σ) :
    0 ≤ σ := h.variance_noise_eq ▸ variance_nonneg ε P

end

/-- If `X` and `ε` are independent and `g` is measurable, then the law of `g ∘ X + ε` equals the
additive convolution `(P.map (g ∘ X)) ∗ (P.map ε)`. -/
theorem map_comp_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X ε : Ω → ℝ} {g : ℝ → ℝ} (hind : IndepFun X ε P)
    (hX : AEMeasurable X P) (hg : Measurable g) (hε : AEMeasurable ε P) :
    P.map (fun ω ↦ g (X ω) + ε ω) = P.map (g ∘ X) ∗ P.map ε := by
  have hgX : AEMeasurable (g ∘ X) P := hg.aemeasurable.comp_aemeasurable hX
  have hind' : IndepFun (g ∘ X) ε P := hind.comp hg measurable_id
  simpa [Pi.add_def, Function.comp_def] using hind'.map_add_eq_map_conv_map₀ hgX hε

/-- Convolution law for an NPGEM with noise `ε` independent of exposure `X`. -/
theorem IsNoisePerturbedGEM.map_output_eq_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ} {σ : ℝ}
    (hnp : IsNoisePerturbedGEM P X g ε Y_star σ) (hind : IndepFun X ε P)
    (hX : AEMeasurable X P) (hg : Measurable g) :
    P.map Y_star = P.map (g ∘ X) ∗ P.map ε := by
  let _ := hnp.isProbabilityMeasure
  rw [show Y_star = fun ω ↦ g (X ω) + ε ω from funext hnp.output_eq]
  exact map_comp_add_eq_conv_of_indepFun hind hX hg hnp.memLp_noise.aemeasurable

/-- Comparison NPGEM convolution identity: if `Z ~ N(0, 1)` is independent of `X` and `0 ≤ σ'`,
then `g(X) + √σ' * Z` has law `P.map (g ∘ X) ∗ gaussianReal 0 σ'.toNNReal`. -/
theorem map_comp_add_sqrt_mul_eq_conv_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {g : ℝ → ℝ}
    (hXZ : IndepFun X Z P) (hX : AEMeasurable X P) (hg : Measurable g)
    (hZ : HasLaw Z (gaussianReal 0 1) P) {σ' : ℝ} (hσ' : 0 ≤ σ') :
    P.map (fun ω ↦ g (X ω) + Real.sqrt σ' * Z ω) =
      P.map (g ∘ X) ∗ gaussianReal 0 σ'.toNNReal := by
  have hind : IndepFun (g ∘ X) (fun ω ↦ Real.sqrt σ' * Z ω) P :=
    hXZ.comp hg (measurable_const_mul (Real.sqrt σ'))
  have hZ_meas : AEMeasurable Z P := hZ.aemeasurable
  have hZ_mul : P.map (fun ω ↦ Real.sqrt σ' * Z ω) = gaussianReal 0 σ'.toNNReal := by
    have hZ_eq : P.map Z = gaussianReal 0 1 := hZ.map_eq
    have hmap : P.map (fun ω ↦ Real.sqrt σ' * Z ω) = (P.map Z).map (Real.sqrt σ' * ·) := by
      rw [((measurable_const_mul (Real.sqrt σ')).aemeasurable.map_map_of_aemeasurable
        hZ_meas)]
      rfl
    rw [hmap, hZ_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hσ', hσ']
  have hgX : AEMeasurable (g ∘ X) P := hg.aemeasurable.comp_aemeasurable hX
  have hconv := hind.map_add_eq_map_conv_map₀ hgX
    ((measurable_const_mul _).aemeasurable.comp_aemeasurable hZ_meas)
  simpa [Pi.add_def, Function.comp_def, hZ_mul] using hconv

/-- When `g ∘ X ∈ L²(P)`, the contaminated output `Y_star` of an NPGEM has finite second moment
and satisfies `diffEntropy (P.map Y_star) ≠ ⊤` even without assuming `X ⟂ ε`. -/
theorem IsNoisePerturbedGEM.diffEntropy_map_output_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ}
    {σ : ℝ} (hnp : IsNoisePerturbedGEM P X g ε Y_star σ) (hgX : MemLp (g ∘ X) 2 P) :
    MemLp id 2 (P.map Y_star) ∧ diffEntropy (P.map Y_star) ≠ ⊤ := by
  let _ := hnp.isProbabilityMeasure
  have hY_mem : MemLp Y_star 2 P := by
    have hsum : MemLp (fun ω ↦ g (X ω) + ε ω) 2 P := hgX.add hnp.memLp_noise
    simpa only [show Y_star = fun ω ↦ g (X ω) + ε ω from funext hnp.output_eq] using hsum
  have hm2 : MemLp id 2 (P.map Y_star) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY_mem.aestronglyMeasurable.aemeasurable).mpr
      hY_mem
  have _ : IsProbabilityMeasure (P.map Y_star) :=
    (Measure.isProbabilityMeasure_map_iff hY_mem.aestronglyMeasurable.aemeasurable).mpr
      inferInstance
  exact ⟨hm2, diffEntropy_ne_top_of_memLp_two hm2⟩

end NPGEM

/-! ### 2. De Bruijn monotonicity, Gaussian comparison, and Theorem 1 (`lem:robustness`) -/

section Theorem1

/-- By de Bruijn's identity, `s ↦ (diffEntropy (μ_Y ∗ gaussianReal 0 s.toNNReal)).toReal` is
strictly increasing on `(0, ∞)` whenever `μ_Y` has finite second moment. -/
theorem strictMonoOn_toReal_diffEntropy_conv_gaussianReal {μ_Y : Measure ℝ}
    [IsProbabilityMeasure μ_Y] (h2 : MemLp id 2 μ_Y) :
    StrictMonoOn (fun s : ℝ ↦ (diffEntropy (μ_Y ∗ gaussianReal 0 s.toNNReal)).toReal)
      (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s (hs : 0 < s) ↦
      (hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hs).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  have hs_pos : 0 < s := by rwa [interior_Ioi] at hs
  rw [(hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hs_pos).deriv]
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs_pos).ne'
  have hscore := hasLocationScore_gaussianSmoothedScore μ_Y hs_ne
  simpa using mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) hscore.toReal_locationFisherInfo_pos

/-- Monotone increasing version of `strictMonoOn_toReal_diffEntropy_conv_gaussianReal`. -/
theorem monotoneOn_toReal_diffEntropy_conv_gaussianReal {μ_Y : Measure ℝ}
    [IsProbabilityMeasure μ_Y] (h2 : MemLp id 2 μ_Y) :
    MonotoneOn (fun s : ℝ ↦ (diffEntropy (μ_Y ∗ gaussianReal 0 s.toNNReal)).toReal)
      (Set.Ioi 0) :=
  (strictMonoOn_toReal_diffEntropy_conv_gaussianReal h2).monotoneOn

/-- Exact Gaussian-perturbation differential entropy upper bound via de Bruijn's identity and the
Blachman–Stam / data-processing inequality:
`H(μ_Y ∗ N(0, σ')) ≤ H(μ_Y) + (1 / 2) * log (σ' * I(μ_Y) + 1)`. -/
theorem toReal_diffEntropy_conv_gaussianReal_le {μ_Y : Measure ℝ} {ρ_Y : Lp ℝ 2 μ_Y}
    (hρ : HasLocationScore μ_Y ρ_Y) (h2 : MemLp id 2 μ_Y) {σ' : ℝ} (hσ' : 0 < σ') :
    (diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal)).toReal ≤
      (diffEntropy μ_Y).toReal +
        (1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) := by
  let _ := hρ.isProbabilityMeasure
  set J : ℝ := (locationFisherInfo μ_Y).toReal
  have hJ_pos : 0 < J := hρ.toReal_locationFisherInfo_pos
  let φ : ℝ → ℝ := fun u ↦
    (diffEntropy (μ_Y ∗ gaussianReal 0 u.toNNReal)).toReal - (1 / 2 : ℝ) * Real.log (u * J + 1)
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt φ
        (2⁻¹ * ((locationFisherInfo (μ_Y ∗ gaussianReal 0 s.toNNReal)).toReal -
          J / (s * J + 1))) s := by
    have hpos : 0 < s * J + 1 := by positivity
    have hlin : HasDerivAt (fun u : ℝ ↦ u * J + 1) J s := by
      simpa using ((hasDerivAt_id s).mul_const J).add_const 1
    have hlog : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u * J + 1))
        (2⁻¹ * (J / (s * J + 1))) s := by
      simpa [one_div, mul_comm, mul_div_assoc] using (hlin.log hpos.ne').const_mul (1 / 2 : ℝ)
    exact ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 hs).sub hlog).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s (hs : 0 < s) ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (by rwa [interior_Ioi] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_pos : 0 < s := by rwa [interior_Ioi] at hs
    rw [(hderiv s hs_pos).deriv]
    have hbs := hρ.toReal_locationFisherInfo_conv_le
      (hasLocationScore_gaussianReal 0 (Real.toNNReal_pos.mpr hs_pos).ne')
    rw [locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal,
      Real.coe_toNNReal _ hs_pos.le] at hbs
    have hfrac : (J * s⁻¹) / (J + s⁻¹) = J / (s * J + 1) := by
      rw [div_eq_div_iff (add_pos hJ_pos (inv_pos.mpr hs_pos)).ne' (by positivity)]
      field_simp [hs_pos.ne']
    linarith
  have hlim_log : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u * J + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u * J + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_φ : Tendsto φ (𝓝[>] 0) (𝓝 (diffEntropy μ_Y).toReal) := by
    simpa [φ] using (hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2).sub hlim_log
  have hle_ev : ∀ᶠ u : ℝ in 𝓝[>] 0, φ σ' ≤ φ u := by
    filter_upwards [Ioo_mem_nhdsGT hσ'] with u hu
    exact hanti hu.1 hσ' hu.2.le
  have hφ_le : φ σ' ≤ (diffEntropy μ_Y).toReal := ge_of_tendsto hlim_φ hle_ev
  dsimp only [φ] at hφ_le
  linarith

/-- Measure-level Gaussian comparison entropy bound: if a measure `μ_Y_star` has
`diffEntropy μ_Y_star ≠ ⊥` and `diffEntropy μ_Y_star ≤ diffEntropy (μ_Y ∗ N(0, σ'))` for some
`σ' > 0`, then `H(μ_Y_star) ≤ H(μ_Y) + (1 / 2) * log (σ' * I(μ_Y) + 1)`. -/
theorem robustness_entropy_upper_bound {μ_Y μ_Y_star : Measure ℝ} {ρ_Y : Lp ℝ 2 μ_Y}
    (hρ : HasLocationScore μ_Y ρ_Y) (h2 : MemLp id 2 μ_Y)
    {σ' : ℝ} (hσ' : 0 < σ') (h_ne_bot : diffEntropy μ_Y_star ≠ ⊥)
    (h_dom : diffEntropy μ_Y_star ≤ diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal)) :
    (diffEntropy μ_Y_star).toReal ≤
      (diffEntropy μ_Y).toReal +
        (1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) := by
  let _ := hρ.isProbabilityMeasure
  have hfin : diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal) =
      ((-gaussianSmoothedNegentropy μ_Y σ' : ℝ) : EReal) :=
    diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2 hσ'
  exact (EReal.toReal_le_toReal h_dom h_ne_bot (hfin ▸ EReal.coe_ne_top _)).trans
    (toReal_diffEntropy_conv_gaussianReal_le hρ h2 hσ')

/-- Random-variable form of the Gaussian comparison entropy bound for `Y_star` with
`diffEntropy (P.map Y_star) ≠ ⊥` dominated by `g(X) + √σ' * Z` (`Z ~ N(0, 1)`, `X ⟂ Z`). -/
theorem diffEntropy_map_le_add_half_log_locationFisherInfo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z Y_star : Ω → ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hX : AEMeasurable X P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hXZ : IndepFun X Z P)
    {ρ_Y : Lp ℝ 2 (P.map (g ∘ X))}
    (hρ : HasLocationScore (P.map (g ∘ X)) ρ_Y) (h2 : MemLp (g ∘ X) 2 P)
    {σ' : ℝ} (hσ' : 0 < σ') (h_ne_bot : diffEntropy (P.map Y_star) ≠ ⊥)
    (h_dom : diffEntropy (P.map Y_star) ≤
      diffEntropy (P.map (fun ω ↦ g (X ω) + Real.sqrt σ' * Z ω))) :
    (diffEntropy (P.map Y_star)).toReal ≤
      (diffEntropy (P.map (g ∘ X))).toReal +
        (1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo (P.map (g ∘ X))).toReal + 1) := by
  have hgX : AEMeasurable (g ∘ X) P := hg.aemeasurable.comp_aemeasurable hX
  have h2_map : MemLp id 2 (P.map (g ∘ X)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hgX).mpr h2
  rw [map_comp_add_sqrt_mul_eq_conv_gaussianReal hXZ hX hg hZ hσ'.le] at h_dom
  exact robustness_entropy_upper_bound hρ h2_map hσ' h_ne_bot h_dom

/-- Divergence of Gaussian-smoothed differential entropy to `+∞` as `s → +∞`, justifying
existence of a dominating Gaussian variance `σ'` for any `μ_Y_star` with `diffEntropy ≠ ⊤`. -/
theorem tendsto_toReal_diffEntropy_conv_gaussianReal_atTop {μ_Y : Measure ℝ}
    [IsProbabilityMeasure μ_Y] (h2 : MemLp id 2 μ_Y) :
    Tendsto (fun s : ℝ ↦ (diffEntropy (μ_Y ∗ gaussianReal 0 s.toNNReal)).toReal) atTop atTop := by
  set V : ℝ := ProbabilityTheory.variance id μ_Y
  have hV_nn : 0 ≤ V := variance_nonneg id μ_Y
  have h_log : Tendsto
      (fun s : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V + s))) atTop atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ V + s) atTop atTop := tendsto_atTop_add_const_left _ V tendsto_id
    have h2' : Tendsto (fun s : ℝ ↦ 2 * Real.pi * Real.exp 1 * (V + s)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) h1
    exact Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp h2')
  have h_tail : Tendsto (fun s : ℝ ↦ -(V / (2 * s))) atTop (𝓝 0) := by
    rw [show (fun s : ℝ ↦ -(V / (2 * s))) = fun s ↦ (-(V / 2)) * s⁻¹ from
      funext fun _ ↦ by ring]
    simpa using tendsto_inv_atTop_zero.const_mul (-(V / 2))
  refine tendsto_atTop_mono' atTop ?_ (h_log.atTop_add h_tail)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hdecomp := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 hs
  have hkl := ENNReal.toReal_le_of_le_ofReal (div_nonneg hV_nn (by positivity))
    (klDiv_conv_gaussianReal_add_le h2 hs)
  linarith

/-- Unconditional existence of `σ' > 0` such that `H(μ_Y_star) ≤ H(μ_Y ∗ N(0, σ'))` whenever
`diffEntropy μ_Y_star ≠ ⊤` and `MemLp id 2 μ_Y`. -/
theorem exists_gaussian_entropy_upper_param {μ_Y μ_Y_star : Measure ℝ}
    [IsProbabilityMeasure μ_Y]
    (h2 : MemLp id 2 μ_Y) (h_ne_top : diffEntropy μ_Y_star ≠ ⊤) :
    ∃ σ' : ℝ, 0 < σ' ∧
      diffEntropy μ_Y_star ≤ diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal) := by
  have hev := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_toReal_diffEntropy_conv_gaussianReal_atTop h2).eventually
      (eventually_ge_atTop (diffEntropy μ_Y_star).toReal))).exists
  obtain ⟨σ', hσ', hle⟩ := hev
  have hfin : diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal) =
      (((diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal)).toReal : ℝ) : EReal) := by
    rw [diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2 hσ', EReal.toReal_coe]
  refine ⟨σ', hσ', ?_⟩
  by_cases hbot : diffEntropy μ_Y_star = ⊥
  · rw [hbot]; exact bot_le
  · rw [← EReal.coe_toReal h_ne_top hbot, hfin]
    exact EReal.coe_le_coe_iff.mpr hle

/-- NPGEM corollary: if `g ∘ X ∈ L²(P)`, there exists `σ' > 0` with
`diffEntropy (P.map Y_star) ≤ diffEntropy (P.map (fun ω ↦ g (X ω) + √σ' * Z ω))`. -/
theorem IsNoisePerturbedGEM.exists_gaussian_entropy_upper_param
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ} {σ : ℝ}
    (hnp : IsNoisePerturbedGEM P X g ε Y_star σ)
    (hg : Measurable g) (hX : AEMeasurable X P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hXZ : IndepFun X Z P)
    (hgX : MemLp (g ∘ X) 2 P) :
    ∃ σ' : ℝ, 0 < σ' ∧
      diffEntropy (P.map Y_star) ≤
        diffEntropy (P.map (fun ω ↦ g (X ω) + Real.sqrt σ' * Z ω)) := by
  let _ := hnp.isProbabilityMeasure
  have hgX_meas : AEMeasurable (g ∘ X) P := hg.aemeasurable.comp_aemeasurable hX
  have _ : IsProbabilityMeasure (P.map (g ∘ X)) :=
    (Measure.isProbabilityMeasure_map_iff hgX_meas).mpr inferInstance
  have h2_map : MemLp id 2 (P.map (g ∘ X)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hgX_meas).mpr hgX
  obtain ⟨_, h_ne_top⟩ := hnp.diffEntropy_map_output_ne_top hgX
  obtain ⟨σ', hσ', hle⟩ :=
    Papers.arxiv_2311_04696.exists_gaussian_entropy_upper_param h2_map h_ne_top
  refine ⟨σ', hσ', ?_⟩
  rwa [map_comp_add_sqrt_mul_eq_conv_gaussianReal hXZ hX hg hZ hσ'.le]

end Theorem1

/-! ### 3. Signal-to-noise Fisher information criterion (`eq:s2n`) -/

section SignalToNoise

/-- Equivalence between `(1 / 2) * log (σ' * I(μ_Y) + 1) < C_{X → Y}` and the upper Fisher
information bound `I(μ_Y) < (exp (2 C_{X → Y}) - 1) / σ'`, together with the identity
`(exp (2 C_{X → Y}) - exp (2 C_{X → X})) / σ' = (exp (2 C_{X → Y}) - 1) / σ'`. -/
theorem half_log_sigma_mul_locationFisherInfo_lt_asymmetryCoeff_iff
    {μ_X μ_Y : Measure ℝ} {σ' : ℝ} (hσ' : 0 < σ') :
    ((1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) < asymmetryCoeff μ_X μ_Y ↔
        (locationFisherInfo μ_Y).toReal < (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - 1) / σ') ∧
      (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - Real.exp (2 * asymmetryCoeff μ_X μ_X)) / σ' =
        (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - 1) / σ' := by
  have hpos : 0 < σ' * (locationFisherInfo μ_Y).toReal + 1 := by
    have := ENNReal.toReal_nonneg (a := locationFisherInfo μ_Y)
    positivity
  refine ⟨?_, by simp⟩
  rw [show (1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) <
        asymmetryCoeff μ_X μ_Y ↔
      Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) < 2 * asymmetryCoeff μ_X μ_Y by
      constructor <;> intro h <;> linarith,
    Real.log_lt_iff_lt_exp hpos, lt_div_iff₀' hσ']
  constructor <;> intro h <;> linarith

/-- Automatic positivity of `C_{X → Y}` from the Fisher-information SNR bound when `μ_X, μ_Y`
have finite differential entropy. -/
theorem asymmetryCoeff_pos_of_fisherInfo_lt {μ_X μ_Y : Measure ℝ} {ρ_Y : Lp ℝ 2 μ_Y}
    {σ' : ℝ} (hσ' : 0 < σ') (hρ : HasLocationScore μ_Y ρ_Y)
    (hX_bot : diffEntropy μ_X ≠ ⊥) (hX_top : diffEntropy μ_X ≠ ⊤)
    (hY_bot : diffEntropy μ_Y ≠ ⊥) (hY_top : diffEntropy μ_Y ≠ ⊤)
    (hs2n : (locationFisherInfo μ_Y).toReal <
      (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - 1) / σ') :
    0 < asymmetryCoeff μ_X μ_Y ∧ diffEntropy μ_Y < diffEntropy μ_X := by
  have hpos : 0 < (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - 1) / σ' :=
    hρ.toReal_locationFisherInfo_pos.trans hs2n
  have hgt : 1 < Real.exp (2 * asymmetryCoeff μ_X μ_Y) := by
    linarith [(div_pos_iff_of_pos_right hσ').mp hpos]
  have hC : 0 < asymmetryCoeff μ_X μ_Y := by linarith [Real.one_lt_exp_iff.mp hgt]
  refine ⟨hC, ?_⟩
  rw [← EReal.coe_toReal hX_top hX_bot, ← EReal.coe_toReal hY_top hY_bot, EReal.coe_lt_coe_iff]
  rw [asymmetryCoeff_apply] at hC
  linarith

/-- Signal-to-noise preservation under contracting dynamics: if `μ_X, μ_Y, μ_Y_star` have finite
differential entropy (where `diffEntropy μ_Y_star ≠ ⊤` follows from `h_dom`),
`diffEntropy μ_Y_star ≤ diffEntropy (μ_Y ∗ N(0, σ'))`, and
`I(Y) < (exp (2 C_{X → Y}) - 1) / σ'`, then `0 < C_{X → Y^*}` and
`diffEntropy μ_Y_star < diffEntropy μ_X`. -/
theorem asymmetryCoeff_noisy_pos_of_fisherInfo_lt {μ_X μ_Y μ_Y_star : Measure ℝ}
    {ρ_Y : Lp ℝ 2 μ_Y}
    {σ' : ℝ} (hσ' : 0 < σ') (hρ : HasLocationScore μ_Y ρ_Y) (h2 : MemLp id 2 μ_Y)
    (hX_bot : diffEntropy μ_X ≠ ⊥) (hX_top : diffEntropy μ_X ≠ ⊤)
    (hYs_bot : diffEntropy μ_Y_star ≠ ⊥)
    (h_dom : diffEntropy μ_Y_star ≤ diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal))
    (hs2n : (locationFisherInfo μ_Y).toReal <
      (Real.exp (2 * asymmetryCoeff μ_X μ_Y) - 1) / σ') :
    0 < asymmetryCoeff μ_X μ_Y_star ∧ diffEntropy μ_Y_star < diffEntropy μ_X := by
  let _ := hρ.isProbabilityMeasure
  have hlog : (1 / 2 : ℝ) * Real.log (σ' * (locationFisherInfo μ_Y).toReal + 1) <
      asymmetryCoeff μ_X μ_Y :=
    (half_log_sigma_mul_locationFisherInfo_lt_asymmetryCoeff_iff (μ_X := μ_X) hσ').1.mpr hs2n
  have hub := robustness_entropy_upper_bound hρ h2 hσ' hYs_bot h_dom
  have hC : 0 < asymmetryCoeff μ_X μ_Y_star := by
    rw [asymmetryCoeff_apply] at hlog ⊢
    linarith
  have hfin : diffEntropy (μ_Y ∗ gaussianReal 0 σ'.toNNReal) =
      ((-gaussianSmoothedNegentropy μ_Y σ' : ℝ) : EReal) :=
    diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2 hσ'
  have hYs_top : diffEntropy μ_Y_star ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin ▸ EReal.coe_ne_top _) h_dom
  refine ⟨hC, ?_⟩
  rw [← EReal.coe_toReal hX_top hX_bot, ← EReal.coe_toReal hYs_top hYs_bot,
    EReal.coe_lt_coe_iff]
  rw [asymmetryCoeff_apply] at hC
  linarith

private lemma withDensity_restrict_isProbabilityMeasure_and_diffEntropy {𝒳 : Set ℝ} {f_X : ℝ → ℝ}
    (h𝒳 : MeasurableSet 𝒳) (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    IsProbabilityMeasure μ_X ∧ diffEntropy μ_X ≠ ⊥ ∧ diffEntropy μ_X ≠ ⊤ := by
  intro μ_X
  have hf_ind_log : (fun x ↦ 𝒳.indicator f_X x * Real.log (𝒳.indicator f_X x)) =
      𝒳.indicator (fun x ↦ f_X x * Real.log (f_X x)) :=
    funext fun x ↦ by by_cases hx : x ∈ 𝒳 <;> simp [hx]
  have hf_pdf : IsProbabilityDensity (𝒳.indicator f_X) :=
    ⟨Set.indicator_nonneg hf_nn, (integrable_indicator_iff h𝒳).mpr hf_int,
      by rw [integral_indicator h𝒳, hf_mass]⟩
  have hμ_eq : μ_X = volume.withDensity (fun x ↦ ENNReal.ofReal (𝒳.indicator f_X x)) :=
    (withDensity_ofReal_indicator_eq_restrict h𝒳 f_X).symm
  have _ : IsProbabilityMeasure μ_X := hμ_eq ▸ hf_pdf.isProbabilityMeasure_withDensity
  have h_ent : diffEntropy μ_X = ((shannonDiffEntropy (𝒳.indicator f_X) : ℝ) : EReal) := by
    rw [hμ_eq]
    exact diffEntropy_withDensity_ofReal_eq_shannonDiffEntropy hf_pdf
      (hf_ind_log ▸ (integrable_indicator_iff h𝒳).mpr hf_log)
  exact ⟨inferInstance, h_ent ▸ EReal.coe_ne_bot _, h_ent ▸ EReal.coe_ne_top _⟩

/-- Contracting GEM robustness: combining functional orthogonality, injectivity, and contracting
dynamics `HasContractingDynamics g 𝒳` with the SNR bound on `I(μ_X.map g)` and finite-entropy
dominance on `μ_Y_star` gives `0 < asymmetryCoeff μ_X (μ_X.map g)` and
`0 < asymmetryCoeff μ_X μ_Y_star`. -/
theorem asymmetryCoeff_noisy_pos_of_contracting {𝒳 : Set ℝ} {g f_X : ℝ → ℝ}
    {μ_Y_star : Measure ℝ} {σ' : ℝ}
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (horth : IsFunctionallyOrthogonal g f_X 𝒳) (hcontract : HasContractingDynamics g 𝒳)
    (hσ' : 0 < σ')
    {ρ_Y : Lp ℝ 2 (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g)}
    (hρ : HasLocationScore
      (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g) ρ_Y)
    (h2 : MemLp id 2
      (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g))
    (hYs_bot : diffEntropy μ_Y_star ≠ ⊥)
    (h_dom : diffEntropy μ_Y_star ≤
      diffEntropy
        ((((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g) ∗
          gaussianReal 0 σ'.toNNReal))
    (hs2n : (locationFisherInfo
      (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g)).toReal <
      (Real.exp (2 * (-((volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x|))) - 1) / σ') :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    0 < asymmetryCoeff μ_X (μ_X.map g) ∧ 0 < asymmetryCoeff μ_X μ_Y_star := by
  intro μ_X
  obtain ⟨_, hX_bot, hX_top⟩ := withDensity_restrict_isProbabilityMeasure_and_diffEntropy
    horth.isCompact.measurableSet hf_nn hf_int hf_mass hf_log
  have heq := asymmetryCoeff_eq_neg_mean_log_deriv hf_nn hf_int hf_mass hf_log hg_deriv hg_ne
    hg_inj horth
  dsimp only at heq
  rw [← heq] at hs2n
  exact ⟨asymmetryCoeff_pos_of_contracting hf_nn hf_int hf_mass hf_log hg_deriv hg_ne hg_inj
      horth hcontract,
    (asymmetryCoeff_noisy_pos_of_fisherInfo_lt hσ' hρ h2 hX_bot hX_top hYs_bot h_dom hs2n).1⟩

end SignalToNoise

/-! ### 4. Section 4.2 EPI bound under expanding dynamics -/

section ExpandingEPI

private lemma memLp_id_two_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add
    (hν2.comp_measurePreserving measurePreserving_snd)

/-- Entropy Power Inequality consequence (strict form): for probability measures `μ_Y, μ_ε` on `ℝ`
with Stein location scores and finite second moments,
`max H(μ_Y) H(μ_ε) < H(μ_Y ∗ μ_ε)` unconditionally (even if `H(μ_ε) < 0`). -/
theorem diffEntropy_conv_gt_max_of_hasLocationScore {μ_Y μ_ε : Measure ℝ}
    {ρ_Y : Lp ℝ 2 μ_Y} {ρ_ε : Lp ℝ 2 μ_ε}
    (hY : HasLocationScore μ_Y ρ_Y) (hε : HasLocationScore μ_ε ρ_ε)
    (hY2 : MemLp id 2 μ_Y) (hε2 : MemLp id 2 μ_ε) :
    max (diffEntropy μ_Y).toReal (diffEntropy μ_ε).toReal < (diffEntropy (μ_Y ∗ μ_ε)).toReal := by
  have hepi := hY.exp_two_mul_diffEntropy_add_le_conv hε hY2 hε2
  have hlt_Y : (diffEntropy μ_Y).toReal < (diffEntropy (μ_Y ∗ μ_ε)).toReal := by
    have hexp : Real.exp (2 * (diffEntropy μ_Y).toReal) <
        Real.exp (2 * (diffEntropy (μ_Y ∗ μ_ε)).toReal) := by
      linarith [Real.exp_pos (2 * (diffEntropy μ_ε).toReal)]
    linarith [Real.exp_lt_exp.mp hexp]
  have hlt_ε : (diffEntropy μ_ε).toReal < (diffEntropy (μ_Y ∗ μ_ε)).toReal := by
    have hexp : Real.exp (2 * (diffEntropy μ_ε).toReal) <
        Real.exp (2 * (diffEntropy (μ_Y ∗ μ_ε)).toReal) := by
      linarith [Real.exp_pos (2 * (diffEntropy μ_Y).toReal)]
    linarith [Real.exp_lt_exp.mp hexp]
  exact max_lt hlt_Y hlt_ε

/-- Weak Entropy Power Inequality bound `max H(μ_Y) H(μ_ε) ≤ H(μ_Y ∗ μ_ε)` under Stein
location scores and finite second moments. -/
theorem diffEntropy_conv_ge_max_of_hasLocationScore {μ_Y μ_ε : Measure ℝ}
    {ρ_Y : Lp ℝ 2 μ_Y} {ρ_ε : Lp ℝ 2 μ_ε}
    (hY : HasLocationScore μ_Y ρ_Y) (hε : HasLocationScore μ_ε ρ_ε)
    (hY2 : MemLp id 2 μ_Y) (hε2 : MemLp id 2 μ_ε) :
    max (diffEntropy μ_Y).toReal (diffEntropy μ_ε).toReal ≤ (diffEntropy (μ_Y ∗ μ_ε)).toReal :=
  (diffEntropy_conv_gt_max_of_hasLocationScore hY hε hY2 hε2).le

/-- Finiteness of differential entropy of `μ_Y ∗ μ_ε` under location score and `L²` assumptions. -/
theorem diffEntropy_conv_ne_bot_and_ne_top {μ_Y μ_ε : Measure ℝ}
    {ρ_Y : Lp ℝ 2 μ_Y} {ρ_ε : Lp ℝ 2 μ_ε}
    (hY : HasLocationScore μ_Y ρ_Y) (hε : HasLocationScore μ_ε ρ_ε)
    (hY2 : MemLp id 2 μ_Y) (hε2 : MemLp id 2 μ_ε) :
    diffEntropy (μ_Y ∗ μ_ε) ≠ ⊥ ∧ diffEntropy (μ_Y ∗ μ_ε) ≠ ⊤ := by
  let _ := hY.isProbabilityMeasure
  let _ := hε.isProbabilityMeasure
  have hc := hY.conv μ_ε
  have hm2 := memLp_id_two_conv hY2 hε2
  exact ⟨hc.diffEntropy_ne_bot hm2, hc.diffEntropy_ne_top hm2⟩

/-- Measure-level noise-perturbation robustness under expanding dynamics: if `μ_X` has finite
differential entropy and `C_{X → Y} < 0`, then convolving `μ_Y` with any independent noise `μ_ε`
with Stein score and finite second moment preserves `C_{X → Y^*} < 0`. -/
theorem asymmetryCoeff_noisy_neg_of_expanding {μ_X μ_Y μ_ε : Measure ℝ}
    {ρ_Y : Lp ℝ 2 μ_Y} {ρ_ε : Lp ℝ 2 μ_ε}
    (hX_bot : diffEntropy μ_X ≠ ⊥) (hX_top : diffEntropy μ_X ≠ ⊤)
    (hC : asymmetryCoeff μ_X μ_Y < 0)
    (hY : HasLocationScore μ_Y ρ_Y) (hε : HasLocationScore μ_ε ρ_ε)
    (hY2 : MemLp id 2 μ_Y) (hε2 : MemLp id 2 μ_ε) :
    asymmetryCoeff μ_X (μ_Y ∗ μ_ε) < 0 ∧ diffEntropy μ_X < diffEntropy (μ_Y ∗ μ_ε) := by
  have hepi := diffEntropy_conv_gt_max_of_hasLocationScore hY hε hY2 hε2
  have hlt_Y : (diffEntropy μ_Y).toReal < (diffEntropy (μ_Y ∗ μ_ε)).toReal :=
    (le_max_left _ _).trans_lt hepi
  have hC' : asymmetryCoeff μ_X (μ_Y ∗ μ_ε) < 0 := by
    rw [asymmetryCoeff_apply] at hC ⊢
    linarith
  obtain ⟨hc_bot, hc_top⟩ := diffEntropy_conv_ne_bot_and_ne_top hY hε hY2 hε2
  refine ⟨hC', ?_⟩
  rw [← EReal.coe_toReal hX_top hX_bot, ← EReal.coe_toReal hc_top hc_bot, EReal.coe_lt_coe_iff]
  rw [asymmetryCoeff_apply] at hC'
  linarith

/-- NPGEM random-variable formulation under expanding dynamics: if `diffEntropy (P.map X)` is
finite, `Y^* = g(X) + ε` with `X ⟂ ε`, and `C_{X → g(X)} < 0`, then
`H(Y^*) ≥ max {H(g(X)), H(ε)}` and `C_{X → Y^*} < 0`. -/
theorem IsNoisePerturbedGEM.asymmetryCoeff_map_output_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g : ℝ → ℝ} {ε Y_star : Ω → ℝ} {σ : ℝ}
    (hnp : IsNoisePerturbedGEM P X g ε Y_star σ)
    (hind : IndepFun X ε P) (hX : AEMeasurable X P) (hg : Measurable g)
    (hX_bot : diffEntropy (P.map X) ≠ ⊥) (hX_top : diffEntropy (P.map X) ≠ ⊤)
    (hC : asymmetryCoeff (P.map X) (P.map (g ∘ X)) < 0)
    {ρ_Y : Lp ℝ 2 (P.map (g ∘ X))} {ρ_ε : Lp ℝ 2 (P.map ε)}
    (hY : HasLocationScore (P.map (g ∘ X)) ρ_Y) (hε : HasLocationScore (P.map ε) ρ_ε)
    (hY2 : MemLp (g ∘ X) 2 P) :
    max (diffEntropy (P.map (g ∘ X))).toReal (diffEntropy (P.map ε)).toReal ≤
        (diffEntropy (P.map Y_star)).toReal ∧
      asymmetryCoeff (P.map X) (P.map Y_star) < 0 := by
  let _ := hnp.isProbabilityMeasure
  have hgX : AEMeasurable (g ∘ X) P := hg.aemeasurable.comp_aemeasurable hX
  have hY2_map : MemLp id 2 (P.map (g ∘ X)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hgX).mpr hY2
  have hε2_map : MemLp id 2 (P.map ε) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hnp.memLp_noise.aemeasurable).mpr
      hnp.memLp_noise
  rw [hnp.map_output_eq_conv hind hX hg]
  exact ⟨diffEntropy_conv_ge_max_of_hasLocationScore hY hε hY2_map hε2_map,
    (asymmetryCoeff_noisy_neg_of_expanding hX_bot hX_top hC hY hε hY2_map hε2_map).1⟩

/-- Expanding GEM robustness: combining `HasExpandingDynamics g 𝒳`, injectivity, and
`IsFunctionallyOrthogonal g f_X 𝒳` with independent additive noise `μ_ε` preserves
`asymmetryCoeff μ_X (μ_Y ∗ μ_ε) < 0`. -/
theorem asymmetryCoeff_noisy_neg_of_expanding_dynamics {𝒳 : Set ℝ} {g f_X : ℝ → ℝ}
    {μ_ε : Measure ℝ}
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (horth : IsFunctionallyOrthogonal g f_X 𝒳) (hexpand : HasExpandingDynamics g 𝒳)
    {ρ_Y : Lp ℝ 2 (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g)}
    {ρ_ε : Lp ℝ 2 μ_ε}
    (hY : HasLocationScore
      (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g) ρ_Y)
    (hε : HasLocationScore μ_ε ρ_ε)
    (hY2 : MemLp id 2
      (((volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map g))
    (hε2 : MemLp id 2 μ_ε) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    asymmetryCoeff μ_X (μ_X.map g ∗ μ_ε) < 0 := by
  intro μ_X
  obtain ⟨_, hX_bot, hX_top⟩ := withDensity_restrict_isProbabilityMeasure_and_diffEntropy
    horth.isCompact.measurableSet hf_nn hf_int hf_mass hf_log
  exact (asymmetryCoeff_noisy_neg_of_expanding hX_bot hX_top
    (asymmetryCoeff_neg_of_expanding hf_nn hf_int hf_mass hf_log hg_deriv hg_ne hg_inj
      horth hexpand)
    hY hε hY2 hε2).1

end ExpandingEPI

/-! ### 5. Concrete contracting and expanding NPGEM witnesses -/

section ConcreteWitnesses

/-- Contracting Gaussian NPGEM witness: on `P = N(0, 4) ⊗ N(0, 1)` with `X = Prod.fst`,
`g(x) = x / 2`, `ε = Prod.snd`, and `Y^* = g(X) + ε`, we have `Y ~ N(0, 1)`, `Y^* ~ N(0, 2)`,
`C_{X → Y} = log 2 > 0`, the SNR criterion `I(Y) = 1 < 3 = (exp(2 C_{X → Y}) - 1) / 1` holds,
and positivity persists: `C_{X → Y^*} = (1 / 2) log 2 > 0`. -/
theorem gaussian_contracting_npgem_witness :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 4).prod (gaussianReal 0 1)
    let X : ℝ × ℝ → ℝ := Prod.fst
    let ε : ℝ × ℝ → ℝ := Prod.snd
    let g : ℝ → ℝ := fun x ↦ x / 2
    let Y_star : ℝ × ℝ → ℝ := fun ω ↦ g (X ω) + ε ω
    IsNoisePerturbedGEM P X g ε Y_star 1 ∧
      IndepFun X ε P ∧
      P.map X = gaussianReal 0 4 ∧
      P.map (g ∘ X) = gaussianReal 0 1 ∧
      P.map Y_star = gaussianReal 0 2 ∧
      asymmetryCoeff (P.map X) (P.map (g ∘ X)) = Real.log 2 ∧
      0 < asymmetryCoeff (P.map X) (P.map (g ∘ X)) ∧
      (locationFisherInfo (P.map (g ∘ X))).toReal = 1 ∧
      (Real.exp (2 * asymmetryCoeff (P.map X) (P.map (g ∘ X))) - 1) / 1 = 3 ∧
      (locationFisherInfo (P.map (g ∘ X))).toReal <
        (Real.exp (2 * asymmetryCoeff (P.map X) (P.map (g ∘ X))) - 1) / 1 ∧
      asymmetryCoeff (P.map X) (P.map Y_star) = (1 / 2 : ℝ) * Real.log 2 ∧
      0 < asymmetryCoeff (P.map X) (P.map Y_star) := by
  intro P X ε g Y_star
  have hX_map : P.map X = gaussianReal 0 4 := measurePreserving_fst.map_eq
  have hε_map : P.map ε = gaussianReal 0 1 := measurePreserving_snd.map_eq
  have hε_law : HasLaw ε (gaussianReal 0 1) P := ⟨measurable_snd.aemeasurable, hε_map⟩
  have hε_mem : MemLp ε 2 P :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving measurePreserving_snd
  have hε_mean : ∫ ω, ε ω ∂P = 0 :=
    hε_law.integral_eq.trans (by simp [integral_id_gaussianReal])
  have hε_var : Var[ε; P] = 1 := by
    simpa using hε_law.variance_eq.trans (by simp [variance_id_gaussianReal])
  have hnp : IsNoisePerturbedGEM P X g ε Y_star 1 :=
    ⟨inferInstance, fun _ ↦ rfl, hε_mem, hε_mean, hε_var⟩
  have hind : IndepFun X ε P := indepFun_prod measurable_id measurable_id
  have hg_meas : Measurable g := measurable_id.div_const 2
  have hgX_map : P.map (g ∘ X) = gaussianReal 0 1 := by
    have hmap : P.map (g ∘ X) = (P.map X).map g :=
      (Measure.map_map hg_meas measurable_fst).symm
    rw [hmap, hX_map, show g = ((2⁻¹ : ℝ) * ·) from funext fun x ↦ by ring,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; norm_num
  have hYs_map : P.map Y_star = gaussianReal 0 2 := by
    rw [hnp.map_output_eq_conv hind measurable_fst.aemeasurable hg_meas, hgX_map, hε_map,
      gaussianReal_conv_gaussianReal, add_zero]
    norm_num
  have h4_ne : (4 : ℝ≥0) ≠ 0 := by norm_num
  have h2_ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have h1_ne : (1 : ℝ≥0) ≠ 0 := by norm_num
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hC_clean : asymmetryCoeff (P.map X) (P.map (g ∘ X)) = Real.log 2 := by
    rw [hX_map, hgX_map, asymmetryCoeff_apply, diffEntropy_gaussianReal 0 h4_ne,
      diffEntropy_gaussianReal 0 h1_ne, EReal.toReal_coe, EReal.toReal_coe]
    push_cast
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity),
      show (2 * Real.pi * Real.exp 1 * 4) / (2 * Real.pi * Real.exp 1 * 1) = (2 : ℝ) ^ 2 by
        field_simp [h2pe.ne']; norm_num,
      Real.log_pow]
    push_cast; ring
  have hC_clean_pos : 0 < asymmetryCoeff (P.map X) (P.map (g ∘ X)) := by
    rw [hC_clean]; exact Real.log_pos one_lt_two
  have hJ_val : (locationFisherInfo (P.map (g ∘ X))).toReal = 1 := by
    rw [hgX_map, locationFisherInfo_gaussianReal]; simp
  have hs2n_val : (Real.exp (2 * asymmetryCoeff (P.map X) (P.map (g ∘ X))) - 1) / 1 = 3 := by
    rw [hC_clean, show 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    norm_num
  have hC_noisy : asymmetryCoeff (P.map X) (P.map Y_star) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [hX_map, hYs_map, asymmetryCoeff_apply, diffEntropy_gaussianReal 0 h4_ne,
      diffEntropy_gaussianReal 0 h2_ne, EReal.toReal_coe, EReal.toReal_coe]
    push_cast
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity),
      show (2 * Real.pi * Real.exp 1 * 4) / (2 * Real.pi * Real.exp 1 * 2) = 2 by
        field_simp [h2pe.ne']; norm_num]
    ring
  have hC_noisy_pos : 0 < asymmetryCoeff (P.map X) (P.map Y_star) := by
    rw [hC_noisy]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  exact ⟨hnp, hind, hX_map, hgX_map, hYs_map, hC_clean, hC_clean_pos, hJ_val, hs2n_val,
    by rw [hJ_val, hs2n_val]; norm_num, hC_noisy, hC_noisy_pos⟩

private lemma bimodalGaussianMixture_eq_conv_gaussianReal :
    bimodalGaussianMixture =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) ∗
        gaussianReal 0 1 := by
  rw [Measure.add_conv, Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.dirac_conv, Measure.dirac_conv, gaussianReal_map_const_add,
    gaussianReal_map_const_add, zero_add, zero_add, bimodalGaussianMixture_def]

/-- Expanding non-Gaussian bimodal NPGEM witness: for `μ_X = N(0, 1/4)`,
`μ_Y = bimodalGaussianMixture`, and `μ_ε = N(0, 1)`, `μ_Y` has Fisher information `≤ 1`, so
`C_{X → Y} < 0`; convolving with `μ_ε` strictly raises entropy above `max {H(μ_Y), H(μ_ε)}` and
preserves `C_{X → Y^*} < 0`. -/
theorem bimodal_expanding_npgem_witness :
    let μ_X : Measure ℝ := gaussianReal 0 (1 / 4)
    let μ_Y : Measure ℝ := bimodalGaussianMixture
    let μ_ε : Measure ℝ := gaussianReal 0 1
    let P : Measure (ℝ × ℝ) := μ_Y.prod μ_ε
    (locationFisherInfo μ_Y).toReal ≤ 1 ∧
      asymmetryCoeff μ_X μ_Y < 0 ∧
      max (diffEntropy μ_Y).toReal (diffEntropy μ_ε).toReal <
        (diffEntropy (μ_Y ∗ μ_ε)).toReal ∧
      asymmetryCoeff μ_X (μ_Y ∗ μ_ε) < 0 ∧
      P.map (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) = μ_Y ∗ μ_ε ∧
      asymmetryCoeff μ_X (P.map (fun ω : ℝ × ℝ ↦ ω.1 + ω.2)) < 0 := by
  intro μ_X μ_Y μ_ε P
  let ν₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have _ : IsProbabilityMeasure ν₀ := ⟨by
    simp only [ν₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hJ_le : locationFisherInfo μ_Y ≤ 1 := by
    have h := locationFisherInfo_conv_gaussianReal_le ν₀ 1
    rw [← bimodalGaussianMixture_eq_conv_gaussianReal] at h
    simpa using h
  have hJ_toReal : (locationFisherInfo μ_Y).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top hJ_le
  obtain ⟨ρ_Y, hρ_Y⟩ := exists_hasLocationScore_bimodalGaussianMixture
  have hJ_pos : 0 < (locationFisherInfo μ_Y).toReal := hρ_Y.toReal_locationFisherInfo_pos
  have hStam := hρ_Y.log_div_locationFisherInfo_le_toReal_diffEntropy
    memLp_id_two_bimodalGaussianMixture
  have hdiv_ge : 2 * Real.pi * Real.exp 1 ≤
      2 * Real.pi * Real.exp 1 / (locationFisherInfo μ_Y).toReal :=
    (le_div_iff₀ hJ_pos).mpr (mul_le_of_le_one_right (by positivity) hJ_toReal)
  have hHY_ge : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) ≤ (diffEntropy μ_Y).toReal :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv_ge) (by positivity)).trans
      hStam
  have hq_ne : (1 / 4 : ℝ≥0) ≠ 0 := by norm_num
  have hHX_bot : diffEntropy μ_X ≠ ⊥ := by
    rw [show μ_X = gaussianReal 0 (1 / 4) from rfl, diffEntropy_gaussianReal 0 hq_ne]
    exact EReal.coe_ne_bot _
  have hHX_top : diffEntropy μ_X ≠ ⊤ := by
    rw [show μ_X = gaussianReal 0 (1 / 4) from rfl, diffEntropy_gaussianReal 0 hq_ne]
    exact EReal.coe_ne_top _
  have hHX_eq :
      (diffEntropy μ_X).toReal = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 / 4)) := by
    rw [diffEntropy_gaussianReal 0 hq_ne, EReal.toReal_coe]
    norm_num
  have hHX_lt_HY : (diffEntropy μ_X).toReal < (diffEntropy μ_Y).toReal := by
    have h1 : 2 * Real.pi * Real.exp 1 * (1 / 4 : ℝ) < 2 * Real.pi * Real.exp 1 := by
      linarith [show (0 : ℝ) < 2 * Real.pi * Real.exp 1 by positivity]
    have h2 : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 / 4)) <
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) :=
      mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) h1) (by positivity)
    linarith
  have hC_neg : asymmetryCoeff μ_X μ_Y < 0 := by
    rw [asymmetryCoeff_apply]; linarith
  have hρ_ε := hasLocationScore_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hε2 : MemLp id 2 μ_ε := memLp_id_gaussianReal' 2 (by norm_num)
  have hepi := diffEntropy_conv_gt_max_of_hasLocationScore hρ_Y hρ_ε
    memLp_id_two_bimodalGaussianMixture hε2
  have hC_noisy : asymmetryCoeff μ_X (μ_Y ∗ μ_ε) < 0 :=
    (asymmetryCoeff_noisy_neg_of_expanding hHX_bot hHX_top hC_neg hρ_Y hρ_ε
      memLp_id_two_bimodalGaussianMixture hε2).1
  have hP_map : P.map (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) = μ_Y ∗ μ_ε := rfl
  refine ⟨hJ_toReal, hC_neg, hepi, hC_noisy, hP_map, ?_⟩
  rwa [hP_map]

end ConcreteWitnesses

end Papers.arxiv_2311_04696
