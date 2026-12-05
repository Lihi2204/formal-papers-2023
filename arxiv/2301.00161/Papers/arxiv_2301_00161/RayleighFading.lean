module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rayleigh-Fading Complex Gaussian Laws and Strong-Law Infrastructure

Probability-theoretic prerequisites for the SU-SISO asymptotic SNR analysis in Section III of
`arXiv:2301.00161v1`: isotropic scaled proper complex Gaussian distributions
$\mathcal{CN}(0, \varrho^2)$, product-measure identification of $\mathcal{CN}(\mathbf{0}_N,
\varrho^2 \mathbf{I}_N)$, Rayleigh modulus moments, almost-sure and $L^2$ strong laws of large
numbers, and an inhabited canonical infinite-product Rayleigh-fading channel space.

## Main declarations

* `Papers.arxiv_2301_00161.scaledComplexGaussianMeasure`: centered circularly symmetric complex
  Gaussian distribution $\mathcal{CN}(0, \varrho^2)$.
* `Papers.arxiv_2301_00161.properComplexGaussianMeasure_diag_eq_pi`: product-measure
  identification for $\mathcal{CN}(\mathbf{0}_N, \varrho^2 \mathbf{I}_N)$.
* `Papers.arxiv_2301_00161.integral_norm_stdComplexGaussianMeasure`,
  `Papers.arxiv_2301_00161.memLp_norm_stdComplexGaussianMeasure`: modulus moments and $L^p$
  integrability of $\mathcal{CN}(0, 1)$.
* `Papers.arxiv_2301_00161.strong_law_norm_mul_ae`,
  `Papers.arxiv_2301_00161.strong_law_norm_sq_ae`,
  `Papers.arxiv_2301_00161.strong_law_L2_norm_mul_sq_integral`: almost-sure and $L^2$ strong
  laws for independent Rayleigh channel cascades.
* `Papers.arxiv_2301_00161.CanonicalRayleighOmega`,
  `Papers.arxiv_2301_00161.canonicalRayleighMeasure`,
  `Papers.arxiv_2301_00161.identDistrib_canonicalRayleigh_fin`,
  `Papers.arxiv_2301_00161.exists_rayleigh_fading_process_witness`: canonical infinite-product
  Rayleigh-fading process witness.

## Source correspondence

* Section III (`sec:PA`, `subsec:PA1`, `eqn:ag_passive`, `eqn:ag_active`): Rayleigh-fading
  channel distribution $\mathbf{f} \sim \mathcal{CN}(\mathbf{0}_N, \varrho_f^2 \mathbf{I}_N)$,
  $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}_N, \varrho_g^2 \mathbf{I}_N)$ and asymptotic laws.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### Complex Gaussian Modulus and Second-Moment Helpers -/

private theorem isProbabilityMeasure_map_of_aemeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Centered circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, \varrho^2)$
with standard deviation parameter $\varrho \in \mathbb{R}$, defined as the pushforward of
`stdComplexGaussianMeasure` under multiplication by $\varrho$. -/
def scaledComplexGaussianMeasure (ϱ : ℝ) : Measure ℂ :=
  ProbabilityTheory.stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)

/-- Definitional unfolding of `scaledComplexGaussianMeasure`. -/
theorem scaledComplexGaussianMeasure_def (ϱ : ℝ) :
    scaledComplexGaussianMeasure ϱ =
      ProbabilityTheory.stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z) :=
  rfl

/-- Probability measure instance for `scaledComplexGaussianMeasure ϱ`. -/
instance isProbabilityMeasure_scaledComplexGaussianMeasure (ϱ : ℝ) :
    IsProbabilityMeasure (scaledComplexGaussianMeasure ϱ) := by
  rw [scaledComplexGaussianMeasure_def]
  exact isProbabilityMeasure_map_of_aemeasurable (by fun_prop)

/-- Diagonal centered proper complex Gaussian law
$\mathcal{CN}(\mathbf{0}_N, \varrho^2 \mathbf{I}_N)$ equals the $N$-fold product measure of
`scaledComplexGaussianMeasure ϱ`. -/
theorem properComplexGaussianMeasure_diag_eq_pi (N : ℕ) (ϱ : ℝ) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ ^ 2 : ℂ) • 1) =
      Measure.pi (fun _ : Fin N ↦ scaledComplexGaussianMeasure ϱ) := by
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin N → ℂ) (C := (1 : Matrix (Fin N) (Fin N) ℂ)) Matrix.PosSemidef.one
    ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0
  have hL_mul :
      ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (1 : Matrix (Fin N) (Fin N) ℂ) *
        ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = ((ϱ ^ 2 : ℂ) • 1) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  have hzero :
      ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ (0 : Fin N → ℂ) + 0 = 0 := by
    simp
  rw [hL_mul, hzero] at haff
  rw [← haff, properComplexGaussianMeasure_zero_one_eq_pi (Fin N)]
  have hfun :
      (fun z : Fin N → ℂ ↦
          ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ z + 0) =
        fun z i ↦ (ϱ : ℂ) * z i := by
    ext z i
    rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),
    show (fun z : Fin N → ℂ ↦ fun i : Fin N ↦ (ϱ : ℂ) * z i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin N ↦ (fun z : ℂ ↦ (ϱ : ℂ) * z) ⁻¹' s i) by ext; simp,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [scaledComplexGaussianMeasure_def, Measure.map_apply (by fun_prop) (hs i)]

/-- Expected modulus $\mathbb{E}[|Z|] = \sqrt{\pi}/2$ of a standard circularly symmetric complex
Gaussian random variable $Z \sim \mathcal{CN}(0, 1)$. -/
theorem integral_norm_stdComplexGaussianMeasure :
    ∫ z : ℂ, ‖z‖ ∂ProbabilityTheory.stdComplexGaussianMeasure = Real.sqrt Real.pi / 2 := by
  have hmap :
      ProbabilityTheory.stdComplexGaussianMeasure.map (fun z : ℂ ↦ ‖z‖) =
        TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
    rw [stdComplexGaussianMeasure_def, Measure.map_map continuous_norm.measurable (by fun_prop)]
    simpa only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re]
      using TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0
        (by norm_num)
  have hint :
      ∫ z : ℂ, ‖z‖ ∂ProbabilityTheory.stdComplexGaussianMeasure =
        ∫ x : ℝ, x ∂(ProbabilityTheory.stdComplexGaussianMeasure.map (fun z : ℂ ↦ ‖z‖)) :=
    (integral_map continuous_norm.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hint, hmap, TauCeti.Probability.integral_id_chiMeasure (by norm_num) (by positivity)]
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hgamma2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    norm_num
  have hgamma3 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
  rw [hsqrt, one_mul, hgamma2, div_one, hgamma3]
  ring

/-- The modulus $z \mapsto \|z\|$ of a standard complex Gaussian variable belongs to $L^p$ for every
finite exponent $p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_norm_stdComplexGaussianMeasure (p : ℝ≥0) :
    MeasureTheory.MemLp (fun z : ℂ ↦ ‖z‖) p ProbabilityTheory.stdComplexGaussianMeasure := by
  have h0 :
      MeasureTheory.MemLp (fun w : Fin 1 → ℂ ↦ w 0) p
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) 1 0 p ENNReal.coe_ne_top
  rw [stdComplexGaussianMeasure_def]
  refine (memLp_map_measure_iff continuous_norm.aestronglyMeasurable
    (measurable_pi_apply (X := fun _ : Fin 1 ↦ ℂ) 0).aemeasurable).2 ?_
  simpa only [Function.comp_def] using h0.norm

private theorem memLp_norm_scaledComplexGaussianMeasure (ϱ : ℝ) (p : ℝ≥0) :
    MeasureTheory.MemLp (fun z : ℂ ↦ ‖z‖) p (scaledComplexGaussianMeasure ϱ) := by
  rw [scaledComplexGaussianMeasure_def]
  refine (memLp_map_measure_iff continuous_norm.aestronglyMeasurable
    (by fun_prop : Continuous fun z : ℂ ↦ (ϱ : ℂ) * z).aemeasurable).2 ?_
  have hmul :
      ((fun z : ℂ ↦ ‖z‖) ∘ fun z : ℂ ↦ (ϱ : ℂ) * z) = fun z : ℂ ↦ |ϱ| * ‖z‖ := by
    ext z
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hmul]
  exact (memLp_norm_stdComplexGaussianMeasure p).const_mul |ϱ|

private theorem integral_norm_scaledComplexGaussianMeasure {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∫ z : ℂ, ‖z‖ ∂scaledComplexGaussianMeasure ϱ = ϱ * Real.sqrt Real.pi / 2 := by
  rw [scaledComplexGaussianMeasure_def,
    integral_map (f := fun z : ℂ ↦ ‖z‖) (φ := fun z : ℂ ↦ (ϱ : ℂ) * z)
      (continuous_const.mul continuous_id).aemeasurable continuous_norm.aestronglyMeasurable]
  have hmul : (fun z : ℂ ↦ ‖(ϱ : ℂ) * z‖) = fun z : ℂ ↦ ϱ * ‖z‖ := by
    ext z
    rw [norm_mul, Complex.norm_of_nonneg hϱ]
  rw [hmul, integral_const_mul, integral_norm_stdComplexGaussianMeasure]
  ring

private theorem integral_norm_sq_scaledComplexGaussianMeasure (ϱ : ℝ) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂scaledComplexGaussianMeasure ϱ = ϱ ^ 2 := by
  rw [scaledComplexGaussianMeasure_def,
    integral_map (f := fun z : ℂ ↦ ‖z‖ ^ 2) (φ := fun z : ℂ ↦ (ϱ : ℂ) * z)
      (continuous_const.mul continuous_id).aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable]
  have hmul : (fun z : ℂ ↦ ‖(ϱ : ℂ) * z‖ ^ 2) = fun z : ℂ ↦ ϱ ^ 2 * ‖z‖ ^ 2 := by
    ext z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hmul, integral_const_mul, integral_norm_sq_stdComplexGaussianMeasure, mul_one]

/-! ### Independence and Strong Laws of Large Numbers -/

private theorem indepFun_pairs_of_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℂ}
    (hfg : IndepFun (fun ω n ↦ f n ω) (fun ω n ↦ g n ω) P)
    (hfIndep : iIndepFun f P) (hgIndep : iIndepFun g P)
    (hfMeas : ∀ n, AEMeasurable (f n) P) (hgMeas : ∀ n, AEMeasurable (g n) P) :
    ∀ {i j : ℕ}, i ≠ j →
      IndepFun (fun ω ↦ (f i ω, g i ω)) (fun ω ↦ (f j ω, g j ω)) P := by
  intro i j hij
  have _ : IsProbabilityMeasure P := hfIndep.isProbabilityMeasure
  have hpairFG :
      IndepFun (fun ω ↦ (f i ω, f j ω)) (fun ω ↦ (g i ω, g j ω)) P :=
    hfg.comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hFij : IndepFun (f i) (f j) P := hfIndep.indepFun hij
  have hGij : IndepFun (g i) (g j) P := hgIndep.indepFun hij
  have hFiGi : IndepFun (f i) (g i) P :=
    hfg.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hFjGj : IndepFun (f j) (g j) P :=
    hfg.comp (measurable_pi_apply j) (measurable_pi_apply j)
  let μ₁ : Measure (ℂ × ℂ) := P.map (fun ω ↦ (f i ω, g i ω))
  let μ₂ : Measure (ℂ × ℂ) := P.map (fun ω ↦ (f j ω, g j ω))
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_map_of_aemeasurable ((hfMeas i).prodMk (hgMeas i))
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_map_of_aemeasurable ((hfMeas j).prodMk (hgMeas j))
  let fss : ∀ (ν : Measure (ℂ × ℂ)), [IsProbabilityMeasure ν] →
      ν.FiniteSpanningSetsIn
        (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) :=
    fun ν _ ↦
      { set := fun _ ↦ Set.univ ×ˢ Set.univ
        set_mem := fun _ ↦ ⟨Set.univ, by simp, Set.univ, by simp, rfl⟩
        finite := fun _ ↦ measure_lt_top ν _
        spanning := by simp [Set.iUnion_const] }
  have hLawAll :
      P.map (fun ω ↦ ((f i ω, g i ω), (f j ω, g j ω))) = μ₁.prod μ₂ := by
    refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod
      isPiSystem_prod isPiSystem_prod (fss μ₁) (fss μ₂) ?_).symm
    rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    rw [Set.mem_ofPred_eq] at hs₁ hs₂ ht₁ ht₂
    dsimp only
    rw [Measure.map_apply_of_aemeasurable
        (((hfMeas i).prodMk (hgMeas i)).prodMk ((hfMeas j).prodMk (hgMeas j)))
        ((hs₁.prod hs₂).prod (ht₁.prod ht₂)),
      Measure.map_apply_of_aemeasurable ((hfMeas i).prodMk (hgMeas i)) (hs₁.prod hs₂),
      Measure.map_apply_of_aemeasurable ((hfMeas j).prodMk (hgMeas j)) (ht₁.prod ht₂)]
    have hpre12 :
        (fun ω ↦ ((f i ω, g i ω), (f j ω, g j ω))) ⁻¹' ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
          (fun ω ↦ (f i ω, f j ω)) ⁻¹' (s₁ ×ˢ t₁) ∩ (fun ω ↦ (g i ω, g j ω)) ⁻¹' (s₂ ×ˢ t₂) := by
      ext ω; simp [and_assoc, and_left_comm]
    have hpre1 : (fun ω ↦ (f i ω, g i ω)) ⁻¹' (s₁ ×ˢ s₂) = f i ⁻¹' s₁ ∩ g i ⁻¹' s₂ := by
      ext ω; simp
    have hpre2 : (fun ω ↦ (f j ω, g j ω)) ⁻¹' (t₁ ×ˢ t₂) = f j ⁻¹' t₁ ∩ g j ⁻¹' t₂ := by
      ext ω; simp
    rw [hpre12, hpre1, hpre2,
      hpairFG.measure_inter_preimage_eq_mul _ _ (hs₁.prod ht₁) (hs₂.prod ht₂),
      show (fun ω ↦ (f i ω, f j ω)) ⁻¹' (s₁ ×ˢ t₁) = f i ⁻¹' s₁ ∩ f j ⁻¹' t₁ by ext; simp,
      show (fun ω ↦ (g i ω, g j ω)) ⁻¹' (s₂ ×ˢ t₂) = g i ⁻¹' s₂ ∩ g j ⁻¹' t₂ by ext; simp,
      hFij.measure_inter_preimage_eq_mul _ _ hs₁ ht₁,
      hGij.measure_inter_preimage_eq_mul _ _ hs₂ ht₂,
      hFiGi.measure_inter_preimage_eq_mul _ _ hs₁ hs₂,
      hFjGj.measure_inter_preimage_eq_mul _ _ ht₁ ht₂]
    ring
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((hfMeas i).prodMk (hgMeas i)) ((hfMeas j).prodMk (hgMeas j))).2 hLawAll

private theorem identDistrib_norm_mul_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ϱf ϱg : ℝ}
    {f₁ f₂ g₁ g₂ : Ω → ℂ}
    (h1 : IndepFun f₁ g₁ P) (h2 : IndepFun f₂ g₂ P)
    (hf₁ : HasLaw f₁ (scaledComplexGaussianMeasure ϱf) P)
    (hf₂ : HasLaw f₂ (scaledComplexGaussianMeasure ϱf) P)
    (hg₁ : HasLaw g₁ (scaledComplexGaussianMeasure ϱg) P)
    (hg₂ : HasLaw g₂ (scaledComplexGaussianMeasure ϱg) P) :
    IdentDistrib (fun ω ↦ ‖f₁ ω‖ * ‖g₁ ω‖) (fun ω ↦ ‖f₂ ω‖ * ‖g₂ ω‖) P P := by
  have hpair : IdentDistrib (fun ω ↦ (f₁ ω, g₁ ω)) (fun ω ↦ (f₂ ω, g₂ ω)) P P := by
    refine ⟨hf₁.aemeasurable.prodMk hg₁.aemeasurable,
      hf₂.aemeasurable.prodMk hg₂.aemeasurable, ?_⟩
    rw [h1.map_prod_eq_prod_map_map hf₁.aemeasurable hg₁.aemeasurable,
      h2.map_prod_eq_prod_map_map hf₂.aemeasurable hg₂.aemeasurable,
      hf₁.map_eq, hg₁.map_eq, hf₂.map_eq, hg₂.map_eq]
  exact hpair.comp (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ * ‖p.2‖)

private theorem integral_norm_mul_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϱf ϱg : ℝ}
    (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg) {f g : Ω → ℂ}
    (hfg : IndepFun f g P)
    (hf : HasLaw f (scaledComplexGaussianMeasure ϱf) P)
    (hg : HasLaw g (scaledComplexGaussianMeasure ϱg) P) :
    ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P = ϱf * ϱg * Real.pi / 4 := by
  have hInd : IndepFun (fun ω ↦ ‖f ω‖) (fun ω ↦ ‖g ω‖) P :=
    hfg.comp continuous_norm.measurable continuous_norm.measurable
  have hmul := hInd.integral_fun_mul_eq_mul_integral
    (continuous_norm.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (continuous_norm.measurable.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable
  change ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P =
    P[(fun z : ℂ ↦ ‖z‖) ∘ f] * P[(fun z : ℂ ↦ ‖z‖) ∘ g] at hmul
  rw [hmul, hf.integral_comp (f := fun z : ℂ ↦ ‖z‖) (by fun_prop),
    hg.integral_comp (f := fun z : ℂ ↦ ‖z‖) (by fun_prop),
    integral_norm_scaledComplexGaussianMeasure hϱf,
    integral_norm_scaledComplexGaussianMeasure hϱg]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc
    (ϱf * Real.sqrt Real.pi / 2) * (ϱg * Real.sqrt Real.pi / 2)
        = ϱf * ϱg * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 := by ring
    _ = ϱf * ϱg * Real.pi / 4 := by rw [hpi]

/-- Almost-sure strong law for products of independent Rayleigh fading channel magnitudes
$(1/N) \sum_{i=0}^{N-1} |f_i| |g_i| \to \varrho_f \varrho_g \pi / 4$. -/
theorem strong_law_norm_mul_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ϱf ϱg : ℝ} (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    {f g : ℕ → Ω → ℂ}
    (hfg : IndepFun (fun ω n ↦ f n ω) (fun ω n ↦ g n ω) P)
    (hfIndep : iIndepFun f P) (hgIndep : iIndepFun g P)
    (hfLaw : ∀ n, HasLaw (f n) (scaledComplexGaussianMeasure ϱf) P)
    (hgLaw : ∀ n, HasLaw (g n) (scaledComplexGaussianMeasure ϱg) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.range N, ‖f i ω‖ * ‖g i ω‖) / (N : ℝ))
      Filter.atTop (nhds (ϱf * ϱg * Real.pi / 4)) := by
  have _ : IsProbabilityMeasure P := hfIndep.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun n ω ↦ ‖f n ω‖ * ‖g n ω‖
  have hPairIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P) := fun i j hij ↦
    (indepFun_pairs_of_seq hfg hfIndep hgIndep
      (fun n ↦ (hfLaw n).aemeasurable) (fun n ↦ (hgLaw n).aemeasurable) hij).comp
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ * ‖p.2‖)
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ * ‖p.2‖)
  have hIndep0 : IndepFun (fun ω ↦ ‖f 0 ω‖) (fun ω ↦ ‖g 0 ω‖) P :=
    (hfg.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).comp
      continuous_norm.measurable continuous_norm.measurable
  have hIntF0 : Integrable (fun ω ↦ ‖f 0 ω‖) P :=
    (hfLaw 0).integrable_fun_comp ((memLp_norm_scaledComplexGaussianMeasure ϱf 1).integrable le_rfl)
  have hIntG0 : Integrable (fun ω ↦ ‖g 0 ω‖) P :=
    (hgLaw 0).integrable_fun_comp ((memLp_norm_scaledComplexGaussianMeasure ϱg 1).integrable le_rfl)
  have hIntX0 : Integrable (X 0) P := hIndep0.integrable_mul hIntF0 hIntG0
  have hIdentX : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    identDistrib_norm_mul_of_indepFun
      (hfg.comp (measurable_pi_apply n) (measurable_pi_apply n))
      (hfg.comp (measurable_pi_apply 0) (measurable_pi_apply 0))
      (hfLaw n) (hfLaw 0) (hgLaw n) (hgLaw 0)
  have hMeanX0 : ∫ ω, X 0 ω ∂P = ϱf * ϱg * Real.pi / 4 :=
    integral_norm_mul_of_indepFun hϱf hϱg
      (hfg.comp (measurable_pi_apply 0) (measurable_pi_apply 0)) (hfLaw 0) (hgLaw 0)
  have hslln := strong_law_ae_real X hIntX0 hPairIndep hIdentX
  rwa [hMeanX0] at hslln

/-- Almost-sure strong law for squared channel powers
$(1/N) \sum_{i=0}^{N-1} |f_i|^2 \to \varrho^2$. -/
theorem strong_law_norm_sq_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (ϱ : ℝ)
    {f : ℕ → Ω → ℂ} (hfIndep : iIndepFun f P)
    (hfLaw : ∀ n, HasLaw (f n) (scaledComplexGaussianMeasure ϱ) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.range N, ‖f i ω‖ ^ 2) / (N : ℝ))
      Filter.atTop (nhds (ϱ ^ 2)) := by
  have _ : IsProbabilityMeasure P := hfIndep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ‖f n ω‖ ^ 2
  have hPairIndep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P) := fun i j hij ↦
    (hfIndep.indepFun hij).comp
      (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
  have hMemLp : MemLp (fun z : ℂ ↦ ‖z‖ ^ 2) 1 (scaledComplexGaussianMeasure ϱ) := by
    have h2 := memLp_norm_scaledComplexGaussianMeasure ϱ 2
    rw [memLp_one_iff_integrable]
    simpa [← memLp_two_iff_integrable_sq h2.aestronglyMeasurable] using h2
  have hIntY0 : Integrable (Y 0) P := (hfLaw 0).integrable_fun_comp (hMemLp.integrable le_rfl)
  have hIdentY : ∀ n, IdentDistrib (Y n) (Y 0) P P := by
    intro n
    have hFn : IdentDistrib (f n) (f 0) P P :=
      ⟨(hfLaw n).aemeasurable, (hfLaw 0).aemeasurable,
        (hfLaw n).map_eq.trans (hfLaw 0).map_eq.symm⟩
    exact hFn.comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
  have hMeanY0 : ∫ ω, Y 0 ω ∂P = ϱ ^ 2 := by
    change P[(fun z : ℂ ↦ ‖z‖ ^ 2) ∘ f 0] = ϱ ^ 2
    rw [(hfLaw 0).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
      integral_norm_sq_scaledComplexGaussianMeasure ϱ]
  have hslln := strong_law_ae_real Y hIntY0 hPairIndep hIdentY
  rwa [hMeanY0] at hslln

/-! ### Canonical Infinite Product Rayleigh-Fading Space -/

/-- Canonical infinite-product sample space `(ℕ → ℂ) × (ℕ → ℂ)` carrying i.i.d. complex Gaussian
channel sequences `(f, g)`. -/
abbrev CanonicalRayleighOmega : Type := (ℕ → ℂ) × (ℕ → ℂ)

/-- Product probability measure on `CanonicalRayleighOmega` under which coordinates of `f` follow
`scaledComplexGaussianMeasure ϱf` and coordinates of `g` follow `scaledComplexGaussianMeasure ϱg`,
all mutually independent. -/
def canonicalRayleighMeasure (ϱf ϱg : ℝ) : Measure CanonicalRayleighOmega :=
  (Measure.infinitePi (fun _ : ℕ ↦ scaledComplexGaussianMeasure ϱf)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ scaledComplexGaussianMeasure ϱg))

/-- Definitional unfolding of `canonicalRayleighMeasure`. -/
theorem canonicalRayleighMeasure_def (ϱf ϱg : ℝ) :
    canonicalRayleighMeasure ϱf ϱg =
      (Measure.infinitePi (fun _ : ℕ ↦ scaledComplexGaussianMeasure ϱf)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ scaledComplexGaussianMeasure ϱg)) :=
  rfl

/-- Probability measure instance on `canonicalRayleighMeasure`. -/
instance isProbabilityMeasure_canonicalRayleighMeasure (ϱf ϱg : ℝ) :
    IsProbabilityMeasure (canonicalRayleighMeasure ϱf ϱg) := by
  rw [canonicalRayleighMeasure]
  infer_instance

/-- Canonical `n`-th RIS-to-user channel coordinate on `CanonicalRayleighOmega`. -/
def canonicalRayleighF (n : ℕ) (ω : CanonicalRayleighOmega) : ℂ := ω.1 n

/-- Definitional unfolding of `canonicalRayleighF`. -/
theorem canonicalRayleighF_def (n : ℕ) (ω : CanonicalRayleighOmega) :
    canonicalRayleighF n ω = ω.1 n := rfl

/-- Measurability of `canonicalRayleighF n`. -/
theorem measurable_canonicalRayleighF (n : ℕ) : Measurable (canonicalRayleighF n) :=
  (measurable_pi_apply n).comp measurable_fst

/-- Canonical `n`-th BS-to-RIS channel coordinate on `CanonicalRayleighOmega`. -/
def canonicalRayleighG (n : ℕ) (ω : CanonicalRayleighOmega) : ℂ := ω.2 n

/-- Definitional unfolding of `canonicalRayleighG`. -/
theorem canonicalRayleighG_def (n : ℕ) (ω : CanonicalRayleighOmega) :
    canonicalRayleighG n ω = ω.2 n := rfl

/-- Measurability of `canonicalRayleighG n`. -/
theorem measurable_canonicalRayleighG (n : ℕ) : Measurable (canonicalRayleighG n) :=
  (measurable_pi_apply n).comp measurable_snd

/-- Independence between the canonical `f` and `g` channel sequences. -/
theorem indepFun_canonicalRayleigh (ϱf ϱg : ℝ) :
    IndepFun (fun ω n ↦ canonicalRayleighF n ω) (fun ω n ↦ canonicalRayleighG n ω)
      (canonicalRayleighMeasure ϱf ϱg) :=
  indepFun_prod measurable_id measurable_id

/-- Marginal law of `canonicalRayleighF n` under `canonicalRayleighMeasure ϱf ϱg`. -/
theorem hasLaw_canonicalRayleighF (ϱf ϱg : ℝ) (n : ℕ) :
    HasLaw (canonicalRayleighF n) (scaledComplexGaussianMeasure ϱf)
      (canonicalRayleighMeasure ϱf ϱg) := by
  refine ⟨(measurable_pi_apply n |>.comp measurable_fst).aemeasurable, ?_⟩
  rw [show canonicalRayleighF n = (fun x : ℕ → ℂ ↦ x n) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply n) measurable_fst, canonicalRayleighMeasure,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- Marginal law of `canonicalRayleighG n` under `canonicalRayleighMeasure ϱf ϱg`. -/
theorem hasLaw_canonicalRayleighG (ϱf ϱg : ℝ) (n : ℕ) :
    HasLaw (canonicalRayleighG n) (scaledComplexGaussianMeasure ϱg)
      (canonicalRayleighMeasure ϱf ϱg) := by
  refine ⟨(measurable_pi_apply n |>.comp measurable_snd).aemeasurable, ?_⟩
  rw [show canonicalRayleighG n = (fun x : ℕ → ℂ ↦ x n) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply n) measurable_snd, canonicalRayleighMeasure,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- Mutual independence of the coordinates of `canonicalRayleighF`. -/
theorem iIndepFun_canonicalRayleighF (ϱf ϱg : ℝ) :
    iIndepFun canonicalRayleighF (canonicalRayleighMeasure ϱf ϱg) := by
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi (hasLaw_canonicalRayleighF ϱf ϱg)
    measurable_fst.aemeasurable).2 ⟨measurable_fst.aemeasurable, ?_⟩
  rw [show (fun ω n ↦ canonicalRayleighF n ω) = Prod.fst from rfl, canonicalRayleighMeasure,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Mutual independence of the coordinates of `canonicalRayleighG`. -/
theorem iIndepFun_canonicalRayleighG (ϱf ϱg : ℝ) :
    iIndepFun canonicalRayleighG (canonicalRayleighMeasure ϱf ϱg) := by
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi (hasLaw_canonicalRayleighG ϱf ϱg)
    measurable_snd.aemeasurable).2 ⟨measurable_snd.aemeasurable, ?_⟩
  rw [show (fun ω n ↦ canonicalRayleighG n ω) = Prod.snd from rfl, canonicalRayleighMeasure,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Joint distributional identification of any finite-dimensional independent isotropic complex
Gaussian pair `(fN, gN)` with the first `N` coordinates of the canonical Rayleigh space. -/
theorem identDistrib_canonicalRayleigh_fin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϱf ϱg : ℝ} (N : ℕ)
    {fN gN : Ω → Fin N → ℂ} (hind : IndepFun fN gN P)
    (hf : HasLaw fN (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((ϱf ^ 2 : ℂ) • 1)) P)
    (hg : HasLaw gN (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((ϱg ^ 2 : ℂ) • 1)) P) :
    IdentDistrib (fun ω ↦ (fN ω, gN ω))
      (fun ω : CanonicalRayleighOmega ↦
        (fun i : Fin N ↦ canonicalRayleighF i ω, fun i : Fin N ↦ canonicalRayleighG i ω))
      P (canonicalRayleighMeasure ϱf ϱg) := by
  have _ : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := fN),
      ← Measure.map_apply_of_aemeasurable hf.aemeasurable MeasurableSet.univ,
      hf.map_eq, measure_univ]⟩
  have hmapF :
      (canonicalRayleighMeasure ϱf ϱg).map
          (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighF i ω) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱf ^ 2 : ℂ) • 1) := by
    rw [show (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighF i ω) =
        (fun x : ℕ → ℂ ↦ fun i : Fin N ↦ x i) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, canonicalRayleighMeasure,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi, ← properComplexGaussianMeasure_diag_eq_pi]
  have hmapG :
      (canonicalRayleighMeasure ϱf ϱg).map
          (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighG i ω) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱg ^ 2 : ℂ) • 1) := by
    rw [show (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighG i ω) =
        (fun x : ℕ → ℂ ↦ fun i : Fin N ↦ x i) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd, canonicalRayleighMeasure,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi, ← properComplexGaussianMeasure_diag_eq_pi]
  have hmeasF :
      Measurable (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighF i ω) :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_fst
  have hmeasG :
      Measurable (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighG i ω) :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_snd
  have hindCan :
      IndepFun
        (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighF i ω)
        (fun ω : CanonicalRayleighOmega ↦ fun i : Fin N ↦ canonicalRayleighG i ω)
        (canonicalRayleighMeasure ϱf ϱg) :=
    indepFun_prod (X := fun x : ℕ → ℂ ↦ fun i : Fin N ↦ x i)
      (Y := fun y : ℕ → ℂ ↦ fun i : Fin N ↦ y i) (by fun_prop) (by fun_prop)
  refine ⟨hf.aemeasurable.prodMk hg.aemeasurable, (hmeasF.prodMk hmeasG).aemeasurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    hindCan.map_prod_eq_prod_map_map hmeasF.aemeasurable hmeasG.aemeasurable,
    hf.map_eq, hg.map_eq, hmapF, hmapG]

/-- $L^2$ integrability of the `n`-th canonical Rayleigh channel magnitude product
`|canonicalRayleighF n| * |canonicalRayleighG n|`. -/
theorem memLp_canonicalRayleigh_norm_mul (ϱf ϱg : ℝ) (n : ℕ) :
    MemLp (fun ω ↦ ‖canonicalRayleighF n ω‖ * ‖canonicalRayleighG n ω‖) 2
      (canonicalRayleighMeasure ϱf ϱg) := by
  let P₀ := canonicalRayleighMeasure ϱf ϱg
  have hIndep :
      IndepFun (fun ω ↦ ‖canonicalRayleighF n ω‖) (fun ω ↦ ‖canonicalRayleighG n ω‖) P₀ :=
    ((indepFun_canonicalRayleigh ϱf ϱg).comp (measurable_pi_apply n) (measurable_pi_apply n)).comp
      continuous_norm.measurable continuous_norm.measurable
  have hMemLpF : MemLp (fun ω ↦ ‖canonicalRayleighF n ω‖) 2 P₀ :=
    (hasLaw_canonicalRayleighF ϱf ϱg n).memLp_fun_comp
      (memLp_norm_scaledComplexGaussianMeasure ϱf 2)
  have hMemLpG : MemLp (fun ω ↦ ‖canonicalRayleighG n ω‖) 2 P₀ :=
    (hasLaw_canonicalRayleighG ϱf ϱg n).memLp_fun_comp
      (memLp_norm_scaledComplexGaussianMeasure ϱg 2)
  change MemLp ((fun ω ↦ ‖canonicalRayleighF n ω‖) * fun ω ↦ ‖canonicalRayleighG n ω‖) 2 P₀
  rw [memLp_two_iff_integrable_sq (hMemLpF.aestronglyMeasurable.mul hMemLpG.aestronglyMeasurable)]
  change Integrable (((fun ω ↦ ‖canonicalRayleighF n ω‖) * fun ω ↦ ‖canonicalRayleighG n ω‖) ^ 2) P₀
  have hsq :
      ((fun ω ↦ ‖canonicalRayleighF n ω‖) * fun ω ↦ ‖canonicalRayleighG n ω‖) ^ 2 =
        (fun ω ↦ ‖canonicalRayleighF n ω‖ ^ 2) * fun ω ↦ ‖canonicalRayleighG n ω‖ ^ 2 := by
    ext ω
    simp [mul_pow]
  rw [hsq]
  have hIntF2 : Integrable (fun ω ↦ ‖canonicalRayleighF n ω‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq hMemLpF.aestronglyMeasurable).1 hMemLpF
  have hIntG2 : Integrable (fun ω ↦ ‖canonicalRayleighG n ω‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq hMemLpG.aestronglyMeasurable).1 hMemLpG
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have hIndepSq :
      IndepFun (fun ω ↦ ‖canonicalRayleighF n ω‖ ^ 2)
        (fun ω ↦ ‖canonicalRayleighG n ω‖ ^ 2) P₀ :=
    hIndep.comp hsq_meas hsq_meas
  exact hIndepSq.integrable_mul hIntF2 hIntG2

/-- Relating the $L^1$ norm of `f^2` to the square of the $L^2$ norm of `f`. -/
private theorem eLpNorm_sq_one_eq_eLpNorm_two_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ f x ^ 2) 1 μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_norm_rpow f hf (by norm_num : (0 : ℝ) < 2) (p := 1)
  simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using h

/-- $L^2$ strong law convergence and second-moment convergence for the canonical Rayleigh sample
average `(1/N) ∑ i < N, |canonicalRayleighF i| * |canonicalRayleighG i|`. -/
theorem strong_law_L2_norm_mul_sq_integral
    {ϱf ϱg : ℝ} (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg) :
    let P₀ := canonicalRayleighMeasure ϱf ϱg
    let X : ℕ → CanonicalRayleighOmega → ℝ :=
      fun n ω ↦ ‖canonicalRayleighF n ω‖ * ‖canonicalRayleighG n ω‖
    let A : ℕ → CanonicalRayleighOmega → ℝ :=
      fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / (N : ℝ)
    Filter.Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ A N ω - ϱf * ϱg * Real.pi / 4) 2 P₀)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ ↦ ∫ ω, (A N ω) ^ 2 ∂P₀)
      Filter.atTop (nhds ((ϱf * ϱg * Real.pi / 4) ^ 2)) := by
  intro P₀ X A
  have hPairIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P₀) := fun i j hij ↦
    (indepFun_pairs_of_seq (indepFun_canonicalRayleigh ϱf ϱg)
      (iIndepFun_canonicalRayleighF ϱf ϱg) (iIndepFun_canonicalRayleighG ϱf ϱg)
      (fun n ↦ (hasLaw_canonicalRayleighF ϱf ϱg n).aemeasurable)
      (fun n ↦ (hasLaw_canonicalRayleighG ϱf ϱg n).aemeasurable) hij).comp
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ * ‖p.2‖)
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ * ‖p.2‖)
  have hMemLpX0 : MemLp (X 0) 2 P₀ := memLp_canonicalRayleigh_norm_mul ϱf ϱg 0
  have hIdentX : ∀ n, IdentDistrib (X n) (X 0) P₀ P₀ := fun n ↦
    identDistrib_norm_mul_of_indepFun
      ((indepFun_canonicalRayleigh ϱf ϱg).comp (measurable_pi_apply n) (measurable_pi_apply n))
      ((indepFun_canonicalRayleigh ϱf ϱg).comp (measurable_pi_apply 0) (measurable_pi_apply 0))
      (hasLaw_canonicalRayleighF ϱf ϱg n) (hasLaw_canonicalRayleighF ϱf ϱg 0)
      (hasLaw_canonicalRayleighG ϱf ϱg n) (hasLaw_canonicalRayleighG ϱf ϱg 0)
  have hMeanX0 : ∫ ω, X 0 ω ∂P₀ = ϱf * ϱg * Real.pi / 4 :=
    integral_norm_mul_of_indepFun hϱf hϱg
      ((indepFun_canonicalRayleigh ϱf ϱg).comp (measurable_pi_apply 0) (measurable_pi_apply 0))
      (hasLaw_canonicalRayleighF ϱf ϱg 0) (hasLaw_canonicalRayleighG ϱf ϱg 0)
  have hLp2 :
      Filter.Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ A N ω - ϱf * ϱg * Real.pi / 4) 2 P₀)
        Filter.atTop (nhds 0) := by
    have hraw := strong_law_Lp (p := 2) (by norm_num) (by simp) X hMemLpX0 hPairIndep hIdentX
    rw [hMeanX0] at hraw
    refine hraw.congr fun N ↦ ?_
    congr 1
    ext ω
    simp [A, div_eq_inv_mul]
  refine ⟨hLp2, ?_⟩
  set μX : ℝ := ϱf * ϱg * Real.pi / 4
  have hMemLpA : ∀ N, MemLp (A N) 2 P₀ := fun N ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) 2 P₀ :=
      memLp_finsetSum (Finset.range N) fun i _ ↦ memLp_canonicalRayleigh_norm_mul ϱf ϱg i
    simpa [A, div_eq_inv_mul] using hsum.const_mul ((N : ℝ)⁻¹)
  have hDist :
      Filter.Tendsto (fun N : ℕ ↦ dist (MemLp.toLp (A N) (hMemLpA N))
        (MemLp.toLp (fun _ ↦ μX) (memLp_const μX))) Filter.atTop (nhds 0) := by
    have htoReal :
        Filter.Tendsto
          (fun N : ℕ ↦ (eLpNorm (fun ω ↦ A N ω - μX) 2 P₀).toReal)
          Filter.atTop (nhds (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp2
    rw [ENNReal.toReal_zero] at htoReal
    refine htoReal.congr fun N ↦ ?_
    rw [Lp.dist_def]
    congr 1
    have hfun : (fun ω ↦ A N ω - μX) = A N - fun _ ↦ μX := rfl
    rw [hfun]
    exact (eLpNorm_congr_ae (p := 2)
      ((MemLp.coeFn_toLp (hMemLpA N)).sub (MemLp.coeFn_toLp (memLp_const μX)))).symm
  have hNormLim :
      Filter.Tendsto (fun N : ℕ ↦ ‖MemLp.toLp (A N) (hMemLpA N)‖ ^ 2)
        Filter.atTop (nhds (‖MemLp.toLp (fun _ ↦ μX) (memLp_const μX)‖ ^ 2)) :=
    ((tendsto_iff_dist_tendsto_zero.2 hDist).norm.pow 2)
  have hNormSqEq : ∀ f : CanonicalRayleighOmega → ℝ, ∀ hf : MemLp f 2 P₀,
      ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P₀ := fun f hf ↦ by
    have hint : Integrable (fun ω ↦ f ω ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
    have hnormInt : ∫ ω, ‖f ω ^ 2‖ ∂P₀ = (∫⁻ ω, ‖f ω ^ 2‖ₑ ∂P₀).toReal :=
      integral_norm_eq_lintegral_eNorm hint.1
    rw [Lp.norm_toLp, ← ENNReal.toReal_pow,
      ← eLpNorm_sq_one_eq_eLpNorm_two_sq P₀ f hf.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm, ← hnormInt]
    · simp
    · exact hint.1
  rw [hNormSqEq (fun _ ↦ μX) (memLp_const μX)] at hNormLim
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at hNormLim
  exact hNormLim.congr fun N ↦ hNormSqEq (A N) (hMemLpA N)

/-- Uniform integrability in $L^1$ of `C * f_i^2` deduced from uniform integrability in $L^2$ of
`f_i` when `0 < C`. -/
theorem unifIntegrable_const_mul_sq_one_of_two
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℝ}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ) (hf : UnifIntegrable f 2 μ)
    {C : ℝ} (hC : 0 < C) :
    UnifIntegrable (fun i x ↦ C * f i x ^ 2) 1 μ := by
  rw [unifIntegrable_iff] at hf ⊢
  intro ε hε
  let r : ℝ := if ε = ∞ then 1 else min 1 ε.toReal
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with h
    · exact zero_lt_one
    · exact lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' h)
  have hr_le : ENNReal.ofReal r ≤ ε := by
    dsimp [r]; split_ifs with h
    · rw [h]; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal h)
  let η : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (r / C))
  obtain ⟨δ, hδ_pos, hδ⟩ := hf η (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (div_pos hr_pos hC)))
  refine ⟨δ, hδ_pos, fun i s hs ↦ ?_⟩
  have hsmul :
      eLpNorm (fun x ↦ C * f i x ^ 2) 1 (μ.restrict s) =
        ENNReal.ofReal C * eLpNorm (fun x ↦ f i x ^ 2) 1 (μ.restrict s) := by
    have hfun : (fun x ↦ C * f i x ^ 2) = C • fun x ↦ f i x ^ 2 := rfl
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC.le]
  rw [hsmul, eLpNorm_sq_one_eq_eLpNorm_two_sq _ _ (hf_meas i).restrict]
  calc
    ENNReal.ofReal C * eLpNorm (f i) 2 (μ.restrict s) ^ 2
        ≤ ENNReal.ofReal C * η ^ 2 :=
          mul_le_mul_right (pow_le_pow_left' (hδ i s hs) 2) (ENNReal.ofReal C)
    _ = ENNReal.ofReal (C * (r / C)) := by
      dsimp [η]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hr_pos.le hC.le),
        ← ENNReal.ofReal_mul hC.le]
    _ = ENNReal.ofReal r := by rw [mul_div_cancel₀ _ hC.ne']
    _ ≤ ε := hr_le

/-- Existence of a non-degenerate probability space and independent i.i.d. unit-variance
circularly symmetric complex Gaussian channel sequences satisfying all hypotheses of the
asymptotic SNR theorems. -/
theorem exists_rayleigh_fading_process_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (f g : ℕ → Ω → ℂ),
        IndepFun (fun ω n ↦ f n ω) (fun ω n ↦ g n ω) P ∧
        iIndepFun f P ∧
        iIndepFun g P ∧
        (∀ n, HasLaw (f n) (scaledComplexGaussianMeasure 1) P) ∧
        (∀ n, HasLaw (g n) (scaledComplexGaussianMeasure 1) P) :=
  ⟨CanonicalRayleighOmega, inferInstance, canonicalRayleighMeasure 1 1,
    isProbabilityMeasure_canonicalRayleighMeasure 1 1,
    canonicalRayleighF, canonicalRayleighG,
    indepFun_canonicalRayleigh 1 1,
    iIndepFun_canonicalRayleighF 1 1,
    iIndepFun_canonicalRayleighG 1 1,
    hasLaw_canonicalRayleighF 1 1,
    hasLaw_canonicalRayleighG 1 1⟩

end Papers.arxiv_2301_00161
