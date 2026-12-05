module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bedin, Andrea Zanella, "Geometry and
   Wideband Performance of a Maximal Ratio Combining Beam", arXiv:2309.02824 (v1),
   https://arxiv.org/abs/2309.02824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_02824.SystemModel

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Probabilistic Beam Geometry and Sidelobe Interference Analysis

Formalization of Section 3 (Eqs. (15)-(25)) and Section 5 (`C_eff`) of Andrea Bedin and Andrea
Zanella, "Geometry and Wideband Performance of a Maximal Ratio Combining Beam"
(`arXiv:2309.02824v1`).

## Main declarations

* `arrayParamSq`, `effectiveComponentCount`,
  `effectiveComponentCount_eq_mul_one_sub_prob_ineffective`.
* `integral_id_stdComplexGaussianMeasure`, `integral_conj_stdComplexGaussianMeasure`,
  `integral_sq_stdComplexGaussianMeasure`, `integral_norm_pow_four_stdComplexGaussianMeasure`.
* `integral_sidelobeInterference_eq_zero`, `integral_norm_sq_sidelobeInterference_eq`,
  `eq20_arrayParam_sq_counterexample`.
* `prob_norm_ge_complexScalarRayleigh`, `integral_two_mul_exp_neg_sq_mul_exp`,
  `prob_ineffective_gaussianApprox`.

## Source correspondence

* `MRC_arxiv.tex:230-256` (Section 3, Eqs. (15)-(21)): `integral_sidelobeInterference_eq_zero`,
  `arrayParamSq`, `integral_norm_sq_sidelobeInterference_eq`, `eq20_arrayParam_sq_counterexample`.
* `MRC_arxiv.tex:258-269` (Section 3, Eqs. (22)-(25)): `prob_norm_ge_complexScalarRayleigh`,
  `integral_two_mul_exp_neg_sq_mul_exp`, `prob_ineffective_gaussianApprox`.
* `MRC_arxiv.tex:469` (Section 5, `C_eff`): `effectiveComponentCount`,
  `effectiveComponentCount_eq_mul_one_sub_prob_ineffective`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal Topology
namespace Papers.arxiv_2309_02824

section ArrayParamAndEffectiveCount

/-- Expected squared modulus of the component array factor over i.i.d. directions from `μ_k`. -/
def arrayParamSq {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (μ_k : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ‖componentArrayFactor A wl p.1 p.2‖ ^ 2 ∂(μ_k.prod μ_k)

/-- Definitional expansion of `arrayParamSq`. -/
theorem arrayParamSq_def {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (μ_k : Measure (EuclideanSpace ℝ (Fin d))) :
    arrayParamSq A wl μ_k = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖componentArrayFactor A wl p.1 p.2‖ ^ 2 ∂(μ_k.prod μ_k) := (rfl)

/-- `arrayParamSq` is always nonnegative. -/
theorem arrayParamSq_nonneg {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (μ_k : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ arrayParamSq A wl μ_k := integral_nonneg fun _ ↦ sq_nonneg _

private lemma measurable_antennaPhase {d N : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (n : Fin N) (wl : ℝ) : Measurable (antennaPhase A n wl) := by
  rw [show antennaPhase A n wl = fun k ↦ inner ℝ (A n) k / (‖k‖ * wl)
    from funext (antennaPhase_def A n wl)]
  exact ((continuous_const.inner continuous_id).measurable).div
    (continuous_norm.measurable.mul measurable_const)

private lemma measurable_componentArrayFactor {d N : ℕ}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      componentArrayFactor A wl p.1 p.2 := by
  simp_rw [componentArrayFactor_def]
  refine (Finset.measurable_sum Finset.univ fun n _ ↦ ?_).const_mul _
  exact ((Complex.continuous_ofReal.measurable.comp
    ((measurable_antennaPhase A n wl).comp measurable_fst)).const_mul (-Complex.I)).cexp.mul
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_antennaPhase A n wl).comp measurable_snd)).const_mul Complex.I).cexp

/-- For `0 < N` and a probability measure `μ_k`, `arrayParamSq A wl μ_k` is at most `1`. -/
theorem arrayParamSq_le_one {d N : ℕ} (hN : 0 < N)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (μ_k : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ_k] :
    arrayParamSq A wl μ_k ≤ 1 := by
  rw [arrayParamSq_def]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
    (ae_of_all _ fun p ↦ ?_)).trans_eq (by simp)
  have h1 := norm_componentArrayFactor_le_one hN A wl p.1 p.2
  nlinarith [norm_nonneg (componentArrayFactor A wl p.1 p.2)]

/-- Effective component count `M * (1 - v / (1 + v))` for `M` paths and sidelobe variance `v`. -/
def effectiveComponentCount (M : ℕ) (v : ℝ) : ℝ := (M : ℝ) * (1 - v / (1 + v))

/-- Definitional expansion of `effectiveComponentCount`. -/
theorem effectiveComponentCount_def (M : ℕ) (v : ℝ) :
    effectiveComponentCount M v = (M : ℝ) * (1 - v / (1 + v)) := (rfl)

/-- Simplified form `M / (1 + v)` of `effectiveComponentCount M v` whenever `1 + v ≠ 0`. -/
theorem effectiveComponentCount_eq (M : ℕ) {v : ℝ} (hv : 1 + v ≠ 0) :
    effectiveComponentCount M v = (M : ℝ) / (1 + v) := by
  rw [effectiveComponentCount_def]; field_simp; ring

/-- `effectiveComponentCount M v` is nonnegative whenever `0 ≤ v`. -/
theorem effectiveComponentCount_nonneg (M : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ effectiveComponentCount M v := by
  rw [effectiveComponentCount_eq M (by linarith)]; positivity

/-- `effectiveComponentCount M v` never exceeds the total path count `M` when `0 ≤ v`. -/
theorem effectiveComponentCount_le (M : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    effectiveComponentCount M v ≤ M := by
  rw [effectiveComponentCount_eq M (by linarith : (0 : ℝ) < 1 + v).ne']
  exact div_le_self (Nat.cast_nonneg M) (by linarith)

end ArrayParamAndEffectiveCount

section StdComplexGaussianMoments
open TauCeti.Probability

/-- The identity map on `ℂ` belongs to `L^p` of `stdComplexGaussianMeasure` for all finite `p`. -/
theorem memLp_stdComplexGaussianMeasure (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (id : ℂ → ℂ) p stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]
  exact (memLp_map_measure_iff (g := (id : ℂ → ℂ)) (f := fun w : Fin 1 → ℂ ↦ w 0)
    aestronglyMeasurable_id (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
    (memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 0 p hp)

/-- Every integer power of the modulus is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_norm_pow_stdComplexGaussianMeasure (n : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ n) stdComplexGaussianMeasure :=
  (memLp_stdComplexGaussianMeasure n (by simp)).integrable_norm_pow'

/-- The identity map on `ℂ` is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_id_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ z) stdComplexGaussianMeasure :=
  memLp_one_iff_integrable.mp (memLp_stdComplexGaussianMeasure 1 (by simp))

/-- Conjugation is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_conj_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ star z) stdComplexGaussianMeasure :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp integrable_id_stdComplexGaussianMeasure

/-- Squaring is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_sq_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ z ^ 2) stdComplexGaussianMeasure := by
  simpa only [sq, Pi.mul_def, id_eq] using (memLp_stdComplexGaussianMeasure 2
    (by simp)).integrable_mul (memLp_stdComplexGaussianMeasure 2 (by simp))

/-- Fourth power of modulus is integrable under `stdComplexGaussianMeasure`. -/
theorem integrable_norm_pow_four_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) stdComplexGaussianMeasure :=
  integrable_norm_pow_stdComplexGaussianMeasure 4

/-- A standard circularly symmetric complex Gaussian variable has mean zero. -/
theorem integral_id_stdComplexGaussianMeasure :
    ∫ z : ℂ, z ∂stdComplexGaussianMeasure = 0 := by
  rw [stdComplexGaussianMeasure_def,
    integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable (by fun_prop)]
  let L : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) 0
  have hL := L.integral_comp_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1))
  simpa [L, integral_id_properComplexGaussianMeasure] using hL

/-- The conjugate of a standard circularly symmetric complex Gaussian variable has mean zero. -/
theorem integral_conj_stdComplexGaussianMeasure :
    ∫ z : ℂ, star z ∂stdComplexGaussianMeasure = 0 := by
  change ∫ z : ℂ, (starRingEnd ℂ) z ∂stdComplexGaussianMeasure = 0
  rw [integral_conj, integral_id_stdComplexGaussianMeasure, map_zero]

/-- A standard circularly symmetric complex Gaussian variable has zero pseudovariance `E[Z^2]`. -/
theorem integral_sq_stdComplexGaussianMeasure :
    ∫ z : ℂ, z ^ 2 ∂stdComplexGaussianMeasure = 0 := by
  rw [stdComplexGaussianMeasure_def,
    integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable (by fun_prop)]
  simpa only [Pi.zero_apply, sub_zero, ← sq] using
    integral_mul_sub_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0 0

/-- The fourth absolute moment of a standard complex Gaussian variable is `E[‖Z‖^4] = 2`. -/
theorem integral_norm_pow_four_stdComplexGaussianMeasure :
    ∫ z : ℂ, ‖z‖ ^ 4 ∂stdComplexGaussianMeasure = 2 := by
  rw [show (fun z : ℂ ↦ ‖z‖ ^ 4) = fun z : ℂ ↦ (‖z‖ ^ 2) ^ 2 from funext fun z ↦ by ring,
    ← integral_map (μ := stdComplexGaussianMeasure) (φ := fun z : ℂ ↦ ‖z‖ ^ 2)
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop),
    map_norm_sq_stdComplexGaussianMeasure, integral_sq_expMeasure one_pos]
  norm_num

end StdComplexGaussianMoments

section SidelobeMoments

private lemma aemeasurable_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : AEMeasurable f P) : AEMeasurable (fun ω ↦ star (f ω)) P :=
  continuous_star.measurable.comp_aemeasurable hf

private lemma aemeasurable_caf {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) {k₁ k₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hk₁ : AEMeasurable k₁ P) (hk₂ : AEMeasurable k₂ P) :
    AEMeasurable (fun ω ↦ componentArrayFactor A wl (k₁ ω) (k₂ ω)) P :=
  (measurable_componentArrayFactor A wl).comp_aemeasurable (hk₁.prodMk hk₂)

private lemma measurable_eval_caf {d N M : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (m h : Fin M) : Measurable fun g : Fin M → EuclideanSpace ℝ (Fin d) ↦
      componentArrayFactor A wl (g m) (g h) :=
  (measurable_componentArrayFactor A wl).comp
    ((measurable_pi_apply m).prodMk (measurable_pi_apply h) :
      Measurable fun g : Fin M → EuclideanSpace ℝ (Fin d) ↦ (g m, g h))

private lemma memLp_sidelobeTerm {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hN : 0 < N) {α₁ : Ω → ℂ} {k₁ k₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (hα₁ : HasLaw α₁ stdComplexGaussianMeasure P)
    (hk₁ : AEMeasurable k₁ P) (hk₂ : AEMeasurable k₂ P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ star (α₁ ω) * componentArrayFactor A wl (k₁ ω) (k₂ ω)) p P := by
  refine (hα₁.memLp (memLp_stdComplexGaussianMeasure p hp)).mono
    ((aemeasurable_star hα₁.aemeasurable).mul
      (aemeasurable_caf A wl hk₁ hk₂)).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_componentArrayFactor_le_one hN A wl (k₁ ω) (k₂ ω))

/-- Sidelobe interference belongs to `L^p` for every finite `p`. -/
theorem memLp_sidelobeInterference {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl : ℝ) (h : Fin M) (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P)
    (hk : ∀ m, AEMeasurable (k m) P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h) p P := by
  rw [show (fun ω ↦ sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h) =
      ∑ m ∈ Finset.univ.erase h, fun ω ↦ star (α m ω) *
        componentArrayFactor A wl (k m ω) (k h ω) from by ext ω; simp [sidelobeInterference_def]]
  refine Finset.sum_induction _ (fun f ↦ MemLp f p P) (fun _ _ ha hb ↦ ha.add hb)
    (memLp_const 0) fun m _ ↦ memLp_sidelobeTerm hN A wl (hα m) (hk m) (hk h) p hp

/-- Sidelobe interference is integrable. -/
theorem integrable_sidelobeInterference {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl : ℝ) (h : Fin M) (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P)
    (hk : ∀ m, AEMeasurable (k m) P) :
    Integrable (fun ω ↦ sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h) P :=
  memLp_one_iff_integrable.mp (memLp_sidelobeInterference hN A wl h hα hk 1 (by simp))

/-- Squared modulus of sidelobe interference is integrable. -/
theorem integrable_norm_sq_sidelobeInterference {d N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {α : Fin M → Ω → ℂ}
    {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)} (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl : ℝ) (h : Fin M) (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P)
    (hk : ∀ m, AEMeasurable (k m) P) :
    Integrable (fun ω ↦ ‖sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h‖ ^ 2) P :=
  (memLp_sidelobeInterference hN A wl h hα hk 2 (by simp)).integrable_norm_pow (by norm_num)

/-- Mean-zero property of sidelobe interference `X_h` when path amplitudes are standard complex
Gaussian and independent of path directions. -/
theorem integral_sidelobeInterference_eq_zero {d N M : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hk : ∀ m, AEMeasurable (k m) P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P) :
    ∫ ω, sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h ∂P = 0 := by
  simp_rw [sidelobeInterference_def]
  rw [integral_finsetSum _ fun m _ ↦ memLp_one_iff_integrable.mp
    (memLp_sidelobeTerm hN A wl (hα m) (hk m) (hk h) 1 (by simp))]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hcomp : IndepFun (fun ω ↦ star (α m ω))
      (fun ω ↦ componentArrayFactor A wl (k m ω) (k h ω)) P :=
    hαk.comp (continuous_star.measurable.comp (measurable_pi_apply m))
      (measurable_eval_caf A wl m h)
  rw [hcomp.integral_fun_mul_eq_mul_integral
    (aemeasurable_star (hα m).aemeasurable).aestronglyMeasurable
    (aemeasurable_caf A wl (hk m) (hk h)).aestronglyMeasurable]
  rw [show ∫ ω, star (α m ω) ∂P = 0 from by
    change ∫ ω, (starRingEnd ℂ) (α m ω) ∂P = 0
    rw [integral_conj, (hα m).integral_eq, integral_id_stdComplexGaussianMeasure, map_zero],
    zero_mul]

/-- Exact variance `E[‖X_h‖^2] = (M - 1) * arrayParamSq A wl μ_k` for independent standard
complex Gaussian amplitudes and i.i.d. path directions. -/
theorem integral_norm_sq_sidelobeInterference_eq {d N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_k : Measure (EuclideanSpace ℝ (Fin d))}
    {α : Fin M → Ω → ℂ} {k : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M)
    (hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P) (hα_ind : iIndepFun α P)
    (hk : ∀ m, HasLaw (k m) μ_k P) (hk_ind : iIndepFun k P)
    (hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P) :
    ∫ ω, ‖sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h‖ ^ 2 ∂P =
      ((M : ℝ) - 1) * arrayParamSq A wl μ_k := by
  let s : Finset (Fin M) := Finset.univ.erase h
  let T : Fin M → Ω → ℂ := fun m ω ↦ star (α m ω) * componentArrayFactor A wl (k m ω) (k h ω)
  have hT_mem2 : ∀ m, MemLp (T m) 2 P := fun m ↦
    memLp_sidelobeTerm hN A wl (hα m) (hk m).aemeasurable (hk h).aemeasurable 2 (by simp)
  have hT_prod_int : ∀ m₁ m₂, Integrable (fun ω ↦ T m₁ ω * star (T m₂ ω)) P := fun m₁ m₂ ↦
    (hT_mem2 m₁).integrable_mul (hT_mem2 m₂).star
  have hterm : ∀ m₁ ∈ s, ∀ m₂ ∈ s, ∫ ω, T m₁ ω * star (T m₂ ω) ∂P =
      if m₁ = m₂ then (arrayParamSq A wl μ_k : ℂ) else 0 := fun m₁ hm₁ m₂ hm₂ ↦ by
    have hmul_eq : (fun ω ↦ T m₁ ω * star (T m₂ ω)) = fun ω ↦ (star (α m₁ ω) * α m₂ ω) *
        (componentArrayFactor A wl (k m₁ ω) (k h ω) *
          star (componentArrayFactor A wl (k m₂ ω) (k h ω))) := funext fun ω ↦ by
      simp only [T, star_mul, star_star]; ring
    have hind_αk : IndepFun (fun ω ↦ star (α m₁ ω) * α m₂ ω)
        (fun ω ↦ componentArrayFactor A wl (k m₁ ω) (k h ω) *
          star (componentArrayFactor A wl (k m₂ ω) (k h ω))) P :=
      hαk.comp ((continuous_star.measurable.comp (measurable_pi_apply m₁)).mul
        (measurable_pi_apply m₂ : Measurable fun f : Fin M → ℂ ↦ f m₂))
        ((measurable_eval_caf A wl m₁ h).mul
          (continuous_star.measurable.comp (measurable_eval_caf A wl m₂ h)))
    rw [hmul_eq, hind_αk.integral_fun_mul_eq_mul_integral
      ((aemeasurable_star (hα m₁).aemeasurable).mul (hα m₂).aemeasurable).aestronglyMeasurable
      ((aemeasurable_caf A wl (hk m₁).aemeasurable (hk h).aemeasurable).mul
        (aemeasurable_star (aemeasurable_caf A wl (hk m₂).aemeasurable
          (hk h).aemeasurable))).aestronglyMeasurable]
    by_cases hEq : m₁ = m₂
    · subst hEq; rw [ite_eq_left_iff.mpr fun habs ↦ absurd rfl habs]
      have hα_sq : ∫ ω, star (α m₁ ω) * α m₁ ω ∂P = 1 := by
        rw [show (fun ω ↦ star (α m₁ ω) * α m₁ ω) = fun ω ↦ ((‖α m₁ ω‖ ^ 2 : ℝ) : ℂ) from
          funext fun ω ↦ by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]]
        trans ((∫ ω, ‖α m₁ ω‖ ^ 2 ∂P : ℝ) : ℂ)
        · exact _root_.integral_ofReal
        · rw [show (fun ω ↦ ‖α m₁ ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ α m₁ from rfl,
            (hα m₁).integral_comp
              (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable,
            integral_norm_sq_stdComplexGaussianMeasure, Complex.ofReal_one]
      have hk_sq : ∫ ω, componentArrayFactor A wl (k m₁ ω) (k h ω) *
          star (componentArrayFactor A wl (k m₁ ω) (k h ω)) ∂P = (arrayParamSq A wl μ_k : ℂ) := by
        have hk_pair := (hk_ind.indepFun (Finset.mem_erase.mp hm₁).1).hasLaw_prod (hk m₁) (hk h)
        rw [show (fun ω ↦ componentArrayFactor A wl (k m₁ ω) (k h ω) *
            star (componentArrayFactor A wl (k m₁ ω) (k h ω))) = fun ω ↦
            ((‖componentArrayFactor A wl (k m₁ ω) (k h ω)‖ ^ 2 : ℝ) : ℂ) from funext fun ω ↦ by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
        trans ((∫ ω, ‖componentArrayFactor A wl (k m₁ ω) (k h ω)‖ ^ 2 ∂P : ℝ) : ℂ)
        · exact _root_.integral_ofReal
        · rw [show (fun ω ↦ ‖componentArrayFactor A wl (k m₁ ω) (k h ω)‖ ^ 2) = (fun p :
              EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ‖componentArrayFactor A wl p.1 p.2‖ ^ 2) ∘ (fun ω ↦ (k m₁ ω, k h ω)) from rfl,
            hk_pair.integral_comp ((measurable_componentArrayFactor A wl).norm.pow_const
              2).aestronglyMeasurable, arrayParamSq_def]
      rw [hα_sq, one_mul, hk_sq]
    · rw [ite_eq_right_iff.mpr fun habs ↦ absurd habs hEq]
      have hind12 : IndepFun (fun ω ↦ star (α m₁ ω)) (α m₂) P :=
        (hα_ind.indepFun hEq).comp continuous_star.measurable measurable_id
      rw [hind12.integral_fun_mul_eq_mul_integral
        (aemeasurable_star (hα m₁).aemeasurable).aestronglyMeasurable
        (hα m₂).aemeasurable.aestronglyMeasurable, (hα m₂).integral_eq,
        integral_id_stdComplexGaussianMeasure, mul_zero, zero_mul]
  have hpoint : (fun ω ↦ ((‖sidelobeInterference (fun m ↦ α m ω)
      (fun m ↦ k m ω) A wl h‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ ∑ m₁ ∈ s, ∑ m₂ ∈ s, T m₁ ω * star (T m₂ ω) := funext fun ω ↦ by
    rw [sidelobeInterference_def]; change ((‖∑ m ∈ s, T m ω‖ ^ 2 : ℝ) : ℂ) = _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
  apply Complex.ofReal_injective; trans ∫ ω, ((‖sidelobeInterference
      (fun m ↦ α m ω) (fun m ↦ k m ω) A wl h‖ ^ 2 : ℝ) : ℂ) ∂P
  · exact (_root_.integral_ofReal).symm
  rw [hpoint, integral_finsetSum s fun m₁ _ ↦ integrable_finsetSum s fun m₂ _ ↦ hT_prod_int m₁ m₂]
  trans ∑ _m₁ ∈ s, (arrayParamSq A wl μ_k : ℂ)
  · refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [integral_finsetSum s fun m₂ _ ↦ hT_prod_int m₁ m₂, Finset.sum_eq_single m₁
      (fun m₂ hm₂ hne ↦ by rw [hterm m₁ hm₁ m₂ hm₂,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne])
      (fun hnot ↦ absurd hm₁ hnot), hterm m₁ hm₁ m₁ hm₁,
      ite_eq_left_iff.mpr fun habs ↦ absurd rfl habs]
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ h),
      Finset.card_fin]
    push_cast [Nat.cast_sub hM]; ring

end SidelobeMoments

section Eq20Counterexample

private lemma inner_toLp_fin3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (WithLp.toLp 2 ![x₁, y₁, z₁]) (WithLp.toLp 2 ![x₂, y₂, z₂]) =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_three, dotProduct]; ring

private lemma norm_toLp_unit (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_fin3]; nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma componentArrayFactor_counter_eval :
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, WithLp.toLp 2 ![Real.pi, 0, 0]]
    componentArrayFactor A 1 e₁ e₁ = 1 ∧ componentArrayFactor A 1 e₂ e₂ = 1 ∧
      componentArrayFactor A 1 e₁ e₂ = 0 ∧ componentArrayFactor A 1 e₂ e₁ = 0 := by
  intro e₁ e₂ A
  have hp0 (r) : antennaPhase A 0 1 r = 0 := by rw [antennaPhase_def]; simp [A]
  have hp1_e₁ : antennaPhase A 1 1 e₁ = Real.pi := by
    rw [antennaPhase_def]; dsimp only [A, e₁]; rw [Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_toLp_fin3, norm_toLp_unit 1 0 (by norm_num)]; ring
  have hp1_e₂ : antennaPhase A 1 1 e₂ = 0 := by
    rw [antennaPhase_def]; dsimp only [A, e₂]; rw [Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_toLp_fin3, norm_toLp_unit 0 1 (by norm_num)]; ring
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 :=
    mul_comm _ (Real.pi : ℂ) ▸ Complex.exp_pi_mul_I
  have hexp_neg : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [neg_mul, Complex.exp_neg, hexp]; norm_num
  refine ⟨componentArrayFactor_self (by norm_num) A 1 e₁,
    componentArrayFactor_self (by norm_num) A 1 e₂, ?_, ?_⟩
  · rw [componentArrayFactor_def, Fin.sum_univ_two, hp0, hp0, hp1_e₁, hp1_e₂]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hexp_neg]; norm_num
  · rw [componentArrayFactor_def, Fin.sum_univ_two, hp0, hp0, hp1_e₁, hp1_e₂]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul, hexp]; norm_num

/-- Concrete 2-antenna, 2-path counterexample on the canonical product probability space showing
`arrayParamSq A 1 μ_k = 1 / 2 = E[‖X_0‖^2]`, while `(2 - 1) * (arrayParamSq A 1 μ_k)^2 = 1 / 4`. -/
theorem eq20_arrayParam_sq_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, WithLp.toLp 2 ![Real.pi, 0, 0]]
    let μ_k : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₂
    let P : Measure ((Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3))) :=
      (Measure.pi fun _ ↦ stdComplexGaussianMeasure).prod (Measure.pi fun _ ↦ μ_k)
    let α : Fin 2 → ((Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3))) → ℂ := fun m ω ↦ ω.1 m
    let k : Fin 2 → ((Fin 2 → ℂ) × (Fin 2 → EuclideanSpace ℝ (Fin 3))) →
        EuclideanSpace ℝ (Fin 3) := fun m ω ↦ ω.2 m
    IsProbabilityMeasure μ_k ∧ IsProbabilityMeasure P ∧
      (∀ m, HasLaw (α m) stdComplexGaussianMeasure P) ∧ iIndepFun α P ∧
      (∀ m, HasLaw (k m) μ_k P) ∧ iIndepFun k P ∧
      IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P ∧ arrayParamSq A 1 μ_k = 1 / 2 ∧
      ∫ ω, ‖sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A 1 0‖ ^ 2 ∂P = 1 / 2 ∧
      ∫ ω, ‖sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A 1 0‖ ^ 2 ∂P ≠
        ((2 : ℝ) - 1) * (arrayParamSq A 1 μ_k) ^ 2 := by
  intro e₁ e₂ A μ_k P α k
  have hμk : IsProbabilityMeasure μ_k := ⟨by simp only [μ_k, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, one_div,
    ENNReal.inv_two_add_inv_two]⟩
  have hP : IsProbabilityMeasure P := by let _ := hμk; dsimp [P]; infer_instance
  let _ : IsProbabilityMeasure μ_k := hμk; let _ : IsProbabilityMeasure P := hP
  let π₁ : Measure (Fin 2 → ℂ) := Measure.pi fun _ ↦ stdComplexGaussianMeasure
  let π₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 3)) := Measure.pi fun _ ↦ μ_k
  have hα : ∀ m, HasLaw (α m) stdComplexGaussianMeasure P := fun m ↦
    ((measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) m).comp
      (measurePreserving_fst (μ := π₁) (ν := π₂))).hasLaw
  have hk : ∀ m, HasLaw (k m) μ_k P := fun m ↦
    ((measurePreserving_eval (fun _ : Fin 2 ↦ μ_k) m).comp
      (measurePreserving_snd (μ := π₁) (ν := π₂))).hasLaw
  have hα_ind : iIndepFun α P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun m ↦ (hα m).aemeasurable)]
    exact (measurePreserving_fst (μ := π₁) (ν := π₂)).map_eq.trans
      (congrArg (Measure.pi : (Fin 2 → Measure ℂ) → _) (funext fun m ↦ (hα m).map_eq.symm))
  have hk_ind : iIndepFun k P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun m ↦ (hk m).aemeasurable)]
    exact (measurePreserving_snd (μ := π₁) (ν := π₂)).map_eq.trans
      (congrArg (Measure.pi : (Fin 2 → Measure (EuclideanSpace ℝ (Fin 3))) → _)
        (funext fun m ↦ (hk m).map_eq.symm))
  have hαk : IndepFun (fun ω m ↦ α m ω) (fun ω m ↦ k m ω) P := by
    change IndepFun Prod.fst Prod.snd P; rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
      (measurePreserving_fst (μ := π₁) (ν := π₂)).map_eq,
      (measurePreserving_snd (μ := π₁) (ν := π₂)).map_eq]; exact Measure.map_id
  have har : arrayParamSq A 1 μ_k = 1 / 2 := by
    rw [arrayParamSq_def]
    have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ‖componentArrayFactor A 1 p.1 p.2‖ ^ 2) (μ_k.prod μ_k) :=
      Integrable.of_bound ((measurable_componentArrayFactor A 1).norm.pow_const
        2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_componentArrayFactor_le_one (by norm_num) A 1 p.1 p.2,
          norm_nonneg (componentArrayFactor A 1 p.1 p.2)])
    have h_int_μk (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
        ∫ x, g x ∂μ_k = 1 / 2 * g e₁ + 1 / 2 * g e₂ := by
      dsimp [μ_k]
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]
    rw [integral_prod _ hint]; simp_rw [h_int_μk]
    obtain ⟨h11, h22, h12, h21⟩ := componentArrayFactor_counter_eval
    dsimp only at h11 h22 h12 h21; dsimp only [e₁, e₂, A]
    rw [h11, h12, h21, h22]; norm_num
  have hvar : ∫ ω, ‖sidelobeInterference (fun m ↦ α m ω) (fun m ↦ k m ω) A 1 0‖ ^ 2 ∂P =
      1 / 2 := by
    rw [integral_norm_sq_sidelobeInterference_eq (by norm_num) (by norm_num) A 1 0
      hα hα_ind hk hk_ind hαk, har]; norm_num
  refine ⟨hμk, hP, hα, hα_ind, hk, hk_ind, hαk, har, hvar, ?_⟩
  rw [hvar, har]; norm_num

end Eq20Counterexample

section GaussianApproximation
open TauCeti.Probability

/-- Tail probability `P(z ≤ ‖X‖) = exp(-z^2 / v)` for `X ~ CN(0, v)` (`0 < v`, `0 ≤ z`). -/
theorem prob_norm_ge_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v z : ℝ} (hX : HasLaw X (complexScalarRayleighLaw v) P)
    (hv : 0 < v) (hz : 0 ≤ z) : P.real {ω | z ≤ ‖X ω‖} = Real.exp (-(z ^ 2 / v)) := by
  rw [show {ω | z ≤ ‖X ω‖} = {ω | z ^ 2 ≤ ‖X ω‖ ^ 2} from Set.ext fun ω ↦
      (sq_le_sq₀ hz (norm_nonneg (X ω))).symm,
    (hasLaw_norm_sq_of_complexScalarRayleigh hX hv).measureReal_eq
      (measurableSet_Ici : MeasurableSet {x : ℝ | z ^ 2 ≤ x})]
  have _ := nullSingletonClass_expMeasure v⁻¹
  change (expMeasure v⁻¹).real (Ici (z ^ 2)) = Real.exp (-(z ^ 2 / v))
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure (inv_pos.mpr hv) (z ^ 2),
    ite_eq_left (sq_nonneg z), inv_mul_eq_div]

/-- Improper exponential integral `∫_{0}^{∞} 2 z exp(-z^2) exp(-z^2 / v) dz = v / (1 + v)`. -/
theorem integral_two_mul_exp_neg_sq_mul_exp {v : ℝ} (hv : 0 < v) :
    ∫ z in Set.Ioi (0 : ℝ), 2 * z * Real.exp (-z ^ 2) * Real.exp (-(z ^ 2 / v)) =
      v / (1 + v) := by
  let c : ℝ := 1 + v⁻¹; have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun z ↦ -(c⁻¹ * Real.exp (-(c * z ^ 2)))
  have hderiv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt g (2 * z * Real.exp (-(c * z ^ 2))) z := fun z _ ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ -(c * x ^ 2)) (-(c * (2 * z))) z := by
      simpa only [neg_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        (hasDerivAt_pow 2 z).const_mul (-c)
    convert (hpow.exp.const_mul (-c⁻¹)) using 1
    · ext x; ring
    · field_simp [hc.ne']
  have hfn : (fun z : ℝ ↦ 2 * z * Real.exp (-z ^ 2) * Real.exp (-(z ^ 2 / v))) =
      fun z : ℝ ↦ 2 * z * Real.exp (-(c * z ^ 2)) := funext fun z ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring
  rw [hfn, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun z hz ↦ by
      have hz0 : 0 < z := mem_Ioi.mp hz; positivity) (by
    have harg := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
    simpa [g] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul c⁻¹).neg)]
  simp only [g, c, sq, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add]
  field_simp [(by positivity : 1 + v ≠ 0)]; ring

/-- Marginal ineffectiveness probability `P(‖star α₁‖ ≤ ‖X‖) = v / (1 + v)` for independent
`α₁ ~ CN(0, 1)` and `X ~ CN(0, v)` (`0 < v`). -/
theorem prob_ineffective_gaussianApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₁ X : Ω → ℂ} {v : ℝ} (hα₁ : HasLaw α₁ stdComplexGaussianMeasure P)
    (hX : HasLaw X (complexScalarRayleighLaw v) P) (hindep : IndepFun α₁ X P) (hv : 0 < v) :
    P.real {ω | ‖star (α₁ ω)‖ ≤ ‖X ω‖} = v / (1 + v) := by
  let _ := hα₁.isProbabilityMeasure
  have hset : {ω | ‖star (α₁ ω)‖ ≤ ‖X ω‖} = {ω | ‖α₁ ω‖ ^ 2 ≤ ‖X ω‖ ^ 2} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, norm_star]
    exact (sq_le_sq₀ (norm_nonneg (α₁ ω)) (norm_nonneg (X ω))).symm
  have hU : HasLaw (fun ω ↦ ‖α₁ ω‖ ^ 2) (expMeasure 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp hα₁
  have hpair : HasLaw (fun ω ↦ (‖α₁ ω‖ ^ 2, ‖X ω‖ ^ 2))
      ((expMeasure 1).prod (expMeasure v⁻¹)) P :=
    (hindep.comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)).hasLaw_prod hU
      (hasLaw_norm_sq_of_complexScalarRayleigh hX hv)
  have _ := isProbabilityMeasure_expMeasure one_pos; have _ := nullSingletonClass_expMeasure v⁻¹
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv)
  have hpre_eq := hpair.measureReal_eq (p := fun p : ℝ × ℝ ↦ p.1 ≤ p.2) measurableSet_le'
  have hprod : ((expMeasure 1).prod (expMeasure v⁻¹)) {p : ℝ × ℝ | p.1 ≤ p.2} =
      ∫⁻ u, ENNReal.ofReal (Real.exp (-(v⁻¹ * u))) ∂expMeasure 1 := by
    rw [Measure.prod_apply measurableSet_le']
    refine lintegral_congr_ae ((ae_pos_expMeasure 1).mono fun u hu ↦ ?_); dsimp only
    rw [show Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} = Ici u from rfl, measure_congr
      Ioi_ae_eq_Ici.symm, measure_Ioi_expMeasure (inv_pos.mpr hv) u, ite_eq_left hu.le]
  have hofReal : ENNReal.ofReal (∫ u : ℝ, Real.exp (-v⁻¹ * u) ∂expMeasure 1) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (-(v⁻¹ * u))) ∂expMeasure 1 := by
    simpa only [neg_mul] using ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_mul_expMeasure_iff (t := -v⁻¹) one_pos).mpr (by linarith [inv_pos.mpr hv]))
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)
  have hmgf : ∫ u : ℝ, Real.exp (-v⁻¹ * u) ∂expMeasure 1 = v / (1 + v) := by
    have h1 := mgf_id_expMeasure (r := 1) one_pos (t := -v⁻¹) (by linarith [inv_pos.mpr hv])
    rw [mgf] at h1; simp only [id_eq] at h1; rw [h1, sub_neg_eq_add]
    have hne : v ≠ 0 := hv.ne'; field_simp [hne]; ring
  rw [hset, hpre_eq, measureReal_def, hprod, ← hofReal, hmgf, ENNReal.toReal_ofReal (by positivity)]

/-- Under the Gaussian approximation, `M * (1 - P_ineff) = effectiveComponentCount M v`. -/
theorem effectiveComponentCount_eq_mul_one_sub_prob_ineffective
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α₁ X : Ω → ℂ} {M : ℕ} {v : ℝ}
    (hα₁ : HasLaw α₁ stdComplexGaussianMeasure P)
    (hX : HasLaw X (complexScalarRayleighLaw v) P) (hindep : IndepFun α₁ X P) (hv : 0 < v) :
    (M : ℝ) * (1 - P.real {ω | ‖star (α₁ ω)‖ ≤ ‖X ω‖}) = effectiveComponentCount M v := by
  rw [prob_ineffective_gaussianApprox hα₁ hX hindep hv, effectiveComponentCount_def]

end GaussianApproximation
end Papers.arxiv_2309_02824
