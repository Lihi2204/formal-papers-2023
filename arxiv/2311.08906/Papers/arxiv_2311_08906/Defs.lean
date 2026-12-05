module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MIsometry.MultiplicationSpectrum
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.PDE.LogarithmicLaplacian.RealMultiplier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Setup and Operators for Non-Local Convolution Operators with Potential

Definitions and fundamental operator-theoretic properties for the self-adjoint non-local
operator `L u = a * u + V u` on `L²(ℝᵈ; ℂ)` (`EuclideanSpace ℝ (Fin d)`), following Section 2
and Sections 3–4 of `arXiv:2311.08906`.

## Main declarations

* `Papers.«arxiv-2311.08906».kernelFourier`, `kernelFourierRe`, `aMin`, `aMax`
* `Papers.«arxiv-2311.08906».VanishesAtInfty`, `vMin`, `vMax`, `muZero`, `muOne`
* `Papers.«arxiv-2311.08906».convolutionOp`, `potentialOp`, `nonlocalOp`
* `Papers.«arxiv-2311.08906».isSelfAdjoint_nonlocalOp`
* `Papers.«arxiv-2311.08906».annulus`, `annulusAvg`, `heavyTailChar`

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 1 (`\label{L}`), Section 2 (`\label{prop_aa}`, `\label{ess_ogr}`, `\label{vani_infi}`,
  `\label{aV0}`), Section 3 (`G_R`, `\langle V \rangle`, `\langle \hat a \rangle`,
  `\label{char_a_ht}`).

-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Convolution

namespace Papers.arxiv_2311_08906

section FourierKernel

variable {d : ℕ}

/-- The unnormalized `L¹` Fourier transform of an integrable kernel `a : ℝᵈ → ℂ`:
`â(ξ) = ∫ z, exp(-i ⟪z, ξ⟫) * a z dz`. -/
def kernelFourier (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z

/-- Definitional unfolding of `kernelFourier`. -/
theorem kernelFourier_def (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourier a ξ =
      ∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z := by
  rfl

/-- Real part of `kernelFourier a ξ`. -/
def kernelFourierRe (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (kernelFourier a ξ).re

/-- Definitional unfolding of `kernelFourierRe`. -/
theorem kernelFourierRe_def (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourierRe a ξ = (kernelFourier a ξ).re := by rfl

/-- Infimum of the real Fourier symbol `a_min := inf_{ℝᵈ} Re(â)`. -/
def aMin (a : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  sInf (Set.range (kernelFourierRe a))

/-- Definitional unfolding of `aMin`. -/
theorem aMin_def (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    aMin a = sInf (Set.range (kernelFourierRe a)) := by rfl

/-- Supremum of the real Fourier symbol `a_max := sup_{ℝᵈ} Re(â)`. -/
def aMax (a : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  sSup (Set.range (kernelFourierRe a))

/-- Definitional unfolding of `aMax`. -/
theorem aMax_def (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    aMax a = sSup (Set.range (kernelFourierRe a)) := by rfl

/-- Relation between `kernelFourier a ξ` and Mathlib's `𝓕 a ((2 * π)⁻¹ • ξ)`. -/
theorem kernelFourier_eq_fourierIntegral (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourier a ξ = 𝓕 a ((2 * Real.pi)⁻¹ • ξ) := by
  rw [kernelFourier_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp

/-- Relation `𝓕 a η = kernelFourier a ((2 * π) • η)`. -/
theorem fourierIntegral_eq_kernelFourier (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 a η = kernelFourier a ((2 * Real.pi) • η) := by
  rw [kernelFourier_eq_fourierIntegral, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Uniform bound `‖kernelFourier a ξ‖ ≤ ∫ z, ‖a z‖`. -/
theorem norm_kernelFourier_le (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖kernelFourier a ξ‖ ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
  rw [kernelFourier_eq_fourierIntegral]
  exact Real.norm_fourier_le_integral_norm a _

/-- Continuity of `kernelFourier a` when `a ∈ L¹(ℝᵈ)`. -/
theorem continuous_kernelFourier {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (kernelFourier a) := by
  have heq : kernelFourier a = fun ξ ↦ 𝓕 a ((2 * Real.pi)⁻¹ • ξ) :=
    funext (kernelFourier_eq_fourierIntegral a)
  rw [heq]
  exact ha.continuous_fourier.comp (continuous_const_smul _)

/-- Continuity of `kernelFourierRe a` when `a ∈ L¹(ℝᵈ)`. -/
theorem continuous_kernelFourierRe {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (kernelFourierRe a) :=
  Complex.continuous_re.comp (continuous_kernelFourier ha)

/-- Riemann--Lebesgue lemma for `kernelFourier a`: `kernelFourier a ξ → 0` as `‖ξ‖ → ∞`. -/
theorem tendsto_kernelFourier_cocompact (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    Tendsto (kernelFourier a) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have heq : kernelFourier a = fun ξ ↦ 𝓕 a ((2 * Real.pi)⁻¹ • ξ) :=
    funext (kernelFourier_eq_fourierIntegral a)
  rw [heq]
  have hfeq : 𝓕 a = fun w ↦ ∫ v : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪v, w⟫_ℝ) • a v :=
    funext (Real.fourier_eq a)
  have hrl : Tendsto (𝓕 a) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [hfeq]
    exact _root_.tendsto_integral_exp_inner_smul_cocompact a
  refine hrl.comp ?_
  have hinj : Function.Injective (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ) :=
    fun x y h ↦ smul_right_injective _ (inv_ne_zero (by positivity)) h
  have hcl : IsClosedEmbedding (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))).isClosedEmbedding
  exact hcl.tendsto_cocompact

/-- Riemann--Lebesgue lemma for `kernelFourierRe a`. -/
theorem tendsto_kernelFourierRe_cocompact (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    Tendsto (kernelFourierRe a) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hre : kernelFourierRe a = Complex.re ∘ kernelFourier a :=
    funext (kernelFourierRe_def a)
  rw [hre]
  simpa using (Complex.continuous_re.tendsto 0).comp (tendsto_kernelFourier_cocompact a)

/-- Hermitian symmetry `a(-x) = conj(a(x))` makes `kernelFourier a` real-valued everywhere. -/
theorem kernelFourier_im_eq_zero {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) (ξ : EuclideanSpace ℝ (Fin d)) :
    (kernelFourier a ξ).im = 0 := by
  have hconj : starRingEnd ℂ (kernelFourier a ξ) = kernelFourier a ξ := by
    rw [kernelFourier_def]
    calc
      starRingEnd ℂ (∫ z, Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z)
          = ∫ z, starRingEnd ℂ (Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z) :=
              (integral_conj).symm
      _ = ∫ z, Complex.exp (-((⟪-z, ξ⟫_ℝ : ℂ)) * Complex.I) * a (-z) := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          rw [map_mul, ← Complex.exp_conj, hsym z]
          congr 2
          simp [inner_neg_left, Complex.conj_ofReal]
      _ = ∫ z, Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z :=
          integral_neg_eq_self (fun z ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * a z) volume
  exact Complex.conj_eq_iff_im.mp hconj

/-- When `a(-x) = conj(a(x))`, `kernelFourier a ξ = (kernelFourierRe a ξ : ℂ)`. -/
theorem kernelFourier_eq_ofReal_re {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourier a ξ = (kernelFourierRe a ξ : ℂ) :=
  Complex.ext rfl (kernelFourier_im_eq_zero hsym ξ)

/-- Lower and upper bounds on `Set.range (kernelFourierRe a)`. -/
theorem bddBelow_range_kernelFourierRe (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    BddBelow (Set.range (kernelFourierRe a)) := by
  refine ⟨-(∫ z, ‖a z‖), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  have h1 := abs_le.mp (Complex.abs_re_le_norm (kernelFourier a ξ))
  rw [kernelFourierRe_def]
  linarith [h1.1, norm_kernelFourier_le a ξ]

theorem bddAbove_range_kernelFourierRe (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    BddAbove (Set.range (kernelFourierRe a)) := by
  refine ⟨∫ z, ‖a z‖, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  have h1 := abs_le.mp (Complex.abs_re_le_norm (kernelFourier a ξ))
  rw [kernelFourierRe_def]
  linarith [h1.2, norm_kernelFourier_le a ξ]

theorem aMin_le_kernelFourierRe (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    aMin a ≤ kernelFourierRe a ξ :=
  csInf_le (bddBelow_range_kernelFourierRe a) ⟨ξ, rfl⟩

theorem kernelFourierRe_le_aMax (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourierRe a ξ ≤ aMax a :=
  le_csSup (bddAbove_range_kernelFourierRe a) ⟨ξ, rfl⟩

/-- When `1 ≤ d`, `aMin a ≤ 0 ≤ aMax a`. -/
theorem aMin_le_zero_le_aMax (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    aMin a ≤ 0 ∧ 0 ≤ aMax a := by
  have : Nonempty (EuclideanSpace ℝ (Fin d)) := ⟨0⟩
  have hncomp : ¬ CompactSpace (EuclideanSpace ℝ (Fin d)) := by
    intro hcomp
    have hfin : (0 : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa [finrank_euclideanSpace_fin] using hd
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hbd : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      isCompact_univ.isBounded
    obtain ⟨R, hR⟩ := hbd.exists_norm_le
    have hnorm : ‖((R + 1 : ℝ) • v)‖ ≤ R := hR _ (Set.mem_univ _)
    have hv1 : ‖v‖ = 1 := by simp [v]
    rw [norm_smul, Real.norm_eq_abs, hv1, mul_one] at hnorm
    linarith [le_abs_self (R + 1)]
  have hne : (cocompact (EuclideanSpace ℝ (Fin d))).NeBot :=
    Filter.cocompact_neBot_iff.mpr (not_compactSpace_iff.mp hncomp)
  have hcl : (0 : ℝ) ∈ closure (Set.range (kernelFourierRe a)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ξ, hξ⟩ := ((tendsto_kernelFourierRe_cocompact a).eventually hU).exists
    exact ⟨kernelFourierRe a ξ, hξ, ⟨ξ, rfl⟩⟩
  have hsub : Set.range (kernelFourierRe a) ⊆ Set.Icc (aMin a) (aMax a) := by
    rintro _ ⟨ξ, rfl⟩
    exact ⟨aMin_le_kernelFourierRe a ξ, kernelFourierRe_le_aMax a ξ⟩
  have hmem := isClosed_Icc.closure_subset_iff.mpr hsub hcl
  exact ⟨hmem.1, hmem.2⟩

/-- For `a ∈ L¹(ℝᵈ)`, the closure of `Set.range (kernelFourierRe a)` is `[aMin a, aMax a]`. -/
theorem closure_range_kernelFourierRe {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    closure (Set.range (kernelFourierRe a)) = Set.Icc (aMin a) (aMax a) := by
  apply Subset.antisymm
  · refine isClosed_Icc.closure_subset_iff.mpr ?_
    rintro _ ⟨ξ, rfl⟩
    exact ⟨aMin_le_kernelFourierRe a ξ, kernelFourierRe_le_aMax a ξ⟩
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hlt1
    · exact csInf_mem_closure (Set.range_nonempty _) (bddBelow_range_kernelFourierRe a)
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt2
      · exact csSup_mem_closure (Set.range_nonempty _) (bddAbove_range_kernelFourierRe a)
      · obtain ⟨y₁, ⟨x₁, rfl⟩, hy₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt1
        obtain ⟨y₂, ⟨x₂, rfl⟩, hy₂⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt2
        have hivt := isPreconnected_univ.image (kernelFourierRe a)
          (continuous_kernelFourierRe ha).continuousOn
        rw [Set.image_univ] at hivt
        have hy_mem : y ∈ Set.Icc (kernelFourierRe a x₁) (kernelFourierRe a x₂) :=
          ⟨hy₁.le, hy₂.le⟩
        exact subset_closure (hivt.Icc_subset ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hy_mem)

/-- For `a ∈ L¹(ℝᵈ)`, the essential range of `η ↦ kernelFourierRe a ((2 * π) • η)`
with respect to Lebesgue measure equals `[aMin a, aMax a]`. -/
theorem essRange_kernelFourierRe_rescale {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    essRange (fun η : EuclideanSpace ℝ (Fin d) ↦ kernelFourierRe a ((2 * Real.pi) • η))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) = Set.Icc (aMin a) (aMax a) := by
  let f := fun η : EuclideanSpace ℝ (Fin d) ↦ kernelFourierRe a ((2 * Real.pi) • η)
  have hf_cont : Continuous f :=
    (continuous_kernelFourierRe ha).comp (continuous_const_smul _)
  have hf_range : Set.range f = Set.range (kernelFourierRe a) := by
    ext y; simp only [Set.mem_range, f]
    refine ⟨fun ⟨η, hη⟩ ↦ ⟨(2 * Real.pi) • η, hη⟩, fun ⟨ξ, hξ⟩ ↦ ⟨(2 * Real.pi)⁻¹ • ξ, ?_⟩⟩
    rwa [smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
  rw [← closure_range_kernelFourierRe ha, ← hf_range]
  ext y
  rw [mem_essRange_iff, Metric.mem_closure_iff]
  constructor
  · intro hy ε hε
    have hne : (volume (f ⁻¹' Metric.ball y ε)) ≠ 0 := hy _ (Metric.ball_mem_nhds y hε)
    by_contra hzero
    push Not at hzero
    apply hne
    rw [measure_eq_zero_iff_ae_notMem]
    exact .of_forall fun η hη ↦
      not_lt_of_ge (hzero (f η) ⟨η, rfl⟩) (by simpa [dist_comm] using hη)
  · intro hy U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (isOpen_interior) y
      (mem_interior_iff_mem_nhds.mpr hU)
    obtain ⟨_, ⟨η, rfl⟩, hdist⟩ := hy ε hε
    have hmem : f η ∈ U := interior_subset (hεU (by simpa [dist_comm] using hdist))
    have hopen : IsOpen (f ⁻¹' (interior U)) := isOpen_interior.preimage hf_cont
    have hη_in : η ∈ f ⁻¹' (interior U) := hεU (by simpa [dist_comm] using hdist)
    exact fun hzero ↦ (hopen.measure_ne_zero volume ⟨η, hη_in⟩)
      (measure_mono_null (preimage_mono interior_subset) hzero)

end FourierKernel

section PotentialDefs

variable {d : ℕ}

/-- Essential vanishing at infinity of `V : ℝᵈ → ℝ` in the `L^∞` sense (`\eqref{vani_infi}`):
for every `δ > 0`, there exists `N` such that `|V x| ≤ δ` almost everywhere on `{x | N ≤ ‖x‖}`. -/
def VanishesAtInfty (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℝ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), N ≤ ‖x‖ → |V x| ≤ δ

/-- Definitional unfolding of `VanishesAtInfty`. -/
theorem vanishesAtInfty_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    VanishesAtInfty V = (∀ δ : ℝ, 0 < δ → ∃ N : ℝ,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), N ≤ ‖x‖ → |V x| ≤ δ) := by rfl

/-- Essential infimum `V_min` of `V : ℝᵈ → ℝ`. -/
def vMin (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  essInf V (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `vMin`. -/
theorem vMin_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    vMin V = essInf V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Essential supremum `V_max` of `V : ℝᵈ → ℝ`. -/
def vMax (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  essSup V (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `vMax`. -/
theorem vMax_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    vMax V = essSup V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by rfl

/-- `μ₀ = min(a_min, V_min)`. -/
def muZero (a : EuclideanSpace ℝ (Fin d) → ℂ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  min (aMin a) (vMin V)

/-- Definitional unfolding of `muZero`. -/
theorem muZero_def (a : EuclideanSpace ℝ (Fin d) → ℂ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    muZero a V = min (aMin a) (vMin V) := by rfl

/-- `μ₁ = max(a_max, V_max)`. -/
def muOne (a : EuclideanSpace ℝ (Fin d) → ℂ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  max (aMax a) (vMax V)

/-- Definitional unfolding of `muOne`. -/
theorem muOne_def (a : EuclideanSpace ℝ (Fin d) → ℂ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    muOne a V = max (aMax a) (vMax V) := by rfl

/-- Membership of `V` in `L^∞` as a real function is equivalent to `MemLp (fun x ↦ (V x : ℂ)) ∞`. -/
theorem memLp_ofReal_top_iff {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemLp (fun x ↦ (V x : ℂ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔
      MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have heq_re : (fun x ↦ ((V x : ℂ)).re) = V := funext fun _ ↦ rfl
  constructor <;> intro h
  · have hmeas : AEStronglyMeasurable V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simpa only [heq_re] using
        Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_exponent_top hmeas]
    have heq : eLpNormEssSup V (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        eLpNorm (fun x ↦ (V x : ℂ)) ∞ volume := by
      rw [eLpNorm_exponent_top h.aestronglyMeasurable]
      simp only [eLpNormEssSup, eNorm_eq_nnNorm, Complex.nnNorm_real]
    rw [heq]
    exact h
  · have hmeas : AEStronglyMeasurable (fun x ↦ (V x : ℂ))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_exponent_top hmeas]
    have heq : eLpNormEssSup (fun x ↦ (V x : ℂ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        eLpNorm V ∞ volume := by
      rw [eLpNorm_exponent_top h.aestronglyMeasurable]
      simp only [eLpNormEssSup, eNorm_eq_nnNorm, Complex.nnNorm_real]
    rw [heq]
    exact h

private theorem memLp_top_ae_bound {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ M : ℝ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ‖V x‖ ≤ M := by
  refine ⟨‖hV.toLp V‖, ?_⟩
  filter_upwards [hV.coeFn_toLp, Lp.ae_norm_le_norm_top (hV.toLp V)] with x hx hnx
  simpa [hx] using hnx

/-- When `V ∈ L^∞(ℝᵈ)`, `vMin V ≤ᵐ[volume] V` and `V ≤ᵐ[volume] vMax V`. -/
theorem ae_vMin_le_and_le_vMax {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), vMin V ≤ V x) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), V x ≤ vMax V) := by
  obtain ⟨M, hM⟩ := memLp_top_ae_bound hV
  have hbdd_hi : IsBoundedUnder (· ≤ ·) (ae (volume : Measure (EuclideanSpace ℝ (Fin d)))) V :=
    ⟨M, hM.mono fun x hx ↦ le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hx)⟩
  have hbdd_lo : IsBoundedUnder (· ≥ ·) (ae (volume : Measure (EuclideanSpace ℝ (Fin d)))) V :=
    ⟨-M, hM.mono fun x hx ↦ by
      have habs := abs_le.mp (by simpa [Real.norm_eq_abs] using hx : |V x| ≤ M)
      exact habs.1⟩
  exact ⟨ae_essInf_le (hf := hbdd_lo), ae_le_essSup (hf := hbdd_hi)⟩

/-- If `0 < d` and `V` vanishes at infinity, then `0 ∈ essRange V volume`. -/
theorem zero_mem_essRange_of_vanishesAtInfty (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV0 : VanishesAtInfty V) :
    (0 : ℝ) ∈ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [mem_essRange_iff_ball]
  intro δ hδ
  obtain ⟨N, hN⟩ := hV0 (δ / 2) (half_pos hδ)
  let N' := max N 1
  have hmeas_set : volume {x : EuclideanSpace ℝ (Fin d) | N' ≤ ‖x‖} ≠ 0 := by
    have hpos : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N' + 1) \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N') ≠ 0 := by
      have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N' + 1) \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N') :=
        Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N' + 1) \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N').Nonempty := by
        let x : EuclideanSpace ℝ (Fin d) :=
          (N' + 1 / 2) • EuclideanSpace.single ⟨0, hd⟩ 1
        refine ⟨x, ?_, ?_⟩
        · have hxnorm : ‖x‖ = N' + 1 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity),
              PiLp.norm_single, norm_one, mul_one]
          simp [Metric.mem_ball, dist_zero_right, hxnorm]
          norm_num
        · have hxnorm : ‖x‖ = N' + 1 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity),
              PiLp.norm_single, norm_one, mul_one]
          simp [Metric.mem_closedBall, dist_zero_right, hxnorm]
      intro hz
      exact hopen.measure_ne_zero volume hne <|
        measure_mono_null (Set.sdiff_subset_sdiff Metric.ball_subset_closedBall Subset.rfl) hz
    intro hz
    apply hpos
    refine measure_mono_null (fun x hx ↦ ?_) hz
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.2.le
  intro hzero
  have hsub : {x : EuclideanSpace ℝ (Fin d) | N' ≤ ‖x‖} ⊆
      {x | ¬ (N ≤ ‖x‖ → |V x| ≤ δ / 2)} ∪ (V ⁻¹' Metric.ball 0 δ) := by
    intro x hx
    by_cases hbad : N ≤ ‖x‖ → |V x| ≤ δ / 2
    · right
      have hxN : N ≤ ‖x‖ := (le_max_left N 1).trans hx
      have hVlt : |V x| < δ := (hbad hxN).trans_lt (half_lt_self hδ)
      simpa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hVlt
    · left; exact hbad
  apply hmeas_set
  refine measure_mono_null hsub (measure_union_null ?_ hzero)
  exact ae_iff.mp hN

/-- When `0 < d`, `V ∈ L^∞`, and `VanishesAtInfty V`, we have `vMin V ≤ 0 ≤ vMax V`. -/
theorem vMin_le_zero_le_vMax (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    vMin V ≤ 0 ∧ 0 ≤ vMax V := by
  have h0 := zero_mem_essRange_of_vanishesAtInfty hd hV0
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  have hsub : essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊆
      Set.Icc (vMin V) (vMax V) :=
    essRange_subset_of_ae isClosed_Icc (hlo.and hhi)
  exact hsub h0

end PotentialDefs

section Operators

variable {d : ℕ}

/-- Real-to-complex promotion of `TauCeti.convolutionLp` for a real kernel `k : ℝᵈ → ℝ`. -/
private def realKernelConvCLM (k : EuclideanSpace ℝ (Fin d) → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    TauCeti.convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k volume
  { toLinearMap :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun c f ↦ by
          by_cases hk : Integrable k (volume : Measure (EuclideanSpace ℝ (Fin d)))
          · simp only [T, TauCeti.convolutionLp_apply (p := 2) ENNReal.ofNat_ne_top hk,
              RingHom.id_apply]
            have htr (y : EuclideanSpace ℝ (Fin d)) :
                volume.translateLp 2 (-y) (c • f) = c • volume.translateLp 2 (-y) f := by
              apply Lp.ext
              filter_upwards [Measure.coeFn_translateLp (mu := volume) (-y) (c • f),
                (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp
                  (Lp.coeFn_smul c f),
                Lp.coeFn_smul c (volume.translateLp 2 (-y) f),
                Measure.coeFn_translateLp (mu := volume) (-y) f] with x h1 h2 h3 h4
              simp only [Function.comp_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4]
            have heq : (fun y ↦ k y • volume.translateLp 2 (-y) (c • f)) =
                fun y ↦ c • (k y • volume.translateLp 2 (-y) f) := by
              funext y
              rw [htr y, smul_comm]
            rw [heq, integral_smul]
          · simp [T, TauCeti.convolutionLp_of_not_integrable (p := 2) ENNReal.ofNat_ne_top hk] }
    cont := T.continuous }

/-- The convolution operator `u ↦ a * u` on `L²(ℝᵈ; ℂ)` for `a : ℝᵈ → ℂ`
(zero by convention if `a` is not integrable). -/
def convolutionOp (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    realKernelConvCLM (fun x ↦ (a x).re) +
      Complex.I • realKernelConvCLM (fun x ↦ (a x).im)
  else 0

theorem convolutionOp_of_not_integrable {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : ¬ Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    convolutionOp a = 0 := by
  classical
  simp [convolutionOp, ha]

private theorem convolutionOp_of_integrable {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    convolutionOp a =
      realKernelConvCLM (fun x ↦ (a x).re) +
        Complex.I • realKernelConvCLM (fun x ↦ (a x).im) := by
  classical
  simp [convolutionOp, ha]

/-- `convolutionOp a` is represented almost everywhere by `a ⋆ u` for `a ∈ L¹` and `u ∈ L²`. -/
theorem convolutionOp_ae_eq_convolution {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemLp u 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (convolutionOp a (hu.toLp u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      a ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u := by
  have ha_re : Integrable (fun x ↦ (a x).re) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ha.re
  have ha_im : Integrable (fun x ↦ (a x).im) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ha.im
  have hre := TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top ha_re hu
  have him := TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top ha_im hu
  let T1 := realKernelConvCLM (fun x ↦ (a x).re) (hu.toLp u)
  let T2 := realKernelConvCLM (fun x ↦ (a x).im) (hu.toLp u)
  have h1 : (T1 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (fun x ↦ (a x).re) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := hre
  have h2 : (T2 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (fun x ↦ (a x).im) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := him
  have hconv_ae : (convolutionOp a (hu.toLp u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ (T1 : EuclideanSpace ℝ (Fin d) → ℂ) x +
        Complex.I * (T2 : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    rw [convolutionOp_of_integrable ha, add_apply, smul_apply]
    filter_upwards [Lp.coeFn_add T1 (Complex.I • T2),
      Lp.coeFn_smul Complex.I T2] with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hint_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y ↦ (a y).re • u (x - y)) volume ∧
        Integrable (fun y ↦ (a y).im • u (x - y)) volume := by
    let s := spanningSets (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hslice : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (s n)),
        Integrable (fun y ↦ (a y).re • u (x - y)) volume ∧
          Integrable (fun y ↦ (a y).im • u (x - y)) volume := fun n ↦ by
      have hsn : volume (s n) < ∞ := measure_spanningSets_lt_top _ n
      have hi_re := (TauCeti.integrable_convolution_integrand_restrict ha_re hu hsn).prod_right_ae
      have hi_im := (TauCeti.integrable_convolution_integrand_restrict ha_im hu hsn).prod_right_ae
      exact hi_re.and hi_im
    rw [ae_iff]
    let bad : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ¬ (Integrable (fun y ↦ (a y).re • u (x - y)) volume ∧
        Integrable (fun y ↦ (a y).im • u (x - y)) volume)}
    have hunion : bad = ⋃ n : ℕ, bad ∩ s n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    change volume bad = 0
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    have hnull : (volume.restrict (s n)) bad = 0 := ae_iff.mp (hslice n)
    rwa [Measure.restrict_apply' (measurableSet_spanningSets volume n)] at hnull
  filter_upwards [hconv_ae, h1, h2, hint_ae] with x hx h1x h2x ⟨hire, hiim⟩
  rw [hx, h1x, h2x]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.mul_apply']
  rw [← integral_const_mul, ← integral_add hire (hiim.const_mul Complex.I)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Complex.real_smul, Complex.real_smul]
  calc ((a y).re : ℂ) * u (x - y) + Complex.I * (((a y).im : ℂ) * u (x - y))
      = (((a y).re : ℂ) + ((a y).im : ℂ) * Complex.I) * u (x - y) := by ring
    _ = a y * u (x - y) := by rw [Complex.re_add_im]

/-- The `L^∞` Fourier multiplier symbol `η ↦ kernelFourier a ((2 * π) • η)` of `convolutionOp a`
(zero when `a` is not integrable). -/
def kernelSymbol (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    (memLp_top_of_bound
      ((continuous_kernelFourier ha).comp
        (continuous_const_smul (2 * Real.pi))).aestronglyMeasurable
      (∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖)
      (ae_of_all _ fun η ↦ norm_kernelFourier_le a ((2 * Real.pi) • η))).toLp
  else 0

theorem kernelSymbol_of_not_integrable {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : ¬ Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    kernelSymbol a = 0 := by
  classical
  simp [kernelSymbol, ha]

theorem kernelSymbol_ae {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun η ↦ kernelFourier a ((2 * Real.pi) • η) := by
  classical
  simp only [kernelSymbol, ha, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

theorem norm_kernelSymbol_le (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    ‖kernelSymbol a‖ ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
  by_cases ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · refine Lp.norm_top_le_of_ae_bound (integral_nonneg fun _ ↦ norm_nonneg _) ?_
    filter_upwards [kernelSymbol_ae ha] with η hη
    simpa [hη] using norm_kernelFourier_le a ((2 * Real.pi) • η)
  · rw [kernelSymbol_of_not_integrable ha, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

private theorem integrable_kernelFourier_phase {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * (a z : ℂ)) volume := by
  refine ha.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
          continuous_const)
    exact hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_exp, mul_comm (-(⟪z, ξ⟫_ℝ : ℂ)) Complex.I,
      show (Complex.I * (-(⟪z, ξ⟫_ℝ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul,
      Complex.norm_real]

/-- On the Fourier side, `convolutionOp a` acts as multiplication by `kernelSymbol a`. -/
theorem fourier_convolutionOp (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    𝓕 (convolutionOp a u) = (kernelSymbol a • 𝓕 u :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  by_cases ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · rw [convolutionOp_of_integrable ha, add_apply, smul_apply,
      FourierAdd.fourier_add, FourierSMul.fourier_smul]
    apply Lp.ext
    have ha_re : Integrable (fun x ↦ (a x).re) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ha.re
    have ha_im : Integrable (fun x ↦ (a x).im) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ha.im
    have hF_re := Lp.fourier_convolutionLp_complex ha_re u
    have hF_im := Lp.fourier_convolutionLp_complex ha_im u
    let T1 := 𝓕 (realKernelConvCLM (fun x ↦ (a x).re) u)
    let T2 := 𝓕 (realKernelConvCLM (fun x ↦ (a x).im) u)
    have h1 : (T1 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun η ↦ 𝓕 (fun x ↦ ((a x).re : ℂ)) η *
          ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η := hF_re
    have h2 : (T2 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun η ↦ 𝓕 (fun x ↦ ((a x).im : ℂ)) η *
          ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η := hF_im
    filter_upwards [Lp.coeFn_add T1 (Complex.I • T2), Lp.coeFn_smul Complex.I T2, h1, h2,
      Lp.coeFn_lpSMul (r := 2) (kernelSymbol a) (𝓕 u), kernelSymbol_ae ha] with η hadd hsmul h1η
      h2η hlp hsym
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1η, h2η, hlp, Pi.smul_apply',
      smul_eq_mul, hsym]
    have hsum : 𝓕 (fun x ↦ ((a x).re : ℂ)) η +
        Complex.I * 𝓕 (fun x ↦ ((a x).im : ℂ)) η = kernelFourier a ((2 * Real.pi) • η) := by
      rw [fourierIntegral_eq_kernelFourier, fourierIntegral_eq_kernelFourier, kernelFourier_def,
        kernelFourier_def, kernelFourier_def]
      have hire := integrable_kernelFourier_phase ha_re ((2 * Real.pi) • η)
      have hiim := integrable_kernelFourier_phase ha_im ((2 * Real.pi) • η)
      rw [← integral_const_mul, ← integral_add hire (hiim.const_mul Complex.I)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hre_im : ((a z).re : ℂ) + Complex.I * ((a z).im : ℂ) = a z := by
        rw [mul_comm Complex.I, Complex.re_add_im]
      dsimp only
      conv_rhs => rw [← hre_im]
      ring
    rw [← mul_assoc, mul_comm Complex.I, ← add_mul]
    rw [mul_comm _ Complex.I, hsum]
  · rw [convolutionOp_of_not_integrable ha, kernelSymbol_of_not_integrable ha]
    have h0 : 𝓕 (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
      (Lp.fourierTransformₗᵢ (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)).map_zero
    rw [zero_apply, h0]
    apply Lp.ext
    refine (Lp.coeFn_zero ℂ 2 volume).trans ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (0 : Lp ℂ ∞ volume) (𝓕 u),
      Lp.coeFn_zero ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))] with η h1 h2
    rw [h1, Pi.smul_apply', h2, Pi.zero_apply, zero_smul]

/-- `convolutionOp a` coincides with the `L²` Fourier multiplier `Lp.fourierMultiplierCLM`
with symbol `kernelSymbol a`. -/
theorem convolutionOp_eq_fourierMultiplierCLM (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    convolutionOp a = Lp.fourierMultiplierCLM ℂ (kernelSymbol a) :=
  Lp.eq_fourierMultiplierCLM_iff.mpr (fourier_convolutionOp a)

/-- Operator norm bound `‖convolutionOp a‖ ≤ ∫ z, ‖a z‖`. -/
theorem norm_convolutionOp_le (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    ‖convolutionOp a‖ ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
  rw [convolutionOp_eq_fourierMultiplierCLM]
  exact (Lp.norm_fourierMultiplierCLM_le (kernelSymbol a)).trans (norm_kernelSymbol_le a)

/-- Under Hermitian symmetry `a(-x) = conj(a(x))`, `convolutionOp a` is self-adjoint on
`L²(ℝᵈ; ℂ)`. -/
theorem isSelfAdjoint_convolutionOp {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) :
    IsSelfAdjoint (convolutionOp a) := by
  rw [convolutionOp_eq_fourierMultiplierCLM, isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint (Lp.fourierMultiplierCLM ℂ (kernelSymbol a)) =
    Lp.fourierMultiplierCLM ℂ (kernelSymbol a)
  rw [Lp.adjoint_fourierMultiplierCLM]
  congr 1
  by_cases ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · apply Lp.ext
    filter_upwards [Lp.coeFn_star (kernelSymbol a), kernelSymbol_ae ha] with η hstar hη
    rw [hstar, Pi.star_apply, hη, kernelFourier_eq_ofReal_re hsym]
    simp [Complex.conj_ofReal]
  · simp [kernelSymbol_of_not_integrable ha]

/-- The bounded `L^∞` symbol `(V x : ℂ)` associated with `V : ℝᵈ → ℝ`. -/
def potentialSymbol (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if hV : MemLp (fun x ↦ (V x : ℂ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    hV.toLp (fun x ↦ (V x : ℂ))
  else 0

theorem potentialSymbol_of_not_memLp {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ¬ MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    potentialSymbol V = 0 := by
  classical
  have hVc : ¬ MemLp (fun x ↦ (V x : ℂ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun h ↦ hV (memLp_ofReal_top_iff.mp h)
  simp [potentialSymbol, hVc]

theorem potentialSymbol_ae {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) := by
  classical
  have hVc := memLp_ofReal_top_iff.mpr hV
  simp only [potentialSymbol, hVc, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- The multiplication operator `u ↦ V u` on `L²(ℝᵈ; ℂ)`. -/
def potentialOp (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.multiplicationOperator (potentialSymbol V)

theorem potentialOp_ae {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (potentialOp V u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ (V x : ℂ) * (u : EuclideanSpace ℝ (Fin d) → ℂ) x := by
  rw [potentialOp]
  filter_upwards [Lp.multiplicationOperator_ae (potentialSymbol V) u,
    potentialSymbol_ae hV] with x hx hsym
  rw [hx, hsym, smul_eq_mul]

/-- The potential multiplication operator `potentialOp V` is always self-adjoint. -/
theorem isSelfAdjoint_potentialOp (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSelfAdjoint (potentialOp V) := by
  rw [potentialOp, isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint (Lp.multiplicationOperator (E := ℂ) (potentialSymbol V)) =
    Lp.multiplicationOperator (E := ℂ) (potentialSymbol V)
  rw [Lp.adjoint_multiplicationOperator]
  congr 1
  by_cases hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · apply Lp.ext
    filter_upwards [Lp.coeFn_star (potentialSymbol V), potentialSymbol_ae hV] with x hstar hx
    rw [hstar, Pi.star_apply, hx]
    simp [Complex.conj_ofReal]
  · simp [potentialSymbol_of_not_memLp hV]

/-- Exact operator norm `‖potentialOp V‖ = ‖potentialSymbol V‖`. -/
theorem norm_potentialOp_eq (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    ‖potentialOp V‖ = ‖potentialSymbol V‖ :=
  Lp.norm_multiplicationOperator (potentialSymbol V)

/-- The non-local convolution operator with potential (`\eqref{L}`):
`nonlocalOp a V = convolutionOp a + potentialOp V`. -/
def nonlocalOp (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  convolutionOp a + potentialOp V

theorem nonlocalOp_def (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalOp a V = convolutionOp a + potentialOp V := by rfl

theorem nonlocalOp_apply (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonlocalOp a V u = convolutionOp a u + potentialOp V u := by rfl

/-- When `a(-x) = conj(a(x))`, `nonlocalOp a V` is a bounded self-adjoint operator on
`L²(ℝᵈ; ℂ)`. -/
theorem isSelfAdjoint_nonlocalOp {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSelfAdjoint (nonlocalOp a V) :=
  (isSelfAdjoint_convolutionOp hsym).add (isSelfAdjoint_potentialOp V)

end Operators

section QuadraticForm

variable {d : ℕ}

/-- Fourier-side inner product identity for `convolutionOp a`. -/
theorem inner_convolutionOp_right (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪g, convolutionOp a f⟫_ℂ =
      ∫ η : EuclideanSpace ℝ (Fin d), (kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) η *
        ⟪((𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η,
          ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η⟫_ℂ := by
  rw [convolutionOp_eq_fourierMultiplierCLM]
  exact Lp.inner_fourierMultiplierCLM_apply (kernelSymbol a) f g

/-- Real quadratic form of `convolutionOp a` on the Fourier side. -/
theorem re_inner_convolutionOp_self {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⟪convolutionOp a u, u⟫_ℂ).re =
      ∫ η : EuclideanSpace ℝ (Fin d), kernelFourierRe a ((2 * Real.pi) • η) *
        ‖((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 := by
  have hsymm : ⟪convolutionOp a u, u⟫_ℂ = ⟪u, convolutionOp a u⟫_ℂ :=
    (isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_convolutionOp hsym)) u u
  rw [hsymm, inner_convolutionOp_right]
  have hint : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      (kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) η *
        ⟪((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η,
          ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) η⟫_ℂ) volume := by
    have hmem : MemLp (fun η ↦ ((kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) η) •
        (((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η)) 2 volume := by
      have hfeq : ((𝓕 (Lp.fourierMultiplierCLM ℂ (kernelSymbol a) u) : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun η ↦ (kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) η •
            ((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η := by
        rw [Lp.fourier_fourierMultiplierCLM (kernelSymbol a) u]
        exact Lp.coeFn_lpSMul (r := 2) (kernelSymbol a) (𝓕 u)
      exact (Lp.memLp (𝓕 (Lp.fourierMultiplierCLM ℂ (kernelSymbol a) u))).ae_eq hfeq
    have himg : Integrable (fun η ↦
        ⟪((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η,
          ((kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) η •
            (((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η))⟫_ℂ) volume :=
      (Lp.memLp (𝓕 u)).integrable_inner hmem
    refine himg.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [inner_smul_right]
  change Complex.reCLM (∫ η, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [kernelSymbol_ae ha] with η hη
  rw [Complex.reCLM_apply, hη, kernelFourier_eq_ofReal_re hsym, inner_self_eq_norm_sq_to_K]
  rw [Complex.re_ofReal_mul]; congr 1; norm_cast

/-- Spectral bounds on the quadratic form of `convolutionOp a`:
`aMin a * ‖u‖^2 ≤ Re ⟪convolutionOp a u, u⟫ ≤ aMax a * ‖u‖^2`. -/
theorem quadForm_convolutionOp_bounds {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    aMin a * ‖u‖ ^ 2 ≤ (⟪convolutionOp a u, u⟫_ℂ).re ∧
      (⟪convolutionOp a u, u⟫_ℂ).re ≤ aMax a * ‖u‖ ^ 2 := by
  rw [re_inner_convolutionOp_self ha hsym]
  have hnorm_sq : ∫ η : EuclideanSpace ℝ (Fin d),
      ‖((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq (𝓕 u), MeasureTheory.Lp.norm_fourier_eq u]
  have hint_sq : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2) volume := by
    have hmem := Lp.memLp (𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hbound_prod : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      kernelFourierRe a ((2 * Real.pi) • η) *
        ‖((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2) volume := by
    refine hint_sq.bdd_mul (c := ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖) ?_
      (ae_of_all _ fun η ↦ ?_)
    · exact ((continuous_kernelFourierRe ha).comp
        (continuous_const_smul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, kernelFourierRe_def]
      exact le_trans (Complex.abs_re_le_norm _) (norm_kernelFourier_le a _)
  constructor
  · calc aMin a * ‖u‖ ^ 2
        = ∫ η, aMin a * ‖((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 := by
          rw [integral_const_mul, hnorm_sq]
      _ ≤ ∫ η, kernelFourierRe a ((2 * Real.pi) • η) *
            ‖((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 := by
          refine integral_mono (hint_sq.const_mul _) hbound_prod fun η ↦ ?_
          exact mul_le_mul_of_nonneg_right (aMin_le_kernelFourierRe a _) (sq_nonneg _)
  · calc ∫ η, kernelFourierRe a ((2 * Real.pi) • η) *
            ‖((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2
        ≤ ∫ η, aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 := by
          refine integral_mono hbound_prod (hint_sq.const_mul _) fun η ↦ ?_
          exact mul_le_mul_of_nonneg_right (kernelFourierRe_le_aMax a _) (sq_nonneg _)
      _ = aMax a * ‖u‖ ^ 2 := by rw [integral_const_mul, hnorm_sq]

/-- Real quadratic form of `potentialOp V`. -/
theorem re_inner_potentialOp_self {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⟪potentialOp V u, u⟫_ℂ).re =
      ∫ x : EuclideanSpace ℝ (Fin d), V x *
        ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  have hsymm : ⟪potentialOp V u, u⟫_ℂ = ⟪u, potentialOp V u⟫_ℂ :=
    (isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_potentialOp V)) u u
  rw [hsymm, L2.inner_def]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪(u : EuclideanSpace ℝ (Fin d) → ℂ) x,
        (potentialOp V u : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) volume :=
    (Lp.memLp u).integrable_inner (Lp.memLp (potentialOp V u))
  change Complex.reCLM (∫ x, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [potentialOp_ae hV u] with x hx
  rw [Complex.reCLM_apply, hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rw [Complex.re_ofReal_mul]; congr 1; norm_cast

/-- Spectral bounds on the quadratic form of `potentialOp V`:
`vMin V * ‖u‖^2 ≤ Re ⟪potentialOp V u, u⟫ ≤ vMax V * ‖u‖^2`. -/
theorem quadForm_potentialOp_bounds {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    vMin V * ‖u‖ ^ 2 ≤ (⟪potentialOp V u, u⟫_ℂ).re ∧
      (⟪potentialOp V u, u⟫_ℂ).re ≤ vMax V * ‖u‖ ^ 2 := by
  rw [re_inner_potentialOp_self hV]
  have hnorm_sq : ∫ x : EuclideanSpace ℝ (Fin d),
      ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 = ‖u‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq u
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
    simpa using (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := memLp_top_ae_bound hV
  have hbound_prod : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      V x * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume :=
    hint_sq.bdd_mul hV.aestronglyMeasurable hM
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  constructor
  · calc vMin V * ‖u‖ ^ 2
        = ∫ x, vMin V * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
          rw [integral_const_mul, hnorm_sq]
      _ ≤ ∫ x, V x * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
          refine integral_mono_ae (hint_sq.const_mul _) hbound_prod ?_
          filter_upwards [hlo] with x hx
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  · calc ∫ x, V x * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2
        ≤ ∫ x, vMax V * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
          refine integral_mono_ae hbound_prod (hint_sq.const_mul _) ?_
          filter_upwards [hhi] with x hx
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = vMax V * ‖u‖ ^ 2 := by rw [integral_const_mul, hnorm_sq]

/-- Quadratic form bounds for `nonlocalOp a V`:
`(aMin a + vMin V) * ‖u‖^2 ≤ Re ⟪nonlocalOp a V u, u⟫ ≤ (aMax a + vMax V) * ‖u‖^2`. -/
theorem quadForm_nonlocalOp_bounds {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (aMin a + vMin V) * ‖u‖ ^ 2 ≤ (⟪nonlocalOp a V u, u⟫_ℂ).re ∧
      (⟪nonlocalOp a V u, u⟫_ℂ).re ≤ (aMax a + vMax V) * ‖u‖ ^ 2 := by
  have h1 := quadForm_convolutionOp_bounds ha hsym u
  have h2 := quadForm_potentialOp_bounds hV u
  have hsplit : (⟪nonlocalOp a V u, u⟫_ℂ).re =
      (⟪convolutionOp a u, u⟫_ℂ).re + (⟪potentialOp V u, u⟫_ℂ).re := by
    rw [nonlocalOp_apply, inner_add_left, Complex.add_re]
  rw [hsplit]
  constructor <;> linarith

end QuadraticForm

section AnnuliAndCharacteristics

variable {d : ℕ}

/-- The spherical annulus `G_r := {x ∈ ℝᵈ | r ≤ ‖x‖ ≤ 2r}`. -/
def annulus (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r}

theorem annulus_def (d : ℕ) (r : ℝ) :
    annulus d r = {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r} := by rfl

@[simp]
theorem mem_annulus_iff (d : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ annulus d r ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r := Iff.rfl

theorem annulus_eq_closedBall_sdiff_ball {r : ℝ} :
    annulus d r = Metric.closedBall 0 (2 * r) \ Metric.ball 0 r := by
  ext x
  simp [annulus, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, and_comm]

theorem measurableSet_annulus (d : ℕ) (r : ℝ) : MeasurableSet (annulus d r) := by
  rw [annulus_eq_closedBall_sdiff_ball]
  exact measurableSet_closedBall.diff measurableSet_ball

theorem isCompact_annulus (d : ℕ) (r : ℝ) : IsCompact (annulus d r) := by
  rw [annulus_eq_closedBall_sdiff_ball]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r)).diff Metric.isOpen_ball

theorem volume_annulus_lt_top (d : ℕ) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (annulus d r) < ⊤ :=
  (isCompact_annulus d r).measure_lt_top

theorem volume_annulus_eq (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (annulus d r) =
      ENNReal.ofReal r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))) (annulus d 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [annulus_eq_closedBall_sdiff_ball, annulus_eq_closedBall_sdiff_ball]
  have hsub_r : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Metric.closedBall 0 (2 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hsub_1 : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ Metric.closedBall 0 (2 * 1) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  rw [measure_sdiff hsub_r measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    measure_sdiff hsub_1 measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball,
    EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
    ENNReal.ofReal_one, one_pow, one_mul, mul_one]
  set C := ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hC : C ≠ ⊤ := by finiteness
  have hlhs : ENNReal.ofReal 2 ^ d * ENNReal.ofReal r ^ d * C - ENNReal.ofReal r ^ d * C =
      (ENNReal.ofReal 2 ^ d * ENNReal.ofReal r ^ d - ENNReal.ofReal r ^ d) * C :=
    (ENNReal.sub_mul (fun _ _ ↦ hC)).symm
  have hrhs : ENNReal.ofReal 2 ^ d * C - C = (ENNReal.ofReal 2 ^ d - 1) * C := by
    calc ENNReal.ofReal 2 ^ d * C - C
        = ENNReal.ofReal 2 ^ d * C - 1 * C := by rw [one_mul]
      _ = (ENNReal.ofReal 2 ^ d - 1) * C := (ENNReal.sub_mul (fun _ _ ↦ hC)).symm
  rw [hlhs, hrhs]
  have hmul : (ENNReal.ofReal 2 ^ d * ENNReal.ofReal r ^ d - ENNReal.ofReal r ^ d) =
      ENNReal.ofReal r ^ d * (ENNReal.ofReal 2 ^ d - 1) := by
    rw [mul_comm (ENNReal.ofReal 2 ^ d), ENNReal.mul_sub (fun _ _ ↦ by finiteness), mul_one]
  rw [hmul, mul_assoc]

theorem volume_real_annulus_eq (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d r) =
      r ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d 1) := by
  rw [Measure.real, Measure.real, volume_annulus_eq hd hr, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

theorem volume_real_annulus_pos (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d r) := by
  rw [volume_real_annulus_eq hd hr.le]
  refine mul_pos (pow_pos hr d) ?_
  rw [Measure.real, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr ?_, volume_annulus_lt_top d 1⟩
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    let x : EuclideanSpace ℝ (Fin d) := (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
    have hxnorm : ‖x‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
    refine ⟨x, ?_, ?_⟩
    · simp [Metric.mem_ball, dist_zero_right, hxnorm]; norm_num
    · simp [Metric.mem_closedBall, dist_zero_right, hxnorm]; norm_num
  intro hz
  refine hopen.measure_ne_zero volume hne <| measure_mono_null (fun y hy ↦ ?_) hz
  simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    not_le] at hy
  exact ⟨hy.2.le, by linarith⟩

/-- Spherical-annular average `\langle f \rangle(r) = |G_r|⁻¹ ∫_{G_r} f(x) dx`. -/
def annulusAvg (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d r))⁻¹ *
    ∫ x in annulus d r, f x

theorem annulusAvg_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    annulusAvg f r = ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (annulus d r))⁻¹ *
      ∫ x in annulus d r, f x := by rfl

theorem annulusAvg_const (hd : 0 < d) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    annulusAvg (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) r = c := by
  rw [annulusAvg_def, setIntegral_const, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (volume_real_annulus_pos hd hr).ne', one_mul]

/-- Heavy-tail characteristic `\ell_{\hat a}(r) = ∫ (a_max - Re â(r ξ)) exp(-‖ξ‖²) dξ`
(`\eqref{char_a_ht}`). -/
def heavyTailChar (a : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d),
    (aMax a - kernelFourierRe a (r • ξ)) * Real.exp (-‖ξ‖ ^ 2)

theorem heavyTailChar_def (a : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) :
    heavyTailChar a r = ∫ ξ : EuclideanSpace ℝ (Fin d),
      (aMax a - kernelFourierRe a (r • ξ)) * Real.exp (-‖ξ‖ ^ 2) := by rfl

theorem integrable_heavyTailChar {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))) (r : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (aMax a - kernelFourierRe a (r • ξ)) * Real.exp (-‖ξ‖ ^ 2)) volume := by
  have hexp : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ 2)) volume := by
    have hdom := (TauCeti.integrable_exp_neg_mul_norm
      (volume : Measure (EuclideanSpace ℝ (Fin d))) zero_lt_one).const_mul (Real.exp 1)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (‖ξ‖ - 1 / 2) ^ 2 + 3 / 4 := by positivity
    linarith
  have hamax : |aMax a| ≤ ∫ z, ‖a z‖ := by
    have ha1 := kernelFourierRe_le_aMax a 0
    have ha0 : kernelFourierRe a 0 ≥ -(∫ z, ‖a z‖) := by
      rw [kernelFourierRe_def]
      linarith [(abs_le.mp (Complex.abs_re_le_norm (kernelFourier a 0))).1,
        norm_kernelFourier_le a 0]
    have ha2 : aMax a ≤ ∫ z, ‖a z‖ := csSup_le (Set.range_nonempty _) fun _ ⟨η, hη⟩ ↦
      hη ▸ (by
        rw [kernelFourierRe_def]
        exact (abs_le.mp (Complex.abs_re_le_norm (kernelFourier a η))).2.trans
          (norm_kernelFourier_le a η))
    exact abs_le.mpr ⟨by linarith, ha2⟩
  refine hexp.bdd_mul (c := 2 * ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖) ?_
    (ae_of_all _ fun ξ ↦ ?_)
  · exact (continuous_const.sub
      ((continuous_kernelFourierRe ha).comp (continuous_const_smul r))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, kernelFourierRe_def]
    have hbd := Complex.abs_re_le_norm (kernelFourier a (r • ξ))
    have hnorm := norm_kernelFourier_le a (r • ξ)
    exact (abs_sub _ _).trans (by linarith [hbd.trans hnorm])

theorem heavyTailChar_nonneg (a : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) :
    0 ≤ heavyTailChar a r := by
  rw [heavyTailChar_def]
  exact integral_nonneg fun ξ ↦
    mul_nonneg (sub_nonneg.mpr (kernelFourierRe_le_aMax a _)) (Real.exp_pos _).le

end AnnuliAndCharacteristics

end Papers.arxiv_2311_08906

