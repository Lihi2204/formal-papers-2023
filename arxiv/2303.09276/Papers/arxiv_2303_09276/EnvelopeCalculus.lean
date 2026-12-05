module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2303_09276.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Envelope Calculus and Product-Gradient Harmonic Separation

Formalizes Sections 2.4 and 4.2 of Yan Li's
*On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface gravity
waves* (`arXiv:2303.09276v1`), including:
- 2D physicist Fourier inversion and conjugate symmetry (`eqs:fft_def`, L716–717),
- envelope transform reconstruction (`eq:zt_psi_AB`, L414–431) and disproof of the literal L402
  wavenumber shift omission, and
- product-gradient harmonic separation (`sub:3methods`, `eq:chixi_fft`–`eq:chixi_new`) together with
  the L829 typo analysis.

See `Papers/arxiv_2303_09276/CEEEs.lean` for Section 4.1 (`sub:newVar`).

## Axiom usage
All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory Complex
open scoped Real InnerProductSpace FourierTransform

public section

/-! ## Section 1: 2D Fourier Inversion and Conjugate Symmetry -/

/-- The physicist 2D Fourier transform expressed in terms of Mathlib's `Real.fourierIntegral`. -/
theorem physFourier_eq_fourierIntegral (f : Vec2 → ℂ) (k : Vec2) :
    physFourier f k = ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [physFourier_apply, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, inner_smul_right, real_inner_comm x k]
  have hpi : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have harg : (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, k⟫_ℝ)) = -⟪x, k⟫_ℝ := by
    calc
      -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, k⟫_ℝ)
          = -((2 * Real.pi * (2 * Real.pi)⁻¹) * ⟪x, k⟫_ℝ) := by ring
      _ = -⟪x, k⟫_ℝ := by rw [hpi, one_mul]
  rw [harg]
  congr 2
  push_cast
  ring

/-- The physicist 2D inverse Fourier transform expressed via Mathlib's `Real.fourierInv`. -/
theorem physFourierInv_eq_fourierInv (g : Vec2 → ℂ) (x : Vec2) :
    physFourierInv g x =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * 𝓕⁻ (fun u : Vec2 ↦ g ((2 * Real.pi) • u)) x := by
  rw [physFourierInv_apply]
  have hsub := Measure.integral_comp_smul (μ := (volume : Measure Vec2))
    (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin] at hsub
  have hpos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hpow : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
  have habs : |((2 * Real.pi) ^ 2)⁻¹| = (4 * Real.pi ^ 2)⁻¹ := by
    rw [hpow, abs_of_pos (inv_pos.mpr hpos)]
  rw [habs, real_smul] at hsub
  have hnorm :
      (∫ u : Vec2, Complex.exp (Complex.I * (⟪(2 * Real.pi) • u, x⟫_ℝ : ℂ)) *
          g ((2 * Real.pi) • u)) =
        𝓕⁻ (fun u : Vec2 ↦ g ((2 * Real.pi) • u)) x := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    congr 2
    push_cast
    ring
  rw [hnorm] at hsub
  have hmul := congrArg (fun z : ℂ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * z) hsub
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_mul] at hmul
  exact hmul.symm

/-- Continuity of `physFourier f` for any integrable `f : Vec2 → ℂ`. -/
theorem physFourier_continuous {f : Vec2 → ℂ} (hf : Integrable f) :
    Continuous (physFourier f) := by
  have hF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hfun : physFourier f =
      fun k ↦ ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k) :=
    funext (physFourier_eq_fourierIntegral f)
  rw [hfun]
  exact continuous_const.mul (hF.comp (continuous_const_smul _))

/-- 2D physicist Fourier inversion `physFourierInv (physFourier f) x = f x` (`eqs:fft_def`). -/
theorem physFourierInv_physFourier {f : Vec2 → ℂ} (hc : Continuous f)
    (hf : Integrable f) (h'f : Integrable (physFourier f)) (x : Vec2) :
    physFourierInv (physFourier f) x = f x := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h4pi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hscale :
      (fun u : Vec2 ↦ physFourier f ((2 * Real.pi) • u)) =
        fun u ↦ ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 f u := by
    ext u
    rw [physFourier_eq_fourierIntegral, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hFint : Integrable (𝓕 f) := by
    have h1 : Integrable (fun u : Vec2 ↦ physFourier f ((2 * Real.pi) • u)) :=
      h'f.comp_smul h2pi
    rw [hscale] at h1
    have h2 := h1.const_mul ((4 * Real.pi ^ 2 : ℝ) : ℂ)
    have hmul :
        (fun u : Vec2 ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 f u)) =
          𝓕 f := by
      ext u
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ h4pi,
        Complex.ofReal_one, one_mul]
    rwa [hmul] at h2
  rw [physFourierInv_eq_fourierInv, hscale]
  have hpull :
      𝓕⁻ (fun u : Vec2 ↦ ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 f u) x =
        ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕⁻ (𝓕 f) x := by
    simp only [Real.fourierInv_eq']
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    ring
  rw [hpull, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ h4pi,
    Complex.ofReal_one, one_mul]
  exact congrFun (hc.fourierInv_fourier_eq hf hFint) x

/-- Pointwise 2D physicist Fourier inversion `physFourier (physFourierInv g) k = g k` at any
continuity point `k` of `g`. -/
theorem physFourier_physFourierInv_at {g : Vec2 → ℂ} (hg : Integrable g)
    (h'g : Integrable (physFourierInv g)) {k : Vec2} (hck : ContinuousAt g k) :
    physFourier (physFourierInv g) k = g k := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h4pi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  let h : Vec2 → ℂ := fun u ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * g ((2 * Real.pi) • u)
  have hh_int : Integrable h := (hg.comp_smul h2pi).const_mul _
  have hinv : physFourierInv g = 𝓕⁻ h := by
    ext x
    rw [physFourierInv_eq_fourierInv]
    simp only [Real.fourierInv_eq']
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [h]
    rw [smul_eq_mul]
    ring
  have hF_inv_int : Integrable (𝓕⁻ h) := hinv ▸ h'g
  have hF_eq : 𝓕 h = fun u ↦ 𝓕⁻ h (-u) := by
    ext u
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have hF_int : Integrable (𝓕 h) := by
    rw [hF_eq]
    simpa [neg_one_smul] using hF_inv_int.comp_smul (R := (-1 : ℝ)) (by norm_num)
  have hcont : ContinuousAt h ((2 * Real.pi)⁻¹ • k) := by
    have hcomp : ContinuousAt (fun u : Vec2 ↦ g ((2 * Real.pi) • u)) ((2 * Real.pi)⁻¹ • k) := by
      refine ContinuousAt.comp ?_ (continuous_const_smul _).continuousAt
      rwa [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    exact continuousAt_const.mul hcomp
  have hinv2 := hh_int.fourier_fourierInv_eq hF_int hcont
  rw [physFourier_eq_fourierIntegral, hinv, hinv2]
  simp only [h]
  rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul, ← mul_assoc, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, inv_mul_cancel₀ h4pi, Complex.ofReal_one, one_mul]

/-- 2D physicist Fourier inversion `physFourier (physFourierInv g) k = g k` (`eqs:fft_def`). -/
theorem physFourier_physFourierInv {g : Vec2 → ℂ} (hc : Continuous g)
    (hg : Integrable g) (h'g : Integrable (physFourierInv g)) (k : Vec2) :
    physFourier (physFourierInv g) k = g k :=
  physFourier_physFourierInv_at hg h'g hc.continuousAt

/-- Conjugate symmetry of the 2D Fourier transform of a real-valued function (`L716–717`). -/
theorem physFourier_conj_neg (χ : Vec2 → ℝ) (k : Vec2) :
    star (physFourier (fun x ↦ (χ x : ℂ)) k) = physFourier (fun x ↦ (χ x : ℂ)) (-k) := by
  rw [physFourier_apply, physFourier_apply, Complex.star_def, map_mul, ← integral_conj]
  have hcoef : (starRingEnd ℂ) (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ)) =
      ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hcoef]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_left, Complex.ofReal_neg]
  ring_nf

/-- Equivalent form `χ̂(-k) = (χ̂(k))^*` for real-valued `χ` (`L716–717`). -/
theorem physFourier_neg_eq_conj (χ : Vec2 → ℝ) (k : Vec2) :
    physFourier (fun x ↦ (χ x : ℂ)) (-k) = star (physFourier (fun x ↦ (χ x : ℂ)) k) :=
  (physFourier_conj_neg χ k).symm

/-! ## Section 2: Envelope Transform Reconstruction and L402 Erratum -/

/-- The orthogonal hyperplane `{k : Vec2 | ⟪k, k₀⟫_ℝ = 0}` has Lebesgue measure zero whenever
`k₀ ≠ 0`. -/
theorem ae_inner_ne_zero {k₀ : Vec2} (hk₀ : k₀ ≠ 0) :
    ∀ᵐ k : Vec2, ⟪k, k₀⟫_ℝ ≠ 0 := by
  let S : Submodule ℝ Vec2 := LinearMap.ker (innerSL ℝ k₀).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hk_mem : k₀ ∈ S := htop ▸ Submodule.mem_top
    have h0 : ⟪k₀, k₀⟫_ℝ = 0 := by
      simpa [S, LinearMap.mem_ker, real_inner_comm] using hk_mem
    exact hk₀ (inner_self_eq_zero.mp h0)
  have hzero : volume (S : Set Vec2) = 0 := Measure.addHaar_submodule volume S hS_ne
  rw [ae_iff]
  convert hzero using 2
  ext k
  simp [S, LinearMap.mem_ker, real_inner_comm]

private lemma ae_heaviside_add_neg {k₀ : Vec2} (hk₀ : k₀ ≠ 0) :
    ∀ᵐ k : Vec2, heaviside ⟪k, k₀⟫_ℝ + heaviside ⟪-k, k₀⟫_ℝ = 1 := by
  filter_upwards [ae_inner_ne_zero hk₀] with k hk
  rw [inner_neg_left]
  rcases lt_trichotomy ⟪k, k₀⟫_ℝ 0 with hlt | heq | hgt
  · rw [heaviside_nonpos hlt.le, heaviside_pos (neg_pos.mpr hlt), zero_add]
  · exact absurd heq hk
  · rw [heaviside_pos hgt, heaviside_nonpos (neg_nonpos.mpr hgt.le), add_zero]

private lemma measurable_heaviside_inner (k₀ s : Vec2) :
    Measurable fun k : Vec2 ↦ heaviside ⟪k + s, k₀⟫_ℝ := by
  have hfn : (fun k : Vec2 ↦ heaviside ⟪k + s, k₀⟫_ℝ) =
      fun k ↦ if 0 < ⟪k + s, k₀⟫_ℝ then (1 : ℝ) else 0 := by
    ext k
    rw [heaviside_def]
  rw [hfn]
  have hm : Measurable fun k : Vec2 ↦ ⟪k + s, k₀⟫_ℝ :=
    (continuous_inner.comp (.prodMk_left _)).measurable.comp (measurable_id.add_const _)
  exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const

private lemma abs_heaviside_le_one (r : ℝ) : |heaviside r| ≤ 1 := by
  rw [heaviside_def]
  dsimp only
  split_ifs <;> norm_num

/-- At `j = 0`, the envelope transform reduces to `2 Θ[k · k₀] χ̂(k)` (`L414`). -/
theorem envTransform_j_zero (k₀ : Vec2) (ω₀ α β : ℝ) (χ : Vec2 → ℂ) (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β 0 χ t x =
      physFourierInv (fun k ↦ (2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier χ k) x := by
  simp [envTransform_apply, envSpectrum_apply]

/-- Multiplying the `j`-th envelope transform by `Ξ(x, t)^j` removes the carrier modulation and
recovers the `j = 0` positive-half-plane reconstruction (`L414–420`). -/
theorem envTransform_phase_shift (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ) (χ : Vec2 → ℂ)
    (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β j χ t x * carrierPhase k₀ ω₀ α β x t ^ j =
      envTransform k₀ ω₀ α β 0 χ t x := by
  rw [envTransform_j_zero, envTransform_apply, physFourierInv_apply, physFourierInv_apply]
  rw [← integral_mul_const]
  let shift : Vec2 := (j : ℝ) • (α • k₀)
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure Vec2))
    (fun k : Vec2 ↦
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier χ k))
    shift
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [envSpectrum_apply, carrierPhase_apply, ← Complex.exp_nat_mul]
  have hexp :
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) *
          Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (⟪k + shift, x⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [shift, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    push_cast
    ring
  calc
    Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((2 * heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
          physFourier χ (k + (j : ℝ) • (α • k₀)) *
          Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))) *
        Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))
        = (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) *
            Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))) *
          ((2 * heaviside ⟪k + shift, k₀⟫_ℝ : ℂ) * physFourier χ (k + shift)) := by
          dsimp [shift]; ring
    _ = Complex.exp (Complex.I * (⟪k + shift, x⟫_ℝ : ℂ)) *
          ((2 * heaviside ⟪k + shift, k₀⟫_ℝ : ℂ) * physFourier χ (k + shift)) := by rw [hexp]

/-- Exact reconstruction of a real-valued field from any harmonic envelope `χ_+^{[j]}`
(`L420`, `eq:zt_psi_AB`). -/
theorem envTransform_reconstruct {k₀ : Vec2} (hk₀ : k₀ ≠ 0) (ω₀ α β : ℝ) (j : ℕ)
    {χ : Vec2 → ℝ} (hc : Continuous χ) (hi : Integrable χ)
    (hF : Integrable (physFourier (fun y ↦ (χ y : ℂ)))) (t : ℝ) (x : Vec2) :
    (χ x : ℂ) =
      (1 / 2 : ℂ) *
        (envTransform k₀ ω₀ α β j (fun y ↦ (χ y : ℂ)) t x *
            carrierPhase k₀ ω₀ α β x t ^ j +
          star (envTransform k₀ ω₀ α β j (fun y ↦ (χ y : ℂ)) t x *
            carrierPhase k₀ ω₀ α β x t ^ j)) := by
  let χC : Vec2 → ℂ := fun y ↦ (χ y : ℂ)
  rw [envTransform_phase_shift, envTransform_j_zero, physFourierInv_apply]
  let fPos : Vec2 → ℂ :=
    fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) *
      physFourier χC k)
  let fNeg : Vec2 → ℂ :=
    fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ((2 * heaviside ⟪-k, k₀⟫_ℝ : ℂ) *
      physFourier χC k)
  have hstar : star (∫ k : Vec2, fPos k) = ∫ k : Vec2, fNeg k := by
    rw [Complex.star_def, ← integral_conj]
    have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure Vec2)) fNeg
    rw [← hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [fPos, fNeg]
    rw [starRingEnd_apply, star_mul, star_mul]
    have hexp :
        star (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
          Complex.exp (Complex.I * (⟪-k, x⟫_ℝ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_neg_left, Complex.ofReal_neg]
      ring_nf
    have hcoef' :
        star (2 * (heaviside ⟪k, k₀⟫_ℝ : ℂ)) = 2 * (heaviside ⟪-(-k), k₀⟫_ℝ : ℂ) := by
      simp [neg_neg]
    have hfour : star (physFourier χC k) = physFourier χC (-k) := physFourier_conj_neg χ k
    rw [hexp, hcoef', hfour]
    ring
  have hmeas_heav : Measurable fun k : Vec2 ↦ heaviside ⟪k, k₀⟫_ℝ := by
    simpa using measurable_heaviside_inner k₀ 0
  have hint_pos : Integrable fPos := by
    refine Integrable.mono' (hF.norm.const_mul 2) ?_ ?_
    · have hc1 : AEStronglyMeasurable
          (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
        (Continuous.aestronglyMeasurable (by fun_prop))
      have hc2 : AEStronglyMeasurable (fun k : Vec2 ↦ (2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hmeas_heav.aestronglyMeasurable).const_mul 2
      exact hc1.mul (hc2.mul hF.1)
    · filter_upwards with k
      have hhex : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by simp
      have hhv : ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos two_pos]
        simpa using mul_le_mul_of_nonneg_left (abs_heaviside_le_one ⟪k, k₀⟫_ℝ) two_pos.le
      calc
        ‖fPos k‖ = ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ *
            ‖(2 * heaviside ⟪k, k₀⟫_ℝ : ℂ)‖ * ‖physFourier χC k‖ := by
          simp only [fPos, norm_mul, mul_assoc]
        _ ≤ 1 * 2 * ‖physFourier χC k‖ := by gcongr; exact hhex.le
        _ = 2 * ‖physFourier χC k‖ := by ring
  have hint_neg : Integrable fNeg := by
    refine Integrable.mono' (hF.norm.const_mul 2) ?_ ?_
    · have hc1 : AEStronglyMeasurable
          (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
        (Continuous.aestronglyMeasurable (by fun_prop))
      have hm2 : Measurable fun k : Vec2 ↦ heaviside ⟪-k, k₀⟫_ℝ :=
        hmeas_heav.comp measurable_neg
      have hc2 : AEStronglyMeasurable (fun k : Vec2 ↦ (2 * heaviside ⟪-k, k₀⟫_ℝ : ℂ)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hm2.aestronglyMeasurable).const_mul 2
      exact hc1.mul (hc2.mul hF.1)
    · filter_upwards with k
      have hhex : ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by simp
      have hhv : ‖(2 * heaviside ⟪-k, k₀⟫_ℝ : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos two_pos]
        simpa using mul_le_mul_of_nonneg_left (abs_heaviside_le_one ⟪-k, k₀⟫_ℝ) two_pos.le
      calc
        ‖fNeg k‖ = ‖Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ *
            ‖(2 * heaviside ⟪-k, k₀⟫_ℝ : ℂ)‖ * ‖physFourier χC k‖ := by
          simp only [fNeg, norm_mul, mul_assoc]
        _ ≤ 1 * 2 * ‖physFourier χC k‖ := by gcongr; exact hhex.le
        _ = 2 * ‖physFourier χC k‖ := by ring
  rw [hstar, ← integral_add hint_pos hint_neg]
  have hae : (fun k : Vec2 ↦ fPos k + fNeg k) =ᵐ[volume]
      fun k : Vec2 ↦ (2 : ℂ) * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * physFourier χC k) := by
    filter_upwards [ae_heaviside_add_neg hk₀] with k hk
    have hsum : (heaviside ⟪k, k₀⟫_ℝ : ℂ) + (heaviside ⟪-k, k₀⟫_ℝ : ℂ) = 1 := by
      exact_mod_cast hk
    dsimp only [fPos, fNeg]
    calc
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            ((2 * heaviside ⟪k, k₀⟫_ℝ : ℂ) * physFourier χC k) +
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            ((2 * heaviside ⟪-k, k₀⟫_ℝ : ℂ) * physFourier χC k)
          = 2 * ((heaviside ⟪k, k₀⟫_ℝ : ℂ) + (heaviside ⟪-k, k₀⟫_ℝ : ℂ)) *
              (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * physFourier χC k) := by
            ring
      _ = 2 * (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * physFourier χC k) := by
            rw [hsum, mul_one]
  rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc]
  norm_num
  have hinv := physFourierInv_physFourier (Complex.continuous_ofReal.comp hc) hi.ofReal hF x
  simpa [physFourierInv_apply, χC] using hinv.symm

/-- Real-part form of `envTransform_reconstruct`. -/
theorem envTransform_reconstruct_re {k₀ : Vec2} (hk₀ : k₀ ≠ 0) (ω₀ α β : ℝ) (j : ℕ)
    {χ : Vec2 → ℝ} (hc : Continuous χ) (hi : Integrable χ)
    (hF : Integrable (physFourier (fun y ↦ (χ y : ℂ)))) (t : ℝ) (x : Vec2) :
    (envTransform k₀ ω₀ α β j (fun y ↦ (χ y : ℂ)) t x *
        carrierPhase k₀ ω₀ α β x t ^ j).re = χ x := by
  have hrec := envTransform_reconstruct hk₀ ω₀ α β j hc hi hF t x
  set z : ℂ := envTransform k₀ ω₀ α β j (fun y ↦ (χ y : ℂ)) t x *
    carrierPhase k₀ ω₀ α β x t ^ j
  have hconj := congrArg Complex.re hrec
  rw [Complex.ofReal_re] at hconj
  have hre_rhs : ((1 / 2 : ℂ) * (z + star z)).re = z.re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    simp [Complex.add_re, Complex.conj_re]
    ring
  rw [hre_rhs] at hconj
  exact hconj.symm

/-- The envelope spectrum vanishes on the non-positive shifted half-plane (`L431`). -/
theorem envSpectrum_support_nonpos {k₀ : Vec2} {ω₀ α β : ℝ} {j : ℕ}
    {χ : Vec2 → ℂ} {t : ℝ} {k : Vec2}
    (hk : ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0) :
    envSpectrum k₀ ω₀ α β j χ t k = 0 := by
  simp [envSpectrum_apply, heaviside_nonpos hk]

/-- Literal L402 (`eqs:op_def`) envelope spectrum omitting `j` inside
`physFourier χ (k + α • k₀)`. -/
noncomputable def envSpectrum_L402_literal (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) : ℂ :=
  (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
    physFourier χ (k + α • k₀) *
    Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))

theorem envSpectrum_L402_literal_def :
    envSpectrum_L402_literal = fun (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
        (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) ↦
      (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
        physFourier χ (k + α • k₀) *
        Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
  funext k₀ ω₀ α β j χ t k; unfold envSpectrum_L402_literal; rfl

@[simp]
theorem envSpectrum_L402_literal_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) :
    envSpectrum_L402_literal k₀ ω₀ α β j χ t k =
      (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
        physFourier χ (k + α • k₀) *
        Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
  rw [envSpectrum_L402_literal_def]

/-- Literal L402 (`eqs:op_def`) envelope transform omitting `j` in `χ̂(k + α k₀)`. -/
noncomputable def envTransform_L402_literal (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (x : Vec2) : ℂ :=
  physFourierInv (envSpectrum_L402_literal k₀ ω₀ α β j χ t) x

theorem envTransform_L402_literal_def :
    envTransform_L402_literal = fun k₀ ω₀ α β j χ t x ↦
      physFourierInv (envSpectrum_L402_literal k₀ ω₀ α β j χ t) x := by
  funext k₀ ω₀ α β j χ t x; unfold envTransform_L402_literal; rfl

@[simp]
theorem envTransform_L402_literal_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (x : Vec2) :
    envTransform_L402_literal k₀ ω₀ α β j χ t x =
      physFourierInv (envSpectrum_L402_literal k₀ ω₀ α β j χ t) x := by
  rw [envTransform_L402_literal_def]

private lemma gaussian_integrable : Integrable (fun x : Vec2 ↦ Real.exp (-‖x‖ ^ 2)) := by
  have hre := Complex.reCLM.integrable_comp
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec2)
      (b := (1 : ℂ)) zero_lt_one 0 0)
  have hfun : (fun x : Vec2 ↦
      Complex.reCLM (Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec2), x⟫_ℝ))) =
      fun x : Vec2 ↦ Real.exp (-‖x‖ ^ 2) := by
    ext x
    rw [Complex.reCLM_apply]
    have harg : (-(1 : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec2), x⟫_ℝ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rwa [hfun] at hre

private lemma gaussian_physFourier (q : Vec2) :
    physFourier (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) q =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp ((-(‖q‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [physFourier_apply]
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec2)
    (b := (1 : ℂ)) zero_lt_one (-Complex.I) q
  rw [finrank_euclideanSpace_fin] at hint
  have heq :
      (fun x : Vec2 ↦ Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * (Real.exp (-‖x‖ ^ 2) : ℂ)) =
        fun x : Vec2 ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + (-Complex.I) * ⟪q, x⟫_ℝ) := by
    ext x
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq, hint]
  have hmul_pi : ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ((Real.pi : ℂ) / 1) ^ ((2 : ℂ) / 2) =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) := by
    have hdiv : ((2 : ℂ) / 2) = 1 := by norm_num
    rw [hdiv, div_one, Complex.cpow_one]
    push_cast
    field_simp [Real.pi_ne_zero]
  calc
    ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
        (((Real.pi : ℂ) / 1) ^ ((2 : ℂ) / 2) *
          Complex.exp ((-Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * 1)))
        = (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ((Real.pi : ℂ) / 1) ^ ((2 : ℂ) / 2)) *
            Complex.exp ((-Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * 1)) := by ring
    _ = ((4 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp ((-(‖q‖ ^ 2 / 4) : ℝ) : ℂ) := by
          rw [hmul_pi]
          congr 2
          simp [Complex.I_sq]
          ring

private lemma gaussian_physFourier_integrable :
    Integrable (physFourier (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ))) := by
  have hfn : (physFourier (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ))) =
      fun q : Vec2 ↦ ((4 * Real.pi : ℝ)⁻¹ : ℂ) *
        Complex.exp (-(1 / 4 : ℂ) * ‖q‖ ^ 2 + 0 * ⟪(0 : Vec2), q⟫_ℝ) := by
    ext q
    rw [gaussian_physFourier]
    congr 2
    push_cast
    ring
  rw [hfn]
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec2)
    (b := (1 / 4 : ℂ)) (by norm_num) 0 0).const_mul _

/-- **Erratum L402 disproof**: under the literal L402 formula (`physFourier χ (k + α • k₀)` without
`j`), reconstruction (`L420`) fails for the smooth integrable Gaussian `χ(x) = exp(-‖x‖²)` at
`j = 2, α = 1, β = 1, ω₀ = 1, k₀ = (1, 0), t = 0, x = 0`. -/
theorem erratum_envSpectrum_L402_false :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let χ : Vec2 → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    Continuous χ ∧ Integrable χ ∧ Integrable (physFourier (fun x ↦ (χ x : ℂ))) ∧
      (envTransform_L402_literal k₀ 1 1 1 2 (fun x ↦ (χ x : ℂ)) 0 0 *
        carrierPhase k₀ 1 1 1 0 0 ^ 2).re ≠ χ 0 := by
  intro k₀ χ
  have hk₀_ne : k₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h
    simp [k₀] at h0
  have hk₀_inner : ⟪k₀, k₀⟫_ℝ = 1 := by simp [k₀]
  have hk₀_norm : ‖k₀‖ = 1 := by
    have hsq : ‖k₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hk₀_inner]
    nlinarith [norm_nonneg k₀]
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_int : Integrable χ := gaussian_integrable
  have hfour_eq : ∀ q : Vec2,
      physFourier (fun x ↦ (χ x : ℂ)) q =
        ((4 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp ((-(‖q‖ ^ 2 / 4) : ℝ) : ℂ) :=
    gaussian_physFourier
  have hF_int : Integrable (physFourier (fun x ↦ (χ x : ℂ))) := gaussian_physFourier_integrable
  refine ⟨hχ_cont, hχ_int, hF_int, ?_⟩
  have hphase0 : carrierPhase k₀ 1 1 1 0 0 = 1 := by
    simp [carrierPhase_apply]
  rw [hphase0, one_pow, mul_one]
  have hrec := envTransform_reconstruct_re hk₀_ne 1 1 1 0 hχ_cont hχ_int hF_int 0 0
  rw [hphase0, pow_zero, mul_one, envTransform_j_zero, physFourierInv_apply] at hrec
  rw [envTransform_L402_literal_apply, physFourierInv_apply]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure Vec2))
    (fun k : Vec2 ↦
      (2 * heaviside (⟪k + k₀, k₀⟫_ℝ) : ℂ) * physFourier (fun x ↦ (χ x : ℂ)) k) k₀
  have hlit_eq :
      (∫ k : Vec2, Complex.exp (Complex.I * (⟪k, 0⟫_ℝ : ℂ)) *
          envSpectrum_L402_literal k₀ 1 1 1 2 (fun x ↦ (χ x : ℂ)) 0 k) =
        ∫ u : Vec2, (2 * heaviside (⟪u + k₀, k₀⟫_ℝ) : ℂ) *
          physFourier (fun x ↦ (χ x : ℂ)) u := by
    rw [← hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [envSpectrum_L402_literal_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, one_smul]
    simp only [Nat.cast_ofNat, two_smul, ← add_assoc, Complex.ofReal_one, mul_one,
      mul_zero, Complex.exp_zero]
  rw [hlit_eq]
  let g : Vec2 → ℝ := fun u ↦ (4 * Real.pi : ℝ)⁻¹ * Real.exp (-(‖u‖ ^ 2 / 4))
  have hg_int : Integrable g := by
    have hre : (fun u : Vec2 ↦ (physFourier (fun x ↦ (χ x : ℂ)) u).re) = g := by
      ext u
      rw [hfour_eq, ← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [← hre]
    exact hF_int.re
  have hint_heav : ∀ s : Vec2,
      Integrable (fun u : Vec2 ↦ 2 * heaviside (⟪u + s, k₀⟫_ℝ) * g u) := by
    intro s
    refine Integrable.mono' (hg_int.const_mul 2) ?_ ?_
    · have hc2 : AEStronglyMeasurable (fun u : Vec2 ↦ 2 * heaviside (⟪u + s, k₀⟫_ℝ)) :=
        (measurable_const.mul (measurable_heaviside_inner k₀ s)).aestronglyMeasurable
      exact hc2.mul hg_int.1
    · filter_upwards with u
      have hh_le : |heaviside (⟪u + s, k₀⟫_ℝ)| ≤ 1 := abs_heaviside_le_one _
      have hg_nn : 0 ≤ g u := by dsimp [g]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hg_nn]
      nlinarith
  have hre_lit :
      (∫ u : Vec2, (2 * heaviside (⟪u + k₀, k₀⟫_ℝ) : ℂ) *
          physFourier (fun x ↦ (χ x : ℂ)) u).re =
        ∫ u : Vec2, 2 * heaviside (⟪u + k₀, k₀⟫_ℝ) * g u := by
    have hfun :
        (fun u : Vec2 ↦
            (2 * heaviside (⟪u + k₀, k₀⟫_ℝ) : ℂ) * physFourier (fun x ↦ (χ x : ℂ)) u) =
          fun u : Vec2 ↦ ((2 * heaviside (⟪u + k₀, k₀⟫_ℝ) * g u : ℝ) : ℂ) := by
      ext u
      rw [hfour_eq, ← Complex.ofReal_exp]
      dsimp [g]
      push_cast
      ring
    rw [hfun]
    have hcomm := Complex.reCLM.integral_comp_comm (hint_heav k₀).ofReal
    simpa [Complex.reCLM_apply] using hcomm.symm
  have hre_true :
      (∫ u : Vec2, Complex.exp (Complex.I * (⟪u, 0⟫_ℝ : ℂ)) *
          ((2 * heaviside ⟪u, k₀⟫_ℝ : ℂ) * physFourier (fun x ↦ (χ x : ℂ)) u)).re =
        ∫ u : Vec2, 2 * heaviside ⟪u, k₀⟫_ℝ * g u := by
    have hfun :
        (fun u : Vec2 ↦ Complex.exp (Complex.I * (⟪u, 0⟫_ℝ : ℂ)) *
            ((2 * heaviside ⟪u, k₀⟫_ℝ : ℂ) * physFourier (fun x ↦ (χ x : ℂ)) u)) =
          fun u : Vec2 ↦ ((2 * heaviside ⟪u + 0, k₀⟫_ℝ * g u : ℝ) : ℂ) := by
      ext u
      rw [hfour_eq, ← Complex.ofReal_exp, add_zero]
      dsimp [g]
      simp [inner_zero_right]
    rw [hfun]
    have hcomm := Complex.reCLM.integral_comp_comm (hint_heav 0).ofReal
    simpa [Complex.reCLM_apply, add_zero] using hcomm.symm
  rw [hre_lit]
  rw [hre_true] at hrec
  rw [← hrec]
  refine ne_of_gt ?_
  let f₁ : Vec2 → ℝ := fun u ↦ 2 * heaviside (⟪u + k₀, k₀⟫_ℝ) * g u
  let f₀ : Vec2 → ℝ := fun u ↦ 2 * heaviside ⟪u, k₀⟫_ℝ * g u
  change ∫ u, f₀ u < ∫ u, f₁ u
  have hf₀_int : Integrable f₀ := by simpa [f₀] using hint_heav 0
  have hf₁_int : Integrable f₁ := hint_heav k₀
  have hle : ∀ u : Vec2, f₀ u ≤ f₁ u := by
    intro u
    have hg_nn : 0 ≤ g u := by dsimp [g]; positivity
    have hhv : heaviside ⟪u, k₀⟫_ℝ ≤ heaviside (⟪u + k₀, k₀⟫_ℝ) := by
      rw [inner_add_left, hk₀_inner]
      simp only [heaviside_def]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · linarith
      · exact zero_le_one
      · exact le_rfl
    dsimp [f₀, f₁]
    gcongr
  rw [← sub_pos, ← integral_sub hf₁_int hf₀_int]
  let c₀ : Vec2 := (-1 / 2 : ℝ) • k₀
  let B : Set Vec2 := Metric.ball c₀ (1 / 4 : ℝ)
  have hB_pos : 0 < volume B := Metric.isOpen_ball.measure_pos volume
    ⟨c₀, Metric.mem_ball_self (by norm_num)⟩
  have hpos_on : ∀ u ∈ B, 0 < f₁ u - f₀ u := by
    intro u hu
    have hdist : ‖u - c₀‖ < 1 / 4 := Metric.mem_ball.mp hu
    have hdiff_in : |⟪u - c₀, k₀⟫_ℝ| < 1 / 4 := by
      have hcs := abs_real_inner_le_norm (u - c₀) k₀
      rw [hk₀_norm, mul_one] at hcs
      exact lt_of_le_of_lt hcs hdist
    have hc0_in : ⟪c₀, k₀⟫_ℝ = -1 / 2 := by
      dsimp [c₀]
      rw [inner_smul_left, RCLike.conj_to_real, hk₀_inner]
      ring
    have hin : ⟪u, k₀⟫_ℝ = ⟪u - c₀, k₀⟫_ℝ + ⟪c₀, k₀⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hlt0 : ⟪u, k₀⟫_ℝ ≤ 0 := by
      have h1 := (abs_lt.mp hdiff_in).2
      linarith
    have hgt1 : 0 < ⟪u + k₀, k₀⟫_ℝ := by
      rw [inner_add_left, hk₀_inner]
      have h1 := (abs_lt.mp hdiff_in).1
      linarith
    have h1 : heaviside (⟪u + k₀, k₀⟫_ℝ) = 1 := heaviside_pos hgt1
    have h0 : heaviside ⟪u, k₀⟫_ℝ = 0 := heaviside_nonpos hlt0
    have hg_pos : 0 < g u := by dsimp [g]; positivity
    simp only [f₁, f₀, h1, h0, mul_one, mul_zero, zero_mul, sub_zero]
    positivity
  have hB_int : IntegrableOn (fun u ↦ f₁ u - f₀ u) B := (hf₁_int.sub hf₀_int).integrableOn
  have hset_pos : 0 < ∫ u in B, (f₁ u - f₀ u) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun u ↦ sub_nonneg.mpr (hle u)) hB_int).mpr <| by
      have hsub : B ⊆ Function.support (fun u ↦ f₁ u - f₀ u) :=
        fun u hu ↦ (hpos_on u hu).ne'
      have hinter : Function.support (fun u ↦ f₁ u - f₀ u) ∩ B = B :=
        Set.inter_eq_right.mpr hsub
      simpa [hinter] using hB_pos
  exact lt_of_lt_of_le hset_pos
    (setIntegral_le_integral (hf₁_int.sub hf₀_int) (ae_of_all _ fun u ↦ sub_nonneg.mpr (hle u)))

/-- Shifted positive wavenumber half-plane `Γ_+ = {k : Vec2 | 0 < ⟪k + α • k₀, k₀⟫_ℝ}`. -/
def posHalfPlane (k₀ : Vec2) (α : ℝ) : Set Vec2 :=
  {k : Vec2 | 0 < ⟪k + α • k₀, k₀⟫_ℝ}

theorem posHalfPlane_def :
    posHalfPlane = fun (k₀ : Vec2) (α : ℝ) ↦ {k : Vec2 | 0 < ⟪k + α • k₀, k₀⟫_ℝ} := by
  funext k₀ α; unfold posHalfPlane; rfl

@[simp]
theorem mem_posHalfPlane {k₀ : Vec2} {α : ℝ} {k : Vec2} :
    k ∈ posHalfPlane k₀ α ↔ 0 < ⟪k + α • k₀, k₀⟫_ℝ := by
  rw [posHalfPlane_def]; rfl

theorem isOpen_posHalfPlane (k₀ : Vec2) (α : ℝ) : IsOpen (posHalfPlane k₀ α) := by
  rw [posHalfPlane_def]
  exact isOpen_lt continuous_const
    ((continuous_inner.comp (.prodMk_left _)).comp (continuous_id.add continuous_const))

theorem measurableSet_posHalfPlane (k₀ : Vec2) (α : ℝ) :
    MeasurableSet (posHalfPlane k₀ α) :=
  (isOpen_posHalfPlane k₀ α).measurableSet

/-- Splitting an integral over `Vec2` into the positive and negative half-planes relative to
a nonzero carrier wavevector `k₀`. -/
theorem half_plane_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₀ : Vec2} (hk₀ : k₀ ≠ 0) {F : Vec2 → E} (hF : Integrable F) :
    ∫ k : Vec2, F k =
      (∫ k in posHalfPlane k₀ 0, F k) + ∫ k in {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}, F k := by
  let Spos : Set Vec2 := posHalfPlane k₀ 0
  let Sneg : Set Vec2 := {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}
  have hSneg_meas : MeasurableSet Sneg :=
    (isOpen_lt (continuous_inner.comp (.prodMk_left _)) continuous_const).measurableSet
  have hdisj : Disjoint Spos Sneg := by
    rw [Set.disjoint_iff]
    intro k ⟨h1, h2⟩
    simp only [Spos, mem_posHalfPlane, zero_smul, add_zero] at h1
    exact (lt_asymm h1 h2).elim
  have hunion : (∫ k in Spos ∪ Sneg, F k) = (∫ k in Spos, F k) + ∫ k in Sneg, F k :=
    setIntegral_union hdisj hSneg_meas hF.integrableOn hF.integrableOn
  have hae : ∀ᵐ k : Vec2, k ∈ Spos ∪ Sneg := by
    filter_upwards [ae_inner_ne_zero hk₀] with k hk
    simp only [Spos, Sneg, Set.mem_union, mem_posHalfPlane, zero_smul, add_zero, Set.mem_ofPred_eq]
    exact hk.lt_or_gt.symm
  have hset : Spos ∪ Sneg =ᵐ[volume] Set.univ := ae_eq_univ.mpr (ae_iff.mp hae)
  rw [← hunion, setIntegral_congr_set hset, setIntegral_univ]

/-- Change of variables `k ↦ -k` identifies the negative half-plane integral with the positive
half-plane integral of `F (-k)`. -/
theorem setIntegral_neg_halfPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k₀ : Vec2) (F : Vec2 → E) :
    ∫ k in {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}, F k =
      ∫ k in posHalfPlane k₀ 0, F (-k) := by
  have hSneg_meas : MeasurableSet {k : Vec2 | ⟪k, k₀⟫_ℝ < 0} :=
    (isOpen_lt (continuous_inner.comp (.prodMk_left _)) continuous_const).measurableSet
  rw [← integral_indicator hSneg_meas,
    ← integral_indicator (measurableSet_posHalfPlane k₀ 0),
    ← MeasureTheory.integral_neg_eq_self
      (fun k ↦ (posHalfPlane k₀ 0).indicator (fun y ↦ F (-y)) k) (volume : Measure Vec2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  by_cases hk : k ∈ {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}
  · have hnk : -k ∈ posHalfPlane k₀ 0 := by
      simpa [mem_posHalfPlane, inner_neg_left] using hk
    rw [Set.indicator_of_mem hk, Set.indicator_of_mem hnk, neg_neg]
  · have hnk : -k ∉ posHalfPlane k₀ 0 := by
      simpa [mem_posHalfPlane, inner_neg_left] using hk
    rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hnk]

/-- Translation invariance `k = u + α • k₀` maps `posHalfPlane k₀ α` to `posHalfPlane k₀ 0`. -/
theorem setIntegral_posHalfPlane_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k₀ : Vec2) (α : ℝ) (F : Vec2 → E) :
    ∫ k in posHalfPlane k₀ 0, F k =
      ∫ u in posHalfPlane k₀ α, F (u + α • k₀) := by
  rw [← integral_indicator (measurableSet_posHalfPlane k₀ 0),
    ← integral_indicator (measurableSet_posHalfPlane k₀ α),
    ← MeasureTheory.integral_add_right_eq_self
      (fun k : Vec2 ↦ (posHalfPlane k₀ 0).indicator F k) (α • k₀)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ posHalfPlane k₀ α
  · have hu' : u + α • k₀ ∈ posHalfPlane k₀ 0 := by
      simpa [mem_posHalfPlane] using hu
    rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
  · have hu' : u + α • k₀ ∉ posHalfPlane k₀ 0 := by
      simpa [mem_posHalfPlane] using hu
    rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]

/-! ## Section 3: Product-Gradient Harmonic Separation (`sub:3methods`) -/

private lemma hasFDerivAt_physFourierInv {g : Vec2 → ℂ} (hg : Integrable g)
    (hg1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖g k‖) (x : Vec2) :
    HasFDerivAt (physFourierInv g)
      ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ)
        (fun u : Vec2 ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * g ((2 * Real.pi) • u))) (-x)).comp
        (-ContinuousLinearMap.id ℝ Vec2)) x := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let h : Vec2 → ℂ := fun u ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * g ((2 * Real.pi) • u)
  have hh : Integrable h := (hg.comp_smul h2pi).const_mul _
  have hh1 : Integrable fun u : Vec2 ↦ ‖u‖ * ‖h u‖ := by
    have hfun : (fun u : Vec2 ↦ ‖u‖ * ‖h u‖) =
        fun u ↦ (2 * Real.pi) * (‖(2 * Real.pi) • u‖ * ‖g ((2 * Real.pi) • u)‖) := by
      ext u
      have hnorm_smul : ‖(2 * Real.pi) • u‖ = (2 * Real.pi) * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      have hnorm_h : ‖h u‖ = (4 * Real.pi ^ 2) * ‖g ((2 * Real.pi) • u)‖ := by
        dsimp [h]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm_smul, hnorm_h]
      field_simp [h2pi]
      ring
    rw [hfun]
    exact (hg1.comp_smul h2pi).const_mul _
  have hinv : physFourierInv g = fun y ↦ 𝓕 h (-y) := by
    ext y
    rw [physFourierInv_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
    simp only [Real.fourier_eq', h]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    ring
  rw [hinv]
  exact (Real.hasFDerivAt_fourier hh hh1 (-x)).comp x (hasFDerivAt_id x).neg

/-- Differentiability of `physFourierInv g` when `g` and `‖k‖ * ‖g k‖` are integrable. -/
theorem differentiableAt_physFourierInv {g : Vec2 → ℂ} (hg : Integrable g)
    (hg1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖g k‖) (x : Vec2) :
    DifferentiableAt ℝ (physFourierInv g) x :=
  (hasFDerivAt_physFourierInv hg hg1 x).differentiableAt

/-- Differentiation under the 2D physicist inverse Fourier integral (`eq:chixi_fft`):
`∂_{x_l} (physFourierInv g)(x) = physFourierInv (fun k ↦ i k_l g(k))(x)`. -/
theorem partialVec2_physFourierInv {g : Vec2 → ℂ} (hg : Integrable g)
    (hg1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖g k‖) (l : Fin 2) (x : Vec2) :
    partialVec2 l (physFourierInv g) x =
      physFourierInv (fun k : Vec2 ↦ Complex.I * (k l : ℂ) * g k) x := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let h : Vec2 → ℂ := fun u ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ) * g ((2 * Real.pi) • u)
  have hh : Integrable h := (hg.comp_smul h2pi).const_mul _
  have hh1 : Integrable fun u : Vec2 ↦ ‖u‖ * ‖h u‖ := by
    have hfun : (fun u : Vec2 ↦ ‖u‖ * ‖h u‖) =
        fun u ↦ (2 * Real.pi) * (‖(2 * Real.pi) • u‖ * ‖g ((2 * Real.pi) • u)‖) := by
      ext u
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      dsimp [h]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [h2pi]
      ring
    rw [hfun]
    exact (hg1.comp_smul h2pi).const_mul _
  have hSM_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) h) := by
    refine (hh1.const_mul (2 * Real.pi * ‖innerSL (E := Vec2) ℝ‖)).mono'
      hh.1.fourierSMulRight ?_
    filter_upwards with u
    simpa [mul_assoc] using VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) h u
  rw [partialVec2_apply, (hasFDerivAt_physFourierInv hg hg1 x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
  rw [Real.fourier_continuousLinearMap_apply hSM_int]
  rw [physFourierInv_eq_fourierInv, Real.fourierInv_eq_fourier_neg, Real.fourier_eq',
    Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [h]
  rw [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ]
  simp only [inner_neg_right, smul_eq_mul, real_smul, PiLp.smul_apply]
  have huv : ⟪u, EuclideanSpace.single l (1 : ℝ)⟫_ℝ = u l := by
    simp [EuclideanSpace.inner_single_right]
  rw [huv]
  push_cast
  ring

private lemma integrable_coord_mul_of_norm {g : Vec2 → ℂ} (hg : Integrable g)
    (hg1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖g k‖) (l : Fin 2) :
    Integrable fun k : Vec2 ↦ Complex.I * (k l : ℂ) * g k := by
  refine hg1.mono' ?_ ?_
  · have hc : Continuous fun k : Vec2 ↦ Complex.I * (k l : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ l))
    exact hc.aestronglyMeasurable.mul hg.1
  · filter_upwards with k
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : |k l| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k l
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Corrected pseudo-spectral evaluation (`eq:chixi_pseudo`) and 2D Fourier convolution form
(`eq:chixi_fft`) of `(∂_{x_l} χ) ξ`. -/
theorem product_grad_pseudo_corrected {χ ξ : Vec2 → ℝ}
    (hcχ : Continuous χ) (hiχ : Integrable χ)
    (hFχ : Integrable (physFourier (fun y ↦ (χ y : ℂ))))
    (hFχ1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖physFourier (fun y ↦ (χ y : ℂ)) k‖)
    (hcξ : Continuous ξ) (hiξ : Integrable ξ)
    (hFξ : Integrable (physFourier (fun y ↦ (ξ y : ℂ))))
    (l : Fin 2) (x : Vec2) :
    partialVec2 l (fun y ↦ (χ y : ℂ)) x * (ξ x : ℂ) =
      (∫ k₁ : Vec2, Complex.I * (k₁ l : ℂ) *
          physFourier (fun y ↦ (χ y : ℂ)) k₁ *
          Complex.exp (Complex.I * (⟪k₁, x⟫_ℝ : ℂ))) *
        (∫ k₂ : Vec2, physFourier (fun y ↦ (ξ y : ℂ)) k₂ *
          Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))) ∧
    partialVec2 l (fun y ↦ (χ y : ℂ)) x * (ξ x : ℂ) =
      ∫ p : Vec2 × Vec2, Complex.I * (p.1 l : ℂ) *
        physFourier (fun y ↦ (χ y : ℂ)) p.1 *
        physFourier (fun y ↦ (ξ y : ℂ)) p.2 *
        Complex.exp (Complex.I * (⟪p.1 + p.2, x⟫_ℝ : ℂ)) := by
  let χC : Vec2 → ℂ := fun y ↦ (χ y : ℂ)
  let ξC : Vec2 → ℂ := fun y ↦ (ξ y : ℂ)
  have hinv_χ : χC = physFourierInv (physFourier χC) := by
    ext y
    exact (physFourierInv_physFourier (Complex.continuous_ofReal.comp hcχ) hiχ.ofReal hFχ y).symm
  have hinv_ξ : ξC x = physFourierInv (physFourier ξC) x :=
    (physFourierInv_physFourier (Complex.continuous_ofReal.comp hcξ) hiξ.ofReal hFξ x).symm
  have hp_χ : partialVec2 l χC x =
      ∫ k₁ : Vec2, Complex.I * (k₁ l : ℂ) * physFourier χC k₁ *
        Complex.exp (Complex.I * (⟪k₁, x⟫_ℝ : ℂ)) := by
    have hpd : partialVec2 l χC x = partialVec2 l (physFourierInv (physFourier χC)) x := by
      rw [← hinv_χ]
    rw [hpd, partialVec2_physFourierInv hFχ hFχ1 l x, physFourierInv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦ ?_)
    ring
  have hp_ξ : ξC x =
      ∫ k₂ : Vec2, physFourier ξC k₂ * Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ)) := by
    rw [hinv_ξ, physFourierInv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₂ ↦ ?_)
    ring
  have hprod : partialVec2 l χC x * ξC x =
      (∫ k₁ : Vec2, Complex.I * (k₁ l : ℂ) * physFourier χC k₁ *
          Complex.exp (Complex.I * (⟪k₁, x⟫_ℝ : ℂ))) *
        (∫ k₂ : Vec2, physFourier ξC k₂ * Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))) := by
    rw [hp_χ, hp_ξ]
  refine ⟨hprod, ?_⟩
  rw [hprod, ← integral_prod_mul, Measure.volume_eq_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- **Erratum L829 disproof**: the literal L829 (`eq:chixi_pseudo`) formula prints
`exp (i k₂ · x)` instead of `exp (i k₁ · x)` inside the `k₁`-integral; evaluated at any fixed
`k₂` (here `k₂ = 0`, `l = 0`, `x = (1, 0)`, `χ(y) = ξ(y) = exp(-‖y‖²)`), the literal formula
returns `0` while `(∂_{x₀} χ(x)) ξ(x) = -2 exp(-2) ≠ 0`. -/
theorem erratum_L829_chixi_pseudo_typo :
    let χ : Vec2 → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2)
    let ξ : Vec2 → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2)
    let x : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let k₂ : Vec2 := 0
    partialVec2 0 (fun y ↦ (χ y : ℂ)) x * (ξ x : ℂ) ≠
      (∫ k₁ : Vec2, Complex.I * (k₁ 0 : ℂ) *
          physFourier (fun y ↦ (χ y : ℂ)) k₁ *
          Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))) *
        (∫ k' : Vec2, physFourier (fun y ↦ (ξ y : ℂ)) k' *
          Complex.exp (Complex.I * (⟪k', x⟫_ℝ : ℂ))) := by
  intro χ ξ x k₂
  have hodd :
      (∫ k₁ : Vec2, Complex.I * (k₁ 0 : ℂ) *
          physFourier (fun y ↦ (χ y : ℂ)) k₁ *
          Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))) = 0 := by
    let f : Vec2 → ℂ := fun k₁ ↦ Complex.I * (k₁ 0 : ℂ) *
      physFourier (fun y ↦ (χ y : ℂ)) k₁ * Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))
    change ∫ k₁ : Vec2, f k₁ = 0
    have hneg : ∫ k₁ : Vec2, f (-k₁) = ∫ k₁ : Vec2, f k₁ :=
      MeasureTheory.integral_neg_eq_self f (volume : Measure Vec2)
    have hfn : (fun k₁ : Vec2 ↦ f (-k₁)) = fun k₁ ↦ -f k₁ := by
      ext k₁
      dsimp [f]
      rw [gaussian_physFourier, gaussian_physFourier, norm_neg]
      simp only [Complex.ofReal_neg]
      ring
    rw [hfn, integral_neg] at hneg
    have h2 : (2 : ℂ) * ∫ k₁ : Vec2, f k₁ = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hodd, zero_mul]
  have hder : HasFDerivAt (fun y : Vec2 ↦ (χ y : ℂ))
      ((-2 * Real.exp (-‖x‖ ^ 2) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ x))) x := by
    have hsq : HasFDerivAt (fun y : Vec2 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasFDerivAt_id x).norm_sq
    have hexp : HasFDerivAt (fun y : Vec2 ↦ Real.exp (-‖y‖ ^ 2))
        ((-2 * Real.exp (-‖x‖ ^ 2)) • innerSL ℝ x) x := by
      refine ((Real.hasDerivAt_exp (-‖x‖ ^ 2)).hasFDerivAt.comp x hsq.neg).congr_fderiv ?_
      ext v
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    refine (Complex.ofRealCLM.hasFDerivAt.comp x hexp).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hp0 : partialVec2 0 (fun y ↦ (χ y : ℂ)) x =
      (-2 * Real.exp (-1) : ℂ) := by
    rw [partialVec2_apply, hder.fderiv]
    have hx_norm : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp [x]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, hx_norm]
    have hxx : ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = 1 := by simp [x]
    rw [hxx]
    simp [Complex.ofReal_exp]
  rw [hp0]
  have hξx : (ξ x : ℂ) = (Real.exp (-1) : ℂ) := by
    dsimp [ξ]
    have hx_norm : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp [x]
    rw [hx_norm]
  rw [hξx]
  intro h0
  have hre : (-2 * Real.exp (-1) * Real.exp (-1) : ℝ) = 0 := by exact_mod_cast h0
  have hne : (0 : ℝ) < 2 * Real.exp (-1) * Real.exp (-1) := by positivity
  linarith

/-- Pointwise harmonic separation of `(∂_{x_l} χ) ξ` in physical space (`eq:chixi_new`). -/
theorem product_grad_envelope_pointwise (k₀ : Vec2) (ω₀ α β t : ℝ) (l : Fin 2)
    {A B : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x) :
    let χ : Vec2 → ℝ := fun y ↦
      ((1 / 2 : ℂ) * (A y * carrierPhase k₀ ω₀ α β y t +
        star (A y * carrierPhase k₀ ω₀ α β y t))).re
    let ξ : Vec2 → ℝ := fun y ↦
      ((1 / 2 : ℂ) * (B y * carrierPhase k₀ ω₀ α β y t +
        star (B y * carrierPhase k₀ ω₀ α β y t))).re
    let Ξ := carrierPhase k₀ ω₀ α β x t
    partialVec2 l (fun y ↦ (χ y : ℂ)) x * (ξ x : ℂ) =
      (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * B x * Ξ ^ 2 +
          star (shiftedPartial k₀ α l A x * B x * Ξ ^ 2)) +
        (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * star (B x) +
          star (shiftedPartial k₀ α l A x * star (B x))) := by
  intro χ ξ Ξ
  have hphase_deriv : ∀ y : Vec2, HasFDerivAt (fun z ↦ carrierPhase k₀ ω₀ α β z t)
      ((innerSL ℝ k₀).smulRight (Complex.I * (α : ℂ) * carrierPhase k₀ ω₀ α β y t)) y := by
    intro y
    have hinner : HasFDerivAt (fun z : Vec2 ↦ α * ⟪k₀, z⟫_ℝ - β * ω₀ * t)
        (α • innerSL ℝ k₀) y := by
      simpa using ((innerSL ℝ k₀).hasFDerivAt.const_mul α).sub_const (β * ω₀ * t)
    have harg : HasFDerivAt
        (fun z : Vec2 ↦ Complex.I * ((α * ⟪k₀, z⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))
        ((Complex.I • Complex.ofRealCLM).comp (α • innerSL ℝ k₀)) y := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp y hinner).const_smul Complex.I).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
      ring
    have hexp : HasFDerivAt
        (fun z : Vec2 ↦ Complex.exp (Complex.I * ((α * ⟪k₀, z⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))
        ((innerSL ℝ k₀).smulRight (Complex.I * (α : ℂ) * carrierPhase k₀ ω₀ α β y t)) y := by
      refine (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp y
        harg).congr_fderiv ?_
      ext v
      simp [carrierPhase_apply, smul_eq_mul, real_smul]
      ring
    have hfn :
        (fun z : Vec2 ↦ Complex.exp (Complex.I * ((α * ⟪k₀, z⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
        fun z ↦ carrierPhase k₀ ω₀ α β z t := by
      ext z; rw [carrierPhase_apply]
    rwa [← hfn]
  let g : Vec2 → ℂ := fun y ↦ A y * carrierPhase k₀ ω₀ α β y t
  have hg_eq : g = A * fun z ↦ carrierPhase k₀ ω₀ α β z t := rfl
  have hg_diff : DifferentiableAt ℝ g x :=
    hA.mul (hphase_deriv x).differentiableAt
  have hg_mul := (hA.hasFDerivAt.mul (hphase_deriv x)).fderiv
  have hpg : partialVec2 l g x = shiftedPartial k₀ α l A x * Ξ := by
    rw [partialVec2_apply, hg_eq, hg_mul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ]
    have hkx : ⟪k₀, EuclideanSpace.single l (1 : ℝ)⟫_ℝ = k₀ l := by
      simp [EuclideanSpace.inner_single_right]
    rw [hkx, shiftedPartial_apply, partialVec2_apply]
    simp only [Ξ, smul_eq_mul, real_smul]
    push_cast
    ring
  have hstar_g : partialVec2 l (fun y ↦ star (g y)) x = star (partialVec2 l g x) := by
    have hs := (Complex.conjCLE.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    rw [partialVec2_apply, partialVec2_apply]
    have hfn : (fun y ↦ star (g y)) = Complex.conjCLE ∘ g := rfl
    rw [hfn, hs]
    simp
  have hre_half : ∀ z : ℂ, ((((1 / 2 : ℂ) * (z + star z)).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (z + star z) := by
    intro z
    apply Complex.ext
    · simp
    · simp [Complex.mul_im, Complex.add_im]
  have hχ_eq : (fun y ↦ (χ y : ℂ)) = fun y ↦ (1 / 2 : ℂ) * (g y + star (g y)) := by
    ext y
    exact hre_half (g y)
  have hξ_eq : (ξ x : ℂ) = (1 / 2 : ℂ) * (B x * Ξ + star (B x * Ξ)) :=
    hre_half (B x * Ξ)
  have hp_χ : partialVec2 l (fun y ↦ (χ y : ℂ)) x =
      (1 / 2 : ℂ) * (shiftedPartial k₀ α l A x * Ξ + star (shiftedPartial k₀ α l A x * Ξ)) := by
    rw [hχ_eq]
    have hsum : HasFDerivAt (fun y ↦ (1 / 2 : ℂ) * (g y + star (g y)))
        ((1 / 2 : ℂ) • (fderiv ℝ g x + fderiv ℝ (fun y ↦ star (g y)) x)) x := by
      have hsg : DifferentiableAt ℝ (fun y ↦ star (g y)) x :=
        (Complex.conjCLE.hasFDerivAt.comp x hg_diff.hasFDerivAt).differentiableAt
      exact (hg_diff.hasFDerivAt.add hsg.hasFDerivAt).const_smul (1 / 2 : ℂ)
    rw [partialVec2_apply, hsum.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul]
    rw [← partialVec2_apply, ← partialVec2_apply, hstar_g, hpg]
  rw [hp_χ, hξ_eq]
  set U : ℂ := shiftedPartial k₀ α l A x
  have hΞ : Ξ * star Ξ = 1 := carrierPhase_mul_star k₀ ω₀ α β x t
  have hterm : (U * Ξ + star (U * Ξ)) * (B x * Ξ + star (B x * Ξ)) =
      (U * B x * Ξ ^ 2 + star (U * B x * Ξ ^ 2)) +
        (U * star (B x) + star (U * star (B x))) := by
    simp only [star_mul, star_star, star_pow]
    linear_combination (U * star (B x) + star U * B x) * hΞ
  have h4 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  rw [mul_assoc (1 / 2 : ℂ), mul_left_comm (U * Ξ + star (U * Ξ)) (1 / 2 : ℂ),
    ← mul_assoc (1 / 2 : ℂ), h4, hterm, mul_add]

/-- Full equivalence between `eq:chixi_fft`, `eq:chixi_fft+`, and `eq:chixi_new` via the
four-quarter half-plane decomposition on `Vec2 × Vec2` (`sub:3methods`). -/
theorem product_grad_quarter_integral {k₀ : Vec2} (hk₀ : k₀ ≠ 0) (ω₀ α β : ℝ)
    {χ ξ : Vec2 → ℝ} (hcχ : Continuous χ) (hiχ : Integrable χ)
    (hFχ : Integrable (physFourier (fun y ↦ (χ y : ℂ))))
    (hFχ1 : Integrable fun k : Vec2 ↦ ‖k‖ * ‖physFourier (fun y ↦ (χ y : ℂ)) k‖)
    (hcξ : Continuous ξ) (hiξ : Integrable ξ)
    (hFξ : Integrable (physFourier (fun y ↦ (ξ y : ℂ))))
    (l : Fin 2) (t : ℝ) (x : Vec2) :
    let χC : Vec2 → ℂ := fun y ↦ (χ y : ℂ)
    let ξC : Vec2 → ℂ := fun y ↦ (ξ y : ℂ)
    let gχ := physFourier χC
    let gξ := physFourier ξC
    let Γ₁ : Set Vec2 := posHalfPlane k₀ 0
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let A := envTransform k₀ ω₀ α β 1 χC t
    let B := envTransform k₀ ω₀ α β 1 ξC t
    (∫ p : Vec2 × Vec2, Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
        Complex.exp (Complex.I * (⟪p.1 + p.2, x⟫_ℝ : ℂ))) =
      (Ξ ^ 2 *
          (∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
            Complex.exp (Complex.I * (⟪p.1 - α • k₀ + p.2 - α • k₀, x⟫_ℝ : ℂ) +
              2 * Complex.I * ((β * ω₀ * t : ℝ) : ℂ))) +
        star (Ξ ^ 2 *
          (∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
            Complex.exp (Complex.I * (⟪p.1 - α • k₀ + p.2 - α • k₀, x⟫_ℝ : ℂ) +
              2 * Complex.I * ((β * ω₀ * t : ℝ) : ℂ))))) +
      ((∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * star (gξ p.2) *
          Complex.exp (Complex.I * (⟪p.1 - α • k₀, x⟫_ℝ : ℂ) -
            Complex.I * (⟪p.2 - α • k₀, x⟫_ℝ : ℂ))) +
        star (∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * star (gξ p.2) *
          Complex.exp (Complex.I * (⟪p.1 - α • k₀, x⟫_ℝ : ℂ) -
            Complex.I * (⟪p.2 - α • k₀, x⟫_ℝ : ℂ)))) ∧
    partialVec2 l χC x * ξC x =
      (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * B x * Ξ ^ 2 +
          star (shiftedPartial k₀ α l A x * B x * Ξ ^ 2)) +
        (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * star (B x) +
          star (shiftedPartial k₀ α l A x * star (B x))) := by
  intro χC ξC gχ gξ Γ₁ Ξ A B
  have h1 := product_grad_pseudo_corrected hcχ hiχ hFχ hFχ1 hcξ hiξ hFξ l x
  let f₁ : Vec2 → ℂ := fun k ↦ Complex.I * (k l : ℂ) * gχ k *
    Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))
  let f₂ : Vec2 → ℂ := fun k ↦ gξ k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))
  have hexp_norm : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [Complex.norm_exp]
    simp
  have hf₁_int : Integrable f₁ := by
    have hbase := integrable_coord_mul_of_norm hFχ hFχ1 l
    refine hbase.norm.mono' ?_ ?_
    · exact hbase.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with k
      dsimp only [f₁]
      rw [norm_mul, hexp_norm, mul_one]
  have hf₂_int : Integrable f₂ := by
    refine hFξ.norm.mono' ?_ ?_
    · exact hFξ.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with k
      dsimp only [f₂]
      rw [norm_mul, hexp_norm, mul_one]
  let I₁ : ℂ := ∫ k in Γ₁, f₁ k
  let I₂ : ℂ := ∫ k in Γ₁, f₂ k
  have hf₁_neg : (∫ k in {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}, f₁ k) = star I₁ := by
    rw [setIntegral_neg_halfPlane k₀ f₁, Complex.star_def, ← integral_conj]
    refine setIntegral_congr_fun (measurableSet_posHalfPlane k₀ 0) fun k _ ↦ ?_
    dsimp [f₁, gχ, χC]
    rw [starRingEnd_apply, star_mul, star_mul, star_mul, physFourier_conj_neg χ k]
    have hexp : star (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * (⟪-k, x⟫_ℝ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_neg_left, Complex.ofReal_neg]
      ring_nf
    rw [hexp]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hf₂_neg : (∫ k in {k : Vec2 | ⟪k, k₀⟫_ℝ < 0}, f₂ k) = star I₂ := by
    rw [setIntegral_neg_halfPlane k₀ f₂, Complex.star_def, ← integral_conj]
    refine setIntegral_congr_fun (measurableSet_posHalfPlane k₀ 0) fun k _ ↦ ?_
    dsimp [f₂, gξ, ξC]
    rw [starRingEnd_apply, star_mul, physFourier_conj_neg ξ k]
    have hexp : star (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * (⟪-k, x⟫_ℝ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_neg_left, Complex.ofReal_neg]
      ring_nf
    rw [hexp]
    ring
  have hI₁_eq : (∫ k₁ : Vec2, f₁ k₁) = I₁ + star I₁ := by
    rw [half_plane_integral_split hk₀ hf₁_int, hf₁_neg]
  have hI₂_eq : (∫ k₂ : Vec2, f₂ k₂) = I₂ + star I₂ := by
    rw [half_plane_integral_split hk₀ hf₂_int, hf₂_neg]
  have hterm1 :
      I₁ * I₂ =
        Ξ ^ 2 *
          (∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
            Complex.exp (Complex.I * (⟪p.1 - α • k₀ + p.2 - α • k₀, x⟫_ℝ : ℂ) +
              2 * Complex.I * ((β * ω₀ * t : ℝ) : ℂ))) := by
    dsimp [I₁, I₂]
    rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, ← integral_const_mul]
    refine setIntegral_congr_fun ((measurableSet_posHalfPlane k₀ 0).prod
      (measurableSet_posHalfPlane k₀ 0)) fun p _ ↦ ?_
    dsimp [f₁, f₂, Ξ]
    rw [carrierPhase_apply, ← Complex.exp_nat_mul]
    have harg :
        Complex.I * (⟪p.1, x⟫_ℝ : ℂ) + Complex.I * (⟪p.2, x⟫_ℝ : ℂ) =
          (2 : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)) +
            (Complex.I * (⟪p.1 - α • k₀ + p.2 - α • k₀, x⟫_ℝ : ℂ) +
              2 * Complex.I * ((β * ω₀ * t : ℝ) : ℂ)) := by
      simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      push_cast
      ring
    calc
      Complex.I * (p.1 l : ℂ) * gχ p.1 * Complex.exp (Complex.I * (⟪p.1, x⟫_ℝ : ℂ)) *
          (gξ p.2 * Complex.exp (Complex.I * (⟪p.2, x⟫_ℝ : ℂ)))
          = Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
              (Complex.exp (Complex.I * (⟪p.1, x⟫_ℝ : ℂ)) *
                Complex.exp (Complex.I * (⟪p.2, x⟫_ℝ : ℂ))) := by ring
      _ = Complex.I * (p.1 l : ℂ) * gχ p.1 * gξ p.2 *
            (Complex.exp ((2 : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (⟪p.1 - α • k₀ + p.2 - α • k₀, x⟫_ℝ : ℂ) +
                2 * Complex.I * ((β * ω₀ * t : ℝ) : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add, harg]
      _ = _ := by simp only [Nat.cast_ofNat]; ring
  have hterm2 :
      I₁ * star I₂ =
        ∫ p in Γ₁ ×ˢ Γ₁, Complex.I * (p.1 l : ℂ) * gχ p.1 * star (gξ p.2) *
          Complex.exp (Complex.I * (⟪p.1 - α • k₀, x⟫_ℝ : ℂ) -
            Complex.I * (⟪p.2 - α • k₀, x⟫_ℝ : ℂ)) := by
    have hI₂s : star I₂ =
        ∫ k₂ in Γ₁, star (gξ k₂) * Complex.exp (-Complex.I * (⟪k₂, x⟫_ℝ : ℂ)) := by
      rw [Complex.star_def, ← integral_conj]
      refine setIntegral_congr_fun (measurableSet_posHalfPlane k₀ 0) fun k₂ _ ↦ ?_
      dsimp [f₂]
      rw [starRingEnd_apply, star_mul]
      have hexp : star (Complex.exp (Complex.I * (⟪k₂, x⟫_ℝ : ℂ))) =
          Complex.exp (-Complex.I * (⟪k₂, x⟫_ℝ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hexp, Complex.star_def]
      ring
    rw [hI₂s]
    dsimp [I₁]
    rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod]
    refine setIntegral_congr_fun ((measurableSet_posHalfPlane k₀ 0).prod
      (measurableSet_posHalfPlane k₀ 0)) fun p _ ↦ ?_
    dsimp [f₁]
    have harg :
        Complex.I * (⟪p.1, x⟫_ℝ : ℂ) + -Complex.I * (⟪p.2, x⟫_ℝ : ℂ) =
          Complex.I * (⟪p.1 - α • k₀, x⟫_ℝ : ℂ) - Complex.I * (⟪p.2 - α • k₀, x⟫_ℝ : ℂ) := by
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      push_cast
      ring
    calc
      Complex.I * (p.1 l : ℂ) * gχ p.1 * Complex.exp (Complex.I * (⟪p.1, x⟫_ℝ : ℂ)) *
          (star (gξ p.2) * Complex.exp (-Complex.I * (⟪p.2, x⟫_ℝ : ℂ)))
          = Complex.I * (p.1 l : ℂ) * gχ p.1 * star (gξ p.2) *
              (Complex.exp (Complex.I * (⟪p.1, x⟫_ℝ : ℂ)) *
                Complex.exp (-Complex.I * (⟪p.2, x⟫_ℝ : ℂ))) := by ring
      _ = Complex.I * (p.1 l : ℂ) * gχ p.1 * star (gξ p.2) *
            Complex.exp (Complex.I * (⟪p.1 - α • k₀, x⟫_ℝ : ℂ) -
              Complex.I * (⟪p.2 - α • k₀, x⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add, harg]
  constructor
  · rw [← h1.2, h1.1]
    change (∫ k₁ : Vec2, f₁ k₁) * (∫ k₂ : Vec2, f₂ k₂) = _
    rw [hI₁_eq, hI₂_eq, ← hterm1, ← hterm2]
    simp only [star_mul, star_star]
    ring
  · have hexp_norm :
        ‖Complex.exp (Complex.I * ((1 : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))‖ = 1 := by
      simp [Complex.norm_exp]
    have hE_int : Integrable (envSpectrum k₀ ω₀ α β 1 χC t) := by
      have hs := (hFχ.comp_add_right (α • k₀)).norm.const_mul 2
      refine hs.mono' ?_ ?_
      · have hm : AEStronglyMeasurable
            (fun k : Vec2 ↦ (2 : ℂ) * (heaviside ⟪k + α • k₀, k₀⟫_ℝ : ℂ)) volume :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((measurable_heaviside_inner k₀ (α • k₀)).aestronglyMeasurable (μ := volume))).const_mul
            (2 : ℂ)
        have hfun : envSpectrum k₀ ω₀ α β 1 χC t = fun k ↦
            (2 : ℂ) * (heaviside ⟪k + α • k₀, k₀⟫_ℝ : ℂ) * gχ (k + α • k₀) *
              Complex.exp (Complex.I * ((1 : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
          funext k
          simp only [envSpectrum_apply, Nat.cast_one, one_smul]
          rfl
        rw [hfun]
        exact (hm.mul (hFχ.comp_add_right (α • k₀)).1).mul_const _
      · filter_upwards with k
        rw [envSpectrum_apply]
        simp only [Nat.cast_one, one_smul]
        rw [norm_mul, norm_mul, hexp_norm, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        have hh : |heaviside ⟪k + α • k₀, k₀⟫_ℝ| ≤ 1 := abs_heaviside_le_one _
        calc
          2 * |heaviside ⟪k + α • k₀, k₀⟫_ℝ| * ‖gχ (k + α • k₀)‖
              ≤ 2 * 1 * ‖gχ (k + α • k₀)‖ := by gcongr
          _ = 2 * ‖gχ (k + α • k₀)‖ := by ring
    have hE1_int : Integrable fun k : Vec2 ↦ ‖k‖ * ‖envSpectrum k₀ ω₀ α β 1 χC t k‖ := by
      let b : Vec2 → ℝ := fun k ↦
        2 * (‖k + α • k₀‖ * ‖gχ (k + α • k₀)‖ + ‖α • k₀‖ * ‖gχ (k + α • k₀)‖)
      have hb_int : Integrable b :=
        ((hFχ1.comp_add_right (α • k₀)).add
          ((hFχ.norm.comp_add_right (α • k₀)).const_mul ‖α • k₀‖)).const_mul 2
      refine hb_int.mono' (continuous_norm.aestronglyMeasurable.mul hE_int.norm.1) ?_
      filter_upwards with k
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), envSpectrum_apply]
      simp only [Nat.cast_one, one_smul]
      rw [norm_mul, norm_mul, hexp_norm, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have hh : |heaviside ⟪k + α • k₀, k₀⟫_ℝ| ≤ 1 := abs_heaviside_le_one _
      have hk_le : ‖k‖ ≤ ‖k + α • k₀‖ + ‖α • k₀‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (k + α • k₀) (α • k₀)
      have hE_le : 2 * |heaviside ⟪k + α • k₀, k₀⟫_ℝ| * ‖gχ (k + α • k₀)‖ ≤
          2 * ‖gχ (k + α • k₀)‖ := by
        calc
          2 * |heaviside ⟪k + α • k₀, k₀⟫_ℝ| * ‖gχ (k + α • k₀)‖
              ≤ 2 * 1 * ‖gχ (k + α • k₀)‖ := by gcongr
          _ = 2 * ‖gχ (k + α • k₀)‖ := by ring
      calc
        ‖k‖ * (2 * |heaviside ⟪k + α • k₀, k₀⟫_ℝ| * ‖gχ (k + α • k₀)‖)
            ≤ (‖k + α • k₀‖ + ‖α • k₀‖) * (2 * ‖gχ (k + α • k₀)‖) := by gcongr
        _ = b k := by dsimp [b]; ring
    have hA_diff : DifferentiableAt ℝ A x := by
      have hfn : A = physFourierInv (envSpectrum k₀ ω₀ α β 1 χC t) := by
        ext y; dsimp [A]; rw [envTransform_apply]
      rw [hfn]
      exact differentiableAt_physFourierInv hE_int hE1_int x
    have hpt := product_grad_envelope_pointwise k₀ ω₀ α β t l (B := B) hA_diff
    have hχ_rec : (fun y : Vec2 ↦
        ((1 / 2 : ℂ) * (A y * carrierPhase k₀ ω₀ α β y t +
          star (A y * carrierPhase k₀ ω₀ α β y t))).re) = χ := by
      ext y
      have hrec :=
        (congrArg Complex.re (envTransform_reconstruct hk₀ ω₀ α β 1 hcχ hiχ hFχ t y)).symm
      simp only [Complex.ofReal_re, pow_one] at hrec
      exact hrec
    have hξ_rec : (fun y : Vec2 ↦
        ((1 / 2 : ℂ) * (B y * carrierPhase k₀ ω₀ α β y t +
          star (B y * carrierPhase k₀ ω₀ α β y t))).re) = ξ := by
      ext y
      have hrec :=
        (congrArg Complex.re (envTransform_reconstruct hk₀ ω₀ α β 1 hcξ hiξ hFξ t y)).symm
      simp only [Complex.ofReal_re, pow_one] at hrec
      exact hrec
    rw [hχ_rec, hξ_rec] at hpt
    exact hpt

end

end Papers.arxiv_2303_09276
