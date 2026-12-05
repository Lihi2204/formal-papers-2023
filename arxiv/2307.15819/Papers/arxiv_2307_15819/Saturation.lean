module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Hermite Density and Lie-Algebraic Saturation in Sobolev Spaces

This module formalizes Section 5 ("Saturation") of `arXiv:2307.15819` on
`\mathbb{R}^N`, proving that the multivariate Hermite functions span a dense subspace of
`H^s(\mathbb{R}^N, \mathbb{R})` for `s \ge 0` and that the iterated momentum-bracket saturation
space `\mathcal{H}_\infty = \bigcup_{j=0}^\infty \mathcal{H}_j` generated from `i h_{\vec{0}}`
is dense in the purely imaginary Sobolev space `H^s(\mathbb{R}^N, i\mathbb{R})` for `s \ge 0`.

## Main declarations

* `Papers.«arxiv-2307.15819».hermiteMultiRealSobolev`: the `N`-dimensional Hermite function
  `h_{\vec{n}}` embedded in `RealStateSpace N s = H^s(\mathbb{R}^N, \mathbb{R})`.
* `Papers.«arxiv-2307.15819».dense_span_hermiteMultiReal`: Lemma 5.1 (`lem:density2`), showing
  `Submodule.topologicalClosure (Submodule.span ℝ (Set.range (hermiteMultiRealSobolev N s))) = ⊤`
  for every `s \ge 0`.
* `Papers.«arxiv-2307.15819».schwartzMomentumOp`,
  `Papers.«arxiv-2307.15819».schwartzSaturationSubspace`,
  `Papers.«arxiv-2307.15819».saturationSubspace`, and
  `Papers.«arxiv-2307.15819».saturationUnion`: the momentum operators on Schwartz space, the
  saturation filtration `\mathcal{H}_j`, and the saturation space
  `\mathcal{H}_\infty = \bigsqcup_{j=0}^\infty \mathcal{H}_j` in `StateSpace N s`
  (eqs. (5.2)–(5.3)).
* `Papers.«arxiv-2307.15819».dense_saturationUnion`: Lemma 5.2 (`lem:density`), proving that
  every purely imaginary state `\psi \in H^s(\mathbb{R}^N, i\mathbb{R})` (`s \ge 0`) lies in the
  topological closure of `saturationUnion N s`.

## Source correspondence

* Section 5 (`sec:saturation`):
  - `hermiteMultiRealSobolev` (`def:hermite`, multivariate product).
  - `dense_span_hermiteMultiReal`: Lemma 5.1 (`lem:density2`).
  - `saturationSubspace`, `saturationUnion`: eqs. (5.2)–(5.3)
    (`\mathcal{H}_j`, `\mathcal{H}_\infty`).
  - `dense_saturationUnion`: Lemma 5.2 (`lem:density`).

## Formalization notes

* In the proof of Lemma 5.1 (`lem:density2`, line 595 of `revised_ale_2.tex`), the weight is
  written `(1 + |\lambda|^{s/2})` rather than `(1 + |\lambda|^2)^{s/2}` (or `(1 + |\lambda|)^s`),
  and the Fourier transform of the unscaled Hermite function `h_{\vec{n}}` carries a `(2\pi)`
  scaling factor under the `e^{-2\pi i x \cdot \xi}` convention (`\widehat{h}_{\vec{n}}(\xi) =
  (2\pi)^{N/4} (-i)^{|\vec{n}|} \Phi_{\vec{n}}(\sqrt{2\pi}\,\xi)`). The statement of Lemma 5.1
  and the weighted `L^2` completeness argument are completely unaffected and formalized with
  exact Bessel weights `(1 + \|\xi\|^2)^{s/2}`.
-/

public section

noncomputable section

open scoped SchwartzMap InnerProductSpace FourierTransform ENNReal LineDeriv Pointwise
open MeasureTheory Set Filter

namespace Papers.arxiv_2307_15819

private lemma imagOfRealState_def' {N : ℕ} (s : ℝ) (φ : RealStateSpace N s) :
    imagOfRealState s φ = Complex.I • φ.1 :=
  rfl

private lemma hermiteMulti_def' (N : ℕ) (n : Fin N → ℕ) (x : Space N) :
    hermiteMulti N n x = ∏ j : Fin N, TauCeti.hermiteFunction (n j) (x j) :=
  rfl

private lemma hermiteMultiSobolev_def' (N : ℕ) (s : ℝ) (n : Fin N → ℕ) :
    hermiteMultiSobolev N s n =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (hermiteMultiSchwartz N n) :=
  rfl

/-! ### Real-Valued Multivariate Hermite Functions in `RealStateSpace` -/

/-- The `N`-dimensional Hermite function `h_{\vec{n}}` embedded in the real Sobolev space
`RealStateSpace N s = H^s(\mathbb{R}^N, \mathbb{R})`. -/
@[expose] def hermiteMultiRealSobolev (N : ℕ) (s : ℝ) (n : Fin N → ℕ) : RealStateSpace N s :=
  ProbabilityTheory.realSchwartzToRealBesselCLM s (hermiteMultiRealSchwartz N n)

@[simp]
theorem val_hermiteMultiRealSobolev (N : ℕ) (s : ℝ) (n : Fin N → ℕ) :
    (hermiteMultiRealSobolev N s n).1 = hermiteMultiSobolev N s n := by
  rw [hermiteMultiRealSobolev, ProbabilityTheory.realSchwartzToRealBesselCLM_def,
    hermiteMultiSobolev_def']
  congr 1
  ext x
  simp

@[simp]
theorem imagOfRealState_hermiteMultiRealSobolev (N : ℕ) (s : ℝ) (n : Fin N → ℕ) :
    imagOfRealState s (hermiteMultiRealSobolev N s n) = Complex.I • hermiteMultiSobolev N s n := by
  rw [imagOfRealState_def', val_hermiteMultiRealSobolev]

/-! ### Fourier Transform and Weighted `L²` Completeness (Lemma 5.1) -/

private lemma fourier_hermiteFunction_eq (m : ℕ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (TauCeti.hermiteFunction m t : ℂ)) ξ =
      (Real.sqrt (Real.sqrt (2 * Real.pi)) : ℂ) * (-Complex.I) ^ m *
        (TauCeti.twoPiHermiteFunction m (Real.sqrt (2 * Real.pi) * ξ) : ℂ) := by
  let c : ℝ := Real.sqrt (2 * Real.pi)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hf := congrFun (TauCeti.fourier_twoPiHermiteFunction m) (c * ξ)
  rw [Real.fourier_eq] at hf
  have hrew : (∫ y : ℝ, Real.fourierChar (-inner ℝ y (c * ξ)) •
      (TauCeti.twoPiHermiteFunction m y : ℂ)) =
      (Real.sqrt c : ℂ) * ((c⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, Real.fourierChar (-inner ℝ t ξ) • (TauCeti.hermiteFunction m t : ℂ) := by
    have h1 := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t ξ) • (TauCeti.hermiteFunction m t : ℂ)) c
    rw [abs_of_pos (inv_pos.mpr hc), Complex.real_smul] at h1
    have h2 : (fun y : ℝ ↦ Real.fourierChar (-inner ℝ y (c * ξ)) •
        (TauCeti.twoPiHermiteFunction m y : ℂ)) =
        fun y : ℝ ↦ (Real.sqrt c : ℂ) *
          (Real.fourierChar (-inner ℝ (c * y) ξ) • (TauCeti.hermiteFunction m (c * y) : ℂ)) := by
      funext y
      rw [TauCeti.twoPiHermiteFunction_def]
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
      have harg : -(c * ξ * y) = -(ξ * (c * y)) := by ring
      rw [harg]
      dsimp only [c]
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [h2, integral_const_mul, h1]
    ring
  rw [hrew, ← Real.fourier_eq] at hf
  have hcsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have hmul : (Real.sqrt c : ℂ) *
      ((Real.sqrt c : ℂ) * ((c⁻¹ : ℝ) : ℂ) *
        𝓕 (fun t : ℝ ↦ (TauCeti.hermiteFunction m t : ℂ)) ξ) =
      𝓕 (fun t : ℝ ↦ (TauCeti.hermiteFunction m t : ℂ)) ξ := by
    rw [← mul_assoc, ← mul_assoc, hcsq, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]
  rw [← hmul, hf]
  dsimp only [c]
  ring

private lemma fourier_hermiteMultiSchwartz_eq (N : ℕ) (n : Fin N → ℕ) (ξ : Space N) :
    𝓕 (hermiteMultiSchwartz N n) ξ =
      (Real.sqrt (Real.sqrt (2 * Real.pi)) : ℂ) ^ N * (-Complex.I) ^ (∑ j : Fin N, n j) *
        ∏ j : Fin N, (TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)
  have hrew : (∫ x : Space N, Real.fourierChar (-inner ℝ x ξ) • hermiteMultiSchwartz N n x) =
      ∫ y : Fin N → ℝ,
        ∏ j : Fin N,
          (Real.fourierChar (-(y j * ξ j)) • (TauCeti.hermiteFunction (n j) (y j) : ℂ)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [MeasurableEquiv.toLp_symm_apply, hermiteMultiSchwartz_apply,
      hermiteMulti_def', PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_prod]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    rw [mul_comm (ξ.ofLp j) (y.ofLp j)]
  have hprod_int := integral_fintype_prod_eq_prod (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
    (fun j t ↦ Real.fourierChar (-(t * ξ j)) • (TauCeti.hermiteFunction (n j) t : ℂ))
  have hvol_pi :
      (volume : Measure (Fin N → ℝ)) = Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ) := rfl
  rw [hrew, hvol_pi, hprod_int]
  have hfac : ∀ j : Fin N,
      (∫ t : ℝ, Real.fourierChar (-(t * ξ j)) • (TauCeti.hermiteFunction (n j) t : ℂ)) =
        (Real.sqrt (Real.sqrt (2 * Real.pi)) : ℂ) * (-Complex.I) ^ (n j) *
          (TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j) : ℂ) := by
    intro j
    have h1 : ∀ t : ℝ, Real.fourierChar (-(t * ξ j)) =
        Real.fourierChar (-inner ℝ t (ξ j)) := by
      intro t
      congr 1
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [h1]
    rw [← Real.fourier_eq, fourier_hermiteFunction_eq]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

private lemma fourier_toLp_hermiteMultiSobolev (N : ℕ) (s : ℝ) (n : Fin N → ℕ) :
    (𝓕 (hermiteMultiSobolev N s n).toLp : Lp ℂ 2 (volume : Measure (Space N))) =ᵐ[volume]
      fun ξ : Space N ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 (hermiteMultiSchwartz N n) ξ := by
  let w : Space N → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  let u : 𝓢(Space N, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ w (hermiteMultiSchwartz N n)
  have h1 : (hermiteMultiSobolev N s n).toLp = u.toLp 2 volume := by
    rw [hermiteMultiSobolev_def', SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  rw [h1, SchwartzMap.toLp_fourier_eq]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 u) 2 volume] with ξ hξ
  rw [hξ]
  dsimp only [u]
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]

private lemma integral_even_or_odd_mul_fourier_real (N : ℕ) (s : ℝ) (f : RealStateSpace N s)
    {h : Space N → ℝ} (hh : MemLp (fun ξ : Space N ↦ (h ξ : ℂ)) 2 volume)
    (k : ℕ) (hpar : ∀ ξ : Space N, h (-ξ) = (-1 : ℝ) ^ k * h ξ) :
    (∫ ξ : Space N, (h ξ : ℂ) * (𝓕 f.1.toLp : Lp ℂ 2 (volume : Measure (Space N))) ξ) =
      (-1 : ℂ) ^ k *
        star (∫ ξ : Space N, (h ξ : ℂ) * (𝓕 f.1.toLp : Lp ℂ 2 (volume : Measure (Space N))) ξ) := by
  let hLp : Lp ℂ 2 (volume : Measure (Space N)) := hh.toLp _
  have hinner_eq : ∀ u : Lp ℂ 2 (volume : Measure (Space N)),
      (∫ ξ : Space N, (h ξ : ℂ) * (𝓕 u : Lp ℂ 2 (volume : Measure (Space N))) ξ) =
        inner ℂ hLp (𝓕 u) := by
    intro u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, mul_comm]
    simp
  rw [hinner_eq f.1.toLp]
  let lhs : RealStateSpace N 0 → ℂ := fun u ↦ inner ℂ hLp (𝓕 u.1.toLp)
  let rhs : RealStateSpace N 0 → ℂ := fun u ↦ (-1 : ℂ) ^ k * star (inner ℂ hLp (𝓕 u.1.toLp))
  have hlhs_cont : Continuous lhs := by
    have h2 : (fun u : RealStateSpace N 0 ↦ 𝓕 u.1.toLp) =
        ⇑(Lp.fourierTransformₗᵢ (Space N) ℂ) ∘
          ⇑(BesselPotentialSpace.toLpₗᵢ (Space N) ℂ 0 2) ∘ Subtype.val := by
      funext u
      simp only [Function.comp_apply, BesselPotentialSpace.toLpₗᵢ_apply]
      rfl
    have h1 : Continuous fun u : RealStateSpace N 0 ↦ 𝓕 u.1.toLp := by
      rw [h2]
      exact (Lp.fourierTransformₗᵢ (Space N) ℂ).continuous.comp
        ((BesselPotentialSpace.toLpₗᵢ (Space N) ℂ 0 2).continuous.comp continuous_subtype_val)
    exact continuous_const.inner h1
  have hrhs_cont : Continuous rhs :=
    continuous_const.mul (continuous_star.comp hlhs_cont)
  have hdense := ProbabilityTheory.denseRange_realSchwartzToRealBesselCLM (E := Space N) 0
  have hagree : ∀ φ : 𝓢(Space N, ℝ),
      lhs (ProbabilityTheory.realSchwartzToRealBesselCLM 0 φ) =
        rhs (ProbabilityTheory.realSchwartzToRealBesselCLM 0 φ) := by
    intro φ
    let φC : 𝓢(Space N, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
    have htoLp : (ProbabilityTheory.realSchwartzToRealBesselCLM 0 φ).1.toLp = φC.toLp 2 volume := by
      rw [ProbabilityTheory.realSchwartzToRealBesselCLM_def,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    dsimp only [lhs, rhs]
    rw [htoLp, ← hinner_eq (φC.toLp 2 volume), SchwartzMap.toLp_fourier_eq φC]
    have hint_eq :
        (∫ ξ : Space N,
          (h ξ : ℂ) * ((𝓕 φC).toLp 2 volume) ξ) =
        ∫ ξ : Space N, (h ξ : ℂ) * 𝓕 φC ξ := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕 φC) 2 volume] with ξ hξ
      rw [hξ]
    rw [hint_eq]
    nth_rw 1 [← integral_neg_eq_self]
    have hneg_integrand : ∀ ξ : Space N,
        (h (-ξ) : ℂ) * 𝓕 φC (-ξ) = (-1 : ℂ) ^ k * star ((h ξ : ℂ) * 𝓕 φC ξ) := by
      intro ξ
      rw [hpar ξ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      have hconj : 𝓕 φC (-ξ) = star (𝓕 φC ξ) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def,
          ← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [φC, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Circle.smul_def,
          Real.fourierChar_apply, smul_eq_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
          Complex.conj_I, inner_neg_right]
        push_cast
        ring
      rw [hconj, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hneg_integrand, Complex.star_def, integral_const_mul, integral_conj]
  let u₀ : RealStateSpace N 0 :=
    ⟨(BesselPotentialSpace.toLpₗᵢ (Space N) ℂ 0 2).symm f.1.toLp, by
      rw [ProbabilityTheory.mem_realBesselSubmodule_iff,
        ProbabilityTheory.isRealBesselPotential_iff,
        ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
      exact (ProbabilityTheory.isRealBesselPotential_iff f.1).mp
        (ProbabilityTheory.mem_realBesselSubmodule_iff.mp f.2)⟩
  have hu₀_toLp : u₀.1.toLp = f.1.toLp := by
    change ((BesselPotentialSpace.toLpₗᵢ (Space N) ℂ 0 2).symm f.1.toLp).toLp = f.1.toLp
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  have hfun : lhs = rhs := hdense.equalizer hlhs_cont hrhs_cont (funext hagree)
  have hres := congrFun hfun u₀
  dsimp only [lhs, rhs] at hres
  rwa [hu₀_toLp] at hres

private lemma one_add_sum_le_prod_one_add {ι : Type*} (S : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    1 + ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 + a i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j S)
      have hS0 : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have ih' := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      nlinarith

private lemma exp_moment_sobolevGaussianWeight {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ ↦ Real.exp (a * |t|))
      (volume.withDensity fun t ↦
        ENNReal.ofReal ((1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2)))) := by
  let δ : ℝ := min 1 (Real.pi / (s + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos Real.pi_pos (by linarith))
  have hδ_mul : s * δ ≤ Real.pi := by
    calc s * δ ≤ (s + 1) * (Real.pi / (s + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = Real.pi := mul_div_cancel₀ _ (by linarith)
  refine ⟨1, zero_lt_one, ?_⟩
  have hdom := (TauCeti.integrable_exp_mul_abs_gaussianWeight Real.pi_pos 1).const_mul (δ ^ (-s))
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hdom ⊢
  have hw_nonneg : ∀ t : ℝ, 0 ≤ (1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2)) :=
    fun t ↦ by positivity
  have hdom' : Integrable
      (fun t : ℝ ↦ Real.exp (-(Real.pi * t ^ 2)) * (δ ^ (-s) * Real.exp (1 * |t|))) volume := by
    refine hdom.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hlhs_eq :
      (fun t : ℝ ↦
        (ENNReal.ofReal ((1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2)))).toReal •
          Real.exp (1 * |t|)) =
      fun t : ℝ ↦
        ((1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2))) * Real.exp (1 * |t|) := by
    funext t
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg t)]
  rw [hlhs_eq]
  refine hdom'.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1t : 1 + t ^ 2 ≤ δ⁻¹ * Real.exp (δ * t ^ 2) := by
    have hexp : δ * (1 + t ^ 2) ≤ Real.exp (δ * t ^ 2) := by
      have h1 : δ * t ^ 2 + 1 ≤ Real.exp (δ * t ^ 2) := Real.add_one_le_exp (δ * t ^ 2)
      nlinarith [sq_nonneg t, min_le_left (1 : ℝ) (Real.pi / (s + 1))]
    rw [← div_eq_inv_mul, le_div_iff₀' hδ_pos]
    exact hexp
  have hrpow : (1 + t ^ 2) ^ s ≤ δ ^ (-s) * Real.exp (Real.pi * t ^ 2) := by
    calc (1 + t ^ 2) ^ s ≤ (δ⁻¹ * Real.exp (δ * t ^ 2)) ^ s :=
          Real.rpow_le_rpow (by positivity) h1t hs
      _ = δ ^ (-s) * Real.exp (s * δ * t ^ 2) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.inv_rpow hδ_pos.le,
            ← Real.rpow_neg hδ_pos.le, ← Real.exp_mul]
          ring_nf
      _ ≤ δ ^ (-s) * Real.exp (Real.pi * t ^ 2) := by
          gcongr
  calc ((1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2))) * Real.exp (1 * |t|)
      ≤ (δ ^ (-s) * Real.exp (Real.pi * t ^ 2)) * Real.exp (-(2 * Real.pi * t ^ 2)) *
          Real.exp (1 * |t|) := by gcongr
    _ = Real.exp (-(Real.pi * t ^ 2)) * (δ ^ (-s) * Real.exp (1 * |t|)) := by
          rw [mul_assoc (δ ^ (-s)), ← Real.exp_add]
          have hexp : Real.pi * t ^ 2 + -(2 * Real.pi * t ^ 2) = -(Real.pi * t ^ 2) := by ring
          rw [hexp]
          ring

private def sobolevGaussianWeight1D (s t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ s * Real.exp (-(2 * Real.pi * t ^ 2))

private lemma sobolevGaussianWeight1D_pos (s t : ℝ) : 0 < sobolevGaussianWeight1D s t := by
  dsimp only [sobolevGaussianWeight1D]; positivity

private def sobolevGaussianMeasure1D (s : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (sobolevGaussianWeight1D s t)

private lemma isFiniteMeasure_sobolevGaussianMeasure1D {s : ℝ} (hs : 0 ≤ s) :
    IsFiniteMeasure (sobolevGaussianMeasure1D s) := by
  obtain ⟨a, ha, hint⟩ := exp_moment_sobolevGaussianWeight hs
  refine ⟨?_⟩
  have hw_meas : Measurable (sobolevGaussianWeight1D s) := by
    unfold sobolevGaussianWeight1D
    fun_prop
  have hle : sobolevGaussianMeasure1D s univ ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (a * |t|)) ∂(sobolevGaussianMeasure1D s) := by
    rw [sobolevGaussianMeasure1D, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_withDensity_eq_lintegral_mul _ (hw_meas.ennreal_ofReal) (by fun_prop)]
    refine lintegral_mono fun t ↦ ?_
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (a * |t|)) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
      exact Real.one_le_exp (mul_nonneg ha.le (abs_nonneg t))
    simp only [Pi.mul_apply]
    simpa only [mul_one] using mul_le_mul_right h1 (ENNReal.ofReal (sobolevGaussianWeight1D s t))
  have hint_lt :
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (a * |t|)) ∂(sobolevGaussianMeasure1D s) < ⊤ := by
    have hfin := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  exact lt_of_le_of_lt hle hint_lt

private lemma pi_sobolevGaussianMeasure1D_eq (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N ↦ sobolevGaussianMeasure1D s) =
      (volume : Measure (Fin N → ℝ)).withDensity
        fun y : Fin N → ℝ ↦ ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) := by
  have : ∀ _ : Fin N, SigmaFinite (sobolevGaussianMeasure1D s) :=
    fun _ ↦ (isFiniteMeasure_sobolevGaussianMeasure1D hs).toSigmaFinite
  have hw_meas : Measurable (sobolevGaussianWeight1D s) := by
    unfold sobolevGaussianWeight1D
    fun_prop
  have hpi := TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ))
    (f := fun _ t ↦ ENNReal.ofReal (sobolevGaussianWeight1D s t))
    (fun _ ↦ hw_meas.ennreal_ofReal)
  dsimp only [sobolevGaussianMeasure1D]
  rw [hpi]
  congr 1
  funext y
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (sobolevGaussianWeight1D_pos s (y j)).le).symm

private def sobolevNormFactor (N : ℕ) (s : ℝ) (y : Fin N → ℝ) : ℝ :=
  (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2) /
    ∏ j : Fin N, (1 + y j ^ 2) ^ s

private lemma sobolevNormFactor_pos {N : ℕ} {s : ℝ} (y : Fin N → ℝ) :
    0 < sobolevNormFactor N s y := by
  dsimp only [sobolevNormFactor]; positivity

private lemma sobolevNormFactor_le_one {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (y : Fin N → ℝ) :
    sobolevNormFactor N s y ≤ 1 := by
  dsimp only [sobolevNormFactor]
  rw [div_le_one (by positivity)]
  have hprod_eq : (∏ j : Fin N, (1 + y j ^ 2) ^ s) =
      (∏ j : Fin N, (1 + y j ^ 2)) ^ s := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp
    | @insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, ih,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i _ ↦ by positivity)]
  rw [hprod_eq]
  have hbase : 1 ≤ ∏ j : Fin N, (1 + y j ^ 2) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp
    | @insert j S hj ih =>
        rw [Finset.prod_insert hj]
        exact one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg (y j)]) ih
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hsum_le : (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2 ≤ ∑ j : Fin N, y j ^ 2 :=
    mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)) h2pi
  calc (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2)
      ≤ (∏ j : Fin N, (1 + y j ^ 2)) ^ (s / 2) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        calc 1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2
            ≤ 1 + ∑ j : Fin N, y j ^ 2 := by linarith
          _ ≤ ∏ j : Fin N, (1 + y j ^ 2) :=
              one_add_sum_le_prod_one_add Finset.univ fun j _ ↦ sq_nonneg (y j)
    _ ≤ (∏ j : Fin N, (1 + y j ^ 2)) ^ s := by
        have hs_eq : (∏ j : Fin N, (1 + y j ^ 2)) ^ s =
            (∏ j : Fin N, (1 + y j ^ 2)) ^ (s / 2) * (∏ j : Fin N, (1 + y j ^ 2)) ^ (s / 2) := by
          rw [← Real.rpow_add (by positivity), add_halves]
        rw [hs_eq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hbase (by positivity))

private lemma memLp_scaled_pi_of_memLp (N : ℕ) {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 (volume : Measure (Space N))) :
    MemLp (fun y : Fin N → ℝ ↦ g (c⁻¹ • WithLp.toLp 2 y)) 2 volume := by
  have hmp_pi := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)
  let smulMeas : Space N ≃ᵐ Space N :=
    (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).toMeasurableEquiv
  have hmap_smul : Measure.map smulMeas volume = ENNReal.ofReal (c ^ N) • volume := by
    ext E hE
    rw [smulMeas.map_apply, smul_apply, smul_eq_mul]
    have hpre : smulMeas ⁻¹' E = c • E := by
      ext ξ
      have hcoe : smulMeas ξ = c⁻¹ • ξ := rfl
      rw [Set.mem_preimage, hcoe]
      exact ⟨fun h ↦ ⟨c⁻¹ • ξ, h, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩,
        by
          rintro ⟨y, hy, hyx⟩
          dsimp only at hyx
          rw [← hyx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          exact hy⟩
    rw [hpre, Measure.addHaar_smul volume c E, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hc N)]
  have haesm_map : AEStronglyMeasurable (g : Space N → ℂ) (Measure.map smulMeas volume) := by
    rw [hmap_smul]
    exact (Lp.aestronglyMeasurable g).smul_measure _
  have haesm_smul : AEStronglyMeasurable (fun ξ : Space N ↦ g (c⁻¹ • ξ)) volume :=
    haesm_map.comp_measurable smulMeas.measurable
  have hsmul_memLp : MemLp (fun ξ : Space N ↦ g (c⁻¹ • ξ)) 2 volume := by
    change eLpNorm (fun ξ : Space N ↦ g (c⁻¹ • ξ)) 2 volume < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      haesm_smul, ENNReal.toReal_ofNat]
    have hl : (∫⁻ ξ : Space N, ‖g (c⁻¹ • ξ)‖ₑ ^ (2 : ℝ) ∂volume) =
        ENNReal.ofReal (c ^ N) * ∫⁻ ξ : Space N, ‖g ξ‖ₑ ^ (2 : ℝ) ∂volume := by
      change (∫⁻ ξ : Space N, ‖g (smulMeas ξ)‖ₑ ^ (2 : ℝ) ∂volume) = _
      rw [← lintegral_map (f := fun ξ : Space N ↦ ‖g ξ‖ₑ ^ (2 : ℝ))
        (by fun_prop) smulMeas.measurable, hmap_smul, lintegral_smul_measure, smul_eq_mul]
    rw [hl]
    have hg_lt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    rw [ENNReal.toReal_ofNat] at hg_lt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt
  convert hsmul_memLp.comp_measurePreserving hmp_pi.symm using 1
  funext y
  simp

private lemma eq_zero_of_forall_twoPiHermite_weighted_integral_eq_zero (N : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (g : Lp ℂ 2 (volume : Measure (Space N)))
    (hz : ∀ n : Fin N → ℕ,
      (∫ ξ : Space N,
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
          ∏ j : Fin N,
            TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j) : ℝ) : ℂ) *
          g ξ) = 0) :
    g = 0 := by
  let c : ℝ := Real.sqrt (2 * Real.pi)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hcsq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  let g₁ : (Fin N → ℝ) → ℂ := fun y ↦ g (c⁻¹ • WithLp.toLp 2 y)
  have hz_y : ∀ n : Fin N → ℕ,
      (∫ y : Fin N → ℝ,
        (((1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2) *
          ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (y j) : ℝ) : ℂ) * g₁ y) = 0 := by
    intro n
    have h0 := Measure.integral_comp_smul (volume : Measure (Space N))
      (fun ξ : Space N ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
          ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (c * ξ j) : ℝ) : ℂ) * g ξ)
      c⁻¹
    rw [hz n, smul_zero] at h0
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)
    rw [← hmp.symm.integral_comp'] at h0
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply] at h0
    have heq : (∫ y : Fin N → ℝ,
        (((1 + ‖c⁻¹ • WithLp.toLp 2 y‖ ^ 2) ^ (s / 2) *
          ∏ j : Fin N,
            TauCeti.twoPiHermiteFunction (n j) (c * (c⁻¹ • WithLp.toLp 2 y) j) : ℝ) : ℂ) *
          g (c⁻¹ • WithLp.toLp 2 y)) =
        ∫ y : Fin N → ℝ,
          (((1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2) *
            ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (y j) : ℝ) : ℂ) * g₁ y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hnorm : ‖c⁻¹ • WithLp.toLp 2 y‖ ^ 2 = (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_pow, inv_pow, hcsq,
          EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ j : Fin N, c * (c⁻¹ • WithLp.toLp 2 y) j = y j := fun j ↦ by
        change c * (c⁻¹ * y j) = y j
        exact mul_inv_cancel_left₀ hc.ne' (y j)
      simp only [hnorm, hcoord, g₁]
    rwa [heq] at h0
  have : IsFiniteMeasure (sobolevGaussianMeasure1D s) := isFiniteMeasure_sobolevGaussianMeasure1D hs
  let ν : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ sobolevGaussianMeasure1D s
  have hν_eq := pi_sobolevGaussianMeasure1D_eq N hs
  have hg₁_memLp : MemLp g₁ 2 volume := memLp_scaled_pi_of_memLp N hc g
  let G : (Fin N → ℝ) → ℂ := fun y ↦
    ((sobolevNormFactor N s y / ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)) : ℝ) : ℂ) * g₁ y
  have hG_aestronglyMeasurable_vol : AEStronglyMeasurable G volume := by
    have hcont : Continuous fun y : Fin N → ℝ ↦
        ((sobolevNormFactor N s y / ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)) : ℝ) : ℂ) := by
      dsimp only [sobolevNormFactor]
      fun_prop (disch := intros; positivity)
    exact hcont.aestronglyMeasurable.mul hg₁_memLp.aestronglyMeasurable
  have hw_split : ∀ y : Fin N → ℝ,
      (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) =
        (∏ j : Fin N, (1 + y j ^ 2) ^ (s / 2)) ^ 2 *
          (∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2))) ^ 2 := by
    intro y
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [sobolevGaussianWeight1D]
    have h1 : ((1 + y j ^ 2) ^ (s / 2)) ^ 2 = (1 + y j ^ 2) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf
    have h2 : (Real.exp (-(Real.pi * y j ^ 2))) ^ 2 = Real.exp (-(2 * Real.pi * y j ^ 2)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h1, h2]
  have hw_meas_pi :
      Measurable fun y : Fin N → ℝ ↦ ∏ j : Fin N, sobolevGaussianWeight1D s (y j) := by
    dsimp only [sobolevGaussianWeight1D]
    fun_prop
  have hG_memLp : MemLp G 2 ν := by
    dsimp only [ν]
    rw [hν_eq]
    have hqmp : QuasiMeasurePreserving id
        ((volume : Measure (Fin N → ℝ)).withDensity
          fun y : Fin N → ℝ ↦ ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j)))
        volume :=
      ⟨measurable_id.aemeasurable,
        by rw [Measure.map_id]; exact withDensity_absolutelyContinuous _ _⟩
    have hG_aesm : AEStronglyMeasurable G
        ((volume : Measure (Fin N → ℝ)).withDensity
          fun y : Fin N → ℝ ↦ ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j))) :=
      hG_aestronglyMeasurable_vol.comp_quasiMeasurePreserving hqmp
    rw [memLp_two_iff_integrable_sq_norm hG_aesm]
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas_pi.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom_g₁ : Integrable (fun y : Fin N → ℝ ↦ ‖g₁ y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg₁_memLp.aestronglyMeasurable).mp hg₁_memLp
    have hrew_smul : (fun y : Fin N → ℝ ↦
        (ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j))).toReal • ‖G y‖ ^ 2) =
        fun y : Fin N → ℝ ↦ (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) * ‖G y‖ ^ 2 := by
      funext y
      have hw_prod_nonneg : 0 ≤ ∏ j : Fin N, sobolevGaussianWeight1D s (y j) :=
        Finset.prod_nonneg fun j _ ↦ (sobolevGaussianWeight1D_pos s (y j)).le
      rw [ENNReal.toReal_ofReal hw_prod_nonneg, smul_eq_mul]
    rw [hrew_smul]
    have hw_cont : ∀ j : Fin N, Continuous fun t : ℝ ↦ sobolevGaussianWeight1D s t := by
      intro j
      unfold sobolevGaussianWeight1D
      fun_prop
    have haesm_prod :
        AEStronglyMeasurable
          (fun y : Fin N → ℝ ↦ (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) * ‖G y‖ ^ 2)
          volume :=
      (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦
        ((hw_cont j).comp (continuous_apply j)).aestronglyMeasurable).mul
        (hG_aestronglyMeasurable_vol.norm.pow 2)
    refine hdom_g₁.mono' haesm_prod (Filter.Eventually.of_forall fun y ↦ ?_)
    have hw_prod_nonneg : 0 ≤ ∏ j : Fin N, sobolevGaussianWeight1D s (y j) :=
      Finset.prod_nonneg fun j _ ↦ (sobolevGaussianWeight1D_pos s (y j)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_prod_nonneg (sq_nonneg _))]
    have hcancel : (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) *
        (sobolevNormFactor N s y / ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2))) ^ 2 =
        (∏ j : Fin N, (1 + y j ^ 2) ^ s) * sobolevNormFactor N s y ^ 2 := by
      rw [hw_split]
      have hsq_eq : (∏ j : Fin N, (1 + y j ^ 2) ^ (s / 2)) ^ 2 =
          ∏ j : Fin N, (1 + y j ^ 2) ^ s := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [hsq_eq, div_pow]
      have hne2 : (∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2))) ^ 2 ≠ 0 := by positivity
      field_simp [hne2]
    have hbound : (∏ j : Fin N, (1 + y j ^ 2) ^ s) * sobolevNormFactor N s y ^ 2 ≤ 1 := by
      dsimp only [sobolevNormFactor]
      rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
      have hsq_num : ((1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2)) ^ 2 =
          (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf
      have hprod_eq : (∏ j : Fin N, (1 + y j ^ 2) ^ s) =
          (∏ j : Fin N, (1 + y j ^ 2)) ^ s := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction with
        | empty => simp
        | @insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj, ih,
              Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i _ ↦ by positivity)]
      rw [hsq_num, hprod_eq]
      have hnum_le : (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ s ≤
          (∏ j : Fin N, (1 + y j ^ 2)) ^ s := by
        refine Real.rpow_le_rpow (by positivity) ?_ hs
        have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
        have hsum_le : (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2 ≤ ∑ j : Fin N, y j ^ 2 :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)) h2pi
        calc 1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2
            ≤ 1 + ∑ j : Fin N, y j ^ 2 := by linarith
          _ ≤ ∏ j : Fin N, (1 + y j ^ 2) :=
              one_add_sum_le_prod_one_add Finset.univ fun j _ ↦ sq_nonneg (y j)
      calc (∏ j : Fin N, (1 + y j ^ 2)) ^ s *
            (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ s
          ≤ (∏ j : Fin N, (1 + y j ^ 2)) ^ s * (∏ j : Fin N, (1 + y j ^ 2)) ^ s := by gcongr
        _ = ((∏ j : Fin N, (1 + y j ^ 2)) ^ s) ^ 2 := (sq _).symm
    calc (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) * ‖G y‖ ^ 2
        = ((∏ j : Fin N, sobolevGaussianWeight1D s (y j)) *
            (sobolevNormFactor N s y / ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2))) ^ 2) *
            ‖g₁ y‖ ^ 2 := by
          dsimp only [G]
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (sobolevNormFactor_pos y).le (by positivity)), mul_pow]
          ring
      _ = ((∏ j : Fin N, (1 + y j ^ 2) ^ s) * sobolevNormFactor N s y ^ 2) * ‖g₁ y‖ ^ 2 := by
          rw [hcancel]
      _ ≤ 1 * ‖g₁ y‖ ^ 2 := by gcongr
      _ = ‖g₁ y‖ ^ 2 := one_mul _
  let GLp : Lp ℂ 2 ν := hG_memLp.toLp G
  let p₁ : ℕ → Lp ℂ 2 (sobolevGaussianMeasure1D s) :=
    TauCeti.bareNormalizedLp (𝕜 := ℂ) (fun m t ↦ (TauCeti.twoPiHermiteDilated m).eval t)
      (sobolevGaussianWeight1D s) TauCeti.twoPiHermiteNormalization
      (fun m ↦ TauCeti.memLp_two_bareNormalized (𝕜 := ℂ) (exp_moment_sobolevGaussianWeight hs)
        TauCeti.twoPiHermiteDilated TauCeti.twoPiHermiteNormalization m)
  have horth_tens : ∀ n : Fin N → ℕ, inner ℂ (TauCeti.L2piMul fun j ↦ p₁ (n j)) GLp = 0 := by
    intro n
    rw [L2.inner_def]
    have hae : ∀ᵐ y : Fin N → ℝ ∂ν,
        inner ℂ ((TauCeti.L2piMul fun j ↦ p₁ (n j)) y) (GLp y) =
          (∏ j : Fin N,
            (((TauCeti.twoPiHermiteDilated (n j)).eval (y j) /
              Real.sqrt (TauCeti.twoPiHermiteNormalization (n j)) : ℝ) : ℂ)) * G y := by
      have hcoord : ∀ j : Fin N, ∀ᵐ y : Fin N → ℝ ∂ν,
          p₁ (n j) (y j) =
            (((TauCeti.twoPiHermiteDilated (n j)).eval (y j) /
              Real.sqrt (TauCeti.twoPiHermiteNormalization (n j)) : ℝ) : ℂ) := by
        intro j
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ sobolevGaussianMeasure1D s)
          j).tendsto_ae.eventually
          (TauCeti.coeFn_bareNormalizedLp (𝕜 := ℂ)
            (fun m t ↦ (TauCeti.twoPiHermiteDilated m).eval t) (sobolevGaussianWeight1D s)
            TauCeti.twoPiHermiteNormalization _ (n j))
      filter_upwards [TauCeti.coeFn_L2piMul fun j ↦ p₁ (n j), ae_all_iff.mpr hcoord,
        hG_memLp.coeFn_toLp] with y hL hP hG
      rw [hL, hG, RCLike.inner_apply, mul_comm, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hP j, Complex.conj_ofReal]
    rw [integral_congr_ae hae]
    dsimp only [ν]
    let wNN : (Fin N → ℝ) → NNReal := fun y ↦
      Real.toNNReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j))
    have hwNN_meas : Measurable wNN := hw_meas_pi.real_toNNReal
    have hw_eq_nn : (fun y : Fin N → ℝ ↦
        ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j))) =
        fun y ↦ (wNN y : ℝ≥0∞) := rfl
    rw [hν_eq, hw_eq_nn, integral_withDensity_eq_integral_smul hwNN_meas]
    have hvol_eq : (∫ y : Fin N → ℝ,
        wNN y •
          ((∏ j : Fin N,
            (((TauCeti.twoPiHermiteDilated (n j)).eval (y j) /
              Real.sqrt (TauCeti.twoPiHermiteNormalization (n j)) : ℝ) : ℂ)) * G y)) =
        ∫ y : Fin N → ℝ,
          (((1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2) *
            ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (y j) : ℝ) : ℂ) * g₁ y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hw_prod_nonneg : 0 ≤ ∏ j : Fin N, sobolevGaussianWeight1D s (y j) :=
        Finset.prod_nonneg fun j _ ↦ (sobolevGaussianWeight1D_pos s (y j)).le
      dsimp only [wNN]
      rw [NNReal.smul_def, Real.coe_toNNReal _ hw_prod_nonneg]
      have hreal :
          (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) *
            ((∏ j : Fin N,
                ((TauCeti.twoPiHermiteDilated (n j)).eval (y j) /
                  Real.sqrt (TauCeti.twoPiHermiteNormalization (n j)))) *
              (sobolevNormFactor N s y / ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)))) =
          (1 + (2 * Real.pi)⁻¹ * ∑ j : Fin N, y j ^ 2) ^ (s / 2) *
            ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (y j) := by
        have hherm : (∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (y j)) =
            (∏ j : Fin N,
              ((TauCeti.twoPiHermiteDilated (n j)).eval (y j) /
                Real.sqrt (TauCeti.twoPiHermiteNormalization (n j)))) *
              ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [TauCeti.twoPiHermiteFunction_eq_eval_mul_exp]
          ring
        rw [hherm, hw_split y]
        dsimp only [sobolevNormFactor]
        have hsq_eq : (∏ j : Fin N, (1 + y j ^ 2) ^ (s / 2)) ^ 2 =
            ∏ j : Fin N, (1 + y j ^ 2) ^ s := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
        rw [hsq_eq]
        have hne1 : ∏ j : Fin N, (1 + y j ^ 2) ^ s ≠ 0 := by positivity
        have hne2 : ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      dsimp only [G]
      rw [Complex.real_smul]
      refine Eq.trans ?_ (congrArg (fun r : ℝ ↦ (r : ℂ) * g₁ y) hreal)
      push_cast
      ring
    rw [hvol_eq]
    exact hz_y n
  have hdense₁ : (Submodule.span ℂ (Set.range p₁)).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr
      (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℂ)
        TauCeti.twoPiHermiteDilated (sobolevGaussianWeight1D s) TauCeti.twoPiHermiteNormalization
        TauCeti.degree_twoPiHermiteDilated TauCeti.twoPiHermiteNormalization_pos
        (exp_moment_sobolevGaussianWeight hs) _)
  have horth_all : ∀ F : Fin N → Lp ℂ 2 (sobolevGaussianMeasure1D s),
      inner ℂ (TauCeti.L2piMul F) GLp = 0 := by
    suffices key : ∀ S : Finset (Fin N), ∀ F : Fin N → Lp ℂ 2 (sobolevGaussianMeasure1D s),
        (∀ j ∉ S, ∃ m : ℕ, F j = p₁ m) → inner ℂ (TauCeti.L2piMul F) GLp = 0 from
      fun F ↦ key Finset.univ F fun j hj ↦ absurd (Finset.mem_univ j) hj
    intro S
    induction S using Finset.induction with
    | empty =>
        intro F hF
        choose n hn using fun j ↦ hF j (Finset.notMem_empty j)
        rw [funext hn]
        exact horth_tens n
    | @insert j S hj ih =>
        intro F hF
        let L : Lp ℂ 2 (sobolevGaussianMeasure1D s) →L[ℂ] ℂ :=
          (innerSL ℂ GLp).comp (TauCeti.L2piMulSlot j F)
        have hker : Submodule.span ℂ (Set.range p₁) ≤ LinearMap.ker L.toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨m, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          dsimp only [L]
          simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply]
          rw [TauCeti.L2piMulSlot_apply, inner_eq_zero_symm]
          refine ih _ fun i hi ↦ ?_
          rcases eq_or_ne i j with rfl | hij
          · exact ⟨m, Function.update_self ..⟩
          · have hi' : i ∉ insert j S := by simp [hij, hi]
            have hFi := hF i hi'
            rwa [Function.update_of_ne hij]
        have hcl : (Submodule.span ℂ (Set.range p₁)).topologicalClosure ≤
            LinearMap.ker L.toLinearMap :=
          Submodule.topologicalClosure_minimal _ hker
            ((isClosed_singleton (x := (0 : ℂ))).preimage L.continuous)
        rw [hdense₁] at hcl
        have hFj : L (F j) = 0 := hcl Submodule.mem_top
        dsimp only [L] at hFj
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hFj
        rw [TauCeti.L2piMulSlot_apply, Function.update_eq_self] at hFj
        rwa [inner_eq_zero_symm]
  have hGLp_zero : GLp = 0 := by
    have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero GLp (by norm_num) (by norm_num)
      (fun E _ hE' ↦ integrableOn_Lp_of_measure_ne_top GLp one_le_two hE'.ne)
      (fun E hE hE' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner_pi horth_all E hE hE')
    rw [Lp.ext_iff]
    exact hae.trans (Lp.coeFn_zero ℂ 2 ν).symm
  have hG_ae_ν : G =ᵐ[ν] 0 := by
    have h1 := hG_memLp.coeFn_toLp.symm
    rw [show hG_memLp.toLp G = GLp from rfl, hGLp_zero] at h1
    exact h1.trans (Lp.coeFn_zero ℂ 2 ν)
  have hG_ae_vol : G =ᵐ[volume] 0 := by
    dsimp only [ν] at hG_ae_ν
    rw [hν_eq] at hG_ae_ν
    change ∀ᵐ y : Fin N → ℝ
        ∂((volume : Measure (Fin N → ℝ)).withDensity
          fun y : Fin N → ℝ ↦ ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j))),
      G y = 0 at hG_ae_ν
    rw [ae_withDensity_iff hw_meas_pi.ennreal_ofReal] at hG_ae_ν
    filter_upwards [hG_ae_ν] with y hy
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (∏ j : Fin N, sobolevGaussianWeight1D s (y j)) :=
      ENNReal.ofReal_pos.mpr (Finset.prod_pos fun j _ ↦ sobolevGaussianWeight1D_pos s (y j))
    exact hy hpos.ne'
  have hg₁_ae_vol : g₁ =ᵐ[volume] 0 := by
    filter_upwards [hG_ae_vol] with y hy
    dsimp only [G] at hy
    have hfac_ne :
        ((sobolevNormFactor N s y /
          ∏ j : Fin N, Real.exp (-(Real.pi * y j ^ 2)) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact div_ne_zero (sobolevNormFactor_pos y).ne' (by positivity)
    exact (mul_eq_zero.mp hy).resolve_left hfac_ne
  have hg_ae_vol : (g : Space N → ℂ) =ᵐ[volume] 0 := by
    have hmp_pi := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)
    have h1 : (fun ξ : Space N ↦ g (c⁻¹ • ξ)) =ᵐ[volume] 0 :=
      hmp_pi.quasiMeasurePreserving.ae_eq_comp hg₁_ae_vol
    let smulMeas_c : Space N ≃ᵐ Space N :=
      (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
    have hqmp_c : QuasiMeasurePreserving (fun ξ : Space N ↦ c • ξ) volume volume := by
      refine ⟨smulMeas_c.measurable.aemeasurable, ?_⟩
      intro E h0
      change (Measure.map smulMeas_c volume) E = 0
      rw [smulMeas_c.map_apply]
      have hpre : smulMeas_c ⁻¹' E = c⁻¹ • E := by
        ext ξ
        have hcoe : smulMeas_c ξ = c • ξ := rfl
        rw [Set.mem_preimage, hcoe]
        exact ⟨fun h ↦ ⟨c • ξ, h, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩,
          by
            rintro ⟨y, hy, hyx⟩
            dsimp only at hyx
            rw [← hyx, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
            exact hy⟩
      rw [hpre, Measure.addHaar_smul volume c⁻¹ E, mul_eq_zero]
      exact Or.inr h0
    have h3 := hqmp_c.ae_eq_comp h1
    filter_upwards [h3] with ξ hξ
    change g (c⁻¹ • (c • ξ)) = 0 at hξ
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hξ
  rw [Lp.ext_iff]
  exact hg_ae_vol.trans (Lp.coeFn_zero ℂ 2 volume).symm

/-- **Lemma 5.1 (`lem:density2`).** For every `s \ge 0`, the real linear span of the
multivariate Hermite functions `h_{n_1,\dots,n_N}` is dense in
`RealStateSpace N s = H^s(\mathbb{R}^N, \mathbb{R})`. -/
theorem dense_span_hermiteMultiReal (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Submodule.topologicalClosure
      (Submodule.span ℝ (Set.range (hermiteMultiRealSobolev N s))) = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  let g : Lp ℂ 2 (volume : Measure (Space N)) := 𝓕 f.1.toLp
  have hg : g = 0 := by
    refine eq_zero_of_forall_twoPiHermite_weighted_integral_eq_zero N hs g fun n ↦ ?_
    let k : ℕ := ∑ j : Fin N, n j
    let h : Space N → ℝ := fun ξ ↦
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
        ∏ j : Fin N, TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j)
    let α : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have horth_n : ⟪hermiteMultiRealSobolev N s n, f⟫_ℝ = 0 :=
      hf (hermiteMultiRealSobolev N s n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [ProbabilityTheory.realBesselSpace_inner_def, val_hermiteMultiRealSobolev] at horth_n
    change (inner ℂ (hermiteMultiSobolev N s n).toLp f.1.toLp).re = 0 at horth_n
    rw [← (Lp.fourierTransformₗᵢ (Space N) ℂ).inner_map_map] at horth_n
    change (inner ℂ (𝓕 (hermiteMultiSobolev N s n).toLp) g).re = 0 at horth_n
    have hinner_rewrite :
        inner ℂ (𝓕 (hermiteMultiSobolev N s n).toLp) g =
          ((α : ℂ) ^ N * star ((-Complex.I) ^ k)) * ∫ ξ : Space N, (h ξ : ℂ) * g ξ := by
      rw [L2.inner_def]
      have hae : ∀ᵐ ξ : Space N ∂volume,
          inner ℂ ((𝓕 (hermiteMultiSobolev N s n).toLp : Lp ℂ 2 (volume : Measure (Space N))) ξ)
            (g ξ) =
          ((α : ℂ) ^ N * star ((-Complex.I) ^ k)) * ((h ξ : ℂ) * g ξ) := by
        filter_upwards [fourier_toLp_hermiteMultiSobolev N s n] with ξ hξ
        have hprod_conj :
            (∏ j : Fin N,
              starRingEnd ℂ
                ((TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j) : ℝ) :
                  ℂ)) =
              ∏ j : Fin N,
                (TauCeti.twoPiHermiteFunction (n j) (Real.sqrt (2 * Real.pi) * ξ j) : ℂ) :=
          Finset.prod_congr rfl fun j _ ↦ Complex.conj_ofReal _
        rw [hξ, fourier_hermiteMultiSchwartz_eq, RCLike.inner_apply, map_mul, map_mul, map_mul,
          map_pow, map_prod, Complex.conj_ofReal, Complex.conj_ofReal, hprod_conj]
        dsimp only [h, α, k]
        push_cast
        have hstar : ∀ z : ℂ, starRingEnd ℂ z = star z := fun _ ↦ rfl
        simp only [hstar]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hinner_rewrite] at horth_n
    have hh_memLp : MemLp (fun ξ : Space N ↦ (h ξ : ℂ)) 2 volume := by
      have hae :
          (fun ξ : Space N ↦
            (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (hermiteMultiSchwartz N n) ξ) =
          fun ξ : Space N ↦ ((α : ℂ) ^ N * (-Complex.I) ^ k) * (h ξ : ℂ) := by
        funext ξ
        rw [smul_eq_mul, fourier_hermiteMultiSchwartz_eq]
        dsimp only [h, α, k]
        push_cast
        ring
      have h1 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (hermiteMultiSchwartz N n) 2
      rw [hae] at h1
      have hunit : ((α : ℂ) ^ N * (-Complex.I) ^ k) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hα_pos.ne')) ?_
        exact pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero)
      have h2 := h1.const_mul (((α : ℂ) ^ N * (-Complex.I) ^ k)⁻¹)
      convert h2 using 1
      funext ξ
      rw [inv_mul_cancel_left₀ hunit]
    have hpar : ∀ ξ : Space N, h (-ξ) = (-1 : ℝ) ^ k * h ξ := by
      intro ξ
      dsimp only [h, k]
      rw [norm_neg, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [PiLp.neg_apply, mul_neg, TauCeti.twoPiHermiteFunction_def,
        TauCeti.hermiteFunction_neg]
      ring
    set I_n : ℂ := ∫ ξ : Space N, (h ξ : ℂ) * g ξ
    have hsymm : I_n = (-1 : ℂ) ^ k * star I_n :=
      integral_even_or_odd_mul_fourier_real N s f hh_memLp k hpar
    have hαN_pos : 0 < α ^ N := pow_pos hα_pos N
    have hre0 : (star ((-Complex.I) ^ k) * I_n).re = 0 := by
      have h1 : (((α : ℂ) ^ N * star ((-Complex.I) ^ k)) * I_n).re =
          α ^ N * (star ((-Complex.I) ^ k) * I_n).re := by
        rw [mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [h1, mul_eq_zero] at horth_n
      exact horth_n.resolve_left hαN_pos.ne'
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpow_neg1 : (-1 : ℂ) ^ k = 1 := by
        rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hpow_I : (-Complex.I) ^ k = (-1 : ℂ) ^ m := by
        rw [hm, ← two_mul, pow_mul]
        congr 1
        rw [neg_sq, Complex.I_sq]
      rw [hpow_neg1, one_mul] at hsymm
      have him : I_n.im = 0 := by
        have h := congrArg Complex.im hsymm
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      rw [hpow_I, star_pow, star_neg, star_one, ← Complex.ofReal_one, ← Complex.ofReal_neg,
        ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_eq_zero] at hre0
      have hre : I_n.re = 0 := hre0.resolve_left (pow_ne_zero m (by norm_num))
      exact Complex.ext hre him
    · have hpow_neg1 : (-1 : ℂ) ^ k = -1 := by
        rw [hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      have hpow_I : (-Complex.I) ^ k = (-1 : ℂ) ^ m * (-Complex.I) := by
        rw [hm, pow_succ, pow_mul]
        congr 1
        rw [neg_sq, Complex.I_sq]
      rw [hpow_neg1, neg_one_mul] at hsymm
      have hre : I_n.re = 0 := by
        have h := congrArg Complex.re hsymm
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h
        linarith
      rw [hpow_I, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, map_pow, map_neg,
        map_one, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, mul_assoc,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.im_ofReal_mul, neg_eq_zero, mul_eq_zero] at hre0
      have him : I_n.im = 0 := hre0.resolve_left (pow_ne_zero m (by norm_num))
      exact Complex.ext hre him
  have hf_toLp : f.1.toLp = 0 :=
    (Lp.fourierTransformₗᵢ (Space N) ℂ).injective (by rw [map_zero]; exact hg)
  apply Subtype.ext
  exact BesselPotentialSpace.injective_toLp (Space N) ℂ s 2 (by simpa using hf_toLp)

/-! ### Iterative Saturation Subspaces `\mathcal{H}_j` and `\mathcal{H}_\infty` (Lemma 5.2) -/

/-- The `k`-th momentum operator `P_k = i \partial_{x_k}` on complex Schwartz space
`\mathcal{S}(\mathbb{R}^N, \mathbb{C})`. -/
@[expose] def schwartzMomentumOp (N : ℕ) (k : Fin N) : 𝓢(Space N, ℂ) →L[ℂ] 𝓢(Space N, ℂ) :=
  Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(Space N, ℂ) (EuclideanSpace.single k (1 : ℝ))

@[simp]
theorem schwartzMomentumOp_apply (N : ℕ) (k : Fin N) (φ : 𝓢(Space N, ℂ)) :
    schwartzMomentumOp N k φ = Complex.I • ∂_{EuclideanSpace.single k (1 : ℝ)} φ :=
  rfl

/-- Compatibility between `schwartzMomentumOp` on `\mathcal{S}(\mathbb{R}^N, \mathbb{C})` and
`momentumOp` on `StateSpace N s = H^s(\mathbb{R}^N, \mathbb{C})`. -/
theorem toBesselPotentialSpaceCLM_schwartzMomentumOp (N : ℕ) (s : ℝ) (k : Fin N)
    (φ : 𝓢(Space N, ℂ)) :
    SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (schwartzMomentumOp N k φ) =
      momentumOp N s k (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) := by
  apply BesselPotentialSpace.ext
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, schwartzMomentumOp_apply,
    momentumOp_apply, BesselPotentialSpace.toDistr_smul,
    BesselPotentialSpace.toDistr_lineDerivCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    map_smul, ← TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

private lemma lineDerivOp_hermiteMultiRealSchwartz (N : ℕ) (k : Fin N) (n : Fin N → ℕ) :
    ∂_{EuclideanSpace.single k (1 : ℝ)} (hermiteMultiRealSchwartz N n) =
      Real.sqrt ((n k : ℝ) / 2) • hermiteMultiRealSchwartz N (Function.update n k (n k - 1)) -
        Real.sqrt (((n k : ℝ) + 1) / 2) •
          hermiteMultiRealSchwartz N (Function.update n k (n k + 1)) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sub_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, hermiteMultiRealSchwartz_apply,
    hermiteMultiRealSchwartz_apply]
  let e : Space N := EuclideanSpace.single k (1 : ℝ)
  let γ : ℝ → Space N := fun t ↦ x + t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hleft : HasDerivAt (fun t : ℝ ↦ hermiteMultiRealSchwartz N n (γ t))
      (fderiv ℝ (hermiteMultiRealSchwartz N n) x e) 0 := by
    have hf : HasFDerivAt (hermiteMultiRealSchwartz N n)
        (fderiv ℝ (hermiteMultiRealSchwartz N n) x) (γ 0) := by
      simpa [γ] using (hermiteMultiRealSchwartz N n).differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ
  let rest : ℝ := ∏ j ∈ Finset.univ.erase k, TauCeti.hermiteFunction (n j) (x j)
  have hright_fun : (fun t : ℝ ↦ hermiteMultiRealSchwartz N n (γ t)) =
      fun t : ℝ ↦ TauCeti.hermiteFunction (n k) (x k + t) * rest := by
    funext t
    rw [hermiteMultiRealSchwartz_apply, hermiteMulti_def',
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk : (γ t) k = x k + t := by
      simp [γ, e, PiLp.add_apply, PiLp.smul_apply]
    have herase : ∏ j ∈ Finset.univ.erase k, TauCeti.hermiteFunction (n j) ((γ t) j) = rest := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hjv : (γ t) j = x j := by
        simp [γ, e, hjk, PiLp.add_apply, PiLp.smul_apply]
      rw [hjv]
    rw [hk, herase]
  have hd_1d := (TauCeti.hasDerivAt_hermiteFunction (n k) (x k + 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add (x k))
  simp only [add_zero, Function.comp_def, mul_one] at hd_1d
  have h1d : HasDerivAt (fun t : ℝ ↦ TauCeti.hermiteFunction (n k) (x k + t))
      (SchwartzMap.derivCLM ℝ ℝ (TauCeti.hermiteSchwartzMap (n k)) (x k)) 0 := by
    rw [SchwartzMap.derivCLM_apply, TauCeti.coe_hermiteSchwartzMap,
      TauCeti.deriv_hermiteFunction]
    exact hd_1d
  have hright : HasDerivAt (fun t : ℝ ↦ hermiteMultiRealSchwartz N n (γ t))
      (SchwartzMap.derivCLM ℝ ℝ (TauCeti.hermiteSchwartzMap (n k)) (x k) * rest) 0 := by
    rw [hright_fun]
    exact h1d.mul_const rest
  rw [hleft.unique hright, TauCeti.deriv_hermiteSchwartzMap]
  simp only [sub_apply, smul_apply, TauCeti.hermiteSchwartzMap_apply,
    smul_eq_mul, hermiteMulti_def', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self]
  have herase_upd : ∀ m : ℕ,
      (∏ j ∈ Finset.univ.erase k, TauCeti.hermiteFunction (Function.update n k m j) (x j)) =
        rest := by
    intro m
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase_upd (n k - 1), herase_upd (n k + 1)]
  dsimp only [rest]
  ring

private lemma lineDerivOp_hermiteMultiSchwartz (N : ℕ) (k : Fin N) (n : Fin N → ℕ) :
    ∂_{EuclideanSpace.single k (1 : ℝ)} (hermiteMultiSchwartz N n) =
      Real.sqrt ((n k : ℝ) / 2) • hermiteMultiSchwartz N (Function.update n k (n k - 1)) -
        Real.sqrt (((n k : ℝ) + 1) / 2) •
          hermiteMultiSchwartz N (Function.update n k (n k + 1)) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sub_apply, smul_apply, smul_apply]
  have hcomp : fderiv ℝ (fun y : Space N ↦ Complex.ofRealCLM (hermiteMultiRealSchwartz N n y)) x =
      Complex.ofRealCLM.toContinuousLinearMap.comp
        (fderiv ℝ (hermiteMultiRealSchwartz N n) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (hermiteMultiRealSchwartz N n).differentiableAt.hasFDerivAt).fderiv
  have hval : (hermiteMultiSchwartz N n : Space N → ℂ) =
      fun y : Space N ↦ Complex.ofRealCLM (hermiteMultiRealSchwartz N n y) := by
    funext y
    rw [hermiteMultiSchwartz_apply, Complex.ofRealCLM_apply, hermiteMultiRealSchwartz_apply]
  rw [hval, hcomp, ContinuousLinearMap.comp_apply,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, lineDerivOp_hermiteMultiRealSchwartz]
  simp [Complex.real_smul, hermiteMultiSchwartz_apply]

/-- Action of `i P_k = -\partial_{x_k}` on the imaginary Hermite Schwartz function
`i h_{\vec{n}}`, derived from `TauCeti.deriv_hermiteSchwartzMap`:
`i P_k (i h_{\vec{n}}) = \sqrt{(n_k+1)/2}\, i h_{\vec{n}+e_k}`
`- \sqrt{n_k/2}\, i h_{\vec{n}-e_k}`. -/
theorem I_smul_schwartzMomentumOp_I_smul_hermiteMultiSchwartz (N : ℕ) (k : Fin N) (n : Fin N → ℕ) :
    Complex.I • schwartzMomentumOp N k (Complex.I • hermiteMultiSchwartz N n) =
      Real.sqrt (((n k : ℝ) + 1) / 2) •
          (Complex.I • hermiteMultiSchwartz N (Function.update n k (n k + 1))) -
        Real.sqrt ((n k : ℝ) / 2) •
          (Complex.I • hermiteMultiSchwartz N (Function.update n k (n k - 1))) := by
  rw [schwartzMomentumOp_apply, LineDeriv.lineDerivOp_smul, smul_smul, smul_smul,
    Complex.I_mul_I, neg_one_mul, neg_smul, lineDerivOp_hermiteMultiSchwartz, smul_sub, neg_sub,
    smul_comm Complex.I, smul_comm Complex.I]

/-- Iterative Schwartz-space saturation filtration `\mathcal{H}_j^{\mathcal{S}} \subset
\mathcal{S}(\mathbb{R}^N, \mathbb{C})` generated from `i h_{\vec{0}}` under
`\phi_0 + i \sum_{k=1}^N P_k \phi_k` (eq. (5.2)). -/
@[expose] def schwartzSaturationSubspace (N : ℕ) : ℕ → Submodule ℝ 𝓢(Space N, ℂ)
  | 0 => Submodule.span ℝ {Complex.I • hermiteMultiSchwartz N 0}
  | j + 1 =>
      schwartzSaturationSubspace N j ⊔
        ⨆ k : Fin N, (schwartzSaturationSubspace N j).map
          ((Complex.I • (schwartzMomentumOp N k).restrictScalars ℝ).toLinearMap)

theorem schwartzSaturationSubspace_zero (N : ℕ) :
    schwartzSaturationSubspace N 0 = Submodule.span ℝ {Complex.I • hermiteMultiSchwartz N 0} :=
  rfl

theorem schwartzSaturationSubspace_succ (N j : ℕ) :
    schwartzSaturationSubspace N (j + 1) =
      schwartzSaturationSubspace N j ⊔
        ⨆ k : Fin N, (schwartzSaturationSubspace N j).map
          ((Complex.I • (schwartzMomentumOp N k).restrictScalars ℝ).toLinearMap) :=
  rfl

theorem monotone_schwartzSaturationSubspace (N : ℕ) : Monotone (schwartzSaturationSubspace N) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [schwartzSaturationSubspace_succ]
  exact le_sup_left

/-- Explicit element characterization of `\mathcal{H}_{j+1}^{\mathcal{S}}`: every element has
the form `\phi_0 + i \sum_{k=1}^N P_k \phi_k` with `\phi_0, \phi_k \in \mathcal{H}_j^{\mathcal{S}}`
(eq. (5.2)). -/
theorem mem_schwartzSaturationSubspace_succ_iff (N j : ℕ) (ψ : 𝓢(Space N, ℂ)) :
    ψ ∈ schwartzSaturationSubspace N (j + 1) ↔
      ∃ (φ₀ : 𝓢(Space N, ℂ)) (φ : Fin N → 𝓢(Space N, ℂ)),
        φ₀ ∈ schwartzSaturationSubspace N j ∧
        (∀ k : Fin N, φ k ∈ schwartzSaturationSubspace N j) ∧
        ψ = φ₀ + Complex.I • ∑ k : Fin N, schwartzMomentumOp N k (φ k) := by
  rw [schwartzSaturationSubspace_succ, Submodule.mem_sup]
  constructor
  · rintro ⟨φ₀, hφ₀, ξ, hξ, rfl⟩
    have hξ_sum : ∃ φ : Fin N → 𝓢(Space N, ℂ),
        (∀ k : Fin N, φ k ∈ schwartzSaturationSubspace N j) ∧
        ξ = ∑ k : Fin N, Complex.I • schwartzMomentumOp N k (φ k) := by
      induction hξ using Submodule.iSup_induction' with
      | mem k x hx =>
          rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
          classical
          refine ⟨Pi.single k y, fun r ↦ ?_, ?_⟩
          · rcases eq_or_ne r k with rfl | hrk
            · simp [hy]
            · simp [hrk]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro r _ hrk
              simp [hrk]
            · intro hk
              exact absurd (Finset.mem_univ k) hk
      | zero =>
          exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
      | add x y _ _ ihx ihy =>
          obtain ⟨φ₁, hφ₁, rfl⟩ := ihx
          obtain ⟨φ₂, hφ₂, rfl⟩ := ihy
          refine ⟨fun k ↦ φ₁ k + φ₂ k,
            fun k ↦ Submodule.add_mem _ (hφ₁ k) (hφ₂ k), ?_⟩
          simp [map_add, smul_add, Finset.sum_add_distrib]
    obtain ⟨φ, hφ, rfl⟩ := hξ_sum
    refine ⟨φ₀, φ, hφ₀, hφ, ?_⟩
    rw [Finset.smul_sum]
  · rintro ⟨φ₀, φ, hφ₀, hφ, rfl⟩
    refine ⟨φ₀, hφ₀, Complex.I • ∑ k : Fin N, schwartzMomentumOp N k (φ k), ?_, rfl⟩
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    refine Submodule.mem_iSup_of_mem k ?_
    exact Submodule.mem_map_of_mem (hφ k)

/-- Every imaginary multi-index Hermite Schwartz function `i h_{\vec{n}}` belongs to
`\mathcal{H}_{|\vec{n}|}^{\mathcal{S}}` where `|\vec{n}| = \sum_{k=1}^N n_k`. -/
theorem I_smul_hermiteMultiSchwartz_mem_schwartzSaturationSubspace (N : ℕ) (n : Fin N → ℕ) :
    Complex.I • hermiteMultiSchwartz N n ∈ schwartzSaturationSubspace N (∑ k : Fin N, n k) := by
  generalize hj : (∑ k : Fin N, n k) = j
  induction j using Nat.strong_induction_on generalizing n with
  | ind j ih =>
      rcases eq_or_ne j 0 with rfl | hj0
      · have hn0 : n = 0 := by
          ext k
          exact Finset.sum_eq_zero_iff.mp hj k (Finset.mem_univ k)
        subst hn0
        exact Submodule.subset_span (Set.mem_singleton _)
      · have hex : ∃ k : Fin N, 0 < n k := by
          by_contra hall
          push Not at hall
          have hsum0 : ∑ k : Fin N, n k = 0 :=
            Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hall k)
          exact hj0 (hj.symm.trans hsum0)
        obtain ⟨k, hk⟩ := hex
        let m : Fin N → ℕ := Function.update n k (n k - 1)
        have hmk : m k + 1 = n k := by
          dsimp only [m]
          rw [Function.update_self]
          omega
        have hm_upd : Function.update m k (m k + 1) = n := by
          dsimp only [m]
          rw [Function.update_idem, hmk]
          exact Function.update_eq_self (f := n) (a := k)
        have hsum_m : ∑ r : Fin N, m r + 1 = j := by
          rw [← hj, ← Finset.add_sum_erase Finset.univ n (Finset.mem_univ k),
            ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ k)]
          have herase : ∑ r ∈ Finset.univ.erase k, m r = ∑ r ∈ Finset.univ.erase k, n r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
          dsimp only [m]
          rw [Function.update_self, herase]
          omega
        set j₀ : ℕ := ∑ r : Fin N, m r
        have hj_eq : j = j₀ + 1 := hsum_m.symm
        have hm_mem : Complex.I • hermiteMultiSchwartz N m ∈ schwartzSaturationSubspace N j₀ :=
          ih j₀ (by omega) m rfl
        have hstep_mem :
            Complex.I • schwartzMomentumOp N k (Complex.I • hermiteMultiSchwartz N m) ∈
              schwartzSaturationSubspace N (j₀ + 1) := by
          rw [schwartzSaturationSubspace_succ]
          refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k ?_)
          exact Submodule.mem_map_of_mem hm_mem
        have hprev_mem :
            Real.sqrt ((m k : ℝ) / 2) •
                (Complex.I • hermiteMultiSchwartz N (Function.update m k (m k - 1))) ∈
              schwartzSaturationSubspace N (j₀ + 1) := by
          rcases eq_or_ne (m k) 0 with hmk0 | hmk_pos
          · simp [hmk0]
          · let m' : Fin N → ℕ := Function.update m k (m k - 1)
            have hsum_m' : ∑ r : Fin N, m' r + 1 = j₀ := by
              dsimp only [j₀, m']
              rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ k),
                ← Finset.add_sum_erase Finset.univ (Function.update m k (m k - 1))
                  (Finset.mem_univ k), Function.update_self]
              have herase :
                  ∑ r ∈ Finset.univ.erase k, Function.update m k (m k - 1) r =
                    ∑ r ∈ Finset.univ.erase k, m r := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
              rw [herase]
              omega
            have hm'_mem :
                Complex.I • hermiteMultiSchwartz N m' ∈
                  schwartzSaturationSubspace N (∑ r : Fin N, m' r) :=
              ih (∑ r : Fin N, m' r) (by omega) m' rfl
            exact Submodule.smul_mem _ _
              (monotone_schwartzSaturationSubspace N (by omega) hm'_mem)
        have hcomb :
            Real.sqrt (((m k : ℝ) + 1) / 2) •
                (Complex.I • hermiteMultiSchwartz N (Function.update m k (m k + 1))) ∈
              schwartzSaturationSubspace N (j₀ + 1) := by
          have hid := I_smul_schwartzMomentumOp_I_smul_hermiteMultiSchwartz N k m
          have heq :
              Real.sqrt (((m k : ℝ) + 1) / 2) •
                  (Complex.I • hermiteMultiSchwartz N (Function.update m k (m k + 1))) =
                Complex.I • schwartzMomentumOp N k (Complex.I • hermiteMultiSchwartz N m) +
                  Real.sqrt ((m k : ℝ) / 2) •
                    (Complex.I • hermiteMultiSchwartz N (Function.update m k (m k - 1))) := by
            rw [hid, sub_add_cancel]
          rw [heq]
          exact Submodule.add_mem _ hstep_mem hprev_mem
        have hc_pos : 0 < Real.sqrt (((m k : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
        have hfinal : Complex.I • hermiteMultiSchwartz N n =
            (Real.sqrt (((m k : ℝ) + 1) / 2))⁻¹ •
              (Real.sqrt (((m k : ℝ) + 1) / 2) •
                (Complex.I • hermiteMultiSchwartz N (Function.update m k (m k + 1)))) := by
          rw [hm_upd, inv_smul_smul₀ hc_pos.ne']
        rw [hj_eq, hfinal]
        exact Submodule.smul_mem _ _ hcomb

/-- Saturation subspaces `\mathcal{H}_j \subset H^s(\mathbb{R}^N, \mathbb{C})` (eq. (5.2)),
obtained as the image of `\mathcal{H}_j^{\mathcal{S}}` under the continuous Schwartz-to-Sobolev
embedding. -/
@[expose] def saturationSubspace (N : ℕ) (s : ℝ) (j : ℕ) : Submodule ℝ (StateSpace N s) :=
  (schwartzSaturationSubspace N j).map
    ((SchwartzMap.toBesselPotentialSpaceCLM (E := Space N) (F := ℂ) s 2).restrictScalars
      ℝ).toLinearMap

theorem saturationSubspace_def (N : ℕ) (s : ℝ) (j : ℕ) :
    saturationSubspace N s j =
      (schwartzSaturationSubspace N j).map
        ((SchwartzMap.toBesselPotentialSpaceCLM (E := Space N) (F := ℂ) s 2).restrictScalars
          ℝ).toLinearMap :=
  rfl

/-- Base subspace `\mathcal{H}_0 = \mathrm{span}_{\mathbb{R}}\{i h_{0,\dots,0}\}` in
`StateSpace N s` (eq. (5.2)). -/
theorem saturationSubspace_zero (N : ℕ) (s : ℝ) :
    saturationSubspace N s 0 =
      Submodule.span ℝ {imagOfRealState s (hermiteMultiRealSobolev N s 0)} := by
  rw [saturationSubspace, schwartzSaturationSubspace_zero, Submodule.map_span,
    Set.image_singleton]
  congr 2
  change SchwartzMap.toBesselPotentialSpaceCLM s 2 (Complex.I • hermiteMultiSchwartz N 0) = _
  rw [map_smul, imagOfRealState_hermiteMultiRealSobolev, hermiteMultiSobolev_def']

theorem monotone_saturationSubspace (N : ℕ) (s : ℝ) : Monotone (saturationSubspace N s) :=
  fun _ _ h ↦ Submodule.map_mono (monotone_schwartzSaturationSubspace N h)

/-- Membership in `\mathcal{H}_0` characterizes scalar multiples `α • (i h_{0,\dots,0})`. -/
theorem mem_saturationSubspace_zero_iff (N : ℕ) (s : ℝ) (φ : StateSpace N s) :
    φ ∈ saturationSubspace N s 0 ↔
      ∃ α : ℝ, φ = α • (Complex.I • hermiteMultiSobolev N s 0) := by
  rw [saturationSubspace_zero, Submodule.mem_span_singleton,
    imagOfRealState_hermiteMultiRealSobolev]
  exact exists_congr fun _ ↦ eq_comm

/-- Saturation space `\mathcal{H}_\infty = \bigcup_{j=0}^\infty \mathcal{H}_j` in
`StateSpace N s` (eq. (5.3)). -/
@[expose] def saturationUnion (N : ℕ) (s : ℝ) : Submodule ℝ (StateSpace N s) :=
  ⨆ j : ℕ, saturationSubspace N s j

theorem saturationUnion_def (N : ℕ) (s : ℝ) :
    saturationUnion N s = ⨆ j : ℕ, saturationSubspace N s j :=
  rfl

theorem mem_saturationUnion_iff (N : ℕ) (s : ℝ) (φ : StateSpace N s) :
    φ ∈ saturationUnion N s ↔ ∃ j : ℕ, φ ∈ saturationSubspace N s j := by
  rw [saturationUnion_def,
    Submodule.mem_iSup_of_directed _ (monotone_saturationSubspace N s).directed_le]

/-- Every imaginary Hermite basis function `i h_{\vec{n}}` lies in `\mathcal{H}_{|\vec{n}|}`. -/
theorem imagOfRealState_hermiteMultiRealSobolev_mem_saturationSubspace (N : ℕ) (s : ℝ)
    (n : Fin N → ℕ) :
    imagOfRealState s (hermiteMultiRealSobolev N s n) ∈
      saturationSubspace N s (∑ k : Fin N, n k) := by
  rw [imagOfRealState_hermiteMultiRealSobolev]
  have hmem := I_smul_hermiteMultiSchwartz_mem_schwartzSaturationSubspace N n
  have hmap := Submodule.mem_map_of_mem
    (f := ((SchwartzMap.toBesselPotentialSpaceCLM (E := Space N) (F := ℂ) s 2).restrictScalars
      ℝ).toLinearMap) hmem
  simpa [saturationSubspace, hermiteMultiSobolev_def', map_smul] using hmap

/-- Every imaginary Hermite basis function `i h_{\vec{n}}` lies in the saturation space
`\mathcal{H}_\infty`. -/
theorem imagOfRealState_hermiteMultiRealSobolev_mem_saturationUnion (N : ℕ) (s : ℝ)
    (n : Fin N → ℕ) :
    imagOfRealState s (hermiteMultiRealSobolev N s n) ∈ saturationUnion N s :=
  Submodule.mem_iSup_of_mem (∑ k : Fin N, n k)
    (imagOfRealState_hermiteMultiRealSobolev_mem_saturationSubspace N s n)

private lemma isImagBesselPotential_of_mem_schwartzSaturationSubspace (N : ℕ) (j : ℕ)
    {φ : 𝓢(Space N, ℂ)} (hφ : φ ∈ schwartzSaturationSubspace N j) :
    ∀ x : Space N, (φ x).re = 0 := by
  induction j generalizing φ with
  | zero =>
      rw [schwartzSaturationSubspace_zero, Submodule.mem_span_singleton] at hφ
      obtain ⟨r, rfl⟩ := hφ
      intro x
      simp [Complex.real_smul, hermiteMultiSchwartz_apply]
  | succ j ih =>
      rw [mem_schwartzSaturationSubspace_succ_iff] at hφ
      obtain ⟨φ₀, ψ, hφ₀, hψ, rfl⟩ := hφ
      intro x
      simp only [add_apply, smul_apply, Complex.add_re, smul_eq_mul,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        sum_apply]
      rw [ih hφ₀ x, zero_add, neg_eq_zero]
      change Complex.imCLM (∑ k : Fin N, (schwartzMomentumOp N k (ψ k)) x) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change ((schwartzMomentumOp N k (ψ k)) x).im = 0
      rw [schwartzMomentumOp_apply, smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hre_zero : (fun y : Space N ↦ (ψ k y).re) = 0 := by
        funext y; exact ih (hψ k) y
      have hfderiv_re :
          (fderiv ℝ (ψ k) x (EuclideanSpace.single k (1 : ℝ))).re =
            fderiv ℝ (fun y : Space N ↦ (ψ k y).re) x (EuclideanSpace.single k (1 : ℝ)) := by
        have hcomp := Complex.reCLM.hasFDerivAt.comp x (ψ k).differentiableAt.hasFDerivAt
        exact (congrFun (congrArg DFunLike.coe hcomp.fderiv) (EuclideanSpace.single k (1 : ℝ))).symm
      rw [hfderiv_re, hre_zero]
      simp

/-- Every state in `\mathcal{H}_\infty` is purely imaginary (`IsImagBesselPotential`). -/
theorem isImagBesselPotential_of_mem_saturationUnion (N : ℕ) (s : ℝ) {ψ : StateSpace N s}
    (hψ : ψ ∈ saturationUnion N s) :
    IsImagBesselPotential ψ := by
  induction hψ using Submodule.iSup_induction' with
  | mem j u hu =>
      rcases Submodule.mem_map.mp hu with ⟨φ, hφ, rfl⟩
      rw [isImagBesselPotential_iff,
        ProbabilityTheory.isRealBesselPotential_iff_toDistr_im_eq_zero]
      intro η hη
      change ((Complex.I • SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toDistr η).im = 0
      rw [BesselPotentialSpace.toDistr_smul, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add]
      change (SchwartzMap.toTemperedDistributionCLM (Space N) ℂ volume φ η).re = 0
      rw [SchwartzMap.coe_apply]
      have hint : Integrable (fun x : Space N ↦ η x • φ x) volume :=
        (η.memLp 2 volume).integrable_mul (φ.memLp 2 volume)
      change Complex.reCLM (∫ x : Space N, η x • φ x) = 0
      rw [← Complex.reCLM.integral_comp_comm hint]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (η x * φ x).re = 0
      rw [Complex.mul_re, hη x, isImagBesselPotential_of_mem_schwartzSaturationSubspace N j hφ x,
        mul_zero, zero_mul, sub_self]
  | zero =>
      rw [isImagBesselPotential_iff, smul_zero]
      exact ProbabilityTheory.isRealBesselPotential_zero
  | add u v _ _ ihu ihv =>
      rw [isImagBesselPotential_iff, smul_add]
      exact ihu.add ihv

/-- **Lemma 5.2 (`lem:density`).** For every `s \ge 0`, every purely imaginary state
`\psi \in H^s(\mathbb{R}^N, i\mathbb{R})` lies in the topological closure of the saturation space
`\mathcal{H}_\infty = \bigcup_{j=0}^\infty \mathcal{H}_j`. -/
theorem dense_saturationUnion (N : ℕ) {s : ℝ} (hs : 0 ≤ s) {ψ : StateSpace N s}
    (hψ : IsImagBesselPotential ψ) :
    ψ ∈ (saturationUnion N s).topologicalClosure := by
  let φ : RealStateSpace N s :=
    ⟨-Complex.I • ψ, by
      rw [ProbabilityTheory.mem_realBesselSubmodule_iff, neg_smul]
      exact ProbabilityTheory.IsRealBesselPotential.neg hψ⟩
  have hφ_eq : imagOfRealState s φ = ψ := by
    rw [imagOfRealState_def']
    change Complex.I • (-Complex.I • ψ) = ψ
    rw [neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [← hφ_eq]
  have him_cont : Continuous (imagOfRealState (N := N) s) := by
    change Continuous fun u : RealStateSpace N s ↦ Complex.I • (u : StateSpace N s)
    exact (continuous_const (y := Complex.I)).smul (@continuous_subtype_val (StateSpace N s) _ _)
  have hdense_real := dense_span_hermiteMultiReal N hs
  have hφ_mem :
      φ ∈ (Submodule.span ℝ (Set.range (hermiteMultiRealSobolev N s))).topologicalClosure := by
    rw [hdense_real]
    exact Submodule.mem_top
  change φ ∈ closure ((Submodule.span ℝ (Set.range (hermiteMultiRealSobolev N s)) :
    Submodule ℝ (RealStateSpace N s)) : Set (RealStateSpace N s)) at hφ_mem
  change imagOfRealState s φ ∈ closure ((saturationUnion N s : Submodule ℝ (StateSpace N s)) :
    Set (StateSpace N s))
  have hmap_sub :
      imagOfRealState s ''
          ((Submodule.span ℝ (Set.range (hermiteMultiRealSobolev N s)) :
            Submodule ℝ (RealStateSpace N s)) : Set (RealStateSpace N s)) ⊆
        (saturationUnion N s : Set (StateSpace N s)) := by
    rintro _ ⟨u, hu, rfl⟩
    change imagOfRealState s u ∈ saturationUnion N s
    induction hu using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨n, rfl⟩
        exact imagOfRealState_hermiteMultiRealSobolev_mem_saturationUnion N s n
    | zero =>
        rw [imagOfRealState_def', ZeroMemClass.coe_zero, smul_zero]
        exact Submodule.zero_mem _
    | add u v _ _ ihu ihv =>
        have hadd : imagOfRealState s (u + v) = imagOfRealState s u + imagOfRealState s v := by
          simp [imagOfRealState_def', smul_add]
        rw [hadd]
        exact Submodule.add_mem _ ihu ihv
    | smul r u _ ihu =>
        have hsmul : imagOfRealState s (r • u) = r • imagOfRealState s u := by
          simp only [imagOfRealState_def', SetLike.val_smul]
          exact smul_comm Complex.I r (u : StateSpace N s)
        rw [hsmul]
        exact Submodule.smul_mem _ r ihu
  exact closure_mono hmap_sub (image_closure_subset_closure_image him_cont ⟨φ, hφ_mem, rfl⟩)

/-- Range form of Lemma 5.2: `i \cdot H^s(\mathbb{R}^N, \mathbb{R}) \subseteq
\overline{\mathcal{H}_\infty}` for `s \ge 0`. -/
theorem range_imagOfRealState_subset_topologicalClosure_saturationUnion (N : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    Set.range (imagOfRealState (N := N) s) ⊆ (saturationUnion N s).topologicalClosure := by
  rintro _ ⟨φ, rfl⟩
  exact dense_saturationUnion N hs (isImagBesselPotential_imagOfRealState s φ)

end Papers.arxiv_2307_15819
