module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2308_00385.LiouvilleSets

/-!
# Discretized Hardy Uncertainty Principle for the Gabor Transform

This module proves the discretized Gabor-transform Hardy uncertainty principle and its supporting
conjugation-sampling and constant-inverse Bargmann identities for Philipp Grohs, Lukas Liehr, and
Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville sets"*
(`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), under standard Lean axioms.

## Main declarations

- `isSamplingSet_bargmannFock_conj`, `isSamplingSet_bargmannFock_conj_iff`: stability of
  `RKHS.IsSamplingSet (Complex.BargmannFockSpace α)` under complex conjugation.
- `isFockLiouvilleSet_conj_iff`, `isFockLiouvilleSet_univ`: conjugation invariance of
  `IsFockLiouvilleSet α` and the full-plane Liouville witness `Set.univ`.
- `bargmannTransformPi_gaussianWindowLp`, `bargmannTransformPi_symm_of_eq_const`,
  `eq_smul_gaussianWindowLp_of_bargmannTransformPi_eq_const`,
  `ae_eq_gaussian_of_bargmannTransformPi_eq_const`: evaluation of `Gabor.bargmannTransformPi` on
  `Gabor.gaussianWindowLp` as `1`, and inversion of constant Fock elements to `c * exp (-π x²)`.
- `norm_bargmannTransformPi_conj`, `gabor_hardy_uncertainty_of_liouville`,
  `gabor_hardy_uncertainty`, `norm_gaborTransform_gaussian_eq`,
  `norm_gaborTransform_gaussian_le`: discretized Gabor Hardy uncertainty principle and converse
  sharpness `‖𝒢f(z)‖ = (‖c‖ / √2) exp (-(π/2) ‖z‖²)`.
- `literalBargmannTransform`, `literalBargmannTransform_gaussianWindowLp_ne_unitary`,
  `literalBargmannTransform_gaussianExp_ne_one`: counterexample showing the unscaled display
  formula in `main.tex:103` omits the factor `2^{1/4}`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 1 (`main.tex:102-105`, `\label{eq:BargmannTransform}`): `literalBargmannTransform`,
  `literalBargmannTransform_gaussianWindowLp_ne_unitary`.
- Section 2.3 (`main.tex:294-300`, `\label{cor:Hardy}`) and Section 4.2 (`main.tex:662-672`):
  `isSamplingSet_bargmannFock_conj`, `bargmannTransformPi_gaussianWindowLp`,
  `gabor_hardy_uncertainty_of_liouville`, `gabor_hardy_uncertainty`,
  `norm_gaborTransform_gaussian_le`, `literalBargmannTransform_gaussianExp_ne_one`.

## Formalization notes

In `main.tex:102-105` (`\label{eq:BargmannTransform}`) and `main.tex:671`, the Gabor transform is
defined with the unnormalized Gaussian window `e^{-π (t - x)²}` (`L²`-norm `2^{-1/4}`), while
`ℬf(z)` omits the prefactor `2^{1/4}`: under the literal formula `literalBargmannTransform`, the
operator scales norms by `2^{-1/4}` rather than being unitary onto `F_π(ℂ)` and maps `e^{-π x²}` to
`1 / √2` rather than `1`. Using the canonical unitary `Gabor.bargmannTransformPi` preserves exact
unitarity and leaves the conclusion `f(x) = c e^{-π x²}` unchanged.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Conjugate-Reflection on Bargmann--Fock Space and Sampling Invariance -/

private lemma differentiable_conj_comp_conj {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (fun z : ℂ ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) := by
  intro z
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv F (starRingEnd ℂ z))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hF_deriv := (hasDerivAt_iff_tendsto_slope_zero).mp (hF (starRingEnd ℂ z)).hasDerivAt
  have hconj_nhds : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (starRingEnd ℂ)
      (by nth_rw 3 [← map_zero (starRingEnd ℂ)]
          exact (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun w hw ↦ by simpa using hw)
  refine ((Complex.continuous_conj.tendsto _).comp (hF_deriv.comp hconj_nhds)).congr fun w ↦ ?_
  dsimp only [Function.comp_def, smul_eq_mul]
  rw [map_mul, map_inv₀, starRingEnd_self_apply, map_sub, map_add]

private lemma memLp_conj_comp_conj {α : ℝ} [hα : Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) :
    MemLp (fun z : ℂ ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) 2
      (Complex.gaussianPlanarMeasure α) := by
  have hdiff := differentiable_conj_comp_conj F.differentiable
  rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
    Complex.integrable_gaussianPlanarMeasure_iff hα.out.le]
  have hInt := (Complex.integrable_gaussianPlanarMeasure_iff hα.out.le).mp F.integrable_norm_sq
  refine (((Complex.conjLIE.measurePreserving).integrable_comp_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding).mpr hInt).congr (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def]; simp only [Complex.conjLIE_apply, Complex.norm_conj]

private def fockConjReflect {α : ℝ} [Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) : Complex.BargmannFockSpace α :=
  Complex.BargmannFockSpace.ofEntire (differentiable_conj_comp_conj F.differentiable)
    (memLp_conj_comp_conj F)

private lemma fockConjReflect_apply {α : ℝ} [Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) (z : ℂ) :
    fockConjReflect F z = starRingEnd ℂ (F (starRingEnd ℂ z)) :=
  Complex.BargmannFockSpace.ofEntire_apply _ _ z

private lemma norm_fockConjReflect {α : ℝ} [hα : Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) : ‖fockConjReflect F‖ = ‖F‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.BargmannFockSpace.norm_sq_eq_integral,
    Complex.BargmannFockSpace.norm_sq_eq_integral,
    Complex.integral_gaussianPlanarMeasure hα.out.le,
    Complex.integral_gaussianPlanarMeasure hα.out.le]
  let g : ℂ → ℝ := fun w ↦ ((α / Real.pi) * Real.exp (-α * ‖w‖ ^ 2)) • ‖F w‖ ^ 2
  have heq : (fun z : ℂ ↦
      ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖fockConjReflect F z‖ ^ 2) =
      g ∘ Complex.conjLIE := by
    ext z; dsimp only [g, Function.comp_def]
    simp only [fockConjReflect_apply, Complex.conjLIE_apply, Complex.norm_conj]
  rw [heq]; exact (Complex.conjLIE.measurePreserving).integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding g

/-- If `Λ ⊆ ℂ` is a set of stable sampling with frame bounds `(A, B)` for
`Complex.BargmannFockSpace α`, then so is its complex-conjugate image `starRingEnd ℂ '' Λ`. -/
theorem isSamplingSet_bargmannFock_conj {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} {A B : ℝ}
    (hΛ : RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Λ A B) :
    RKHS.IsSamplingSet (Complex.BargmannFockSpace α) (starRingEnd ℂ '' Λ) A B := by
  rw [RKHS.isSamplingSet_iff] at hΛ ⊢
  rcases hΛ with ⟨hA, hAB, _, hframe⟩
  refine ⟨hA, hAB, fun z _ ↦ Complex.scalarKer_bargmannFockSpace_ne_zero α z, fun F ↦ ?_⟩
  let σ : Λ ≃ (starRingEnd ℂ '' Λ) := Equiv.Set.image (starRingEnd ℂ) Λ (starRingEnd ℂ).injective
  have hterm : (fun y : starRingEnd ℂ '' Λ ↦
      ‖F y‖ ^ 2 / ‖RKHS.scalarKer (Complex.BargmannFockSpace α) y‖ ^ 2) ∘ σ =
      fun x : Λ ↦ ‖fockConjReflect F x‖ ^ 2 /
        ‖RKHS.scalarKer (Complex.BargmannFockSpace α) x‖ ^ 2 := by
    ext x
    simp only [Function.comp_def, σ, Equiv.Set.image_apply, fockConjReflect_apply,
      Complex.scalarKer_bargmannFockSpace, Complex.norm_fockKernel, Complex.norm_conj]
  obtain ⟨hsum, hlow, hhigh⟩ := hframe (fockConjReflect F)
  have htsum : (∑' y : starRingEnd ℂ '' Λ,
      ‖F y‖ ^ 2 / ‖RKHS.scalarKer (Complex.BargmannFockSpace α) y‖ ^ 2) =
      ∑' x : Λ, ‖fockConjReflect F x‖ ^ 2 /
        ‖RKHS.scalarKer (Complex.BargmannFockSpace α) x‖ ^ 2 := by
    rw [← σ.tsum_eq]; exact tsum_congr (congrFun hterm)
  rw [norm_fockConjReflect] at hlow hhigh
  exact ⟨by rwa [← σ.summable_iff, hterm], htsum ▸ hlow, htsum ▸ hhigh⟩

/-- Complex conjugation preserves `(A, B)`-sampling sets in `Complex.BargmannFockSpace α`. -/
theorem isSamplingSet_bargmannFock_conj_iff {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) (A B : ℝ) :
    RKHS.IsSamplingSet (Complex.BargmannFockSpace α) (starRingEnd ℂ '' Λ) A B ↔
      RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Λ A B := by
  refine ⟨fun h ↦ ?_, isSamplingSet_bargmannFock_conj⟩
  have h2 := isSamplingSet_bargmannFock_conj h
  rwa [Set.image_image, show (fun x : ℂ ↦ starRingEnd ℂ (starRingEnd ℂ x)) = id from
    funext starRingEnd_self_apply, Set.image_id] at h2

/-- Complex conjugation preserves `IsFockLiouvilleSet α`. -/
theorem isFockLiouvilleSet_conj_iff {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) :
    IsFockLiouvilleSet α (starRingEnd ℂ '' Λ) ↔ IsFockLiouvilleSet α Λ := by
  have himp : ∀ S : Set ℂ, IsFockLiouvilleSet α S →
      IsFockLiouvilleSet α (starRingEnd ℂ '' S) := by
    intro S hS; rw [isFockLiouvilleSet_iff] at hS ⊢; intro F ⟨M, hM⟩
    obtain ⟨c, hc⟩ := hS (fockConjReflect F) ⟨M, fun z hz ↦ by
      rw [fockConjReflect_apply, Complex.norm_conj]
      exact hM (starRingEnd ℂ z) ⟨z, hz, rfl⟩⟩
    exact ⟨starRingEnd ℂ c, fun z ↦ by
      simpa [fockConjReflect_apply] using congrArg (starRingEnd ℂ) (hc (starRingEnd ℂ z))⟩
  refine ⟨fun h ↦ ?_, himp Λ⟩
  have h2 := himp (starRingEnd ℂ '' Λ) h
  rwa [Set.image_image, show (fun x : ℂ ↦ starRingEnd ℂ (starRingEnd ℂ x)) = id from
    funext starRingEnd_self_apply, Set.image_id] at h2

/-- The full plane `Set.univ` is a Liouville set for `Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_univ (α : ℝ) [Fact (0 < α)] : IsFockLiouvilleSet α Set.univ := by
  rw [isFockLiouvilleSet_iff]; intro F ⟨M, hM⟩
  refine ⟨F 0, fun z ↦ F.differentiable.apply_eq_apply_of_bounded ?_ z 0⟩
  exact isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨w, rfl⟩; exact hM w (mem_univ w)⟩

/-! ### 2. Bargmann Transform of the Gaussian Window and Constant Inversion -/

/-- The `π`-scaled Bargmann transform sends the normalized Gaussian window
`Gabor.gaussianWindowLp` to the constant function `1` on `ℂ`. -/
theorem bargmannTransformPi_gaussianWindowLp (z : ℂ) :
    Gabor.bargmannTransformPi Gabor.gaussianWindowLp z = 1 := by
  rw [Gabor.bargmannTransformPi_apply]
  have hint : (∫ t : ℝ, (Gabor.gaussianWindowLp : ℝ → ℂ) t *
      Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
        (Real.pi / 2 : ℂ) * z ^ 2)) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp ((-2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * z) * (t : ℂ) + (-(Real.pi / 2 : ℂ) * z ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Gabor.coeFn_gaussianWindowLp.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, Gabor.gaussianWindow_apply]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hre : (-2 * (Real.pi : ℂ)).re < 0 := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Left.neg_neg_iff]
    linarith [Real.pi_pos]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [hint, ← mul_assoc, integral_cexp_quadratic hre]
  have hexp0 : -(Real.pi / 2 : ℂ) * z ^ 2 -
      (2 * (Real.pi : ℂ) * z) ^ 2 / (4 * (-2 * (Real.pi : ℂ))) = 0 := by
    field_simp [hpi_ne]; ring
  have hquot : (Real.pi : ℂ) / -(-2 * (Real.pi : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
    field_simp [hpi_ne]; norm_num
  have hprod_quarter : ((2 : ℝ) ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ)) = Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  rw [hexp0, Complex.exp_zero, mul_one, hquot,
    show (1 : ℂ) / 2 = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    hprod_quarter, Real.inv_rpow zero_le_two, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', Complex.ofReal_one]

/-- In `Complex.BargmannFockSpace Real.pi`, the Bargmann transform of `Gabor.gaussianWindowLp`
equals the zeroth monomial `Complex.fockMonomial Real.pi 0`. -/
theorem bargmannTransformPi_gaussianWindowLp_eq_fockMonomial_zero :
    Gabor.bargmannTransformPi Gabor.gaussianWindowLp = Complex.fockMonomial Real.pi 0 := by
  ext z; simp [bargmannTransformPi_gaussianWindowLp, Complex.fockMonomial_apply]

/-- Any `f : L²(ℝ, ℂ)` whose `π`-scaled Bargmann transform is identically equal to `c₀` equals
`c₀ • Gabor.gaussianWindowLp` in `L²(ℝ, ℂ)`. -/
theorem eq_smul_gaussianWindowLp_of_bargmannTransformPi_eq_const
    {f : Lp ℂ 2 (volume : Measure ℝ)} {c₀ : ℂ}
    (hf : ∀ z : ℂ, Gabor.bargmannTransformPi f z = c₀) :
    f = c₀ • Gabor.gaussianWindowLp := by
  apply Gabor.bargmannTransformPi.injective
  rw [map_smul]; ext z; simp [hf z, bargmannTransformPi_gaussianWindowLp]

/-- Inverse Bargmann formula on constant Fock functions: if `F z = c₀` for all `z : ℂ`, then
`Gabor.bargmannTransformPi.symm F = c₀ • Gabor.gaussianWindowLp`. -/
theorem bargmannTransformPi_symm_of_eq_const {F : Complex.BargmannFockSpace Real.pi} {c₀ : ℂ}
    (hF : ∀ z : ℂ, F z = c₀) :
    Gabor.bargmannTransformPi.symm F = c₀ • Gabor.gaussianWindowLp := by
  apply Gabor.bargmannTransformPi.injective
  rw [Gabor.bargmannTransformPi.apply_symm_apply, map_smul]
  ext z; simp [hF z, bargmannTransformPi_gaussianWindowLp]

/-- Any `f : L²(ℝ, ℂ)` whose `π`-scaled Bargmann transform is constant is almost everywhere equal
to a scalar multiple `x ↦ c * exp (-π x²)`. -/
theorem ae_eq_gaussian_of_bargmannTransformPi_eq_const
    {f : Lp ℂ 2 (volume : Measure ℝ)} {c₀ : ℂ}
    (hf : ∀ z : ℂ, Gabor.bargmannTransformPi f z = c₀) :
    (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      (c₀ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  rw [eq_smul_gaussianWindowLp_of_bargmannTransformPi_eq_const hf]
  filter_upwards [Lp.coeFn_smul c₀ Gabor.gaussianWindowLp, Gabor.coeFn_gaussianWindowLp]
    with x hx hg
  dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [hx, hg, Gabor.gaussianWindow_apply]; push_cast; ring_nf

/-! ### 3. Discretized Gabor Hardy Uncertainty Principle -/

/-- Exact modulus relation between `Gabor.bargmannTransformPi f (conj z)` and
`gaborTransform f z.re z.im`. -/
theorem norm_bargmannTransformPi_conj (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    ‖Gabor.bargmannTransformPi f (starRingEnd ℂ z)‖ =
      (2 : ℝ) ^ (1 / 4 : ℝ) * ‖gaborTransform f z.re z.im‖ *
        Real.exp (Real.pi / 2 * ‖z‖ ^ 2) := by
  have hid := congrArg norm (gaborTransform_mul_bargmannEta f (starRingEnd ℂ z))
  simp only [Complex.conj_re, Complex.conj_im, neg_neg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), Gabor.norm_bargmannEta,
    Complex.norm_conj] at hid
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
  calc ‖Gabor.bargmannTransformPi f (starRingEnd ℂ z)‖
      = (2 : ℝ) ^ (1 / 4 : ℝ) * (((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ *
          ‖Gabor.bargmannTransformPi f (starRingEnd ℂ z)‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    _ = _ := by rw [← hid]; ring

/-- Discretized Hardy uncertainty principle for the Gabor transform parameterized by the
Liouville property of `starRingEnd ℂ '' Λ` in `Complex.BargmannFockSpace Real.pi`: if
`‖𝒢f(z)‖ ≤ C exp (-(π/2) ‖z‖²)` on `Λ`, then `f(x) = c exp (-π x²)` almost everywhere. -/
theorem gabor_hardy_uncertainty_of_liouville {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet Real.pi (starRingEnd ℂ '' Λ)) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hbound : ∃ C ≥ 0, ∀ z ∈ Λ,
      ‖gaborTransform f z.re z.im‖ ≤ C * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) :
    ∃ c : ℂ, (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  rcases hbound with ⟨C, _, hC⟩
  have hb : ∃ M : ℝ, ∀ w ∈ starRingEnd ℂ '' Λ, ‖Gabor.bargmannTransformPi f w‖ ≤ M := by
    refine ⟨(2 : ℝ) ^ (1 / 4 : ℝ) * C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; rw [norm_bargmannTransformPi_conj]
    calc (2 : ℝ) ^ (1 / 4 : ℝ) * ‖gaborTransform f z.re z.im‖ * Real.exp (Real.pi / 2 * ‖z‖ ^ 2)
        ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (C * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) *
            Real.exp (Real.pi / 2 * ‖z‖ ^ 2) := by gcongr; exact hC z hz
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * C *
            Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2 + Real.pi / 2 * ‖z‖ ^ 2) := by
          rw [Real.exp_add]; ring
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * C := by
          rw [show -(Real.pi / 2) * ‖z‖ ^ 2 + Real.pi / 2 * ‖z‖ ^ 2 = 0 by ring,
            Real.exp_zero, mul_one]
  obtain ⟨c₀, hc₀⟩ := isFockLiouvilleSet_iff.mp hΛ (Gabor.bargmannTransformPi f) hb
  exact ⟨c₀ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    ae_eq_gaussian_of_bargmannTransformPi_eq_const hc₀⟩

/-- Every Gaussian multiple `x ↦ c * exp (-π x²)` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_mul_exp_neg_pi_sq (c : ℂ) :
    MemLp (fun x : ℝ ↦ c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) 2
      (volume : Measure ℝ) := by
  have h2 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : (fun x : ℝ ↦ c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ (c * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹) * Gabor.gaussianWindow x := by
    ext x; rw [Gabor.gaussianWindow_apply]; push_cast
    rw [← mul_assoc, mul_assoc c, inv_mul_cancel₀ h2, mul_one, neg_mul]
  rw [heq]; exact Gabor.memLp_two_gaussianWindow.const_mul _

/-- Exact Gaussian Gabor modulus formula: if `f(x) = c * exp (-π x²)` almost everywhere, then
`‖𝒢f(z.re, z.im)‖ = (‖c‖ / √2) * exp (-(π/2) ‖z‖²)` for every `z ∈ ℂ`. -/
theorem norm_gaborTransform_gaussian_eq {f : Lp ℂ 2 (volume : Measure ℝ)} {c : ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (z : ℂ) :
    ‖gaborTransform f z.re z.im‖ =
      (‖c‖ / Real.sqrt 2) * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) := by
  set c₀ : ℂ := c * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹
  have h2_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hfeq : f = c₀ • Gabor.gaussianWindowLp := by
    rw [Lp.ext_iff]
    filter_upwards [hf, Lp.coeFn_smul c₀ Gabor.gaussianWindowLp, Gabor.coeFn_gaussianWindowLp]
      with x hfx hsmul hg
    dsimp only [Pi.smul_apply, smul_eq_mul, c₀] at hsmul ⊢
    rw [hfx, hsmul, hg, Gabor.gaussianWindow_apply]; push_cast
    rw [mul_assoc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h2_pos.ne'), neg_mul]
  have hrel := norm_bargmannTransformPi_conj f z
  have hBz : Gabor.bargmannTransformPi f (starRingEnd ℂ z) = c₀ := by
    rw [hfeq, map_smul]; simp [bargmannTransformPi_gaussianWindowLp]
  rw [hBz] at hrel; dsimp only [c₀] at hrel
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2_pos.le] at hrel
  have hprod : ((2 : ℝ) ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ)) = Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hmul : ‖gaborTransform f z.re z.im‖ * Real.exp (Real.pi / 2 * ‖z‖ ^ 2) =
      ‖c‖ / Real.sqrt 2 := by
    rw [← hprod, eq_div_iff (mul_ne_zero h2_pos.ne' h2_pos.ne')]
    linear_combination -(2 : ℝ) ^ (1 / 4 : ℝ) * hrel +
      ‖c‖ * inv_mul_cancel₀ h2_pos.ne'
  rw [← mul_inv_cancel_right₀ (Real.exp_pos (Real.pi / 2 * ‖z‖ ^ 2)).ne'
    ‖gaborTransform f z.re z.im‖, hmul, ← Real.exp_neg, neg_mul]

/-- Converse direction and sharpness for Hardy's uncertainty principle: every Gaussian multiple
`f(x) = c * exp (-π x²)` satisfies the Gaussian Gabor decay bound on every `Λ ⊆ ℂ` with optimal
constant `C = ‖c‖ / √2 ≥ 0` (attained with equality everywhere). -/
theorem norm_gaborTransform_gaussian_le {f : Lp ℂ 2 (volume : Measure ℝ)} {c : ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (Λ : Set ℂ) :
    (0 ≤ ‖c‖ / Real.sqrt 2) ∧
      ∀ z ∈ Λ, ‖gaborTransform f z.re z.im‖ =
          (‖c‖ / Real.sqrt 2) * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) ∧
        ‖gaborTransform f z.re z.im‖ ≤
          (‖c‖ / Real.sqrt 2) * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2) :=
  ⟨by positivity, fun z _ ↦ ⟨norm_gaborTransform_gaussian_eq hf z,
    (norm_gaborTransform_gaussian_eq hf z).le⟩⟩

/-- Discretized Hardy uncertainty principle for the Gabor transform: if `Λ ⊆ ℂ` is a set of stable
sampling for `Complex.BargmannFockSpace Real.pi` and `f : L²(ℝ, ℂ)` satisfies
`‖𝒢f(z.re, z.im)‖ ≤ C * exp (-(π/2) ‖z‖²)` on `Λ`, then `f(x) = c * exp (-π x²)` almost everywhere
for some `c ∈ ℂ`. -/
theorem gabor_hardy_uncertainty {Λ : Set ℂ} {A B : ℝ}
    (hΛ : RKHS.IsSamplingSet (Complex.BargmannFockSpace Real.pi) Λ A B)
    {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hbound : ∃ C ≥ 0, ∀ z ∈ Λ,
      ‖gaborTransform f z.re z.im‖ ≤ C * Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) :
    ∃ c : ℂ, (f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      c * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) :=
  gabor_hardy_uncertainty_of_liouville
    (isFockLiouvilleSet_of_isSamplingSet (isSamplingSet_bargmannFock_conj hΛ)) hbound

/-- Unscaled Bargmann expression `𝒢f(z.re, -z.im) * exp (-π i z.re z.im + (π/2) ‖z‖²)` without the
`2^{1/4}` normalization factor. -/
def literalBargmannTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Complex.BargmannFockSpace Real.pi :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ • Gabor.bargmannTransformPi f

/-- Pointwise identity relating `literalBargmannTransform` to `gaborTransform` and
`Gabor.bargmannEta`. -/
@[simp, grind =]
theorem literalBargmannTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    literalBargmannTransform f z = gaborTransform f z.re (-z.im) * Gabor.bargmannEta z := by
  dsimp only [literalBargmannTransform]
  rw [gaborTransform_mul_bargmannEta]; simp

/-- The unscaled `literalBargmannTransform` is not isometric on `L²(ℝ, ℂ)`: on the unit-norm window
`Gabor.gaussianWindowLp`, its Fock norm is `2^{-1/4} ≠ ‖Gabor.gaussianWindowLp‖`. -/
theorem literalBargmannTransform_gaussianWindowLp_ne_unitary :
    ‖literalBargmannTransform Gabor.gaussianWindowLp‖ ≠ ‖Gabor.gaussianWindowLp‖ := by
  have hnorm_g : ‖Gabor.gaussianWindowLp‖ = 1 := by simp
  dsimp only [literalBargmannTransform]
  rw [norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Gabor.bargmannTransformPi.norm_map, hnorm_g, mul_one]
  intro heq
  have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := inv_eq_one.mp heq
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  linarith

/-- Under `literalBargmannTransform`, the unnormalized Gaussian `x ↦ exp (-π x²)` maps to the
constant `(√2)⁻¹ ≠ 1`. -/
theorem literalBargmannTransform_gaussianExp_ne_one (z : ℂ) :
    let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_two_mul_exp_neg_pi_sq 1).toLp
        (fun x : ℝ ↦ (1 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2))
    literalBargmannTransform f₀ z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      literalBargmannTransform f₀ z ≠ 1 := by
  intro f₀
  have h2_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hf₀_eq : f₀ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ • Gabor.gaussianWindowLp := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_two_mul_exp_neg_pi_sq 1).coeFn_toLp,
      Lp.coeFn_smul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ Gabor.gaussianWindowLp,
      Gabor.coeFn_gaussianWindowLp] with x hx hsm hg
    dsimp only [Pi.smul_apply, smul_eq_mul] at hsm ⊢
    rw [hx, one_mul, hsm, hg, Gabor.gaussianWindow_apply]; push_cast
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h2_pos.ne'), neg_mul]
  have hval : literalBargmannTransform f₀ z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hsm : literalBargmannTransform f₀ =
        ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹) •
          Gabor.bargmannTransformPi Gabor.gaussianWindowLp := by
      dsimp only [literalBargmannTransform]
      rw [hf₀_eq, map_smul, smul_smul]
    have hap : literalBargmannTransform f₀ z =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [hsm]; simp [bargmannTransformPi_gaussianWindowLp]
    rw [hap, ← mul_inv, ← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two,
      show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h1
  have hsqrt1 : ((Real.sqrt 2 : ℝ) : ℂ) = 1 := inv_eq_one.mp h1
  have hr : Real.sqrt 2 = 1 := Complex.ofReal_injective hsqrt1
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

end Papers.arxiv_2308_00385
