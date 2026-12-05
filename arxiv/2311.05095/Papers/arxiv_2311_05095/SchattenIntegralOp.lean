module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.RussoHausdorffYoung
public import Papers.arxiv_2311_05095.Convolution
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge
import TauCeti.Data.ENNReal.Holder

/-!
# Schatten $p$-Ideal Membership for $M_f \circ A_g$ (Remark A.3)

This module formalizes Remark A.3 (`main.tex`, lines 1426–1436)
of Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the Riesz
Composition Formula"* (`arXiv:2311.05095v1`) under standard Lean axioms, together with the
repair and counterexample for the printed Schatten norm bound at line 1433.

For $2 \le p < \infty$ with Hölder conjugate $q$ ($1 / p + 1 / q = 1$), $f \in L^p(\mathbb{R}^n)$,
and $g \in L^q(\mathbb{R}^n)$, the integral operator $(K_{f,g} u)(x) = f(x)(g * u)(x)$ acts
boundedly on $L^2(\mathbb{R}^n)$ by Young's inequality ($L^q * L^2 \subseteq L^r$ with
$1/r = 1/2 - 1/p$) followed by Hölder's inequality ($L^p \cdot L^r \subseteq L^2$). Applying
Russo's Hausdorff–Young theorem (`MeasureTheory.gauge_schatten_le_mixedKernelENorm`) together with
Young's inequality for Lebesgue convolution (`MeasureTheory.eLpNorm_lconvolution_le`) establishes
the corrected Schatten $p$-gauge estimate
$$\|K_{f,g}\|_{\mathcal{B}_p} \le \|f\|_{L^p} \|g\|_{L^q}.$$
A concrete counterexample at $n = 1$, $p = 4$ ($f = g = \mathbf{1}_{[0, 100]}$) refutes the
printed bound $\|K_{f,g}\|_{\mathcal{B}_p} \le \|f\|_{L^p} \|g\|_{L^p}$ at `main.tex:1433`.

## Main declarations

* `schattenIntegralOp`: bounded integral operator $K_{f,g} : L^2(\mathbb{R}^n) \to
  L^2(\mathbb{R}^n)$ for `2 ≤ p`, `p.HolderConjugate q`, `f ∈ L^p`, `g ∈ L^q`.
* `ae_integrable_convolution_of_memLp_conj`, `schattenIntegralOp_apply_ae`,
  `norm_schattenIntegralOp_le`, `inner_indicatorConstLp_schattenIntegralOp`: pointwise
  integral action, operator-norm estimate, and indicator inner-product representation.
* `mixedKernelENorm_mul_sub_le`, `mixedKernelENorm_adjointKernel_mul_sub`,
  `gauge_schatten_schattenIntegralOp_le`, `schattenIntegralOp_mem_finiteSubmodule`,
  `summable_singularValue_rpow_schattenIntegralOp`: repaired Schatten $p$-gauge bound
  `‖K_{f,g}‖_{B_p} ≤ ‖f‖_p ‖g‖_q` and Schatten-$p$ ideal membership.
* `schattenIntegralOp_counterexample_not_le_printed`: refutation of the printed bound
  `‖K_{f,g}‖_{B_p} ≤ ‖f‖_p ‖g‖_p` at `n = 1`, `p = 4`, `f = g = 1_{[0, 100]}`.

## Source correspondence

* Appendix A, Remark A.3 (`arXiv:2311.05095v1`, `main.tex:1426–1436`).

## Formalization notes

* Appendix A, Remark A.3, eq. `(A.27)` (`arXiv:2311.05095v1`,
  `main.tex`, line 1433): prints
  `‖K_{f,g}‖_{B_p(L^2)} ≤ ‖f‖_{L^p} ‖g‖_{L^p}` for `p ∈ (2, ∞)` instead of
  the Hölder-conjugate bound `‖K_{f,g}‖_{B_p(L^2)} ≤ ‖f‖_{L^p} ‖g‖_{L^q}` (`1/p + 1/q = 1`).
  The repaired bound is `gauge_schatten_schattenIntegralOp_le`, and the printed inequality is
  refuted at `n = 1`, `p = 4`, `f = g = 1_{[0, 100]}` (where `‖K_{f,g}‖_{B_4} ≥ ‖K_{f,g}‖ ≥ 50 >
  10 = ‖f‖_4 ‖g‖_4`) by `schattenIntegralOp_counterexample_not_le_printed`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Convolution ENNReal InnerProductSpace TauCeti

namespace Papers.arxiv_2311_05095

/-! ### 1. Exponent Arithmetic and $L^2(\mathbb{R}^n)$ Boundedness of $K_{f,g}$ -/

section Boundedness

private lemma holderTriple_of_le_two {p : ℝ} (hp2 : 2 ≤ p) :
    ENNReal.HolderTriple (ENNReal.ofReal p)
      (((2 : ℝ≥0∞)⁻¹ - (ENNReal.ofReal p)⁻¹)⁻¹) 2 :=
  ENNReal.HolderTriple.of_le (by simpa using ENNReal.ofReal_le_ofReal hp2)

private lemma inv_add_inv_eq_one_add_inv_of_conj {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal q)⁻¹ + (2 : ℝ≥0∞)⁻¹ =
      1 + (((2 : ℝ≥0∞)⁻¹ - (ENNReal.ofReal p)⁻¹)⁻¹)⁻¹ := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  have hq_pos : 0 < q := hpq.symm.pos
  have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp2
  have hp_inv_le_half : (ENNReal.ofReal p)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr h2_le_p
  rw [inv_inv]
  have hreal : q⁻¹ + (2 : ℝ)⁻¹ = 1 + ((2 : ℝ)⁻¹ - p⁻¹) := by
    linarith [hpq.inv_add_inv_eq_one]
  have h1 : ENNReal.ofReal (q⁻¹ + (2 : ℝ)⁻¹) = (ENNReal.ofReal q)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  have h2 : ENNReal.ofReal (1 + ((2 : ℝ)⁻¹ - p⁻¹)) =
      1 + ((2 : ℝ≥0∞)⁻¹ - (ENNReal.ofReal p)⁻¹) := by
    have hnonneg : 0 ≤ (2 : ℝ)⁻¹ - p⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ zero_lt_two hp2)
    rw [ENNReal.ofReal_add zero_le_one hnonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_inv_of_pos hp_pos]
    norm_num
  rw [← h1, ← h2, hreal]

private lemma ae_lt_top_of_eLpNorm_lt_top' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hlt : eLpNorm u p μ < ⊤) : ∀ᵐ x ∂μ, u x < ⊤ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at hlt
    exact ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans_lt hlt
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hint : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hlt).ne
    refine (ae_lt_top' (hu.eNorm.pow_const p.toReal) hint).mono fun _ hx ↦ ?_
    simpa only [eNorm_eq_self, ENNReal.rpow_lt_top_iff_of_pos hpos] using hx

/-- Almost everywhere integrability of `y ↦ g (x - y) * u y` for `g ∈ L^q(ℝⁿ)` and
`u ∈ L²(ℝⁿ)` when `2 ≤ p` and `p.HolderConjugate q`. -/
theorem ae_integrable_convolution_of_memLp_conj {n : ℕ} {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, Integrable (fun y ↦ g (x - y) * u y) volume := by
  let r : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹ - (ENNReal.ofReal p)⁻¹)⁻¹
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hr0 : r ≠ 0 := by
    dsimp only [r]
    rw [ne_eq, ENNReal.inv_eq_zero]
    exact ne_top_of_le_ne_top (by norm_num) tsub_le_self
  have hyoung := MeasureTheory.eLpNorm_lconvolution_le (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (p := ENNReal.ofReal q) (q := r) (r := 2) hq1 (by norm_num)
    (inv_add_inv_eq_one_add_inv_of_conj hp2 hpq) hg.aestronglyMeasurable.eNorm
    (Lp.aestronglyMeasurable u).eNorm
  have hlt : eLpNorm ((fun t ↦ ‖g t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖u t‖ₑ) r volume < ⊤ := by
    refine hyoung.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · rw [eLpNorm_eNorm _ hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top
    · rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable u)]; exact Lp.eLpNorm_lt_top u
  have hae := ae_lt_top_of_eLpNorm_lt_top' hr0
    (aemeasurable_lconvolution hg.aestronglyMeasurable.eNorm
      (Lp.aestronglyMeasurable u).eNorm) hlt
  refine hae.mono fun x hx ↦ ?_
  have hint_l : Integrable (fun y ↦ g y * u (x - y)) volume := by
    have hmeas : AEStronglyMeasurable (fun y ↦ g y * u (x - y)) volume :=
      hg.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x))
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlint : (∫⁻ y, ‖g y * u (x - y)‖ₑ ∂volume) =
        ((fun t ↦ ‖g t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖u t‖ₑ) x := by
      rw [lconvolution_def]
      refine lintegral_congr fun y ↦ ?_
      rw [eNorm_mul, neg_add_eq_sub]
    rwa [hlint]
  rw [show (fun y ↦ g (x - y) * u y) = fun y ↦ g (x - y) * u (x - (x - y)) from
    funext fun y ↦ by rw [sub_sub_cancel]]
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hint_l).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x))

private lemma eLpNorm_mul_convolution_le {n : ℕ} {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (fun x ↦ f x * (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : _ → ℂ)) x) 2 volume ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume *
        eLpNorm u 2 volume := by
  let r : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹ - (ENNReal.ofReal p)⁻¹)⁻¹
  have : ENNReal.HolderTriple (ENNReal.ofReal p) r 2 := holderTriple_of_le_two hp2
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hconv_asm : AEStronglyMeasurable
      (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : EuclideanSpace ℝ (Fin n) → ℂ)) volume :=
    hg.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ) (Lp.aestronglyMeasurable u)
  have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm
    (p := ENNReal.ofReal p) (q := r) (r := 2) (· * ·) 1
    (fun h₁ h₂ ↦ h₁.mul h₂) hf.aestronglyMeasurable hconv_asm (.of_forall fun _ ↦ by simp)
  have hmul_norm : ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg a)) fun b ↦ by
        rw [one_mul]; exact norm_mul_le a b
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (p := ENNReal.ofReal q) (q := r) (r := 2)
    (ContinuousLinearMap.mul ℂ ℂ) hq1 (by norm_num)
    (inv_add_inv_eq_one_add_inv_of_conj hp2 hpq) hg.aestronglyMeasurable
    (Lp.aestronglyMeasurable u)
  calc eLpNorm (fun x ↦ f x * (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : _ → ℂ)) x) 2 volume
      ≤ 1 * eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : _ → ℂ)) r volume := by
        simpa only [Pi.mul_apply] using hhold
    _ = eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : _ → ℂ)) r volume := by
        rw [one_mul]
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
          (‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
            eLpNorm g (ENNReal.ofReal q) volume * eLpNorm u 2 volume) := by gcongr
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
          (1 * eLpNorm g (ENNReal.ofReal q) volume * eLpNorm u 2 volume) := by gcongr
    _ = eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume *
          eLpNorm u 2 volume := by rw [one_mul, mul_assoc]

/-- Square-integrability of `x ↦ f x * (g * u)(x)` for `f ∈ L^p(ℝⁿ)`, `g ∈ L^q(ℝⁿ)`,
`u ∈ L²(ℝⁿ)` (`2 ≤ p`, `p.HolderConjugate q`). -/
theorem memLp_two_mul_convolution {n : ℕ} {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun x ↦ f x * (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : _ → ℂ)) x) 2 volume :=
  (eLpNorm_mul_convolution_le hp2 hpq hf hg u).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
      (Lp.eLpNorm_lt_top u))

/-- Bounded integral operator `K_{f,g} = M_f ∘ A_g` on `L²(ℝⁿ)` with kernel
`k_{f,g}(x, y) = f(x) g(x - y)`, for `2 ≤ p < ∞`, `p.HolderConjugate q`, `f ∈ L^p(ℝⁿ)`, and
`g ∈ L^q(ℝⁿ)` (Remark A.3). -/
def schattenIntegralOp (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_mul_convolution hp2 hpq hf hg u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        have hae₁ : ∀ᵐ x ∂volume, Integrable (fun y ↦ g y * u₁ (x - y)) volume :=
          (ae_integrable_convolution_of_memLp_conj hp2 hpq hg u₁).mono fun x hx ↦ by
            rw [show (fun y ↦ g y * u₁ (x - y)) = fun y ↦ g (x - (x - y)) * u₁ (x - y) from
              funext fun y ↦ by rw [sub_sub_cancel]]
            exact memLp_one_iff_integrable.mp
              ((memLp_one_iff_integrable.mpr hx).comp_measurePreserving
                (Measure.measurePreserving_sub_left volume x))
        have hae₂ : ∀ᵐ x ∂volume, Integrable (fun y ↦ g y * u₂ (x - y)) volume :=
          (ae_integrable_convolution_of_memLp_conj hp2 hpq hg u₂).mono fun x hx ↦ by
            rw [show (fun y ↦ g y * u₂ (x - y)) = fun y ↦ g (x - (x - y)) * u₂ (x - y) from
              funext fun y ↦ by rw [sub_sub_cancel]]
            exact memLp_one_iff_integrable.mp
              ((memLp_one_iff_integrable.mpr hx).comp_measurePreserving
                (Measure.measurePreserving_sub_left volume x))
        filter_upwards [(memLp_two_mul_convolution hp2 hpq hf hg (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_mul_convolution hp2 hpq hf hg u₁).toLp _)
            ((memLp_two_mul_convolution hp2 hpq hf hg u₂).toLp _),
          (memLp_two_mul_convolution hp2 hpq hf hg u₁).coeFn_toLp,
          (memLp_two_mul_convolution hp2 hpq hf hg u₂).coeFn_toLp,
          hae₁, hae₂] with x h12 hadd h1 h2 hi1 hi2
        rw [h12, hadd, Pi.add_apply, h1, h2, ← mul_add]
        congr 1
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        have hsub :=
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_add u₁ u₂)
        filter_upwards [hsub] with y hy
        dsimp only [Function.comp_apply] at hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_two_mul_convolution hp2 hpq hf hg (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_mul_convolution hp2 hpq hf hg u).toLp _),
          (memLp_two_mul_convolution hp2 hpq hf hg u).coeFn_toLp] with x hcu hsmul hu
        rw [RingHom.id_apply, hcu, hsmul, Pi.smul_apply, smul_eq_mul, hu]
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        have hconv : ∫ y, g y * (c • u : Lp ℂ 2 volume) (x - y) =
            c * ∫ y, g y * u (x - y) := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          have hsub :=
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_smul c u)
          filter_upwards [hsub] with y hy
          dsimp only [Function.comp_apply] at hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [hconv]; ring }
    ((eLpNorm f (ENNReal.ofReal p) volume).toReal *
      (eLpNorm g (ENNReal.ofReal q) volume).toReal)
    fun u ↦ by
      rw [Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_two_mul_convolution hp2 hpq hf hg u).coeFn_toLp]
      have htop : eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume *
          eLpNorm u 2 volume ≠ ⊤ :=
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
          (Lp.eLpNorm_lt_top u)).ne
      refine (ENNReal.toReal_mono htop (eLpNorm_mul_convolution_le hp2 hpq hf hg u)).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Lp.norm_def]

/-- Definitional unfolding of `schattenIntegralOp`. -/
theorem schattenIntegralOp_def (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    schattenIntegralOp n hp2 hpq f g hf hg u =
      (memLp_two_mul_convolution hp2 hpq hf hg u).toLp _ := by
  rw [schattenIntegralOp]; rfl

/-- Application formula for `schattenIntegralOp`. -/
@[simp, grind =]
theorem schattenIntegralOp_apply (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    schattenIntegralOp n hp2 hpq f g hf hg u =
      (memLp_two_mul_convolution hp2 hpq hf hg u).toLp _ := by
  rw [schattenIntegralOp]; rfl

/-- Operator-norm bound for `schattenIntegralOp`:
`‖K_{f,g}‖ ≤ ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem norm_schattenIntegralOp_le (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    ‖schattenIntegralOp n hp2 hpq f g hf hg‖ ≤
      (eLpNorm f (ENNReal.ofReal p) volume).toReal *
        (eLpNorm g (ENNReal.ofReal q) volume).toReal :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _

/-- Almost-everywhere integral representation `(K_{f,g} u)(x) = f(x) ∫ y, g(x - y) u(y)`. -/
theorem schattenIntegralOp_apply_ae (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (schattenIntegralOp n hp2 hpq f g hf hg u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ f x * ∫ y : EuclideanSpace ℝ (Fin n), g (x - y) * u y := by
  refine (memLp_two_mul_convolution hp2 hpq hf hg u).coeFn_toLp.trans (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [convolution_def]
  have heq := integral_sub_left_eq_self (fun z ↦ g (x - z) * u z) volume x
  simpa only [sub_sub_cancel, ContinuousLinearMap.mul_apply'] using heq

/-- Weak representation of `schattenIntegralOp` on finite-measure indicators:
`⟪1_A, K_{f,g} 1_B⟫_ℂ = ∫ x in A, ∫ y in B, f(x) g(x - y) dy dx`. -/
theorem inner_indicatorConstLp_schattenIntegralOp (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hA_fin : volume A ≠ ∞)
    (hB : MeasurableSet B) (hB_fin : volume B ≠ ∞) :
    ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ),
        schattenIntegralOp n hp2 hpq f g hf hg (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
      ∫ x in A, ∫ y in B, f x * g (x - y) ∂volume ∂volume := by
  let uA : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    indicatorConstLp 2 hA hA_fin (1 : ℂ)
  let uB : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    indicatorConstLp 2 hB hB_fin (1 : ℂ)
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪uA x, (schattenIntegralOp n hp2 hpq f g hf hg uB) x⟫_ℂ) =ᵐ[volume]
      A.indicator fun x ↦ ∫ y in B, f x * g (x - y) ∂volume := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hA_fin) (c := (1 : ℂ)),
      schattenIntegralOp_apply_ae n hp2 hpq f g hf hg uB] with x hxA hxK
    rw [hxA, hxK]
    have hinB : ∫ y : EuclideanSpace ℝ (Fin n), g (x - y) * uB y =
        ∫ y in B, g (x - y) ∂volume := by
      have haeB : (fun y ↦ g (x - y) * uB y) =ᵐ[volume] B.indicator (fun y ↦ g (x - y)) := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hB_fin) (c := (1 : ℂ))]
          with y hyB
        rw [hyB]
        by_cases hy : y ∈ B <;> simp [hy]
      rw [integral_congr_ae haeB, integral_indicator hB]
    rw [hinB]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, RCLike.inner_apply, map_one, mul_one,
        ← integral_const_mul (f x)]
    · simp [hx]
  rw [integral_congr_ae hae, integral_indicator hA]

end Boundedness

/-! ### 2. Mixed-Norm Kernel Estimates and Schatten $p$-Gauge Bound -/

section SchattenBound

/-- Mixed-norm estimate via Young's inequality for Lebesgue convolution
(`MeasureTheory.eLpNorm_lconvolution_le`):
`mixedKernelENorm volume volume q p (fun x y ↦ f x * g (x - y)) ≤ ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem mixedKernelENorm_mul_sub_le {n : ℕ} {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    mixedKernelENorm volume volume q p (fun x y ↦ f x * g (x - y)) ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_le_p : q ≤ p := by
    have hq_le_two : q ≤ 2 := by
      have h := hpq.inv_add_inv_eq_one
      have hpinv : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
      exact (inv_le_inv₀ zero_lt_two hq_pos).mp (by linarith)
    exact hq_le_two.trans hp2
  let s : ℝ≥0∞ := ENNReal.ofReal (p / q)
  have hs1 : 1 ≤ s := by
    simpa only [s, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal ((one_le_div hq_pos).mpr hq_le_p)
  have hs_ne0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  have hs_ne_top : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs_toReal : s.toReal = p / q := ENNReal.toReal_ofReal (div_nonneg hp_pos.le hq_pos.le)
  let A : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ q
  let B : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ‖g (-z)‖ₑ ^ q
  have hA_meas : AEMeasurable A volume := hf.eNorm.pow_const q
  have hB_meas : AEMeasurable B volume :=
    (hg.comp_measurePreserving (Measure.measurePreserving_neg volume)).eNorm.pow_const q
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫⁻ x, ‖f x * g (x - y)‖ₑ ^ q ∂volume) = (A ⋆ₗ[volume] B) y := fun y ↦ by
    rw [lconvolution_def]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [A, B]
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, neg_add_eq_sub, neg_sub]
  have hAB_eq : mixedKernelENorm volume volume q p (fun x y ↦ f x * g (x - y)) =
      (eLpNorm (A ⋆ₗ[volume] B) s volume) ^ (1 / q) := by
    rw [mixedKernelENorm_def]
    simp_rw [hinner]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 hs_ne_top
        (aemeasurable_lconvolution hA_meas hB_meas).aestronglyMeasurable,
      hs_toReal, ← ENNReal.rpow_mul, one_div_div,
      show (q / p) * (1 / q) = 1 / p by field_simp [hp_pos.ne', hq_pos.ne']]
    simp only [eNorm_eq_self]
  have hyoung := MeasureTheory.eLpNorm_lconvolution_le (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (p := s) (q := s) (r := 1)
    hs1 le_rfl (by rw [inv_one, add_comm]) hA_meas hB_meas
  have hA_norm : (eLpNorm A s volume) ^ (1 / q) = eLpNorm f (ENNReal.ofReal p) volume := by
    have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 hs_ne_top hA_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp_pos.le, hs_toReal, ← ENNReal.rpow_mul, one_div_div,
      show (q / p) * (1 / q) = 1 / p by field_simp [hp_pos.ne', hq_pos.ne']]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    dsimp only [A]
    rw [eNorm_eq_self, ← ENNReal.rpow_mul, show q * (p / q) = p by field_simp [hq_pos.ne']]
  have hB_norm : (eLpNorm B 1 volume) ^ (1 / q) = eLpNorm g (ENNReal.ofReal q) volume := by
    have hq_enn0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    rw [eLpNorm_one_eq_lintegral_eNorm hB_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    simpa only [B, eNorm_eq_self] using
      lintegral_neg_eq_self (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖g z‖ₑ ^ q)
  rw [hAB_eq]
  refine (ENNReal.rpow_le_rpow hyoung (one_div_pos.mpr hq_pos).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le, hA_norm, hB_norm]

/-- Exact mixed-norm formula for the conjugate-transposed kernel:
`mixedKernelENorm volume volume q p (adjointKernel fun x y ↦ f x * g (x - y)) =
‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem mixedKernelENorm_adjointKernel_mul_sub {n : ℕ} {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    mixedKernelENorm volume volume q p (adjointKernel fun x y ↦ f x * g (x - y)) =
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  let G : ℝ≥0∞ := ∫⁻ z : EuclideanSpace ℝ (Fin n), ‖g z‖ₑ ^ q ∂volume
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫⁻ x, ‖adjointKernel (fun x y ↦ f x * g (x - y)) x y‖ₑ ^ q ∂volume) ^ (p / q) =
        ‖f y‖ₑ ^ p * G ^ (p / q) := fun y ↦ by
    have htr : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖g (y - x)‖ₑ ^ q ∂volume = G :=
      lintegral_sub_left_eq_self (fun z ↦ ‖g z‖ₑ ^ q) y
    have hsub_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖g (y - x)‖ₑ ^ q) volume :=
      (hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)).eNorm.pow_const q
    have hpull : ∫⁻ x, ‖adjointKernel (fun x y ↦ f x * g (x - y)) x y‖ₑ ^ q ∂volume =
        ‖f y‖ₑ ^ q * G := by
      have heq : (fun x ↦ ‖adjointKernel (fun x y ↦ f x * g (x - y)) x y‖ₑ ^ q) =
          fun x ↦ ‖f y‖ₑ ^ q * ‖g (y - x)‖ₑ ^ q := by
        ext x
        rw [enorm_adjointKernel, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      rw [heq, lintegral_const_mul'' _ hsub_meas, htr]
    rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp_pos hq_pos).le,
      ← ENNReal.rpow_mul, show q * (p / q) = p by field_simp [hq_pos.ne']]
  rw [mixedKernelENorm_def]
  simp_rw [hinner]
  rw [lintegral_mul_const'' _ (hf.eNorm.pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le, ← ENNReal.rpow_mul,
    show (p / q) * (1 / p) = 1 / q by field_simp [hp_pos.ne', hq_pos.ne'],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]

/-- **Repaired Schatten $p$-gauge bound (Remark A.3)**: for `2 ≤ p < ∞`, `p.HolderConjugate q`,
`f ∈ L^p(ℝⁿ)`, and `g ∈ L^q(ℝⁿ)`,
`(schatten ℂ p hp1).gauge (schattenIntegralOp n hp2 hpq f g hf hg) ≤ ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem gauge_schatten_schattenIntegralOp_le (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hp1 : 1 ≤ p := one_le_two.trans hp2) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge
        (schattenIntegralOp n hp2 hpq f g hf hg) ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x y ↦ f x * g (x - y)
  have hK_asm : AEStronglyMeasurable (Function.uncurry K)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) := by
    change AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f z.1 * g (z.1 - z.2)) (volume.prod volume)
    exact hf.aestronglyMeasurable.comp_fst.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub volume volume))
  have hR := MeasureTheory.gauge_schatten_le_mixedKernelENorm hp2 hpq hK_asm
    (schattenIntegralOp n hp2 hpq f g hf hg)
    (fun A hA hA_fin B hB hB_fin ↦
      inner_indicatorConstLp_schattenIntegralOp n hp2 hpq f g hf hg hA hA_fin hB hB_fin) hp1
  have hK_le :=
    mixedKernelENorm_mul_sub_le hp2 hpq hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hKadj_eq := mixedKernelENorm_adjointKernel_mul_sub hp2 hpq hf.aestronglyMeasurable
    hg.aestronglyMeasurable
  refine hR.trans ?_
  calc (mixedKernelENorm volume volume q p K *
          mixedKernelENorm volume volume q p (adjointKernel K)) ^ (1 / 2 : ℝ)
      ≤ ((eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume) *
          (eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume)) ^
            (1 / 2 : ℝ) := by
        gcongr; exact hKadj_eq.le
    _ = ((eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume) ^
          (2 : ℕ)) ^ (1 / 2 : ℝ) := by rw [sq]
    _ = eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- **Schatten-$p$ ideal membership (Remark A.3)**: `schattenIntegralOp n hp2 hpq f g hf hg`
belongs to the Schatten `p` ideal `finiteSubmodule`. -/
theorem schattenIntegralOp_mem_finiteSubmodule (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hp1 : 1 ≤ p := one_le_two.trans hp2) :
    schattenIntegralOp n hp2 hpq f g hf hg ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp1).operatorGauge
        (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply]
  exact (gauge_schatten_schattenIntegralOp_le n hp2 hpq f g hf hg hp1).trans_lt
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)

/-- Summability of `k ↦ (singularValue k)^p` for `schattenIntegralOp` (Remark A.3). -/
theorem summable_singularValue_rpow_schattenIntegralOp (n : ℕ) {p q : ℝ} (hp2 : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hp1 : 1 ≤ p := one_le_two.trans hp2) :
    Summable (fun k ↦ (schattenIntegralOp n hp2 hpq f g hf hg).singularValue k ^ p) :=
  (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff p hp1
    (schattenIntegralOp n hp2 hpq f g hf hg)).mp
    (schattenIntegralOp_mem_finiteSubmodule n hp2 hpq f g hf hg hp1)

end SchattenBound

/-! ### 3. Counterexample to the Printed Remark A.3 Bound (`main.tex:1433`) -/

section ErratumCounterexample

private def intervalStrip1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 100}

private lemma measurableSet_intervalStrip1D : MeasurableSet intervalStrip1D :=
  measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

private lemma volume_intervalStrip1D :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) intervalStrip1D = ENNReal.ofReal 100 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : intervalStrip1D = e ⁻¹' Set.Icc (0 : ℝ) 100 := by
    ext x; rfl
  rw [hpre, he.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

private lemma memLp_indicator_intervalStrip1D {r : ℝ} :
    MemLp (intervalStrip1D.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal r)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  memLp_indicator_const (ENNReal.ofReal r) measurableSet_intervalStrip1D.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [volume_intervalStrip1D]; exact ENNReal.ofReal_ne_top))

private lemma eLpNorm_indicator_intervalStrip1D_four :
    eLpNorm (intervalStrip1D.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal 4)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) = ENNReal.ofReal (100 ^ (1 / 4 : ℝ)) := by
  rw [eLpNorm_indicator_const measurableSet_intervalStrip1D.nullMeasurableSet
      (by norm_num) ENNReal.ofReal_ne_top,
    eNorm_one, one_mul, volume_intervalStrip1D, ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]

private lemma holderConjugate_four : (4 : ℝ).HolderConjugate (4 / 3) := by
  constructor <;> norm_num

/-- **Discrepancy counterexample for Remark A.3, eq. `(A.27)` (`main.tex:1433`)**:
at `n = 1`, `p = 4`
(`q = 4 / 3`), taking `f = g = 1_{[0, 100]}` yields `‖f‖_4 ‖g‖_4 = 10` whereas
`‖K_{f,g}‖_{B_4} ≥ ‖K_{f,g}‖ ≥ 50 > 10`, strictly refuting the printed inequality
`‖K_{f,g}‖_{B_p} ≤ ‖f‖_p ‖g‖_p`. -/
theorem schattenIntegralOp_counterexample_not_le_printed :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 100}
    let f : EuclideanSpace ℝ (Fin 1) → ℂ := S.indicator (fun _ ↦ (1 : ℂ))
    ∃ (hf : MemLp f (ENNReal.ofReal 4) (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (hq : MemLp f (ENNReal.ofReal (4 / 3)) (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (hpq : (4 : ℝ).HolderConjugate (4 / 3)),
      let T := schattenIntegralOp 1 (by norm_num) hpq f f hf hq
      eLpNorm f (ENNReal.ofReal 4) volume *
        eLpNorm f (ENNReal.ofReal 4) volume = ENNReal.ofReal 10 ∧
        ENNReal.ofReal 50 ≤ (TauCeti.OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge T ∧
        ¬ ((TauCeti.OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge T ≤
          eLpNorm f (ENNReal.ofReal 4) volume * eLpNorm f (ENNReal.ofReal 4) volume) := by
  dsimp only
  refine ⟨memLp_indicator_intervalStrip1D, memLp_indicator_intervalStrip1D,
    holderConjugate_four, ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin 1)) := intervalStrip1D
  set f : EuclideanSpace ℝ (Fin 1) → ℂ := S.indicator (fun _ ↦ (1 : ℂ))
  let hf : MemLp f (ENNReal.ofReal 4) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    memLp_indicator_intervalStrip1D
  let hq : MemLp f (ENNReal.ofReal (4 / 3)) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    memLp_indicator_intervalStrip1D
  let T := schattenIntegralOp 1 (by norm_num) holderConjugate_four f f hf hq
  have hS_meas : MeasurableSet S := measurableSet_intervalStrip1D
  have hS_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) S = ENNReal.ofReal 100 :=
    volume_intervalStrip1D
  have hS_fin : (volume : Measure (EuclideanSpace ℝ (Fin 1))) S ≠ ∞ := by
    rw [hS_vol]; exact ENNReal.ofReal_ne_top
  have hnorm_prod :
      eLpNorm f (ENNReal.ofReal 4) volume * eLpNorm f (ENNReal.ofReal 4) volume =
        ENNReal.ofReal 10 := by
    rw [eLpNorm_indicator_intervalStrip1D_four,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 100)]
    congr 1
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h50 : ENNReal.ofReal 50 ≤
      (TauCeti.OperatorIdealFamily.schatten ℂ 4 (by norm_num)).gauge T := by
    let u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
      indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
    have hu_norm : ‖u‖ = 10 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
        Measure.real_def, hS_vol, ENNReal.toReal_ofReal (by norm_num),
        show (1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinner_eq : ⟪u, T u⟫_ℂ = (5000 : ℂ) := by
      rw [inner_indicatorConstLp_schattenIntegralOp 1 (by norm_num) holderConjugate_four f f hf hq
        hS_meas hS_fin hS_meas hS_fin]
      let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he : MeasurePreserving e volume volume :=
        (volume_preserving_funUnique (Fin 1) ℝ).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
      have he_sub : ∀ x y : EuclideanSpace ℝ (Fin 1), e (x - y) = e x - e y := fun _ _ ↦ rfl
      have hS_pre : S = e ⁻¹' Set.Icc (0 : ℝ) 100 := by ext x; rfl
      have h_inner_x : ∀ x ∈ S,
          (∫ y in S, f x * f (x - y) ∂volume) = ((e x : ℝ) : ℂ) := fun x hxS ↦ by
        have hx0 : e x ∈ Set.Icc (0 : ℝ) 100 := hxS
        have hfx : f x = 1 := indicator_of_mem hxS _
        have h_rw : Set.EqOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ f x * f (x - y))
            (fun y ↦ (((Set.Icc (0 : ℝ) (e x)).indicator (fun _ ↦ (1 : ℝ)) (e y) : ℝ) : ℂ))
            S := fun y hyS ↦ by
          have hy0 : e y ∈ Set.Icc (0 : ℝ) 100 := hyS
          dsimp only
          rw [hfx, one_mul]
          dsimp only [f]
          by_cases hyx : e y ≤ e x
          · have hxyS : x - y ∈ S := ⟨by change 0 ≤ e (x - y); rw [he_sub]; linarith [hy0.2],
              by change e (x - y) ≤ 100; rw [he_sub]; linarith [hx0.2, hy0.1]⟩
            have hy_mem : e y ∈ Set.Icc (0 : ℝ) (e x) := ⟨hy0.1, hyx⟩
            rw [indicator_of_mem hxyS, indicator_of_mem hy_mem, Complex.ofReal_one]
          · have hxyS : x - y ∉ S := fun h ↦ by
              have h0 : 0 ≤ e (x - y) := h.1
              rw [he_sub] at h0; exact hyx (by linarith)
            have hy_nmem : e y ∉ Set.Icc (0 : ℝ) (e x) := fun h ↦ hyx h.2
            rw [indicator_of_notMem hxyS, indicator_of_notMem hy_nmem, Complex.ofReal_zero]
        have hint_ind : IntegrableOn
            ((Set.Icc (0 : ℝ) (e x)).indicator (fun _ ↦ (1 : ℝ)))
            (Set.Icc (0 : ℝ) 100) volume :=
          (integrableOn_const (hs := by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
        rw [setIntegral_congr_fun hS_meas h_rw, hS_pre, he.setIntegral_preimage_emb
          e.measurableEmbedding (fun t ↦ (((Set.Icc (0 : ℝ) (e x)).indicator
            (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 100)]
        simp_rw [← Complex.ofRealCLM_apply]
        rw [Complex.ofRealCLM.integral_comp_comm hint_ind,
          ← integral_indicator measurableSet_Icc,
          Set.indicator_indicator, Set.Icc_inter_Icc,
          max_self (0 : ℝ), min_eq_right hx0.2, integral_indicator measurableSet_Icc,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [hx0.1]), sub_zero, Complex.ofRealCLM_apply]
      have hid : IntegrableOn (fun y : ℝ ↦ y) (Set.Icc (0 : ℝ) 100) volume :=
        continuousOn_id.integrableOn_Icc
      rw [setIntegral_congr_fun hS_meas h_inner_x, hS_pre,
        he.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ ↦ (t : ℂ))
          (Set.Icc (0 : ℝ) 100)]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hid,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 100), integral_id]
      norm_num
    have hnorm_ge : 50 ≤ ‖T‖ := by
      have h1 : (5000 : ℝ) ≤ ‖T‖ * ‖u‖ ^ 2 := by
        calc (5000 : ℝ) = ‖(5000 : ℂ)‖ := by norm_num
          _ = ‖⟪u, T u⟫_ℂ‖ := by rw [hinner_eq]
          _ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm u (T u)
          _ ≤ ‖u‖ * (‖T‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T u) (norm_nonneg u)
          _ = ‖T‖ * ‖u‖ ^ 2 := by ring
      rw [hu_norm] at h1
      linarith
    exact (ENNReal.ofReal_le_ofReal hnorm_ge).trans <| by
      rw [ofReal_norm]
      exact (TauCeti.OperatorIdealFamily.schatten ℂ 4 (by norm_num)).enorm_le_gauge T
  refine ⟨hnorm_prod, h50, fun hle ↦ ?_⟩
  have hcontra := h50.trans (hle.trans_eq hnorm_prod)
  have h50_le_10 : (50 : ℝ) ≤ 10 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcontra
  linarith

end ErratumCounterexample

end Papers.arxiv_2311_05095

end
