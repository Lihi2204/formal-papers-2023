module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v1),
   https://arxiv.org/abs/2306.12698v1, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.SensingModel
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import TauCeti.Probability.Moments.SubExponential
import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# SROP Moments, Anisotropy, and Complex Hollow Hanson–Wright Inequality

This module formalizes the stochastic sketching model, centered noise variance reduction, Orlicz
$\psi_2$/$\psi_1$ quasi-norms, symmetric rank-one projection (SROP) mean and anisotropy identities,
and the complex hollow Hanson–Wright sub-gamma inequality under standard Lean axioms:

1. **Frobenius norm, centered noise variance, and Orlicz $\psi_2$/$\psi_1$ norms**:
   matrix Frobenius norm `frobNorm`, centered noise second-moment identity
   `integral_sq_centerVec_eq`, sketching distribution predicates `IsSROPSketchDist` and
   `IsUnitModulusSketchDist`, extended-real Orlicz quasi-norms `psi2ENorm` and `psi1ENorm`,
   unit-modulus $\psi_2$-norm identity `IsUnitModulusSketchDist.psi2ENorm_eq_one`, and the
   moment-to-MGF sub-Gaussian bridge `hasSubgaussianMGF_re_im_of_psi2ENorm_le`.
2. **SROP mean and anisotropy identities**:
   `integral_sropOp_eq_mu2_mul_trace_re`, `integral_sropAdjoint_sropOp_eq`,
   `integral_centeredSropOp_eq_zero`, `integral_sropOp_eq_zero_of_isHollow`,
   `integral_sropAdjoint_sropOp_of_isHollow`, and `integral_sq_sropOp_of_isHollow`.
3. **Complex hollow Hanson–Wright inequality**:
   `sropSubGammaScaleConst` and `hasTwoSidedSubGammaMGF_sropOp_of_isHollow`, decomposing a hollow
   Hermitian quadratic form into symmetric real-part quadratic forms and selector-averaged
   skew-symmetric imaginary-part bilinear forms.

## Main declarations

- `Papers.arxiv_2306_12698.frobNorm`, `Papers.arxiv_2306_12698.integral_sq_centerVec_eq`,
  `Papers.arxiv_2306_12698.IsSROPSketchDist`,
  `Papers.arxiv_2306_12698.IsUnitModulusSketchDist`,
  `Papers.arxiv_2306_12698.psi2ENorm`, `Papers.arxiv_2306_12698.psi1ENorm`,
  `Papers.arxiv_2306_12698.IsUnitModulusSketchDist.psi2ENorm_eq_one`,
  `Papers.arxiv_2306_12698.hasSubgaussianMGF_re_im_of_psi2ENorm_le`.
- `Papers.arxiv_2306_12698.integral_sropOp_eq_mu2_mul_trace_re`,
  `Papers.arxiv_2306_12698.integral_sropAdjoint_sropOp_eq`,
  `Papers.arxiv_2306_12698.integral_centeredSropOp_eq_zero`,
  `Papers.arxiv_2306_12698.integral_sropOp_eq_zero_of_isHollow`,
  `Papers.arxiv_2306_12698.integral_sropAdjoint_sropOp_of_isHollow`,
  `Papers.arxiv_2306_12698.integral_sq_sropOp_of_isHollow`.
- `Papers.arxiv_2306_12698.sropSubGammaScaleConst`,
  `Papers.arxiv_2306_12698.hasTwoSidedSubGammaMGF_sropOp_of_isHollow`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v1`):
- Section IV-A: Assumption A.6 (`\label{h:sketch-distrib}`,
  `paper.tex:654-658`).
- Section IV-C: `\label{eq:deb-z}` (`paper.tex:688-691`).
- Appendix C: Lemma 4 and the Hanson–Wright MGF engine for
  Lemma 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12698

open MeasureTheory ProbabilityTheory Complex Matrix Filter Set
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Frobenius Norm, Centered Noise Variance, Sketch Distributions, and Orlicz Norms -/

section FrobeniusAndOrliczSetup

/-- Frobenius norm $\|\boldsymbol{I}\|_F = \sqrt{\sum_{j,k} \|I_{jk}\|^2}$ of a complex matrix. -/
noncomputable def frobNorm {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) : ℝ :=
  Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2)

lemma frobNorm_def {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) :
    frobNorm I = Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2) := by rfl

lemma frobNorm_nonneg {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) : 0 ≤ frobNorm I :=
  Real.sqrt_nonneg _

lemma sq_frobNorm {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) :
    frobNorm I ^ 2 = ∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] lemma frobNorm_zero {Q : ℕ} : frobNorm (0 : Matrix (Fin Q) (Fin Q) ℂ) = 0 := by
  simp [frobNorm]

@[simp] lemma frobNorm_smul {Q : ℕ} (c : ℝ) (I : Matrix (Fin Q) (Fin Q) ℂ) :
    frobNorm (c • I) = |c| * frobNorm I := by
  rw [frobNorm_def, frobNorm_def]
  have h : (∑ j : Fin Q, ∑ k : Fin Q, ‖(c • I) j k‖ ^ 2) =
      c ^ 2 * ∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2 := by
    simp_rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNorm_complex_smul {Q : ℕ} (z : ℂ) (I : Matrix (Fin Q) (Fin Q) ℂ) :
    frobNorm (z • I) = ‖z‖ * frobNorm I := by
  rw [frobNorm_def, frobNorm_def]
  have h : (∑ j : Fin Q, ∑ k : Fin Q, ‖(z • I) j k‖ ^ 2) =
      ‖z‖ ^ 2 * ∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2 := by
    simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z)]

@[simp] lemma frobNorm_eq_zero_iff {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ} :
    frobNorm I = 0 ↔ I = 0 := by
  have hnn : 0 ≤ ∑ j : Fin Q, ∑ k : Fin Q, ‖I j k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobNorm_def, Real.sqrt_eq_iff_eq_sq hnn le_rfl, zero_pow two_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext j k
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin Q)))
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h j (Finset.mem_univ j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin Q)))
    fun _ _ ↦ sq_nonneg _).mp h1 k (Finset.mem_univ k)
  simp [norm_eq_zero.mp (sq_eq_zero_iff.mp h2)]

lemma frobNorm_hollowPart_le {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) :
    frobNorm (hollowPart I) ≤ frobNorm I := by
  rw [frobNorm_def, frobNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- Variance reduction of empirically centered independent noise: if $(n_j)_{j=1}^M$ are
mutually independent, centered, and square-integrable with common second moment $\sigma^2$
under a measure $P$, then $\mathbb{E}[(n^{\mathrm{c}}_m)^2] = (1 - M^{-1})\sigma^2$. -/
theorem integral_sq_centerVec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 0 < M) {n : Fin M → Ω → ℝ}
    (hind : iIndepFun n P) (hn : ∀ j, MemLp (n j) 2 P)
    (hmean : ∀ j, ∫ ω, n j ω ∂P = 0) {σ : ℝ} (hvar : ∀ j, ∫ ω, n j ω ^ 2 ∂P = σ ^ 2)
    (m : Fin M) :
    ∫ ω, centerVec (fun j ↦ n j ω) m ^ 2 ∂P = (1 - (M : ℝ)⁻¹) * σ ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let c : Fin M → ℝ := fun j ↦ (if j = m then 1 else 0) - (M : ℝ)⁻¹
  have hce (ω : Ω) : centerVec (fun j ↦ n j ω) m = ∑ j : Fin M, c j * n j ω := by
    simp only [centerVec_apply, c, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  simp_rw [hce]
  have hL2_term (j : Fin M) : MemLp (fun ω ↦ c j * n j ω) 2 P := (hn j).const_mul (c j)
  have hpair_prod (j k : Fin M) (hjk : j ≠ k) :
      ∫ ω, c j * n j ω * (c k * n k ω) ∂P = 0 := by
    have hmul : (fun ω ↦ c j * n j ω * (c k * n k ω)) =
        fun ω ↦ (c j * c k) * (n j ω * n k ω) := by funext ω; ring
    rw [hmul, integral_const_mul, (hind.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hn j).aestronglyMeasurable (hn k).aestronglyMeasurable, hmean j, zero_mul, mul_zero]
  have hsq_sum : ∀ ω, (∑ j : Fin M, c j * n j ω) ^ 2 =
      ∑ j : Fin M, ∑ k : Fin M, c j * n j ω * (c k * n k ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
  have hint_jk (j k : Fin M) : Integrable (fun ω ↦ c j * n j ω * (c k * n k ω)) P :=
    (hL2_term j).integrable_mul (hL2_term k)
  simp_rw [hsq_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    hint_jk j k]
  calc ∑ j : Fin M, ∫ ω, ∑ k : Fin M, c j * n j ω * (c k * n k ω) ∂P
      = ∑ j : Fin M, ∑ k : Fin M, ∫ ω, c j * n j ω * (c k * n k ω) ∂P :=
        Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k
    _ = ∑ j : Fin M, ∫ ω, c j * n j ω * (c j * n j ω) ∂P := Finset.sum_congr rfl fun j _ ↦
        Finset.sum_eq_single j (fun k _ hkj ↦ hpair_prod j k hkj.symm) (by simp)
    _ = ∑ j : Fin M, c j ^ 2 * σ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [show (fun ω ↦ c j * n j ω * (c j * n j ω)) = fun ω ↦ c j ^ 2 * n j ω ^ 2 by
          funext ω; ring, integral_const_mul, hvar j]
    _ = (∑ j : Fin M, c j ^ 2) * σ ^ 2 := by rw [Finset.sum_mul]
    _ = (1 - (M : ℝ)⁻¹) * σ ^ 2 := by
        congr 1
        have hc : ∑ j : Fin M, c j ^ 2 = ∑ j : Fin M, ((if j = m then (1 : ℝ) else 0) -
            2 * (M : ℝ)⁻¹ * (if j = m then 1 else 0) + (M : ℝ)⁻¹ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; split_ifs <;> ring
        rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_ne]; ring

/-- SROP sketching distribution predicate: all $(m, q)$ coordinates $\alpha_{mq}$ are mutually
independent, integrable through fourth moments, centered ($\mathbb{E}[\alpha_{mq}] = 0$),
second-order circular ($\mathbb{E}[\alpha_{mq}^2] = 0$), with $\mathbb{E}[\|\alpha_{mq}\|^2] =
\mu_2$ and $\mathbb{E}[\|\alpha_{mq}\|^4] = \mu_4$. -/
structure IsSROPSketchDist {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {Q M : ℕ}
    (α : Fin M → Fin Q → Ω → ℂ) (μ₂ μ₄ : ℝ) : Prop where
  /-- Mutual independence of all $(m, q)$ entries across sketches and cores. -/
  indep : iIndepFun (fun p : Fin M × Fin Q ↦ α p.1 p.2) P
  /-- First-moment integrability of each complex coordinate. -/
  integrable : ∀ m q, Integrable (α m q) P
  /-- Integrability of the complex square of each coordinate. -/
  integrable_sq : ∀ m q, Integrable (fun ω ↦ α m q ω ^ 2) P
  /-- Integrability of the squared modulus of each coordinate. -/
  integrable_norm_sq : ∀ m q, Integrable (fun ω ↦ ‖α m q ω‖ ^ 2) P
  /-- Integrability of the fourth power of the modulus of each coordinate. -/
  integrable_norm_four : ∀ m q, Integrable (fun ω ↦ ‖α m q ω‖ ^ 4) P
  /-- Zero mean of each complex coordinate. -/
  mean_zero : ∀ m q, ∫ ω, α m q ω ∂P = 0
  /-- Vanishing pseudo-variance $\mathbb{E}[\alpha_{mq}^2] = 0$ of each coordinate. -/
  sq_mean_zero : ∀ m q, ∫ ω, α m q ω ^ 2 ∂P = 0
  /-- Common second absolute moment $\mu_2$. -/
  second_moment : ∀ m q, ∫ ω, ‖α m q ω‖ ^ 2 ∂P = μ₂
  /-- Common fourth absolute moment $\mu_4$. -/
  fourth_moment : ∀ m q, ∫ ω, ‖α m q ω‖ ^ 4 ∂P = μ₄

/-- Unit-modulus SROP sketching distribution: `IsSROPSketchDist` with $\mu_2 = \mu_4 = 1$ and
$\|\alpha_{mq}\| = 1$ almost everywhere. -/
structure IsUnitModulusSketchDist {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {Q M : ℕ}
    (α : Fin M → Fin Q → Ω → ℂ) : Prop extends IsSROPSketchDist P α 1 1 where
  /-- Almost-sure unit modulus of every sketching coordinate. -/
  ae_norm_eq_one : ∀ m q, ∀ᵐ ω ∂P, ‖α m q ω‖ = 1

/-- Real and imaginary parts of a unit-modulus centered sketch coordinate have sub-Gaussian MGF
with variance proxy $1$. -/
theorem IsUnitModulusSketchDist.subGaussian_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    (h : IsUnitModulusSketchDist P α) (m : Fin M) (q : Fin Q) :
    HasSubgaussianMGF (fun ω ↦ (α m q ω).re) 1 P ∧
      HasSubgaussianMGF (fun ω ↦ (α m q ω).im) 1 P := by
  have hint := h.integrable m q
  have hre : ∫ ω, (α m q ω).re ∂P = 0 := by
    calc ∫ ω, (α m q ω).re ∂P = (∫ ω, α m q ω ∂P).re := Complex.reCLM.integral_comp_comm hint
      _ = 0 := by rw [h.mean_zero m q, Complex.zero_re]
  have him : ∫ ω, (α m q ω).im ∂P = 0 := by
    calc ∫ ω, (α m q ω).im ∂P = (∫ ω, α m q ω ∂P).im := Complex.imCLM.integral_comp_comm hint
      _ = 0 := by rw [h.mean_zero m q, Complex.zero_im]
  have hre_mem : ∀ᵐ ω ∂P, (α m q ω).re ∈ Set.Icc (-1 : ℝ) 1 :=
    (h.ae_norm_eq_one m q).mono fun ω hω ↦ abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hω)
  have him_mem : ∀ᵐ ω ∂P, (α m q ω).im ∈ Set.Icc (-1 : ℝ) 1 :=
    (h.ae_norm_eq_one m q).mono fun ω hω ↦ abs_le.mp ((Complex.abs_im_le_norm _).trans_eq hω)
  have hpar : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext; simp [Real.nnNorm_of_nonneg]
  exact ⟨hpar ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (Complex.measurable_re.comp_aemeasurable hint.aemeasurable) hre_mem hre,
    hpar ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (Complex.measurable_im.comp_aemeasurable hint.aemeasurable) him_mem him⟩

/-- Sub-Gaussian moment-growth $\psi_2$ quasi-norm in $\mathbb{R}_{\ge 0}^\infty$, defined by
$\sup_{p \ge 1} p^{-1/2} \|Z\|_{L^p(P)}$. -/
noncomputable def psi2ENorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : Ω → E) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ // 1 ≤ p}, eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal (Real.sqrt p.1)

lemma psi2ENorm_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : Ω → E) (P : Measure Ω) :
    psi2ENorm Z P =
      ⨆ p : {p : ℝ // 1 ≤ p},
        eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal (Real.sqrt p.1) := by rfl

/-- Sub-exponential moment-growth $\psi_1$ quasi-norm in $\mathbb{R}_{\ge 0}^\infty$, defined by
$\sup_{p \ge 1} p^{-1} \|Z\|_{L^p(P)}$. -/
noncomputable def psi1ENorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : Ω → E) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ p : {p : ℝ // 1 ≤ p}, eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1

lemma psi1ENorm_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : Ω → E) (P : Measure Ω) :
    psi1ENorm Z P =
      ⨆ p : {p : ℝ // 1 ≤ p}, eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1 := by rfl

private lemma eLpNorm_eq_one_of_ae_norm_eq_one {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ : ∀ᵐ ω ∂P, ‖Z ω‖ = 1) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm Z (ENNReal.ofReal p) P = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_congr_norm_ae hZ_meas (aestronglyMeasurable_const (b := (1 : ℝ)))
    (hZ.mono fun ω hω ↦ by simp [hω])]
  rw [eLpNorm_const' (1 : ℝ) hp_ne0 ENNReal.ofReal_ne_top]
  simp

/-- Any strongly measurable random vector with almost-sure unit norm on a probability space has
$\psi_2$ norm $1$. -/
theorem psi2ENorm_eq_one_of_ae_norm_eq_one {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ : ∀ᵐ ω ∂P, ‖Z ω‖ = 1) :
    psi2ENorm Z P = 1 := by
  rw [psi2ENorm_def]
  apply le_antisymm
  · refine iSup_le fun p ↦ ?_
    rw [eLpNorm_eq_one_of_ae_norm_eq_one hZ_meas hZ p.2]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt p.1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr p.2)
    exact ENNReal.div_le_of_le_mul (by simpa using h1)
  · refine le_trans ?_ (le_iSup
      (fun p : {p : ℝ // 1 ≤ p} ↦
        eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal (Real.sqrt p.1))
      ⟨1, le_rfl⟩)
    rw [eLpNorm_eq_one_of_ae_norm_eq_one hZ_meas hZ le_rfl, Real.sqrt_one, ENNReal.ofReal_one,
      div_one]

/-- Every coordinate of a unit-modulus SROP sketch has $\psi_2$ norm equal to $1$. -/
theorem IsUnitModulusSketchDist.psi2ENorm_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    (h : IsUnitModulusSketchDist P α) (m : Fin M) (q : Fin Q) :
    psi2ENorm (α m q) P = 1 :=
  psi2ENorm_eq_one_of_ae_norm_eq_one (h.integrable m q).aestronglyMeasurable
    (h.ae_norm_eq_one m q)

/-- The first absolute moment $\mathbb{E}[\|Z\|]$ is bounded by the $\psi_1$ quasi-norm. -/
theorem enorm_integral_norm_le_psi1ENorm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (Z : Ω → E) (P : Measure Ω) :
    ENNReal.ofReal (∫ ω, ‖Z ω‖ ∂P) ≤ psi1ENorm Z P := by
  have h1 : ENNReal.ofReal (∫ ω, ‖Z ω‖ ∂P) ≤ eLpNorm Z (ENNReal.ofReal 1) P := by
    rw [ENNReal.ofReal_one]
    by_cases hZm : AEStronglyMeasurable Z P
    · rw [eLpNorm_one_eq_lintegral_eNorm hZm]
      by_cases hint : Integrable (fun ω ↦ ‖Z ω‖) P
      · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
          norm_nonneg _)]
        exact lintegral_mono fun ω ↦ by rw [ofReal_norm]
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le
    · have htop : eLpNorm Z 1 P = ⊤ := by simp [eLpNorm, hZm]
      rw [htop]; exact le_top
  refine h1.trans (le_trans ?_ (le_iSup
    (fun p : {p : ℝ // 1 ≤ p} ↦ eLpNorm Z (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1)
    ⟨1, le_rfl⟩))
  simp

/-- Triangle inequality for `psi1ENorm` on random vectors. -/
theorem psi1ENorm_add_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z₁ Z₂ : Ω → E) (P : Measure Ω) :
    psi1ENorm (Z₁ + Z₂) P ≤ psi1ENorm Z₁ P + psi1ENorm Z₂ P := by
  rw [psi1ENorm_def]
  refine iSup_le fun p ↦ ?_
  have hp1 : 1 ≤ ENNReal.ofReal p.1 := ENNReal.one_le_ofReal.mpr p.2
  calc eLpNorm (Z₁ + Z₂) (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1
      ≤ (eLpNorm Z₁ (ENNReal.ofReal p.1) P + eLpNorm Z₂ (ENNReal.ofReal p.1) P) /
          ENNReal.ofReal p.1 := ENNReal.div_le_div_right (eLpNorm_add_le hp1) _
    _ = eLpNorm Z₁ (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1 +
          eLpNorm Z₂ (ENNReal.ofReal p.1) P / ENNReal.ofReal p.1 := ENNReal.add_div
    _ ≤ psi1ENorm Z₁ P + psi1ENorm Z₂ P := add_le_add
        (le_iSup (fun q : {p : ℝ // 1 ≤ p} ↦
          eLpNorm Z₁ (ENNReal.ofReal q.1) P / ENNReal.ofReal q.1) p)
        (le_iSup (fun q : {p : ℝ // 1 ≤ p} ↦
          eLpNorm Z₂ (ENNReal.ofReal q.1) P / ENNReal.ofReal q.1) p)

/-- Centering $|Z|$ by its expectation on a probability space increases `psi1ENorm` by at most a
factor of $2$. -/
theorem psi1ENorm_abs_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) :
    psi1ENorm (fun ω ↦ |Z ω| - ∫ ω', |Z ω'| ∂P) P ≤ 2 * psi1ENorm Z P := by
  let μ : ℝ := ∫ ω', |Z ω'| ∂P
  have h_abs_eq : psi1ENorm (fun ω ↦ |Z ω|) P = psi1ENorm Z P := by
    simp only [psi1ENorm_def]
    congr 1; ext p; congr 1
    exact eLpNorm_congr_norm_ae hZ.norm hZ (Filter.Eventually.of_forall fun ω ↦ by simp)
  have h_const_le : psi1ENorm (fun _ : Ω ↦ -μ) P ≤ ENNReal.ofReal |μ| := by
    rw [psi1ENorm_def]
    refine iSup_le fun p ↦ ?_
    have hp0 : 0 < p.1 := zero_lt_one.trans_le p.2
    have h_elp : eLpNorm (fun _ : Ω ↦ -μ) (ENNReal.ofReal p.1) P = ENNReal.ofReal |μ| := by
      rw [eLpNorm_const' (-μ) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      simp [Real.eNorm_eq_ofReal_abs]
    rw [h_elp]
    exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le
      (ENNReal.one_le_ofReal.mpr p.2))
  have hμ_nonneg : 0 ≤ μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hμ_le : ENNReal.ofReal |μ| ≤ psi1ENorm Z P := by
    rw [abs_of_nonneg hμ_nonneg]
    simpa [Real.norm_eq_abs] using enorm_integral_norm_le_psi1ENorm Z P
  have hsub : (fun ω ↦ |Z ω| - μ) = (fun ω ↦ |Z ω|) + (fun _ ↦ -μ) := rfl
  rw [hsub, two_mul]
  exact (psi1ENorm_add_le _ _ P).trans
    (add_le_add (le_of_eq h_abs_eq) (h_const_le.trans hμ_le))

private lemma exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  by_cases hx : x ≤ 3 / 2
  · have h1 := Real.exp_le_one_add_add_sq_div_of_le hx (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 3)
    have h2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
    linarith [show 2 * (1 - (3 / 2 : ℝ) / 3) = 1 by norm_num]
  · have hx' : 3 / 2 < x := lt_of_not_ge hx
    have h1 : x ≤ x ^ 2 := by nlinarith
    linarith [Real.exp_le_exp.mpr h1]

private lemma integrable_and_integral_exp_sq_le_of_psi2ENorm_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} {X : Ω → ℝ}
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hX_meas : AEStronglyMeasurable X P)
    (hXZ : ∀ ω, |X ω| ≤ ‖Z ω‖) (hpsi2 : psi2ENorm Z P ≤ ENNReal.ofReal κ)
    (hsmall : 2 * Real.exp 1 * s * κ ^ 2 < 1) :
    Integrable (fun ω ↦ Real.exp (s * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * X ω ^ 2) ∂P ≤ (1 - 2 * Real.exp 1 * s * κ ^ 2)⁻¹ := by
  set r : ℝ := 2 * Real.exp 1 * s * κ ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hX_aem : AEMeasurable X P := hX_meas.aemeasurable
  have hterm_le (m : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ)) ∂P ≤
        ENNReal.ofReal (r ^ m) := by
    rcases m with _ | m'
    · simp
    · set m : ℕ := m' + 1
      have hm_pos : 0 < m := Nat.succ_pos m'
      set p : ℝ := ((2 * m : ℕ) : ℝ)
      have hp1 : 1 ≤ p := Nat.one_le_cast.mpr (by omega)
      have hp0 : 0 < p := zero_lt_one.trans_le hp1
      have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
      have hdiv : eLpNorm Z (ENNReal.ofReal p) P / ENNReal.ofReal (Real.sqrt p) ≤
          ENNReal.ofReal κ :=
        (le_iSup (fun q : {p : ℝ // 1 ≤ p} ↦
          eLpNorm Z (ENNReal.ofReal q.1) P / ENNReal.ofReal (Real.sqrt q.1))
          ⟨p, hp1⟩).trans hpsi2
      have hZ_elp : eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (κ * Real.sqrt p) := by
        rw [ENNReal.ofReal_mul hκ]
        exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hsqrt_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp hdiv
      have hX_elp : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (κ * Real.sqrt p) :=
        (eLpNorm_mono hX_meas fun ω ↦ by simpa [Real.norm_eq_abs] using hXZ ω).trans hZ_elp
      have hmem : MemLp X (ENNReal.ofReal p) P := hX_elp.trans_lt ENNReal.ofReal_lt_top
      have heq := hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at heq
      rw [heq] at hX_elp
      have hlp_le : (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p) ≤ κ * Real.sqrt p := by
        simpa [one_div] using (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ hsqrt_pos.le)).mp hX_elp
      have hint_nonneg : 0 ≤ ∫ ω, ‖X ω‖ ^ p ∂P :=
        integral_nonneg fun _ ↦ by positivity
      have hpow_le : ∫ ω, ‖X ω‖ ^ (2 * m) ∂P ≤ (κ * Real.sqrt p) ^ (2 * m) := by
        have h1 : ((∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p)) ^ p ≤ (κ * Real.sqrt p) ^ p :=
          Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg _) hlp_le hp0.le
        rw [← Real.rpow_mul hint_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
        simpa only [p, Real.rpow_natCast] using h1
      have hmem_nat : MemLp X (2 * m : ℕ) P := by
        simpa [p, ENNReal.ofReal_natCast] using hmem
      have hint_pow : Integrable (fun ω ↦ ‖X ω‖ ^ (2 * m)) P :=
        hmem_nat.integrable_norm_pow (by omega)
      have hX2m_eq : ∀ ω, (s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ) =
          (s ^ m / (Nat.factorial m : ℝ)) * ‖X ω‖ ^ (2 * m) := fun ω ↦ by
        rw [mul_pow, pow_mul ‖X ω‖ 2 m, Real.norm_eq_abs, sq_abs]
        ring
      have hint_term : Integrable (fun ω ↦ (s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ)) P := by
        simpa only [hX2m_eq] using hint_pow.const_mul (s ^ m / (Nat.factorial m : ℝ))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_term
        (Filter.Eventually.of_forall fun ω ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac_bound : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp 1 ^ m := by
        have hsum : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
            ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ (m : ℝ) ^ i / (Nat.factorial i : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
        have hexp_eq : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
          rw [← Real.exp_nat_mul, mul_one]
        linarith
      have hrhs_eq : (κ * Real.sqrt p) ^ (2 * m) = (2 * κ ^ 2) ^ m * (m : ℝ) ^ m := by
        rw [mul_pow, pow_mul (Real.sqrt p) 2 m, Real.sq_sqrt hp0.le]
        have hp_eq : p = 2 * (m : ℝ) := by simp [p]
        rw [hp_eq, mul_pow, pow_mul κ 2 m]
        ring
      calc ∫ ω, (s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ) ∂P
          = (s ^ m / (Nat.factorial m : ℝ)) * ∫ ω, ‖X ω‖ ^ (2 * m) ∂P := by
            simp_rw [hX2m_eq]; exact integral_const_mul _ _
        _ ≤ (s ^ m / (Nat.factorial m : ℝ)) * ((κ * Real.sqrt p) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 * s * κ ^ 2) ^ m * ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
            rw [hrhs_eq]; ring
        _ ≤ (2 * s * κ ^ 2) ^ m * Real.exp 1 ^ m :=
            mul_le_mul_of_nonneg_left hfac_bound (by positivity)
        _ = r ^ m := by simp only [r]; ring
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂P =
      ∑' m : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ)) ∂P := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) =
        ∑' m : ℕ, ENNReal.ofReal ((s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ)) := fun ω ↦ by
      have hhs : HasSum (fun m : ℕ ↦ (s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ))
          (Real.exp (s * X ω ^ 2)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (s * X ω ^ 2)
      rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hhs.summable]
    simp_rw [hpt]
    exact lintegral_tsum fun m ↦ (((hX_aem.pow_const 2).const_mul s).pow_const m).div_const _
      |>.ennreal_ofReal
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂P ≤
      ENNReal.ofReal (1 - r)⁻¹ := by
    rw [hlint_eq]
    calc ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal ((s * X ω ^ 2) ^ m / (Nat.factorial m : ℝ)) ∂P
        ≤ ∑' m : ℕ, ENNReal.ofReal (r ^ m) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' m : ℕ, r ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hr0 m)
            (summable_geometric_of_lt_one hr0 hsmall)).symm
      _ = ENNReal.ofReal (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hsmall]
  have hfin : HasFiniteIntegral (fun ω ↦ Real.exp (s * X ω ^ 2)) P := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ Real.exp (s * X ω ^ 2)) P :=
    ⟨((hX_aem.pow_const 2).const_mul s).exp.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le

private lemma hasSubgaussianMGF_of_norm_le_of_psi2ENorm_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} {X : Ω → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (hXZ : ∀ ω, |X ω| ≤ ‖Z ω‖) (hpsi2 : psi2ENorm Z P ≤ ENNReal.ofReal κ) :
    HasSubgaussianMGF X ⟨32 * κ ^ 2, by positivity⟩ P := by
  have hX_meas : AEStronglyMeasurable X P := hX_int.aestronglyMeasurable
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · have hZ1 : eLpNorm Z 1 P = 0 := by
      have hdiv : eLpNorm Z (ENNReal.ofReal 1) P / ENNReal.ofReal (Real.sqrt 1) ≤
          ENNReal.ofReal 0 :=
        (le_iSup (fun q : {p : ℝ // 1 ≤ p} ↦
          eLpNorm Z (ENNReal.ofReal q.1) P / ENNReal.ofReal (Real.sqrt q.1)) ⟨1, le_rfl⟩).trans
          hpsi2
      simpa using hdiv
    have hX1 : eLpNorm X 1 P = 0 :=
      le_antisymm ((eLpNorm_mono hX_meas fun ω ↦ by simpa [Real.norm_eq_abs] using hXZ ω).trans
        hZ1.le) bot_le
    have hX0 : X =ᵐ[P] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp hX1
    have h0 : HasSubgaussianMGF (0 : Ω → ℝ) 0 P := HasSubgaussianMGF.zero
    have hsub : HasSubgaussianMGF X 0 P := h0.congr hX0.symm
    have hzero : (⟨32 * (0 : ℝ) ^ 2, by positivity⟩ : ℝ≥0) = 0 := by ext; norm_num
    rw [hzero]
    exact hsub
  · have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    set a : ℝ := (8 * Real.exp 1 * κ ^ 2)⁻¹
    have ha_pos : 0 < a := by positivity
    have ha_small : 2 * Real.exp 1 * a * κ ^ 2 = 1 / 4 := by
      simp only [a]; field_simp; ring
    have ha_bd := integrable_and_integral_exp_sq_le_of_psi2ENorm_le hκ_pos.le ha_pos.le
      hX_meas hXZ hpsi2 (by linarith)
    have h_dom (t : ℝ) (ω : Ω) :
        Real.exp (t * X ω) ≤ Real.exp (2 * Real.exp 1 * κ ^ 2 * t ^ 2) *
          Real.exp (a * X ω ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (2 * a * X ω - t) ^ 2 := sq_nonneg _
      have h4a : 4 * a * (2 * Real.exp 1 * κ ^ 2) = 1 := by
        simp only [a]; field_simp; ring
      have hmul :
          4 * a * (t * X ω) ≤ 4 * a * (2 * Real.exp 1 * κ ^ 2 * t ^ 2 + a * X ω ^ 2) := by
        have hlin : 4 * a * (2 * Real.exp 1 * κ ^ 2 * t ^ 2 + a * X ω ^ 2) =
            t ^ 2 + 4 * a ^ 2 * X ω ^ 2 := by
          calc 4 * a * (2 * Real.exp 1 * κ ^ 2 * t ^ 2 + a * X ω ^ 2)
              = (4 * a * (2 * Real.exp 1 * κ ^ 2)) * t ^ 2 + 4 * a ^ 2 * X ω ^ 2 := by ring
            _ = t ^ 2 + 4 * a ^ 2 * X ω ^ 2 := by rw [h4a, one_mul]
        nlinarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hint_exp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
      (ha_bd.1.const_mul (Real.exp (2 * Real.exp 1 * κ ^ 2 * t ^ 2))).mono'
        (hX_meas.aemeasurable.const_mul t).exp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact h_dom t ω)
    refine ⟨hint_exp, fun t ↦ ?_⟩
    change ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((32 * κ ^ 2) * t ^ 2 / 2)
    rw [show (32 * κ ^ 2) * t ^ 2 / 2 = 16 * κ ^ 2 * t ^ 2 by ring]
    by_cases ht : |t| * κ ≤ 1 / 4
    · have ht2 : t ^ 2 * κ ^ 2 ≤ 1 / 16 := by
        have hsq : (|t| * κ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht 2
        rw [mul_pow, sq_abs] at hsq
        linarith
      set u : ℝ := 2 * Real.exp 1 * t ^ 2 * κ ^ 2
      have hu_nonneg : 0 ≤ u := by positivity
      have hu_le : u ≤ 1 / 2 := by
        have : 2 * Real.exp 1 * (t ^ 2 * κ ^ 2) ≤ 2 * 3 * (1 / 16) := by nlinarith
        linarith [show u = 2 * Real.exp 1 * (t ^ 2 * κ ^ 2) by ring]
      have hsq_bd := integrable_and_integral_exp_sq_le_of_psi2ENorm_le hκ_pos.le (sq_nonneg t)
        hX_meas hXZ hpsi2 (by linarith)
      have hle_int : ∫ ω, Real.exp (t * X ω) ∂P ≤
          ∫ ω, (t * X ω + Real.exp (t ^ 2 * X ω ^ 2)) ∂P := by
        refine integral_mono (hint_exp t) ((hX_int.const_mul t).add hsq_bd.1) fun ω ↦ ?_
        simpa [mul_pow] using exp_le_add_exp_sq (t * X ω)
      rw [integral_add (hX_int.const_mul t) hsq_bd.1, integral_const_mul, hX_mean, mul_zero,
        zero_add] at hle_int
      have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      have h2u_le : 2 * u ≤ 16 * κ ^ 2 * t ^ 2 := by
        have h1 : 2 * u = 4 * Real.exp 1 * (κ ^ 2 * t ^ 2) := by simp only [u]; ring
        nlinarith [sq_nonneg (κ * t)]
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ (1 - u)⁻¹ := hle_int.trans hsq_bd.2
        _ ≤ 1 + 2 * u := hinv_le
        _ ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        _ ≤ Real.exp (16 * κ ^ 2 * t ^ 2) := Real.exp_le_exp.mpr h2u_le
    · have ht' : 1 / 4 < |t| * κ := lt_of_not_ge ht
      have ht2 : 1 / 16 < κ ^ 2 * t ^ 2 := by
        have hsq : (1 / 4 : ℝ) ^ 2 < (|t| * κ) ^ 2 :=
          pow_lt_pow_left₀ ht' (by norm_num) (by norm_num)
        rw [mul_pow, sq_abs] at hsq
        linarith
      have hle_int : ∫ ω, Real.exp (t * X ω) ∂P ≤
          Real.exp (2 * Real.exp 1 * κ ^ 2 * t ^ 2) * ∫ ω, Real.exp (a * X ω ^ 2) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono (hint_exp t) (ha_bd.1.const_mul _) (h_dom t)
      have ha_int_le : ∫ ω, Real.exp (a * X ω ^ 2) ∂P ≤ Real.exp (1 / 2) := by
        have h43 : (1 - 2 * Real.exp 1 * a * κ ^ 2)⁻¹ = 4 / 3 := by rw [ha_small]; norm_num
        have h32 : (4 / 3 : ℝ) ≤ 1 + 1 / 2 := by norm_num
        linarith [ha_bd.2, Real.add_one_le_exp (1 / 2 : ℝ)]
      have hexp_le : 2 * Real.exp 1 * κ ^ 2 * t ^ 2 + 1 / 2 ≤ 16 * κ ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg (κ * t)]
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ Real.exp (2 * Real.exp 1 * κ ^ 2 * t ^ 2) * Real.exp (1 / 2) :=
            hle_int.trans (mul_le_mul_of_nonneg_left ha_int_le (Real.exp_pos _).le)
        _ = Real.exp (2 * Real.exp 1 * κ ^ 2 * t ^ 2 + 1 / 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (16 * κ ^ 2 * t ^ 2) := Real.exp_le_exp.mpr hexp_le

/-- Real and imaginary parts of an integrable centered complex random variable $Z$ with
`psi2ENorm Z P ≤ ENNReal.ofReal κ` have sub-Gaussian MGFs with variance proxy $32 \kappa^2$. -/
theorem hasSubgaussianMGF_re_im_of_psi2ENorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hInt : Integrable Z P) (hmean : ∫ ω, Z ω ∂P = 0)
    (hpsi2 : psi2ENorm Z P ≤ ENNReal.ofReal κ) :
    HasSubgaussianMGF (fun ω ↦ (Z ω).re) ⟨32 * κ ^ 2, by positivity⟩ P ∧
      HasSubgaussianMGF (fun ω ↦ (Z ω).im) ⟨32 * κ ^ 2, by positivity⟩ P := by
  have hre_mean : ∫ ω, (Z ω).re ∂P = 0 := by
    calc ∫ ω, (Z ω).re ∂P = (∫ ω, Z ω ∂P).re := Complex.reCLM.integral_comp_comm hInt
      _ = 0 := by rw [hmean, Complex.zero_re]
  have him_mean : ∫ ω, (Z ω).im ∂P = 0 := by
    calc ∫ ω, (Z ω).im ∂P = (∫ ω, Z ω ∂P).im := Complex.imCLM.integral_comp_comm hInt
      _ = 0 := by rw [hmean, Complex.zero_im]
  exact ⟨hasSubgaussianMGF_of_norm_le_of_psi2ENorm_le hκ hInt.re hre_mean
      (fun ω ↦ Complex.abs_re_le_norm (Z ω)) hpsi2,
    hasSubgaussianMGF_of_norm_le_of_psi2ENorm_le hκ hInt.im him_mean
      (fun ω ↦ Complex.abs_im_le_norm (Z ω)) hpsi2⟩

end FrobeniusAndOrliczSetup

/-! ### 2. SROP Mean, Anisotropy, and Hollow Second Moment -/

section SROPMomentsAndAnisotropy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aestronglyMeasurable_star_sketch {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄) (m : Fin M) (j : Fin Q) :
    AEStronglyMeasurable (fun ω ↦ star (α m j ω)) P :=
  continuous_star.comp_aestronglyMeasurable (h.integrable m j).aestronglyMeasurable

private lemma integral_star_sketch_eq_zero {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄) (m : Fin M) (j : Fin Q) :
    ∫ ω, star (α m j ω) ∂P = 0 := by
  change ∫ ω, (starRingEnd ℂ) (α m j ω) ∂P = 0
  rw [integral_conj, h.mean_zero m j, map_zero]

private lemma integral_star_mul_eq_ite {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (m : Fin M) (j k : Fin Q) :
    ∫ ω, star (α m j ω) * α m k ω ∂P = if j = k then (μ₂ : ℂ) else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hpt : (fun ω ↦ star (α m j ω) * α m j ω) = fun ω ↦ ((‖α m j ω‖ ^ 2 : ℝ) : ℂ) := by
      funext ω
      rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
    rw [hpt, integral_complex_ofReal, h.second_moment m j]
  · simp only [hjk, ↓reduceIte]
    have hp_ne : (m, j) ≠ (m, k) := fun hp ↦ hjk (Prod.ext_iff.mp hp).2
    have hind : IndepFun (fun ω ↦ star (α m j ω)) (α m k) P :=
      (h.indep.indepFun hp_ne).comp continuous_star.measurable measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral (aestronglyMeasurable_star_sketch h m j)
      (h.integrable m k).aestronglyMeasurable, integral_star_sketch_eq_zero h m j, zero_mul]

private lemma integrable_quad_sketch {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ}
    (h : IsSROPSketchDist P α μ₂ μ₄) (m : Fin M) (j k q r : Fin Q) :
    Integrable (fun ω ↦ star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) P := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) P :=
    ((((aestronglyMeasurable_star_sketch h m j).mul
      (h.integrable m k).aestronglyMeasurable).mul
      (h.integrable m q).aestronglyMeasurable).mul
      (aestronglyMeasurable_star_sketch h m r))
  have hdom : Integrable (fun ω ↦ ‖α m j ω‖ ^ 4 + ‖α m k ω‖ ^ 4 +
      ‖α m q ω‖ ^ 4 + ‖α m r ω‖ ^ 4) P :=
    (((h.integrable_norm_four m j).add (h.integrable_norm_four m k)).add
      (h.integrable_norm_four m q)).add (h.integrable_norm_four m r)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hj := norm_nonneg (α m j ω); have hk := norm_nonneg (α m k ω)
  have hq := norm_nonneg (α m q ω); have hr := norm_nonneg (α m r ω)
  have h4j : 2 * (‖α m j ω‖ ^ 2 * ‖α m k ω‖ ^ 2) ≤ ‖α m j ω‖ ^ 4 + ‖α m k ω‖ ^ 4 := by
    nlinarith [sq_nonneg (‖α m j ω‖ ^ 2 - ‖α m k ω‖ ^ 2)]
  have h4q : 2 * (‖α m q ω‖ ^ 2 * ‖α m r ω‖ ^ 2) ≤ ‖α m q ω‖ ^ 4 + ‖α m r ω‖ ^ 4 := by
    nlinarith [sq_nonneg (‖α m q ω‖ ^ 2 - ‖α m r ω‖ ^ 2)]
  simp only [norm_mul, norm_star]
  nlinarith [mul_nonneg hj hk, mul_nonneg hq hr,
    sq_nonneg (‖α m j ω‖ * ‖α m k ω‖ - ‖α m q ω‖ * ‖α m r ω‖)]

private lemma integrable_quad_pair {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ}
    (h : IsSROPSketchDist P α μ₂ μ₄) (m : Fin M) (j k : Fin Q) :
    Integrable (fun ω ↦ star (α m j ω) * α m k ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ star (α m j ω) * α m k ω) P :=
    (aestronglyMeasurable_star_sketch h m j).mul (h.integrable m k).aestronglyMeasurable
  refine ((h.integrable_norm_sq m j).add (h.integrable_norm_sq m k)).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [norm_mul, norm_star, Pi.add_apply]
  nlinarith [sq_nonneg (‖α m j ω‖ - ‖α m k ω‖), norm_nonneg (α m j ω), norm_nonneg (α m k ω)]

/-- Mean of the SROP operator: for any matrix $I$ and any sketching family satisfying
`IsSROPSketchDist P α μ₂ μ₄`, $\mathbb{E}[\mathcal{A}_m(I)] = \mu_2\,\mathrm{Re}(\mathrm{tr}\,I)$.
-/
theorem integral_sropOp_eq_mu2_mul_trace_re {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (I : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    ∫ ω, sropOp (fun m' q ↦ α m' q ω) I m ∂P = μ₂ * I.trace.re := by
  have h_pt (ω : Ω) : dotProduct (star (α m · ω)) (I.mulVec (α m · ω)) =
      ∑ j : Fin Q, ∑ k : Fin Q, I j k * (star (α m j ω) * α m k ω) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk (j k : Fin Q) : Integrable (fun ω ↦ I j k * (star (α m j ω) * α m k ω)) P :=
    (integrable_quad_pair h m j k).const_mul (I j k)
  have hint_c : Integrable (fun ω ↦ dotProduct (star (α m · ω)) (I.mulVec (α m · ω))) P := by
    simp_rw [h_pt]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      hint_jk j k
  have h_cexp : ∫ ω, dotProduct (star (α m · ω)) (I.mulVec (α m · ω)) ∂P =
      ((μ₂ : ℂ) * I.trace) := by
    simp_rw [h_pt]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      hint_jk j k]
    calc ∑ j : Fin Q, ∫ ω, ∑ k : Fin Q, I j k * (star (α m j ω) * α m k ω) ∂P
        = ∑ j : Fin Q, ∑ k : Fin Q, I j k * ∫ ω, star (α m j ω) * α m k ω ∂P :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
            exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ = ∑ j : Fin Q, I j j * (μ₂ : ℂ) := Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
              rw [integral_star_mul_eq_ite h m j k,
                ite_eq_right_iff.mpr fun h1 ↦ (hkj h1.symm).elim, mul_zero]) (by simp)]
            rw [integral_star_mul_eq_ite h m j j]
            simp
      _ = (μ₂ : ℂ) * I.trace := by
            simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]; congr 1 with j; ring
  have hre : ∫ ω, sropOp (fun m' q ↦ α m' q ω) I m ∂P =
      (∫ ω, dotProduct (star (α m · ω)) (I.mulVec (α m · ω)) ∂P).re := by
    simp_rw [sropOp_apply_eq_re_dotProduct]
    exact Complex.reCLM.integral_comp_comm hint_c
  rw [hre, h_cexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma iIndepFun_row {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ}
    (h : IsSROPSketchDist P α μ₂ μ₄) (m : Fin M) :
    iIndepFun (fun q : Fin Q ↦ α m q) P :=
  h.indep.precomp (g := fun q : Fin Q ↦ (m, q)) (fun _ _ hq ↦ congrArg Prod.snd hq)

private lemma integral_one_three_eq_zero {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (m : Fin M) {x a b c : Fin Q} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    {φ : ℂ → ℂ} (hφ : Measurable φ) (hφ_zero : ∫ ω, φ (α m x ω) ∂P = 0)
    {ψ : ℂ × ℂ × ℂ → ℂ} (hψ : Measurable ψ) :
    ∫ ω, φ (α m x ω) * ψ (α m a ω, α m b ω, α m c ω) ∂P = 0 := by
  let S : Finset (Fin Q) := {a, b, c}
  have hxS : x ∉ S := by simp [S, hxa, hxb, hxc]
  have hind_row := iIndepFun_row h m
  have hmeas_row (q : Fin Q) : AEMeasurable (α m q) P :=
    (h.integrable m q).aestronglyMeasurable.aemeasurable
  have hind_fin : IndepFun (fun ω (i : ({x} : Finset (Fin Q))) ↦ α m i.1 ω)
      (fun ω (i : S) ↦ α m i.1 ω) P :=
    hind_row.indepFun_finset₀ {x} S (Finset.disjoint_singleton_left.mpr hxS) hmeas_row
  let g₁ : (({x} : Finset (Fin Q)) → ℂ) → ℂ := fun u ↦ φ (u ⟨x, Finset.mem_singleton_self x⟩)
  let g₂ : (S → ℂ) → ℂ := fun v ↦
    ψ (v ⟨a, by simp [S]⟩, v ⟨b, by simp [S]⟩, v ⟨c, by simp [S]⟩)
  have hg₁ : Measurable g₁ := hφ.comp (measurable_pi_apply _)
  have hg₂ : Measurable g₂ := hψ.comp ((measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hind_g : IndepFun (fun ω ↦ φ (α m x ω))
      (fun ω ↦ ψ (α m a ω, α m b ω, α m c ω)) P := hind_fin.comp hg₁ hg₂
  have hm₁ : AEStronglyMeasurable (fun ω ↦ φ (α m x ω)) P :=
    (hφ.comp_aemeasurable (hmeas_row x)).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun ω ↦ ψ (α m a ω, α m b ω, α m c ω)) P :=
    (hψ.comp_aemeasurable ((hmeas_row a).prodMk
      ((hmeas_row b).prodMk (hmeas_row c)))).aestronglyMeasurable
  rw [hind_g.integral_fun_mul_eq_mul_integral hm₁ hm₂, hφ_zero, zero_mul]

private lemma integral_quad_term {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (m : Fin M) (j k q r : Fin Q) :
    ∫ ω, star (α m j ω) * α m k ω * α m q ω * star (α m r ω) ∂P =
      if q = r then (if j = k then (if j = q then (μ₄ : ℂ) else (μ₂ : ℂ) ^ 2) else 0)
      else (if j = q ∧ k = r then (μ₂ : ℂ) ^ 2 else 0) := by
  have hind_row := iIndepFun_row h m
  by_cases hqr : q = r
  · subst hqr; simp only [↓reduceIte]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      by_cases hjq : j = q
      · subst hjq; simp only [↓reduceIte]
        have hpt : (fun ω ↦ star (α m j ω) * α m j ω * α m j ω * star (α m j ω)) =
            fun ω ↦ ((‖α m j ω‖ ^ 4 : ℝ) : ℂ) := by
          funext ω
          have h1 : star (α m j ω) * α m j ω = ((‖α m j ω‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
          calc star (α m j ω) * α m j ω * α m j ω * star (α m j ω)
              = (star (α m j ω) * α m j ω) * (star (α m j ω) * α m j ω) := by ring
            _ = ((‖α m j ω‖ ^ 2 : ℝ) : ℂ) * ((‖α m j ω‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
            _ = ((‖α m j ω‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
        rw [hpt, integral_complex_ofReal, h.fourth_moment m j]
      · simp only [hjq, ↓reduceIte]
        have hind2 : IndepFun (fun ω ↦ star (α m j ω) * α m j ω)
            (fun ω ↦ α m q ω * star (α m q ω)) P :=
          (hind_row.indepFun hjq).comp (φ := fun z ↦ star z * z)
            (ψ := fun z ↦ z * star z) (by fun_prop) (by fun_prop)
        have hrew : (fun ω ↦ star (α m j ω) * α m j ω * α m q ω * star (α m q ω)) =
            fun ω ↦ (star (α m j ω) * α m j ω) * (α m q ω * star (α m q ω)) := by
          funext ω; ring
        rw [hrew, hind2.integral_fun_mul_eq_mul_integral
          ((integrable_quad_pair h m j j).aestronglyMeasurable)
          (( by simpa [mul_comm] using integrable_quad_pair h m q q :
            Integrable (fun ω ↦ α m q ω * star (α m q ω)) P).aestronglyMeasurable)]
        have hj2 := integral_star_mul_eq_ite h m j j
        have hq2 := integral_star_mul_eq_ite h m q q
        simp only [↓reduceIte] at hj2 hq2
        rw [hj2, show (fun ω ↦ α m q ω * star (α m q ω)) =
          fun ω ↦ star (α m q ω) * α m q ω by funext ω; ring, hq2, sq]
    · simp only [hjk, ↓reduceIte]
      by_cases hjq : j = q
      · subst hjq
        have hkj : k ≠ j := Ne.symm hjk
        have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m j ω * star (α m j ω)) =
            fun ω ↦ α m k ω * (star (α m j ω) * α m j ω * star (α m j ω)) := by funext ω; ring
        rw [hrew]
        exact integral_one_three_eq_zero h m hkj hkj hkj measurable_id (h.mean_zero m k)
          (ψ := fun p ↦ star p.1 * p.2.1 * star p.2.2) (by fun_prop)
      · have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m q ω * star (α m q ω)) =
            fun ω ↦ star (α m j ω) * (α m k ω * α m q ω * star (α m q ω)) := by funext ω; ring
        rw [hrew]
        exact integral_one_three_eq_zero h m hjk hjq hjq continuous_star.measurable
          (integral_star_sketch_eq_zero h m j)
          (ψ := fun p ↦ p.1 * p.2.1 * star p.2.2) (by fun_prop)
  · simp only [hqr, ↓reduceIte]
    by_cases hcond : j = q ∧ k = r
    · rcases hcond with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      have hind2 : IndepFun (fun ω ↦ star (α m j ω) * α m j ω)
          (fun ω ↦ α m k ω * star (α m k ω)) P :=
        (hind_row.indepFun hqr).comp (φ := fun z ↦ star z * z)
          (ψ := fun z ↦ z * star z) (by fun_prop) (by fun_prop)
      have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m j ω * star (α m k ω)) =
          fun ω ↦ (star (α m j ω) * α m j ω) * (α m k ω * star (α m k ω)) := by
        funext ω; ring
      rw [hrew, hind2.integral_fun_mul_eq_mul_integral
        ((integrable_quad_pair h m j j).aestronglyMeasurable)
        ((by simpa [mul_comm] using integrable_quad_pair h m k k :
          Integrable (fun ω ↦ α m k ω * star (α m k ω)) P).aestronglyMeasurable)]
      have hj2 := integral_star_mul_eq_ite h m j j
      have hk2 := integral_star_mul_eq_ite h m k k
      simp only [↓reduceIte] at hj2 hk2
      rw [hj2, show (fun ω ↦ α m k ω * star (α m k ω)) =
        fun ω ↦ star (α m k ω) * α m k ω by funext ω; ring, hk2, sq]
    · simp only [hcond, ↓reduceIte]
      by_cases hjq : j = q
      · subst hjq
        have hkr : k ≠ r := fun hkr ↦ hcond ⟨rfl, hkr⟩
        have hrj : r ≠ j := fun hrj ↦ hqr hrj.symm
        have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m j ω * star (α m r ω)) =
            fun ω ↦ star (α m r ω) * (star (α m j ω) * α m k ω * α m j ω) := by
          funext ω; ring
        rw [hrew]
        exact integral_one_three_eq_zero h m hrj hkr.symm hrj continuous_star.measurable
          (integral_star_sketch_eq_zero h m r)
          (ψ := fun p ↦ star p.1 * p.2.1 * p.2.2) (by fun_prop)
      · by_cases hjr : j = r
        · subst hjr
          by_cases hjk : j = k
          · subst hjk
            have hqj : q ≠ j := fun hqj ↦ hqr hqj
            have hrew : (fun ω ↦ star (α m j ω) * α m j ω * α m q ω * star (α m j ω)) =
                fun ω ↦ α m q ω * (star (α m j ω) * α m j ω * star (α m j ω)) := by
              funext ω; ring
            rw [hrew]
            exact integral_one_three_eq_zero h m hqj hqj hqj measurable_id (h.mean_zero m q)
              (ψ := fun p ↦ star p.1 * p.2.1 * star p.2.2) (by fun_prop)
          · by_cases hkq : k = q
            · subst hkq
              have hind2 : IndepFun (fun ω ↦ star (α m j ω) ^ 2) (fun ω ↦ α m k ω ^ 2) P :=
                (hind_row.indepFun hjk).comp (φ := fun z ↦ star z ^ 2)
                  (ψ := fun z ↦ z ^ 2) (by fun_prop) (by fun_prop)
              have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m k ω * star (α m j ω)) =
                  fun ω ↦ star (α m j ω) ^ 2 * α m k ω ^ 2 := by funext ω; ring
              have hstar_sq_meas : AEStronglyMeasurable (fun ω ↦ star (α m j ω) ^ 2) P :=
                ((aestronglyMeasurable_star_sketch h m j).pow 2)
              rw [hrew, hind2.integral_fun_mul_eq_mul_integral hstar_sq_meas
                (h.integrable_sq m k).aestronglyMeasurable, h.sq_mean_zero m k, mul_zero]
            · have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m q ω * star (α m j ω)) =
                  fun ω ↦ α m k ω * (star (α m j ω) * α m q ω * star (α m j ω)) := by
                funext ω; ring
              rw [hrew]
              exact integral_one_three_eq_zero h m (Ne.symm hjk) hkq (Ne.symm hjk) measurable_id
                (h.mean_zero m k) (ψ := fun p ↦ star p.1 * p.2.1 * star p.2.2) (by fun_prop)
        · by_cases hjk : j = k
          · subst hjk
            by_cases hqj : q = j
            · exact (hjq hqj.symm).elim
            · have hrj : r ≠ j := Ne.symm hjr
              have hrew : (fun ω ↦ star (α m j ω) * α m j ω * α m q ω * star (α m r ω)) =
                  fun ω ↦ α m q ω * (star (α m j ω) * α m j ω * star (α m r ω)) := by
                funext ω; ring
              rw [hrew]
              exact integral_one_three_eq_zero h m hqj hqj hqr measurable_id (h.mean_zero m q)
                (ψ := fun p ↦ star p.1 * p.2.1 * star p.2.2) (by fun_prop)
          · have hrew : (fun ω ↦ star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) =
                fun ω ↦ star (α m j ω) * (α m k ω * α m q ω * star (α m r ω)) := by
              funext ω; ring
            rw [hrew]
            exact integral_one_three_eq_zero h m hjk hjq hjr continuous_star.measurable
              (integral_star_sketch_eq_zero h m j)
              (ψ := fun p ↦ p.1 * p.2.1 * star p.2.2) (by fun_prop)

private lemma ofReal_sropOp_eq_dotProduct {Q M : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (α : Fin M → Fin Q → ℂ) (m : Fin M) :
    (sropOp α I m : ℂ) = dotProduct (star (α m)) (I.mulVec (α m)) := by
  rw [sropOp_apply_eq_re_dotProduct]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, ← frobInner_rankOneSketch]
    exact (im_frobInner_rankOneSketch_of_isHermitian hH (α m)).symm

private lemma ofReal_sropOp_eq_sum {Q M : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (α : Fin M → Fin Q → ℂ) (m : Fin M) :
    (sropOp α I m : ℂ) = ∑ j : Fin Q, ∑ k : Fin Q, I j k * (star (α m j) * α m k) := by
  rw [ofReal_sropOp_eq_dotProduct hH]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma ofReal_sropOp_mul_entry_eq {Q M : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (α : Fin M → Fin Q → ℂ) (m : Fin M) (q r : Fin Q) :
    (sropOp α I m : ℂ) * (α m q * star (α m r)) =
      ∑ j : Fin Q, ∑ k : Fin Q, I j k * (star (α m j) * α m k * α m q * star (α m r)) := by
  rw [ofReal_sropOp_eq_sum hH, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Anisotropy identity for the SROP operator: for any Hermitian matrix $I$ and $M > 0$,
$M^{-1} \mathbb{E}[\boldsymbol{\mathcal{A}}^*(\boldsymbol{\mathcal{A}}(I))] =
\mu_2^2 I + (\mu_4 - 2\mu_2^2) I_{\mathrm{d}} + \mu_2^2 (\mathrm{tr}\,I) \boldsymbol{1}$. -/
theorem integral_sropAdjoint_sropOp_eq {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (q r : Fin Q) :
    (M : ℂ)⁻¹ * ∫ ω, sropAdjoint (fun m q' ↦ α m q' ω)
        (sropOp (fun m q' ↦ α m q' ω) I) q r ∂P =
      ((μ₂ ^ 2 : ℝ) : ℂ) * I q r + ((μ₄ - 2 * μ₂ ^ 2 : ℝ) : ℂ) * diagPart I q r +
        ((μ₂ ^ 2 : ℝ) : ℂ) * I.trace * (1 : Matrix (Fin Q) (Fin Q) ℂ) q r := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpt_m (m : Fin M) (ω : Ω) :
      (sropOp (fun m' q' ↦ α m' q' ω) I m : ℂ) * (α m q ω * star (α m r ω)) =
        ∑ j : Fin Q, ∑ k : Fin Q, I j k *
          (star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) :=
    ofReal_sropOp_mul_entry_eq hH (fun m' q' ↦ α m' q' ω) m q r
  have hint_jk (m : Fin M) (j k : Fin Q) : Integrable
      (fun ω ↦ I j k * (star (α m j ω) * α m k ω * α m q ω * star (α m r ω))) P :=
    (integrable_quad_sketch h m j k q r).const_mul (I j k)
  have hsingle (m : Fin M) :
      ∫ ω, (sropOp (fun m' q' ↦ α m' q' ω) I m : ℂ) * (α m q ω * star (α m r ω)) ∂P =
        ((μ₂ ^ 2 : ℝ) : ℂ) * I q r + ((μ₄ - 2 * μ₂ ^ 2 : ℝ) : ℂ) * diagPart I q r +
          ((μ₂ ^ 2 : ℝ) : ℂ) * I.trace * (1 : Matrix (Fin Q) (Fin Q) ℂ) q r := by
    simp_rw [hpt_m m]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      hint_jk m j k]
    have hsum_eq : ∑ j : Fin Q, ∫ ω, ∑ k : Fin Q,
          I j k * (star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) ∂P =
        ∑ j : Fin Q, ∑ k : Fin Q, I j k *
          ∫ ω, star (α m j ω) * α m k ω * α m q ω * star (α m r ω) ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk m j k]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [hsum_eq]
    simp_rw [integral_quad_term h m]
    by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte, diagPart_apply_self, Matrix.one_apply_eq, mul_one]
      have hdiag : (∑ j : Fin Q, ∑ k : Fin Q,
          I j k * (if j = k then (if j = q then (μ₄ : ℂ) else (μ₂ : ℂ) ^ 2) else 0)) =
          ∑ j : Fin Q, I j j * (if j = q then (μ₄ : ℂ) else (μ₂ : ℂ) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp only [hkj.symm, ↓reduceIte, mul_zero])
          (by simp)]
        simp
      rw [hdiag]
      have hsplit : (∑ j : Fin Q, I j j * (if j = q then (μ₄ : ℂ) else (μ₂ : ℂ) ^ 2)) =
          I q q * (μ₄ : ℂ) + ∑ j ∈ Finset.univ.erase q, I j j * (μ₂ : ℂ) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ I j j * (if j = q then (μ₄ : ℂ) else (μ₂ : ℂ) ^ 2)) (Finset.mem_univ q)]
        simp only [↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      have htr : I.trace = I q q + ∑ j ∈ Finset.univ.erase q, I j j := by
        change ∑ j : Fin Q, I j j = I q q + ∑ j ∈ Finset.univ.erase q, I j j
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ I j j) (Finset.mem_univ q)).symm
      rw [hsplit, htr, ← Finset.sum_mul]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    · simp only [hqr, ↓reduceIte, diagPart_apply_of_ne I hqr, mul_zero, add_zero,
        Matrix.one_apply_ne hqr]
      rw [Finset.sum_eq_single q (fun j _ hjq ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [hjq]) (by simp)]
      rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr]) (by simp)]
      simp only [and_self, ↓reduceIte, Complex.ofReal_pow]
      ring
  have hint_m (m : Fin M) : Integrable
      (fun ω ↦ (sropOp (fun m' q' ↦ α m' q' ω) I m : ℂ) * (α m q ω * star (α m r ω))) P := by
    simp_rw [hpt_m m]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      hint_jk m j k
  simp_rw [sropAdjoint_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]

/-- Unbiasedness of centered SROP: for any matrix $J$ and SROP sketching distribution,
$\mathbb{E}[\mathcal{A}^{\mathrm{c}}(J)_m] = 0$. -/
theorem integral_centeredSropOp_eq_zero {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    (J : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    ∫ ω, centeredSropOp (fun m' q ↦ α m' q ω) J m ∂P = 0 := by
  have hint_srop (j : Fin M) : Integrable (fun ω ↦ sropOp (fun m' q ↦ α m' q ω) J j) P := by
    have h_pt (ω : Ω) : sropOp (fun m' q ↦ α m' q ω) J j =
        (∑ a : Fin Q, ∑ b : Fin Q, J a b * (star (α j a ω) * α j b ω)).re := by
      rw [sropOp_apply_eq_re_dotProduct]; congr 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [h_pt]
    exact (integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_quad_pair h j a b).const_mul (J a b)).re
  have hpt (ω : Ω) : centeredSropOp (fun m' q ↦ α m' q ω) J m =
      sropOp (fun m' q ↦ α m' q ω) J m -
        (M : ℝ)⁻¹ * ∑ j : Fin M, sropOp (fun m' q ↦ α m' q ω) J j := by
    rw [centeredSropOp_eq_centerVec_sropOp, centerVec_apply]
  simp_rw [hpt]
  rw [integral_sub (hint_srop m) ((integrable_finsetSum Finset.univ fun j _ ↦
      hint_srop j).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_srop j]
  simp_rw [integral_sropOp_eq_mu2_mul_trace_re h J]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos m).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hM', one_mul, sub_self]

/-- Zero mean of the SROP operator on any hollow matrix $I$. -/
theorem integral_sropOp_eq_zero_of_isHollow {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hHol : IsHollow I) (m : Fin M) :
    ∫ ω, sropOp (fun m' q ↦ α m' q ω) I m ∂P = 0 := by
  have htr : I.trace = 0 := Finset.sum_eq_zero fun q _ ↦ hHol q
  rw [integral_sropOp_eq_mu2_mul_trace_re h I m, htr, Complex.zero_re, mul_zero]

/-- Isotropy of the SROP normal operator on hollow Hermitian matrices:
$M^{-1}\mathbb{E}[\boldsymbol{\mathcal{A}}^*(\boldsymbol{\mathcal{A}}(I))] = \mu_2^2 I$. -/
theorem integral_sropAdjoint_sropOp_of_isHollow {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) (q r : Fin Q) :
    (M : ℂ)⁻¹ * ∫ ω, sropAdjoint (fun m q' ↦ α m q' ω)
        (sropOp (fun m q' ↦ α m q' ω) I) q r ∂P = ((μ₂ ^ 2 : ℝ) : ℂ) * I q r := by
  rw [integral_sropAdjoint_sropOp_eq hM h hH q r]
  have hdiag : diagPart I q r = 0 := by
    by_cases hqr : q = r
    · subst hqr; simp [hHol q]
    · simp [hqr]
  have htr : I.trace = 0 := Finset.sum_eq_zero fun j _ ↦ hHol j
  simp [hdiag, htr]

/-- Second moment of a single SROP coordinate on a hollow Hermitian matrix:
$\mathbb{E}[(\mathcal{A}_m(I))^2] = \mu_2^2 \|I\|_F^2$. -/
theorem integral_sq_sropOp_of_isHollow {Q M : ℕ}
    {α : Fin M → Fin Q → Ω → ℂ} {μ₂ μ₄ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) (m : Fin M) :
    ∫ ω, sropOp (fun m' q ↦ α m' q ω) I m ^ 2 ∂P = μ₂ ^ 2 * frobNorm I ^ 2 := by
  have hpt (ω : Ω) : ((sropOp (fun m' q ↦ α m' q ω) I m ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin Q, ∑ k : Fin Q, ∑ q : Fin Q, ∑ r : Fin Q,
        (I j k * star (I q r)) * (star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) := by
    have h1 := ofReal_sropOp_eq_sum hH (fun m' q ↦ α m' q ω) m
    have h2 : star (sropOp (fun m' q ↦ α m' q ω) I m : ℂ) =
        ∑ q : Fin Q, ∑ r : Fin Q, star (I q r) * (α m q ω * star (α m r ω)) := by
      rw [h1, star_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_mul', star_mul', star_star]
    have hsq : ((sropOp (fun m' q ↦ α m' q ω) I m ^ 2 : ℝ) : ℂ) =
        (sropOp (fun m' q ↦ α m' q ω) I m : ℂ) *
          star (sropOp (fun m' q ↦ α m' q ω) I m : ℂ) := by
      simp [sq]
    rw [hsq, h2, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hint_t (j k q r : Fin Q) : Integrable (fun ω ↦
      (I j k * star (I q r)) * (star (α m j ω) * α m k ω * α m q ω * star (α m r ω))) P :=
    (integrable_quad_sketch h m j k q r).const_mul _
  have h_sum : ∫ ω, ((sropOp (fun m' q ↦ α m' q ω) I m ^ 2 : ℝ) : ℂ) ∂P =
      ((μ₂ ^ 2 * frobNorm I ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun r _ ↦
      hint_t j k q r]
    calc ∑ j : Fin Q, ∫ ω, ∑ k : Fin Q, ∑ q : Fin Q, ∑ r : Fin Q,
          (I j k * star (I q r)) * (star (α m j ω) * α m k ω * α m q ω * star (α m r ω)) ∂P
        = ∑ j : Fin Q, ∑ k : Fin Q, ∑ q : Fin Q, ∑ r : Fin Q,
            (I j k * star (I q r)) *
              ∫ ω, star (α m j ω) * α m k ω * α m q ω * star (α m r ω) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦ hint_t j k q r]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun q _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦ hint_t j k q r]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun r _ ↦ hint_t j k q r]
          exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      _ = ∑ j : Fin Q, ∑ k : Fin Q, (I j k * star (I j k)) * (μ₂ : ℂ) ^ 2 := by
          simp_rw [integral_quad_term h m]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp [hHol j]
          · rw [Finset.sum_eq_single j (fun q _ hqj ↦ Finset.sum_eq_zero fun r _ ↦ by
                by_cases hqr : q = r
                · subst hqr; simp [hjk]
                · simp [hqr, hqj.symm]) (by simp)]
            rw [Finset.sum_eq_single k (fun r _ hrk ↦ by
                by_cases hjr : j = r
                · subst hjr; simp [hjk]
                · simp [hjr, hrk.symm]) (by simp)]
            simp [hjk]
      _ = ((μ₂ ^ 2 * frobNorm I ^ 2 : ℝ) : ℂ) := by
          have hnorm (j k : Fin Q) : I j k * star (I j k) = ((‖I j k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
          simp_rw [hnorm, ← Finset.sum_mul, ← Complex.ofReal_sum]
          rw [← sq_frobNorm]
          push_cast; ring
  have hre := congrArg Complex.re h_sum
  rw [integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

end SROPMomentsAndAnisotropy

/-! ### 3. Complex Hollow Hanson–Wright Inequality -/

section ComplexHollowHansonWright

private lemma hasTwoSidedSubGammaMGF_avg {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Ω → ℝ} {v c : ℝ≥0}
    (hU : ∀ i ∈ s, HasTwoSidedSubGammaMGF (U i) v c P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, U i ω) v c P := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hpt_le (t : ℝ) (ω : Ω) :
      Real.exp (t * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, U i ω)) ≤
        (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * U i ω) := by
    have hj := convexOn_exp.map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
      (p := fun i ↦ t * U i ω) (fun _ _ ↦ by positivity)
      (by simp [hcard_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    exact (le_of_eq (congrArg Real.exp (by ring))).trans hj
  have hmeas_sum : AEMeasurable (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, U i ω) P := by
    refine AEMeasurable.const_mul ?_ _
    exact s.aemeasurable_fun_sum fun i hi ↦ (hU i hi).right.aemeasurable
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · have hdom : Integrable (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * U i ω)) P :=
      (integrable_finsetSum s fun i hi ↦ (hU i hi).integrable_exp_mul hct).const_mul _
    exact hdom.mono' ((hmeas_sum.const_mul t).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hpt_le t ω)
  · have hint_lhs : Integrable
        (fun ω ↦ Real.exp (t * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, U i ω))) P := by
      have hdom : Integrable (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * U i ω)) P :=
        (integrable_finsetSum s fun i hi ↦ (hU i hi).integrable_exp_mul hct).const_mul _
      exact hdom.mono' ((hmeas_sum.const_mul t).exp.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hpt_le t ω)
    have hint_rhs : Integrable (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * U i ω)) P :=
      (integrable_finsetSum s fun i hi ↦ (hU i hi).integrable_exp_mul hct).const_mul _
    calc mgf (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, U i ω) P t
        ≤ ∫ ω, (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * U i ω) ∂P :=
          integral_mono hint_lhs hint_rhs (hpt_le t)
      _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, mgf (U i) P t := by
          rw [integral_const_mul, integral_finsetSum s fun i hi ↦
            (hU i hi).integrable_exp_mul hct]
          rfl
      _ ≤ (s.card : ℝ)⁻¹ *
            ∑ _i ∈ s, Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hU i hi).mgf_le hct)
            (by positivity)
      _ = Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne']

private lemma hasTwoSidedSubGammaMGF_add3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U₀ U₁ U₂ : Ω → ℝ} {v c : ℝ≥0}
    (h₀ : HasTwoSidedSubGammaMGF U₀ v c P) (h₁ : HasTwoSidedSubGammaMGF U₁ v c P)
    (h₂ : HasTwoSidedSubGammaMGF U₂ v c P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ U₀ ω + U₁ ω + U₂ ω) (9 * v) (3 * c) P := by
  let V : Fin 3 → Ω → ℝ := ![fun ω ↦ 3 * U₀ ω, fun ω ↦ 3 * U₁ ω, fun ω ↦ 3 * U₂ ω]
  have hv9 : ‖(3 : ℝ)‖₊ ^ 2 * v ≤ 9 * v := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hc3 : ‖(3 : ℝ)‖₊ * c ≤ 3 * c := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hV : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasTwoSidedSubGammaMGF (V i) (9 * v) (3 * c) P := by
    intro i _
    fin_cases i
    · exact (h₀.const_mul 3).mono hv9 hc3
    · exact (h₁.const_mul 3).mono hv9 hc3
    · exact (h₂.const_mul 3).mono hv9 hc3
  have havg := hasTwoSidedSubGammaMGF_avg Finset.univ_nonempty hV
  refine havg.congr (.of_forall fun ω ↦ ?_)
  simp [V, Fin.sum_univ_three]
  ring

private lemma l2_opNorm_le_sqrt_sum_sq {Q : ℕ} (M : Matrix (Fin Q) (Fin Q) ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, M j k ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  set T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
  have hTx_sq : ‖T x‖ ^ 2 ≤ (∑ j : Fin Q, ∑ k : Fin Q, M j k ^ 2) * ‖x‖ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ∑ j : Fin Q, (∑ k : Fin Q, M j k * x.ofLp k) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hTj : (T x).ofLp j = ∑ k : Fin Q, M j k * x.ofLp k := by
        simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hTj, Real.norm_eq_abs, sq_abs]
    have h2 : ‖x‖ ^ 2 = ∑ k : Fin Q, x.ofLp k ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [h1, h2, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ M j k) (fun k ↦ x.ofLp k)
  have hrhs_nn : 0 ≤ Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, M j k ^ 2) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  have hrhs_sq : (Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, M j k ^ 2) * ‖x‖) ^ 2 =
      (∑ j : Fin Q, ∑ k : Fin Q, M j k ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (M j k))]
  exact (sq_le_sq₀ (norm_nonneg (T x)) hrhs_nn).mp (hTx_sq.trans_eq hrhs_sq.symm)

private lemma four_mul_sum_selector_eq_card {Q : ℕ} {j k : Fin Q} (hjk : j ≠ k) :
    4 * (∑ Λ : Finset (Fin Q), if j ∈ Λ ∧ k ∉ Λ then (1 : ℝ) else 0) =
      (Fintype.card (Finset (Fin Q)) : ℝ) := by
  let flip (a : Fin Q) : Finset (Fin Q) ≃ Finset (Fin Q) :=
    ⟨(symmDiff · {a}), (symmDiff · {a}), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hfl (p q : Finset (Fin Q) → Prop) [DecidablePred p] [DecidablePred q] (a : Fin Q)
      (h : ∀ Λ, p (flip a Λ) ↔ q Λ) :
      (∑ Λ : Finset (Fin Q), if p Λ then (1 : ℝ) else 0) =
        ∑ Λ : Finset (Fin Q), if q Λ then 1 else 0 := by
    rw [← Equiv.sum_comp (flip a)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [h]
  have hff := hfl (fun Λ ↦ j ∉ Λ ∧ k ∉ Λ) (fun Λ ↦ j ∈ Λ ∧ k ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hjk.symm]
  have htt := hfl (fun Λ ↦ j ∈ Λ ∧ k ∈ Λ) (fun Λ ↦ j ∈ Λ ∧ k ∉ Λ) k
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hjk]
  have hft := (hfl (fun Λ ↦ j ∉ Λ ∧ k ∈ Λ) (fun Λ ↦ j ∉ Λ ∧ k ∉ Λ) k
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hjk]).trans hff
  calc 4 * (∑ Λ : Finset (Fin Q), if j ∈ Λ ∧ k ∉ Λ then (1 : ℝ) else 0)
      = ∑ Λ : Finset (Fin Q),
          ((if j ∈ Λ ∧ k ∉ Λ then (1 : ℝ) else 0) + (if j ∉ Λ ∧ k ∉ Λ then 1 else 0) +
            (if j ∈ Λ ∧ k ∈ Λ then 1 else 0) + (if j ∉ Λ ∧ k ∈ Λ then 1 else 0)) := by
        simp_rw [Finset.sum_add_distrib]; rw [hff, htt, hft]; ring
    _ = (Fintype.card (Finset (Fin Q)) : ℝ) := by
        rw [show (Fintype.card (Finset (Fin Q)) : ℝ) =
          ∑ _Λ : Finset (Fin Q), (1 : ℝ) by simp]
        exact Finset.sum_congr rfl fun Λ _ ↦ by
          by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;> simp [hj, hk]

private lemma sropOp_eq_quadForm_re_im_decomp {Q M : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (α : Fin M → Fin Q → ℂ) (m : Fin M) :
    sropOp α I m =
      quadForm (Matrix.of fun j k ↦ (I j k).re) (fun q (_ : Unit) ↦ (α m q).re) () +
      quadForm (Matrix.of fun j k ↦ (I j k).re) (fun q (_ : Unit) ↦ (α m q).im) () +
      (-2 * ∑ j : Fin Q, ∑ k : Fin Q, (I j k).im * (α m j).re * (α m k).im) := by
  have hre : sropOp α I m =
      ∑ j : Fin Q, ∑ k : Fin Q, (I j k * (star (α m j) * α m k)).re := by
    rw [sropOp_apply_eq_re_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ring
  have hterm (j k : Fin Q) :
      (I j k * (star (α m j) * α m k)).re =
        (I j k).re * (α m j).re * (α m k).re + (I j k).re * (α m j).im * (α m k).im -
          (I j k).im * (α m j).re * (α m k).im + (I j k).im * (α m k).re * (α m j).im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hskew : ∑ j : Fin Q, ∑ k : Fin Q, (I j k).im * (α m k).re * (α m j).im =
      -∑ j : Fin Q, ∑ k : Fin Q, (I j k).im * (α m j).re * (α m k).im := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have him : (I j k).im = -(I k j).im := by
      have heq := congrArg Complex.im (hH.apply j k)
      simpa using heq.symm
    rw [him]; ring
  rw [hre]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, quadForm_def, Matrix.of_apply]
  rw [hskew]; ring

/-- Universal sub-gamma scale constant for complex hollow SROP quadratic forms. -/
def sropSubGammaScaleConst : ℝ≥0 := 3072

lemma sropSubGammaScaleConst_def : sropSubGammaScaleConst = 3072 := by rfl

/-- Complex hollow Hanson–Wright inequality for SROP quadratic forms: if $\boldsymbol{\alpha}$
satisfies `IsSROPSketchDist` with coordinate $\psi_2$ norms bounded by $\kappa \ge 0$, then for
any hollow Hermitian matrix $I$, $\mathcal{A}_m(I)$ has a two-sided sub-gamma MGF with scale
$S = 3072 \kappa^2 \|I\|_F$ and variance proxy $S^2$. -/
theorem hasTwoSidedSubGammaMGF_sropOp_of_isHollow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M : ℕ} {α : Fin M → Fin Q → Ω → ℂ}
    {μ₂ μ₄ κ : ℝ} (h : IsSROPSketchDist P α μ₂ μ₄) (hκ : 0 ≤ κ) (m : Fin M)
    (hpsi2 : ∀ q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hHol : IsHollow I) :
    HasTwoSidedSubGammaMGF (fun ω ↦ sropOp (fun m' q ↦ α m' q ω) I m)
      ((sropSubGammaScaleConst * Real.toNNReal (κ ^ 2 * frobNorm I)) ^ 2)
      (sropSubGammaScaleConst * Real.toNNReal (κ ^ 2 * frobNorm I)) P := by
  let K_sg : ℝ≥0 := ⟨32 * κ ^ 2, by positivity⟩
  have hK_coe : (K_sg : ℝ) = 32 * κ ^ 2 := rfl
  have hsg_re_im (q : Fin Q) :
      HasSubgaussianMGF (fun ω ↦ (α m q ω).re) K_sg P ∧
        HasSubgaussianMGF (fun ω ↦ (α m q ω).im) K_sg P :=
    hasSubgaussianMGF_re_im_of_psi2ENorm_le hκ (h.integrable m q) (h.mean_zero m q) (hpsi2 q)
  have hind_row : iIndepFun (fun q : Fin Q ↦ α m q) P := iIndepFun_row h m
  let X : Fin Q → Ω → ℝ := fun q ω ↦ (α m q ω).re
  let Y : Fin Q → Ω → ℝ := fun q ω ↦ (α m q ω).im
  have hindX : iIndepFun X P := hind_row.comp (fun _ ↦ Complex.re) fun _ ↦ Complex.measurable_re
  have hindY : iIndepFun Y P := hind_row.comp (fun _ ↦ Complex.im) fun _ ↦ Complex.measurable_im
  let A : Matrix (Fin Q) (Fin Q) ℝ := Matrix.of fun j k ↦ (I j k).re
  let B : Matrix (Fin Q) (Fin Q) ℝ := Matrix.of fun j k ↦ (I j k).im
  have hA_off : A.offDiagPart = A := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [Matrix.offDiagPart_apply_diag, A, hHol j]
    · exact Matrix.offDiagPart_apply_of_ne A hjk
  have hA_sum_le : ∑ j : Fin Q, ∑ k : Fin Q, A j k ^ 2 ≤ frobNorm I ^ 2 := by
    rw [sq_frobNorm]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    simp only [A, Matrix.of_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (I j k).im]
  have hA_op_le : ‖A‖ ≤ frobNorm I := by
    exact (l2_opNorm_le_sqrt_sum_sq A).trans
      ((Real.sqrt_le_sqrt hA_sum_le).trans_eq (Real.sqrt_sq (frobNorm_nonneg I)))
  let s₀ : ℝ≥0 := 1024 * Real.toNNReal (κ ^ 2 * frobNorm I)
  have hs₀_coe : (s₀ : ℝ) = 1024 * κ ^ 2 * frobNorm I := by
    change ((1024 : ℝ≥0) : ℝ) * (Real.toNNReal (κ ^ 2 * frobNorm I) : ℝ) = _
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg κ) (frobNorm_nonneg I))]
    push_cast; ring
  have hvA_le : 16 * K_sg ^ 2 * Real.toNNReal (∑ j : Fin Q, ∑ k : Fin Q, A.offDiagPart j k ^ 2) ≤
      s₀ ^ 2 := by
    rw [hA_off, ← NNReal.coe_le_coe]
    push_cast
    rw [hK_coe, hs₀_coe]
    nlinarith [hA_sum_le, pow_nonneg hκ 4,
      Real.coe_toNNReal (∑ j : Fin Q, ∑ k : Fin Q, A j k ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcA_le : 4 * K_sg * ‖A‖₊ ≤ s₀ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hK_coe, hs₀_coe]
    nlinarith [hA_op_le, sq_nonneg κ, frobNorm_nonneg I]
  have hAX : HasTwoSidedSubGammaMGF (quadForm A X) (s₀ ^ 2) s₀ P := by
    have hraw := hindX.hasTwoSidedSubGammaMGF_quadForm_offDiagPart (fun q ↦ (hsg_re_im q).1) A
    rw [hA_off] at hraw
    exact hraw.mono (by rwa [hA_off] at hvA_le) hcA_le
  have hAY : HasTwoSidedSubGammaMGF (quadForm A Y) (s₀ ^ 2) s₀ P := by
    have hraw := hindY.hasTwoSidedSubGammaMGF_quadForm_offDiagPart (fun q ↦ (hsg_re_im q).2) A
    rw [hA_off] at hraw
    exact hraw.mono (by rwa [hA_off] at hvA_le) hcA_le
  let Z_sel (Λ : Finset (Fin Q)) : Fin Q → Ω → ℝ :=
    fun q ω ↦ if q ∈ Λ then X q ω else Y q ω
  let B_sel (Λ : Finset (Fin Q)) : Matrix (Fin Q) (Fin Q) ℝ :=
    Matrix.of fun j k ↦ if j ∈ Λ ∧ k ∉ Λ then -8 * B j k else 0
  have hB_each (Λ : Finset (Fin Q)) :
      HasTwoSidedSubGammaMGF (quadForm (B_sel Λ) (Z_sel Λ)) (s₀ ^ 2) s₀ P := by
    have hindZ : iIndepFun (Z_sel Λ) P :=
      hind_row.comp (fun q z ↦ if q ∈ Λ then z.re else z.im) fun q ↦ by
        by_cases hq : q ∈ Λ <;> simp [hq, Complex.measurable_re, Complex.measurable_im]
    have hsgZ (q : Fin Q) : HasSubgaussianMGF (Z_sel Λ q) K_sg P := by
      dsimp [Z_sel]; split_ifs
      · exact (hsg_re_im q).1
      · exact (hsg_re_im q).2
    have hB_off : (B_sel Λ).offDiagPart = B_sel Λ := by
      ext j k; by_cases hjk : j = k
      · subst hjk; simp [Matrix.offDiagPart_apply_diag, B_sel]
      · exact Matrix.offDiagPart_apply_of_ne (B_sel Λ) hjk
    have hB_sum_le : ∑ j : Fin Q, ∑ k : Fin Q, B_sel Λ j k ^ 2 ≤ 64 * frobNorm I ^ 2 := by
      rw [sq_frobNorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [B_sel, B, Matrix.of_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      split_ifs <;> nlinarith [sq_nonneg (I j k).re, sq_nonneg (I j k).im]
    have hB_op_le : ‖B_sel Λ‖ ≤ 8 * frobNorm I := by
      calc ‖B_sel Λ‖
          ≤ Real.sqrt (∑ j : Fin Q, ∑ k : Fin Q, B_sel Λ j k ^ 2) :=
            l2_opNorm_le_sqrt_sum_sq (B_sel Λ)
        _ ≤ Real.sqrt ((8 * frobNorm I) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [hB_sum_le])
        _ = 8 * frobNorm I := Real.sqrt_sq (mul_nonneg (by norm_num) (frobNorm_nonneg I))
    have hraw := hindZ.hasTwoSidedSubGammaMGF_quadForm_offDiagPart hsgZ (B_sel Λ)
    rw [hB_off] at hraw
    refine hraw.mono ?_ ?_
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hK_coe, hs₀_coe]
      nlinarith [hB_sum_le, pow_nonneg hκ 4,
        Real.coe_toNNReal (∑ j : Fin Q, ∑ k : Fin Q, B_sel Λ j k ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hK_coe, hs₀_coe]
      nlinarith [hB_op_le, sq_nonneg κ]
  have hB_avg := hasTwoSidedSubGammaMGF_avg
    (s := (Finset.univ : Finset (Finset (Fin Q)))) Finset.univ_nonempty
    (fun Λ _ ↦ hB_each Λ)
  have hcross_eq (ω : Ω) :
      ((Finset.univ : Finset (Finset (Fin Q))).card : ℝ)⁻¹ *
          ∑ Λ : Finset (Fin Q), quadForm (B_sel Λ) (Z_sel Λ) ω =
        -2 * ∑ j : Fin Q, ∑ k : Fin Q, B j k * X j ω * Y k ω := by
    have hc : (0 : ℝ) < (Fintype.card (Finset (Fin Q)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [Finset.card_univ]
    rw [inv_mul_eq_iff_eq_mul₀ hc.ne', ← mul_assoc]
    have hswap : (∑ Λ : Finset (Fin Q), quadForm (B_sel Λ) (Z_sel Λ) ω) =
        ∑ j : Fin Q, ∑ k : Fin Q,
          ∑ Λ : Finset (Fin Q), B_sel Λ j k * Z_sel Λ j ω * Z_sel Λ k ω := by
      simp_rw [quadForm_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [B_sel, B, hHol j]
    · have hterm_Λ (Λ : Finset (Fin Q)) :
          B_sel Λ j k * Z_sel Λ j ω * Z_sel Λ k ω =
            (-8 * B j k * X j ω * Y k ω) * (if j ∈ Λ ∧ k ∉ Λ then (1 : ℝ) else 0) := by
        dsimp [B_sel, Z_sel]
        by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;> simp [hj, hk]
      simp_rw [hterm_Λ, ← Finset.mul_sum]
      rw [← four_mul_sum_selector_eq_card hjk]
      ring
  have hB_cross : HasTwoSidedSubGammaMGF
      (fun ω ↦ -2 * ∑ j : Fin Q, ∑ k : Fin Q, B j k * X j ω * Y k ω) (s₀ ^ 2) s₀ P :=
    hB_avg.congr (.of_forall hcross_eq)
  have hsum3 := hasTwoSidedSubGammaMGF_add3 hAX hAY hB_cross
  have hpt (ω : Ω) : quadForm A X ω + quadForm A Y ω +
      (-2 * ∑ j : Fin Q, ∑ k : Fin Q, B j k * X j ω * Y k ω) =
      sropOp (fun m' q ↦ α m' q ω) I m := by
    rw [sropOp_eq_quadForm_re_im_decomp hH (fun m' q ↦ α m' q ω) m]
    simp only [quadForm_def, A, B, X, Y, Matrix.of_apply]
  have hparam_c : 3 * s₀ = sropSubGammaScaleConst * Real.toNNReal (κ ^ 2 * frobNorm I) := by
    ext; simp [s₀, sropSubGammaScaleConst]; ring
  have hparam_v : 9 * s₀ ^ 2 =
      (sropSubGammaScaleConst * Real.toNNReal (κ ^ 2 * frobNorm I)) ^ 2 := by
    rw [← hparam_c]; ring
  rw [← hparam_v, ← hparam_c]
  exact hsum3.congr (.of_forall hpt)

end ComplexHollowHansonWright

end Papers.arxiv_2306_12698
