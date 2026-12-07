module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v2), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.ComplexGaussianQuadratic
public import Papers.arxiv_2304_02398.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Bernstein-Type Inequality and Shared Statistical CSI Quadratic-Linear Builder

Formalization of Section 4 Lemma 2 (`\label{LemmaBTI}`, equations `(20)`–`(22)`), the isotropic
circularly symmetric complex Gaussian CSI error law, and the shared
quadratic-linear and second-order-cone (SOC) builders for statistical CSI beamforming from Bin Lyu,
Chao Zhou, Shimin Gong, Dinh Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for
Active RIS Enabled Symbiotic Radio Multicast Communications*, `arXiv:2304.02398v2`
(`FINAL_VERSION.tex`), formalized under standard Lean axioms.

## Main declarations

- **Bernstein-type inequality**: `btiOutageProb`, `btiSqrtCondition`, `btiSocLmiCondition`,
  `btiSqrtCondition_iff_btiSocLmiCondition`, `lemma2_bti_sound`, `lemma2_bti_sqrt_sound`,
  `lemma2_converse_counterexample`.
- **Isotropic CSI error decomposition and shared BTI builder**: `isoErrG`, `isoErrH`,
  `hasStatisticalCsiLaw_isoErr`, `statBMat`, `statBVecCorr`, `statBScal`, `statSocVec`,
  `statBMat_isHermitian`, `statBMat_trace_re`, `quadratic_inequaw_eq_statBtiForm`,
  `frobenius_normSq_statBMat_add_two_normSq_statBVecCorr`, `norm_statSocVec_eq_sqrt`,
  `statBti_implies_outage`, `statBti_socVec_implies_outage`.

## Source correspondence

- Section 4, Lemma 2 (`\label{LemmaBTI}`, `FINAL_VERSION.tex` lines 540–565): `(20)`–`(22)`.
- Section 4.1 (`\label{ActiveBeamStat}`, `FINAL_VERSION.tex` lines 577–618): isotropic CSCG
  scaling and block-quadratic/SOC structure.

## Formalization Notes

- **Lemma 2 (`\label{LemmaBTI}`, `FINAL_VERSION.tex` lines 542–562)**: The displayed arrows `⇒`
  point from the probabilistic outage bound `(20)` to the deterministic square-root `(21)` and
  conic SOC/LMI `(22)` conditions, reversing the safe sufficiency direction
  (`btiSocLmiCondition ↔ btiSqrtCondition → btiOutageProb` for $0 < \rho \le 1$). The theorem
  `lemma2_converse_counterexample` shows that `btiOutageProb` at $\rho = 1/2$ does not imply
  `btiSqrtCondition` or `btiSocLmiCondition`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2304_02398

/-! ### 1. Bernstein-Type Inequality -/

/-- Outage probability lower bound
$\mathbb{P}[\mathrm{Re}(\bm{x}^H \bm{B} \bm{x} + 2\bm{b}^H \bm{x} + b_0) \ge 0] \ge 1 - \rho$. -/
def btiOutageProb {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (B : Matrix ι ι ℂ) (b : ι → ℂ) (b₀ ρ : ℝ) (x : Ω → ι → ℂ) : Prop :=
  1 - ρ ≤ P.real {ω | 0 ≤ (star (x ω) ⬝ᵥ B *ᵥ x ω).re + 2 * (star b ⬝ᵥ x ω).re + b₀}

/-- Definitional characterization of `btiOutageProb`. -/
theorem btiOutageProb_def {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (B : Matrix ι ι ℂ) (b : ι → ℂ) (b₀ ρ : ℝ) (x : Ω → ι → ℂ) : btiOutageProb P B b b₀ ρ x ↔
      1 - ρ ≤ P.real {ω | 0 ≤ (star (x ω) ⬝ᵥ B *ᵥ x ω).re + 2 * (star b ⬝ᵥ x ω).re + b₀} :=
  Iff.rfl

/-- Square-root Bernstein-type inequality condition for Hermitian `B`, linear `b`, `b₀`, `ρ`. -/
def btiSqrtCondition {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (b : ι → ℂ) (b₀ ρ : ℝ) : Prop :=
  0 ≤ B.trace.re - √(2 * Real.log (1 / ρ)) *
      √(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2) +
    Real.log ρ * hB.neg.maxEigenvaluePosPart + b₀

/-- Definitional characterization of `btiSqrtCondition`. -/
theorem btiSqrtCondition_def {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (b : ι → ℂ) (b₀ ρ : ℝ) : btiSqrtCondition hB b b₀ ρ ↔
      0 ≤ B.trace.re - √(2 * Real.log (1 / ρ)) *
          √(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2) +
        Real.log ρ * hB.neg.maxEigenvaluePosPart + b₀ := Iff.rfl

/-- Conic second-order-cone and LMI feasibility formulation of the Bernstein-type inequality. -/
def btiSocLmiCondition {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (b : ι → ℂ) (b₀ ρ : ℝ) : Prop :=
  ∃ e f : ℝ, 0 ≤ B.trace.re - √(2 * Real.log (1 / ρ)) * e + Real.log ρ * f + b₀ ∧
    √(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2) ≤ e ∧
    (f • (1 : Matrix ι ι ℂ) + B).PosSemidef ∧ 0 ≤ f

/-- Definitional characterization of `btiSocLmiCondition`. -/
theorem btiSocLmiCondition_def {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (b : ι → ℂ) (b₀ ρ : ℝ) : btiSocLmiCondition B b b₀ ρ ↔
      ∃ e f : ℝ, 0 ≤ B.trace.re - √(2 * Real.log (1 / ρ)) * e + Real.log ρ * f + b₀ ∧
        √(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2) ≤ e ∧
        (f • (1 : Matrix ι ι ℂ) + B).PosSemidef ∧ 0 ≤ f := Iff.rfl

private lemma smul_one_sub_eq_conjStarAlgAut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f : ℝ) :
    f • (1 : Matrix ι ι ℂ) - C =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hC.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((f - hC.eigenvalues i : ℝ) : ℂ)) := by
  have h1 : f • (1 : Matrix ι ι ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hC.eigenvectorUnitary
        (Matrix.diagonal fun _ ↦ (f : ℂ)) := by
    have hdiag : (Matrix.diagonal fun _ : ι ↦ (f : ℂ)) = (f : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_smul, map_one, ← Complex.coe_smul]
  have h2 : C = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hC.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (hC.eigenvalues i : ℂ)) := by
    simpa [Function.comp_def] using hC.spectral_theorem
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  rw [← map_sub]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma maxEigenvaluePosPart_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.IsHermitian) {f : ℝ} :
    hC.maxEigenvaluePosPart ≤ f ↔ 0 ≤ f ∧ (f • (1 : Matrix ι ι ℂ) - C).PosSemidef := by
  have hsup : hC.maxEigenvaluePosPart ≤ f ↔ 0 ≤ f ∧ ∀ i, hC.eigenvalues i ≤ f := by
    refine ⟨fun h ↦ ⟨hC.maxEigenvaluePosPart_nonneg.trans h,
      fun i ↦ (hC.eigenvalues_le_maxEigenvaluePosPart i).trans h⟩, ?_⟩
    rintro ⟨hf, hi⟩
    rw [Matrix.IsHermitian.maxEigenvaluePosPart_def]
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | insert j s hj ih =>
      rw [Finset.fold_insert hj]
      exact max_le (max_le (hi j) hf) ih
  rw [hsup, smul_one_sub_eq_conjStarAlgAut hC f, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hC.eigenvectorUnitary)),
    Matrix.posSemidef_diagonal_iff]
  simp [sub_nonneg]

private lemma maxEigenvaluePosPart_neg_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {f : ℝ} :
    hB.neg.maxEigenvaluePosPart ≤ f ↔ 0 ≤ f ∧ (f • (1 : Matrix ι ι ℂ) + B).PosSemidef := by
  simpa only [sub_neg_eq_add] using maxEigenvaluePosPart_le_iff hB.neg (f := f)

/-- Equivalence between `btiSqrtCondition` and `btiSocLmiCondition` for `0 < ρ ≤ 1`. -/
theorem btiSqrtCondition_iff_btiSocLmiCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (b : ι → ℂ) (b₀ : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : btiSqrtCondition hB b b₀ ρ ↔ btiSocLmiCondition B b b₀ ρ := by
  rw [btiSqrtCondition_def, btiSocLmiCondition_def]
  constructor
  · intro hbti
    obtain ⟨hf0, hf_psd⟩ := (maxEigenvaluePosPart_neg_le_iff hB).mp le_rfl
    exact ⟨√(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2),
      hB.neg.maxEigenvaluePosPart, hbti, le_rfl, hf_psd, hf0⟩
  · rintro ⟨e, f, hineq, he, hf_psd, hf0⟩
    have hf_ge : hB.neg.maxEigenvaluePosPart ≤ f :=
      (maxEigenvaluePosPart_neg_le_iff hB).mpr ⟨hf0, hf_psd⟩
    have h1 : Real.log ρ * f ≤ Real.log ρ * hB.neg.maxEigenvaluePosPart :=
      mul_le_mul_of_nonpos_left hf_ge (Real.log_nonpos hρ0.le hρ1)
    have h2 : √(2 * Real.log (1 / ρ)) *
        √(∑ i, ∑ j, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2) ≤
        √(2 * Real.log (1 / ρ)) * e :=
      mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    linarith

private lemma btiSqrtCondition_implies_outage {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → ι → ℂ}
    (hx : HasLaw x (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (b : ι → ℂ) (b₀ : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hsqrt : btiSqrtCondition hB b b₀ ρ) :
    btiOutageProb P B b b₀ ρ x := by
  rw [btiOutageProb_def]; rw [btiSqrtCondition_def] at hsqrt
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  let g : (ι → ℂ) → ℝ := fun z ↦ (star z ⬝ᵥ B *ᵥ z).re + 2 * (star b ⬝ᵥ z).re + b₀
  have hg_cont : Continuous g := by fun_prop
  have hset_ge : MeasurableSet {z : ι → ℂ | 0 ≤ g z} :=
    measurableSet_le measurable_const hg_cont.measurable
  have hset_lt : MeasurableSet {z : ι → ℂ | g z < 0} :=
    measurableSet_lt hg_cont.measurable measurable_const
  rw [show P.real {ω | 0 ≤ (star (x ω) ⬝ᵥ B *ᵥ x ω).re + 2 * (star b ⬝ᵥ x ω).re + b₀} =
      P.real {ω | 0 ≤ g (x ω)} from rfl, hx.measureReal_eq hset_ge,
    show {z : ι → ℂ | 0 ≤ g z} = {z : ι → ℂ | g z < 0}ᶜ by ext z; simp [not_lt],
    measureReal_compl hset_lt, probReal_univ]
  have hϱ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
  have htail := (HasLaw.mk aemeasurable_id (Measure.map_id (μ := μ)))
    |>.measureReal_quadForm_add_two_re_dotProduct_gt_le hB.neg (-b) hϱ
  have hexp : Real.exp (-Real.log (1 / ρ)) = ρ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hρ0]
  have hnorm : (∑ i : ι, ∑ j : ι, ‖(-B) i j‖ ^ 2) + 2 * ∑ i : ι, ‖(-b) i‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 + 2 * ‖WithLp.toLp 2 b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hlog : Real.log (1 / ρ) * hB.neg.maxEigenvaluePosPart =
      -(Real.log ρ * hB.neg.maxEigenvaluePosPart) := by
    rw [one_div, Real.log_inv]; ring
  have hsub : {z : ι → ℂ | g z < 0} ⊆
      {z : ι → ℂ | (-B).trace.re +
          √(2 * Real.log (1 / ρ)) *
            √((∑ i : ι, ∑ j : ι, ‖(-B) i j‖ ^ 2) + 2 * ∑ i : ι, ‖(-b) i‖ ^ 2) +
          Real.log (1 / ρ) * hB.neg.maxEigenvaluePosPart <
        (star z ⬝ᵥ ((-B) *ᵥ z) + 2 * (star z ⬝ᵥ (-b))).re} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, g] at hz ⊢
    have htr : (-B).trace.re = -B.trace.re := by simp
    have hquad : (star z ⬝ᵥ ((-B) *ᵥ z) + 2 * (star z ⬝ᵥ (-b))).re =
        -((star z ⬝ᵥ B *ᵥ z).re + 2 * (star b ⬝ᵥ z).re) := by
      have hconj : star (star b ⬝ᵥ z) = star z ⬝ᵥ b := by simp [dotProduct, mul_comm]
      have hre : (star z ⬝ᵥ b).re = (star b ⬝ᵥ z).re := by
        rw [← hconj, Complex.star_def, Complex.conj_re]
      simp only [Matrix.neg_mulVec, dotProduct_neg, mul_neg, Complex.add_re, Complex.neg_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hre]
      ring
    rw [htr, hnorm, hlog, hquad]
    linarith
  have hle : μ.real {z : ι → ℂ | g z < 0} ≤ ρ :=
    (measureReal_mono hsub).trans (by simpa only [id_eq, hexp] using htail)
  linarith

/-- Soundness of the conic BTI relaxation: `btiSocLmiCondition` implies `btiOutageProb`. -/
theorem lemma2_bti_sound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → ι → ℂ}
    (hx : HasLaw x (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (b : ι → ℂ) (b₀ : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hsoc : btiSocLmiCondition B b b₀ ρ) :
    btiOutageProb P B b b₀ ρ x :=
  btiSqrtCondition_implies_outage hx hB b b₀ hρ0 hρ1
    ((btiSqrtCondition_iff_btiSocLmiCondition hB b b₀ hρ0 hρ1).mpr hsoc)

/-- Square-root BTI soundness corollary: `btiSqrtCondition` implies `btiOutageProb`. -/
theorem lemma2_bti_sqrt_sound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → ι → ℂ}
    (hx : HasLaw x (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (b : ι → ℂ) (b₀ : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hsqrt : btiSqrtCondition hB b b₀ ρ) :
    btiOutageProb P B b b₀ ρ x :=
  btiSqrtCondition_implies_outage hx hB b b₀ hρ0 hρ1 hsqrt

/-- Converse counterexample for the Bernstein-type inequality: at `ρ = 1 / 2`, `btiOutageProb`
can hold for a standard proper complex Gaussian vector while both `btiSqrtCondition` and
`btiSocLmiCondition` fail. -/
theorem lemma2_converse_counterexample :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℂ) (hB : B.IsHermitian) (b : Fin 1 → ℂ) (b₀ : ℝ),
      btiOutageProb (TauCeti.Probability.properComplexGaussianMeasure 0 1) B b b₀ (1 / 2) id ∧
        ¬ btiSqrtCondition hB b b₀ (1 / 2) ∧ ¬ btiSocLmiCondition B b b₀ (1 / 2) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let B : Matrix (Fin 1) (Fin 1) ℂ := -1
  have hB : B.IsHermitian := Matrix.isHermitian_one.neg
  have hB_tr : B.trace.re = -1 := by simp [B]
  have hB_frob : ∑ i : Fin 1, ∑ j : Fin 1, ‖B i j‖ ^ 2 = 1 := by simp [B]
  have hB_neg_max : hB.neg.maxEigenvaluePosPart = 1 := by
    apply le_antisymm
    · exact (maxEigenvaluePosPart_neg_le_iff hB).mpr
        ⟨zero_le_one, by simp [B, Matrix.PosSemidef.zero]⟩
    · have hpsd := ((maxEigenvaluePosPart_neg_le_iff hB).mp le_rfl).2
      have hd := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
      simp only [B, RCLike.re_eq_complex_re, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.neg_apply, Complex.real_smul, mul_one, Complex.add_re,
        Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hd
      linarith
  have hquad_neg : ∀ z : Fin 1 → ℂ, (star z ⬝ᵥ B *ᵥ z).re = -‖z 0‖ ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [B, dotProduct, Matrix.neg_mulVec]
  have hp1 : btiOutageProb μ B 0 2 (1 / 2) id := by
    rw [btiOutageProb_def]
    have hint : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) μ := by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
    have hev_int : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ = 1 := by
      simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] using
        TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin 1 → ℂ) (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)) 0
    have hmarkov : (2 : ℝ) * μ.real {z : Fin 1 → ℂ | 2 ≤ ‖z 0‖ ^ 2} ≤ 1 := by
      rw [← hev_int]
      exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint 2
    have hsub2 : {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} ⊆ {z : Fin 1 → ℂ | 2 ≤ ‖z 0‖ ^ 2} :=
      fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).le
    have hlt_le : μ.real {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} ≤ 1 / 2 :=
      (measureReal_mono hsub2 (measure_ne_top μ _)).trans (by linarith)
    have hset_eq : {z : Fin 1 → ℂ |
        0 ≤ (star z ⬝ᵥ B *ᵥ z).re + 2 * (star (0 : Fin 1 → ℂ) ⬝ᵥ z).re + 2} =
        {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2}ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hquad_neg, star_zero, zero_dotProduct,
        Complex.zero_re, mul_zero, add_zero, not_lt]
      constructor <;> intro h <;> linarith
    have hmeas_lt : MeasurableSet {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} :=
      measurableSet_lt measurable_const
        ((continuous_norm.comp (continuous_apply 0)).pow 2).measurable
    simp only [id_eq, hset_eq, measureReal_compl hmeas_lt, probReal_univ]
    linarith
  have hfail1 : ¬ btiSqrtCondition hB 0 2 (1 / 2) := by
    rw [btiSqrtCondition_def, hB_tr, hB_frob, WithLp.toLp_zero, norm_zero, hB_neg_max,
      one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hsqrt_gt : 1 < √(2 * Real.log 2) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    rw [show √(1 + 2 * (0 : ℝ) ^ 2) = 1 by norm_num]
    linarith
  exact ⟨B, hB, 0, 2, hp1, hfail1, fun hsoc ↦
    hfail1 ((btiSqrtCondition_iff_btiSocLmiCondition hB 0 2 (by norm_num) (by norm_num)).mpr hsoc)⟩

/-! ### 2. Joint Standard CSCG Error Decomposition -/

/-- Scaled isotropic RIS-to-Eve CSI error $\Delta \bm{g}_{e,q} = \epsilon_{g,q} \bm{i}_{g,q}$. -/
def isoErrG {M N Q : ℕ} {Ω : Type*} (εg : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) : Fin M → ℂ :=
  (εg q : ℂ) • (iVec q ω ∘ Sum.inl)

/-- Definitional formula for `isoErrG`. -/
theorem isoErrG_def {M N Q : ℕ} {Ω : Type*} (εg : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) :
    isoErrG εg iVec q ω = (εg q : ℂ) • (iVec q ω ∘ Sum.inl) := rfl

/-- Entrywise formula for `isoErrG`. -/
@[simp, grind =] theorem isoErrG_apply {M N Q : ℕ} {Ω : Type*} (εg : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) (m : Fin M) :
    isoErrG εg iVec q ω m = (εg q : ℂ) * iVec q ω (Sum.inl m) := rfl

/-- Scaled isotropic PT-to-Eve CSI error $\Delta \bm{h}_{e,q} = \epsilon_{h,q} \bm{i}_{h,q}$. -/
def isoErrH {M N Q : ℕ} {Ω : Type*} (εh : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) : Fin N → ℂ :=
  (εh q : ℂ) • (iVec q ω ∘ Sum.inr)

/-- Definitional formula for `isoErrH`. -/
theorem isoErrH_def {M N Q : ℕ} {Ω : Type*} (εh : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) :
    isoErrH εh iVec q ω = (εh q : ℂ) • (iVec q ω ∘ Sum.inr) := rfl

/-- Entrywise formula for `isoErrH`. -/
@[simp, grind =] theorem isoErrH_apply {M N Q : ℕ} {Ω : Type*} (εh : Fin Q → ℝ)
    (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ)) (q : Fin Q) (ω : Ω) (n : Fin N) :
    isoErrH εh iVec q ω n = (εh q : ℂ) * iVec q ω (Sum.inr n) := rfl

private lemma scalar_smul_one_mul_conjTranspose {d : ℕ} (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * 1 *
      ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = ((c ^ 2 : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq,
    Complex.ofReal_pow]

/-- Block-scaled CSI errors `(isoErrH εh iVec, isoErrG εg iVec)` satisfy `HasStatisticalCsiLaw`
with isotropic covariances $\epsilon_{h,q}^2 \bm{I}_N$ and $\epsilon_{g,q}^2 \bm{I}_M$. -/
theorem hasStatisticalCsiLaw_isoErr {N M Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (εh εg : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (hi : ∀ q : Fin Q, HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    HasStatisticalCsiLaw P (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
      (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) (isoErrH εh iVec) (isoErrG εg iVec) := by
  rw [hasStatisticalCsiLaw_def]; intro q
  have h1 : (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hsubR : (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ).submatrix Sum.inr Sum.inr = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hsubL : (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hcompR : HasLaw (fun ω ↦ iVec q ω ∘ Sum.inr)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P := by
    have h := (hi q).comp_properComplexGaussianMeasure h1 Sum.inr
    rwa [show ((0 : Fin M ⊕ Fin N → ℂ) ∘ Sum.inr) = 0 from rfl, hsubR] at h
  have hcompL : HasLaw (fun ω ↦ iVec q ω ∘ Sum.inl)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P := by
    have h := (hi q).comp_properComplexGaussianMeasure h1 Sum.inl
    rwa [show ((0 : Fin M ⊕ Fin N → ℂ) ∘ Sum.inl) = 0 from rfl, hsubL] at h
  have hlawR : HasLaw (isoErrH εh iVec q)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((εh q ^ 2 : ℝ) : ℂ) • 1)) P := by
    have haff := hcompR.affine_properComplexGaussianMeasure Matrix.PosSemidef.one
      ((εh q : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0
    have hfun : (fun ω ↦ ((εh q : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
        (iVec q ω ∘ Sum.inr) + 0) = isoErrH εh iVec q := by
      ext ω n; simp [isoErrH_apply, Matrix.smul_mulVec]
    rwa [hfun, Matrix.mulVec_zero, add_zero, scalar_smul_one_mul_conjTranspose] at haff
  have hlawL : HasLaw (isoErrG εg iVec q)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((εg q ^ 2 : ℝ) : ℂ) • 1)) P := by
    have haff := hcompL.affine_properComplexGaussianMeasure Matrix.PosSemidef.one
      ((εg q : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0
    have hfun : (fun ω ↦ ((εg q : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ
        (iVec q ω ∘ Sum.inl) + 0) = isoErrG εg iVec q := by
      ext ω m; simp [isoErrG_apply, Matrix.smul_mulVec]
    rwa [hfun, Matrix.mulVec_zero, add_zero, scalar_smul_one_mul_conjTranspose] at haff
  exact ⟨Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg _)),
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg _)), hlawR, hlawL⟩

/-! ### 3. Shared Statistical BTI Quadratic-Linear Builder -/

/-- Shared block-diagonal Hermitian quadratic matrix
$\mathrm{diag}(-\epsilon_g^2 \bm{J},\; -\epsilon_h^2 \bm{W})$ on `Fin M ⊕ Fin N`. -/
def statBMat {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (εg εh : ℝ) : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (-((εg ^ 2 : ℝ) : ℂ) • J) 0 0 (-((εh ^ 2 : ℝ) : ℂ) • W)

/-- Definitional formula for `statBMat`. -/
theorem statBMat_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (εg εh : ℝ) : statBMat J W εg εh =
      Matrix.fromBlocks (-((εg ^ 2 : ℝ) : ℂ) • J) 0 0 (-((εh ^ 2 : ℝ) : ℂ) • W) := rfl

/-- Top-left block entry of `statBMat`. -/
@[simp, grind =] theorem statBMat_apply_inl_inl {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (εg εh : ℝ) (i j : Fin M) :
    statBMat J W εg εh (Sum.inl i) (Sum.inl j) = -((εg ^ 2 : ℝ) : ℂ) * J i j := rfl

/-- Top-right block entry of `statBMat`. -/
@[simp, grind =] theorem statBMat_apply_inl_inr {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (εg εh : ℝ) (i : Fin M) (j : Fin N) :
    statBMat J W εg εh (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Bottom-left block entry of `statBMat`. -/
@[simp, grind =] theorem statBMat_apply_inr_inl {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (εg εh : ℝ) (i : Fin N) (j : Fin M) :
    statBMat J W εg εh (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Bottom-right block entry of `statBMat`. -/
@[simp, grind =] theorem statBMat_apply_inr_inr {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (εg εh : ℝ) (i j : Fin N) :
    statBMat J W εg εh (Sum.inr i) (Sum.inr j) = -((εh ^ 2 : ℝ) : ℂ) * W i j := rfl

/-- `statBMat J W εg εh` is Hermitian whenever `J` and `W` are Hermitian. -/
theorem statBMat_isHermitian {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian) (εg εh : ℝ) :
    (statBMat J W εg εh).IsHermitian := by
  ext i j; rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.conjTranspose_apply, statBMat_apply_inl_inl, star_neg, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hji : star (J j i) = J i j := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hJ.eq i) j
    rw [Complex.star_def] at hji; rw [hji]; ring
  · simp
  · simp
  · simp only [Matrix.conjTranspose_apply, statBMat_apply_inr_inr, star_neg, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hji : star (W j i) = W i j := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hW.eq i) j
    rw [Complex.star_def] at hji; rw [hji]; ring

/-- Real trace of `statBMat J W εg εh`. -/
theorem statBMat_trace_re {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (εg εh : ℝ) :
    (statBMat J W εg εh).trace.re = -(εg ^ 2) * J.trace.re - εh ^ 2 * W.trace.re := by
  rw [Matrix.trace, Fintype.sum_sum_type, Complex.add_re]
  simp only [Matrix.diag_apply, statBMat_apply_inl_inl, statBMat_apply_inr_inr, ← Finset.mul_sum,
    Matrix.trace]
  rw [neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]; ring

/-- Corrected BTI linear vector $\bm{b} = [-\epsilon_g \bm{J} \hat{\bm{g}};\;
-\epsilon_h \bm{W} \hat{\bm{h}}]$ on `Fin M ⊕ Fin N`. -/
def statBVecCorr {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) : Fin M ⊕ Fin N → ℂ :=
  Sum.elim (-((εg : ℂ) • (J *ᵥ gHat))) (-((εh : ℂ) • (W *ᵥ hHat)))

/-- Definitional formula for `statBVecCorr`. -/
theorem statBVecCorr_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) : statBVecCorr J W gHat hHat εg εh =
      Sum.elim (-((εg : ℂ) • (J *ᵥ gHat))) (-((εh : ℂ) • (W *ᵥ hHat))) := rfl

/-- Left-block entry of `statBVecCorr`. -/
@[simp, grind =] theorem statBVecCorr_apply_inl {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ)
    (i : Fin M) : statBVecCorr J W gHat hHat εg εh (Sum.inl i) = -((εg : ℂ) * (J *ᵥ gHat) i) := rfl

/-- Right-block entry of `statBVecCorr`. -/
@[simp, grind =] theorem statBVecCorr_apply_inr {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ)
    (i : Fin N) : statBVecCorr J W gHat hHat εg εh (Sum.inr i) = -((εh : ℂ) * (W *ᵥ hHat) i) := rfl

/-- BTI scalar constant $b_0 = \sigma_e^2 \gamma_e - \mathrm{Re}(\hat{\bm{h}}^H \bm{W}
\hat{\bm{h}}) - \mathrm{Re}(\hat{\bm{g}}^H \bm{J} \hat{\bm{g}})$. -/
def statBScal {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq : ℝ) : ℝ :=
  γe * σeSq - (star hHat ⬝ᵥ (W *ᵥ hHat)).re - (star gHat ⬝ᵥ (J *ᵥ gHat)).re

/-- Definitional formula for `statBScal`. -/
theorem statBScal_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq : ℝ) : statBScal J W gHat hHat γe σeSq =
      γe * σeSq - (star hHat ⬝ᵥ (W *ᵥ hHat)).re - (star gHat ⬝ᵥ (J *ᵥ gHat)).re := rfl

/-- Stacked second-order-cone vector
$[\epsilon_g^2 \mathrm{vec}(\bm{J});\; \epsilon_h^2 \mathrm{vec}(\bm{W});\;
\sqrt{2}\epsilon_g \bm{J}\hat{\bm{g}};\; \sqrt{2}\epsilon_h \bm{W}\hat{\bm{h}}]$. -/
def statSocVec {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) :
    (Fin M × Fin M) ⊕ (Fin N × Fin N) ⊕ Fin M ⊕ Fin N → ℂ :=
  Sum.elim (fun p ↦ ((εg ^ 2 : ℝ) : ℂ) * J p.1 p.2)
    (Sum.elim (fun p ↦ ((εh ^ 2 : ℝ) : ℂ) * W p.1 p.2)
      (Sum.elim (fun i ↦ ((√2 * εg : ℝ) : ℂ) * (J *ᵥ gHat) i)
        (fun i ↦ ((√2 * εh : ℝ) : ℂ) * (W *ᵥ hHat) i)))

/-- Definitional formula for `statSocVec`. -/
theorem statSocVec_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) : statSocVec J W gHat hHat εg εh =
      Sum.elim (fun p ↦ ((εg ^ 2 : ℝ) : ℂ) * J p.1 p.2)
        (Sum.elim (fun p ↦ ((εh ^ 2 : ℝ) : ℂ) * W p.1 p.2)
          (Sum.elim (fun i ↦ ((√2 * εg : ℝ) : ℂ) * (J *ᵥ gHat) i)
            (fun i ↦ ((√2 * εh : ℝ) : ℂ) * (W *ᵥ hHat) i))) := rfl

private lemma re_dotProduct_hermitian_mulVec_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (u v : Fin n → ℂ) :
    (star (A *ᵥ u) ⬝ᵥ v).re = (star u ⬝ᵥ (A *ᵥ v)).re := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

private lemma re_dotProduct_hermitian_expand {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (u z : Fin n → ℂ) (ε : ℝ) :
    (star (u + (ε : ℂ) • z) ⬝ᵥ (A *ᵥ (u + (ε : ℂ) • z))).re =
      (star u ⬝ᵥ (A *ᵥ u)).re + 2 * ε * (star (A *ᵥ u) ⬝ᵥ z).re +
        ε ^ 2 * (star z ⬝ᵥ (A *ᵥ z)).re := by
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hsymm : (star z ⬝ᵥ (A *ᵥ u)).re = (star u ⬝ᵥ (A *ᵥ z)).re := by
    have hconj : star (star z ⬝ᵥ (A *ᵥ u)) = star (A *ᵥ u) ⬝ᵥ z := by
      simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
    rw [← Complex.conj_re (star z ⬝ᵥ (A *ᵥ u)), ← Complex.star_def, hconj,
      re_dotProduct_hermitian_mulVec_comm hA]
  rw [re_dotProduct_hermitian_mulVec_comm hA, hsymm]; ring

private lemma sum_re_neg_real_mul {n : ℕ} (c : ℝ) (f : Fin n → ℂ) :
    ∑ i : Fin n, (-((c : ℂ) * f i)).re = -(c * ∑ i : Fin n, (f i).re) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.neg_re, Complex.re_ofReal_mul]

/-- Exact quadratic-linear identity rewriting the perturbed Eve margin in canonical BTI form. -/
theorem quadratic_inequaw_eq_statBtiForm {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh γe σeSq : ℝ) (z : Fin M ⊕ Fin N → ℂ) :
    γe * σeSq -
        ((star (hHat + (εh : ℂ) • (z ∘ Sum.inr)) ⬝ᵥ
            (W *ᵥ (hHat + (εh : ℂ) • (z ∘ Sum.inr)))).re +
          (star (gHat + (εg : ℂ) • (z ∘ Sum.inl)) ⬝ᵥ
            (J *ᵥ (gHat + (εg : ℂ) • (z ∘ Sum.inl)))).re) =
      (star z ⬝ᵥ (statBMat J W εg εh *ᵥ z)).re +
        2 * (star (statBVecCorr J W gHat hHat εg εh) ⬝ᵥ z).re +
        statBScal J W gHat hHat γe σeSq := by
  have hmulL : ∀ i : Fin M, (statBMat J W εg εh *ᵥ z) (Sum.inl i) =
      -((εg ^ 2 : ℝ) : ℂ) * (J *ᵥ (z ∘ Sum.inl)) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hmulR : ∀ i : Fin N, (statBMat J W εg εh *ᵥ z) (Sum.inr i) =
      -((εh ^ 2 : ℝ) : ℂ) * (W *ᵥ (z ∘ Sum.inr)) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hquad : (star z ⬝ᵥ (statBMat J W εg εh *ᵥ z)).re =
      -(εg ^ 2 * (star (z ∘ Sum.inl) ⬝ᵥ (J *ᵥ (z ∘ Sum.inl))).re) -
        εh ^ 2 * (star (z ∘ Sum.inr) ⬝ᵥ (W *ᵥ (z ∘ Sum.inr))).re := by
    rw [dotProduct, Fintype.sum_sum_type, Complex.add_re]
    simp only [Pi.star_apply, hmulL, hmulR, Complex.re_sum, dotProduct]
    have hL : ∑ i : Fin M, (star (z (Sum.inl i)) * (-((εg ^ 2 : ℝ) : ℂ) *
        (J *ᵥ (z ∘ Sum.inl)) i)).re = -(εg ^ 2 * ∑ i : Fin M,
        (star ((z ∘ Sum.inl) i) * (J *ᵥ (z ∘ Sum.inl)) i).re) := by
      rw [← sum_re_neg_real_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [Function.comp_apply]; ring
    have hR : ∑ i : Fin N, (star (z (Sum.inr i)) * (-((εh ^ 2 : ℝ) : ℂ) *
        (W *ᵥ (z ∘ Sum.inr)) i)).re = -(εh ^ 2 * ∑ i : Fin N,
        (star ((z ∘ Sum.inr) i) * (W *ᵥ (z ∘ Sum.inr)) i).re) := by
      rw [← sum_re_neg_real_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [Function.comp_apply]; ring
    rw [hL, hR]; ring
  have hlin : (star (statBVecCorr J W gHat hHat εg εh) ⬝ᵥ z).re =
      -(εg * (star (J *ᵥ gHat) ⬝ᵥ (z ∘ Sum.inl)).re) -
        εh * (star (W *ᵥ hHat) ⬝ᵥ (z ∘ Sum.inr)).re := by
    rw [dotProduct, Fintype.sum_sum_type, Complex.add_re]
    simp only [Pi.star_apply, statBVecCorr_apply_inl, statBVecCorr_apply_inr, Complex.re_sum,
      dotProduct]
    have hL : ∑ i : Fin M, (star (-((εg : ℂ) * (J *ᵥ gHat) i)) * z (Sum.inl i)).re =
        -(εg * ∑ i : Fin M, (star ((J *ᵥ gHat) i) * (z ∘ Sum.inl) i).re) := by
      rw [← sum_re_neg_real_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
      congr 1; simp only [Function.comp_apply]; ring
    have hR : ∑ i : Fin N, (star (-((εh : ℂ) * (W *ᵥ hHat) i)) * z (Sum.inr i)).re =
        -(εh * ∑ i : Fin N, (star ((W *ᵥ hHat) i) * (z ∘ Sum.inr) i).re) := by
      rw [← sum_re_neg_real_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
      congr 1; simp only [Function.comp_apply]; ring
    rw [hL, hR]; ring
  rw [re_dotProduct_hermitian_expand hW hHat (z ∘ Sum.inr) εh,
    re_dotProduct_hermitian_expand hJ gHat (z ∘ Sum.inl) εg, hquad, hlin, statBScal_def]; ring

/-- Unified Frobenius and Euclidean norm-squared identity for `statBMat` and `statBVecCorr`. -/
theorem frobenius_normSq_statBMat_add_two_normSq_statBVecCorr {N M : ℕ}
    (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) :
    ∑ i, ∑ j, ‖statBMat J W εg εh i j‖ ^ 2 +
        2 * ‖WithLp.toLp 2 (statBVecCorr J W gHat hHat εg εh)‖ ^ 2 =
      εg ^ 4 * (∑ i, ∑ j, ‖J i j‖ ^ 2) + εh ^ 4 * (∑ i, ∑ j, ‖W i j‖ ^ 2) +
        2 * εg ^ 2 * l2NormSq (J *ᵥ gHat) + 2 * εh ^ 2 * l2NormSq (W *ᵥ hHat) := by
  have hfrob : ∑ i : Fin M ⊕ Fin N, ∑ j : Fin M ⊕ Fin N, ‖statBMat J W εg εh i j‖ ^ 2 =
      εg ^ 4 * (∑ i, ∑ j, ‖J i j‖ ^ 2) + εh ^ 4 * (∑ i, ∑ j, ‖W i j‖ ^ 2) := by
    simp only [Fintype.sum_sum_type, statBMat_apply_inl_inl, statBMat_apply_inl_inr,
      statBMat_apply_inr_inl, statBMat_apply_inr_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    rw [show (εg ^ 2) ^ 2 = εg ^ 4 by ring, show (εh ^ 2) ^ 2 = εh ^ 4 by ring]
  have hvec : ‖WithLp.toLp 2 (statBVecCorr J W gHat hHat εg εh)‖ ^ 2 =
      εg ^ 2 * l2NormSq (J *ᵥ gHat) + εh ^ 2 * l2NormSq (W *ᵥ hHat) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, l2NormSq_eq_sum, l2NormSq_eq_sum]
    simp only [statBVecCorr_apply_inl, statBVecCorr_apply_inr, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [hfrob, hvec]; ring

/-- Euclidean norm of `statSocVec` equals the square-root BTI SOC expression. -/
theorem norm_statSocVec_eq_sqrt {N M : ℕ}
    (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh : ℝ) :
    ‖WithLp.toLp 2 (statSocVec J W gHat hHat εg εh)‖ =
      √(∑ i, ∑ j, ‖statBMat J W εg εh i j‖ ^ 2 +
        2 * ‖WithLp.toLp 2 (statBVecCorr J W gHat hHat εg εh)‖ ^ 2) := by
  have hsq : ‖WithLp.toLp 2 (statSocVec J W gHat hHat εg εh)‖ ^ 2 =
      ∑ i, ∑ j, ‖statBMat J W εg εh i j‖ ^ 2 +
        2 * ‖WithLp.toLp 2 (statBVecCorr J W gHat hHat εg εh)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, statSocVec_def, Sum.elim_inl,
      Sum.elim_inr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt zero_le_two, ← Finset.mul_sum, l2NormSq_eq_sum]
    rw [show (εg ^ 2) ^ 2 = εg ^ 4 by ring, show (εh ^ 2) ^ 2 = εh ^ 4 by ring]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Generic BTI safety theorem for statistical CSI quadratic-linear inequalities. -/
theorem statBti_implies_outage {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {iVec : Ω → (Fin M ⊕ Fin N → ℂ)}
    (hi : HasLaw iVec (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {J : Matrix (Fin M) (Fin M) ℂ} (hJ : J.IsHermitian)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh γe σeSq ρ e f : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc1 : 0 ≤ (statBMat J W εg εh).trace.re - √(2 * Real.log (1 / ρ)) * e +
      Real.log ρ * f + statBScal J W gHat hHat γe σeSq)
    (hc2 : √(∑ i, ∑ j, ‖statBMat J W εg εh i j‖ ^ 2 +
      2 * ‖WithLp.toLp 2 (statBVecCorr J W gHat hHat εg εh)‖ ^ 2) ≤ e)
    (hc3 : (f • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
      statBMat J W εg εh).PosSemidef ∧ 0 ≤ f) :
    1 - ρ ≤ P.real {ω | 0 ≤ γe * σeSq -
      ((star (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)) ⬝ᵥ
          (W *ᵥ (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)))).re +
        (star (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)) ⬝ᵥ
          (J *ᵥ (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)))).re)} := by
  have hbti := lemma2_bti_sound hi (statBMat_isHermitian hJ hW εg εh)
    (statBVecCorr J W gHat hHat εg εh) (statBScal J W gHat hHat γe σeSq) hρ0 hρ1
    ⟨e, f, hc1, hc2, hc3.1, hc3.2⟩
  rw [btiOutageProb_def] at hbti
  have hset : {ω | 0 ≤ (star (iVec ω) ⬝ᵥ (statBMat J W εg εh *ᵥ iVec ω)).re +
        2 * (star (statBVecCorr J W gHat hHat εg εh) ⬝ᵥ iVec ω).re +
        statBScal J W gHat hHat γe σeSq} =
      {ω | 0 ≤ γe * σeSq - ((star (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)) ⬝ᵥ
            (W *ᵥ (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)))).re +
          (star (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)) ⬝ᵥ
            (J *ᵥ (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)))).re)} := by
    ext ω; simp only [Set.mem_ofPred_eq, quadratic_inequaw_eq_statBtiForm hJ hW]
  rwa [← hset]

/-- Stacked SOC vector variant of `statBti_implies_outage`. -/
theorem statBti_socVec_implies_outage {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {iVec : Ω → (Fin M ⊕ Fin N → ℂ)}
    (hi : HasLaw iVec (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {J : Matrix (Fin M) (Fin M) ℂ} (hJ : J.IsHermitian)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (εg εh γe σeSq ρ e f : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc1 : 0 ≤ (statBMat J W εg εh).trace.re - √(2 * Real.log (1 / ρ)) * e +
      Real.log ρ * f + statBScal J W gHat hHat γe σeSq)
    (hc2 : ‖WithLp.toLp 2 (statSocVec J W gHat hHat εg εh)‖ ≤ e)
    (hc3 : (f • (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) +
      statBMat J W εg εh).PosSemidef ∧ 0 ≤ f) :
    1 - ρ ≤ P.real {ω | 0 ≤ γe * σeSq -
      ((star (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)) ⬝ᵥ
          (W *ᵥ (hHat + (εh : ℂ) • (iVec ω ∘ Sum.inr)))).re +
        (star (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)) ⬝ᵥ
          (J *ᵥ (gHat + (εg : ℂ) • (iVec ω ∘ Sum.inl)))).re)} :=
  statBti_implies_outage hi hJ hW gHat hHat εg εh γe σeSq ρ e f hρ0 hρ1 hc1
    ((norm_statSocVec_eq_sqrt J W gHat hHat εg εh).symm ▸ hc2) hc3


end Papers.arxiv_2304_02398
