module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Papers.arxiv_2304_12327.Errata
public import Papers.arxiv_2304_12327.ParabolicForm

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# One-Dimensional Transdermal Alcohol Diffusion System

Formalizes the weak formulation of the dimensionless one-dimensional transdermal ethanol transport
initial-boundary value problem on $(0, 1)$, its Gelfand triple $H^1(0, 1) \hookrightarrow L^2(0, 1)
\hookrightarrow H^{-1}(0, 1)$, continuous Sobolev boundary trace operators at $\eta = 0$ and
$\eta = 1$, verification of the parabolic form assumptions (**B1–B3**) on compact subsets
$Q \subseteq (0, \infty) \times (0, \infty)$ under any $L^p$ metric ($1 \le p \le \infty$), joint
non-vacuity on `ParamBoxLp`, and the Section 7 discrepancy and sample statistics.

## Main declarations

* `Papers.arxiv_2304_12327.unitOpen`, `Papers.arxiv_2304_12327.TransdermalH`,
  `Papers.arxiv_2304_12327.TransdermalV`, `Papers.arxiv_2304_12327.transdermalGelfandTriple`:
  the Hilbert spaces $H = L^2(0, 1; \mathbb{C})$ and $V = H^1(0, 1; \mathbb{C})$ and their
  Gelfand triple embedding.
* `Papers.arxiv_2304_12327.sobolevEval`, `Papers.arxiv_2304_12327.sobolevEvalCLM`,
  `Papers.arxiv_2304_12327.evalLeft`, `Papers.arxiv_2304_12327.evalRight`: continuous point
  and boundary evaluation functionals on $V = H^1(0, 1; \mathbb{C})$.
* `Papers.arxiv_2304_12327.transdermalGradPairing`, `Papers.arxiv_2304_12327.transdermalForm`,
  `Papers.arxiv_2304_12327.transdermalInputOp`, `Papers.arxiv_2304_12327.transdermalOutputOp`,
  `Papers.arxiv_2304_12327.transdermalFormFamily`: weak-form sesquilinear form $a(\mathbf{q};
  \cdot, \cdot)$, boundary input operator $\mathbf{B}(\mathbf{q})$, boundary observation operator
  $\mathbf{C}(\mathbf{q})$, and proof of (**B1–B3**) for any $L^p$ metric on
  $Q \subseteq (0, \infty) \times (0, \infty)$.
* `Papers.arxiv_2304_12327.ParamBoxLp`, `Papers.arxiv_2304_12327.transdermalParamBoxFamily`,
  `Papers.arxiv_2304_12327.transdermal_joint_nonvacuity`,
  `Papers.arxiv_2304_12327.nodeSquaredDiscrepancy`, `Papers.arxiv_2304_12327.normDiscrepancyM`,
  `Papers.arxiv_2304_12327.normDiscrepancyN`, `Papers.arxiv_2304_12327.sampleMeanParam`,
  `Papers.arxiv_2304_12327.sampleCovMatrix`, `Papers.arxiv_2304_12327.sampleCorrelation`:
  joint non-vacuity on `ParamBoxLp` and Section 7.1–7.2 discrepancy and sample statistics.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 1 (Eqs. (1)–(5)) and Section 7.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### 1. State and Test Hilbert Spaces $H = L^2(0, 1)$ and $V = H^1(0, 1)$ -/

section Spaces

/-- The open unit interval $(0, 1) \subset \mathbb{R}$ representing dimensionless epidermal
depth. -/
abbrev unitOpen : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional unfolding of `unitOpen`. -/
theorem unitOpen_def : unitOpen = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := rfl

/-- Underlying carrier set of `unitOpen`. -/
@[simp, grind =]
theorem coe_unitOpen : (unitOpen : Set ℝ) = Set.Ioo (0 : ℝ) 1 := rfl

/-- The complex state Hilbert space $H = L^2(0, 1; \mathbb{C})$. -/
abbrev TransdermalH : Type :=
  MeasureTheory.Lp ℂ 2 (volume.restrict (unitOpen : Set ℝ))

/-- The complex test Hilbert space $V = H^1(0, 1; \mathbb{C})$. -/
abbrev TransdermalV : Type :=
  TauCeti.W12Complex volume unitOpen

/-- The canonical Gelfand triple $H^1(0, 1; \mathbb{C}) \hookrightarrow L^2(0, 1; \mathbb{C})
\hookrightarrow H^{-1}(0, 1; \mathbb{C})$. -/
@[expose] def transdermalGelfandTriple : GelfandTriple TransdermalV TransdermalH where
  embed := TauCeti.W12Complex.valueL
  injective_embed := TauCeti.W12Complex.valueL_injective
  denseRange_embed :=
    TauCeti.w12ZeroSubmodule_dense_in_L2.mono (Set.image_subset_range _ _)

/-- Definitional evaluation of `transdermalGelfandTriple.embed`. -/
@[simp, grind =]
theorem transdermalGelfandTriple_embed_apply (ψ : TransdermalV) :
    transdermalGelfandTriple.embed ψ = TauCeti.W12Complex.value ψ := rfl

/-- The Gelfand triple embedding $H^1(0, 1; \mathbb{C}) \hookrightarrow L^2(0, 1; \mathbb{C})$ is
contractive (`‖embed‖ ≤ 1`). -/
theorem norm_transdermalGelfandTriple_embed_le :
    ‖transdermalGelfandTriple.embed‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, transdermalGelfandTriple_embed_apply]
  have hsq : ‖TauCeti.W12Complex.value ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [TauCeti.W12Complex.norm_sq_eq_value_grad]
    nlinarith [sq_nonneg ‖TauCeti.W12Complex.gradRe ψ‖, sq_nonneg ‖TauCeti.W12Complex.gradIm ψ‖]
  nlinarith [norm_nonneg (TauCeti.W12Complex.value ψ), norm_nonneg ψ]

end Spaces

/-! ### 2. Complex Sobolev Boundary Trace and Continuous Point Evaluation -/

section BoundaryTrace

/-- Continuous point evaluation $\psi(t)$ for $\psi \in H^1(0, 1; \mathbb{C})$ and $t \in [0, 1]$,
defined via the continuous Sobolev representatives of $\mathrm{Re}\,\psi$ and $\mathrm{Im}\,\psi$.
-/
@[expose] def sobolevEval (ψ : TransdermalV) (t : Set.Icc (0 : ℝ) 1) : ℂ :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t : ℂ) +
    Complex.I * (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t : ℂ)

/-- Definitional unfolding of `sobolevEval`. -/
theorem sobolevEval_def (ψ : TransdermalV) (t : Set.Icc (0 : ℝ) 1) :
    sobolevEval ψ t =
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t : ℂ) +
        Complex.I * (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t : ℂ) := rfl

@[simp]
theorem sobolevEval_zero (t : Set.Icc (0 : ℝ) 1) : sobolevEval 0 t = 0 := by
  simp [sobolevEval]

private lemma sobolev_re_add (ψ₁ ψ₂ : TransdermalV) :
    (ψ₁ + ψ₂).re = ψ₁.re + ψ₂.re := TauCeti.W12Complex.re_add ψ₁ ψ₂

private lemma sobolev_im_add (ψ₁ ψ₂ : TransdermalV) :
    (ψ₁ + ψ₂).im = ψ₁.im + ψ₂.im := TauCeti.W12Complex.im_add ψ₁ ψ₂

private lemma sobolev_re_smul (c : ℂ) (ψ : TransdermalV) :
    (c • ψ).re = c.re • ψ.re - c.im • ψ.im := TauCeti.W12Complex.re_smul c ψ

private lemma sobolev_im_smul (c : ℂ) (ψ : TransdermalV) :
    (c • ψ).im = c.im • ψ.re + c.re • ψ.im := TauCeti.W12Complex.im_smul c ψ

theorem sobolevEval_add (ψ₁ ψ₂ : TransdermalV) (t : Set.Icc (0 : ℝ) 1) :
    sobolevEval (ψ₁ + ψ₂) t = sobolevEval ψ₁ t + sobolevEval ψ₂ t := by
  simp only [sobolevEval, sobolev_re_add, sobolev_im_add, map_add,
    ContinuousMap.add_apply, Complex.ofReal_add]
  ring

theorem sobolevEval_smul (c : ℂ) (ψ : TransdermalV) (t : Set.Icc (0 : ℝ) 1) :
    sobolevEval (c • ψ) t = c * sobolevEval ψ t := by
  simp only [sobolevEval, sobolev_re_smul, sobolev_im_smul, map_sub,
    map_add, map_smul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]
  apply Complex.ext <;> simp; ring

/-- One-dimensional Sobolev embedding bound $|\psi(t)| \le 2 \|\psi\|_{H^1(0,1)}$ for all
$t \in [0, 1]$. -/
theorem norm_sobolevEval_le (ψ : TransdermalV) (t : Set.Icc (0 : ℝ) 1) :
    ‖sobolevEval ψ t‖ ≤ 2 * ‖ψ‖ := by
  have hre : |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t| ≤
      Real.sqrt 2 * ‖ψ.re‖ := by
    have h := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one ψ.re t
    simpa [sub_zero] using h
  have him : |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t| ≤
      Real.sqrt 2 * ‖ψ.im‖ := by
    have h := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one ψ.im t
    simpa [sub_zero] using h
  have htri : ‖sobolevEval ψ t‖ ≤
      |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t| +
        |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t| := by
    rw [sobolevEval]
    calc ‖(TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t : ℂ) +
            Complex.I * (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t : ℂ)‖
        ≤ ‖(TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t : ℂ)‖ +
            ‖Complex.I * (TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t : ℂ)‖ :=
          norm_add_le _ _
      _ = |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.re t| +
            |TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ.im t| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum_sq : (‖ψ.re‖ + ‖ψ.im‖) ^ 2 ≤ 2 * ‖ψ‖ ^ 2 := by
    rw [TauCeti.W12Complex.norm_sq_eq]
    nlinarith [sq_nonneg (‖ψ.re‖ - ‖ψ.im‖)]
  have hsum : ‖ψ.re‖ + ‖ψ.im‖ ≤ Real.sqrt 2 * ‖ψ‖ := by
    calc ‖ψ.re‖ + ‖ψ.im‖ ≤ Real.sqrt (2 * ‖ψ‖ ^ 2) := Real.le_sqrt_of_sq_le hsum_sq
      _ = Real.sqrt 2 * Real.sqrt (‖ψ‖ ^ 2) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * ‖ψ‖ := by rw [Real.sqrt_sq (norm_nonneg ψ)]
  calc ‖sobolevEval ψ t‖
      ≤ Real.sqrt 2 * (‖ψ.re‖ + ‖ψ.im‖) := by linarith
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)
    _ = 2 * ‖ψ‖ := by
        rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]

/-- Continuous complex-linear point evaluation $\psi \mapsto \psi(t)$ on $H^1(0, 1; \mathbb{C})$
for $t \in [0, 1]$. -/
@[expose] def sobolevEvalCLM (t : Set.Icc (0 : ℝ) 1) : TransdermalV →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ sobolevEval ψ t
      map_add' := fun ψ₁ ψ₂ ↦ sobolevEval_add ψ₁ ψ₂ t
      map_smul' := fun c ψ ↦ sobolevEval_smul c ψ t }
    2
    (fun ψ ↦ norm_sobolevEval_le ψ t)

@[simp, grind =]
theorem sobolevEvalCLM_apply (t : Set.Icc (0 : ℝ) 1) (ψ : TransdermalV) :
    sobolevEvalCLM t ψ = sobolevEval ψ t := rfl

theorem norm_sobolevEvalCLM_le (t : Set.Icc (0 : ℝ) 1) : ‖sobolevEvalCLM t‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- The left endpoint $0 \in [0, 1]$ corresponding to the skin surface $\eta = 0$. -/
@[expose] def leftEndpoint : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- The right endpoint $1 \in [0, 1]$ corresponding to the epidermal–dermal boundary $\eta = 1$. -/
@[expose] def rightEndpoint : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

/-- Left boundary trace operator $\psi \mapsto \psi(0)$ at the skin surface $\eta = 0$. -/
@[expose] def evalLeft : TransdermalV →L[ℂ] ℂ := sobolevEvalCLM leftEndpoint

/-- Right boundary trace operator $\psi \mapsto \psi(1)$ at the epidermal–dermal boundary
$\eta = 1$. -/
@[expose] def evalRight : TransdermalV →L[ℂ] ℂ := sobolevEvalCLM rightEndpoint

theorem evalLeft_def : evalLeft = sobolevEvalCLM leftEndpoint := rfl
theorem evalRight_def : evalRight = sobolevEvalCLM rightEndpoint := rfl

@[simp, grind =]
theorem evalLeft_apply (ψ : TransdermalV) : evalLeft ψ = sobolevEval ψ leftEndpoint := rfl

@[simp, grind =]
theorem evalRight_apply (ψ : TransdermalV) : evalRight ψ = sobolevEval ψ rightEndpoint := rfl

theorem norm_evalLeft_le : ‖evalLeft‖ ≤ 2 := norm_sobolevEvalCLM_le leftEndpoint
theorem norm_evalRight_le : ‖evalRight‖ ≤ 2 := norm_sobolevEvalCLM_le rightEndpoint

end BoundaryTrace

/-! ### 3. Weak-Form Sesquilinear Form, Input/Output Operators, and Verification of B1–B3 -/

section WeakForm

/-- The $L^2(0, 1)$ gradient inner product $\int_0^1 \tilde{\psi}'(\eta)\,\overline{\psi'(\eta)}
\,d\eta$, expressed via the real $L^2(0, 1; \mathbb{R})$ inner products of `gradRe` and
`gradIm`. -/
@[expose] def transdermalGradPairing (ψ₁ ψ₂ : TransdermalV) : ℂ :=
  ((⟪TauCeti.W12Complex.gradRe ψ₁, TauCeti.W12Complex.gradRe ψ₂⟫_ℝ +
      ⟪TauCeti.W12Complex.gradIm ψ₁, TauCeti.W12Complex.gradIm ψ₂⟫_ℝ : ℝ) : ℂ) +
    Complex.I *
      ((⟪TauCeti.W12Complex.gradIm ψ₁, TauCeti.W12Complex.gradRe ψ₂⟫_ℝ -
        ⟪TauCeti.W12Complex.gradRe ψ₁, TauCeti.W12Complex.gradIm ψ₂⟫_ℝ : ℝ) : ℂ)

/-- Definitional unfolding of `transdermalGradPairing`. -/
theorem transdermalGradPairing_def (ψ₁ ψ₂ : TransdermalV) :
    transdermalGradPairing ψ₁ ψ₂ =
      ((⟪TauCeti.W12Complex.gradRe ψ₁, TauCeti.W12Complex.gradRe ψ₂⟫_ℝ +
          ⟪TauCeti.W12Complex.gradIm ψ₁, TauCeti.W12Complex.gradIm ψ₂⟫_ℝ : ℝ) : ℂ) +
        Complex.I *
          ((⟪TauCeti.W12Complex.gradIm ψ₁, TauCeti.W12Complex.gradRe ψ₂⟫_ℝ -
            ⟪TauCeti.W12Complex.gradRe ψ₁, TauCeti.W12Complex.gradIm ψ₂⟫_ℝ : ℝ) : ℂ) := rfl

private lemma gradRe_smul_complex (c : ℂ) (ψ : TransdermalV) :
    TauCeti.W12Complex.gradRe (c • ψ) =
      c.re • TauCeti.W12Complex.gradRe ψ - c.im • TauCeti.W12Complex.gradIm ψ := by
  rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradRe_def,
    TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.re_smul,
    ← TauCeti.W1p.gradientL_apply, map_sub, map_smul, map_smul,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

private lemma gradIm_smul_complex (c : ℂ) (ψ : TransdermalV) :
    TauCeti.W12Complex.gradIm (c • ψ) =
      c.im • TauCeti.W12Complex.gradRe ψ + c.re • TauCeti.W12Complex.gradIm ψ := by
  rw [TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.gradRe_def,
    TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.im_smul,
    ← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

private lemma gradRe_add_complex (ψ₁ ψ₂ : TransdermalV) :
    TauCeti.W12Complex.gradRe (ψ₁ + ψ₂) =
      TauCeti.W12Complex.gradRe ψ₁ + TauCeti.W12Complex.gradRe ψ₂ := by
  rw [← TauCeti.W12Complex.gradReL_apply, map_add, TauCeti.W12Complex.gradReL_apply,
    TauCeti.W12Complex.gradReL_apply]

private lemma gradIm_add_complex (ψ₁ ψ₂ : TransdermalV) :
    TauCeti.W12Complex.gradIm (ψ₁ + ψ₂) =
      TauCeti.W12Complex.gradIm ψ₁ + TauCeti.W12Complex.gradIm ψ₂ := by
  rw [← TauCeti.W12Complex.gradImL_apply, map_add, TauCeti.W12Complex.gradImL_apply,
    TauCeti.W12Complex.gradImL_apply]

private lemma transdermalGradPairing_add_left (ψ₁ ψ₂ φ : TransdermalV) :
    transdermalGradPairing (ψ₁ + ψ₂) φ =
      transdermalGradPairing ψ₁ φ + transdermalGradPairing ψ₂ φ := by
  simp only [transdermalGradPairing, gradRe_add_complex, gradIm_add_complex, inner_add_left,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private lemma transdermalGradPairing_add_right (ψ φ₁ φ₂ : TransdermalV) :
    transdermalGradPairing ψ (φ₁ + φ₂) =
      transdermalGradPairing ψ φ₁ + transdermalGradPairing ψ φ₂ := by
  simp only [transdermalGradPairing, gradRe_add_complex, gradIm_add_complex, inner_add_right,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private lemma transdermalGradPairing_smul_left (c : ℂ) (ψ₁ ψ₂ : TransdermalV) :
    transdermalGradPairing (c • ψ₁) ψ₂ = c * transdermalGradPairing ψ₁ ψ₂ := by
  simp only [transdermalGradPairing, gradRe_smul_complex, gradIm_smul_complex,
    inner_sub_left, inner_add_left, inner_smul_left]
  apply Complex.ext <;> simp <;> ring

private lemma transdermalGradPairing_smul_right (c : ℂ) (ψ₁ ψ₂ : TransdermalV) :
    transdermalGradPairing ψ₁ (c • ψ₂) = star c * transdermalGradPairing ψ₁ ψ₂ := by
  simp only [transdermalGradPairing, gradRe_smul_complex, gradIm_smul_complex,
    inner_sub_right, inner_add_right, inner_smul_right]
  apply Complex.ext <;> simp <;> ring

private lemma gradIm_gradRe_inner_comm (ψ : TransdermalV) :
    ⟪TauCeti.W12Complex.gradIm ψ, TauCeti.W12Complex.gradRe ψ⟫_ℝ =
      ⟪TauCeti.W12Complex.gradRe ψ, TauCeti.W12Complex.gradIm ψ⟫_ℝ :=
  real_inner_comm _ _

/-- Self-pairing of `transdermalGradPairing` equals the sum of squared real and imaginary
gradient norms. -/
theorem transdermalGradPairing_self (ψ : TransdermalV) :
    transdermalGradPairing ψ ψ =
      ((‖TauCeti.W12Complex.gradRe ψ‖ ^ 2 + ‖TauCeti.W12Complex.gradIm ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [transdermalGradPairing, real_inner_self_eq_norm_sq,
    gradIm_gradRe_inner_comm ψ, sub_self, Complex.ofReal_zero, mul_zero, add_zero]

/-- Cauchy–Schwarz bound `‖transdermalGradPairing ψ₁ ψ₂‖ ≤ ‖ψ₁‖ * ‖ψ₂‖`. -/
theorem norm_transdermalGradPairing_le (ψ₁ ψ₂ : TransdermalV) :
    ‖transdermalGradPairing ψ₁ ψ₂‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
  set r₁ := TauCeti.W12Complex.gradRe ψ₁
  set i₁ := TauCeti.W12Complex.gradIm ψ₁
  set r₂ := TauCeti.W12Complex.gradRe ψ₂
  set i₂ := TauCeti.W12Complex.gradIm ψ₂
  set a : ℝ := ⟪r₁, r₂⟫_ℝ + ⟪i₁, i₂⟫_ℝ
  set b : ℝ := ⟪i₁, r₂⟫_ℝ - ⟪r₁, i₂⟫_ℝ
  set n₂ : ℝ := ‖r₂‖ ^ 2 + ‖i₂‖ ^ 2
  have hnorm_sq : ‖transdermalGradPairing ψ₁ ψ₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, transdermalGradPairing]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_add, r₁, i₁, r₂, i₂, a, b]
    ring
  have hcs_cplx : a ^ 2 + b ^ 2 ≤ (‖r₁‖ ^ 2 + ‖i₁‖ ^ 2) * n₂ := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ n₂) with hn0 | hn_pos
    · have hr2 : ‖r₂‖ = 0 := by nlinarith [sq_nonneg ‖r₂‖, sq_nonneg ‖i₂‖]
      have hi2 : ‖i₂‖ = 0 := by nlinarith [sq_nonneg ‖r₂‖, sq_nonneg ‖i₂‖]
      rw [norm_eq_zero] at hr2 hi2
      simp [a, b, n₂, hr2, hi2]
    · have hsq1 : 0 ≤ ‖n₂ • r₁ - (a • r₂ - b • i₂)‖ ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ‖n₂ • i₁ - (a • i₂ + b • r₂)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_sub_sq_real] at hsq1
      rw [norm_sub_sq_real, norm_add_sq_real] at hsq2
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_smul_right, inner_sub_right, inner_add_right,
        real_inner_comm r₂ i₂] at hsq1 hsq2
      have hsum : 0 ≤ n₂ * ((‖r₁‖ ^ 2 + ‖i₁‖ ^ 2) * n₂ - (a ^ 2 + b ^ 2)) := by
        have hpol :
            (n₂ ^ 2 * ‖r₁‖ ^ 2 - 2 * (n₂ * (a * ⟪r₁, r₂⟫_ℝ - b * ⟪r₁, i₂⟫_ℝ)) +
              (a ^ 2 * ‖r₂‖ ^ 2 - 2 * (a * (b * ⟪r₂, i₂⟫_ℝ)) + b ^ 2 * ‖i₂‖ ^ 2)) +
            (n₂ ^ 2 * ‖i₁‖ ^ 2 - 2 * (n₂ * (a * ⟪i₁, i₂⟫_ℝ + b * ⟪i₁, r₂⟫_ℝ)) +
              (a ^ 2 * ‖i₂‖ ^ 2 + 2 * (a * (b * ⟪r₂, i₂⟫_ℝ)) + b ^ 2 * ‖r₂‖ ^ 2)) =
            n₂ * ((‖r₁‖ ^ 2 + ‖i₁‖ ^ 2) * n₂ - (a ^ 2 + b ^ 2)) := by
          dsimp only [a, b, n₂]
          ring
        linarith
      nlinarith
  have hgrad_le1 : ‖r₁‖ ^ 2 + ‖i₁‖ ^ 2 ≤ ‖ψ₁‖ ^ 2 := by
    rw [TauCeti.W12Complex.norm_sq_eq_value_grad]
    nlinarith [sq_nonneg ‖TauCeti.W12Complex.value ψ₁‖]
  have hgrad_le2 : n₂ ≤ ‖ψ₂‖ ^ 2 := by
    dsimp only [n₂]
    rw [TauCeti.W12Complex.norm_sq_eq_value_grad]
    nlinarith [sq_nonneg ‖TauCeti.W12Complex.value ψ₂‖]
  have hsq : ‖transdermalGradPairing ψ₁ ψ₂‖ ^ 2 ≤ (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by
    calc ‖transdermalGradPairing ψ₁ ψ₂‖ ^ 2
        ≤ (‖r₁‖ ^ 2 + ‖i₁‖ ^ 2) * n₂ := by linarith
      _ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 :=
          mul_le_mul hgrad_le1 hgrad_le2 (by positivity) (sq_nonneg ‖ψ₁‖)
      _ = (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by ring
  nlinarith [norm_nonneg (transdermalGradPairing ψ₁ ψ₂),
    mul_nonneg (norm_nonneg ψ₁) (norm_nonneg ψ₂)]

/-- The weak-form sesquilinear form for the transdermal alcohol diffusion PDE:
$$a(\mathbf{q}; \tilde{\psi}, \psi) = \int_0^1 q_1 \tilde{\psi}'(\eta)\,\overline{\psi'(\eta)}
\,d\eta + \tilde{\psi}(0)\,\overline{\psi(0)}.$$ -/
@[expose] def transdermalForm (q : ℝ × ℝ) : TransdermalV →ₗ[ℂ] TransdermalV →ₗ⋆[ℂ] ℂ where
  toFun ψ₁ :=
    { toFun := fun ψ₂ ↦
        (q.1 : ℂ) * transdermalGradPairing ψ₁ ψ₂ + evalLeft ψ₁ * star (evalLeft ψ₂)
      map_add' := fun φ₁ φ₂ ↦ by
        rw [transdermalGradPairing_add_right, map_add, star_add]
        ring
      map_smul' := fun c φ ↦ by
        simp only [transdermalGradPairing_smul_right, map_smul, smul_eq_mul, star_mul,
          starRingEnd_apply]
        ring }
  map_add' ψ₁ ψ₂ := by
    ext φ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      transdermalGradPairing_add_left, map_add]
    ring
  map_smul' c ψ := by
    ext φ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      transdermalGradPairing_smul_left, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional evaluation of `transdermalForm`. -/
@[simp, grind =]
theorem transdermalForm_apply (q : ℝ × ℝ) (ψ₁ ψ₂ : TransdermalV) :
    transdermalForm q ψ₁ ψ₂ =
      (q.1 : ℂ) * transdermalGradPairing ψ₁ ψ₂ + evalLeft ψ₁ * star (evalLeft ψ₂) := rfl

/-- Unit boundary input operator $u \mapsto (\psi \mapsto u_0\,\overline{\psi(1)})$ at the
epidermal–dermal boundary $\eta = 1$. -/
@[expose] def transdermalUnitInputOp : (Fin 1 → ℝ) →L[ℝ] Antidual TransdermalV :=
  let hbound : ∀ (u : Fin 1 → ℝ) (ψ : TransdermalV),
      ‖(u 0 : ℂ) * star (evalRight ψ)‖ ≤ 2 * ‖u‖ * ‖ψ‖ := fun u ψ ↦ by
    calc ‖(u 0 : ℂ) * star (evalRight ψ)‖
        = |u 0| * ‖evalRight ψ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      _ ≤ ‖u‖ * (2 * ‖ψ‖) :=
          mul_le_mul (norm_le_pi_norm u 0) (norm_sobolevEval_le ψ rightEndpoint)
            (norm_nonneg _) (norm_nonneg u)
      _ = 2 * ‖u‖ * ‖ψ‖ := by ring
  LinearMap.mkContinuous
    { toFun := fun u ↦
        LinearMap.mkContinuous
          { toFun := fun ψ ↦ (u 0 : ℂ) * star (evalRight ψ)
            map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, star_add, mul_add]
            map_smul' := fun c ψ ↦ by
              simp only [map_smul, smul_eq_mul, star_mul, starRingEnd_apply]
              ring }
          (2 * ‖u‖)
          (hbound u)
      map_add' := fun u₁ u₂ ↦ by
        ext ψ
        simp only [FunLike.coe_add, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun r u ↦ by
        ext ψ
        simp only [FunLike.coe_smul, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        ring }
    2
    (fun u ↦ LinearMap.mkContinuous_norm_le _ (by positivity) (hbound u))

/-- The parameter-dependent boundary input operator $\mathbf{B}(\mathbf{q}) : \mathbb{R}^1 \to
V^*$ defined by $\langle \mathbf{B}(\mathbf{q}) u, \psi \rangle = q_2 u_0\,\overline{\psi(1)}$. -/
@[expose] def transdermalInputOp (q : ℝ × ℝ) : (Fin 1 → ℝ) →L[ℝ] Antidual TransdermalV :=
  q.2 • transdermalUnitInputOp

/-- Definitional evaluation of `transdermalInputOp`. -/
@[simp, grind =]
theorem transdermalInputOp_apply (q : ℝ × ℝ) (u : Fin 1 → ℝ) (ψ : TransdermalV) :
    transdermalInputOp q u ψ = ((q.2 * u 0 : ℝ) : ℂ) * star (evalRight ψ) := by
  simp only [transdermalInputOp, transdermalUnitInputOp, FunLike.coe_smul,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The parameter-independent boundary observation operator $\mathbf{C}(\mathbf{q}) \psi =
\mathrm{Re}\,\psi(0)$ at the skin surface $\eta = 0$. -/
@[expose] def transdermalOutputOp (_q : ℝ × ℝ) : TransdermalV →L[ℝ] ℝ :=
  Complex.reCLM.comp (evalLeft.restrictScalars ℝ)

/-- Definitional evaluation of `transdermalOutputOp`. -/
@[simp, grind =]
theorem transdermalOutputOp_apply (q : ℝ × ℝ) (ψ : TransdermalV) :
    transdermalOutputOp q ψ = (evalLeft ψ).re := rfl

/-- Boundedness (**B1**) of `transdermalForm q` when $0 \le q_1 \le q_{1,\max}$. -/
theorem norm_transdermalForm_le {q : ℝ × ℝ} {q₁_max : ℝ} (hq0 : 0 ≤ q.1) (hqmax : q.1 ≤ q₁_max)
    (ψ₁ ψ₂ : TransdermalV) :
    ‖transdermalForm q ψ₁ ψ₂‖ ≤ (q₁_max + 4) * ‖ψ₁‖ * ‖ψ₂‖ := by
  rw [transdermalForm_apply]
  calc ‖(q.1 : ℂ) * transdermalGradPairing ψ₁ ψ₂ + evalLeft ψ₁ * star (evalLeft ψ₂)‖
      ≤ ‖(q.1 : ℂ) * transdermalGradPairing ψ₁ ψ₂‖ +
          ‖evalLeft ψ₁ * star (evalLeft ψ₂)‖ := norm_add_le _ _
    _ = q.1 * ‖transdermalGradPairing ψ₁ ψ₂‖ + ‖evalLeft ψ₁‖ * ‖evalLeft ψ₂‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, norm_mul, norm_star]
    _ ≤ q₁_max * (‖ψ₁‖ * ‖ψ₂‖) + (2 * ‖ψ₁‖) * (2 * ‖ψ₂‖) :=
        add_le_add
          (mul_le_mul hqmax (norm_transdermalGradPairing_le ψ₁ ψ₂) (norm_nonneg _)
            (hq0.trans hqmax))
          (mul_le_mul (norm_sobolevEval_le ψ₁ leftEndpoint)
            (norm_sobolevEval_le ψ₂ leftEndpoint) (norm_nonneg _) (by positivity))
    _ = (q₁_max + 4) * ‖ψ₁‖ * ‖ψ₂‖ := by ring

/-- Gårding coercivity (**B2**) of `transdermalForm q` with $\lambda_0 = \mu_0 =
\min(q_{1,\min}, 1)$ whenever $q_{1,\min} \le q_1$. -/
theorem re_transdermalForm_coercive {q : ℝ × ℝ} {q₁_min : ℝ} (hqmin : q₁_min ≤ q.1)
    (ψ : TransdermalV) :
    min q₁_min 1 * ‖ψ‖ ^ 2 ≤
      (transdermalForm q ψ ψ).re +
        min q₁_min 1 * ‖transdermalGelfandTriple.embed ψ‖ ^ 2 := by
  set μ₀ : ℝ := min q₁_min 1
  have hμ_le_q : μ₀ ≤ q.1 := (min_le_left q₁_min 1).trans hqmin
  have hμ_le_1 : μ₀ ≤ 1 := min_le_right q₁_min 1
  have hself : (transdermalForm q ψ ψ).re =
      q.1 * (‖TauCeti.W12Complex.gradRe ψ‖ ^ 2 + ‖TauCeti.W12Complex.gradIm ψ‖ ^ 2) +
        ‖evalLeft ψ‖ ^ 2 := by
    rw [transdermalForm_apply, transdermalGradPairing_self, Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, ← starRingEnd_apply, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hself, transdermalGelfandTriple_embed_apply, TauCeti.W12Complex.norm_sq_eq_value_grad]
  have hgrad_nn : 0 ≤ ‖TauCeti.W12Complex.gradRe ψ‖ ^ 2 + ‖TauCeti.W12Complex.gradIm ψ‖ ^ 2 :=
    by positivity
  have hval_nn : 0 ≤ ‖TauCeti.W12Complex.value ψ‖ ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg ‖evalLeft ψ‖]

/-- Lipschitz parameter continuity (**B3**) of `transdermalForm` under any $L^p$ metric on
$\mathbb{R} \times \mathbb{R}$ ($1 \le p \le \infty$). -/
theorem norm_transdermalForm_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (q₁ q₂ : WithLp p (ℝ × ℝ))
    (ψ₁ ψ₂ : TransdermalV) :
    ‖transdermalForm (WithLp.ofLp q₁) ψ₁ ψ₂ - transdermalForm (WithLp.ofLp q₂) ψ₁ ψ₂‖ ≤
      dist q₁ q₂ * ‖ψ₁‖ * ‖ψ₂‖ := by
  have hdiff : transdermalForm (WithLp.ofLp q₁) ψ₁ ψ₂ -
        transdermalForm (WithLp.ofLp q₂) ψ₁ ψ₂ =
      ((q₁.fst - q₂.fst : ℝ) : ℂ) * transdermalGradPairing ψ₁ ψ₂ := by
    simp only [transdermalForm_apply, Complex.ofReal_sub, WithLp.ofLp_fst]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
  calc dist q₁.fst q₂.fst * ‖transdermalGradPairing ψ₁ ψ₂‖
      ≤ dist q₁ q₂ * (‖ψ₁‖ * ‖ψ₂‖) :=
        mul_le_mul (WithLp.dist_fst_le q₁ q₂) (norm_transdermalGradPairing_le ψ₁ ψ₂)
          (norm_nonneg _) dist_nonneg
    _ = dist q₁ q₂ * ‖ψ₁‖ * ‖ψ₂‖ := by ring

/-- Package the transdermal diffusion weak form $a(\mathbf{q}; \cdot, \cdot)$, boundary input
$\mathbf{B}(\mathbf{q})$, and boundary observation $\mathbf{C}(\mathbf{q})$ on any nonempty
compact subset $Q \subseteq (0, \infty) \times (0, \infty)$ equipped with any $L^p$ metric
($1 \le p \le \infty$) into a `ParabolicFormFamily`. -/
def transdermalFormFamily {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Set (WithLp p (ℝ × ℝ))} [CompactSpace Q]
    (hQ_pos : ∀ q ∈ Q, 0 < q.fst ∧ 0 < q.snd) (hQ_ne : Nonempty Q) :
    ParabolicFormFamily Q TransdermalV TransdermalH transdermalGelfandTriple 1 :=
  have : Nonempty Q := hQ_ne
  let f₁ : Q → ℝ := fun q ↦ q.1.fst
  have hf₁ : Continuous f₁ :=
    (WithLp.continuous_fst p ℝ ℝ).comp continuous_subtype_val
  let q_min : Q := Classical.choose
    (isCompact_univ.exists_isMinOn Set.univ_nonempty hf₁.continuousOn)
  let hq_min : IsMinOn f₁ Set.univ q_min :=
    (Classical.choose_spec
      (isCompact_univ.exists_isMinOn Set.univ_nonempty hf₁.continuousOn)).2
  let q_max : Q := Classical.choose
    (isCompact_univ.exists_isMaxOn Set.univ_nonempty hf₁.continuousOn)
  let hq_max : IsMaxOn f₁ Set.univ q_max :=
    (Classical.choose_spec
      (isCompact_univ.exists_isMaxOn Set.univ_nonempty hf₁.continuousOn)).2
  have hq_min_pos : 0 < q_min.1.fst := (hQ_pos q_min.1 q_min.2).1
  have hq_max_pos : 0 < q_max.1.fst := (hQ_pos q_max.1 q_max.2).1
  { form := fun q ↦ transdermalForm (WithLp.ofLp q.1)
    α₀ := q_max.1.fst + 4
    α₀_pos := by linarith
    bounded := fun q ψ₁ ψ₂ ↦
      norm_transdermalForm_le (hQ_pos q.1 q.2).1.le (hq_max trivial) ψ₁ ψ₂
    lambda₀ := min q_min.1.fst 1
    μ₀ := min q_min.1.fst 1
    μ₀_pos := lt_min hq_min_pos zero_lt_one
    coercive := fun q ψ ↦ re_transdermalForm_coercive (hq_min trivial) ψ
    continuous_param := fun q₁ q₂ ψ₁ ψ₂ ↦
      norm_transdermalForm_sub_le q₁.1 q₂.1 ψ₁ ψ₂
    inputOp := fun q ↦ transdermalInputOp (WithLp.ofLp q.1)
    continuous_inputOp :=
      ((WithLp.continuous_snd p ℝ ℝ).comp continuous_subtype_val).smul continuous_const
    outputOp := fun q ↦ transdermalOutputOp (WithLp.ofLp q.1)
    continuous_outputOp := continuous_const }

end WeakForm

/-! ### 4. Joint Non-Vacuity on `ParamBoxLp` and Section 7 Discrepancy / Sample Statistics -/

section NonVacuityAndStatistics

/-- The benchmark compact parameter box `[1/4, 2] × [1/4, 2]` viewed in `WithLp p (ℝ × ℝ)`
under any $L^p$ metric ($1 \le p \le \infty$). -/
abbrev ParamBoxLp (p : ℝ≥0∞) : Set (WithLp p (ℝ × ℝ)) :=
  WithLp.equiv p (ℝ × ℝ) ⁻¹' ParamBox

/-- Compactness of `ParamBoxLp p` for every `p : ℝ≥0∞`. -/
theorem isCompact_paramBoxLp (p : ℝ≥0∞) : IsCompact (ParamBoxLp p) :=
  (WithLp.homeomorphProd p ℝ ℝ).isCompact_preimage.mpr isCompact_paramBox

/-- `CompactSpace` witness for `ParamBoxLp p` for every `p : ℝ≥0∞`. -/
theorem compactSpace_paramBoxLp (p : ℝ≥0∞) : CompactSpace (ParamBoxLp p) :=
  isCompact_iff_compactSpace.mp (isCompact_paramBoxLp p)

/-- Positivity of coordinates on `ParamBoxLp p`. -/
theorem paramBoxLp_subset_pos (p : ℝ≥0∞) :
    ∀ q ∈ ParamBoxLp p, 0 < q.fst ∧ 0 < q.snd := fun _ hq ↦
  paramBox_subset_pos hq

/-- Benchmark point `(1/2, 1/2)` in `ParamBoxLp p`. -/
@[expose] def paramBoxLpPt₁ (p : ℝ≥0∞) : ParamBoxLp p :=
  ⟨WithLp.toLp p paramBoxPt₁.1, paramBoxPt₁.2⟩

/-- Instantiation of `transdermalFormFamily` on `ParamBoxLp p` for any `p` with `1 ≤ p`. -/
def transdermalParamBoxFamily (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ParabolicFormFamily (ParamBoxLp p) TransdermalV TransdermalH transdermalGelfandTriple 1 :=
  @transdermalFormFamily p _ (ParamBoxLp p) (compactSpace_paramBoxLp p)
    (paramBoxLp_subset_pos p) ⟨paramBoxLpPt₁ p⟩

/-- Joint non-vacuity witness on `ParamBoxLp p` for every `p ≥ 1`: positive coercivity and
boundedness constants, together with a nonzero state $\psi \in H^1(0, 1; \mathbb{C})$ having
strictly positive form energy $\mathrm{Re}\,a(\mathbf{q}; \psi, \psi) > 0$. -/
theorem transdermal_joint_nonvacuity (p : ℝ≥0∞) (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    0 < (transdermalParamBoxFamily p).α₀ ∧
      0 < (transdermalParamBoxFamily p).μ₀ ∧
      ∃ ψ : TransdermalV, ψ ≠ 0 ∧
        0 < ((transdermalParamBoxFamily p).form (paramBoxLpPt₁ p) ψ ψ).re := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have : IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) := ⟨by simp⟩
  refine ⟨(transdermalParamBoxFamily p).α₀_pos, (transdermalParamBoxFamily p).μ₀_pos, ?_⟩
  let u₀ : TauCeti.W1p volume unitOpen 2 := TauCeti.W1p.const 1
  let ψ₀ : TransdermalV := TauCeti.W12Complex.mk u₀ 0
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀ =
      ⟨fun _ : Set.Icc (0 : ℝ) 1 ↦ 1, continuous_const⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    dsimp only [u₀]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitOpen : Set ℝ)) (1 : ℝ)
  have heval0 : evalLeft ψ₀ = 1 := by
    rw [evalLeft_apply, sobolevEval]
    have hre : TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ₀.re leftEndpoint = 1 := by
      change TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀ leftEndpoint = 1
      rw [hrep]
      rfl
    have him : TauCeti.W1p.intervalRepresentativeL zero_lt_one ψ₀.im leftEndpoint = 0 := by
      simp [ψ₀]
    rw [hre, him]
    simp
  have hne0 : ψ₀ ≠ 0 := by
    intro h0
    have : evalLeft ψ₀ = 0 := by rw [h0, map_zero]
    rw [heval0] at this
    exact one_ne_zero this
  refine ⟨ψ₀, hne0, ?_⟩
  change 0 < (transdermalForm paramBoxPt₁.1 ψ₀ ψ₀).re
  rw [transdermalForm_apply, transdermalGradPairing_self, Complex.add_re,
    Complex.re_ofReal_mul, Complex.ofReal_re, heval0]
  simp only [star_one, mul_one, Complex.one_re]
  have hq1 : (0 : ℝ) < paramBoxPt₁.1.1 := (paramBox_subset_pos paramBoxPt₁.2).1
  nlinarith [sq_nonneg ‖TauCeti.W12Complex.gradRe ψ₀‖, sq_nonneg ‖TauCeti.W12Complex.gradIm ψ₀‖]

/-- Sum of squared node discrepancies $D = \sum_{j=1}^{M} (p_j - b_j)^2$ (`main.tex` eq. on
line 584). -/
def nodeSquaredDiscrepancy {M : ℕ} (p b : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, (p j - b j) ^ 2

/-- Node-normalized squared discrepancy $\bar{D}_M = \frac{1}{M} \sum_{j=1}^M (p_j - b_j)^2$
(`main.tex` line 615). -/
def normDiscrepancyM (M : ℕ) (p b : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * nodeSquaredDiscrepancy p b

/-- Discretization-normalized squared discrepancy $\bar{D}_N = \frac{1}{N} \sum_{j=1}^M
(p_j - b_j)^2$ (`main.tex` line 636). -/
def normDiscrepancyN {M : ℕ} (N : ℕ) (p b : Fin M → ℝ) : ℝ :=
  (1 / (N : ℝ)) * nodeSquaredDiscrepancy p b

theorem nodeSquaredDiscrepancy_nonneg {M : ℕ} (p b : Fin M → ℝ) :
    0 ≤ nodeSquaredDiscrepancy p b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem nodeSquaredDiscrepancy_eq_zero_iff {M : ℕ} (p b : Fin M → ℝ) :
    nodeSquaredDiscrepancy p b = 0 ↔ p = b := by
  rw [nodeSquaredDiscrepancy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

theorem normDiscrepancyM_nonneg (M : ℕ) (p b : Fin M → ℝ) :
    0 ≤ normDiscrepancyM M p b :=
  mul_nonneg (by positivity) (nodeSquaredDiscrepancy_nonneg p b)

theorem normDiscrepancyN_nonneg {M : ℕ} (N : ℕ) (p b : Fin M → ℝ) :
    0 ≤ normDiscrepancyN N p b :=
  mul_nonneg (by positivity) (nodeSquaredDiscrepancy_nonneg p b)

theorem mul_normDiscrepancyM_eq {M : ℕ} (hM : 0 < M) (p b : Fin M → ℝ) :
    (M : ℝ) * normDiscrepancyM M p b = nodeSquaredDiscrepancy p b := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [normDiscrepancyM]
  field_simp [hM_ne]

theorem mul_normDiscrepancyN_eq {M N : ℕ} (hN : 0 < N) (p b : Fin M → ℝ) :
    (N : ℝ) * normDiscrepancyN N p b = nodeSquaredDiscrepancy p b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [normDiscrepancyN]
  field_simp [hN_ne]

/-- Sample mean $\bar{\mathbf{q}} = \frac{1}{m} \sum_{i=1}^m \mathbf{q}_i$ (`main.tex`
line 672). -/
def sampleMeanParam {m : ℕ} (q : Fin m → ℝ × ℝ) : ℝ × ℝ :=
  ((1 / (m : ℝ)) * ∑ i : Fin m, (q i).1, (1 / (m : ℝ)) * ∑ i : Fin m, (q i).2)

/-- Unbiased sample covariance entry $S_{xy} = \frac{1}{m - 1} \sum_{i=1}^m (x_i - \bar{x})
(y_i - \bar{y})$ (`main.tex` line 673). -/
def sampleCovEntry {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  let mx : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, x i
  let my : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, y i
  (1 / ((m : ℝ) - 1)) * ∑ i : Fin m, (x i - mx) * (y i - my)

/-- Sample covariance matrix $\mathbf{S}_{\mathbf{q}} \in \mathbb{R}^{2 \times 2}$ (`main.tex`
lines 673–676). -/
def sampleCovMatrix {m : ℕ} (q : Fin m → ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    sampleCovEntry
      (fun k ↦ if i = 0 then (q k).1 else (q k).2)
      (fun k ↦ if j = 0 then (q k).1 else (q k).2)

/-- Sample correlation $\rho_{\mathbf{q}} = S_{12} / \sqrt{S_{11} S_{22}}$ (`main.tex`
line 677). -/
def sampleCorrelation {m : ℕ} (q : Fin m → ℝ × ℝ) : ℝ :=
  let s11 := sampleCovEntry (fun i ↦ (q i).1) (fun i ↦ (q i).1)
  let s22 := sampleCovEntry (fun i ↦ (q i).2) (fun i ↦ (q i).2)
  let s12 := sampleCovEntry (fun i ↦ (q i).1) (fun i ↦ (q i).2)
  s12 / Real.sqrt (s11 * s22)

/-- Symmetry of the sample covariance matrix $\mathbf{S}_{\mathbf{q}}$. -/
theorem sampleCovMatrix_isSymm {m : ℕ} (q : Fin m → ℝ × ℝ) :
    (sampleCovMatrix q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sampleCovMatrix, sampleCovEntry, mul_comm]

end NonVacuityAndStatistics

end Papers.arxiv_2304_12327

end
