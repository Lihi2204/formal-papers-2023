module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Semiclassical Bethe Potentials, Forward Maps, Generating Function, and Gaudin Operator

Foundational two-body potentials, forward coordinate maps, mixed generating function, and Gaudin
matrix/operator coercivity on $V_N = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ N)$ under
standard Lean axioms.

## Main declarations

- `BethePotential`, `partialX`, `partialTheta`, `mixedDeriv`, `partialThetaPos`, `partialThetaNeg`,
  `scatteringShift`, `scatteringShift_eq_partialTheta_sub_of_ge`,
  `scatteringShift_eq_partialTheta_sub_of_gt`, `BethePotential.zero`, `BethePotential.scale`,
  `BethePotential.ofScatteringShift`
- `V`, `cbaY`, `cbaP`, `generatingPhi`, `permV`
- `gaudinMatrix`, `gaudinLin`, `inner_gaudinLin_ge_norm_sq`, `gaudinMatrix_posDef`,
  `one_le_det_gaudinMatrix`, `gaudinEquiv`, `norm_gaudinEquiv_symm_le_one`

## Source correspondence

- `main.tex`, Section 2 (`\eqref{condpsioverview}`–`\eqref{peq}`,
  `\eqref{psigenericphi}`–`\eqref{generatingsummary}`), Section 3 (`\eqref{relabelling}`), and
  Section 4.1 (`\eqref{generating}`–`\eqref{eq:Gammavv}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855
open Filter Function MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Bethe Potentials, Partial Derivatives, and Scattering Shifts -/

/-- A semiclassical Bethe two-body potential: $C^2$ on $\mathbb{R}^2$, finite spatial range
$\varepsilon > 0$, even under $(-x, -\theta) \mapsto (x, \theta)$, with $\psi_{x\theta} \ge 0$. -/
@[ext]
structure BethePotential where
  /-- The underlying two-body generating function $\psi(x, \theta)$. -/
  ψ : ℝ × ℝ → ℝ
  /-- The finite spatial interaction range $\varepsilon > 0$. -/
  ε : ℝ
  /-- Strict positivity of the interaction range. -/
  ε_pos : 0 < ε
  /-- Twice continuous differentiability of $\psi$ on $\mathbb{R}^2$. -/
  contDiff_ψ : ContDiff ℝ 2 ψ
  /-- Non-negativity of the mixed derivative $\partial_x \partial_\theta \psi$. -/
  mixed_nonneg : ∀ x θ, 0 ≤ deriv (fun x' ↦ deriv (fun θ' ↦ ψ (x', θ')) θ) x
  /-- Joint inversion symmetry $\psi(-x, -\theta) = \psi(x, \theta)$. -/
  even_neg : ∀ x θ, ψ (-x, -θ) = ψ (x, θ)
  /-- Finite spatial range $\partial_x \psi(x, \theta) = 0$ for $|x| \ge \varepsilon$. -/
  deriv_x_eq_zero : ∀ x θ, ε ≤ |x| → deriv (fun x' ↦ ψ (x', θ)) x = 0

section BethePotentialAPI
variable (P : BethePotential)
/-- First partial derivative $\partial_x \psi(x, \theta)$. -/
def partialX (x θ : ℝ) : ℝ := deriv (fun x' ↦ P.ψ (x', θ)) x
lemma partialX_def (x θ : ℝ) : partialX P x θ = deriv (fun x' ↦ P.ψ (x', θ)) x := by rfl
/-- First partial derivative $\partial_\theta \psi(x, \theta)$. -/
def partialTheta (x θ : ℝ) : ℝ := deriv (fun θ' ↦ P.ψ (x, θ')) θ
lemma partialTheta_def (x θ : ℝ) : partialTheta P x θ = deriv (fun θ' ↦ P.ψ (x, θ')) θ := by rfl
/-- Mixed second derivative $\partial_x \partial_\theta \psi(x, \theta)$. -/
def mixedDeriv (x θ : ℝ) : ℝ := deriv (fun x' ↦ partialTheta P x' θ) x
lemma mixedDeriv_def (x θ : ℝ) : mixedDeriv P x θ = deriv (fun x' ↦ partialTheta P x' θ) x := by
  rfl
private lemma differentiable_ψ : Differentiable ℝ P.ψ := P.contDiff_ψ.differentiable (by norm_num)
lemma hasDerivAt_partialX_left (x θ : ℝ) : HasDerivAt (fun x' ↦ P.ψ (x', θ)) (partialX P x θ) x :=
  ((differentiable_ψ P (x, θ)).comp x
    (differentiableAt_id.prodMk (differentiableAt_const θ))).hasDerivAt
lemma hasDerivAt_partialTheta_right (x θ : ℝ) :
    HasDerivAt (fun θ' ↦ P.ψ (x, θ')) (partialTheta P x θ) θ :=
  ((differentiable_ψ P (x, θ)).comp θ
    ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
private lemma partialX_eq_fderiv (x θ : ℝ) : partialX P x θ = fderiv ℝ P.ψ (x, θ) (1, 0) := by
  simpa [partialX_def, Function.comp_def] using
    ((differentiable_ψ P (x, θ)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x θ)).hasDerivAt.deriv
private lemma partialTheta_eq_fderiv (x θ : ℝ) :
    partialTheta P x θ = fderiv ℝ P.ψ (x, θ) (0, 1) := by
  simpa [partialTheta_def, Function.comp_def] using ((differentiable_ψ P
    (x, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)).hasDerivAt.deriv
lemma hasFDerivAt_ψ (x θ : ℝ) :
    HasFDerivAt P.ψ (partialX P x θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialTheta P x θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, θ) := by
  refine (differentiable_ψ P (x, θ)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul]
  simp [partialX_eq_fderiv P, partialTheta_eq_fderiv P, smul_eq_mul, mul_comm]
theorem contDiff_partialX : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ partialX P z.1 z.2) := by
  rw [show (fun z : ℝ × ℝ ↦ partialX P z.1 z.2) = fun z ↦ fderiv ℝ P.ψ z (1, 0) from
    funext fun z ↦ partialX_eq_fderiv P z.1 z.2]
  exact (P.contDiff_ψ.fderiv_right (by norm_num)).clm_apply contDiff_const
theorem contDiff_partialX_left (θ : ℝ) : ContDiff ℝ 1 (fun x ↦ partialX P x θ) :=
  (contDiff_partialX P).comp (contDiff_id.prodMk contDiff_const)
theorem contDiff_partialX_right (x : ℝ) : ContDiff ℝ 1 (fun θ ↦ partialX P x θ) :=
  (contDiff_partialX P).comp (contDiff_const.prodMk contDiff_id)
theorem contDiff_partialTheta : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ partialTheta P z.1 z.2) := by
  rw [show (fun z : ℝ × ℝ ↦ partialTheta P z.1 z.2) = fun z ↦ fderiv ℝ P.ψ z (0, 1) from
    funext fun z ↦ partialTheta_eq_fderiv P z.1 z.2]
  exact (P.contDiff_ψ.fderiv_right (by norm_num)).clm_apply contDiff_const
theorem contDiff_partialTheta_left (θ : ℝ) : ContDiff ℝ 1 (fun x ↦ partialTheta P x θ) :=
  (contDiff_partialTheta P).comp (contDiff_id.prodMk contDiff_const)
theorem contDiff_partialTheta_right (x : ℝ) : ContDiff ℝ 1 (fun θ ↦ partialTheta P x θ) :=
  (contDiff_partialTheta P).comp (contDiff_const.prodMk contDiff_id)
/-- Schwarz symmetry of mixed second partial derivatives. -/
theorem mixedDeriv_eq_deriv_partialX (x θ : ℝ) :
    mixedDeriv P x θ = deriv (fun θ' ↦ partialX P x θ') θ := by
  have hcd : ContDiffAt ℝ (minSmoothness ℝ 2) P.ψ (x, θ) :=
    P.contDiff_ψ.contDiffAt.of_le (by norm_num [minSmoothness_of_isRCLikeNormedField])
  simpa [mixedDeriv_def, partialTheta_def, partialX_def] using deriv_deriv_comm hcd
lemma hasDerivAt_partialTheta_left (x θ : ℝ) :
    HasDerivAt (fun x' ↦ partialTheta P x' θ) (mixedDeriv P x θ) x :=
  (((contDiff_partialTheta_left P θ).differentiable one_ne_zero) x).hasDerivAt
lemma hasDerivAt_partialX_right (x θ : ℝ) :
    HasDerivAt (fun θ' ↦ partialX P x θ') (mixedDeriv P x θ) θ := by
  rw [mixedDeriv_eq_deriv_partialX P x θ]
  exact (((contDiff_partialX_right P x).differentiable one_ne_zero) θ).hasDerivAt
theorem continuous_mixedDeriv : Continuous (fun z : ℝ × ℝ ↦ mixedDeriv P z.1 z.2) := by
  have heq : (fun z : ℝ × ℝ ↦ mixedDeriv P z.1 z.2) =
      fun z ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ partialTheta P w.1 w.2) z (1, 0) := funext fun z ↦ by
    simpa [mixedDeriv_def, Function.comp_def] using (((contDiff_partialTheta P).differentiable
      one_ne_zero z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).hasDerivAt.deriv
  rw [heq]
  exact ((contDiff_partialTheta P).continuous_fderiv one_ne_zero).clm_apply continuous_const
theorem continuous_mixedDeriv_left (θ : ℝ) : Continuous (fun x ↦ mixedDeriv P x θ) :=
  (continuous_mixedDeriv P).comp (continuous_id.prodMk continuous_const)
theorem mixedDeriv_nonneg (x θ : ℝ) : 0 ≤ mixedDeriv P x θ := P.mixed_nonneg x θ
@[simp] theorem partialX_neg (x θ : ℝ) : partialX P (-x) (-θ) = -partialX P x θ := by
  have h1 := (hasDerivAt_partialX_left P (-x) (-θ)).comp x (hasDerivAt_neg x)
  have hd : deriv (fun x' ↦ P.ψ (x', θ)) x = -partialX P (-x) (-θ) := by
    rw [show (fun x' ↦ P.ψ (x', θ)) = (fun x' ↦ P.ψ (x', -θ)) ∘ Neg.neg from
      funext fun x' ↦ (P.even_neg x' θ).symm]; simpa using h1.deriv
  linarith [hd, (hasDerivAt_partialX_left P x θ).deriv]
@[simp] theorem partialTheta_neg (x θ : ℝ) : partialTheta P (-x) (-θ) = -partialTheta P x θ := by
  have h1 := (hasDerivAt_partialTheta_right P (-x) (-θ)).comp θ (hasDerivAt_neg θ)
  have hd : deriv (fun θ' ↦ P.ψ (x, θ')) θ = -partialTheta P (-x) (-θ) := by
    rw [show (fun θ' ↦ P.ψ (x, θ')) = (fun θ' ↦ P.ψ (-x, θ')) ∘ Neg.neg from
      funext fun θ' ↦ (P.even_neg x θ').symm]; simpa using h1.deriv
  linarith [hd, (hasDerivAt_partialTheta_right P x θ).deriv]
@[simp] theorem mixedDeriv_neg (x θ : ℝ) : mixedDeriv P (-x) (-θ) = mixedDeriv P x θ := by
  have h1 := ((hasDerivAt_partialTheta_left P (-x) (-θ)).comp x (hasDerivAt_neg x)).neg
  rw [eq_comm, mixedDeriv_def, show (fun x' ↦ partialTheta P x' θ) =
    -(fun x' ↦ partialTheta P x' (-θ)) ∘ Neg.neg from funext fun x' ↦ by simp, h1.deriv]; simp
@[simp] theorem partialX_zero_zero : partialX P 0 0 = 0 := by
  have h := partialX_neg P 0 0; simp only [neg_zero] at h; linarith
@[simp] theorem partialTheta_zero_zero : partialTheta P 0 0 = 0 := by
  have h := partialTheta_neg P 0 0; simp only [neg_zero] at h; linarith
theorem partialX_eq_zero_of_abs_ge {x : ℝ} (θ : ℝ) (hx : P.ε ≤ |x|) : partialX P x θ = 0 :=
  P.deriv_x_eq_zero x θ hx
theorem partialX_deriv_eq_zero_of_abs_ge {x : ℝ} (θ : ℝ) (hx : P.ε ≤ |x|) :
    deriv (fun x' ↦ partialX P x' θ) x = 0 := by
  have hdiff := ((contDiff_partialX_left P θ).differentiable one_ne_zero x).hasDerivAt
  rcases le_total 0 x with h0 | h0
  · have hz : HasDerivWithinAt (fun x' ↦ partialX P x' θ) 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr (fun y hy ↦ partialX_eq_zero_of_abs_ge P θ
        (le_trans (le_trans (by simpa [abs_of_nonneg h0] using hx) hy) (le_abs_self y)))
        (partialX_eq_zero_of_abs_ge P θ hx)
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Ici x).eq hdiff.hasDerivWithinAt hz)
  · have hxle : x ≤ -P.ε := by rw [abs_of_nonpos h0] at hx; linarith
    have hz : HasDerivWithinAt (fun x' ↦ partialX P x' θ) 0 (Iic x) x :=
      (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr (fun y hy ↦ partialX_eq_zero_of_abs_ge P θ
        (by rw [abs_of_nonpos (le_trans hy h0)]; linarith [show y ≤ -P.ε from le_trans hy hxle]))
        (partialX_eq_zero_of_abs_ge P θ hx)
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Iic x).eq hdiff.hasDerivWithinAt hz)
theorem mixedDeriv_eq_zero_of_abs_ge {x : ℝ} (θ : ℝ) (hx : P.ε ≤ |x|) : mixedDeriv P x θ = 0 := by
  rw [mixedDeriv_eq_deriv_partialX P x θ, show (fun θ' ↦ partialX P x θ') = fun _ ↦ 0 from
    funext fun θ' ↦ partialX_eq_zero_of_abs_ge P θ' hx]; simp
theorem monotone_partialTheta_left (θ : ℝ) : Monotone (fun x ↦ partialTheta P x θ) :=
  monotone_of_deriv_nonneg ((contDiff_partialTheta_left P θ).differentiable one_ne_zero)
    fun x ↦ mixedDeriv_nonneg P x θ
/-- Positive-separation asymptotic limit $\psi_\theta^+(\theta)$. -/
def partialThetaPos (θ : ℝ) : ℝ := partialTheta P P.ε θ
lemma partialThetaPos_def (θ : ℝ) : partialThetaPos P θ = partialTheta P P.ε θ := by rfl
/-- Negative-separation asymptotic limit $\psi_\theta^-(\theta)$. -/
def partialThetaNeg (θ : ℝ) : ℝ := partialTheta P (-P.ε) θ
lemma partialThetaNeg_def (θ : ℝ) : partialThetaNeg P θ = partialTheta P (-P.ε) θ := by rfl
private lemma partialTheta_const_on {s : Set ℝ} (hs : Convex ℝ s) (habs : ∀ y ∈ s, P.ε ≤ |y|)
    {a x : ℝ} (ha : a ∈ s) (hx : x ∈ s) (θ : ℝ) : partialTheta P x θ = partialTheta P a θ := by
  have hd : ∀ y ∈ s, HasDerivWithinAt (fun u ↦ partialTheta P u θ) 0 s y := fun y hy ↦ by
    have h := (hasDerivAt_partialTheta_left P y θ).hasDerivWithinAt (s := s)
    rwa [mixedDeriv_eq_zero_of_abs_ge P θ (habs y hy)] at h
  simpa [sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ ↦ (norm_zero (E := ℝ)).le : ∀ _ ∈ s, ‖(0 : ℝ)‖ ≤ (0 : ℝ)) ha hx
theorem partialTheta_eq_pos {x : ℝ} (θ : ℝ) (hx : P.ε ≤ x) :
    partialTheta P x θ = partialThetaPos P θ :=
  partialTheta_const_on P (convex_Ici P.ε) (fun _ hy ↦ le_trans hy (le_abs_self _)) le_rfl hx θ
theorem partialTheta_eq_neg {x : ℝ} (θ : ℝ) (hx : x ≤ -P.ε) :
    partialTheta P x θ = partialThetaNeg P θ :=
  partialTheta_const_on P (convex_Iic (-P.ε)) (fun y hy ↦ by
    rw [abs_of_nonpos (hy.trans (by linarith [P.ε_pos]))]; linarith [show y ≤ -P.ε from hy])
    le_rfl hx θ
theorem partialThetaNeg_le_partialTheta (x θ : ℝ) : partialThetaNeg P θ ≤ partialTheta P x θ := by
  rcases le_total x (-P.ε) with hx | hx
  · rw [partialTheta_eq_neg P θ hx]
  · exact monotone_partialTheta_left P θ hx
theorem partialTheta_le_partialThetaPos (x θ : ℝ) : partialTheta P x θ ≤ partialThetaPos P θ := by
  rcases le_total P.ε x with hx | hx
  · rw [partialTheta_eq_pos P θ hx]
  · exact monotone_partialTheta_left P θ hx
@[simp] theorem partialThetaNeg_neg (θ : ℝ) : partialThetaNeg P (-θ) = -partialThetaPos P θ := by
  simp [partialThetaNeg_def, partialThetaPos_def]
@[simp] theorem partialThetaPos_neg (θ : ℝ) : partialThetaPos P (-θ) = -partialThetaNeg P θ := by
  simpa [partialThetaPos_def, partialThetaNeg_def] using partialTheta_neg P (-P.ε) θ
theorem contDiff_partialThetaPos : ContDiff ℝ 1 (partialThetaPos P) :=
  contDiff_partialTheta_right P P.ε
theorem contDiff_partialThetaNeg : ContDiff ℝ 1 (partialThetaNeg P) :=
  contDiff_partialTheta_right P (-P.ε)
/-- Two-body scattering shift $\varphi(\theta) = \psi_\theta^+(\theta) - \psi_\theta^-(\theta)$. -/
def scatteringShift (θ : ℝ) : ℝ := partialThetaPos P θ - partialThetaNeg P θ
lemma scatteringShift_def (θ : ℝ) :
    scatteringShift P θ = partialThetaPos P θ - partialThetaNeg P θ := by rfl
theorem scatteringShift_nonneg (θ : ℝ) : 0 ≤ scatteringShift P θ :=
  sub_nonneg.2 ((partialThetaNeg_le_partialTheta P P.ε θ).trans
    (le_of_eq (partialTheta_eq_pos P θ le_rfl)))
@[simp] theorem scatteringShift_neg (θ : ℝ) : scatteringShift P (-θ) = scatteringShift P θ := by
  simp [scatteringShift_def]; ring
theorem contDiff_scatteringShift : ContDiff ℝ 1 (scatteringShift P) :=
  (contDiff_partialThetaPos P).sub (contDiff_partialThetaNeg P)
private lemma mixedDeriv_eq_zero_of_notMem_Icc {x : ℝ} (θ : ℝ) (hx : x ∉ Icc (-P.ε) P.ε) :
    mixedDeriv P x θ = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx; refine mixedDeriv_eq_zero_of_abs_ge P θ ?_
  rcases hx with hlt | hgt
  · exact (abs_of_neg (hlt.trans (by linarith [P.ε_pos]))).symm ▸ (by linarith)
  · exact le_trans hgt.le (le_abs_self x)
theorem integrable_mixedDeriv (θ : ℝ) : Integrable (fun x ↦ mixedDeriv P x θ) :=
  ((continuous_mixedDeriv_left P θ).continuousOn.integrableOn_Icc (a := -P.ε)
    (b := P.ε)).integrable_of_forall_notMem_eq_zero fun _ hx ↦
    mixedDeriv_eq_zero_of_notMem_Icc P θ hx
theorem scatteringShift_eq_integral (θ : ℝ) : scatteringShift P θ = ∫ x : ℝ, mixedDeriv P x θ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_partialTheta_left P x θ)
    ((continuous_mixedDeriv_left P θ).intervalIntegrable (-P.ε) P.ε)
  rw [scatteringShift_def, partialThetaPos_def, partialThetaNeg_def, ← hftc,
    intervalIntegral.integral_of_le (by linarith [P.ε_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
    mixedDeriv_eq_zero_of_notMem_Icc P θ hx
/-- For `X ≥ P.ε`, the two-body scattering shift equals `ψ_θ(X, θ) - ψ_θ(-X, θ)`
(`\eqref{defphioverview}`). -/
theorem scatteringShift_eq_partialTheta_sub_of_ge {X : ℝ} (hX : P.ε ≤ X) (θ : ℝ) :
    scatteringShift P θ = partialTheta P X θ - partialTheta P (-X) θ := by
  rw [scatteringShift_def, partialTheta_eq_pos P θ hX, partialTheta_eq_neg P θ (neg_le_neg hX)]
/-- For `X > P.ε`, the two-body scattering shift equals `ψ_θ(X, θ) - ψ_θ(-X, θ)`
(`\eqref{defphioverview}`). -/
theorem scatteringShift_eq_partialTheta_sub_of_gt {X : ℝ} (hX : P.ε < X) (θ : ℝ) :
    scatteringShift P θ = partialTheta P X θ - partialTheta P (-X) θ :=
  scatteringShift_eq_partialTheta_sub_of_ge P hX.le θ
end BethePotentialAPI
namespace BethePotential
/-- The trivial zero Bethe potential ($\psi = 0$) corresponding to free particles. -/
def zero (ε : ℝ) (hε : 0 < ε) : BethePotential where
  ψ := 0; ε := ε; ε_pos := hε; contDiff_ψ := contDiff_const; mixed_nonneg _ _ := by simp
  even_neg _ _ := rfl; deriv_x_eq_zero _ _ _ := by simp
@[simp] lemma zero_ψ (ε : ℝ) (hε : 0 < ε) : (zero ε hε).ψ = 0 := by rfl
@[simp] lemma partialX_zero (ε : ℝ) (hε : 0 < ε) (x θ : ℝ) : partialX (zero ε hε) x θ = 0 := by
  simp [partialX_def]
@[simp] lemma partialTheta_zero (ε : ℝ) (hε : 0 < ε) (x θ : ℝ) :
    partialTheta (zero ε hε) x θ = 0 := by simp [partialTheta_def]
@[simp] lemma mixedDeriv_zero (ε : ℝ) (hε : 0 < ε) (x θ : ℝ) :
    mixedDeriv (zero ε hε) x θ = 0 := by simp [mixedDeriv_def]
@[simp] lemma scatteringShift_zero (ε : ℝ) (hε : 0 < ε) (θ : ℝ) :
    scatteringShift (zero ε hε) θ = 0 := by
  simp [scatteringShift_def, partialThetaPos_def, partialThetaNeg_def]
/-- Non-negative rescaling $c \psi$ of a Bethe potential ($c \ge 0$). -/
def scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) : BethePotential where
  ψ z := c * P.ψ z; ε := P.ε; ε_pos := P.ε_pos; contDiff_ψ := contDiff_const.mul P.contDiff_ψ
  mixed_nonneg x θ := by
    rw [show (fun x' ↦ deriv (fun θ' ↦ c * P.ψ (x', θ')) θ) = fun x' ↦ c * partialTheta P x' θ from
      funext fun x' ↦ ((hasDerivAt_partialTheta_right P x' θ).const_mul c).deriv,
      ((hasDerivAt_partialTheta_left P x θ).const_mul c).deriv]
    exact mul_nonneg hc (mixedDeriv_nonneg P x θ)
  even_neg x θ := by simp [P.even_neg]
  deriv_x_eq_zero x θ hx := by
    rw [((hasDerivAt_partialX_left P x θ).const_mul c).deriv,
      partialX_eq_zero_of_abs_ge P θ hx, mul_zero]
@[simp] lemma scale_ψ (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (z : ℝ × ℝ) :
    (P.scale hc).ψ z = c * P.ψ z := by rfl
@[simp] lemma scale_ε (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) : (P.scale hc).ε = P.ε := by rfl
@[simp] lemma partialX_scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (x θ : ℝ) :
    partialX (P.scale hc) x θ = c * partialX P x θ :=
  ((hasDerivAt_partialX_left P x θ).const_mul c).deriv
@[simp] lemma partialTheta_scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (x θ : ℝ) :
    partialTheta (P.scale hc) x θ = c * partialTheta P x θ :=
  ((hasDerivAt_partialTheta_right P x θ).const_mul c).deriv
@[simp] lemma mixedDeriv_scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (x θ : ℝ) :
    mixedDeriv (P.scale hc) x θ = c * mixedDeriv P x θ := by
  rw [mixedDeriv_def, show (fun x' ↦ partialTheta (P.scale hc) x' θ) =
    fun x' ↦ c * partialTheta P x' θ from funext fun x' ↦ partialTheta_scale P hc x' θ]
  exact ((hasDerivAt_partialTheta_left P x θ).const_mul c).deriv
@[simp] lemma scatteringShift_scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) :
    scatteringShift (P.scale hc) θ = c * scatteringShift P θ := by
  simp only [scatteringShift_def, partialThetaPos_def, partialThetaNeg_def, scale_ε,
    partialTheta_scale]; ring
private abbrev shiftBump (ε t : ℝ) : ℝ := expNegInvGlue (ε - t) * expNegInvGlue (ε + t)
private lemma contDiff_shiftBump (ε : ℝ) : ContDiff ℝ ∞ (shiftBump ε) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id))
private lemma shiftBump_nonneg (ε t : ℝ) : 0 ≤ shiftBump ε t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
private lemma shiftBump_neg (ε t : ℝ) : shiftBump ε (-t) = shiftBump ε t := by
  simp [shiftBump, sub_eq_add_neg]; ring
private lemma shiftBump_eq_zero_of_abs_ge {ε t : ℝ} (ht : ε ≤ |t|) : shiftBump ε t = 0 := by
  rcases le_total 0 t with h0 | h0 <;> [rw [abs_of_nonneg h0] at ht; rw [abs_of_nonpos h0] at ht]
  · simp [shiftBump, expNegInvGlue.zero_of_nonpos (by linarith : ε - t ≤ 0)]
  · simp [shiftBump, expNegInvGlue.zero_of_nonpos (by linarith : ε + t ≤ 0)]
private lemma shiftBump_eq_exp_of_abs_lt {ε t : ℝ} (ht : |t| < ε) :
    shiftBump ε t = Real.exp (-1 / (ε - t) - 1 / (ε + t)) := by
  have h1 : 0 < ε - t := sub_pos.2 (abs_lt.1 ht).2
  have h2 : 0 < ε + t := by linarith [(abs_lt.1 ht).1]
  simp only [shiftBump, expNegInvGlue, not_le.2 h1, not_le.2 h2, ↓reduceIte, ← Real.exp_add]
  congr 1; ring
private lemma contDiff_intervalIntegral_succ {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (a : ℝ) : ContDiff ℝ (n + 1 : ℕ) (fun x ↦ ∫ t in a..x, f t) := by
  have hd : ∀ x, HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f x) x := fun x ↦
    (hf.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [show deriv (fun u ↦ ∫ t in a..u, f t) = f from funext fun x ↦ (hd x).deriv]
private lemma shiftIntegral_pos {ε : ℝ} (hε : 0 < ε) : 0 < ∫ t in (0 : ℝ)..ε, shiftBump ε t :=
  intervalIntegral.integral_pos hε (contDiff_shiftBump ε).continuous.continuousOn
    (fun t _ ↦ shiftBump_nonneg ε t) ⟨0, ⟨le_rfl, hε.le⟩, by
      simpa [shiftBump] using mul_pos (expNegInvGlue.pos_of_pos hε) (expNegInvGlue.pos_of_pos hε)⟩
private lemma shiftIntegral_eq_of_ge {ε x : ℝ} (hx : ε ≤ x) :
    (∫ t in (0 : ℝ)..x, shiftBump ε t) = ∫ t in (0 : ℝ)..ε, shiftBump ε t := by
  have hc := (contDiff_shiftBump ε).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 ε) (hc.intervalIntegrable (μ := volume) ε x)
  rw [show (∫ t in ε..x, shiftBump ε t) = 0 by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
      shiftBump_eq_zero_of_abs_ge ((uIcc_of_le hx ▸ ht).1.trans (le_abs_self t)),
      intervalIntegral.integral_zero], add_zero] at hadd; exact hadd.symm
private lemma intervalIntegral_neg_of_even {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) (x : ℝ) :
    (∫ t in (0 : ℝ)..(-x), f t) = -(∫ t in (0 : ℝ)..x, f t) := by
  have h := intervalIntegral.integral_comp_neg f (a := 0) (b := x)
  simp only [neg_zero] at h; rw [intervalIntegral.integral_symm (-x) 0, ← h,
    intervalIntegral.integral_congr (g := f) fun t _ ↦ hf t]
/-- Explicit realization of any $C^1$, non-negative, even scattering shift $\varphi$ as a
`BethePotential` of finite spatial range $\varepsilon > 0$. -/
def ofScatteringShift (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 1 φ) (hφ_nn : ∀ θ, 0 ≤ φ θ)
    (hφ_even : ∀ θ, φ (-θ) = φ θ) (ε : ℝ) (hε : 0 < ε) : BethePotential where
  ψ z := (∫ u in (0 : ℝ)..z.2, φ u) *
    ((2 * ∫ t in (0 : ℝ)..ε, expNegInvGlue (ε - t) * expNegInvGlue (ε + t))⁻¹ *
      ∫ t in (0 : ℝ)..z.1, expNegInvGlue (ε - t) * expNegInvGlue (ε + t))
  ε := ε; ε_pos := hε
  contDiff_ψ := by
    exact ((contDiff_intervalIntegral_succ (n := 1) hφ_cd 0).comp contDiff_snd).mul
      (contDiff_const.mul ((contDiff_intervalIntegral_succ (n := 1)
        ((contDiff_shiftBump ε).of_le (by simp)) 0).comp contDiff_fst))
  mixed_nonneg := by
    intro x θ; let c := (2 * ∫ t in (0 : ℝ)..ε, shiftBump ε t)⁻¹
    have hθ : (fun x' ↦ deriv (fun θ' ↦ (∫ u in (0 : ℝ)..θ', φ u) *
        (c * ∫ t in (0 : ℝ)..x', shiftBump ε t)) θ) =
        fun x' ↦ φ θ * (c * ∫ t in (0 : ℝ)..x', shiftBump ε t) := funext fun x' ↦
      (((hφ_cd.continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt).mul_const _).deriv
    rw [hθ, ((((contDiff_shiftBump ε).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul
      c).const_mul (φ θ)).deriv]
    exact mul_nonneg (hφ_nn θ) (mul_nonneg (inv_nonneg.2 (by positivity [shiftIntegral_pos hε]))
      (shiftBump_nonneg ε x))
  even_neg := by
    intro x θ; rw [intervalIntegral_neg_of_even hφ_even θ,
      intervalIntegral_neg_of_even (shiftBump_neg ε) x]; ring
  deriv_x_eq_zero := by
    intro x θ hx; let c := (2 * ∫ t in (0 : ℝ)..ε, shiftBump ε t)⁻¹
    rw [((((contDiff_shiftBump ε).continuous.integral_hasStrictDerivAt 0
      x).hasDerivAt.const_mul c).const_mul (∫ u in (0 : ℝ)..θ, φ u)).deriv,
      shiftBump_eq_zero_of_abs_ge hx, mul_zero, mul_zero]
theorem ofScatteringShift_apply_eq_piecewise (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ θ, 0 ≤ φ θ) (hφ_even : ∀ θ, φ (-θ) = φ θ) {ε : ℝ} (hε : 0 < ε) (x θ : ℝ) :
    (ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε).ψ (x, θ) = (∫ u in (0 : ℝ)..θ, φ u) *
      if |x| < ε then (∫ t in (0 : ℝ)..x, Real.exp (-1 / (ε - t) - 1 / (ε + t))) /
        (2 * ∫ t in (0 : ℝ)..ε, Real.exp (-1 / (ε - t) - 1 / (ε + t)))
      else (1 / 2 : ℝ) * Real.sign x := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ ε := ae_iff.2 (by simp)
  have hIε : (∫ t in (0 : ℝ)..ε, shiftBump ε t) =
      ∫ t in (0 : ℝ)..ε, Real.exp (-1 / (ε - t) - 1 / (ε + t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with t hne ht; rw [uIoc_of_le hε.le, mem_Ioc] at ht
    exact shiftBump_eq_exp_of_abs_lt (abs_lt.2 ⟨by linarith [ht.1, hε], lt_of_le_of_ne ht.2 hne⟩)
  have hIpos := shiftIntegral_pos hε; dsimp [ofScatteringShift]; congr 1
  split_ifs with hlt
  · have hIx : (∫ t in (0 : ℝ)..x, shiftBump ε t) =
        ∫ t in (0 : ℝ)..x, Real.exp (-1 / (ε - t) - 1 / (ε + t)) :=
      intervalIntegral.integral_congr fun t ht ↦ shiftBump_eq_exp_of_abs_lt
        (lt_of_le_of_lt (by rcases le_total 0 x with hx | hx <;>
          [rw [uIcc_of_le hx] at ht; rw [uIcc_of_ge hx] at ht] <;>
          [rw [abs_of_nonneg hx, abs_of_nonneg ht.1]; rw [abs_of_nonpos hx, abs_of_nonpos ht.2]] <;>
          linarith [ht.1, ht.2]) hlt)
    change ((2 * ∫ t in (0 : ℝ)..ε, shiftBump ε t)⁻¹ * ∫ t in (0 : ℝ)..x, shiftBump ε t) = _
    rw [hIx, hIε, div_eq_inv_mul, mul_comm]
  · rw [not_lt] at hlt
    change ((2 * ∫ t in (0 : ℝ)..ε, shiftBump ε t)⁻¹ * ∫ t in (0 : ℝ)..x, shiftBump ε t) = _
    rcases le_total 0 x with hx | hx
    · have hge : ε ≤ x := by simpa [abs_of_nonneg hx] using hlt
      rw [shiftIntegral_eq_of_ge hge, Real.sign_of_pos (lt_of_lt_of_le hε hge)]
      field_simp [hIpos.ne']
    · have hle : x ≤ -ε := by have := (abs_of_nonpos hx) ▸ hlt; linarith
      have heq : (∫ t in (0 : ℝ)..x, shiftBump ε t) = -(∫ t in (0 : ℝ)..ε, shiftBump ε t) := by
        have h1 := intervalIntegral_neg_of_even (shiftBump_neg ε) (-x)
        rw [neg_neg] at h1; rw [h1, shiftIntegral_eq_of_ge (by linarith)]
      rw [heq, Real.sign_of_neg (by linarith)]; field_simp [hIpos.ne']
@[simp] theorem scatteringShift_ofScatteringShift (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_nn : ∀ θ, 0 ≤ φ θ) (hφ_even : ∀ θ, φ (-θ) = φ θ) (ε : ℝ) (hε : 0 < ε) :
    scatteringShift (ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε) = φ := by
  ext θ; have hIpos := shiftIntegral_pos hε; let P0 := ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε
  let c := (2 * ∫ t in (0 : ℝ)..ε, shiftBump ε t)⁻¹
  have hd : ∀ x', HasDerivAt (fun θ' ↦ P0.ψ (x', θ'))
      (φ θ * (c * ∫ t in (0 : ℝ)..x', shiftBump ε t)) θ := fun x' ↦
    ((hφ_cd.continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt).mul_const
      (c * ∫ t in (0 : ℝ)..x', shiftBump ε t)
  have hpos : partialThetaPos P0 θ = (1 / 2 : ℝ) * φ θ := by
    rw [partialThetaPos_def, partialTheta_def, show P0.ε = ε from rfl, (hd ε).deriv]
    dsimp [c]; field_simp [hIpos.ne']
  have hneg : partialThetaNeg P0 θ = -(1 / 2 : ℝ) * φ θ := by
    rw [partialThetaNeg_def, partialTheta_def, show P0.ε = ε from rfl, (hd (-ε)).deriv,
      intervalIntegral_neg_of_even (shiftBump_neg ε) ε]; dsimp [c]; field_simp [hIpos.ne']
  change partialThetaPos P0 θ - partialThetaNeg P0 θ = φ θ; rw [hpos, hneg]; ring
end BethePotential

/-! ### 2. Phase Space, Forward Maps, Generating Function, and Gaudin Matrix -/

/-- The $N$-particle configuration and momentum space $\mathbb{R}^N = \ell^2(\mathrm{Fin}\ N)$. -/
abbrev V (N : ℕ) := EuclideanSpace ℝ (Fin N)
section MapsAndGaudin
variable {N : ℕ}
private abbrev projV (i : Fin N) : V N →L[ℝ] ℝ := EuclideanSpace.proj i
private lemma contDiff_pairDiff (i j : Fin N) :
    ContDiff ℝ 2 (fun z : V N × V N ↦ (z.1 i - z.1 j, z.2 i - z.2 j)) :=
  (((projV i).contDiff.comp contDiff_fst).sub ((projV j).contDiff.comp contDiff_fst)).prodMk
    (((projV i).contDiff.comp contDiff_snd).sub ((projV j).contDiff.comp contDiff_snd))
/-- Forward asymptotic-position map $y_i(x, \theta) = x_i + \sum_{j \neq i} \psi_\theta(x_i - x_j,
\theta_i - \theta_j)$. -/
def cbaY (P : BethePotential) (x θ : V N) : V N :=
  WithLp.toLp 2 fun i ↦ x i + ∑ j ∈ Finset.univ.erase i, partialTheta P (x i - x j) (θ i - θ j)
lemma cbaY_def (P : BethePotential) : cbaY (N := N) P = fun x θ ↦ WithLp.toLp 2 fun i ↦
    x i + ∑ j ∈ Finset.univ.erase i, partialTheta P (x i - x j) (θ i - θ j) := by rfl
@[simp, grind =] lemma cbaY_apply (P : BethePotential) (x θ : V N) (i : Fin N) :
    cbaY P x θ i = x i + ∑ j ∈ Finset.univ.erase i, partialTheta P (x i - x j) (θ i - θ j) := by
  rfl
/-- Forward physical-momentum map $p_i(x, \theta) = \theta_i + \sum_{j \neq i} \psi_x(x_i - x_j,
\theta_i - \theta_j)$. -/
def cbaP (P : BethePotential) (x θ : V N) : V N :=
  WithLp.toLp 2 fun i ↦ θ i + ∑ j ∈ Finset.univ.erase i, partialX P (x i - x j) (θ i - θ j)
lemma cbaP_def (P : BethePotential) : cbaP (N := N) P = fun x θ ↦ WithLp.toLp 2 fun i ↦
    θ i + ∑ j ∈ Finset.univ.erase i, partialX P (x i - x j) (θ i - θ j) := by rfl
@[simp, grind =] lemma cbaP_apply (P : BethePotential) (x θ : V N) (i : Fin N) :
    cbaP P x θ i = θ i + ∑ j ∈ Finset.univ.erase i, partialX P (x i - x j) (θ i - θ j) := by rfl
theorem contDiff_cbaY (P : BethePotential) : ContDiff ℝ 1 (fun z : V N × V N ↦ cbaY P z.1 z.2) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦
    ((projV i).contDiff.comp contDiff_fst).add (ContDiff.sum fun j _ ↦
      (contDiff_partialTheta P).comp ((contDiff_pairDiff i j).of_le (by norm_num))))
theorem contDiff_cbaP (P : BethePotential) : ContDiff ℝ 1 (fun z : V N × V N ↦ cbaP P z.1 z.2) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦
    ((projV i).contDiff.comp contDiff_snd).add (ContDiff.sum fun j _ ↦
      (contDiff_partialX P).comp ((contDiff_pairDiff i j).of_le (by norm_num))))
/-- Mixed generating function $\Phi(x, \theta) = \sum_i x_i \theta_i + \frac{1}{2} \sum_{i \neq j}
\psi(x_i - x_j, \theta_i - \theta_j)$. -/
def generatingPhi (P : BethePotential) (x θ : V N) : ℝ := ∑ i : Fin N, x i * θ i +
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.ψ (x i - x j, θ i - θ j)
lemma generatingPhi_def (P : BethePotential) : generatingPhi (N := N) P = fun x θ ↦
    ∑ i : Fin N, x i * θ i +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.ψ (x i - x j, θ i - θ j) := by rfl
@[grind =] lemma generatingPhi_apply (P : BethePotential) (x θ : V N) :
    generatingPhi P x θ = ∑ i : Fin N, x i * θ i +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.ψ (x i - x j, θ i - θ j) := by
  rfl
theorem contDiff_generatingPhi (P : BethePotential) :
    ContDiff ℝ 2 (fun z : V N × V N ↦ generatingPhi P z.1 z.2) :=
  (ContDiff.sum fun i _ ↦ ((projV i).contDiff.comp contDiff_fst).mul
    ((projV i).contDiff.comp contDiff_snd)).add (contDiff_const.mul
      (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ P.contDiff_ψ.comp (contDiff_pairDiff i j)))
private lemma sum_erase_eq_sum_univ_of_diag_zero {f : Fin N → Fin N → ℝ} (hf : ∀ i, f i i = 0) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i : Fin N, ∑ j : Fin N, f i j :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i), hf i, zero_add]
private lemma sum_skew_inner_eq {g : Fin N → Fin N → ℝ} (hg : ∀ i j, g j i = -g i j) (v : V N) :
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j * (v i - v j) =
      ∑ i : Fin N, v i * ∑ j ∈ Finset.univ.erase i, g i j := by
  have hdiag : ∀ i, g i i = 0 := fun i ↦ by linarith [hg i i]
  have h1 := sum_erase_eq_sum_univ_of_diag_zero (f := fun i j ↦ g i j * (v i - v j))
    fun i ↦ by simp [hdiag i]
  have h2 := sum_erase_eq_sum_univ_of_diag_zero (f := fun i j ↦ v i * g i j)
    fun i ↦ by simp [hdiag i]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, v j * g i j = -∑ i : Fin N, ∑ j : Fin N, v i * g i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hg i j, mul_neg]
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, g i j * (v i - v j) =
      ∑ i : Fin N, ∑ j : Fin N, v i * g i j - ∑ i : Fin N, ∑ j : Fin N, v j * g i j := by
    simp_rw [mul_sub, mul_comm (g _ _), Finset.sum_sub_distrib]
  have hS : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j * (v i - v j) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, v i * g i j := by linarith
  rw [hS]; simp_rw [← Finset.mul_sum]; ring
theorem hasFDerivAt_generatingPhi_right (P : BethePotential) (x θ : V N) :
    HasFDerivAt (fun θ' ↦ generatingPhi P x θ') (innerSL ℝ (cbaY P x θ)) θ := by
  have hd1 : HasFDerivAt (fun θ' : V N ↦ ∑ i : Fin N, x i * θ' i) (∑ i : Fin N, x i • projV i) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ (projV i).hasFDerivAt.const_mul (x i)
  have hd2 : HasFDerivAt
      (fun θ' : V N ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.ψ (x i - x j, θ' i - θ' j))
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        partialTheta P (x i - x j) (θ i - θ j) • (projV i - projV j)) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((hasFDerivAt_ψ P (x i - x j) (θ i - θ j)).comp θ ((hasFDerivAt_const (x i - x j) θ).prodMk
        ((projV i).hasFDerivAt.fun_sub (projV j).hasFDerivAt))).congr_fderiv
        (by ext v; simp [smul_eq_mul])
  refine (hd1.add (hd2.const_mul (1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, sum_apply, sub_apply, projV, EuclideanSpace.coe_proj,
    smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hskew := sum_skew_inner_eq (g := fun i j ↦ partialTheta P (x i - x j) (θ i - θ j))
    (fun i j ↦ by simpa [neg_sub] using partialTheta_neg P (x i - x j) (θ i - θ j)) v
  have hrhs : ∑ i : Fin N, v i * cbaY P x θ i = ∑ i : Fin N, x i * v i +
      ∑ i : Fin N, v i * ∑ j ∈ Finset.univ.erase i, partialTheta P (x i - x j) (θ i - θ j) := by
    simp_rw [cbaY_apply, mul_add, Finset.sum_add_distrib, mul_comm (v _) (x _)]
  linarith
@[simp] theorem gradient_generatingPhi_right (P : BethePotential) (x θ : V N) :
    ∇ (fun θ' ↦ generatingPhi P x θ') θ = cbaY P x θ := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_generatingPhi_right P x θ using 1; ext v
  simp [InnerProductSpace.toDual_apply_apply]
theorem hasFDerivAt_generatingPhi_left (P : BethePotential) (x θ : V N) :
    HasFDerivAt (fun x' ↦ generatingPhi P x' θ) (innerSL ℝ (cbaP P x θ)) x := by
  have hd1 : HasFDerivAt (fun x' : V N ↦ ∑ i : Fin N, x' i * θ i) (∑ i : Fin N, θ i • projV i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (projV i).hasFDerivAt.mul_const (θ i)
  have hd2 : HasFDerivAt
      (fun x' : V N ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.ψ (x' i - x' j, θ i - θ j))
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        partialX P (x i - x j) (θ i - θ j) • (projV i - projV j)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((hasFDerivAt_ψ P (x i - x j) (θ i - θ j)).comp x
        (((projV i).hasFDerivAt.fun_sub (projV j).hasFDerivAt).prodMk
          (hasFDerivAt_const (θ i - θ j) x))).congr_fderiv (by ext v; simp [smul_eq_mul])
  refine (hd1.add (hd2.const_mul (1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, sum_apply, sub_apply, projV, EuclideanSpace.coe_proj,
    smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hskew := sum_skew_inner_eq (g := fun i j ↦ partialX P (x i - x j) (θ i - θ j))
    (fun i j ↦ by simpa [neg_sub] using partialX_neg P (x i - x j) (θ i - θ j)) v
  have hrhs : ∑ i : Fin N, v i * cbaP P x θ i = ∑ i : Fin N, θ i * v i +
      ∑ i : Fin N, v i * ∑ j ∈ Finset.univ.erase i, partialX P (x i - x j) (θ i - θ j) := by
    simp_rw [cbaP_apply, mul_add, Finset.sum_add_distrib, mul_comm (v _) (θ _)]
  linarith
@[simp] theorem gradient_generatingPhi_left (P : BethePotential) (x θ : V N) :
    ∇ (fun x' ↦ generatingPhi P x' θ) x = cbaP P x θ := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_generatingPhi_left P x θ using 1; ext v
  simp [InnerProductSpace.toDual_apply_apply]
/-- Particle-relabelling action of $\sigma \in S_N$ on $V_N$: $(x_\sigma)_i = x_{\sigma(i)}$. -/
def permV (σ : Equiv.Perm (Fin N)) (x : V N) : V N := WithLp.toLp 2 fun i ↦ x (σ i)
lemma permV_def (σ : Equiv.Perm (Fin N)) (x : V N) :
    permV σ x = WithLp.toLp 2 fun i ↦ x (σ i) := by rfl
@[simp, grind =] lemma permV_apply (σ : Equiv.Perm (Fin N)) (x : V N) (i : Fin N) :
    permV σ x i = x (σ i) := by rfl
@[simp] lemma permV_one (x : V N) : permV (1 : Equiv.Perm (Fin N)) x = x := by ext i; simp
lemma permV_mul (σ τ : Equiv.Perm (Fin N)) (x : V N) :
    permV (σ * τ) x = permV τ (permV σ x) := by ext i; simp
private lemma sum_erase_perm {σ : Equiv.Perm (Fin N)} (i : Fin N) (f : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f (σ j) = ∑ k ∈ Finset.univ.erase (σ i), f k :=
  Finset.sum_equiv σ (fun j ↦ by simp [σ.injective.eq_iff]) (fun _ _ ↦ rfl)
@[simp] theorem cbaY_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x θ : V N) :
    cbaY P (permV σ x) (permV σ θ) = permV σ (cbaY P x θ) := by
  ext i; simp only [cbaY_apply, permV_apply]; congr 1
  exact sum_erase_perm i fun k ↦ partialTheta P (x (σ i) - x k) (θ (σ i) - θ k)
@[simp] theorem cbaP_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x θ : V N) :
    cbaP P (permV σ x) (permV σ θ) = permV σ (cbaP P x θ) := by
  ext i; simp only [cbaP_apply, permV_apply]; congr 1
  exact sum_erase_perm i fun k ↦ partialX P (x (σ i) - x k) (θ (σ i) - θ k)
@[simp] theorem generatingPhi_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x θ : V N) :
    generatingPhi P (permV σ x) (permV σ θ) = generatingPhi P x θ := by
  simp only [generatingPhi_apply, permV_apply]
  rw [Equiv.sum_comp σ fun i ↦ x i * θ i]; congr 2
  simp_rw [fun i ↦ sum_erase_perm (σ := σ) i fun k ↦ P.ψ (x (σ i) - x k, θ (σ i) - θ k)]
  exact Equiv.sum_comp σ fun i ↦ ∑ k ∈ Finset.univ.erase i, P.ψ (x i - x k, θ i - θ k)
/-- The Gaudin matrix $\Gamma_{ij}(x, \theta)$. -/
def gaudinMatrix (P : BethePotential) (x θ : V N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + ∑ k ∈ Finset.univ.erase i, mixedDeriv P (x i - x k) (θ i - θ k)
    else -mixedDeriv P (x i - x j) (θ i - θ j)
lemma gaudinMatrix_def (P : BethePotential) (x θ : V N) : gaudinMatrix P x θ = Matrix.of fun i j ↦
    if i = j then 1 + ∑ k ∈ Finset.univ.erase i, mixedDeriv P (x i - x k) (θ i - θ k)
    else -mixedDeriv P (x i - x j) (θ i - θ j) := by rfl
@[simp, grind =] lemma gaudinMatrix_apply (P : BethePotential) (x θ : V N) (i j : Fin N) :
    gaudinMatrix P x θ i j =
      if i = j then 1 + ∑ k ∈ Finset.univ.erase i, mixedDeriv P (x i - x k) (θ i - θ k)
      else -mixedDeriv P (x i - x j) (θ i - θ j) := by rfl
/-- The Gaudin operator $\Gamma(x, \theta) : V_N \to_L V_N$. -/
def gaudinLin (P : BethePotential) (x θ : V N) : V N →L[ℝ] V N :=
  (Matrix.toEuclideanLin (gaudinMatrix P x θ)).toContinuousLinearMap
lemma gaudinLin_def (P : BethePotential) (x θ : V N) :
    gaudinLin P x θ = (Matrix.toEuclideanLin (gaudinMatrix P x θ)).toContinuousLinearMap := by rfl
@[simp, grind =] theorem gaudinLin_apply (P : BethePotential) (x θ v : V N) (i : Fin N) :
    gaudinLin P x θ v i =
      v i + ∑ j ∈ Finset.univ.erase i, mixedDeriv P (x i - x j) (θ i - θ j) * (v i - v j) := by
  have h0 : gaudinLin P x θ v i = ∑ j : Fin N, gaudinMatrix P x θ i j * v j := rfl
  rw [h0, ← Finset.add_sum_erase Finset.univ (fun j ↦ gaudinMatrix P x θ i j * v j)
    (Finset.mem_univ i), gaudinMatrix_apply, ite_eq_left rfl]
  have hsum : ∑ j ∈ Finset.univ.erase i, gaudinMatrix P x θ i j * v j =
      -∑ j ∈ Finset.univ.erase i, mixedDeriv P (x i - x j) (θ i - θ j) * v j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm, neg_mul]
  rw [hsum, add_mul, one_mul, Finset.sum_mul, add_assoc]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring
theorem gaudinMatrix_isSymm (P : BethePotential) (x θ : V N) : (gaudinMatrix P x θ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, gaudinMatrix_apply, gaudinMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have hm : mixedDeriv P (x j - x i) (θ j - θ i) = mixedDeriv P (x i - x j) (θ i - θ j) := by
      simpa [neg_sub] using mixedDeriv_neg P (x i - x j) (θ i - θ j)
    simp [h, Ne.symm h, hm]
theorem gaudinMatrix_isHermitian (P : BethePotential) (x θ : V N) :
    (gaudinMatrix P x θ).IsHermitian :=
  (Matrix.isHermitian_iff_isSymm).2 (gaudinMatrix_isSymm P x θ)
theorem gaudinLin_isSymmetric (P : BethePotential) (x θ : V N) :
    ((gaudinLin P x θ : V N →L[ℝ] V N) : V N →ₗ[ℝ] V N).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.2 (gaudinMatrix_isHermitian P x θ)
/-- Uniform coercivity of the Gaudin operator: $\|v\|^2 \le \langle v, \Gamma(x, \theta) v \rangle$.
-/
theorem inner_gaudinLin_ge_norm_sq (P : BethePotential) (x θ v : V N) :
    ‖v‖ ^ 2 ≤ ⟪v, gaudinLin P x θ v⟫_ℝ := by
  have hinner : ⟪v, gaudinLin P x θ v⟫_ℝ = ‖v‖ ^ 2 + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      mixedDeriv P (x i - x j) (θ i - θ j) * v i * (v i - v j) := by
    rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]; simp_rw [RCLike.inner_apply, conj_trivial,
      gaudinLin_apply, add_mul, Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs, ← sq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 := sum_erase_eq_sum_univ_of_diag_zero
    (f := fun i j ↦ mixedDeriv P (x i - x j) (θ i - θ j) * v i * (v i - v j)) fun i ↦ by simp
  have hswap : ∑ i : Fin N, ∑ j : Fin N,
      mixedDeriv P (x i - x j) (θ i - θ j) * v i * (v i - v j) = -∑ i : Fin N, ∑ j : Fin N,
        mixedDeriv P (x i - x j) (θ i - θ j) * v j * (v i - v j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show mixedDeriv P (x j - x i) (θ j - θ i) = mixedDeriv P (x i - x j) (θ i - θ j) from
          by simpa [neg_sub] using mixedDeriv_neg P (x i - x j) (θ i - θ j)]; ring
  have hsq : ∑ i : Fin N, ∑ j : Fin N, mixedDeriv P (x i - x j) (θ i - θ j) * (v i - v j) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, mixedDeriv P (x i - x j) (θ i - θ j) * v i * (v i - v j) -
      ∑ i : Fin N, ∑ j : Fin N, mixedDeriv P (x i - x j) (θ i - θ j) * v j * (v i - v j) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      mixedDeriv P (x i - x j) (θ i - θ j) * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mixedDeriv_nonneg P (x i - x j) (θ i - θ j)) (sq_nonneg (v i - v j))
  linarith
theorem gaudinMatrix_posDef (P : BethePotential) (x θ : V N) : (gaudinMatrix P x θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gaudinMatrix_isHermitian P x θ) fun v hv ↦ ?_
  let u : V N := WithLp.toLp 2 v
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 fun h ↦ hv (congrArg WithLp.ofLp h))
  have hinner : star v ⬝ᵥ Matrix.mulVec (gaudinMatrix P x θ) v = ⟪u, gaudinLin P x θ u⟫_ℝ := by
    simp only [u, star_trivial, dotProduct, gaudinLin_def, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]; exact hpos.trans_le (inner_gaudinLin_ge_norm_sq P x θ u)
theorem one_le_det_gaudinMatrix (P : BethePotential) (x θ : V N) :
    1 ≤ (gaudinMatrix P x θ).det := by
  have hH := gaudinMatrix_isHermitian P x θ; rw [hH.det_eq_prod_eigenvalues]
  have hprod : ∀ s : Finset (Fin N), (∀ i ∈ s, (1 : ℝ) ≤ hH.eigenvalues i) →
      1 ≤ ∏ i ∈ s, hH.eigenvalues i := fun s hs ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]; exact one_le_mul_of_one_le_of_one_le
        (hs a (Finset.mem_insert_self _ _)) (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  refine hprod Finset.univ fun i _ ↦ ?_
  have hge := inner_gaudinLin_ge_norm_sq P x θ (hH.eigenvectorBasis i)
  have hinner : ⟪hH.eigenvectorBasis i, gaudinLin P x θ (hH.eigenvectorBasis i)⟫_ℝ =
      hH.eigenvalues i := by
    rw [hH.eigenvalues_eq i]; simp only [star_trivial, RCLike.re_to_real, dotProduct, gaudinLin_def,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow, hinner] at hge; exact hge
/-- The Gaudin operator as a continuous linear equivalence $V_N \simeq_L V_N$ with
$\|\Gamma(x, \theta)^{-1}\| \le 1$. -/
def gaudinEquiv (P : BethePotential) (x θ : V N) : V N ≃L[ℝ] V N :=
  have hinj : Function.Injective (gaudinLin P x θ : V N →ₗ[ℝ] V N) :=
    LinearMap.ker_eq_bot.1 (Submodule.eq_bot_iff _ |>.2 fun v hv ↦ by
      have hsq : ‖v‖ ^ 2 ≤ ⟪v, gaudinLin P x θ v⟫_ℝ := inner_gaudinLin_ge_norm_sq P x θ v
      have hv0 : gaudinLin P x θ v = 0 := LinearMap.mem_ker.1 hv
      rw [hv0, inner_zero_right] at hsq
      exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖v‖, norm_nonneg v]))
  (LinearEquiv.ofBijective (gaudinLin P x θ : V N →ₗ[ℝ] V N)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
@[simp] lemma coe_gaudinEquiv (P : BethePotential) (x θ : V N) :
    (gaudinEquiv P x θ : V N →L[ℝ] V N) = gaudinLin P x θ := ContinuousLinearMap.ext fun _ ↦ rfl
@[simp] lemma gaudinEquiv_apply (P : BethePotential) (x θ v : V N) :
    gaudinEquiv P x θ v = gaudinLin P x θ v := by rfl
theorem norm_gaudinEquiv_symm_le_one (P : BethePotential) (x θ : V N) :
    ‖((gaudinEquiv P x θ).symm : V N →L[ℝ] V N)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  set v := (gaudinEquiv P x θ).symm w
  have hle : ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := (inner_gaudinLin_ge_norm_sq P x θ v).trans
    ((gaudinEquiv P x θ).apply_symm_apply w ▸ real_inner_le_norm v w)
  rw [one_mul]; change ‖v‖ ≤ ‖w‖; rcases eq_or_ne ‖v‖ 0 with h0 | hne
  · rw [h0]; exact norm_nonneg w
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hne.symm; nlinarith
theorem hasFDerivAt_cbaY_left (P : BethePotential) (x θ : V N) :
    HasFDerivAt (fun x' ↦ cbaY P x' θ) (gaudinLin P x θ) x := by
  have hpi : HasFDerivAt (fun x' i ↦ cbaY P x' θ i)
      (ContinuousLinearMap.pi fun i ↦ (projV i).comp (gaudinLin P x θ)) x := by
    rw [hasFDerivAt_pi]; intro i
    have hd2 : HasFDerivAt (fun x' : V N ↦
        ∑ j ∈ Finset.univ.erase i, partialTheta P (x' i - x' j) (θ i - θ j))
        (∑ j ∈ Finset.univ.erase i,
          mixedDeriv P (x i - x j) (θ i - θ j) • (projV i - projV j)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        have h1 := (hasDerivAt_partialTheta_left P (x i - x j) (θ i - θ j)).comp_hasFDerivAt x
          ((projV i).hasFDerivAt.fun_sub (projV j).hasFDerivAt)
        convert h1 using 1; ext v; simp
    exact ((projV i).hasFDerivAt.add hd2).congr_fderiv (by ext v; simp [gaudinLin_apply])
  exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp x hpi).congr_fderiv
    (by ext v i; simp)
theorem fderiv_cbaY_left (P : BethePotential) (x θ : V N) :
    fderiv ℝ (fun x' ↦ cbaY P x' θ) x = gaudinLin P x θ := (hasFDerivAt_cbaY_left P x θ).fderiv
theorem hasFDerivAt_cbaP_right (P : BethePotential) (x θ : V N) :
    HasFDerivAt (fun θ' ↦ cbaP P x θ') (gaudinLin P x θ) θ := by
  have hpi : HasFDerivAt (fun θ' i ↦ cbaP P x θ' i)
      (ContinuousLinearMap.pi fun i ↦ (projV i).comp (gaudinLin P x θ)) θ := by
    rw [hasFDerivAt_pi]; intro i
    have hd2 : HasFDerivAt (fun θ' : V N ↦
        ∑ j ∈ Finset.univ.erase i, partialX P (x i - x j) (θ' i - θ' j))
        (∑ j ∈ Finset.univ.erase i,
          mixedDeriv P (x i - x j) (θ i - θ j) • (projV i - projV j)) θ :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        have h1 := (hasDerivAt_partialX_right P (x i - x j) (θ i - θ j)).comp_hasFDerivAt θ
          ((projV i).hasFDerivAt.fun_sub (projV j).hasFDerivAt)
        convert h1 using 1; ext v; simp
    exact ((projV i).hasFDerivAt.add hd2).congr_fderiv (by ext v; simp [gaudinLin_apply])
  exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp θ hpi).congr_fderiv
    (by ext v i; simp)
theorem fderiv_cbaP_right (P : BethePotential) (x θ : V N) :
    fderiv ℝ (fun θ' ↦ cbaP P x θ') θ = gaudinLin P x θ := (hasFDerivAt_cbaP_right P x θ).fderiv
end MapsAndGaudin
end Papers.arxiv_2312_14855
