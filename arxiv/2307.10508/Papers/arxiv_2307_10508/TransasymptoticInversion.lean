module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10508.TransasymptoticTauSeries

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Logarithmic Inversion and Quantitative Sectorial Residuals (`arXiv:2307.10508`, §§5.2 & 6.2)

Formalizes the logarithmic inversion of the transasymptotic pole and zero equations in
Sections 5.2 and 6.2 (`main.tex` lines 613–679) of Lustri, Aniceto, VandenHeuvel, and McCue
(`arXiv:2307.10508`) under standard Lean axioms:
- Quadrant-1 and Quadrant-2 pole/zero index parameters `poleParam` (`\eqref{eq:r-poles}`),
  `poleParamQ2`, `zeroParam` (`\eqref{eq:r-zeros}`), and `zeroParamQ2`.
- Asymptotic $\xi^2$-inversions `poleXiSqAsymp` (`\eqref{e:poleloc}`), `zeroXiSqAsymp` (repaired
  `\eqref{e:zeroloc}`), and `zeroXiSqLiteral`, together with the leading rays
  `leadingSingularityLoc` (`\eqref{eq.poleleading}`, `\eqref{eq.zeroleading}`) and Quadrant-1/2
  asymptotic locations `poleXiAsympQ1`, `poleXiAsympQ2`, `zeroXiAsympQ1`, `zeroXiAsympQ2`.
- Exact exponential-phase bridges (`exp_poleLogResidual_Q1`, `exp_poleLogResidual_Q2`,
  `exp_zeroLogResidual_Q1`, `exp_zeroLogResidual_Q2`) and quantitative sectorial residual bounds
  (`exists_norm_zeroLogResidual_le`, `exists_norm_poleLogResidual_le`).

## Formalization Notes

None (the counterexample for literal `\eqref{e:zeroloc}` applied to `zeroXiSqLiteral` lives in
`Papers.arxiv_2307_10508.LeadingSingularityAsymptotics`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

section LogarithmicInversion

/-- Quadrant-1 pole parameter $r_{\mathrm{p}}(M) = \log\sigma + (2M + 1)\pi\mathrm{i}$. -/
def poleParam (σ : ℂ) (M : ℤ) : ℂ :=
  Complex.log σ + (2 * (M : ℂ) + 1) * (Real.pi : ℂ) * Complex.I
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleParam`. -/
theorem poleParam_def (σ : ℂ) : poleParam σ =
    fun M : ℤ ↦ Complex.log σ + (2 * (M : ℂ) + 1) * (Real.pi : ℂ) * Complex.I := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleParam`. -/
@[simp, grind =] theorem poleParam_apply (σ : ℂ) (M : ℤ) :
    poleParam σ M = Complex.log σ + (2 * (M : ℂ) + 1) * (Real.pi : ℂ) * Complex.I := by rfl

/-- Quadrant-2 pole index parameter $r_{\mathrm{p}}^{(2)}(M) = \log\sigma + 2M\pi\mathrm{i}$. -/
def poleParamQ2 (σ : ℂ) (M : ℤ) : ℂ := Complex.log σ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleParamQ2`. -/
theorem poleParamQ2_def (σ : ℂ) :
    poleParamQ2 σ = fun M : ℤ ↦ Complex.log σ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleParamQ2`. -/
@[simp, grind =] theorem poleParamQ2_apply (σ : ℂ) (M : ℤ) :
    poleParamQ2 σ M = Complex.log σ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by rfl

/-- Quadrant-1 zero parameter $r_{\mathrm{z}}(M) = \log(2\sigma) + (2M - 1/2)\pi\mathrm{i}$. -/
def zeroParam (σ : ℂ) (M : ℤ) : ℂ :=
  Complex.log (2 * σ) + (2 * (M : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroParam`. -/
theorem zeroParam_def (σ : ℂ) : zeroParam σ =
    fun M : ℤ ↦ Complex.log (2 * σ) + (2 * (M : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroParam`. -/
@[simp, grind =] theorem zeroParam_apply (σ : ℂ) (M : ℤ) : zeroParam σ M =
    Complex.log (2 * σ) + (2 * (M : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I := by rfl

/-- Quadrant-2 zero parameter
$r_{\mathrm{z}}^{(2)}(M) = \log(2\sigma) + (2M + 1/2)\pi\mathrm{i}$. -/
def zeroParamQ2 (σ : ℂ) (M : ℤ) : ℂ :=
  Complex.log (2 * σ) + (2 * (M : ℂ) + 1 / 2) * (Real.pi : ℂ) * Complex.I
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroParamQ2`. -/
theorem zeroParamQ2_def (σ : ℂ) : zeroParamQ2 σ =
    fun M : ℤ ↦ Complex.log (2 * σ) + (2 * (M : ℂ) + 1 / 2) * (Real.pi : ℂ) * Complex.I := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroParamQ2`. -/
@[simp, grind =] theorem zeroParamQ2_apply (σ : ℂ) (M : ℤ) : zeroParamQ2 σ M =
    Complex.log (2 * σ) + (2 * (M : ℂ) + 1 / 2) * (Real.pi : ℂ) * Complex.I := by rfl

/-- Asymptotic pole $\xi^2$-inversion formula. -/
def poleXiSqAsymp (μ r : ℂ) : ℂ :=
  4 * μ * r - 2 * μ * alphaExp μ * Complex.log (4 * μ * r) +
    (alphaExp μ ^ 2 * μ * Complex.log (4 * μ * r) + poleTau1 μ) / r
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleXiSqAsymp`. -/
theorem poleXiSqAsymp_def (μ : ℂ) : poleXiSqAsymp μ = fun r : ℂ ↦
    4 * μ * r - 2 * μ * alphaExp μ * Complex.log (4 * μ * r) +
      (alphaExp μ ^ 2 * μ * Complex.log (4 * μ * r) + poleTau1 μ) / r := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleXiSqAsymp`. -/
@[simp, grind =] theorem poleXiSqAsymp_apply (μ r : ℂ) : poleXiSqAsymp μ r =
    4 * μ * r - 2 * μ * alphaExp μ * Complex.log (4 * μ * r) +
      (alphaExp μ ^ 2 * μ * Complex.log (4 * μ * r) + poleTau1 μ) / r := by rfl

/-- Repaired asymptotic zero $\xi^2$-inversion formula. -/
def zeroXiSqAsymp (μ r : ℂ) : ℂ := 4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroXiSqAsymp`. -/
theorem zeroXiSqAsymp_def (μ : ℂ) : zeroXiSqAsymp μ =
    fun r : ℂ ↦ 4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroXiSqAsymp`. -/
@[simp, grind =] theorem zeroXiSqAsymp_apply (μ r : ℂ) :
    zeroXiSqAsymp μ r = 4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r) := by rfl

/-- Literal un-repaired zero $\xi^2$-inversion formula with spurious constant shift. -/
def zeroXiSqLiteral (μ r : ℂ) : ℂ :=
  4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r) -
    6 * μ * (Real.pi : ℂ) * Complex.I + 4 * μ * (Real.log 2 : ℂ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroXiSqLiteral`. -/
theorem zeroXiSqLiteral_def (μ : ℂ) : zeroXiSqLiteral μ = fun r : ℂ ↦
    4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r) -
      6 * μ * (Real.pi : ℂ) * Complex.I + 4 * μ * (Real.log 2 : ℂ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroXiSqLiteral`. -/
@[simp, grind =] theorem zeroXiSqLiteral_apply (μ r : ℂ) : zeroXiSqLiteral μ r =
    4 * μ * r - 2 * (alphaExp μ - 2) * μ * Complex.log (4 * μ * r) -
      6 * μ * (Real.pi : ℂ) * Complex.I + 4 * μ * (Real.log 2 : ℂ) := by rfl

/-- Leading asymptotic singularity location $\pm\sqrt{8\mu\mathrm{i}M\pi}$. -/
def leadingSingularityLoc (μ : ℝ) (M : ℤ) : ℂ :=
  (if 0 ≤ M then (1 : ℂ) else -1) *
    (8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ)) ^ (1 / 2 : ℂ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.leadingSingularityLoc`. -/
theorem leadingSingularityLoc_def (μ : ℝ) : leadingSingularityLoc μ = fun M : ℤ ↦
    (if 0 ≤ M then (1 : ℂ) else -1) *
      (8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.leadingSingularityLoc`. -/
@[simp, grind =] theorem leadingSingularityLoc_apply (μ : ℝ) (M : ℤ) :
    leadingSingularityLoc μ M = (if 0 ≤ M then (1 : ℂ) else -1) *
      (8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) := by rfl

/-- Quadrant-1 asymptotic pole location $\xi_{\mathrm{p},1}(M)$ via `poleXiSqAsymp`. -/
def poleXiAsympQ1 (μ : ℝ) (M : ℤ) : ℂ :=
  (poleXiSqAsymp (μ : ℂ) (poleParam (exactSigma μ) M)) ^ (1 / 2 : ℂ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleXiAsympQ1`. -/
theorem poleXiAsympQ1_def (μ : ℝ) : poleXiAsympQ1 μ = fun M : ℤ ↦
    (poleXiSqAsymp (μ : ℂ) (poleParam (exactSigma μ) M)) ^ (1 / 2 : ℂ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleXiAsympQ1`. -/
@[simp, grind =] theorem poleXiAsympQ1_apply (μ : ℝ) (M : ℤ) : poleXiAsympQ1 μ M =
    (poleXiSqAsymp (μ : ℂ) (poleParam (exactSigma μ) M)) ^ (1 / 2 : ℂ) := by rfl

/-- Quadrant-2 asymptotic pole location $\xi_{\mathrm{p},2}(M)$ via `poleXiSqAsymp`. -/
def poleXiAsympQ2 (μ : ℝ) (M : ℤ) : ℂ :=
  -((poleXiSqAsymp (μ : ℂ) (poleParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ))
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleXiAsympQ2`. -/
theorem poleXiAsympQ2_def (μ : ℝ) : poleXiAsympQ2 μ = fun M : ℤ ↦
    -((poleXiSqAsymp (μ : ℂ) (poleParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ)) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleXiAsympQ2`. -/
@[simp, grind =] theorem poleXiAsympQ2_apply (μ : ℝ) (M : ℤ) : poleXiAsympQ2 μ M =
    -((poleXiSqAsymp (μ : ℂ) (poleParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ)) := by rfl

/-- Quadrant-1 asymptotic zero location $\xi_{\mathrm{z},1}(M)$ using repaired `zeroXiSqAsymp`. -/
def zeroXiAsympQ1 (μ : ℝ) (M : ℤ) : ℂ :=
  (zeroXiSqAsymp (μ : ℂ) (zeroParam (exactSigma μ) M)) ^ (1 / 2 : ℂ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroXiAsympQ1`. -/
theorem zeroXiAsympQ1_def (μ : ℝ) : zeroXiAsympQ1 μ = fun M : ℤ ↦
    (zeroXiSqAsymp (μ : ℂ) (zeroParam (exactSigma μ) M)) ^ (1 / 2 : ℂ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroXiAsympQ1`. -/
@[simp, grind =] theorem zeroXiAsympQ1_apply (μ : ℝ) (M : ℤ) : zeroXiAsympQ1 μ M =
    (zeroXiSqAsymp (μ : ℂ) (zeroParam (exactSigma μ) M)) ^ (1 / 2 : ℂ) := by rfl

/-- Quadrant-2 asymptotic zero location $\xi_{\mathrm{z},2}(M)$ using repaired `zeroXiSqAsymp`. -/
def zeroXiAsympQ2 (μ : ℝ) (M : ℤ) : ℂ :=
  -((zeroXiSqAsymp (μ : ℂ) (zeroParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ))
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroXiAsympQ2`. -/
theorem zeroXiAsympQ2_def (μ : ℝ) : zeroXiAsympQ2 μ = fun M : ℤ ↦
    -((zeroXiSqAsymp (μ : ℂ) (zeroParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ)) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroXiAsympQ2`. -/
@[simp, grind =] theorem zeroXiAsympQ2_apply (μ : ℝ) (M : ℤ) : zeroXiAsympQ2 μ M =
    -((zeroXiSqAsymp (μ : ℂ) (zeroParamQ2 (exactSigma μ) M)) ^ (1 / 2 : ℂ)) := by rfl

/-- Logarithmic pole-equation residual for $w = \xi^2$. -/
def poleLogResidual (μ r w : ℂ) : ℂ :=
  r - alphaExp μ / 2 * Complex.log w - w / (4 * μ) - Complex.log (1 - poleTau1 μ / w)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleLogResidual`. -/
theorem poleLogResidual_def (μ r : ℂ) : poleLogResidual μ r = fun w : ℂ ↦
    r - alphaExp μ / 2 * Complex.log w - w / (4 * μ) - Complex.log (1 - poleTau1 μ / w) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleLogResidual`. -/
@[simp, grind =] theorem poleLogResidual_apply (μ r w : ℂ) : poleLogResidual μ r w =
    r - alphaExp μ / 2 * Complex.log w - w / (4 * μ) - Complex.log (1 - poleTau1 μ / w) := by rfl

/-- Logarithmic zero-equation residual for $w = \xi^2$. -/
def zeroLogResidual (μ r w : ℂ) : ℂ := r - (alphaExp μ - 2) / 2 * Complex.log w - w / (4 * μ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroLogResidual`. -/
theorem zeroLogResidual_def (μ r : ℂ) : zeroLogResidual μ r =
    fun w : ℂ ↦ r - (alphaExp μ - 2) / 2 * Complex.log w - w / (4 * μ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroLogResidual`. -/
@[simp, grind =] theorem zeroLogResidual_apply (μ r w : ℂ) :
    zeroLogResidual μ r w = r - (alphaExp μ - 2) / 2 * Complex.log w - w / (4 * μ) := by rfl

/-- For $M > 0$ and $\mu > 0$, `leadingSingularityLoc μ M` lies on the Quadrant-1 anti-Stokes ray
$\arg \xi = \pi / 4$. -/
theorem arg_leadingSingularityLoc_pos {μ : ℝ} (hμ : 0 < μ) {M : ℤ} (hM : 0 < M) :
    (leadingSingularityLoc μ M).arg = Real.pi / 4 := by
  have hM0 : 0 ≤ M := hM.le
  set y : ℝ := 8 * μ * (M : ℝ) * Real.pi
  have hy : 0 < y := by dsimp only [y]; have : (0 : ℝ) < (M : ℝ) := Int.cast_pos.mpr hM; positivity
  have hw : 8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ) = (y : ℂ) * Complex.I := by
    dsimp only [y]; push_cast; ring
  have hne : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hlog : Complex.log ((y : ℂ) * Complex.I) =
      (Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le,
        Complex.norm_I, mul_one]; simp
    · rw [Complex.log_im, Complex.arg_real_mul Complex.I hy, Complex.arg_I]; simp
  rw [leadingSingularityLoc_apply]; simp only [hM0, ↓reduceIte, one_mul]
  rw [hw, Complex.cpow_def_of_ne_zero hne, hlog,
    show ((Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log y / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos (Real.log y / 2))
    (θ := Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- For $M < 0$ and $\mu > 0$, `leadingSingularityLoc μ M` lies on the Quadrant-2 anti-Stokes ray
$\arg \xi = 3\pi / 4$. -/
theorem arg_leadingSingularityLoc_neg {μ : ℝ} (hμ : 0 < μ) {M : ℤ} (hM : M < 0) :
    (leadingSingularityLoc μ M).arg = 3 * Real.pi / 4 := by
  have hM0 : ¬(0 ≤ M) := not_le.mpr hM
  set y : ℝ := 8 * μ * (-(M : ℝ)) * Real.pi
  have hy : 0 < y := by
    dsimp only [y]; have : 0 < -(M : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hM); positivity
  have hw : 8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ) = (y : ℂ) * (-Complex.I) := by
    dsimp only [y]; push_cast; ring
  have hne : (y : ℂ) * (-Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') (neg_ne_zero.mpr Complex.I_ne_zero)
  have hlog : Complex.log ((y : ℂ) * (-Complex.I)) =
      (Real.log y : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le,
        norm_neg, Complex.norm_I, mul_one]; simp
    · rw [Complex.log_im, Complex.arg_real_mul (-Complex.I) hy, Complex.arg_neg_I]; simp
  have htrig : -(Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) +
        Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
      Complex.cos ((3 * Real.pi / 4 : ℝ) : ℂ) +
        Complex.sin ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [leadingSingularityLoc_apply]; simp only [hM0, ↓reduceIte]
  rw [hw, Complex.cpow_def_of_ne_zero hne, hlog,
    show ((Real.log y : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log y / 2 : ℝ) : ℂ) + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, mul_left_comm (-1 : ℂ),
    neg_one_mul, htrig]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos (Real.log y / 2))
    (θ := 3 * Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **Quadrant-1 exponential-phase bridge for poles**: exponentiating `poleLogResidual` at
`poleParam σ M` recovers the exact exponential phase $\sigma\,\mathrm{e}^{\cdots}$. -/
theorem exp_poleLogResidual_Q1 {σ μ w : ℂ} (hσ : σ ≠ 0) (hu : 1 - poleTau1 μ / w ≠ 0) (M : ℤ) :
    -(1 - poleTau1 μ / w) * Complex.exp (poleLogResidual μ (poleParam σ M) w) =
      σ * Complex.exp (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) := by
  rw [poleLogResidual_apply, poleParam_apply,
    show Complex.log σ + (2 * (M : ℂ) + 1) * (Real.pi : ℂ) * Complex.I -
        alphaExp μ / 2 * Complex.log w - w / (4 * μ) - Complex.log (1 - poleTau1 μ / w) =
      Complex.log σ + ((M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I) +
        (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) + (-Complex.log (1 - poleTau1 μ / w)) by
      ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_log hσ,
    Complex.exp_int_mul_two_pi_mul_I M, Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_log hu]
  field_simp [hu]

/-- **Quadrant-2 exponential-phase bridge for poles**: exponentiating `poleLogResidual` at
`poleParamQ2 σ M` recovers the Quadrant-2 Stokes-shifted phase $-\sigma\,\mathrm{e}^{\cdots}$. -/
theorem exp_poleLogResidual_Q2 {σ μ w : ℂ} (hσ : σ ≠ 0) (hu : 1 - poleTau1 μ / w ≠ 0) (M : ℤ) :
    -(1 - poleTau1 μ / w) * Complex.exp (poleLogResidual μ (poleParamQ2 σ M) w) =
      -σ * Complex.exp (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) := by
  rw [poleLogResidual_apply, poleParamQ2_apply,
    show Complex.log σ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I -
        alphaExp μ / 2 * Complex.log w - w / (4 * μ) - Complex.log (1 - poleTau1 μ / w) =
      Complex.log σ + (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) + (-Complex.log (1 - poleTau1 μ / w)) by
      ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_log hσ,
    Complex.exp_int_mul_two_pi_mul_I M, Complex.exp_neg, Complex.exp_log hu]
  field_simp [hu]

/-- **Quadrant-1 exponential-phase bridge for zeros**: multiplying $\mathrm{zeroTau1}$ by
$\exp(\mathrm{zeroLogResidual})$ at `zeroParam σ M` recovers
$w \cdot \sigma \mathrm{e}^{\cdots}$. -/
theorem exp_zeroLogResidual_Q1 {σ μ w : ℂ} (hσ : σ ≠ 0) (hw : w ≠ 0) (M : ℤ) :
    zeroTau1 * Complex.exp (zeroLogResidual μ (zeroParam σ M) w) =
      w * (σ * Complex.exp (-alphaExp μ / 2 * Complex.log w - w / (4 * μ))) := by
  have h2σ : 2 * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
  rw [zeroLogResidual_apply, zeroParam_apply, zeroTau1_def,
    show Complex.log (2 * σ) + (2 * (M : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I -
        (alphaExp μ - 2) / 2 * Complex.log w - w / (4 * μ) =
      Complex.log (2 * σ) + ((M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
        (Real.pi / 2 : ℂ) * Complex.I) + Complex.log w +
        (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_log h2σ,
    Complex.exp_int_mul_two_pi_mul_I M, Complex.exp_pi_div_two_mul_I, Complex.exp_log hw]
  field_simp [Complex.I_ne_zero]

/-- **Quadrant-2 exponential-phase bridge for zeros**: multiplying $\mathrm{zeroTau1}$ by
$\exp(\mathrm{zeroLogResidual})$ at `zeroParamQ2 σ M` recovers
$w \cdot (-\sigma \mathrm{e}^{\cdots})$. -/
theorem exp_zeroLogResidual_Q2 {σ μ w : ℂ} (hσ : σ ≠ 0) (hw : w ≠ 0) (M : ℤ) :
    zeroTau1 * Complex.exp (zeroLogResidual μ (zeroParamQ2 σ M) w) =
      w * (-σ * Complex.exp (-alphaExp μ / 2 * Complex.log w - w / (4 * μ))) := by
  have h2σ : 2 * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
  rw [zeroLogResidual_apply, zeroParamQ2_apply, zeroTau1_def,
    show Complex.log (2 * σ) + (2 * (M : ℂ) + 1 / 2) * (Real.pi : ℂ) * Complex.I -
        (alphaExp μ - 2) / 2 * Complex.log w - w / (4 * μ) =
      Complex.log (2 * σ) + ((M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (Real.pi / 2 : ℂ) * Complex.I) + Complex.log w +
        (-alphaExp μ / 2 * Complex.log w - w / (4 * μ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_log h2σ,
    Complex.exp_int_mul_two_pi_mul_I M, Complex.exp_pi_div_two_mul_I, Complex.exp_log hw]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_one_add_ge {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) : 1 - c ≤ ‖1 + z‖ := by
  have htri := norm_add_le (1 + z) (-z)
  rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith

private lemma norm_log_one_add_sub_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  refine (Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz (by norm_num))).trans ?_
  have hinv : (1 - ‖z‖)⁻¹ / 2 ≤ 1 := by
    rw [div_le_one two_pos, inv_le_comm₀ (by linarith) two_pos]; linarith
  simpa only [mul_one, mul_div_assoc] using mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z‖)

private lemma abs_arg_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    |(1 + z).arg| ≤ (3 / 2 : ℝ) * ‖z‖ := by
  rw [← Complex.log_im]
  exact (Complex.abs_im_le_norm _).trans
    (Complex.norm_log_one_add_half_le_self (hz.trans (by norm_num)))

private lemma log_four_mul_mul_one_add {μ : ℝ} (hμ : 0 < μ) {r z : ℂ} (hr : r ≠ 0)
    (harg : |r.arg| ≤ 3 * Real.pi / 4) (hz : ‖z‖ ≤ 1 / 4) :
    Complex.log (4 * (μ : ℂ) * r * (1 + z)) =
      Complex.log (4 * (μ : ℂ) * r) + Complex.log (1 + z) := by
  have h4μr : 4 * (μ : ℂ) * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hμ.ne')) hr
  have h1z : 1 + z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_one_add_ge hz))
  rw [Complex.log_mul_eq_add_log_iff h4μr h1z,
    show 4 * (μ : ℂ) * r = ((4 * μ : ℝ) : ℂ) * r by push_cast; ring,
    Complex.arg_real_mul r (by positivity)]
  have hz_arg : |(1 + z).arg| ≤ 3 / 8 := (abs_arg_one_add_le hz).trans (by linarith)
  rw [abs_le] at harg hz_arg
  exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma real_log_div_le_two_div_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [div_le_div_iff₀ hx hs_pos]; nlinarith [real_log_le_two_sqrt hx, Real.sq_sqrt hx.le]

private lemma norm_log_four_mul_le {μ : ℝ} (hμ : 0 < μ) {r : ℂ} (hr : 2 ≤ ‖r‖) :
    ‖Complex.log (4 * (μ : ℂ) * r)‖ ≤
      (1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2) * Real.log ‖r‖ := by
  have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_two hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ‖r‖ := Real.log_le_log zero_lt_two hr
  have hnorm_eq : ‖4 * (μ : ℂ) * r‖ = 4 * μ * ‖r‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  have hre : ‖(Real.log ‖4 * (μ : ℂ) * r‖ : ℂ)‖ ≤ |Real.log (4 * μ)| + Real.log ‖r‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm_eq, Real.log_mul (by positivity) hr_pos.ne']
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl (abs_of_pos (lt_of_lt_of_le hlog2_pos hlog_ge)).le)
  have him : ‖((4 * (μ : ℂ) * r).arg : ℂ) * Complex.I‖ ≤ Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Complex.abs_arg_le_pi _
  have hconst : |Real.log (4 * μ)| + Real.pi ≤
      ((|Real.log (4 * μ)| + Real.pi) / Real.log 2) * Real.log ‖r‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have htri := norm_add_le (Real.log ‖4 * (μ : ℂ) * r‖ : ℂ)
    (((4 * (μ : ℂ) * r).arg : ℂ) * Complex.I)
  rw [Complex.log]; linarith

/-- **Quantitative sectorial inversion residual bound for zeros**: for $\mu > 0$, substituting
`zeroXiSqAsymp` into `zeroLogResidual` gives an $\mathcal{O}(\log \|r\| / \|r\|)$ residual on the
sector $|\arg r| \le 3\pi / 4$. -/
theorem exists_norm_zeroLogResidual_le {μ : ℝ} (hμ : 0 < μ) :
    ∃ C R : ℝ, 2 ≤ R ∧ 0 ≤ C ∧
      ∀ r : ℂ, R ≤ ‖r‖ → |r.arg| ≤ 3 * Real.pi / 4 →
        ‖zeroLogResidual (μ : ℂ) r (zeroXiSqAsymp (μ : ℂ) r)‖ ≤
          C * Real.log ‖r‖ / ‖r‖ := by
  set μc : ℂ := (μ : ℂ)
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  set Lc : ℝ := 1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2
  have hLc_pos : 0 < Lc := by have := Real.log_pos one_lt_two; dsimp only [Lc]; positivity
  set K₁ : ℝ := ‖(alphaExp μc - 2) / 2‖ * Lc
  set R : ℝ := max 2 ((8 * K₁ + 1) ^ 2)
  refine ⟨(3 / 2 : ℝ) * ‖(alphaExp μc - 2) / 2‖ * K₁, R, le_max_left _ _, by positivity,
    fun r hrR harg ↦ ?_⟩
  have hr2 : 2 ≤ ‖r‖ := (le_max_left _ _).trans hrR
  have hr_sq : (8 * K₁ + 1) ^ 2 ≤ ‖r‖ := (le_max_right _ _).trans hrR
  have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_two hr2
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr_pos
  set δ : ℂ := -((alphaExp μc - 2) / 2) * Complex.log (4 * μc * r) / r
  have hδ_le : ‖δ‖ ≤ K₁ * Real.log ‖r‖ / ‖r‖ := by
    have hL : ‖Complex.log (4 * μc * r)‖ ≤ Lc * Real.log ‖r‖ := norm_log_four_mul_le hμ hr2
    dsimp only [δ, K₁]; rw [norm_div, norm_mul, norm_neg]
    rw [show ‖(alphaExp μc - 2) / 2‖ * Lc * Real.log ‖r‖ =
        ‖(alphaExp μc - 2) / 2‖ * (Lc * Real.log ‖r‖) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (norm_nonneg ((alphaExp μc - 2) / 2))) hr_pos.le
  have hδ_q : ‖δ‖ ≤ 1 / 4 := by
    have hsqrt : 8 * K₁ + 1 ≤ Real.sqrt ‖r‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * K₁ + 1)]; exact Real.sqrt_le_sqrt hr_sq
    have hdiv : Real.log ‖r‖ / ‖r‖ ≤ 2 / (8 * K₁ + 1) :=
      (real_log_div_le_two_div_sqrt hr_pos).trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrt)
    refine hδ_le.trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ K₁)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hw_fac : zeroXiSqAsymp μc r = 4 * μc * r * (1 + δ) := by
    rw [zeroXiSqAsymp_apply]; dsimp only [δ]; field_simp [hr_ne]; ring
  have hres_eq : zeroLogResidual μc r (zeroXiSqAsymp μc r) =
      -((alphaExp μc - 2) / 2) * Complex.log (1 + δ) := by
    rw [zeroLogResidual_apply, hw_fac, log_four_mul_mul_one_add hμ hr_ne harg hδ_q, ← hw_fac,
      zeroXiSqAsymp_apply]
    field_simp [hμc]; ring
  rw [hres_eq, norm_mul, norm_neg]
  refine (mul_le_mul_of_nonneg_left
    (Complex.norm_log_one_add_half_le_self (hδ_q.trans (by norm_num))) (norm_nonneg _)).trans ?_
  have hstep := mul_le_mul_of_nonneg_left hδ_le
    (by positivity : 0 ≤ ‖(alphaExp μc - 2) / 2‖ * (3 / 2))
  linarith [show ‖(alphaExp μc - 2) / 2‖ * ((3 / 2 : ℝ) * ‖δ‖) =
      (‖(alphaExp μc - 2) / 2‖ * (3 / 2)) * ‖δ‖ by ring,
    show (‖(alphaExp μc - 2) / 2‖ * (3 / 2)) * (K₁ * Real.log ‖r‖ / ‖r‖) =
      (3 / 2 : ℝ) * ‖(alphaExp μc - 2) / 2‖ * K₁ * Real.log ‖r‖ / ‖r‖ by ring]

/-- **Quantitative sectorial inversion residual bound for poles**: for $\mu > 0$, substituting
`poleXiSqAsymp` into `poleLogResidual` cancels all $1$, $\log \|r\| / \|r\|$, and $\|r\|^{-1}$
terms, leaving an $\mathcal{O}((\log \|r\|)^2 / \|r\|^2)$ residual on $|\arg r| \le 3\pi / 4$. -/
theorem exists_norm_poleLogResidual_le {μ : ℝ} (hμ : 0 < μ) :
    ∃ C R : ℝ, 2 ≤ R ∧ 0 ≤ C ∧
      ∀ r : ℂ, R ≤ ‖r‖ → |r.arg| ≤ 3 * Real.pi / 4 →
        ‖poleLogResidual (μ : ℂ) r (poleXiSqAsymp (μ : ℂ) r)‖ ≤
          C * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
  set μc : ℂ := (μ : ℂ)
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  set α : ℂ := alphaExp μc
  set τ₁ : ℂ := poleTau1 μc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Lc : ℝ := 1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2
  have hLc_pos : 0 < Lc := by positivity
  set M₁ : ℝ := ‖α / 2‖ * Lc
  set M₂ : ℝ := (‖α ^ 2 * μc‖ * Lc + ‖τ₁‖ / Real.log 2) / (4 * μ)
  set Mδ : ℝ := M₁ + M₂
  set R : ℝ := max (max 2 (2 * ‖τ₁‖ / (3 * μ) + 1)) ((8 * Mδ + 1) ^ 2)
  set C : ℝ := ‖α / 2‖ * Mδ ^ 2 + ‖α / 2‖ * M₂ / Real.log 2 +
    (‖τ₁‖ / (3 * μ * Real.log 2)) ^ 2 + ‖τ₁‖ * Mδ / (3 * μ * Real.log 2)
  refine ⟨C, R, (le_max_left _ _).trans (le_max_left _ _), by positivity, fun r hrR harg ↦ ?_⟩
  have hr2 : 2 ≤ ‖r‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hrR
  have hr_τ : 2 * ‖τ₁‖ / (3 * μ) + 1 ≤ ‖r‖ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hrR
  have hr_sq : (8 * Mδ + 1) ^ 2 ≤ ‖r‖ := (le_max_right _ _).trans hrR
  have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_two hr2
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr_pos
  have hlog_ge : Real.log 2 ≤ Real.log ‖r‖ := Real.log_le_log zero_lt_two hr2
  have hlog_pos : 0 < Real.log ‖r‖ := lt_of_lt_of_le hlog2_pos hlog_ge
  have hone_le_log : 1 ≤ Real.log ‖r‖ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  set L : ℂ := Complex.log (4 * μc * r)
  have hL_le : ‖L‖ ≤ Lc * Real.log ‖r‖ := norm_log_four_mul_le hμ hr2
  set δ₁ : ℂ := -(α / 2) * L / r
  set δ₂ : ℂ := (α ^ 2 * μc * L + τ₁) / (4 * μc * r ^ 2)
  set δ : ℂ := δ₁ + δ₂
  have hδ₁_le : ‖δ₁‖ ≤ M₁ * Real.log ‖r‖ / ‖r‖ := by
    dsimp only [δ₁, M₁]; rw [norm_div, norm_mul, norm_neg, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_le (norm_nonneg (α / 2))) hr_pos.le
  have hδ₂_le : ‖δ₂‖ ≤ M₂ * Real.log ‖r‖ / ‖r‖ ^ 2 := by
    dsimp only [δ₂, M₂]
    rw [norm_div, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le, norm_pow, div_mul_eq_mul_div, div_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, add_mul]
    exact add_le_add
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL_le (norm_nonneg (α ^ 2 * μc)))
      (by
        have hτ1 := mul_le_mul_of_nonneg_right hone_le_log (norm_nonneg τ₁)
        rw [one_mul] at hτ1; exact hτ1.trans_eq (by ring))
  have hδ_le : ‖δ‖ ≤ Mδ * Real.log ‖r‖ / ‖r‖ := by
    have hδ₂_r : M₂ * Real.log ‖r‖ / ‖r‖ ^ 2 ≤ M₂ * Real.log ‖r‖ / ‖r‖ :=
      div_le_div_of_nonneg_left (by positivity) hr_pos (by nlinarith)
    exact (norm_add_le _ _).trans ((add_le_add hδ₁_le (hδ₂_le.trans hδ₂_r)).trans_eq
      (by dsimp only [Mδ]; ring))
  have hδ_q : ‖δ‖ ≤ 1 / 4 := by
    have hsqrt : 8 * Mδ + 1 ≤ Real.sqrt ‖r‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * Mδ + 1)]; exact Real.sqrt_le_sqrt hr_sq
    have hdiv : Real.log ‖r‖ / ‖r‖ ≤ 2 / (8 * Mδ + 1) :=
      (real_log_div_le_two_div_sqrt hr_pos).trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrt)
    refine hδ_le.trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Mδ)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  set w : ℂ := poleXiSqAsymp μc r
  have hw_fac : w = 4 * μc * r * (1 + δ) := by
    dsimp only [w, δ, δ₁, δ₂, α, τ₁, L]; rw [poleXiSqAsymp_apply]; field_simp [hμc, hr_ne]; ring
  have h1δ_ge : 3 / 4 ≤ ‖1 + δ‖ := by linarith [norm_one_add_ge hδ_q]
  have hw_ge : 3 * μ * ‖r‖ ≤ ‖w‖ := by
    rw [hw_fac, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le]
    linarith [mul_le_mul_of_nonneg_left h1δ_ge (by positivity : 0 ≤ 4 * μ * ‖r‖)]
  have hτw_le : ‖-τ₁ / w‖ ≤ ‖τ₁‖ / (3 * μ * ‖r‖) := by
    rw [norm_div, norm_neg]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hw_ge
  have hτw_half : ‖-τ₁ / w‖ ≤ 1 / 2 := by
    refine hτw_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hm := (div_le_iff₀ (by positivity : 0 < 3 * μ)).mp
      (by linarith : 2 * ‖τ₁‖ / (3 * μ) ≤ ‖r‖)
    linarith
  have hres_eq : poleLogResidual μc r w =
      (-(α / 2) * (Complex.log (1 + δ) - δ) - (α / 2) * δ₂) -
        ((Complex.log (1 + (-τ₁ / w)) - (-τ₁ / w)) + (τ₁ * δ / w)) := by
    rw [poleLogResidual_apply, hw_fac, log_four_mul_mul_one_add hμ hr_ne harg hδ_q, ← hw_fac,
      show 1 - poleTau1 μc / w = 1 + (-τ₁ / w) by dsimp only [τ₁]; ring]
    have h1δ_ne : 1 + δ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h1δ_ge)
    have h4 : τ₁ / (4 * μc * r) - τ₁ / w = τ₁ * δ / w := by
      rw [hw_fac]; field_simp [hμc, hr_ne, h1δ_ne]; ring
    have h3 : w / (4 * μc) = r - (α / 2) * L - (α / 2) * δ₁ + τ₁ / (4 * μc * r) := by
      rw [hw_fac]; dsimp only [δ, δ₁, δ₂]; field_simp [hμc, hr_ne]; ring
    rw [h3]; linear_combination -h4
  have hp1 : ‖-(α / 2) * (Complex.log (1 + δ) - δ)‖ ≤
      (‖α / 2‖ * Mδ ^ 2) * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
    rw [norm_mul, norm_neg]
    have hsq : ‖δ‖ ^ 2 ≤ Mδ ^ 2 * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hδ_le 2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (norm_log_one_add_sub_le_sq (hδ_q.trans (by norm_num)))
      (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans_eq (by ring))
  have hp2 : ‖(α / 2) * δ₂‖ ≤ (‖α / 2‖ * M₂ / Real.log 2) * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
    rw [norm_mul]
    have h2 : M₂ * Real.log ‖r‖ / ‖r‖ ^ 2 ≤
        (M₂ / Real.log 2) * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hone_le_log
        (by positivity : 0 ≤ M₂ * Real.log ‖r‖ / ‖r‖ ^ 2)
      rw [mul_one] at hm; exact hm.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hδ₂_le (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
  have hp3 : ‖Complex.log (1 + (-τ₁ / w)) - (-τ₁ / w)‖ ≤
      (‖τ₁‖ / (3 * μ * Real.log 2)) ^ 2 * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
    have hsq1 : ‖-τ₁ / w‖ ^ 2 ≤ (‖τ₁‖ / (3 * μ)) ^ 2 / ‖r‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hτw_le 2).trans_eq (by ring)
    have hlog_sq : 1 ≤ (Real.log ‖r‖ / Real.log 2) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hone_le_log 2
    have hsq2 : (‖τ₁‖ / (3 * μ)) ^ 2 / ‖r‖ ^ 2 ≤
        (‖τ₁‖ / (3 * μ * Real.log 2)) ^ 2 * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog_sq
        (by positivity : 0 ≤ (‖τ₁‖ / (3 * μ)) ^ 2 / ‖r‖ ^ 2)
      rw [mul_one] at hm; exact hm.trans_eq (by ring)
    exact (norm_log_one_add_sub_le_sq hτw_half).trans (hsq1.trans hsq2)
  have hp4 : ‖τ₁ * δ / w‖ ≤
      (‖τ₁‖ * Mδ / (3 * μ * Real.log 2)) * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2 := by
    rw [norm_div, norm_mul, show ‖τ₁‖ * ‖δ‖ / ‖w‖ = (‖τ₁‖ / ‖w‖) * ‖δ‖ by ring]
    have htw : ‖τ₁‖ / ‖w‖ ≤ ‖τ₁‖ / (3 * μ * ‖r‖) := by
      simpa only [norm_div, norm_neg] using hτw_le
    have hmul1 : (‖τ₁‖ / ‖w‖) * ‖δ‖ ≤ (‖τ₁‖ * Mδ / (3 * μ)) * Real.log ‖r‖ / ‖r‖ ^ 2 :=
      (mul_le_mul htw hδ_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hmul2 := mul_le_mul_of_nonneg_left hone_le_log
      (by positivity : 0 ≤ (‖τ₁‖ * Mδ / (3 * μ)) * Real.log ‖r‖ / ‖r‖ ^ 2)
    rw [mul_one] at hmul2; exact hmul1.trans (hmul2.trans_eq (by ring))
  change ‖poleLogResidual μc r w‖ ≤ C * (Real.log ‖r‖) ^ 2 / ‖r‖ ^ 2
  rw [hres_eq]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))).trans ?_
  exact (add_le_add (add_le_add hp1 hp2) (add_le_add hp3 hp4)).trans_eq (by dsimp only [C]; ring)

end LogarithmicInversion

end Papers.arxiv_2307_10508

end
