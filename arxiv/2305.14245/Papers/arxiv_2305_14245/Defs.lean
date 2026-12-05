module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Asymmetric Resetting in Heterogeneous Environments

Core definitions and API lemmas for the one-dimensional Brownian search process with
piecewise-constant stochastic resetting and dichotomous quenched target disorder.

## Main declarations

- `heaviside`, `resetRate`, `invLengthScale`, `dimensionlessRate`, `stationaryState`:
  piecewise-constant resetting profile and non-equilibrium stationary state.
- `mgfPlusOrigin`, `mgfMinusOrigin`, `mgfEnsembleOrigin`, `mgfPlusRight`, `mgfPlusLeft`,
  `mgfPlusSpatial`, `zetaDenom`: Laplace-transformed first passage time distribution.
- `mfptPlus`, `mfptMinus`, `secondMomentPlus`, `secondMomentMinus`, `mfptEnsemble`,
  `secondMomentEnsemble`, `varianceEnsemble`, `stdEnsemble`, `mfptHomogeneous`,
  `stdHomogeneous`: first two moments and standard deviation of the first passage time.
- `mfptSymm`, `mfptAnti`, `optimalHomogeneousRate`, `nearHalfLinearCoeff`,
  `nearHalfSecondOrderCoeff`, `smallDisorderAlphaPlus`, `smallDisorderAlphaMinus`:
  symmetric/antisymmetric decomposition and asymptotic optimal resetting rates.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Sections 2–4
  and Appendices A–E.

## Formalization Notes

- In Appendix C (`ap:uni-pole`, lines 570–576), the assertion that $\lim_{s \to (-\alpha_-^2)^+}
  \phi_+^{-1}(s|0) = -\infty$ and $\partial_s \phi_+^{-1}(s|0) > 0$ for all
  $(\alpha_+, \alpha_-)$ fails when $\alpha_-^2 - \alpha_+^2 > \pi^2$ (counterexample
  $\alpha_+ = 1, \alpha_- = 5$ in `PolesAndMoments.lean`), but holds for all
  $0 < \alpha_- \le \alpha_+$.
- In Appendix E (`ap:asymp-MFPT`, line 700), substituting
  $\widetilde{\alpha}_+ \sim 2 W_0(3^{1/4}/\sqrt{p})$ into
  $-4\sqrt{3} e^{-\widetilde{\alpha}_+}$ yields $s_+^* \sim -p (\ln p)^2$ rather than
  $-4\sqrt{3} p (\ln p)^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

/-- Heaviside step function $\Theta(x)$, equal to $1$ for $x > 0$ and $0$ for $x \le 0$. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

@[simp]
theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside, hx]

@[simp]
theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  simp [heaviside, hx]

/-- Piecewise-constant resetting rate $r(x) = r_+ \Theta(x - x_r) + r_- \Theta(x_r - x)$. -/
def resetRate (rPlus rMinus xr x : ℝ) : ℝ :=
  rPlus * heaviside (x - xr) + rMinus * heaviside (xr - x)

theorem resetRate_def (rPlus rMinus xr x : ℝ) :
    resetRate rPlus rMinus xr x = rPlus * heaviside (x - xr) + rMinus * heaviside (xr - x) := by
  rfl

@[simp]
theorem resetRate_of_gt {rPlus rMinus xr x : ℝ} (hx : xr < x) :
    resetRate rPlus rMinus xr x = rPlus := by
  simp [resetRate, sub_pos.mpr hx, sub_nonpos.mpr hx.le]

@[simp]
theorem resetRate_of_lt {rPlus rMinus xr x : ℝ} (hx : x < xr) :
    resetRate rPlus rMinus xr x = rMinus := by
  simp [resetRate, sub_nonpos.mpr hx.le, sub_pos.mpr hx]

@[simp]
theorem resetRate_self (rPlus rMinus xr : ℝ) :
    resetRate rPlus rMinus xr xr = 0 := by
  simp [resetRate]

/-- Inverse diffusive resetting length scale $\alpha = \sqrt{r / D}$. -/
def invLengthScale (D r : ℝ) : ℝ :=
  Real.sqrt (r / D)

theorem invLengthScale_def (D r : ℝ) :
    invLengthScale D r = Real.sqrt (r / D) := by
  rfl

@[simp]
theorem invLengthScale_sq {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) :
    invLengthScale D r ^ 2 = r / D :=
  Real.sq_sqrt (div_nonneg hr hD.le)

/-- Dimensionless piecewise-constant inverse length scale
$\alpha(x) = \alpha_+ \Theta(x) + \alpha_- \Theta(-x)$. -/
def dimensionlessRate (αPlus αMinus x : ℝ) : ℝ :=
  αPlus * heaviside x + αMinus * heaviside (-x)

theorem dimensionlessRate_def (αPlus αMinus x : ℝ) :
    dimensionlessRate αPlus αMinus x = αPlus * heaviside x + αMinus * heaviside (-x) := by
  rfl

@[simp]
theorem dimensionlessRate_of_pos {αPlus αMinus x : ℝ} (hx : 0 < x) :
    dimensionlessRate αPlus αMinus x = αPlus := by
  simp [dimensionlessRate, hx, Left.neg_nonpos_iff.mpr hx.le]

@[simp]
theorem dimensionlessRate_of_neg {αPlus αMinus x : ℝ} (hx : x < 0) :
    dimensionlessRate αPlus αMinus x = αMinus := by
  simp [dimensionlessRate, hx.le, Left.neg_pos_iff.mpr hx]

/-- Non-equilibrium stationary density $P_s(x)$ for free diffusion with asymmetric resetting
around $x_r$, defined continuously at $x = x_r$ by the one-sided limit
$\frac{\alpha_+ \alpha_-}{\alpha_+ + \alpha_-}$. -/
def stationaryState (αPlus αMinus xr x : ℝ) : ℝ :=
  (αPlus * αMinus / (αPlus + αMinus)) *
    if xr ≤ x then Real.exp (-αPlus * (x - xr)) else Real.exp (αMinus * (x - xr))

theorem stationaryState_def (αPlus αMinus xr x : ℝ) :
    stationaryState αPlus αMinus xr x =
      (αPlus * αMinus / (αPlus + αMinus)) *
        if xr ≤ x then Real.exp (-αPlus * (x - xr)) else Real.exp (αMinus * (x - xr)) := by
  rfl

@[simp]
theorem stationaryState_of_ge {αPlus αMinus xr x : ℝ} (hx : xr ≤ x) :
    stationaryState αPlus αMinus xr x =
      (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (-αPlus * (x - xr)) := by
  simp [stationaryState, hx]

@[simp]
theorem stationaryState_of_lt {αPlus αMinus xr x : ℝ} (hx : x < xr) :
    stationaryState αPlus αMinus xr x =
      (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (αMinus * (x - xr)) := by
  simp [stationaryState, not_le.mpr hx]

/-- Moment generating function $\phi_+(s \mid 0)$ of the quenched first passage time to $x_T = +1$
starting from the resetting point $x_0 = 0$. -/
def mgfPlusOrigin (αPlus αMinus s : ℝ) : ℝ :=
  ((αPlus ^ 2 + s * Real.cosh (Real.sqrt (s + αPlus ^ 2))) / (s + αPlus ^ 2) +
    (s * Real.sinh (Real.sqrt (s + αPlus ^ 2))) /
      (Real.sqrt (s + αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2)))⁻¹

theorem mgfPlusOrigin_def (αPlus αMinus s : ℝ) :
    mgfPlusOrigin αPlus αMinus s =
      ((αPlus ^ 2 + s * Real.cosh (Real.sqrt (s + αPlus ^ 2))) / (s + αPlus ^ 2) +
        (s * Real.sinh (Real.sqrt (s + αPlus ^ 2))) /
          (Real.sqrt (s + αPlus ^ 2) * Real.sqrt (s + αMinus ^ 2)))⁻¹ := by
  rfl

/-- Moment generating function $\phi_-(s \mid 0)$ for the left target $x_T = -1$, obtained from
$\phi_+(s \mid 0)$ by exchanging $\alpha_+ \leftrightarrow \alpha_-$. -/
def mgfMinusOrigin (αPlus αMinus s : ℝ) : ℝ :=
  mgfPlusOrigin αMinus αPlus s

@[simp]
theorem mgfMinusOrigin_apply (αPlus αMinus s : ℝ) :
    mgfMinusOrigin αPlus αMinus s = mgfPlusOrigin αMinus αPlus s := by
  rfl

/-- Disorder-averaged moment generating function
$\phi(s \mid 0) = p\,\phi_+(s \mid 0) + (1 - p)\,\phi_-(s \mid 0)$. -/
def mgfEnsembleOrigin (p αPlus αMinus s : ℝ) : ℝ :=
  p * mgfPlusOrigin αPlus αMinus s + (1 - p) * mgfMinusOrigin αPlus αMinus s

@[simp]
theorem mgfEnsembleOrigin_apply (p αPlus αMinus s : ℝ) :
    mgfEnsembleOrigin p αPlus αMinus s =
      p * mgfPlusOrigin αPlus αMinus s + (1 - p) * mgfPlusOrigin αMinus αPlus s := by
  rfl

/-- Right-branch spatial moment generating function $\phi_+^{(R)}(s \mid x_0)$ ($x_0 \ge 0$)
with $\lambda_\pm = \sqrt{s + \alpha_\pm^2}$. -/
def mgfPlusRight (αPlus αMinus s x₀ : ℝ) : ℝ :=
  let lp := Real.sqrt (s + αPlus ^ 2)
  let lm := Real.sqrt (s + αMinus ^ 2)
  let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
  mgfPlusOrigin αPlus αMinus s +
    s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)) / denom

theorem mgfPlusRight_def (αPlus αMinus s x₀ : ℝ) :
    mgfPlusRight αPlus αMinus s x₀ =
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
      mgfPlusOrigin αPlus αMinus s +
        s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)) / denom := by
  rfl

/-- Left-branch spatial moment generating function $\phi_+^{(L)}(s \mid x_0)$ ($x_0 \le 0$). -/
def mgfPlusLeft (αPlus αMinus s x₀ : ℝ) : ℝ :=
  let lp := Real.sqrt (s + αPlus ^ 2)
  let lm := Real.sqrt (s + αMinus ^ 2)
  let denom := lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp
  mgfPlusOrigin αPlus αMinus s +
    lp ^ 2 * s * (Real.exp (lm * x₀) - 1) / denom

theorem mgfPlusLeft_def (αPlus αMinus s x₀ : ℝ) :
    mgfPlusLeft αPlus αMinus s x₀ =
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      let denom := lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp
      mgfPlusOrigin αPlus αMinus s +
        lp ^ 2 * s * (Real.exp (lm * x₀) - 1) / denom := by
  rfl

/-- Piecewise spatial moment generating function $\phi_+(s \mid x_0)$ across $x_0 = 0$. -/
def mgfPlusSpatial (αPlus αMinus s x₀ : ℝ) : ℝ :=
  if 0 ≤ x₀ then mgfPlusRight αPlus αMinus s x₀ else mgfPlusLeft αPlus αMinus s x₀

@[simp]
theorem mgfPlusSpatial_of_nonneg {αPlus αMinus s x₀ : ℝ} (hx : 0 ≤ x₀) :
    mgfPlusSpatial αPlus αMinus s x₀ = mgfPlusRight αPlus αMinus s x₀ := by
  simp [mgfPlusSpatial, hx]

@[simp]
theorem mgfPlusSpatial_of_neg {αPlus αMinus s x₀ : ℝ} (hx : x₀ < 0) :
    mgfPlusSpatial αPlus αMinus s x₀ = mgfPlusLeft αPlus αMinus s x₀ := by
  simp [mgfPlusSpatial, not_le.mpr hx]

/-- Auxiliary denominator function $\zeta(s, \alpha_+, \alpha_-) =
(s + \alpha_+^2)(s + \alpha_-^2) / \phi_+(s \mid 0)$. -/
def zetaDenom (αPlus αMinus s : ℝ) : ℝ :=
  (s + αPlus ^ 2) * (s + αMinus ^ 2) / mgfPlusOrigin αPlus αMinus s

theorem zetaDenom_def (αPlus αMinus s : ℝ) :
    zetaDenom αPlus αMinus s =
      (s + αPlus ^ 2) * (s + αMinus ^ 2) / mgfPlusOrigin αPlus αMinus s := by
  rfl

/-- Quenched mean first passage time $F_1(\alpha_+, \alpha_-) = \tau^{(1)}_+$ for the right
target $x_T = +1$ starting from $x_0 = 0$. -/
def mfptPlus (αPlus αMinus : ℝ) : ℝ :=
  αPlus⁻¹ ^ 2 * (Real.cosh αPlus + (αPlus / αMinus) * Real.sinh αPlus - 1)

theorem mfptPlus_def (αPlus αMinus : ℝ) :
    mfptPlus αPlus αMinus =
      αPlus⁻¹ ^ 2 * (Real.cosh αPlus + (αPlus / αMinus) * Real.sinh αPlus - 1) := by
  rfl

/-- Quenched mean first passage time $\tau^{(1)}_- = F_1(\alpha_-, \alpha_+)$ for $x_T = -1$. -/
def mfptMinus (αPlus αMinus : ℝ) : ℝ :=
  mfptPlus αMinus αPlus

@[simp]
theorem mfptMinus_apply (αPlus αMinus : ℝ) :
    mfptMinus αPlus αMinus = mfptPlus αMinus αPlus := by
  rfl

/-- Quenched second moment $F_2(\alpha_+, \alpha_-) = \tau^{(2)}_+$ for the right target
$x_T = +1$ starting from $x_0 = 0$. -/
def secondMomentPlus (αPlus αMinus : ℝ) : ℝ :=
  (1 / (αMinus ^ 3 * αPlus ^ 4)) *
    ((αMinus ^ 2 - αPlus ^ 2) * αMinus +
      (αPlus ^ 2 - αMinus ^ 2 * (αMinus + 3)) * αPlus * Real.sinh αPlus -
      (αPlus ^ 2 + 2 * αMinus - 4 * αPlus * Real.sinh αPlus) * αMinus ^ 2 * Real.cosh αPlus +
      (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus))

theorem secondMomentPlus_def (αPlus αMinus : ℝ) :
    secondMomentPlus αPlus αMinus =
      (1 / (αMinus ^ 3 * αPlus ^ 4)) *
        ((αMinus ^ 2 - αPlus ^ 2) * αMinus +
          (αPlus ^ 2 - αMinus ^ 2 * (αMinus + 3)) * αPlus * Real.sinh αPlus -
          (αPlus ^ 2 + 2 * αMinus - 4 * αPlus * Real.sinh αPlus) * αMinus ^ 2 * Real.cosh αPlus +
          (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus)) := by
  rfl

/-- Quenched second moment $\tau^{(2)}_- = F_2(\alpha_-, \alpha_+)$ for $x_T = -1$. -/
def secondMomentMinus (αPlus αMinus : ℝ) : ℝ :=
  secondMomentPlus αMinus αPlus

@[simp]
theorem secondMomentMinus_apply (αPlus αMinus : ℝ) :
    secondMomentMinus αPlus αMinus = secondMomentPlus αMinus αPlus := by
  rfl

/-- Disorder-averaged mean first passage time
$\tau^{(1)} = p\,F_1(\alpha_+, \alpha_-) + (1 - p)\,F_1(\alpha_-, \alpha_+)$. -/
def mfptEnsemble (p αPlus αMinus : ℝ) : ℝ :=
  p * mfptPlus αPlus αMinus + (1 - p) * mfptMinus αPlus αMinus

@[simp]
theorem mfptEnsemble_apply (p αPlus αMinus : ℝ) :
    mfptEnsemble p αPlus αMinus =
      p * mfptPlus αPlus αMinus + (1 - p) * mfptPlus αMinus αPlus := by
  rfl

/-- Disorder-averaged second moment
$\tau^{(2)} = p\,F_2(\alpha_+, \alpha_-) + (1 - p)\,F_2(\alpha_-, \alpha_+)$. -/
def secondMomentEnsemble (p αPlus αMinus : ℝ) : ℝ :=
  p * secondMomentPlus αPlus αMinus + (1 - p) * secondMomentMinus αPlus αMinus

@[simp]
theorem secondMomentEnsemble_apply (p αPlus αMinus : ℝ) :
    secondMomentEnsemble p αPlus αMinus =
      p * secondMomentPlus αPlus αMinus + (1 - p) * secondMomentPlus αMinus αPlus := by
  rfl

/-- Ensemble first passage time variance $\tau^{(2)} - (\tau^{(1)})^2$. -/
def varianceEnsemble (p αPlus αMinus : ℝ) : ℝ :=
  secondMomentEnsemble p αPlus αMinus - (mfptEnsemble p αPlus αMinus) ^ 2

theorem varianceEnsemble_def (p αPlus αMinus : ℝ) :
    varianceEnsemble p αPlus αMinus =
      secondMomentEnsemble p αPlus αMinus - (mfptEnsemble p αPlus αMinus) ^ 2 := by
  rfl

/-- Ensemble first passage time standard deviation
$\sigma_\tau = \sqrt{\tau^{(2)} - (\tau^{(1)})^2}$. -/
def stdEnsemble (p αPlus αMinus : ℝ) : ℝ :=
  Real.sqrt (varianceEnsemble p αPlus αMinus)

theorem stdEnsemble_def (p αPlus αMinus : ℝ) :
    stdEnsemble p αPlus αMinus = Real.sqrt (varianceEnsemble p αPlus αMinus) := by
  rfl

/-- Homogeneous resetting mean first passage time
$\tau^{(1)}_{\mathrm{h}}(\alpha) = (e^\alpha - 1) / \alpha^2$. -/
def mfptHomogeneous (α : ℝ) : ℝ :=
  (Real.exp α - 1) / α ^ 2

theorem mfptHomogeneous_def (α : ℝ) :
    mfptHomogeneous α = (Real.exp α - 1) / α ^ 2 := by
  rfl

/-- Homogeneous resetting standard deviation
$\sigma_{\tau, \mathrm{h}}(\alpha) = \sqrt{(2\sinh\alpha - \alpha)e^\alpha} / \alpha^2$. -/
def stdHomogeneous (α : ℝ) : ℝ :=
  Real.sqrt ((2 * Real.sinh α - α) * Real.exp α) / α ^ 2

theorem stdHomogeneous_def (α : ℝ) :
    stdHomogeneous α = Real.sqrt ((2 * Real.sinh α - α) * Real.exp α) / α ^ 2 := by
  rfl

/-- Symmetric part $F_s(\alpha_+, \alpha_-) =
(F_1(\alpha_+, \alpha_-) + F_1(\alpha_-, \alpha_+)) / 2$ around $p = 1/2$. -/
def mfptSymm (αPlus αMinus : ℝ) : ℝ :=
  (mfptPlus αPlus αMinus + mfptPlus αMinus αPlus) / 2

theorem mfptSymm_def (αPlus αMinus : ℝ) :
    mfptSymm αPlus αMinus = (mfptPlus αPlus αMinus + mfptPlus αMinus αPlus) / 2 := by
  rfl

/-- Antisymmetric part $F_a(\alpha_+, \alpha_-) = F_1(\alpha_+, \alpha_-) - F_1(\alpha_-, \alpha_+)$
in the expansion around $p = 1/2$. -/
def mfptAnti (αPlus αMinus : ℝ) : ℝ :=
  mfptPlus αPlus αMinus - mfptPlus αMinus αPlus

theorem mfptAnti_def (αPlus αMinus : ℝ) :
    mfptAnti αPlus αMinus = mfptPlus αPlus αMinus - mfptPlus αMinus αPlus := by
  rfl

/-- Optimal homogeneous inverse resetting length scale
$\widetilde{\alpha}_{\mathrm{h}} = 2 + W_0(-2 e^{-2})$, solving $\alpha = 2(1 - e^{-\alpha})$. -/
def optimalHomogeneousRate : ℝ :=
  2 + Real.lambertW (-2 * Real.exp (-2))

theorem optimalHomogeneousRate_def :
    optimalHomogeneousRate = 2 + Real.lambertW (-2 * Real.exp (-2)) := by
  rfl

/-- First-order optimal rate sensitivity coefficient $\widetilde{c}_+$ near $p = 1/2$:
$\widetilde{\mathbf{c}} = \widetilde{c}_+ (1, -1)^T$. -/
def nearHalfLinearCoeff : ℝ :=
  -optimalHomogeneousRate * (4 - optimalHomogeneousRate) /
    (2 + optimalHomogeneousRate * (optimalHomogeneousRate - 1))

theorem nearHalfLinearCoeff_def :
    nearHalfLinearCoeff =
      -optimalHomogeneousRate * (4 - optimalHomogeneousRate) /
        (2 + optimalHomogeneousRate * (optimalHomogeneousRate - 1)) := by
  rfl

/-- Second-order reduction coefficient
$\frac{1}{2} (\nabla F_a)^T \mathbb{H}_s^{-1} \nabla F_a$ in $\widetilde{\tau}^{(1)}$ near
$p = 1/2$. -/
def nearHalfSecondOrderCoeff : ℝ :=
  (4 - optimalHomogeneousRate) ^ 2 /
    (2 * optimalHomogeneousRate * (2 - optimalHomogeneousRate) *
      (2 + optimalHomogeneousRate * (optimalHomogeneousRate - 1)))

theorem nearHalfSecondOrderCoeff_def :
    nearHalfSecondOrderCoeff =
      (4 - optimalHomogeneousRate) ^ 2 /
        (2 * optimalHomogeneousRate * (2 - optimalHomogeneousRate) *
          (2 + optimalHomogeneousRate * (optimalHomogeneousRate - 1))) := by
  rfl

/-- Leading-order optimal resetting rate $\widetilde{\alpha}_+ \sim 2 W_0(3^{1/4} / \sqrt{p})$
for small disorder $p \to 0^+$. -/
def smallDisorderAlphaPlus (p : ℝ) : ℝ :=
  2 * Real.lambertW ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p)

theorem smallDisorderAlphaPlus_def (p : ℝ) :
    smallDisorderAlphaPlus p =
      2 * Real.lambertW ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) := by
  rfl

/-- Leading-order optimal resetting rate
$\widetilde{\alpha}_- \sim 2\sqrt{3} / \widetilde{\alpha}_+$ for small disorder $p \to 0^+$. -/
def smallDisorderAlphaMinus (p : ℝ) : ℝ :=
  2 * Real.sqrt 3 / smallDisorderAlphaPlus p

theorem smallDisorderAlphaMinus_def (p : ℝ) :
    smallDisorderAlphaMinus p = 2 * Real.sqrt 3 / smallDisorderAlphaPlus p := by
  rfl

end Papers.arxiv_2305_14245
