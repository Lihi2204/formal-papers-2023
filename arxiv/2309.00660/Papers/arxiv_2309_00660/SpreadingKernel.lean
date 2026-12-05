module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_00660.PlanarGeometry

/-!
# Radiation/Convection and Firebrand Spotting Factor Kernels

Formalization in Lean 4 (under standard Lean axioms) of the radiation/convection transition rate
kernel $W_1$, the Poisson firebrand emission density, the lognormal radial landing factor, and the
leeward angular wind factor for firebrand spotting $W_2$ from Section 3 of
Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model
continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

- **Radiation and convection kernel $W_1$**:
  - `Papers.arxiv_2309_00660.radiationKernelPolar`,
    `Papers.arxiv_2309_00660.radiationKernel`: polar and planar radiation/convection
    transition probability rate kernels.
  - `Papers.arxiv_2309_00660.one_sub_abs_le_one_add_mul_cos`,
    `Papers.arxiv_2309_00660.one_add_mul_cos_le_one_add_abs`,
    `Papers.arxiv_2309_00660.one_add_mul_cos_pos`: eccentricity denominator bounds for
    $|e| < 1$.
  - `Papers.arxiv_2309_00660.radiationKernelPolar_le`,
    `Papers.arxiv_2309_00660.radiationKernel_le`: uniform upper bound $0 \le W_1 \le c_{w_1}$
    with equality iff $\rho = 0$ ($\mathbf{x} = \mathbf{y}$).
  - `Papers.arxiv_2309_00660.radiationKernelPolar_le_wind_dir`,
    `Papers.arxiv_2309_00660.radiationKernelPolar_opp_dir_le`,
    `Papers.arxiv_2309_00660.radiationKernelPolar_opp_dir_lt_wind_dir`,
    `Papers.arxiv_2309_00660.radiationKernel_opp_lt_wind`: directional anisotropy maximizing
    spread along $\bar\varphi$ and minimizing spread in the opposite direction
    $\bar\varphi + \pi$.
- **Firebrand emission and lognormal landing factor**:
  - `Papers.arxiv_2309_00660.firebrandEmissionRate`: infinitesimal Poisson firebrand emission
    probability density $c_{w_2}(\mathbf{y}, t)\,\psi^F(t, \mathbf{y})\,\Delta t$.
  - `Papers.arxiv_2309_00660.firebrandLandingRadial`,
    `Papers.arxiv_2309_00660.firebrandLandingRadial_le`,
    `Papers.arxiv_2309_00660.firebrandLandingRadial_attains_max`: lognormal landing distance
    factor and its sharp global maximum $\frac{1}{\rho_0}\exp(\sigma_{w_2}^2 / 2 - \mu)$.
- **Leeward angular wind factor**:
  - `Papers.arxiv_2309_00660.firebrandAngularFactor`,
    `Papers.arxiv_2309_00660.firebrandAngularFactorInterval`,
    `Papers.arxiv_2309_00660.firebrandAngularFactorInterval_eq_of_sub_mem_Icc`,
    `Papers.arxiv_2309_00660.firebrandAngularFactor_le_exp_neg_one`: leeward angular wind
    factor, equivalence with the interval formula on $[-\pi, \pi]$, and sharp upper bound
    $\exp(-1) < 1$ attained at $\varphi = \bar\varphi$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Section 3 (`\label{numsim}`, lines 476–545, Eq.
  `\label{W2}`): radiation/convection kernel $W_1$, Poisson firebrand emission rate, lognormal
  radial landing factor, and leeward angular wind factor.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_00660

/-! ### Radiation and Convection Kernel $W_1$ -/

/-- Polar form of the radiation and convection transition probability rate kernel:
$$W_1(c_{w_1}, \sigma_{w_1}, e, \varphi, \bar\varphi, \rho) =
  c_{w_1} \exp\left(-\frac{\rho^2}{2 \sigma_{w_1}^2 (1 + e \cos(\varphi - \bar\varphi))}\right).$$
-/
noncomputable def radiationKernelPolar (cw1 σw1 e φ φBar ρ : ℝ) : ℝ :=
  cw1 * Real.exp (-ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar))))

/-- Definitional unfolding of `radiationKernelPolar`. -/
theorem radiationKernelPolar_def (cw1 σw1 e φ φBar ρ : ℝ) :
    radiationKernelPolar cw1 σw1 e φ φBar ρ =
      cw1 * Real.exp (-ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar)))) := by rfl

/-- At zero distance $\rho = 0$, `radiationKernelPolar` evaluates to $c_{w_1}$. -/
@[simp, grind =]
theorem radiationKernelPolar_zero_right (cw1 σw1 e φ φBar : ℝ) :
    radiationKernelPolar cw1 σw1 e φ φBar 0 = cw1 := by
  rw [radiationKernelPolar_def]
  simp

/-- For zero amplitude $c_{w_1} = 0$, `radiationKernelPolar` vanishes identically. -/
@[simp, grind =]
theorem radiationKernelPolar_zero_left (σw1 e φ φBar ρ : ℝ) :
    radiationKernelPolar 0 σw1 e φ φBar ρ = 0 := by
  rw [radiationKernelPolar_def, zero_mul]

/-- Lower bound $1 - |e| \le 1 + e \cos(\varphi - \bar\varphi)$ on the eccentricity
denominator. -/
theorem one_sub_abs_le_one_add_mul_cos (e φ φBar : ℝ) :
    1 - |e| ≤ 1 + e * Real.cos (φ - φBar) := by
  have habs : |e * Real.cos (φ - φBar)| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one (φ - φBar))
  linarith [(abs_le.mp habs).1]

/-- Upper bound $1 + e \cos(\varphi - \bar\varphi) \le 1 + |e|$ on the eccentricity
denominator. -/
theorem one_add_mul_cos_le_one_add_abs (e φ φBar : ℝ) :
    1 + e * Real.cos (φ - φBar) ≤ 1 + |e| := by
  have habs : |e * Real.cos (φ - φBar)| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one (φ - φBar))
  linarith [(abs_le.mp habs).2]

/-- Strict positivity $0 < 1 - |e| \le 1 + e \cos(\varphi - \bar\varphi)$ whenever $|e| < 1$. -/
theorem one_add_mul_cos_pos {e : ℝ} (he : |e| < 1) (φ φBar : ℝ) :
    0 < 1 + e * Real.cos (φ - φBar) := by
  linarith [one_sub_abs_le_one_add_mul_cos e φ φBar]

/-- Non-negativity of `radiationKernelPolar` whenever $c_{w_1} \ge 0$. -/
theorem radiationKernelPolar_nonneg {cw1 : ℝ} (hc : 0 ≤ cw1) (σw1 e φ φBar ρ : ℝ) :
    0 ≤ radiationKernelPolar cw1 σw1 e φ φBar ρ := by
  exact mul_nonneg hc (Real.exp_pos _).le

/-- Strict positivity of `radiationKernelPolar` whenever $c_{w_1} > 0$. -/
theorem radiationKernelPolar_pos {cw1 : ℝ} (hc : 0 < cw1) (σw1 e φ φBar ρ : ℝ) :
    0 < radiationKernelPolar cw1 σw1 e φ φBar ρ := by
  exact mul_pos hc (Real.exp_pos _)

/-- Uniform upper bound $W_1(c_{w_1}, \sigma_{w_1}, e, \varphi, \bar\varphi, \rho) \le c_{w_1}$
for $c_{w_1} \ge 0$, $\sigma_{w_1} \ne 0$, and $|e| < 1$. -/
theorem radiationKernelPolar_le {cw1 σw1 e : ℝ}
    (hc : 0 ≤ cw1) (hσ : σw1 ≠ 0) (he : |e| < 1) (φ φBar ρ : ℝ) :
    radiationKernelPolar cw1 σw1 e φ φBar ρ ≤ cw1 := by
  rw [radiationKernelPolar_def]
  have hden : 0 < 2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar)) := by
    have hσ2 : 0 < σw1 ^ 2 := sq_pos_of_ne_zero hσ
    have hec : 0 < 1 + e * Real.cos (φ - φBar) := one_add_mul_cos_pos he φ φBar
    positivity
  have hexp : -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ρ)) hden.le
  exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr hexp)

/-- For $c_{w_1} > 0$, $\sigma_{w_1} \ne 0$, and $|e| < 1$, `radiationKernelPolar` attains its
upper bound $c_{w_1}$ if and only if $\rho = 0$. -/
theorem radiationKernelPolar_eq_self_iff {cw1 σw1 e : ℝ}
    (hc : 0 < cw1) (hσ : σw1 ≠ 0) (he : |e| < 1) (φ φBar ρ : ℝ) :
    radiationKernelPolar cw1 σw1 e φ φBar ρ = cw1 ↔ ρ = 0 := by
  constructor
  · intro h
    rw [radiationKernelPolar_def] at h
    have hexp1 :
        Real.exp (-ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar)))) = 1 :=
      mul_left_cancel₀ hc.ne' (by simpa using h)
    have hdiv : -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar))) = 0 :=
      Real.exp_injective (hexp1.trans Real.exp_zero.symm)
    have hden : 2 * σw1 ^ 2 * (1 + e * Real.cos (φ - φBar)) ≠ 0 := by
      have hσ2 : 0 < σw1 ^ 2 := sq_pos_of_ne_zero hσ
      have hec : 0 < 1 + e * Real.cos (φ - φBar) := one_add_mul_cos_pos he φ φBar
      positivity
    have hneg : -ρ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
    exact sq_eq_zero_iff.mp (by linarith)
  · rintro rfl
    exact radiationKernelPolar_zero_right cw1 σw1 e φ φBar

/-- Monotonicity of `radiationKernelPolar` with respect to directional alignment
$\cos(\varphi - \bar\varphi)$ when $c_{w_1} \ge 0$, $\sigma_{w_1} \ne 0$, and $0 \le e < 1$. -/
theorem radiationKernelPolar_le_of_cos_le {cw1 σw1 e φ₁ φ₂ φBar ρ : ℝ}
    (hc : 0 ≤ cw1) (hσ : σw1 ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1)
    (hcos : Real.cos (φ₁ - φBar) ≤ Real.cos (φ₂ - φBar)) :
    radiationKernelPolar cw1 σw1 e φ₁ φBar ρ ≤
      radiationKernelPolar cw1 σw1 e φ₂ φBar ρ := by
  rw [radiationKernelPolar_def, radiationKernelPolar_def]
  have habs : |e| < 1 := by rwa [abs_of_nonneg he0]
  have hσ2 : 0 < σw1 ^ 2 := sq_pos_of_ne_zero hσ
  have hd1 : 0 < 2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar)) := by
    have hpos := one_add_mul_cos_pos habs φ₁ φBar
    positivity
  have hdle :
      2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar)) ≤
        2 * σw1 ^ 2 * (1 + e * Real.cos (φ₂ - φBar)) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hfrac := div_le_div_of_nonneg_left (sq_nonneg ρ) hd1 hdle
  have hneg :
      -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar))) ≤
        -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ₂ - φBar))) := by
    simpa only [neg_div] using neg_le_neg hfrac
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hc

/-- Strict directional monotonicity of `radiationKernelPolar` for $c_{w_1} > 0$,
$\sigma_{w_1} > 0$, $0 < e < 1$, and $\rho > 0$. -/
theorem radiationKernelPolar_lt_of_cos_lt {cw1 σw1 e φ₁ φ₂ φBar ρ : ℝ}
    (hc : 0 < cw1) (hσ : 0 < σw1) (he0 : 0 < e) (he1 : e < 1) (hρ : 0 < ρ)
    (hcos : Real.cos (φ₁ - φBar) < Real.cos (φ₂ - φBar)) :
    radiationKernelPolar cw1 σw1 e φ₁ φBar ρ <
      radiationKernelPolar cw1 σw1 e φ₂ φBar ρ := by
  rw [radiationKernelPolar_def, radiationKernelPolar_def]
  have habs : |e| < 1 := by rwa [abs_of_pos he0]
  have hd1 : 0 < 2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar)) := by
    have hpos := one_add_mul_cos_pos habs φ₁ φBar
    positivity
  have hdlt :
      2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar)) <
        2 * σw1 ^ 2 * (1 + e * Real.cos (φ₂ - φBar)) := by
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  have hfrac := div_lt_div_of_pos_left (sq_pos_of_pos hρ) hd1 hdlt
  have hneg :
      -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ₁ - φBar))) <
        -ρ ^ 2 / (2 * σw1 ^ 2 * (1 + e * Real.cos (φ₂ - φBar))) := by
    simpa only [neg_div] using neg_lt_neg hfrac
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg) hc

/-- `radiationKernelPolar` attains its global angular maximum along the wind-slope direction
$\varphi = \bar\varphi$ ($\cos(\varphi - \bar\varphi) = 1$). -/
theorem radiationKernelPolar_le_wind_dir {cw1 σw1 e : ℝ}
    (hc : 0 ≤ cw1) (hσ : σw1 ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1) (φ φBar ρ : ℝ) :
    radiationKernelPolar cw1 σw1 e φ φBar ρ ≤
      radiationKernelPolar cw1 σw1 e φBar φBar ρ := by
  apply radiationKernelPolar_le_of_cos_le hc hσ he0 he1
  simpa using Real.cos_le_one (φ - φBar)

/-- `radiationKernelPolar` attains its global angular minimum in the opposite direction
$\varphi = \bar\varphi + \pi$ ($\cos(\varphi - \bar\varphi) = -1$). -/
theorem radiationKernelPolar_opp_dir_le {cw1 σw1 e : ℝ}
    (hc : 0 ≤ cw1) (hσ : σw1 ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1) (φ φBar ρ : ℝ) :
    radiationKernelPolar cw1 σw1 e (φBar + Real.pi) φBar ρ ≤
      radiationKernelPolar cw1 σw1 e φ φBar ρ := by
  apply radiationKernelPolar_le_of_cos_le hc hσ he0 he1
  simpa [add_sub_cancel_left] using Real.neg_one_le_cos (φ - φBar)

/-- For $c_{w_1} > 0$, $\sigma_{w_1} > 0$, $0 < e < 1$, and $\rho > 0$, propagation in the
opposite direction $\bar\varphi + \pi$ is strictly positive but strictly smaller than propagation
along the resultant wind-slope direction $\bar\varphi$. -/
theorem radiationKernelPolar_opp_dir_lt_wind_dir {cw1 σw1 e φBar ρ : ℝ}
    (hc : 0 < cw1) (hσ : 0 < σw1) (he0 : 0 < e) (he1 : e < 1) (hρ : 0 < ρ) :
    radiationKernelPolar cw1 σw1 e (φBar + Real.pi) φBar ρ <
      radiationKernelPolar cw1 σw1 e φBar φBar ρ := by
  apply radiationKernelPolar_lt_of_cos_lt hc hσ he0 he1 hρ
  simp [add_sub_cancel_left]

/-- Planar spatial radiation and convection transition probability rate kernel $W_1$ on
$\mathbf{x}, \mathbf{y} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$. -/
noncomputable def radiationKernel (cw1 σw1 e φBar : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radiationKernelPolar cw1 σw1 e (displacementAngle x y) φBar (fireDistance x y)

/-- Definitional unfolding of `radiationKernel`. -/
theorem radiationKernel_def (cw1 σw1 e φBar : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    radiationKernel cw1 σw1 e φBar x y =
      radiationKernelPolar cw1 σw1 e (displacementAngle x y) φBar (fireDistance x y) := by rfl

/-- On the diagonal $\mathbf{x} = \mathbf{y}$, `radiationKernel` evaluates to $c_{w_1}$. -/
@[simp, grind =]
theorem radiationKernel_self (cw1 σw1 e φBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radiationKernel cw1 σw1 e φBar x x = cw1 := by
  rw [radiationKernel_def, fireDistance_self, radiationKernelPolar_zero_right]

/-- Non-negativity of the planar `radiationKernel` when $c_{w_1} \ge 0$. -/
theorem radiationKernel_nonneg {cw1 : ℝ} (hc : 0 ≤ cw1) (σw1 e φBar : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radiationKernel cw1 σw1 e φBar x y := by
  exact radiationKernelPolar_nonneg hc _ _ _ _ _

/-- Strict positivity of the planar `radiationKernel` when $c_{w_1} > 0$. -/
theorem radiationKernel_pos {cw1 : ℝ} (hc : 0 < cw1) (σw1 e φBar : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    0 < radiationKernel cw1 σw1 e φBar x y := by
  exact radiationKernelPolar_pos hc _ _ _ _ _

/-- Uniform upper bound $0 \le W_1(\mathbf{x}, \mathbf{y}) \le c_{w_1}$ on
`EuclideanSpace ℝ (Fin 2)` for $c_{w_1} \ge 0$, $\sigma_{w_1} \ne 0$, and $|e| < 1$. -/
theorem radiationKernel_le {cw1 σw1 e : ℝ}
    (hc : 0 ≤ cw1) (hσ : σw1 ≠ 0) (he : |e| < 1) (φBar : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    radiationKernel cw1 σw1 e φBar x y ≤ cw1 := by
  exact radiationKernelPolar_le hc hσ he _ _ _

/-- On `EuclideanSpace ℝ (Fin 2)`, `radiationKernel` attains $c_{w_1}$ if and only if
$\mathbf{x} = \mathbf{y}$ (when $c_{w_1} > 0$, $\sigma_{w_1} \ne 0$, $|e| < 1$). -/
theorem radiationKernel_eq_self_iff {cw1 σw1 e : ℝ}
    (hc : 0 < cw1) (hσ : σw1 ≠ 0) (he : |e| < 1) (φBar : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    radiationKernel cw1 σw1 e φBar x y = cw1 ↔ x = y := by
  rw [radiationKernel_def, radiationKernelPolar_eq_self_iff hc hσ he, fireDistance_eq_zero]

/-- Planar directional anisotropy: at any positive distance $r > 0$ from a firing location
$\mathbf{y}$, the radiation kernel in the opposite direction
$\mathbf{y} + r\,\mathrm{planarUnitVector}(\bar\varphi + \pi)$ is strictly positive and strictly
less than in the wind-slope direction $\mathbf{y} + r\,\mathrm{planarUnitVector}(\bar\varphi)$. -/
theorem radiationKernel_opp_lt_wind {cw1 σw1 e φBar r : ℝ}
    (hc : 0 < cw1) (hσ : 0 < σw1) (he0 : 0 < e) (he1 : e < 1) (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    radiationKernel cw1 σw1 e φBar (y + r • planarUnitVector (φBar + Real.pi)) y <
      radiationKernel cw1 σw1 e φBar (y + r • planarUnitVector φBar) y := by
  have hdist : ∀ θ : ℝ, fireDistance (y + r • planarUnitVector θ) y = r := fun θ ↦ by
    rw [fireDistance_def, add_sub_cancel_left, norm_smul, norm_planarUnitVector, mul_one,
      Real.norm_of_nonneg hr.le]
  rw [radiationKernel_def, radiationKernel_def, hdist, hdist]
  have hcos1 := cos_displacementAngle_add_smul hr y (φBar + Real.pi) φBar
  have hcos2 := cos_displacementAngle_add_smul hr y φBar φBar
  apply radiationKernelPolar_lt_of_cos_lt hc hσ he0 he1 hr
  rw [hcos1, hcos2]
  simp [add_sub_cancel_left]

/-! ### Firebrand Emission and Lognormal Landing Factor -/

/-- Infinitesimal Poisson firebrand emission probability density
$c_{w_2}(\mathbf{y}, t)\,\psi^F(t, \mathbf{y})\,\Delta t$ for a firing tree density $\psi^F$ at
location $\mathbf{y}$ over time increment $\Delta t$. -/
def firebrandEmissionRate
    (cw2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) : ℝ :=
  cw2 y t * ψF t y * Δt

/-- Definitional unfolding of `firebrandEmissionRate`. -/
theorem firebrandEmissionRate_def
    (cw2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    firebrandEmissionRate cw2 ψF t y Δt = cw2 y t * ψF t y * Δt := by rfl

/-- For zero time step $\Delta t = 0$, `firebrandEmissionRate` vanishes identically. -/
@[simp, grind =]
theorem firebrandEmissionRate_zero_dt
    (cw2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    firebrandEmissionRate cw2 ψF t y 0 = 0 := by
  rw [firebrandEmissionRate_def, mul_zero]

/-- Non-negativity of `firebrandEmissionRate` when $c_{w_2}(\mathbf{y}, t) \ge 0$,
$\psi^F(t, \mathbf{y}) \ge 0$, and $\Delta t \ge 0$. -/
theorem firebrandEmissionRate_nonneg
    {cw2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    (hc : 0 ≤ cw2 y t) (hψ : 0 ≤ ψF t y) (hΔt : 0 ≤ Δt) :
    0 ≤ firebrandEmissionRate cw2 ψF t y Δt := by
  exact mul_nonneg (mul_nonneg hc hψ) hΔt

/-- Strict positivity of `firebrandEmissionRate` when $c_{w_2}(\mathbf{y}, t) > 0$,
$\psi^F(t, \mathbf{y}) > 0$, and $\Delta t > 0$. -/
theorem firebrandEmissionRate_pos
    {cw2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    (hc : 0 < cw2 y t) (hψ : 0 < ψF t y) (hΔt : 0 < Δt) :
    0 < firebrandEmissionRate cw2 ψF t y Δt := by
  exact mul_pos (mul_pos hc hψ) hΔt

/-- Lognormal radial landing-distance factor for firebrands:
`(1 / ρ) * exp (-(log (ρ / ρ0) - μ)^2 / (2 * σw2^2))` for `ρ > 0` and `0` for `ρ ≤ 0`. -/
noncomputable def firebrandLandingRadial (ρ0 μ σw2 ρ : ℝ) : ℝ :=
  if 0 < ρ then (1 / ρ) * Real.exp (-(Real.log (ρ / ρ0) - μ) ^ 2 / (2 * σw2 ^ 2)) else 0

/-- Definitional unfolding of `firebrandLandingRadial`. -/
theorem firebrandLandingRadial_def (ρ0 μ σw2 ρ : ℝ) :
    firebrandLandingRadial ρ0 μ σw2 ρ =
      if 0 < ρ then
        (1 / ρ) * Real.exp (-(Real.log (ρ / ρ0) - μ) ^ 2 / (2 * σw2 ^ 2))
      else 0 := by rfl

/-- For non-positive radial distance $\rho \le 0$, `firebrandLandingRadial` vanishes. -/
@[simp, grind =]
theorem firebrandLandingRadial_of_nonpos (ρ0 μ σw2 : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    firebrandLandingRadial ρ0 μ σw2 ρ = 0 := by
  simp [firebrandLandingRadial_def, not_lt.mpr hρ]

/-- At zero radial distance $\rho = 0$, `firebrandLandingRadial` equals $0$. -/
theorem firebrandLandingRadial_zero (ρ0 μ σw2 : ℝ) :
    firebrandLandingRadial ρ0 μ σw2 0 = 0 := by
  exact firebrandLandingRadial_of_nonpos ρ0 μ σw2 le_rfl

/-- Explicit exponential formula for `firebrandLandingRadial` when $\rho > 0$. -/
theorem firebrandLandingRadial_of_pos (ρ0 μ σw2 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    firebrandLandingRadial ρ0 μ σw2 ρ =
      (1 / ρ) * Real.exp (-(Real.log (ρ / ρ0) - μ) ^ 2 / (2 * σw2 ^ 2)) := by
  simp [firebrandLandingRadial_def, hρ]

/-- Non-negativity of `firebrandLandingRadial` for all $\rho \in \mathbb{R}$. -/
theorem firebrandLandingRadial_nonneg (ρ0 μ σw2 ρ : ℝ) :
    0 ≤ firebrandLandingRadial ρ0 μ σw2 ρ := by
  by_cases hρ : 0 < ρ
  · rw [firebrandLandingRadial_of_pos ρ0 μ σw2 hρ]
    exact mul_nonneg (one_div_nonneg.mpr hρ.le) (Real.exp_pos _).le
  · rw [firebrandLandingRadial_of_nonpos ρ0 μ σw2 (not_lt.mp hρ)]

/-- Strict positivity of `firebrandLandingRadial` for $\rho > 0$. -/
theorem firebrandLandingRadial_pos (ρ0 μ σw2 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < firebrandLandingRadial ρ0 μ σw2 ρ := by
  rw [firebrandLandingRadial_of_pos ρ0 μ σw2 hρ]
  exact mul_pos (one_div_pos.mpr hρ) (Real.exp_pos _)

/-- Uniform global upper bound on the lognormal radial landing factor for $\rho_0 > 0$ and
$\sigma_{w_2} > 0$, proved by completing the square in $\log(\rho / \rho_0)$:
$$\mathrm{firebrandLandingRadial}(\rho_0, \mu, \sigma_{w_2}, \rho) \le
  \frac{1}{\rho_0} \exp\left(\frac{\sigma_{w_2}^2}{2} - \mu\right).$$ -/
theorem firebrandLandingRadial_le {ρ0 σw2 : ℝ}
    (hρ0 : 0 < ρ0) (μ : ℝ) (hσ : 0 < σw2) (ρ : ℝ) :
    firebrandLandingRadial ρ0 μ σw2 ρ ≤ (1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ) := by
  by_cases hρ : 0 < ρ
  · rw [firebrandLandingRadial_of_pos ρ0 μ σw2 hρ]
    set L := Real.log (ρ / ρ0)
    have hexpL : Real.exp (-L) = ρ0 / ρ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hρ hρ0), inv_div]
    have hrewrite :
        (1 / ρ) * Real.exp (-(L - μ) ^ 2 / (2 * σw2 ^ 2)) =
          (1 / ρ0) * Real.exp (-L + -(L - μ) ^ 2 / (2 * σw2 ^ 2)) := by
      rw [Real.exp_add, hexpL]
      field_simp [hρ.ne', hρ0.ne']
    rw [hrewrite]
    have hsq_id :
        (σw2 ^ 2 / 2 - μ) - (-L + -(L - μ) ^ 2 / (2 * σw2 ^ 2)) =
          (L - (μ - σw2 ^ 2)) ^ 2 / (2 * σw2 ^ 2) := by
      field_simp [hσ.ne']
      ring
    have hexp_le : -L + -(L - μ) ^ 2 / (2 * σw2 ^ 2) ≤ σw2 ^ 2 / 2 - μ := by
      have hnonneg : 0 ≤ (L - (μ - σw2 ^ 2)) ^ 2 / (2 * σw2 ^ 2) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (one_div_nonneg.mpr hρ0.le)
  · rw [firebrandLandingRadial_of_nonpos ρ0 μ σw2 (not_lt.mp hρ)]
    exact mul_nonneg (one_div_nonneg.mpr hρ0.le) (Real.exp_pos _).le

/-- The uniform bound on `firebrandLandingRadial` is sharp: it is attained at the mode
$\rho = \rho_0 \exp(\mu - \sigma_{w_2}^2) > 0$. -/
theorem firebrandLandingRadial_attains_max {ρ0 σw2 : ℝ}
    (hρ0 : 0 < ρ0) (μ : ℝ) (hσ : σw2 ≠ 0) :
    firebrandLandingRadial ρ0 μ σw2 (ρ0 * Real.exp (μ - σw2 ^ 2)) =
      (1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ) := by
  have hρ : 0 < ρ0 * Real.exp (μ - σw2 ^ 2) := mul_pos hρ0 (Real.exp_pos _)
  rw [firebrandLandingRadial_of_pos ρ0 μ σw2 hρ]
  have hlog : Real.log (ρ0 * Real.exp (μ - σw2 ^ 2) / ρ0) = μ - σw2 ^ 2 := by
    rw [mul_div_cancel_left₀ _ hρ0.ne', Real.log_exp]
  rw [hlog]
  have hinv : 1 / (ρ0 * Real.exp (μ - σw2 ^ 2)) =
      (1 / ρ0) * Real.exp (-(μ - σw2 ^ 2)) := by
    rw [Real.exp_neg]
    field_simp [hρ0.ne', (Real.exp_pos (μ - σw2 ^ 2)).ne']
  rw [hinv, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hσ]
  ring

/-! ### Leeward Angular Wind Factor -/

/-- Leeward angular wind factor for firebrand transport:
`exp (-1 / cos (φ - φBar))` when `cos (φ - φBar) > 0`, and `0` otherwise. -/
noncomputable def firebrandAngularFactor (φ φBar : ℝ) : ℝ :=
  if 0 < Real.cos (φ - φBar) then Real.exp (-1 / Real.cos (φ - φBar)) else 0

/-- Definitional unfolding of `firebrandAngularFactor`. -/
theorem firebrandAngularFactor_def (φ φBar : ℝ) :
    firebrandAngularFactor φ φBar =
      if 0 < Real.cos (φ - φBar) then Real.exp (-1 / Real.cos (φ - φBar)) else 0 := by rfl

/-- Explicit open-interval presentation of the angular wind factor on
$-\frac{\pi}{2} < \varphi - \bar\varphi < \frac{\pi}{2}$. -/
noncomputable def firebrandAngularFactorInterval (φ φBar : ℝ) : ℝ :=
  if -(Real.pi / 2) < φ - φBar ∧ φ - φBar < Real.pi / 2 then
    Real.exp (-1 / Real.cos (φ - φBar))
  else 0

/-- Definitional unfolding of `firebrandAngularFactorInterval`. -/
theorem firebrandAngularFactorInterval_def (φ φBar : ℝ) :
    firebrandAngularFactorInterval φ φBar =
      if -(Real.pi / 2) < φ - φBar ∧ φ - φBar < Real.pi / 2 then
        Real.exp (-1 / Real.cos (φ - φBar))
      else 0 := by rfl

/-- On $[-\pi, \pi]$, $\cos \theta > 0$ holds if and only if $-\frac{\pi}{2} < \theta <
\frac{\pi}{2}$. -/
theorem cos_pos_iff_mem_Ioo_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 < Real.cos θ ↔ -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 := by
  constructor
  · intro hpos
    rw [← abs_lt]
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos |θ| ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, abs_le.mpr hθ⟩ hge
    rw [Real.cos_abs, Real.cos_pi_div_two] at hcos_le
    linarith
  · exact Real.cos_pos_of_mem_Ioo

/-- Equivalence between `firebrandAngularFactorInterval` and `firebrandAngularFactor` whenever the
relative angle $\varphi - \bar\varphi$ lies in $[-\pi, \pi]$. -/
theorem firebrandAngularFactorInterval_eq_of_sub_mem_Icc {φ φBar : ℝ}
    (h : φ - φBar ∈ Set.Icc (-Real.pi) Real.pi) :
    firebrandAngularFactorInterval φ φBar = firebrandAngularFactor φ φBar := by
  simp only [firebrandAngularFactorInterval_def, firebrandAngularFactor_def,
    cos_pos_iff_mem_Ioo_of_mem_Icc h]

/-- Explicit exponential formula for `firebrandAngularFactor` when
$\cos(\varphi - \bar\varphi) > 0$. -/
theorem firebrandAngularFactor_of_cos_pos {φ φBar : ℝ} (h : 0 < Real.cos (φ - φBar)) :
    firebrandAngularFactor φ φBar = Real.exp (-1 / Real.cos (φ - φBar)) := by
  simp [firebrandAngularFactor_def, h]

/-- Vanishing of `firebrandAngularFactor` on the windward half-plane
$\cos(\varphi - \bar\varphi) \le 0$. -/
theorem firebrandAngularFactor_of_cos_nonpos {φ φBar : ℝ} (h : Real.cos (φ - φBar) ≤ 0) :
    firebrandAngularFactor φ φBar = 0 := by
  simp [firebrandAngularFactor_def, not_lt.mpr h]

/-- Along the wind direction $\varphi = \bar\varphi$, `firebrandAngularFactor` equals
$\exp(-1)$. -/
@[simp, grind =]
theorem firebrandAngularFactor_self (φBar : ℝ) :
    firebrandAngularFactor φBar φBar = Real.exp (-1) := by
  simp [firebrandAngularFactor_def]

/-- Non-negativity of `firebrandAngularFactor` for all angles $\varphi, \bar\varphi \in
\mathbb{R}$. -/
theorem firebrandAngularFactor_nonneg (φ φBar : ℝ) : 0 ≤ firebrandAngularFactor φ φBar := by
  by_cases h : 0 < Real.cos (φ - φBar)
  · rw [firebrandAngularFactor_of_cos_pos h]
    exact (Real.exp_pos _).le
  · rw [firebrandAngularFactor_of_cos_nonpos (not_lt.mp h)]

/-- Strict positivity of `firebrandAngularFactor` when $\cos(\varphi - \bar\varphi) > 0$. -/
theorem firebrandAngularFactor_pos_of_cos_pos {φ φBar : ℝ} (h : 0 < Real.cos (φ - φBar)) :
    0 < firebrandAngularFactor φ φBar := by
  rw [firebrandAngularFactor_of_cos_pos h]
  exact Real.exp_pos _

/-- Global upper bound `firebrandAngularFactor φ φBar ≤ exp(-1)`. -/
theorem firebrandAngularFactor_le_exp_neg_one (φ φBar : ℝ) :
    firebrandAngularFactor φ φBar ≤ Real.exp (-1) := by
  by_cases h : 0 < Real.cos (φ - φBar)
  · rw [firebrandAngularFactor_of_cos_pos h]
    have hone_le : 1 ≤ 1 / Real.cos (φ - φBar) :=
      one_le_one_div h (Real.cos_le_one (φ - φBar))
    have hneg : -1 / Real.cos (φ - φBar) ≤ -1 := by
      simpa only [neg_div] using neg_le_neg hone_le
    exact Real.exp_le_exp.mpr hneg
  · rw [firebrandAngularFactor_of_cos_nonpos (not_lt.mp h)]
    exact (Real.exp_pos _).le

/-- `firebrandAngularFactor` attains its global maximum $\exp(-1)$ at $\varphi = \bar\varphi$. -/
theorem firebrandAngularFactor_le_self (φ φBar : ℝ) :
    firebrandAngularFactor φ φBar ≤ firebrandAngularFactor φBar φBar := by
  rw [firebrandAngularFactor_self]
  exact firebrandAngularFactor_le_exp_neg_one φ φBar

/-- Strict bound `firebrandAngularFactor φ φBar < 1` for all angles $\varphi, \bar\varphi \in
\mathbb{R}$. -/
theorem firebrandAngularFactor_lt_one (φ φBar : ℝ) : firebrandAngularFactor φ φBar < 1 := by
  exact (firebrandAngularFactor_le_exp_neg_one φ φBar).trans_lt
    (Real.exp_lt_one_iff.mpr (by norm_num))

end Papers.arxiv_2309_00660

end
