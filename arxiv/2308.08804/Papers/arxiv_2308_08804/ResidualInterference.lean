module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Derrick Wing
   Kwan Ng, Ravikant Saini, "Secrecy Outage Probability Analysis for Downlink Untrusted NOMA
   Under Practical SIC Error", arXiv:2308.08804 (v1), https://arxiv.org/abs/2308.08804. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08804.ChannelAndRates

/-!
# Conventional and Proposed Residual Interference SINR Models for Untrusted NOMA

Formalizes Section 3 of `arXiv:2308.08804v1`: first-stage SIC decoding SINRs under decoding order
$\mathbf{D}_2$, conventional constant and fixed residual interference (RI) models, and the proposed
SINR-gap residual interference model, together with positivity, saturation bounds, threshold
continuity, perfect-SIC dominance, monotonicity in channel gains, antitonicity in sensitivity and
threshold SINR, and Borel measurability.

## Main declarations

* `Papers.«arxiv-2308.08804».sinr21`, `Papers.«arxiv-2308.08804».sinr12`,
  `Papers.«arxiv-2308.08804».sinr11Const`, `Papers.«arxiv-2308.08804».sinr22Const`,
  `Papers.«arxiv-2308.08804».sinr11Fixed`, `Papers.«arxiv-2308.08804».sinr22Fixed`: first-stage
  SINRs and conventional constant/fixed residual interference SINR models.
* `Papers.«arxiv-2308.08804».sinrThreshold`, `Papers.«arxiv-2308.08804».residualInterference`,
  `Papers.«arxiv-2308.08804».sinr11Imperfect`, `Papers.«arxiv-2308.08804».sinr11Perfect`,
  `Papers.«arxiv-2308.08804».sinr11Proposed`, `Papers.«arxiv-2308.08804».sinr22Imperfect`,
  `Papers.«arxiv-2308.08804».sinr22Perfect`, `Papers.«arxiv-2308.08804».sinr22Proposed`: proposed
  SINR-gap residual interference model and second-stage SINRs.
* `Papers.«arxiv-2308.08804».decodingOrderSINR`,
  `Papers.«arxiv-2308.08804».decodingOrderSecrecyRate`,
  `Papers.«arxiv-2308.08804».decodingOrderTwo_optimal_secrecyRate`: general decoding-order SINRs
  and optimality of $\mathbf{D}_2$ for physical-layer secrecy rate.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Sections `\label{section2}` and `\label{section3}`):

* Section 2.2 (`\label{DO}`): `userPowerFraction`, `decodingOrderSINR`,
  `decodingOrderSecrecyRate`, `decodingOrderTwo_optimal_secrecyRate`,
  `decodingOrderTwo_optimal_secrecyRate_fixed`.
* Section 3.1 (`\label{sinr21}`, `\label{sinr12}`): `sinr21`, `sinr11Const`, `sinr12`,
  `sinr22Const`, `sinr11Fixed`, `sinr22Fixed`, `sinr11Const_zero`, `sinr22Const_zero`,
  `sinr11Fixed_zero`, `sinr22Fixed_zero`, `sinr11Fixed_one`, `sinr22Fixed_one`.
* Section 3.2 (`\label{proposed_scheme}`, `\label{sinrP1}`, `\label{sinrP2}`): `sinrThreshold`,
  `residualInterference`, `sinr11Imperfect`, `sinr11Perfect`, `sinr11Proposed`,
  `sinr22Imperfect`, `sinr22Perfect`, `sinr22Proposed`, and their analytic and measurability
  properties.

-/

public section

namespace Papers.arxiv_2308_08804

section SINRModels

/-- First-stage SINR $\gamma_{21} = \frac{(1 - \alpha) x_1}{\alpha x_1 + \rho_t^{-1}}$ when
strong user $U_1$ decodes $U_2$'s signal under decoding order $\mathbf{D}_2$, as a function of
power allocation $\alpha$, transmit SNR $\rho_t$, and channel power gain $x_1 = |h_1|^2$. -/
noncomputable def sinr21 (α ρ_t x₁ : ℝ) : ℝ := (1 - α) * x₁ / (α * x₁ + ρ_t⁻¹)

theorem sinr21_def (α ρ_t x₁ : ℝ) :
    sinr21 α ρ_t x₁ = (1 - α) * x₁ / (α * x₁ + ρ_t⁻¹) := by rfl

/-- Second-stage SINR $\gamma_{11[C]} = \frac{\alpha x_1}{\Gamma_{21} + \rho_t^{-1}}$ at $U_1$
under the conventional constant residual interference model with constant RI $\Gamma_{21}$. -/
noncomputable def sinr11Const (α ρ_t Γ₂₁ x₁ : ℝ) : ℝ := α * x₁ / (Γ₂₁ + ρ_t⁻¹)

theorem sinr11Const_def (α ρ_t Γ₂₁ x₁ : ℝ) :
    sinr11Const α ρ_t Γ₂₁ x₁ = α * x₁ / (Γ₂₁ + ρ_t⁻¹) := by rfl

/-- First-stage SINR $\gamma_{12} = \frac{\alpha x_2}{(1 - \alpha) x_2 + \rho_t^{-1}}$ when
weak user $U_2$ decodes $U_1$'s signal under decoding order $\mathbf{D}_2$, as a function of
power allocation $\alpha$, transmit SNR $\rho_t$, and channel power gain $x_2 = |h_2|^2$. -/
noncomputable def sinr12 (α ρ_t x₂ : ℝ) : ℝ := α * x₂ / ((1 - α) * x₂ + ρ_t⁻¹)

theorem sinr12_def (α ρ_t x₂ : ℝ) :
    sinr12 α ρ_t x₂ = α * x₂ / ((1 - α) * x₂ + ρ_t⁻¹) := by rfl

/-- Second-stage SINR $\gamma_{22[C]} = \frac{(1 - \alpha) x_2}{\Gamma_{12} + \rho_t^{-1}}$
at $U_2$ under the conventional constant residual interference model with constant RI
$\Gamma_{12}$. -/
noncomputable def sinr22Const (α ρ_t Γ₁₂ x₂ : ℝ) : ℝ := (1 - α) * x₂ / (Γ₁₂ + ρ_t⁻¹)

theorem sinr22Const_def (α ρ_t Γ₁₂ x₂ : ℝ) :
    sinr22Const α ρ_t Γ₁₂ x₂ = (1 - α) * x₂ / (Γ₁₂ + ρ_t⁻¹) := by rfl

/-- Second-stage SINR $\gamma_{11[F]} = \frac{\alpha x_1}{\beta (1 - \alpha) x_1 + \rho_t^{-1}}$
at $U_1$ under the conventional fixed residual interference model with fractional residual error
coefficient $\beta \in [0, 1]$. -/
noncomputable def sinr11Fixed (α ρ_t β x₁ : ℝ) : ℝ :=
  α * x₁ / (β * (1 - α) * x₁ + ρ_t⁻¹)

theorem sinr11Fixed_def (α ρ_t β x₁ : ℝ) :
    sinr11Fixed α ρ_t β x₁ = α * x₁ / (β * (1 - α) * x₁ + ρ_t⁻¹) := by rfl

/-- Second-stage SINR $\gamma_{22[F]} = \frac{(1 - \alpha) x_2}{\beta \alpha x_2 + \rho_t^{-1}}$
at $U_2$ under the conventional fixed residual interference model with fractional residual error
coefficient $\beta \in [0, 1]$. -/
noncomputable def sinr22Fixed (α ρ_t β x₂ : ℝ) : ℝ :=
  (1 - α) * x₂ / (β * α * x₂ + ρ_t⁻¹)

theorem sinr22Fixed_def (α ρ_t β x₂ : ℝ) :
    sinr22Fixed α ρ_t β x₂ = (1 - α) * x₂ / (β * α * x₂ + ρ_t⁻¹) := by rfl

/-- SINR decoding threshold $\gamma_{\mathrm{th}} = 2^{R_{\mathrm{th}}} - 1$ corresponding to
target rate $R_{\mathrm{th}}$. -/
noncomputable def sinrThreshold (R_th : ℝ) : ℝ := 2 ^ R_th - 1

theorem sinrThreshold_def (R_th : ℝ) : sinrThreshold R_th = 2 ^ R_th - 1 := by rfl

/-- The SINR threshold $\gamma_{\mathrm{th}} = 2^{R_{\mathrm{th}}} - 1$ is nonnegative for
nonnegative target rate $R_{\mathrm{th}} \ge 0$. -/
theorem sinrThreshold_nonneg {R_th : ℝ} (hR : 0 ≤ R_th) : 0 ≤ sinrThreshold R_th := by
  exact sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hR)

/-- The SINR threshold $\gamma_{\mathrm{th}} = 2^{R_{\mathrm{th}}} - 1$ is strictly positive
for strictly positive target rate $R_{\mathrm{th}} > 0$. -/
theorem sinrThreshold_pos {R_th : ℝ} (hR : 0 < R_th) : 0 < sinrThreshold R_th := by
  exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)

/-- The SINR threshold $\gamma_{\mathrm{th}} = 2^{R_{\mathrm{th}}} - 1$ is strictly increasing
in the target rate $R_{\mathrm{th}}$. -/
theorem sinrThreshold_strictMono : StrictMono sinrThreshold := by
  exact fun _ _ hab ↦ sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hab) 1

/-- Rate-threshold equivalence
$R_{nm} \ge R_{\mathrm{th}} \iff \gamma_{nm} \ge \gamma_{\mathrm{th}}$ for $\gamma_{nm} > -1$. -/
theorem achievableRate_ge_iff_sinrThreshold_le {γ R_th : ℝ} (hγ : -1 < γ) :
    R_th ≤ achievableRate γ ↔ sinrThreshold R_th ≤ γ := by
  rw [achievableRate_def, sinrThreshold_def, sub_le_iff_le_add',
    Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]

/-- Proposed SINR-gap residual interference $\max(\gamma_{\mathrm{th}} - \gamma_{nm}, 0) \zeta$,
parametrized by threshold SINR $\gamma_{\mathrm{th}}$, first-stage achieved SINR $\gamma_{nm}$,
and SIC sensitivity parameter $\zeta$. -/
noncomputable def residualInterference (γ_th γ_nm ζ : ℝ) : ℝ := max (γ_th - γ_nm) 0 * ζ

theorem residualInterference_def (γ_th γ_nm ζ : ℝ) :
    residualInterference γ_th γ_nm ζ = max (γ_th - γ_nm) 0 * ζ := by rfl

/-- In the imperfect SIC regime ($\gamma_{nm} < \gamma_{\mathrm{th}}$), the residual
interference equals $(\gamma_{\mathrm{th}} - \gamma_{nm}) \zeta$. -/
theorem residualInterference_of_lt {γ_th γ_nm ζ : ℝ} (h : γ_nm < γ_th) :
    residualInterference γ_th γ_nm ζ = (γ_th - γ_nm) * ζ := by
  rw [residualInterference_def, max_eq_left (sub_nonneg.mpr h.le)]

/-- In the perfect SIC regime ($\gamma_{\mathrm{th}} \le \gamma_{nm}$), the residual
interference vanishes. -/
theorem residualInterference_of_le {γ_th γ_nm ζ : ℝ} (h : γ_th ≤ γ_nm) :
    residualInterference γ_th γ_nm ζ = 0 := by
  rw [residualInterference_def, max_eq_right (sub_nonpos.mpr h), zero_mul]

/-- For nonnegative sensitivity parameter $\zeta \ge 0$, the residual interference is
nonnegative. -/
theorem residualInterference_nonneg {γ_th γ_nm ζ : ℝ} (hζ : 0 ≤ ζ) :
    0 ≤ residualInterference γ_th γ_nm ζ := by
  exact mul_nonneg (le_max_right _ _) hζ

/-- Imperfect-SIC branch $\gamma_{11[P]}^i =
\frac{\alpha x_1}{(\gamma_{\mathrm{th}} - \gamma_{21}) \zeta + \rho_t^{-1}}$ of the proposed
second-stage SINR at strong user $U_1$. -/
noncomputable def sinr11Imperfect (α ρ_t γ_th ζ x₁ : ℝ) : ℝ :=
  α * x₁ / ((γ_th - sinr21 α ρ_t x₁) * ζ + ρ_t⁻¹)

theorem sinr11Imperfect_def (α ρ_t γ_th ζ x₁ : ℝ) :
    sinr11Imperfect α ρ_t γ_th ζ x₁ =
      α * x₁ / ((γ_th - sinr21 α ρ_t x₁) * ζ + ρ_t⁻¹) := by rfl

/-- Perfect-SIC branch $\gamma_{11[P]}^p = \alpha x_1 \rho_t$ of the proposed second-stage SINR
at strong user $U_1$. -/
noncomputable def sinr11Perfect (α ρ_t x₁ : ℝ) : ℝ := α * x₁ * ρ_t

theorem sinr11Perfect_def (α ρ_t x₁ : ℝ) :
    sinr11Perfect α ρ_t x₁ = α * x₁ * ρ_t := by rfl

/-- Proposed second-stage SINR $\gamma_{11[P]}$ at strong user $U_1$, switching between
`sinr11Imperfect` when $\gamma_{21} < \gamma_{\mathrm{th}}$ and `sinr11Perfect` when
$\gamma_{21} \ge \gamma_{\mathrm{th}}$. -/
noncomputable def sinr11Proposed (α ρ_t γ_th ζ x₁ : ℝ) : ℝ :=
  if sinr21 α ρ_t x₁ < γ_th then sinr11Imperfect α ρ_t γ_th ζ x₁
  else sinr11Perfect α ρ_t x₁

theorem sinr11Proposed_def (α ρ_t γ_th ζ x₁ : ℝ) :
    sinr11Proposed α ρ_t γ_th ζ x₁ =
      if sinr21 α ρ_t x₁ < γ_th then sinr11Imperfect α ρ_t γ_th ζ x₁
      else sinr11Perfect α ρ_t x₁ := by rfl

/-- Imperfect-SIC branch $\gamma_{22[P]}^i =
\frac{(1 - \alpha) x_2}{(\gamma_{\mathrm{th}} - \gamma_{12}) \zeta + \rho_t^{-1}}$ of the
proposed second-stage SINR at weak user $U_2$. -/
noncomputable def sinr22Imperfect (α ρ_t γ_th ζ x₂ : ℝ) : ℝ :=
  (1 - α) * x₂ / ((γ_th - sinr12 α ρ_t x₂) * ζ + ρ_t⁻¹)

theorem sinr22Imperfect_def (α ρ_t γ_th ζ x₂ : ℝ) :
    sinr22Imperfect α ρ_t γ_th ζ x₂ =
      (1 - α) * x₂ / ((γ_th - sinr12 α ρ_t x₂) * ζ + ρ_t⁻¹) := by rfl

/-- Perfect-SIC branch $\gamma_{22[P]}^p = (1 - \alpha) x_2 \rho_t$ of the proposed second-stage
SINR at weak user $U_2$. -/
noncomputable def sinr22Perfect (α ρ_t x₂ : ℝ) : ℝ := (1 - α) * x₂ * ρ_t

theorem sinr22Perfect_def (α ρ_t x₂ : ℝ) :
    sinr22Perfect α ρ_t x₂ = (1 - α) * x₂ * ρ_t := by rfl

/-- Proposed second-stage SINR $\gamma_{22[P]}$ at weak user $U_2$, switching between
`sinr22Imperfect` when $\gamma_{12} < \gamma_{\mathrm{th}}$ and `sinr22Perfect` when
$\gamma_{12} \ge \gamma_{\mathrm{th}}$. -/
noncomputable def sinr22Proposed (α ρ_t γ_th ζ x₂ : ℝ) : ℝ :=
  if sinr12 α ρ_t x₂ < γ_th then sinr22Imperfect α ρ_t γ_th ζ x₂
  else sinr22Perfect α ρ_t x₂

theorem sinr22Proposed_def (α ρ_t γ_th ζ x₂ : ℝ) :
    sinr22Proposed α ρ_t γ_th ζ x₂ =
      if sinr12 α ρ_t x₂ < γ_th then sinr22Imperfect α ρ_t γ_th ζ x₂
      else sinr22Perfect α ρ_t x₂ := by rfl

/-- Exchange symmetry $\gamma_{12}(\alpha, \rho_t, x) = \gamma_{21}(1 - \alpha, \rho_t, x)$. -/
theorem sinr12_eq_sinr21 (α ρ_t x : ℝ) :
    sinr12 α ρ_t x = sinr21 (1 - α) ρ_t x := by
  rw [sinr12_def, sinr21_def, sub_sub_cancel]

/-- Exchange symmetry $\gamma_{21}(\alpha, \rho_t, x) = \gamma_{12}(1 - \alpha, \rho_t, x)$. -/
theorem sinr21_eq_sinr12 (α ρ_t x : ℝ) :
    sinr21 α ρ_t x = sinr12 (1 - α) ρ_t x := by
  rw [sinr21_def, sinr12_def, sub_sub_cancel]

/-- Exchange symmetry $\gamma_{22[P]}^i(\alpha) = \gamma_{11[P]}^i(1 - \alpha)$. -/
theorem sinr22Imperfect_eq_sinr11Imperfect (α ρ_t γ_th ζ x : ℝ) :
    sinr22Imperfect α ρ_t γ_th ζ x = sinr11Imperfect (1 - α) ρ_t γ_th ζ x := by
  rw [sinr22Imperfect_def, sinr11Imperfect_def, sinr12_eq_sinr21]

/-- Exchange symmetry $\gamma_{22[P]}^p(\alpha) = \gamma_{11[P]}^p(1 - \alpha)$. -/
theorem sinr22Perfect_eq_sinr11Perfect (α ρ_t x : ℝ) :
    sinr22Perfect α ρ_t x = sinr11Perfect (1 - α) ρ_t x := by
  rw [sinr22Perfect_def, sinr11Perfect_def]

/-- Exchange symmetry $\gamma_{22[P]}(\alpha) = \gamma_{11[P]}(1 - \alpha)$. -/
theorem sinr22Proposed_eq_sinr11Proposed (α ρ_t γ_th ζ x : ℝ) :
    sinr22Proposed α ρ_t γ_th ζ x = sinr11Proposed (1 - α) ρ_t γ_th ζ x := by
  rw [sinr22Proposed_def, sinr11Proposed_def, sinr12_eq_sinr21,
    sinr22Imperfect_eq_sinr11Imperfect, sinr22Perfect_eq_sinr11Perfect]

@[simp]
theorem sinr11Const_zero (α ρ_t x₁ : ℝ) :
    sinr11Const α ρ_t 0 x₁ = sinr11Perfect α ρ_t x₁ := by
  simp [sinr11Const_def, sinr11Perfect_def]

@[simp]
theorem sinr22Const_zero (α ρ_t x₂ : ℝ) :
    sinr22Const α ρ_t 0 x₂ = sinr22Perfect α ρ_t x₂ := by
  simp [sinr22Const_def, sinr22Perfect_def]

@[simp]
theorem sinr11Fixed_zero (α ρ_t x₁ : ℝ) :
    sinr11Fixed α ρ_t 0 x₁ = sinr11Perfect α ρ_t x₁ := by
  simp [sinr11Fixed_def, sinr11Perfect_def]

@[simp]
theorem sinr22Fixed_zero (α ρ_t x₂ : ℝ) :
    sinr22Fixed α ρ_t 0 x₂ = sinr22Perfect α ρ_t x₂ := by
  simp [sinr22Fixed_def, sinr22Perfect_def]

@[simp]
theorem sinr11Fixed_one (α ρ_t x₁ : ℝ) :
    sinr11Fixed α ρ_t 1 x₁ = sinr12 α ρ_t x₁ := by
  simp [sinr11Fixed_def, sinr12_def]

@[simp]
theorem sinr22Fixed_one (α ρ_t x₂ : ℝ) :
    sinr22Fixed α ρ_t 1 x₂ = sinr21 α ρ_t x₂ := by
  simp [sinr22Fixed_def, sinr21_def]

@[simp]
theorem sinr11Proposed_zero_zeta (α ρ_t γ_th x₁ : ℝ) :
    sinr11Proposed α ρ_t γ_th 0 x₁ = sinr11Perfect α ρ_t x₁ := by
  simp [sinr11Proposed_def, sinr11Imperfect_def, sinr11Perfect_def]

@[simp]
theorem sinr22Proposed_zero_zeta (α ρ_t γ_th x₂ : ℝ) :
    sinr22Proposed α ρ_t γ_th 0 x₂ = sinr22Perfect α ρ_t x₂ := by
  simp [sinr22Proposed_def, sinr22Imperfect_def, sinr22Perfect_def]

/-- Unified expression of `sinr11Proposed` in terms of `residualInterference`. -/
theorem sinr11Proposed_eq_div_residualInterference (α ρ_t γ_th ζ x₁ : ℝ) :
    sinr11Proposed α ρ_t γ_th ζ x₁ =
      α * x₁ / (residualInterference γ_th (sinr21 α ρ_t x₁) ζ + ρ_t⁻¹) := by
  rw [sinr11Proposed_def]
  split_ifs with h
  · rw [sinr11Imperfect_def, residualInterference_of_lt h]
  · rw [sinr11Perfect_def, residualInterference_of_le (not_lt.mp h), zero_add, div_inv_eq_mul]

/-- Unified expression of `sinr22Proposed` in terms of `residualInterference`. -/
theorem sinr22Proposed_eq_div_residualInterference (α ρ_t γ_th ζ x₂ : ℝ) :
    sinr22Proposed α ρ_t γ_th ζ x₂ =
      (1 - α) * x₂ / (residualInterference γ_th (sinr12 α ρ_t x₂) ζ + ρ_t⁻¹) := by
  rw [sinr22Proposed_def]
  split_ifs with h
  · rw [sinr22Imperfect_def, residualInterference_of_lt h]
  · rw [sinr22Perfect_def, residualInterference_of_le (not_lt.mp h), zero_add, div_inv_eq_mul]

/-- Nonnegativity of first-stage SINR $\gamma_{21}$ for $\alpha \in [0, 1]$, $\rho_t \ge 0$, and
$x_1 \ge 0$. -/
theorem sinr21_nonneg {α ρ_t x₁ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 ≤ ρ_t)
    (hx₁ : 0 ≤ x₁) :
    0 ≤ sinr21 α ρ_t x₁ := by
  rw [sinr21_def]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) hx₁)
    (add_nonneg (mul_nonneg hα₀ hx₁) (inv_nonneg.mpr hρ))

/-- Positivity of first-stage SINR $\gamma_{21}$ for $\alpha \in [0, 1)$, $\rho_t > 0$, and
$x_1 > 0$. -/
theorem sinr21_pos {α ρ_t x₁ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hx₁ : 0 < x₁) :
    0 < sinr21 α ρ_t x₁ := by
  rw [sinr21_def]
  exact div_pos (mul_pos (sub_pos.mpr hα₁) hx₁)
    (add_pos_of_nonneg_of_pos (mul_nonneg hα₀ hx₁.le) (inv_pos.mpr hρ))

/-- High-gain ceiling $\gamma_{21}(x_1) < (1 - \alpha) / \alpha$ for $\alpha \in (0, 1)$,
$\rho_t > 0$, and $x_1 \ge 0$. -/
theorem sinr21_lt_div {α ρ_t x₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hx₁ : 0 ≤ x₁) :
    sinr21 α ρ_t x₁ < (1 - α) / α := by
  rw [sinr21_def, div_lt_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hα₀.le hx₁)
    (inv_pos.mpr hρ)) hα₀]
  have hpos : 0 < (1 - α) * ρ_t⁻¹ := mul_pos (sub_pos.mpr hα₁) (inv_pos.mpr hρ)
  nlinarith

/-- Nonnegativity of first-stage SINR $\gamma_{12}$ for $\alpha \in [0, 1]$, $\rho_t \ge 0$, and
$x_2 \ge 0$. -/
theorem sinr12_nonneg {α ρ_t x₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 ≤ ρ_t)
    (hx₂ : 0 ≤ x₂) :
    0 ≤ sinr12 α ρ_t x₂ := by
  rw [sinr12_def]
  exact div_nonneg (mul_nonneg hα₀ hx₂)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) hx₂) (inv_nonneg.mpr hρ))

/-- Positivity of first-stage SINR $\gamma_{12}$ for $\alpha \in (0, 1]$, $\rho_t > 0$, and
$x_2 > 0$. -/
theorem sinr12_pos {α ρ_t x₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hx₂ : 0 < x₂) :
    0 < sinr12 α ρ_t x₂ := by
  rw [sinr12_def]
  exact div_pos (mul_pos hα₀ hx₂)
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα₁) hx₂.le) (inv_pos.mpr hρ))

/-- High-gain ceiling $\gamma_{12}(x_2) < \alpha / (1 - \alpha)$ for $\alpha \in (0, 1)$,
$\rho_t > 0$, and $x_2 \ge 0$. -/
theorem sinr12_lt_div {α ρ_t x₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hx₂ : 0 ≤ x₂) :
    sinr12 α ρ_t x₂ < α / (1 - α) := by
  rw [sinr12_eq_sinr21]
  have h := sinr21_lt_div (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hx₂
  simpa only [sub_sub_cancel] using h

/-- Nonnegativity of the proposed second-stage SINR $\gamma_{11[P]}$ for $\alpha \ge 0$,
$\rho_t \ge 0$, $\zeta \ge 0$, and $x_1 \ge 0$. -/
theorem sinr11Proposed_nonneg {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) :
    0 ≤ sinr11Proposed α ρ_t γ_th ζ x₁ := by
  rw [sinr11Proposed_eq_div_residualInterference]
  exact div_nonneg (mul_nonneg hα hx₁)
    (add_nonneg (residualInterference_nonneg hζ) (inv_nonneg.mpr hρ))

/-- Positivity of the proposed second-stage SINR $\gamma_{11[P]}$ for $\alpha > 0$,
$\rho_t > 0$, $\zeta \ge 0$, and $x_1 > 0$. -/
theorem sinr11Proposed_pos {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 < α) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 < x₁) :
    0 < sinr11Proposed α ρ_t γ_th ζ x₁ := by
  rw [sinr11Proposed_eq_div_residualInterference]
  exact div_pos (mul_pos hα hx₁)
    (add_pos_of_nonneg_of_pos (residualInterference_nonneg hζ) (inv_pos.mpr hρ))

/-- Nonnegativity of the proposed second-stage SINR $\gamma_{22[P]}$ for $\alpha \le 1$,
$\rho_t \ge 0$, $\zeta \ge 0$, and $x_2 \ge 0$. -/
theorem sinr22Proposed_nonneg {α ρ_t γ_th ζ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 ≤ ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 ≤ x₂) :
    0 ≤ sinr22Proposed α ρ_t γ_th ζ x₂ := by
  rw [sinr22Proposed_eq_div_residualInterference]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hα) hx₂)
    (add_nonneg (residualInterference_nonneg hζ) (inv_nonneg.mpr hρ))

/-- Positivity of the proposed second-stage SINR $\gamma_{22[P]}$ for $\alpha < 1$,
$\rho_t > 0$, $\zeta \ge 0$, and $x_2 > 0$. -/
theorem sinr22Proposed_pos {α ρ_t γ_th ζ x₂ : ℝ} (hα : α < 1) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 < x₂) :
    0 < sinr22Proposed α ρ_t γ_th ζ x₂ := by
  rw [sinr22Proposed_eq_div_residualInterference]
  exact div_pos (mul_pos (sub_pos.mpr hα) hx₂)
    (add_pos_of_nonneg_of_pos (residualInterference_nonneg hζ) (inv_pos.mpr hρ))

/-- Nonnegativity of the imperfect-SIC branch $\gamma_{11[P]}^i$ when $\gamma_{21} \le
\gamma_{\mathrm{th}}$, $\alpha \ge 0$, $\rho_t \ge 0$, $\zeta \ge 0$, and $x_1 \ge 0$. -/
theorem sinr11Imperfect_nonneg {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) (hγ : sinr21 α ρ_t x₁ ≤ γ_th) :
    0 ≤ sinr11Imperfect α ρ_t γ_th ζ x₁ := by
  rw [sinr11Imperfect_def]
  exact div_nonneg (mul_nonneg hα hx₁)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hζ) (inv_nonneg.mpr hρ))

/-- Positivity of the imperfect-SIC branch $\gamma_{11[P]}^i$ when $\gamma_{21} \le
\gamma_{\mathrm{th}}$, $\alpha > 0$, $\rho_t > 0$, $\zeta \ge 0$, and $x_1 > 0$. -/
theorem sinr11Imperfect_pos {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 < α) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 < x₁) (hγ : sinr21 α ρ_t x₁ ≤ γ_th) :
    0 < sinr11Imperfect α ρ_t γ_th ζ x₁ := by
  rw [sinr11Imperfect_def]
  exact div_pos (mul_pos hα hx₁)
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ) hζ) (inv_pos.mpr hρ))

/-- Nonnegativity of the imperfect-SIC branch $\gamma_{22[P]}^i$ when $\gamma_{12} \le
\gamma_{\mathrm{th}}$, $\alpha \le 1$, $\rho_t \ge 0$, $\zeta \ge 0$, and $x_2 \ge 0$. -/
theorem sinr22Imperfect_nonneg {α ρ_t γ_th ζ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 ≤ ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 ≤ x₂) (hγ : sinr12 α ρ_t x₂ ≤ γ_th) :
    0 ≤ sinr22Imperfect α ρ_t γ_th ζ x₂ := by
  rw [sinr22Imperfect_def]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hα) hx₂)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hζ) (inv_nonneg.mpr hρ))

/-- Positivity of the imperfect-SIC branch $\gamma_{22[P]}^i$ when $\gamma_{12} \le
\gamma_{\mathrm{th}}$, $\alpha < 1$, $\rho_t > 0$, $\zeta \ge 0$, and $x_2 > 0$. -/
theorem sinr22Imperfect_pos {α ρ_t γ_th ζ x₂ : ℝ} (hα : α < 1) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 < x₂) (hγ : sinr12 α ρ_t x₂ ≤ γ_th) :
    0 < sinr22Imperfect α ρ_t γ_th ζ x₂ := by
  rw [sinr22Imperfect_def]
  exact div_pos (mul_pos (sub_pos.mpr hα) hx₂)
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ) hζ) (inv_pos.mpr hρ))

/-- Nonnegativity of `sinr11Perfect` for $\alpha \ge 0$, $\rho_t \ge 0$, and $x_1 \ge 0$. -/
theorem sinr11Perfect_nonneg {α ρ_t x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ_t) (hx₁ : 0 ≤ x₁) :
    0 ≤ sinr11Perfect α ρ_t x₁ := by
  exact mul_nonneg (mul_nonneg hα hx₁) hρ

/-- Nonnegativity of `sinr22Perfect` for $\alpha \le 1$, $\rho_t \ge 0$, and $x_2 \ge 0$. -/
theorem sinr22Perfect_nonneg {α ρ_t x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 ≤ ρ_t) (hx₂ : 0 ≤ x₂) :
    0 ≤ sinr22Perfect α ρ_t x₂ := by
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) hx₂) hρ

/-- At the SIC decoding threshold $\gamma_{21} = \gamma_{\mathrm{th}}$, the imperfect-SIC
expression `sinr11Imperfect` agrees with the perfect-SIC expression `sinr11Perfect`. -/
theorem sinr11Imperfect_eq_sinr11Perfect_of_eq {α ρ_t γ_th ζ x₁ : ℝ}
    (h : sinr21 α ρ_t x₁ = γ_th) :
    sinr11Imperfect α ρ_t γ_th ζ x₁ = sinr11Perfect α ρ_t x₁ := by
  rw [sinr11Imperfect_def, h, sub_self, zero_mul, zero_add, div_inv_eq_mul, sinr11Perfect_def]

/-- At the SIC decoding threshold $\gamma_{12} = \gamma_{\mathrm{th}}$, the imperfect-SIC
expression `sinr22Imperfect` agrees with the perfect-SIC expression `sinr22Perfect`. -/
theorem sinr22Imperfect_eq_sinr22Perfect_of_eq {α ρ_t γ_th ζ x₂ : ℝ}
    (h : sinr12 α ρ_t x₂ = γ_th) :
    sinr22Imperfect α ρ_t γ_th ζ x₂ = sinr22Perfect α ρ_t x₂ := by
  rw [sinr22Imperfect_def, h, sub_self, zero_mul, zero_add, div_inv_eq_mul, sinr22Perfect_def]

/-- Dominance $\gamma_{11[P]}^i(x_1) \le \gamma_{11[P]}^p(x_1)$ on the imperfect-SIC region
$\gamma_{21}(x_1) \le \gamma_{\mathrm{th}}$. -/
theorem sinr11Imperfect_le_sinr11Perfect {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) (hγ : sinr21 α ρ_t x₁ ≤ γ_th) :
    sinr11Imperfect α ρ_t γ_th ζ x₁ ≤ sinr11Perfect α ρ_t x₁ := by
  rw [sinr11Imperfect_def, sinr11Perfect_def]
  have hle : α * x₁ / ((γ_th - sinr21 α ρ_t x₁) * ζ + ρ_t⁻¹) ≤ α * x₁ / ρ_t⁻¹ :=
    div_le_div_of_nonneg_left (mul_nonneg hα hx₁) (inv_pos.mpr hρ)
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hγ) hζ))
  simpa only [div_inv_eq_mul] using hle

/-- Dominance $\gamma_{22[P]}^i(x_2) \le \gamma_{22[P]}^p(x_2)$ on the imperfect-SIC region
$\gamma_{12}(x_2) \le \gamma_{\mathrm{th}}$. -/
theorem sinr22Imperfect_le_sinr22Perfect {α ρ_t γ_th ζ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 ≤ x₂) (hγ : sinr12 α ρ_t x₂ ≤ γ_th) :
    sinr22Imperfect α ρ_t γ_th ζ x₂ ≤ sinr22Perfect α ρ_t x₂ := by
  rw [sinr22Imperfect_eq_sinr11Imperfect, sinr22Perfect_eq_sinr11Perfect]
  rw [sinr12_eq_sinr21] at hγ
  exact sinr11Imperfect_le_sinr11Perfect (sub_nonneg.mpr hα) hρ hζ hx₂ hγ

/-- The proposed second-stage SINR at $U_1$ is bounded above by the perfect-SIC SINR whenever
$\alpha \ge 0$, $\rho_t > 0$, $\zeta \ge 0$, and $x_1 \ge 0$. -/
theorem sinr11Proposed_le_sinr11Perfect {α ρ_t γ_th ζ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) :
    sinr11Proposed α ρ_t γ_th ζ x₁ ≤ sinr11Perfect α ρ_t x₁ := by
  rw [sinr11Proposed_eq_div_residualInterference, sinr11Perfect_def]
  have hle : α * x₁ / (residualInterference γ_th (sinr21 α ρ_t x₁) ζ + ρ_t⁻¹) ≤
      α * x₁ / ρ_t⁻¹ :=
    div_le_div_of_nonneg_left (mul_nonneg hα hx₁) (inv_pos.mpr hρ)
      (le_add_of_nonneg_left (residualInterference_nonneg hζ))
  simpa only [div_inv_eq_mul] using hle

/-- The proposed second-stage SINR at $U_2$ is bounded above by the perfect-SIC SINR whenever
$\alpha \le 1$, $\rho_t > 0$, $\zeta \ge 0$, and $x_2 \ge 0$. -/
theorem sinr22Proposed_le_sinr22Perfect {α ρ_t γ_th ζ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 ≤ x₂) :
    sinr22Proposed α ρ_t γ_th ζ x₂ ≤ sinr22Perfect α ρ_t x₂ := by
  rw [sinr22Proposed_eq_div_residualInterference, sinr22Perfect_def]
  have hle : (1 - α) * x₂ / (residualInterference γ_th (sinr12 α ρ_t x₂) ζ + ρ_t⁻¹) ≤
      (1 - α) * x₂ / ρ_t⁻¹ :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hα) hx₂) (inv_pos.mpr hρ)
      (le_add_of_nonneg_left (residualInterference_nonneg hζ))
  simpa only [div_inv_eq_mul] using hle

private lemma linearFrac_mono {u v c x₁ x₂ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    u * x₁ / (v * x₁ + c) ≤ u * x₂ / (v * x₂ + c) := by
  have hd₁ : 0 < v * x₁ + c := add_pos_of_nonneg_of_pos (mul_nonneg hv hx₁) hc
  have hd₂ : 0 < v * x₂ + c := add_pos_of_nonneg_of_pos (mul_nonneg hv (hx₁.trans hx)) hc
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hdiff : u * x₂ * (v * x₁ + c) - u * x₁ * (v * x₂ + c) = u * c * (x₂ - x₁) := by ring
  linarith [mul_nonneg (mul_nonneg hu hc.le) (sub_nonneg.mpr hx)]

private lemma linearFrac_strictMono {u v c x₁ x₂ : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hc : 0 < c)
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) :
    u * x₁ / (v * x₁ + c) < u * x₂ / (v * x₂ + c) := by
  have hd₁ : 0 < v * x₁ + c := add_pos_of_nonneg_of_pos (mul_nonneg hv hx₁) hc
  have hd₂ : 0 < v * x₂ + c := add_pos_of_nonneg_of_pos (mul_nonneg hv (hx₁.trans hx.le)) hc
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : u * x₂ * (v * x₁ + c) - u * x₁ * (v * x₂ + c) = u * c * (x₂ - x₁) := by ring
  linarith [mul_pos (mul_pos hu hc) (sub_pos.mpr hx)]

/-- First-stage SINR $\gamma_{21}$ is strictly increasing in channel power gain $x_1 \ge 0$
for $\alpha \in [0, 1)$ and $\rho_t > 0$. -/
theorem sinr21_strictMono {α ρ_t x₁ x₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t)
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) :
    sinr21 α ρ_t x₁ < sinr21 α ρ_t x₂ := by
  exact linearFrac_strictMono (sub_pos.mpr hα₁) hα₀ (inv_pos.mpr hρ) hx₁ hx

/-- First-stage SINR $\gamma_{12}$ is strictly increasing in channel power gain $x_2 \ge 0$
for $\alpha \in (0, 1]$ and $\rho_t > 0$. -/
theorem sinr12_strictMono {α ρ_t x₁ x₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) :
    sinr12 α ρ_t x₁ < sinr12 α ρ_t x₂ := by
  exact linearFrac_strictMono hα₀ (sub_nonneg.mpr hα₁) (inv_pos.mpr hρ) hx₁ hx

private lemma residualInterference_mono {γ₁ γ₂ s₁ s₂ ζ₁ ζ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (hs : s₂ ≤ s₁) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    residualInterference γ₁ s₁ ζ₁ ≤ residualInterference γ₂ s₂ ζ₂ :=
  mul_le_mul (max_le_max_right 0 (sub_le_sub hγ hs)) hζ hζ₁ (le_max_right _ _)

private lemma div_mono_of_nonneg_of_pos {n₁ n₂ d₁ d₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn : n₁ ≤ n₂)
    (hd₂ : 0 < d₂) (hd : d₂ ≤ d₁) :
    n₁ / d₁ ≤ n₂ / d₂ :=
  (div_le_div_of_nonneg_right hn (hd₂.trans_le hd).le).trans
    (div_le_div_of_nonneg_left (hn₁.trans hn) hd₂ hd)

/-- The proposed second-stage SINR $\gamma_{11[P]}$ is monotone nondecreasing in channel power
gain $x_1 \ge 0$ for $\alpha \in [0, 1]$, $\rho_t > 0$, and $\zeta \ge 0$. -/
theorem sinr11Proposed_mono_gain {α ρ_t γ_th ζ x₁ x₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    sinr11Proposed α ρ_t γ_th ζ x₁ ≤ sinr11Proposed α ρ_t γ_th ζ x₂ := by
  rw [sinr11Proposed_eq_div_residualInterference, sinr11Proposed_eq_div_residualInterference]
  have h21 : sinr21 α ρ_t x₁ ≤ sinr21 α ρ_t x₂ :=
    linearFrac_mono (sub_nonneg.mpr hα₁) hα₀ (inv_pos.mpr hρ) hx₁ hx
  exact div_mono_of_nonneg_of_pos (mul_nonneg hα₀ hx₁) (mul_le_mul_of_nonneg_left hx hα₀)
    (add_pos_of_nonneg_of_pos (residualInterference_nonneg hζ) (inv_pos.mpr hρ))
    (add_le_add (residualInterference_mono le_rfl h21 hζ le_rfl) le_rfl)

/-- The proposed second-stage SINR $\gamma_{22[P]}$ is monotone nondecreasing in channel power
gain $x_2 \ge 0$ for $\alpha \in [0, 1]$, $\rho_t > 0$, and $\zeta \ge 0$. -/
theorem sinr22Proposed_mono_gain {α ρ_t γ_th ζ x₁ x₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    sinr22Proposed α ρ_t γ_th ζ x₁ ≤ sinr22Proposed α ρ_t γ_th ζ x₂ := by
  rw [sinr22Proposed_eq_sinr11Proposed, sinr22Proposed_eq_sinr11Proposed]
  exact sinr11Proposed_mono_gain (sub_nonneg.mpr hα₁) (sub_le_self 1 hα₀) hρ hζ hx₁ hx

/-- The proposed second-stage SINR $\gamma_{11[P]}$ is antitone in the SIC sensitivity parameter
$\zeta \ge 0$ for $\alpha \ge 0$, $\rho_t > 0$, and $x_1 \ge 0$. -/
theorem sinr11Proposed_antitone_zeta {α ρ_t γ_th ζ₁ ζ₂ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t)
    (hx₁ : 0 ≤ x₁) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    sinr11Proposed α ρ_t γ_th ζ₂ x₁ ≤ sinr11Proposed α ρ_t γ_th ζ₁ x₁ := by
  rw [sinr11Proposed_eq_div_residualInterference, sinr11Proposed_eq_div_residualInterference]
  exact div_le_div_of_nonneg_left (mul_nonneg hα hx₁)
    (add_pos_of_nonneg_of_pos (residualInterference_nonneg hζ₁) (inv_pos.mpr hρ))
    (add_le_add (residualInterference_mono le_rfl le_rfl hζ₁ hζ) le_rfl)

/-- The proposed second-stage SINR $\gamma_{22[P]}$ is antitone in the SIC sensitivity parameter
$\zeta \ge 0$ for $\alpha \le 1$, $\rho_t > 0$, and $x_2 \ge 0$. -/
theorem sinr22Proposed_antitone_zeta {α ρ_t γ_th ζ₁ ζ₂ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t)
    (hx₂ : 0 ≤ x₂) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    sinr22Proposed α ρ_t γ_th ζ₂ x₂ ≤ sinr22Proposed α ρ_t γ_th ζ₁ x₂ := by
  rw [sinr22Proposed_eq_sinr11Proposed, sinr22Proposed_eq_sinr11Proposed]
  exact sinr11Proposed_antitone_zeta (sub_nonneg.mpr hα) hρ hx₂ hζ₁ hζ

/-- The proposed second-stage SINR $\gamma_{11[P]}$ is antitone in the SINR threshold
$\gamma_{\mathrm{th}}$ for $\alpha \ge 0$, $\rho_t > 0$, $\zeta \ge 0$, and $x_1 \ge 0$. -/
theorem sinr11Proposed_antitone_gammaTh {α ρ_t γ₁ γ₂ ζ x₁ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₁ : 0 ≤ x₁) (hγ : γ₁ ≤ γ₂) :
    sinr11Proposed α ρ_t γ₂ ζ x₁ ≤ sinr11Proposed α ρ_t γ₁ ζ x₁ := by
  rw [sinr11Proposed_eq_div_residualInterference, sinr11Proposed_eq_div_residualInterference]
  exact div_le_div_of_nonneg_left (mul_nonneg hα hx₁)
    (add_pos_of_nonneg_of_pos (residualInterference_nonneg hζ) (inv_pos.mpr hρ))
    (add_le_add (residualInterference_mono hγ le_rfl hζ le_rfl) le_rfl)

/-- The proposed second-stage SINR $\gamma_{22[P]}$ is antitone in the SINR threshold
$\gamma_{\mathrm{th}}$ for $\alpha \le 1$, $\rho_t > 0$, $\zeta \ge 0$, and $x_2 \ge 0$. -/
theorem sinr22Proposed_antitone_gammaTh {α ρ_t γ₁ γ₂ ζ x₂ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ_t)
    (hζ : 0 ≤ ζ) (hx₂ : 0 ≤ x₂) (hγ : γ₁ ≤ γ₂) :
    sinr22Proposed α ρ_t γ₂ ζ x₂ ≤ sinr22Proposed α ρ_t γ₁ ζ x₂ := by
  rw [sinr22Proposed_eq_sinr11Proposed, sinr22Proposed_eq_sinr11Proposed]
  exact sinr11Proposed_antitone_gammaTh (sub_nonneg.mpr hα) hρ hζ hx₂ hγ

/-- Borel measurability of first-stage SINR $\gamma_{21}$ in channel power gain $x_1$. -/
@[fun_prop]
theorem measurable_sinr21 (α ρ_t : ℝ) : Measurable (sinr21 α ρ_t) := by
  rw [funext (sinr21_def α ρ_t)]
  fun_prop

/-- Borel measurability of first-stage SINR $\gamma_{12}$ in channel power gain $x_2$. -/
@[fun_prop]
theorem measurable_sinr12 (α ρ_t : ℝ) : Measurable (sinr12 α ρ_t) := by
  rw [funext (sinr12_def α ρ_t)]
  fun_prop

/-- Borel measurability of imperfect-SIC SINR $\gamma_{11[P]}^i$ in $x_1$. -/
@[fun_prop]
theorem measurable_sinr11Imperfect (α ρ_t γ_th ζ : ℝ) :
    Measurable (sinr11Imperfect α ρ_t γ_th ζ) := by
  rw [funext (sinr11Imperfect_def α ρ_t γ_th ζ)]
  fun_prop

/-- Borel measurability of perfect-SIC SINR $\gamma_{11[P]}^p$ in $x_1$. -/
@[fun_prop]
theorem measurable_sinr11Perfect (α ρ_t : ℝ) : Measurable (sinr11Perfect α ρ_t) := by
  rw [funext (sinr11Perfect_def α ρ_t)]
  fun_prop

/-- Borel measurability of proposed-model SINR $\gamma_{11[P]}$ in $x_1$. -/
@[fun_prop]
theorem measurable_sinr11Proposed (α ρ_t γ_th ζ : ℝ) :
    Measurable (sinr11Proposed α ρ_t γ_th ζ) := by
  rw [funext (sinr11Proposed_def α ρ_t γ_th ζ)]
  exact Measurable.ite (measurableSet_lt (measurable_sinr21 α ρ_t) measurable_const)
    (measurable_sinr11Imperfect α ρ_t γ_th ζ) (measurable_sinr11Perfect α ρ_t)

/-- Borel measurability of imperfect-SIC SINR $\gamma_{22[P]}^i$ in $x_2$. -/
@[fun_prop]
theorem measurable_sinr22Imperfect (α ρ_t γ_th ζ : ℝ) :
    Measurable (sinr22Imperfect α ρ_t γ_th ζ) := by
  rw [funext (sinr22Imperfect_def α ρ_t γ_th ζ)]
  fun_prop

/-- Borel measurability of perfect-SIC SINR $\gamma_{22[P]}^p$ in $x_2$. -/
@[fun_prop]
theorem measurable_sinr22Perfect (α ρ_t : ℝ) : Measurable (sinr22Perfect α ρ_t) := by
  rw [funext (sinr22Perfect_def α ρ_t)]
  fun_prop

/-- Borel measurability of proposed-model SINR $\gamma_{22[P]}$ in $x_2$. -/
@[fun_prop]
theorem measurable_sinr22Proposed (α ρ_t γ_th ζ : ℝ) :
    Measurable (sinr22Proposed α ρ_t γ_th ζ) := by
  rw [funext (sinr22Proposed_def α ρ_t γ_th ζ)]
  exact Measurable.ite (measurableSet_lt (measurable_sinr12 α ρ_t) measurable_const)
    (measurable_sinr22Imperfect α ρ_t γ_th ζ) (measurable_sinr22Perfect α ρ_t)

end SINRModels

section DecodingOrderOptimality

/-- Power allocation fraction $p_n$ assigned to user $U_n$: $\alpha$ for $n = 0$ ($U_1$) and
$1 - \alpha$ for $n = 1$ ($U_2$). -/
def userPowerFraction (α : ℝ) (n : Fin 2) : ℝ :=
  if n = 0 then α else 1 - α

@[simp]
theorem userPowerFraction_zero (α : ℝ) : userPowerFraction α 0 = α := by rfl

@[simp]
theorem userPowerFraction_one (α : ℝ) : userPowerFraction α 1 = 1 - α := by rfl

/-- Decoding SINR $\gamma_{nm}(\mathbf{D})$ when user $U_m$ decodes user $U_n$'s signal under
decoding order matrix $\mathbf{D}$, given power allocation $\alpha$, transmit SNR $\rho_t$,
channel power gains `x : Fin 2 → ℝ`, and stage-2 residual interference `ri m k` at $U_m$ after
cancelling $U_k$. -/
noncomputable def decodingOrderSINR (D : DecodingOrder) (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) (n m : Fin 2) : ℝ :=
  if D.toMatrix 0 m = n then
    userPowerFraction α n * x m / (userPowerFraction α (1 - n) * x m + ρ_t⁻¹)
  else
    userPowerFraction α n * x m / (ri m (D.toMatrix 0 m) + ρ_t⁻¹)

theorem decodingOrderSINR_def (D : DecodingOrder) (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) (n m : Fin 2) :
    decodingOrderSINR D α ρ_t ri x n m =
      if D.toMatrix 0 m = n then
        userPowerFraction α n * x m / (userPowerFraction α (1 - n) * x m + ρ_t⁻¹)
      else
        userPowerFraction α n * x m / (ri m (D.toMatrix 0 m) + ρ_t⁻¹) := by rfl

@[simp]
theorem decodingOrderSINR_two_10 (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    decodingOrderSINR decodingOrderTwo α ρ_t ri x 1 0 = sinr21 α ρ_t (x 0) := by
  simp [decodingOrderSINR_def, sinr21_def]

@[simp]
theorem decodingOrderSINR_two_01 (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    decodingOrderSINR decodingOrderTwo α ρ_t ri x 0 1 = sinr12 α ρ_t (x 1) := by
  simp [decodingOrderSINR_def, sinr12_def]

@[simp]
theorem decodingOrderSINR_two_00 (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    decodingOrderSINR decodingOrderTwo α ρ_t ri x 0 0 =
      sinr11Const α ρ_t (ri 0 1) (x 0) := by
  simp [decodingOrderSINR_def, sinr11Const_def]

@[simp]
theorem decodingOrderSINR_two_11 (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    decodingOrderSINR decodingOrderTwo α ρ_t ri x 1 1 =
      sinr22Const α ρ_t (ri 1 0) (x 1) := by
  simp [decodingOrderSINR_def, sinr22Const_def]

/-- Achievable secrecy rate $R_{sn}(\mathbf{D}) = R_{nn}(\mathbf{D}) - R_{nm}(\mathbf{D})$
for user $U_n$ ($m = 1 - n$) under decoding order $\mathbf{D}$. -/
noncomputable def decodingOrderSecrecyRate (D : DecodingOrder) (α ρ_t : ℝ)
    (ri : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (n : Fin 2) : ℝ :=
  secrecyRate (decodingOrderSINR D α ρ_t ri x n n)
    (decodingOrderSINR D α ρ_t ri x n (1 - n))

theorem decodingOrderSecrecyRate_def (D : DecodingOrder) (α ρ_t : ℝ) (ri : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) (n : Fin 2) :
    decodingOrderSecrecyRate D α ρ_t ri x n =
      secrecyRate (decodingOrderSINR D α ρ_t ri x n n)
        (decodingOrderSINR D α ρ_t ri x n (1 - n)) := by rfl

private lemma decodingOrderSINR_nonneg {D : DecodingOrder} {α ρ_t : ℝ}
    {ri : Fin 2 → Fin 2 → ℝ} {x : Fin 2 → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t)
    (hri : ∀ m k, 0 ≤ ri m k) (hx : ∀ m, 0 ≤ x m) (n m : Fin 2) :
    0 ≤ decodingOrderSINR D α ρ_t ri x n m := by
  have hp : ∀ k : Fin 2, 0 ≤ userPowerFraction α k := fun k ↦ by
    fin_cases k <;> simp [hα₀, sub_nonneg.mpr hα₁]
  rw [decodingOrderSINR_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (hp n) (hx m))
      (add_nonneg (mul_nonneg (hp (1 - n)) (hx m)) (inv_nonneg.mpr hρ.le))
  · exact div_nonneg (mul_nonneg (hp n) (hx m))
      (add_nonneg (hri m (D.toMatrix 0 m)) (inv_nonneg.mpr hρ.le))

/-- Optimality of decoding order $\mathbf{D}_2 = [2, 1; 1, 2]$ for physical-layer secrecy rate:
whenever stage-2 residual interference satisfies $0 \le \Gamma_{km} \le p_k x_m$ for all users,
$\mathbf{D}_2$ maximizes $R_{sn}(\mathbf{D})$ simultaneously for both users $n \in \{0, 1\}$ over
all four decoding orders. -/
theorem decodingOrderTwo_optimal_secrecyRate {α ρ_t : ℝ} {ri : Fin 2 → Fin 2 → ℝ}
    {x : Fin 2 → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hx : ∀ m, 0 ≤ x m)
    (hri_nonneg : ∀ m k, 0 ≤ ri m k)
    (hri_le : ∀ m k, ri m k ≤ userPowerFraction α k * x m)
    (D : DecodingOrder) (n : Fin 2) :
    decodingOrderSecrecyRate D α ρ_t ri x n ≤
      decodingOrderSecrecyRate decodingOrderTwo α ρ_t ri x n := by
  have hp : ∀ k : Fin 2, 0 ≤ userPowerFraction α k := fun k ↦ by
    fin_cases k <;> simp [hα₀, sub_nonneg.mpr hα₁]
  have hnot_two : ∀ u : Fin 2, decodingOrderTwo.toMatrix 0 u ≠ u := fun u ↦ by fin_cases u <;> simp
  have hother : ∀ (E : DecodingOrder) (u v : Fin 2),
      E.toMatrix 0 u ≠ v → E.toMatrix 0 u = 1 - v := by
    intro E u v hne
    rcases hE : E.toMatrix 0 u with ⟨k, hk⟩
    fin_cases v <;> interval_cases k <;> simp_all
  have hnn : decodingOrderSINR D α ρ_t ri x n n ≤
      decodingOrderSINR decodingOrderTwo α ρ_t ri x n n := by
    rw [decodingOrderSINR_def, decodingOrderSINR_def]
    have h2 : decodingOrderTwo.toMatrix 0 n = 1 - n := hother decodingOrderTwo n n (hnot_two n)
    have h2ne : 1 - n ≠ n := by fin_cases n <;> decide
    simp only [h2, h2ne, ↓reduceIte]
    split_ifs with h0
    · refine div_le_div_of_nonneg_left (mul_nonneg (hp n) (hx n)) ?_ ?_
      · exact add_pos_of_nonneg_of_pos (hri_nonneg n (1 - n)) (inv_pos.mpr hρ)
      · exact add_le_add_left (hri_le n (1 - n)) _
    · rw [hother D n n h0]
  have hnm : decodingOrderSINR decodingOrderTwo α ρ_t ri x n (1 - n) ≤
      decodingOrderSINR D α ρ_t ri x n (1 - n) := by
    have hstage1 : decodingOrderTwo.toMatrix 0 (1 - n) = n := by fin_cases n <;> simp
    rw [decodingOrderSINR_def, decodingOrderSINR_def]
    simp only [hstage1, ↓reduceIte]
    split_ifs with h0
    · exact le_rfl
    · rw [hother D (1 - n) n h0]
      refine div_le_div_of_nonneg_left (mul_nonneg (hp n) (hx (1 - n))) ?_ ?_
      · exact add_pos_of_nonneg_of_pos (hri_nonneg (1 - n) (1 - n)) (inv_pos.mpr hρ)
      · exact add_le_add_left (hri_le (1 - n) (1 - n)) _
  have hnn_pos : -1 < decodingOrderSINR D α ρ_t ri x n n := by
    linarith [decodingOrderSINR_nonneg hα₀ hα₁ hρ hri_nonneg hx (D := D) n n]
  have hnm_pos : -1 < decodingOrderSINR decodingOrderTwo α ρ_t ri x n (1 - n) := by
    linarith [decodingOrderSINR_nonneg hα₀ hα₁ hρ hri_nonneg hx (D := decodingOrderTwo) n (1 - n)]
  rw [decodingOrderSecrecyRate_def, decodingOrderSecrecyRate_def, secrecyRate_def, secrecyRate_def]
  exact sub_le_sub (achievableRate_mono hnn_pos hnn) (achievableRate_mono hnm_pos hnm)

/-- Under the fixed residual interference model ($\Gamma_{km} = \beta p_k x_m$ with
$\beta \in [0, 1]$), decoding order $\mathbf{D}_2$ achieves the maximum secrecy rate for both
users across all decoding orders. -/
theorem decodingOrderTwo_optimal_secrecyRate_fixed {α ρ_t β : ℝ} {x : Fin 2 → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hx : ∀ m, 0 ≤ x m) (D : DecodingOrder) (n : Fin 2) :
    let ri : Fin 2 → Fin 2 → ℝ := fun m k ↦ β * userPowerFraction α k * x m
    decodingOrderSecrecyRate D α ρ_t ri x n ≤
      decodingOrderSecrecyRate decodingOrderTwo α ρ_t ri x n := by
  intro ri
  have hp : ∀ k : Fin 2, 0 ≤ userPowerFraction α k := fun k ↦ by
    fin_cases k <;> simp [hα₀, sub_nonneg.mpr hα₁]
  refine decodingOrderTwo_optimal_secrecyRate hα₀ hα₁ hρ hx ?_ ?_ D n
  · intro m k
    exact mul_nonneg (mul_nonneg hβ₀ (hp k)) (hx m)
  · intro m k
    dsimp only [ri]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (hp k) (hx m)) hβ₁

end DecodingOrderOptimality

end Papers.arxiv_2308_08804

end
