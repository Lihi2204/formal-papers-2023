module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivangi Mittal, Yogesh M. Joshi, Sachin
   Shanbhag, "The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear",
   arXiv:2301.11131, https://arxiv.org/abs/2301.11131v1, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11131.GiesekusModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbative MAOS Expansion and Harmonic Intensities for the Giesekus Model

Formalizes the Medium Amplitude Oscillatory Shear (MAOS) perturbative expansion and harmonic
intensity scaling for the single-mode Giesekus constitutive model ($\eta_s = 0$), up to
$O(\gamma_0^3)$ in $\sigma_{12}$ and $O(\gamma_0^2)$ in $\sigma_{11}, \sigma_{22}, N_1, N_2$,
bridged directly to the constitutive definitions in `Papers.arxiv_2301_11131.GiesekusModel`.

## Main declarations

- **SAOS & normal stress coefficients**: `Papers.arxiv_2301_11131.maosG11'`,
  `Papers.arxiv_2301_11131.maosG11''`, `Papers.arxiv_2301_11131.maosG11'_eq_storageModulus`,
  `Papers.arxiv_2301_11131.maosG11''_eq_lossModulus`, `Papers.arxiv_2301_11131.maosQ20''`,
  `Papers.arxiv_2301_11131.maosQ22'`, `Papers.arxiv_2301_11131.maosQ22''`,
  `Papers.arxiv_2301_11131.maosP20''`, `Papers.arxiv_2301_11131.maosP22'`,
  `Papers.arxiv_2301_11131.maosP22''`, `Papers.arxiv_2301_11131.maosF20''`,
  `Papers.arxiv_2301_11131.maosF22'`, `Papers.arxiv_2301_11131.maosF22''`,
  `Papers.arxiv_2301_11131.maosS20''`, `Papers.arxiv_2301_11131.maosS22'`,
  `Papers.arxiv_2301_11131.maosS22''`, `Papers.arxiv_2301_11131.maosP20''_sub_maosQ20''`,
  `Papers.arxiv_2301_11131.maosP22'_sub_maosQ22'`,
  `Papers.arxiv_2301_11131.maosP22''_sub_maosQ22''`, `Papers.arxiv_2301_11131.maosF20''_pos`,
  `Papers.arxiv_2301_11131.maosS20''_neg`, `Papers.arxiv_2301_11131.maosS20''_alpha_zero`,
  `Papers.arxiv_2301_11131.maosS22'_alpha_zero`,
  `Papers.arxiv_2301_11131.maosS22''_alpha_zero`,
  `Papers.arxiv_2301_11131.maosS20''_injective_alpha`,
  `Papers.arxiv_2301_11131.maosF22''_ne_printed_ucm_cos`.
- **Third-order shear coefficients**: `Papers.arxiv_2301_11131.maosG31'`,
  `Papers.arxiv_2301_11131.maosG31''`, `Papers.arxiv_2301_11131.maosG33'`,
  `Papers.arxiv_2301_11131.maosG33'Printed`, `Papers.arxiv_2301_11131.maosG33''`,
  `*_alpha_zero`, `*_neg_de`, `Papers.arxiv_2301_11131.maosG33'_printed_not_even`.
- **Waveforms, constitutive bridges & ODEs**: `Papers.arxiv_2301_11131.maosOrder1Sigma12`,
  `Papers.arxiv_2301_11131.maosOrder2Sigma11`, `Papers.arxiv_2301_11131.maosOrder2Sigma22`,
  `Papers.arxiv_2301_11131.maosOrder3Sigma12`,
  `Papers.arxiv_2301_11131.maosOrder3Sigma12Printed`,
  `Papers.arxiv_2301_11131.maosSigma11`, `Papers.arxiv_2301_11131.maosSigma22`,
  `Papers.arxiv_2301_11131.maosSigma12`, `Papers.arxiv_2301_11131.maosN1`,
  `Papers.arxiv_2301_11131.maosN2`,
  `Papers.arxiv_2301_11131.maosOrder1Sigma12_mul_eq_saosShearStress`,
  `Papers.arxiv_2301_11131.maosN1_eq_ucmFirstNormalStress`,
  `Papers.arxiv_2301_11131.maos_order1_ode`, `Papers.arxiv_2301_11131.maos_order2_ode_11`,
  `Papers.arxiv_2301_11131.maos_order2_ode_22`, `Papers.arxiv_2301_11131.maos_order3_ode_12`,
  `Papers.arxiv_2301_11131.maos_full_ode_residual_exact`,
  `Papers.arxiv_2301_11131.maos_full_ode_residual_bound`,
  `Papers.arxiv_2301_11131.maos_giesekusResiduals_bound`,
  `Papers.arxiv_2301_11131.maosG33'_printed_counterexample`.
- **Intensity ratio $I_{3/1}$**: `Papers.arxiv_2301_11131.harmonicIntensity`,
  `Papers.arxiv_2301_11131.intensityRatio31`, `Papers.arxiv_2301_11131.maosFourierG1'`,
  `Papers.arxiv_2301_11131.maosFourierG1''`, `Papers.arxiv_2301_11131.maosFourierG3'`,
  `Papers.arxiv_2301_11131.maosFourierG3''`, `Papers.arxiv_2301_11131.maosSigma12_eq_fourier`,
  `Papers.arxiv_2301_11131.maos_intensityRatio31_tendsto`.

## Source correspondence

Corresponds to `giesekus.latex` (`arXiv:2301.11131v1`):
- **Sec. 1.1** (lines 174–242): `eq:SAOS` (`maosG11'_eq_storageModulus`,
  `maosG11''_eq_lossModulus`, `maosOrder1Sigma12_mul_eq_saosShearStress`), `eq:N1_ucm`
  (`maosN1_eq_ucmFirstNormalStress`, `maosF22''_ne_printed_ucm_cos`), `eq:shear`–
  `eq:n2_power_series` (`maosSigma12`, `maosN1`, `maosN2`, `maosSigma12_eq_fourier`), and $I_{3/1}$
  (`harmonicIntensity`, `intensityRatio31`, `maos_intensityRatio31_tendsto`).
- **Sec. 1.2** (lines 285–293): `eq:G1p_gurnon`, `eq:G11pp_gurnon`, $G_{33}'$, $G_{33}''$, and
  normal-stress modes (`maosG11'`, `maosG11''`, `maosG31'`, `maosG31''`, `maosG33'`,
  `maosG33'Printed`, `maosG33''`, `maosQ20''`–`maosP22''`).
- **Sec. 2.2** (lines 453–461): `eq:giesekus_eqn` (`maos_order1_ode`, `maos_order2_ode_11`,
  `maos_order2_ode_22`, `maos_order3_ode_12`, `maos_full_ode_residual_exact`,
  `maos_full_ode_residual_bound`, `maos_giesekusResiduals_bound`).
- **Sec. 3.2** (lines 815–824): UCM coincidence and $\alpha$-independence of $N_1$ in the MAOS
  limit (`maosN1_eq_ucmFirstNormalStress`), signs of $F_{20}'', S_{20}''$ (`maosF20''_pos`,
  `maosS20''_neg`), and $\alpha$-identifiability from $N_2$ (`maosS20''_injective_alpha`).

## Formalization notes

- Line 289 (`arXiv:2301.11131v1`) prints `30\De` instead of `30\De^2` in $G_{33}'/G$; `maosG33'` is
  repaired (`maos_order3_ode_12`), while `maosG33'Printed` differs at $G=1, \lambda=1,
  \alpha=3/10, \omega=2$, breaks evenness (`maosG33'_printed_not_even`), and gives residual
  $-432/78625$ at $t=0$ (`maosG33'_printed_counterexample`).
- Line 186 (`eq:N1_ucm`) prints `-G'(\omega) + G''(2\omega)/2` instead of
  `-G'(\omega) + G'(2\omega)/2` (line 819; `maosF22''`, `maosF22''_ne_printed_ucm_cos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11131

open Filter Topology

/-! ### 1. Linear (SAOS) and Second-Order Normal Stress MAOS Coefficients -/

/-- Linear storage modulus $G_{11}'(G, \mathrm{De}) = G\,\mathrm{De}^2 / (1 + \mathrm{De}^2)$. -/
def maosG11' (G De : ℝ) : ℝ := G * De ^ 2 / (1 + De ^ 2)
/-- Linear loss modulus $G_{11}''(G, \mathrm{De}) = G\,\mathrm{De} / (1 + \mathrm{De}^2)$. -/
def maosG11'' (G De : ℝ) : ℝ := G * De / (1 + De ^ 2)
/-- Second-order constant mode $Q_{20}''$ of $\sigma_{22}^{(2)}$ ($\eta_s = 0$). -/
def maosQ20'' (G α De : ℝ) : ℝ := -G * α * De ^ 2 / (2 * (1 + De ^ 2))
/-- Second-order $\sin(2\omega t)$ mode $Q_{22}'$ of $\sigma_{22}^{(2)}$ ($\eta_s = 0$). -/
def maosQ22' (G α De : ℝ) : ℝ :=
  G * α * De ^ 3 * (De ^ 2 - 2) / ((1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2))
/-- Second-order $\cos(2\omega t)$ mode $Q_{22}''$ of $\sigma_{22}^{(2)}$ ($\eta_s = 0$). -/
def maosQ22'' (G α De : ℝ) : ℝ :=
  G * α * De ^ 2 * (5 * De ^ 2 - 1) / (2 * (1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2))
/-- Second-order constant mode $P_{20}''$ of $\sigma_{11}^{(2)}$ ($\eta_s = 0$). -/
def maosP20'' (G α De : ℝ) : ℝ := maosG11' G De + maosQ20'' G α De
/-- Second-order $\sin(2\omega t)$ mode $P_{22}'$ of $\sigma_{11}^{(2)}$ ($\eta_s = 0$). -/
def maosP22' (G α De : ℝ) : ℝ :=
  G * De ^ 3 * (3 * (1 + De ^ 2) + α * (De ^ 2 - 2)) / ((1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2))
/-- Second-order $\cos(2\omega t)$ mode $P_{22}''$ of $\sigma_{11}^{(2)}$ ($\eta_s = 0$). -/
def maosP22'' (G α De : ℝ) : ℝ :=
  G * De ^ 2 * (2 * (1 + De ^ 2) * (1 - 2 * De ^ 2) + α * (5 * De ^ 2 - 1)) /
    (2 * (1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2))
/-- Second-order constant mode $F_{20}'' = G_{11}'$ of $N_1^{(2)}$. -/
def maosF20'' (G De : ℝ) : ℝ := maosG11' G De
/-- Second-order $\sin(2\omega t)$ mode $F_{22}'$ of $N_1^{(2)}$. -/
def maosF22' (G De : ℝ) : ℝ := maosG11'' G De - maosG11'' G (2 * De) / 2
/-- Second-order $\cos(2\omega t)$ mode $F_{22}''$ of $N_1^{(2)}$. -/
def maosF22'' (G De : ℝ) : ℝ := -maosG11' G De + maosG11' G (2 * De) / 2
/-- Second-order constant mode $S_{20}'' = Q_{20}''$ of $N_2^{(2)}$. -/
def maosS20'' (G α De : ℝ) : ℝ := maosQ20'' G α De
/-- Second-order $\sin(2\omega t)$ mode $S_{22}' = Q_{22}'$ of $N_2^{(2)}$. -/
def maosS22' (G α De : ℝ) : ℝ := maosQ22' G α De
/-- Second-order $\cos(2\omega t)$ mode $S_{22}'' = Q_{22}''$ of $N_2^{(2)}$. -/
def maosS22'' (G α De : ℝ) : ℝ := maosQ22'' G α De

theorem maosG11'_def (G De : ℝ) : maosG11' G De = G * De ^ 2 / (1 + De ^ 2) := by rw [maosG11']
theorem maosG11''_def (G De : ℝ) : maosG11'' G De = G * De / (1 + De ^ 2) := by rw [maosG11'']
theorem maosQ20''_def (G α De : ℝ) :
    maosQ20'' G α De = -G * α * De ^ 2 / (2 * (1 + De ^ 2)) := by rw [maosQ20'']
theorem maosQ22'_def (G α De : ℝ) : maosQ22' G α De =
    G * α * De ^ 3 * (De ^ 2 - 2) / ((1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2)) := by rw [maosQ22']
theorem maosQ22''_def (G α De : ℝ) : maosQ22'' G α De =
    G * α * De ^ 2 * (5 * De ^ 2 - 1) / (2 * (1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2)) := by
  rw [maosQ22'']
theorem maosP20''_def (G α De : ℝ) :
    maosP20'' G α De = maosG11' G De + maosQ20'' G α De := by rw [maosP20'']
theorem maosP22'_def (G α De : ℝ) : maosP22' G α De =
    G * De ^ 3 * (3 * (1 + De ^ 2) + α * (De ^ 2 - 2)) / ((1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2)) :=
  by rw [maosP22']
theorem maosP22''_def (G α De : ℝ) : maosP22'' G α De =
    G * De ^ 2 * (2 * (1 + De ^ 2) * (1 - 2 * De ^ 2) + α * (5 * De ^ 2 - 1)) /
      (2 * (1 + De ^ 2) ^ 2 * (1 + 4 * De ^ 2)) := by rw [maosP22'']
theorem maosF20''_def (G De : ℝ) : maosF20'' G De = maosG11' G De := by rw [maosF20'']
theorem maosF22'_def (G De : ℝ) :
    maosF22' G De = maosG11'' G De - maosG11'' G (2 * De) / 2 := by rw [maosF22']
theorem maosF22''_def (G De : ℝ) :
    maosF22'' G De = -maosG11' G De + maosG11' G (2 * De) / 2 := by rw [maosF22'']
theorem maosS20''_def (G α De : ℝ) : maosS20'' G α De = maosQ20'' G α De := by rw [maosS20'']
theorem maosS22'_def (G α De : ℝ) : maosS22' G α De = maosQ22' G α De := by rw [maosS22']
theorem maosS22''_def (G α De : ℝ) : maosS22'' G α De = maosQ22'' G α De := by rw [maosS22'']

@[simp] theorem maosG11'_zero_modulus (De : ℝ) : maosG11' 0 De = 0 := by simp [maosG11'_def]
@[simp] theorem maosG11'_zero_de (G : ℝ) : maosG11' G 0 = 0 := by simp [maosG11'_def]
@[simp] theorem maosG11''_zero_modulus (De : ℝ) : maosG11'' 0 De = 0 := by simp [maosG11''_def]
@[simp] theorem maosG11''_zero_de (G : ℝ) : maosG11'' G 0 = 0 := by simp [maosG11''_def]
@[simp] theorem maosQ20''_alpha_zero (G De : ℝ) : maosQ20'' G 0 De = 0 := by simp [maosQ20''_def]
@[simp] theorem maosQ22'_alpha_zero (G De : ℝ) : maosQ22' G 0 De = 0 := by simp [maosQ22'_def]
@[simp] theorem maosQ22''_alpha_zero (G De : ℝ) : maosQ22'' G 0 De = 0 := by simp [maosQ22''_def]
@[simp] theorem maosS20''_alpha_zero (G De : ℝ) : maosS20'' G 0 De = 0 := by simp [maosS20''_def]
@[simp] theorem maosS22'_alpha_zero (G De : ℝ) : maosS22' G 0 De = 0 := by simp [maosS22'_def]
@[simp] theorem maosS22''_alpha_zero (G De : ℝ) : maosS22'' G 0 De = 0 := by simp [maosS22''_def]

/-- The intrinsic first-order storage modulus $G_{11}'(G, \lambda\omega)$ coincides with the
single-mode Maxwell storage modulus $G'(\omega)$. -/
theorem maosG11'_eq_storageModulus (G lam ω : ℝ) :
    maosG11' G (lam * ω) = storageModulus G lam ω := by rw [maosG11'_def, storageModulus_def]

/-- The intrinsic first-order loss modulus $G_{11}''(G, \lambda\omega)$ coincides with the
single-mode Maxwell loss modulus $G''(\omega)$. -/
theorem maosG11''_eq_lossModulus (G lam ω : ℝ) :
    maosG11'' G (lam * ω) = lossModulus G lam ω := by rw [maosG11''_def, lossModulus_def]

/-- Closed rational form of `maosP20''`. -/
theorem maosP20''_eq (G α De : ℝ) :
    maosP20'' G α De = G * (2 - α) * De ^ 2 / (2 * (1 + De ^ 2)) := by
  rw [maosP20''_def, maosG11'_def, maosQ20''_def]
  field_simp [show 1 + De ^ 2 ≠ 0 by positivity]; ring

/-- Closed rational form of `maosF22'`. -/
theorem maosF22'_eq (G De : ℝ) :
    maosF22' G De = 3 * G * De ^ 3 / ((1 + De ^ 2) * (1 + 4 * De ^ 2)) := by
  rw [maosF22'_def, maosG11''_def, maosG11''_def]
  field_simp [show 1 + De ^ 2 ≠ 0 by positivity, show 1 + (2 * De) ^ 2 ≠ 0 by positivity]; ring

/-- Closed rational form of `maosF22''`. -/
theorem maosF22''_eq (G De : ℝ) :
    maosF22'' G De = G * De ^ 2 * (1 - 2 * De ^ 2) / ((1 + De ^ 2) * (1 + 4 * De ^ 2)) := by
  rw [maosF22''_def, maosG11'_def, maosG11'_def]
  field_simp [show 1 + De ^ 2 ≠ 0 by positivity, show 1 + (2 * De) ^ 2 ≠ 0 by positivity]; ring

/-- First normal stress constant mode relation $P_{20}'' - Q_{20}'' = F_{20}''$. -/
theorem maosP20''_sub_maosQ20'' (G α De : ℝ) :
    maosP20'' G α De - maosQ20'' G α De = maosF20'' G De := by
  rw [maosP20''_def, maosF20''_def]; ring

/-- First normal stress $\sin(2\omega t)$ mode relation $P_{22}' - Q_{22}' = F_{22}'$. -/
theorem maosP22'_sub_maosQ22' (G α De : ℝ) :
    maosP22' G α De - maosQ22' G α De = maosF22' G De := by
  rw [maosP22'_def, maosQ22'_def, maosF22'_eq]
  field_simp [show 1 + De ^ 2 ≠ 0 by positivity, show 1 + 4 * De ^ 2 ≠ 0 by positivity]; ring

/-- First normal stress $\cos(2\omega t)$ mode relation $P_{22}'' - Q_{22}'' = F_{22}''$. -/
theorem maosP22''_sub_maosQ22'' (G α De : ℝ) :
    maosP22'' G α De - maosQ22'' G α De = maosF22'' G De := by
  rw [maosP22''_def, maosQ22''_def, maosF22''_eq]
  field_simp [show 1 + De ^ 2 ≠ 0 by positivity, show 1 + 4 * De ^ 2 ≠ 0 by positivity]; ring

@[simp] theorem maosP20''_alpha_zero (G De : ℝ) : maosP20'' G 0 De = maosF20'' G De := by
  rw [maosP20''_def, maosQ20''_alpha_zero, add_zero, maosF20''_def]
@[simp] theorem maosP22'_alpha_zero (G De : ℝ) : maosP22' G 0 De = maosF22' G De := by
  have h := maosP22'_sub_maosQ22' G 0 De; rwa [maosQ22'_alpha_zero, sub_zero] at h
@[simp] theorem maosP22''_alpha_zero (G De : ℝ) : maosP22'' G 0 De = maosF22'' G De := by
  have h := maosP22''_sub_maosQ22'' G 0 De; rwa [maosQ22''_alpha_zero, sub_zero] at h

/-- Strict positivity of $F_{20}'' > 0$ for $G > 0$ and $\mathrm{De} \ne 0$. -/
theorem maosF20''_pos {G De : ℝ} (hG : 0 < G) (hDe : De ≠ 0) : 0 < maosF20'' G De := by
  rw [maosF20''_def, maosG11'_def]; have hsq : 0 < De ^ 2 := sq_pos_of_ne_zero hDe; positivity

/-- Strict negativity of $S_{20}'' < 0$ for $G > 0$, $\alpha > 0$, and $\mathrm{De} \ne 0$. -/
theorem maosS20''_neg {G α De : ℝ} (hG : 0 < G) (hα : 0 < α) (hDe : De ≠ 0) :
    maosS20'' G α De < 0 := by
  rw [maosS20''_def, maosQ20''_def]; have hsq : 0 < De ^ 2 := sq_pos_of_ne_zero hDe
  have hpos : 0 < G * α * De ^ 2 / (2 * (1 + De ^ 2)) := by positivity
  linarith [show -G * α * De ^ 2 / (2 * (1 + De ^ 2)) =
    -(G * α * De ^ 2 / (2 * (1 + De ^ 2))) by ring]

/-- In the MAOS limit ($G > 0$, $\mathrm{De} \ne 0$), $S_{20}''$ uniquely determines $\alpha$. -/
theorem maosS20''_injective_alpha {G De α₁ α₂ : ℝ} (hG : 0 < G) (hDe : De ≠ 0)
    (h : maosS20'' G α₁ De = maosS20'' G α₂ De) : α₁ = α₂ := by
  rw [maosS20''_def, maosS20''_def, maosQ20''_def, maosQ20''_def] at h
  have hden : 2 * (1 + De ^ 2) ≠ 0 := by positivity
  have h' := congr_arg (· * (2 * (1 + De ^ 2))) h
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h'
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hG.ne') (pow_ne_zero 2 hDe)) (by linarith)

/-- At $G = 1$ and $\mathrm{De} = 1$, replacing $G_{11}'(G, 2\,\mathrm{De}) / 2$ by
$G_{11}''(G, 2\,\mathrm{De}) / 2$ alters the $\cos(2\omega t)$ coefficient $F_{22}''$. -/
theorem maosF22''_ne_printed_ucm_cos :
    -maosG11' 1 1 + maosG11'' 1 (2 * 1) / 2 ≠ maosF22'' 1 1 := by
  rw [maosF22''_def, maosG11'_def, maosG11'_def, maosG11''_def]; norm_num

/-! ### 2. Intrinsic Third-Order Shear Stress MAOS Coefficients -/

/-- Intrinsic third-order first-harmonic storage modulus $G_{31}'(G, \alpha, \mathrm{De})$. -/
def maosG31' (G α De : ℝ) : ℝ :=
  G * (α * De ^ 4 * (-21 - 41 * De ^ 2 - 8 * De ^ 4 + 4 * α * (4 + 7 * De ^ 2)) /
    (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2)))
/-- Intrinsic third-order first-harmonic loss modulus $G_{31}''(G, \alpha, \mathrm{De})$. -/
def maosG31'' (G α De : ℝ) : ℝ :=
  -G * (α * De ^ 3 * (9 + 11 * De ^ 2 - 10 * De ^ 4 + 2 * α * (-3 - De ^ 2 + 8 * De ^ 4)) /
    (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2)))
/-- Intrinsic third-order third-harmonic storage modulus $G_{33}'(G, \alpha, \mathrm{De})$ with
quadratic term $30\,\mathrm{De}^2$ in the numerator. -/
def maosG33' (G α De : ℝ) : ℝ :=
  G * (α * De ^ 4 * (-21 + 30 * De ^ 2 + 51 * De ^ 4 + 4 * α * (4 - 17 * De ^ 2 + 3 * De ^ 4)) /
    (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2)))
/-- Literally printed variant of `maosG33'` with $30\,\mathrm{De}$ in place of $30\,\mathrm{De}^2$
in the numerator. -/
def maosG33'Printed (G α De : ℝ) : ℝ :=
  G * (α * De ^ 4 * (-21 + 30 * De + 51 * De ^ 4 + 4 * α * (4 - 17 * De ^ 2 + 3 * De ^ 4)) /
    (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2)))
/-- Intrinsic third-order third-harmonic loss modulus $G_{33}''(G, \alpha, \mathrm{De})$. -/
def maosG33'' (G α De : ℝ) : ℝ := G * (α * De ^ 3 *
  (-3 + 48 * De ^ 2 + 33 * De ^ 4 - 18 * De ^ 6 + α * (2 - 48 * De ^ 2 + 46 * De ^ 4)) /
  (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2)))

theorem maosG31'_def (G α De : ℝ) : maosG31' G α De =
    G * (α * De ^ 4 * (-21 - 41 * De ^ 2 - 8 * De ^ 4 + 4 * α * (4 + 7 * De ^ 2)) /
      (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2))) := by rw [maosG31']
theorem maosG31''_def (G α De : ℝ) : maosG31'' G α De =
    -G * (α * De ^ 3 * (9 + 11 * De ^ 2 - 10 * De ^ 4 + 2 * α * (-3 - De ^ 2 + 8 * De ^ 4)) /
      (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2))) := by rw [maosG31'']
theorem maosG33'_def (G α De : ℝ) : maosG33' G α De =
    G * (α * De ^ 4 * (-21 + 30 * De ^ 2 + 51 * De ^ 4 + 4 * α * (4 - 17 * De ^ 2 + 3 * De ^ 4)) /
      (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2))) := by rw [maosG33']
theorem maosG33'Printed_def (G α De : ℝ) : maosG33'Printed G α De =
    G * (α * De ^ 4 * (-21 + 30 * De + 51 * De ^ 4 + 4 * α * (4 - 17 * De ^ 2 + 3 * De ^ 4)) /
      (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2))) := by rw [maosG33'Printed]
theorem maosG33''_def (G α De : ℝ) : maosG33'' G α De = G * (α * De ^ 3 *
    (-3 + 48 * De ^ 2 + 33 * De ^ 4 - 18 * De ^ 6 + α * (2 - 48 * De ^ 2 + 46 * De ^ 4)) /
    (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2))) := by rw [maosG33'']

@[simp] theorem maosG31'_alpha_zero (G De : ℝ) : maosG31' G 0 De = 0 := by simp [maosG31'_def]
@[simp] theorem maosG31'_zero_de (G α : ℝ) : maosG31' G α 0 = 0 := by simp [maosG31'_def]
@[simp] theorem maosG31''_alpha_zero (G De : ℝ) : maosG31'' G 0 De = 0 := by simp [maosG31''_def]
@[simp] theorem maosG31''_zero_de (G α : ℝ) : maosG31'' G α 0 = 0 := by simp [maosG31''_def]
@[simp] theorem maosG33'_alpha_zero (G De : ℝ) : maosG33' G 0 De = 0 := by simp [maosG33'_def]
@[simp] theorem maosG33'_zero_de (G α : ℝ) : maosG33' G α 0 = 0 := by simp [maosG33'_def]
@[simp] theorem maosG33'Printed_alpha_zero (G De : ℝ) :
    maosG33'Printed G 0 De = 0 := by simp [maosG33'Printed_def]
@[simp] theorem maosG33''_alpha_zero (G De : ℝ) : maosG33'' G 0 De = 0 := by simp [maosG33''_def]
@[simp] theorem maosG33''_zero_de (G α : ℝ) : maosG33'' G α 0 = 0 := by simp [maosG33''_def]

/-- Even frequency parity of $G_{31}'$. -/
theorem maosG31'_neg_de (G α De : ℝ) : maosG31' G α (-De) = maosG31' G α De := by
  rw [maosG31'_def, maosG31'_def, neg_sq, show (-De) ^ 4 = De ^ 4 by ring]
/-- Odd frequency parity of $G_{31}''$. -/
theorem maosG31''_neg_de (G α De : ℝ) : maosG31'' G α (-De) = -maosG31'' G α De := by
  simp [maosG31''_def]; ring
/-- Even frequency parity of $G_{33}'$. -/
theorem maosG33'_neg_de (G α De : ℝ) : maosG33' G α (-De) = maosG33' G α De := by
  rw [maosG33'_def, maosG33'_def, neg_sq, show (-De) ^ 4 = De ^ 4 by ring]
/-- Odd frequency parity of $G_{33}''$. -/
theorem maosG33''_neg_de (G α De : ℝ) : maosG33'' G α (-De) = -maosG33'' G α De := by
  simp [maosG33''_def]; ring

/-- `maosG33'Printed` breaks evenness in $\mathrm{De}$ whenever $G \ne 0, \alpha \ne 0,
\mathrm{De} \ne 0$. -/
theorem maosG33'_printed_not_even {G α De : ℝ} (hG : G ≠ 0) (hα : α ≠ 0) (hDe : De ≠ 0) :
    maosG33'Printed G α (-De) ≠ maosG33'Printed G α De := by
  intro heq
  have hden : 4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2) ≠ 0 := by positivity
  have hdiff : maosG33'Printed G α (-De) - maosG33'Printed G α De =
      -60 * G * α * De ^ 5 / (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2)) := by
    rw [maosG33'Printed_def, maosG33'Printed_def]
    field_simp [hden, show 4 * (1 + (-De) ^ 2) ^ 3 * (1 + 4 * (-De) ^ 2) *
      (1 + 9 * (-De) ^ 2) ≠ 0 by positivity]; ring
  have hzero : -60 * G * α * De ^ 5 /
      (4 * (1 + De ^ 2) ^ 3 * (1 + 4 * De ^ 2) * (1 + 9 * De ^ 2)) = 0 := by
    rw [← hdiff, heq, sub_self]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hG) hα) (pow_ne_zero 5 hDe)
    ((div_eq_zero_iff.mp hzero).resolve_right hden)

/-! ### 3. Order-by-Order MAOS Waveforms and Exact Giesekus ODE Verification -/

/-- First-order shear stress waveform $\sigma_{12}^{(1)}(t)$. -/
def maosOrder1Sigma12 (G lam ω t : ℝ) : ℝ :=
  maosG11' G (lam * ω) * Real.sin (ω * t) + maosG11'' G (lam * ω) * Real.cos (ω * t)
/-- Second-order first normal stress waveform $\sigma_{11}^{(2)}(t)$. -/
def maosOrder2Sigma11 (G α lam ω t : ℝ) : ℝ := maosP20'' G α (lam * ω) +
  maosP22' G α (lam * ω) * Real.sin (2 * ω * t) + maosP22'' G α (lam * ω) * Real.cos (2 * ω * t)
/-- Second-order second normal stress waveform $\sigma_{22}^{(2)}(t)$. -/
def maosOrder2Sigma22 (G α lam ω t : ℝ) : ℝ := maosQ20'' G α (lam * ω) +
  maosQ22' G α (lam * ω) * Real.sin (2 * ω * t) + maosQ22'' G α (lam * ω) * Real.cos (2 * ω * t)
/-- Third-order shear stress waveform $\sigma_{12}^{(3)}(t)$. -/
def maosOrder3Sigma12 (G α lam ω t : ℝ) : ℝ :=
  maosG31' G α (lam * ω) * Real.sin (ω * t) + maosG31'' G α (lam * ω) * Real.cos (ω * t) +
    maosG33' G α (lam * ω) * Real.sin (3 * ω * t) +
    maosG33'' G α (lam * ω) * Real.cos (3 * ω * t)
/-- Printed-formula variant of `maosOrder3Sigma12` with `maosG33'Printed`. -/
def maosOrder3Sigma12Printed (G α lam ω t : ℝ) : ℝ :=
  maosG31' G α (lam * ω) * Real.sin (ω * t) + maosG31'' G α (lam * ω) * Real.cos (ω * t) +
    maosG33'Printed G α (lam * ω) * Real.sin (3 * ω * t) +
    maosG33'' G α (lam * ω) * Real.cos (3 * ω * t)
/-- Truncated MAOS first normal stress $\sigma_{11}(t) = \gamma_0^2 \sigma_{11}^{(2)}(t)$. -/
def maosSigma11 (G α lam ω γ₀ t : ℝ) : ℝ := γ₀ ^ 2 * maosOrder2Sigma11 G α lam ω t
/-- Truncated MAOS second normal stress $\sigma_{22}(t) = \gamma_0^2 \sigma_{22}^{(2)}(t)$. -/
def maosSigma22 (G α lam ω γ₀ t : ℝ) : ℝ := γ₀ ^ 2 * maosOrder2Sigma22 G α lam ω t
/-- Truncated MAOS shear stress $\sigma_{12}(t) = \gamma_0 \sigma_{12}^{(1)}(t) +
\gamma_0^3 \sigma_{12}^{(3)}(t)$. -/
def maosSigma12 (G α lam ω γ₀ t : ℝ) : ℝ :=
  γ₀ * maosOrder1Sigma12 G lam ω t + γ₀ ^ 3 * maosOrder3Sigma12 G α lam ω t
/-- Truncated MAOS first normal stress difference $N_1(t)$. -/
def maosN1 (G lam ω γ₀ t : ℝ) : ℝ := γ₀ ^ 2 * (maosF20'' G (lam * ω) +
  maosF22' G (lam * ω) * Real.sin (2 * ω * t) + maosF22'' G (lam * ω) * Real.cos (2 * ω * t))
/-- Truncated MAOS second normal stress difference $N_2(t)$. -/
def maosN2 (G α lam ω γ₀ t : ℝ) : ℝ := γ₀ ^ 2 * (maosS20'' G α (lam * ω) +
  maosS22' G α (lam * ω) * Real.sin (2 * ω * t) + maosS22'' G α (lam * ω) * Real.cos (2 * ω * t))

theorem maosOrder1Sigma12_def (G lam ω t : ℝ) : maosOrder1Sigma12 G lam ω t =
    maosG11' G (lam * ω) * Real.sin (ω * t) + maosG11'' G (lam * ω) * Real.cos (ω * t) := by
  rw [maosOrder1Sigma12]
theorem maosOrder2Sigma11_def (G α lam ω t : ℝ) : maosOrder2Sigma11 G α lam ω t =
    maosP20'' G α (lam * ω) + maosP22' G α (lam * ω) * Real.sin (2 * ω * t) +
      maosP22'' G α (lam * ω) * Real.cos (2 * ω * t) := by rw [maosOrder2Sigma11]
theorem maosOrder2Sigma22_def (G α lam ω t : ℝ) : maosOrder2Sigma22 G α lam ω t =
    maosQ20'' G α (lam * ω) + maosQ22' G α (lam * ω) * Real.sin (2 * ω * t) +
      maosQ22'' G α (lam * ω) * Real.cos (2 * ω * t) := by rw [maosOrder2Sigma22]
theorem maosOrder3Sigma12_def (G α lam ω t : ℝ) : maosOrder3Sigma12 G α lam ω t =
    maosG31' G α (lam * ω) * Real.sin (ω * t) + maosG31'' G α (lam * ω) * Real.cos (ω * t) +
      maosG33' G α (lam * ω) * Real.sin (3 * ω * t) +
      maosG33'' G α (lam * ω) * Real.cos (3 * ω * t) := by rw [maosOrder3Sigma12]
theorem maosOrder3Sigma12Printed_def (G α lam ω t : ℝ) : maosOrder3Sigma12Printed G α lam ω t =
    maosG31' G α (lam * ω) * Real.sin (ω * t) + maosG31'' G α (lam * ω) * Real.cos (ω * t) +
      maosG33'Printed G α (lam * ω) * Real.sin (3 * ω * t) +
      maosG33'' G α (lam * ω) * Real.cos (3 * ω * t) := by rw [maosOrder3Sigma12Printed]
theorem maosSigma11_def (G α lam ω γ₀ t : ℝ) :
    maosSigma11 G α lam ω γ₀ t = γ₀ ^ 2 * maosOrder2Sigma11 G α lam ω t := by rw [maosSigma11]
theorem maosSigma22_def (G α lam ω γ₀ t : ℝ) :
    maosSigma22 G α lam ω γ₀ t = γ₀ ^ 2 * maosOrder2Sigma22 G α lam ω t := by rw [maosSigma22]
theorem maosSigma12_def (G α lam ω γ₀ t : ℝ) : maosSigma12 G α lam ω γ₀ t =
    γ₀ * maosOrder1Sigma12 G lam ω t + γ₀ ^ 3 * maosOrder3Sigma12 G α lam ω t := by
  rw [maosSigma12]
theorem maosN1_def (G lam ω γ₀ t : ℝ) : maosN1 G lam ω γ₀ t = γ₀ ^ 2 * (maosF20'' G (lam * ω) +
    maosF22' G (lam * ω) * Real.sin (2 * ω * t) +
    maosF22'' G (lam * ω) * Real.cos (2 * ω * t)) := by rw [maosN1]
theorem maosN2_def (G α lam ω γ₀ t : ℝ) : maosN2 G α lam ω γ₀ t =
    γ₀ ^ 2 * (maosS20'' G α (lam * ω) + maosS22' G α (lam * ω) * Real.sin (2 * ω * t) +
      maosS22'' G α (lam * ω) * Real.cos (2 * ω * t)) := by rw [maosN2]

@[simp] theorem maosOrder2Sigma22_alpha_zero (G lam ω t : ℝ) :
    maosOrder2Sigma22 G 0 lam ω t = 0 := by simp [maosOrder2Sigma22_def]
@[simp] theorem maosOrder3Sigma12_alpha_zero (G lam ω t : ℝ) :
    maosOrder3Sigma12 G 0 lam ω t = 0 := by simp [maosOrder3Sigma12_def]
@[simp] theorem maosSigma11_zero_amp (G α lam ω t : ℝ) :
    maosSigma11 G α lam ω 0 t = 0 := by simp [maosSigma11_def]
@[simp] theorem maosSigma22_zero_amp (G α lam ω t : ℝ) :
    maosSigma22 G α lam ω 0 t = 0 := by simp [maosSigma22_def]
@[simp] theorem maosSigma12_zero_amp (G α lam ω t : ℝ) :
    maosSigma12 G α lam ω 0 t = 0 := by simp [maosSigma12_def]
@[simp] theorem maosN1_zero_amp (G lam ω t : ℝ) : maosN1 G lam ω 0 t = 0 := by simp [maosN1_def]
@[simp] theorem maosN2_zero_amp (G α lam ω t : ℝ) :
    maosN2 G α lam ω 0 t = 0 := by simp [maosN2_def]
@[simp] theorem maosN2_alpha_zero (G lam ω γ₀ t : ℝ) :
    maosN2 G 0 lam ω γ₀ t = 0 := by simp [maosN2_def]

/-- First normal stress difference $N_1 = \sigma_{11} - \sigma_{22}$ equals `maosN1`. -/
theorem maosSigma11_sub_maosSigma22 (G α lam ω γ₀ t : ℝ) :
    maosSigma11 G α lam ω γ₀ t - maosSigma22 G α lam ω γ₀ t = maosN1 G lam ω γ₀ t := by
  rw [maosSigma11_def, maosSigma22_def, maosOrder2Sigma11_def, maosOrder2Sigma22_def, maosN1_def,
    ← maosP20''_sub_maosQ20'' G α (lam * ω), ← maosP22'_sub_maosQ22' G α (lam * ω),
    ← maosP22''_sub_maosQ22'' G α (lam * ω)]; ring

/-- Second normal stress difference $N_2 = \sigma_{22}$ ($\sigma_{33} = 0$) equals `maosN2`. -/
theorem maosSigma22_eq_maosN2 (G α lam ω γ₀ t : ℝ) :
    maosSigma22 G α lam ω γ₀ t = maosN2 G α lam ω γ₀ t := by
  rw [maosSigma22_def, maosOrder2Sigma22_def, maosN2_def, maosS20''_def, maosS22'_def,
    maosS22''_def]

/-- Scaling the first-order MAOS shear waveform $\sigma_{12}^{(1)}(t)$ by the strain amplitude
$\gamma_0$ recovers the linear viscoelastic steady-state shear stress
$\sigma_{12}^{\mathrm{SAOS}}(t)$. -/
theorem maosOrder1Sigma12_mul_eq_saosShearStress
    (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) :
    s.strainAmp * maosOrder1Sigma12 p.modulus p.relaxTime s.angFreq t = saosShearStress p s t := by
  rw [maosOrder1Sigma12_def, saosShearStress_def p s, maosG11'_eq_storageModulus,
    maosG11''_eq_lossModulus]

/-- In the MAOS regime, the truncated first normal stress difference $N_1(t)$ is independent of
the mobility parameter $\alpha$ and coincides identically with the upper-convected Maxwell first
normal stress waveform. -/
theorem maosN1_eq_ucmFirstNormalStress (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) :
    maosN1 p.modulus p.relaxTime s.angFreq s.strainAmp t = ucmFirstNormalStress p s t := by
  rw [maosN1_def, maosF20''_def, maosF22'_def, maosF22''_def,
    show 2 * (p.relaxTime * s.angFreq) = p.relaxTime * (2 * s.angFreq) by ring,
    maosG11'_eq_storageModulus, maosG11'_eq_storageModulus,
    maosG11''_eq_lossModulus, maosG11''_eq_lossModulus, ucmFirstNormalStress_def]

private lemma hasDerivAt_trig_mode (a b c k t : ℝ) :
    HasDerivAt (fun x ↦ a + b * Real.sin (k * x) + c * Real.cos (k * x))
      (k * b * Real.cos (k * t) - k * c * Real.sin (k * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ k * x) k t := by simpa using (hasDerivAt_id t).const_mul k
  convert (((Real.hasDerivAt_sin (k * t)).comp t hlin).const_mul b |>.const_add a).add
    (((Real.hasDerivAt_cos (k * t)).comp t hlin).const_mul c) using 1 <;> [ext x; skip] <;>
    [simp only [Pi.add_apply, Function.comp_apply]; ring]

private lemma hasDerivAt_two_trig_modes (b₁ c₁ b₃ c₃ k₁ k₃ t : ℝ) :
    HasDerivAt (fun x ↦ b₁ * Real.sin (k₁ * x) + c₁ * Real.cos (k₁ * x) +
        b₃ * Real.sin (k₃ * x) + c₃ * Real.cos (k₃ * x))
      (k₁ * b₁ * Real.cos (k₁ * t) - k₁ * c₁ * Real.sin (k₁ * t) +
        (k₃ * b₃ * Real.cos (k₃ * t) - k₃ * c₃ * Real.sin (k₃ * t))) t := by
  rw [show (fun x ↦ b₁ * Real.sin (k₁ * x) + c₁ * Real.cos (k₁ * x) +
      b₃ * Real.sin (k₃ * x) + c₃ * Real.cos (k₃ * x)) =
      (fun x ↦ 0 + b₁ * Real.sin (k₁ * x) + c₁ * Real.cos (k₁ * x)) +
        fun x ↦ 0 + b₃ * Real.sin (k₃ * x) + c₃ * Real.cos (k₃ * x) by
    ext x; simp only [Pi.add_apply]; ring]
  exact (hasDerivAt_trig_mode 0 b₁ c₁ k₁ t).add (hasDerivAt_trig_mode 0 b₃ c₃ k₃ t)

/-- Time derivative of `maosOrder1Sigma12`. -/
theorem hasDerivAt_maosOrder1Sigma12 (G lam ω t : ℝ) :
    HasDerivAt (maosOrder1Sigma12 G lam ω) (ω * maosG11' G (lam * ω) * Real.cos (ω * t) -
      ω * maosG11'' G (lam * ω) * Real.sin (ω * t)) t := by
  rw [show maosOrder1Sigma12 G lam ω = fun x ↦ 0 + maosG11' G (lam * ω) * Real.sin (ω * x) +
    maosG11'' G (lam * ω) * Real.cos (ω * x) by ext x; rw [maosOrder1Sigma12_def, zero_add]]
  exact hasDerivAt_trig_mode _ _ _ ω t

/-- Time derivative of `maosOrder2Sigma11`. -/
theorem hasDerivAt_maosOrder2Sigma11 (G α lam ω t : ℝ) :
    HasDerivAt (maosOrder2Sigma11 G α lam ω)
      (2 * ω * maosP22' G α (lam * ω) * Real.cos (2 * ω * t) -
        2 * ω * maosP22'' G α (lam * ω) * Real.sin (2 * ω * t)) t := by
  rw [show maosOrder2Sigma11 G α lam ω = fun x ↦ maosP20'' G α (lam * ω) + maosP22' G α (lam * ω)
    * Real.sin (2 * ω * x) + maosP22'' G α (lam * ω) * Real.cos (2 * ω * x) by
    ext x; rw [maosOrder2Sigma11_def]]
  exact hasDerivAt_trig_mode _ _ _ (2 * ω) t

/-- Time derivative of `maosOrder2Sigma22`. -/
theorem hasDerivAt_maosOrder2Sigma22 (G α lam ω t : ℝ) :
    HasDerivAt (maosOrder2Sigma22 G α lam ω)
      (2 * ω * maosQ22' G α (lam * ω) * Real.cos (2 * ω * t) -
        2 * ω * maosQ22'' G α (lam * ω) * Real.sin (2 * ω * t)) t := by
  rw [show maosOrder2Sigma22 G α lam ω = fun x ↦ maosQ20'' G α (lam * ω) + maosQ22' G α (lam * ω)
    * Real.sin (2 * ω * x) + maosQ22'' G α (lam * ω) * Real.cos (2 * ω * x) by
    ext x; rw [maosOrder2Sigma22_def]]
  exact hasDerivAt_trig_mode _ _ _ (2 * ω) t

/-- Time derivative of `maosOrder3Sigma12`. -/
theorem hasDerivAt_maosOrder3Sigma12 (G α lam ω t : ℝ) :
    HasDerivAt (maosOrder3Sigma12 G α lam ω) (ω * maosG31' G α (lam * ω) * Real.cos (ω * t) -
      ω * maosG31'' G α (lam * ω) * Real.sin (ω * t) + (3 * ω * maosG33' G α (lam * ω) *
      Real.cos (3 * ω * t) - 3 * ω * maosG33'' G α (lam * ω) * Real.sin (3 * ω * t))) t := by
  rw [show maosOrder3Sigma12 G α lam ω = fun x ↦ maosG31' G α (lam * ω) * Real.sin (ω * x) +
    maosG31'' G α (lam * ω) * Real.cos (ω * x) + maosG33' G α (lam * ω) * Real.sin (3 * ω * x) +
    maosG33'' G α (lam * ω) * Real.cos (3 * ω * x) by ext x; rw [maosOrder3Sigma12_def]]
  exact hasDerivAt_two_trig_modes _ _ _ _ ω (3 * ω) t

/-- Exact first-order ($O(\gamma_0)$) Giesekus ODE verification for `maosOrder1Sigma12`. -/
theorem maos_order1_ode {lam : ℝ} (hlam : lam ≠ 0) (G ω t : ℝ) :
    HasDerivAt (maosOrder1Sigma12 G lam ω)
      (G * ω * Real.cos (ω * t) - maosOrder1Sigma12 G lam ω t / lam) t ∧
      deriv (maosOrder1Sigma12 G lam ω) t + maosOrder1Sigma12 G lam ω t / lam -
        G * ω * Real.cos (ω * t) = 0 := by
  have hd := hasDerivAt_maosOrder1Sigma12 G lam ω t
  rw [show ω * maosG11' G (lam * ω) * Real.cos (ω * t) -
      ω * maosG11'' G (lam * ω) * Real.sin (ω * t) =
      G * ω * Real.cos (ω * t) - maosOrder1Sigma12 G lam ω t / lam by
    rw [maosOrder1Sigma12_def, maosG11'_def, maosG11''_def]
    field_simp [hlam, show 1 + (lam * ω) ^ 2 ≠ 0 by positivity]; ring] at hd
  exact ⟨hd, by rw [hd.deriv]; ring⟩

private lemma maos_scale_coeffs (G α De : ℝ) :
    maosG11' G De = G * maosG11' 1 De ∧ maosG11'' G De = G * maosG11'' 1 De ∧
    maosQ20'' G α De = G * maosQ20'' 1 α De ∧ maosQ22' G α De = G * maosQ22' 1 α De ∧
    maosQ22'' G α De = G * maosQ22'' 1 α De ∧ maosP20'' G α De = G * maosP20'' 1 α De ∧
    maosP22' G α De = G * maosP22' 1 α De ∧ maosP22'' G α De = G * maosP22'' 1 α De ∧
    maosG31' G α De = G * maosG31' 1 α De ∧ maosG31'' G α De = G * maosG31'' 1 α De ∧
    maosG33' G α De = G * maosG33' 1 α De ∧ maosG33'' G α De = G * maosG33'' 1 α De := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [maosG11'_def, maosG11''_def, maosQ20''_def, maosQ22'_def, maosQ22''_def,
    maosP20''_def, maosP22'_def, maosP22''_def, maosG31'_def, maosG31''_def,
    maosG33'_def, maosG33''_def]
  all_goals ring

private lemma maos_scaled_eq_zero (G lam : ℝ) {x y : ℝ} (hx : x = 0)
    (hy : y = (G / lam) * x) : y = 0 := by rw [hy, hx, mul_zero]

private lemma sq_sin_add_cos (a b θ : ℝ) : (a * Real.sin θ + b * Real.cos θ) ^ 2 =
    a ^ 2 * (1 - Real.cos θ ^ 2) + 2 * a * b * Real.sin θ * Real.cos θ +
      b ^ 2 * Real.cos θ ^ 2 := by rw [← Real.sin_sq θ]; ring

/-- Exact second-order ($O(\gamma_0^2)$) $(1,1)$ Giesekus ODE verification for
`maosOrder2Sigma11`. -/
theorem maos_order2_ode_11 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω t : ℝ) :
    HasDerivAt (maosOrder2Sigma11 G α lam ω) (-(maosOrder2Sigma11 G α lam ω t / lam) -
      α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 +
      2 * ω * Real.cos (ω * t) * maosOrder1Sigma12 G lam ω t) t ∧
      deriv (maosOrder2Sigma11 G α lam ω) t + maosOrder2Sigma11 G α lam ω t / lam +
        α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 -
        2 * ω * Real.cos (ω * t) * maosOrder1Sigma12 G lam ω t = 0 := by
  have hd := hasDerivAt_maosOrder2Sigma11 G α lam ω t
  have hs : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
  have hc : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
  have hode : 2 * ω * maosP22' G α (lam * ω) * Real.cos (2 * ω * t) -
      2 * ω * maosP22'' G α (lam * ω) * Real.sin (2 * ω * t) =
      -(maosOrder2Sigma11 G α lam ω t / lam) - α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 +
        2 * ω * Real.cos (ω * t) * maosOrder1Sigma12 G lam ω t := by
    rw [maosOrder2Sigma11_def, maosOrder1Sigma12_def, sq_sin_add_cos, maosP20''_eq, maosP22'_def,
      maosP22''_def, maosG11'_def, maosG11''_def, hs, hc]
    field_simp [hG, hlam, show 1 + (lam * ω) ^ 2 ≠ 0 by positivity,
      show 1 + 4 * (lam * ω) ^ 2 ≠ 0 by positivity]; ring
  rw [hode] at hd
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-- Exact second-order ($O(\gamma_0^2)$) $(2,2)$ Giesekus ODE verification for
`maosOrder2Sigma22`. -/
theorem maos_order2_ode_22 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω t : ℝ) :
    HasDerivAt (maosOrder2Sigma22 G α lam ω) (-(maosOrder2Sigma22 G α lam ω t / lam) -
      α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2) t ∧
      deriv (maosOrder2Sigma22 G α lam ω) t + maosOrder2Sigma22 G α lam ω t / lam +
        α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 = 0 := by
  have hd := hasDerivAt_maosOrder2Sigma22 G α lam ω t
  have hs : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
  have hc : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
  have hode : 2 * ω * maosQ22' G α (lam * ω) * Real.cos (2 * ω * t) -
      2 * ω * maosQ22'' G α (lam * ω) * Real.sin (2 * ω * t) =
      -(maosOrder2Sigma22 G α lam ω t / lam) - α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 := by
    rw [maosOrder2Sigma22_def, maosOrder1Sigma12_def, sq_sin_add_cos, maosQ20''_def, maosQ22'_def,
      maosQ22''_def, maosG11'_def, maosG11''_def, hs, hc]
    field_simp [hG, hlam, show 1 + (lam * ω) ^ 2 ≠ 0 by positivity,
      show 1 + 4 * (lam * ω) ^ 2 ≠ 0 by positivity]; ring
  rw [hode] at hd
  exact ⟨hd, by rw [hd.deriv]; ring⟩

private lemma maos_order3_ode_aux (a1 b1 a3 b3 c0 c2s c2c s1p s1c w q0 q2s q2c θ : ℝ)
    (hs1 : a1 + c0 * s1p + (c2s * s1c - c2c * s1p) / 2 - w * q2s / 2 = 0)
    (hc1 : b1 + c0 * s1c + (c2s * s1p + c2c * s1c) / 2 - w * q0 - w * q2c / 2 = 0)
    (hs3 : a3 + (c2s * s1c + c2c * s1p) / 2 - w * q2s / 2 = 0)
    (hc3 : b3 + (c2c * s1c - c2s * s1p) / 2 - w * q2c / 2 = 0) :
    (a1 * Real.sin θ + b1 * Real.cos θ + a3 * Real.sin (3 * θ) + b3 * Real.cos (3 * θ)) +
      (c0 + c2s * Real.sin (2 * θ) + c2c * Real.cos (2 * θ)) *
        (s1p * Real.sin θ + s1c * Real.cos θ) -
      w * Real.cos θ * (q0 + q2s * Real.sin (2 * θ) + q2c * Real.cos (2 * θ)) = 0 := by
  have h1 := Real.sin_add (2 * θ) θ; have h2 := Real.sin_sub (2 * θ) θ
  have h3 := Real.cos_add (2 * θ) θ; have h4 := Real.cos_sub (2 * θ) θ
  rw [show 2 * θ + θ = 3 * θ by ring] at h1 h3; rw [show 2 * θ - θ = θ by ring] at h2 h4
  have hss : Real.sin (2 * θ) * Real.sin θ = (Real.cos θ - Real.cos (3 * θ)) / 2 := by linarith
  have hsc : Real.sin (2 * θ) * Real.cos θ = (Real.sin (3 * θ) + Real.sin θ) / 2 := by linarith
  have hcs : Real.cos (2 * θ) * Real.sin θ = (Real.sin (3 * θ) - Real.sin θ) / 2 := by linarith
  have hcc : Real.cos (2 * θ) * Real.cos θ = (Real.cos (3 * θ) + Real.cos θ) / 2 := by linarith
  have hre : (a1 * Real.sin θ + b1 * Real.cos θ + a3 * Real.sin (3 * θ) + b3 * Real.cos (3 * θ)) +
      (c0 + c2s * Real.sin (2 * θ) + c2c * Real.cos (2 * θ)) * (s1p * Real.sin θ + s1c * Real.cos θ)
      - w * Real.cos θ * (q0 + q2s * Real.sin (2 * θ) + q2c * Real.cos (2 * θ)) =
      (a1 + c0 * s1p + (c2s * s1c - c2c * s1p) / 2 - w * q2s / 2) * Real.sin θ +
      (b1 + c0 * s1c + (c2s * s1p + c2c * s1c) / 2 - w * q0 - w * q2c / 2) * Real.cos θ +
      (a3 + (c2s * s1c + c2c * s1p) / 2 - w * q2s / 2) * Real.sin (3 * θ) +
      (b3 + (c2c * s1c - c2s * s1p) / 2 - w * q2c / 2) * Real.cos (3 * θ) := by
    linear_combination c2s * s1p * hss + c2s * s1c * hsc + c2c * s1p * hcs +
      c2c * s1c * hcc - w * q2s * hsc - w * q2c * hcc
  rw [hre, hs1, hc1, hs3, hc3]; ring

private lemma maos_order3_coeffs_de (α De : ℝ) :
    (-De * maosG31'' 1 α De + maosG31' 1 α De +
      α * ((maosP20'' 1 α De + maosQ20'' 1 α De) * maosG11' 1 De +
        ((maosP22' 1 α De + maosQ22' 1 α De) * maosG11'' 1 De -
          (maosP22'' 1 α De + maosQ22'' 1 α De) * maosG11' 1 De) / 2) -
      De * maosQ22' 1 α De / 2 = 0) ∧
    (De * maosG31' 1 α De + maosG31'' 1 α De +
      α * ((maosP20'' 1 α De + maosQ20'' 1 α De) * maosG11'' 1 De +
        ((maosP22' 1 α De + maosQ22' 1 α De) * maosG11' 1 De +
          (maosP22'' 1 α De + maosQ22'' 1 α De) * maosG11'' 1 De) / 2) -
      De * maosQ20'' 1 α De - De * maosQ22'' 1 α De / 2 = 0) ∧
    (-3 * De * maosG33'' 1 α De + maosG33' 1 α De +
      α * (((maosP22' 1 α De + maosQ22' 1 α De) * maosG11'' 1 De +
        (maosP22'' 1 α De + maosQ22'' 1 α De) * maosG11' 1 De) / 2) -
      De * maosQ22' 1 α De / 2 = 0) ∧
    (3 * De * maosG33' 1 α De + maosG33'' 1 α De +
      α * (((maosP22'' 1 α De + maosQ22'' 1 α De) * maosG11'' 1 De -
        (maosP22' 1 α De + maosQ22' 1 α De) * maosG11' 1 De) / 2) -
      De * maosQ22'' 1 α De / 2 = 0) := by
  have h1 : 1 + De ^ 2 ≠ 0 := by positivity
  have h4 : 1 + 4 * De ^ 2 ≠ 0 := by positivity
  rw [maosP20''_eq, maosP22'_def, maosP22''_def, maosG11'_def, maosG11''_def, maosQ20''_def,
    maosQ22'_def, maosQ22''_def, maosG31'_def, maosG31''_def, maosG33'_def, maosG33''_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [h1, h4] <;> ring

/-- Exact third-order ($O(\gamma_0^3)$) $(1,2)$ Giesekus ODE verification for
`maosOrder3Sigma12`. -/
theorem maos_order3_ode_12 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω t : ℝ) :
    HasDerivAt (maosOrder3Sigma12 G α lam ω) (-(maosOrder3Sigma12 G α lam ω t / lam) -
      α / (lam * G) * (maosOrder2Sigma11 G α lam ω t + maosOrder2Sigma22 G α lam ω t) *
        maosOrder1Sigma12 G lam ω t + ω * Real.cos (ω * t) * maosOrder2Sigma22 G α lam ω t) t ∧
      deriv (maosOrder3Sigma12 G α lam ω) t + maosOrder3Sigma12 G α lam ω t / lam +
        α / (lam * G) * (maosOrder2Sigma11 G α lam ω t + maosOrder2Sigma22 G α lam ω t) *
          maosOrder1Sigma12 G lam ω t -
        ω * Real.cos (ω * t) * maosOrder2Sigma22 G α lam ω t = 0 := by
  have hd := hasDerivAt_maosOrder3Sigma12 G α lam ω t
  set De := lam * ω; set θ := ω * t
  have hω : ω = De / lam := by dsimp only [De]; field_simp [hlam]
  rcases maos_scale_coeffs G α De with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
  rcases maos_order3_coeffs_de α De with ⟨d1, d2, d3, d4⟩
  have hres0 : (ω * maosG31' G α De * Real.cos θ - ω * maosG31'' G α De * Real.sin θ +
        (3 * ω * maosG33' G α De * Real.cos (3 * θ) -
          3 * ω * maosG33'' G α De * Real.sin (3 * θ))) + maosOrder3Sigma12 G α lam ω t / lam +
        α / (lam * G) * (maosOrder2Sigma11 G α lam ω t + maosOrder2Sigma22 G α lam ω t) *
          maosOrder1Sigma12 G lam ω t - ω * Real.cos θ * maosOrder2Sigma22 G α lam ω t = 0 := by
    rw [maosOrder3Sigma12_def, maosOrder2Sigma11_def, maosOrder2Sigma22_def,
      maosOrder1Sigma12_def, show 2 * ω * t = 2 * θ by ring, show 3 * ω * t = 3 * θ by ring]
    convert maos_order3_ode_aux (-ω * maosG31'' G α De + maosG31' G α De / lam)
      (ω * maosG31' G α De + maosG31'' G α De / lam)
      (-3 * ω * maosG33'' G α De + maosG33' G α De / lam)
      (3 * ω * maosG33' G α De + maosG33'' G α De / lam)
      (α / (lam * G) * (maosP20'' G α De + maosQ20'' G α De))
      (α / (lam * G) * (maosP22' G α De + maosQ22' G α De))
      (α / (lam * G) * (maosP22'' G α De + maosQ22'' G α De)) (maosG11' G De) (maosG11'' G De) ω
      (maosQ20'' G α De) (maosQ22' G α De) (maosQ22'' G α De) θ
      (by rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, hω]
          exact maos_scaled_eq_zero G lam d1 (by field_simp [hG, hlam]; ring))
      (by rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, hω]
          exact maos_scaled_eq_zero G lam d2 (by field_simp [hG, hlam]; ring))
      (by rw [s1, s2, s4, s5, s7, s8, s11, s12, hω]
          exact maos_scaled_eq_zero G lam d3 (by field_simp [hG, hlam]))
      (by rw [s1, s2, s4, s5, s7, s8, s11, s12, hω]
          exact maos_scaled_eq_zero G lam d4 (by field_simp [hG, hlam])) using 1
    dsimp only [De, θ]; ring
  rw [show ω * maosG31' G α (lam * ω) * Real.cos (ω * t) - ω * maosG31'' G α (lam * ω) *
      Real.sin (ω * t) + (3 * ω * maosG33' G α (lam * ω) * Real.cos (3 * ω * t) -
      3 * ω * maosG33'' G α (lam * ω) * Real.sin (3 * ω * t)) =
      -(maosOrder3Sigma12 G α lam ω t / lam) - α / (lam * G) * (maosOrder2Sigma11 G α lam ω t +
        maosOrder2Sigma22 G α lam ω t) * maosOrder1Sigma12 G lam ω t +
        ω * Real.cos (ω * t) * maosOrder2Sigma22 G α lam ω t by
    dsimp only [De, θ] at hres0; rw [show 3 * (ω * t) = 3 * ω * t by ring] at hres0; linarith] at hd
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-- Time derivative of `maosSigma11`. -/
theorem hasDerivAt_maosSigma11 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω γ₀ t : ℝ) :
    HasDerivAt (maosSigma11 G α lam ω γ₀) (γ₀ ^ 2 * (-(maosOrder2Sigma11 G α lam ω t / lam) -
      α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2 +
      2 * ω * Real.cos (ω * t) * maosOrder1Sigma12 G lam ω t)) t := by
  rw [show maosSigma11 G α lam ω γ₀ = fun x ↦ γ₀ ^ 2 * maosOrder2Sigma11 G α lam ω x by
    ext x; rw [maosSigma11_def]]
  exact (maos_order2_ode_11 hG hlam α ω t).1.const_mul (γ₀ ^ 2)

/-- Time derivative of `maosSigma22`. -/
theorem hasDerivAt_maosSigma22 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω γ₀ t : ℝ) :
    HasDerivAt (maosSigma22 G α lam ω γ₀) (γ₀ ^ 2 * (-(maosOrder2Sigma22 G α lam ω t / lam) -
      α / (lam * G) * maosOrder1Sigma12 G lam ω t ^ 2)) t := by
  rw [show maosSigma22 G α lam ω γ₀ = fun x ↦ γ₀ ^ 2 * maosOrder2Sigma22 G α lam ω x by
    ext x; rw [maosSigma22_def]]
  exact (maos_order2_ode_22 hG hlam α ω t).1.const_mul (γ₀ ^ 2)

/-- Time derivative of `maosSigma12`. -/
theorem hasDerivAt_maosSigma12 {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω γ₀ t : ℝ) :
    HasDerivAt (maosSigma12 G α lam ω γ₀)
      (γ₀ * (G * ω * Real.cos (ω * t) - maosOrder1Sigma12 G lam ω t / lam) +
        γ₀ ^ 3 * (-(maosOrder3Sigma12 G α lam ω t / lam) -
          α / (lam * G) * (maosOrder2Sigma11 G α lam ω t + maosOrder2Sigma22 G α lam ω t) *
            maosOrder1Sigma12 G lam ω t +
          ω * Real.cos (ω * t) * maosOrder2Sigma22 G α lam ω t)) t := by
  rw [show maosSigma12 G α lam ω γ₀ = fun x ↦ γ₀ * maosOrder1Sigma12 G lam ω x +
    γ₀ ^ 3 * maosOrder3Sigma12 G α lam ω x by ext x; rw [maosSigma12_def]]
  exact ((maos_order1_ode hlam G ω t).1.const_mul γ₀).add
    ((maos_order3_ode_12 hG hlam α ω t).1.const_mul (γ₀ ^ 3))

/-- Exact closed expressions for the full nonlinear Giesekus ODE residuals when
`(maosSigma11, maosSigma22, maosSigma12)` are substituted ($O(\gamma_0^4)$ and $O(\gamma_0^5)$
cancellation). -/
theorem maos_full_ode_residual_exact {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0)
    (α ω γ₀ t : ℝ) :
    (deriv (maosSigma11 G α lam ω γ₀) t + maosSigma11 G α lam ω γ₀ t / lam +
      α / (lam * G) * (maosSigma11 G α lam ω γ₀ t ^ 2 + maosSigma12 G α lam ω γ₀ t ^ 2) -
      2 * (γ₀ * ω * Real.cos (ω * t)) * maosSigma12 G α lam ω γ₀ t =
        γ₀ ^ 4 * (α / (lam * G) * (maosOrder2Sigma11 G α lam ω t ^ 2 +
          2 * maosOrder1Sigma12 G lam ω t * maosOrder3Sigma12 G α lam ω t +
          γ₀ ^ 2 * maosOrder3Sigma12 G α lam ω t ^ 2) -
          2 * ω * Real.cos (ω * t) * maosOrder3Sigma12 G α lam ω t)) ∧
    (deriv (maosSigma22 G α lam ω γ₀) t + maosSigma22 G α lam ω γ₀ t / lam +
      α / (lam * G) * (maosSigma22 G α lam ω γ₀ t ^ 2 + maosSigma12 G α lam ω γ₀ t ^ 2) =
        γ₀ ^ 4 * (α / (lam * G) * (maosOrder2Sigma22 G α lam ω t ^ 2 +
          2 * maosOrder1Sigma12 G lam ω t * maosOrder3Sigma12 G α lam ω t +
          γ₀ ^ 2 * maosOrder3Sigma12 G α lam ω t ^ 2))) ∧
    (deriv (maosSigma12 G α lam ω γ₀) t + maosSigma12 G α lam ω γ₀ t / lam +
      α / (lam * G) * (maosSigma11 G α lam ω γ₀ t + maosSigma22 G α lam ω γ₀ t) *
        maosSigma12 G α lam ω γ₀ t - maosSigma22 G α lam ω γ₀ t * (γ₀ * ω * Real.cos (ω * t)) -
      G * (γ₀ * ω * Real.cos (ω * t)) = γ₀ ^ 5 * (α / (lam * G) * (maosOrder2Sigma11 G α lam ω t +
        maosOrder2Sigma22 G α lam ω t) * maosOrder3Sigma12 G α lam ω t)) := by
  have hd11 := (hasDerivAt_maosSigma11 hG hlam α ω γ₀ t).deriv
  have hd22 := (hasDerivAt_maosSigma22 hG hlam α ω γ₀ t).deriv
  have hd12 := (hasDerivAt_maosSigma12 hG hlam α ω γ₀ t).deriv
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hd11, maosSigma11_def, maosSigma12_def];
    rw [hd22, maosSigma22_def, maosSigma12_def];
    rw [hd12, maosSigma11_def, maosSigma22_def, maosSigma12_def]] <;> ring

private lemma abs_trig_mode_le (a b c k t : ℝ) :
    |a + b * Real.sin (k * t) + c * Real.cos (k * t)| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b * Real.sin (k * t)) (c * Real.cos (k * t))
  have h2 := abs_add_le a (b * Real.sin (k * t))
  have hb : |b * Real.sin (k * t)| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one _)
  have hc : |c * Real.cos (k * t)| ≤ |c| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one _)
  linarith

private lemma abs_quad_combo_le {x y z Mx My Mz R γ₀ : ℝ}
    (hx : |x| ≤ Mx) (hy : |y| ≤ My) (hz : |z| ≤ Mz) (hγ : |γ₀| ≤ R) (hMy : 0 ≤ My) :
    |x ^ 2 + 2 * y * z + γ₀ ^ 2 * z ^ 2| ≤ Mx ^ 2 + 2 * My * Mz + R ^ 2 * Mz ^ 2 := by
  have hxsq : x ^ 2 ≤ Mx ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hzsq : |z| ^ 2 ≤ Mz ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hγsq : |γ₀| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg γ₀) hγ 2
  have h2yz : |2 * y * z| ≤ 2 * My * Mz := by
    rw [abs_mul, abs_mul, abs_two]; linarith [mul_le_mul hy hz (abs_nonneg z) hMy]
  have hγz : |γ₀ ^ 2 * z ^ 2| ≤ R ^ 2 * Mz ^ 2 := by
    rw [abs_mul, abs_pow, abs_pow]; exact mul_le_mul hγsq hzsq (by positivity) (by positivity)
  have h1 := abs_add_le (x ^ 2 + 2 * y * z) (γ₀ ^ 2 * z ^ 2)
  have h2 := abs_add_le (x ^ 2) (2 * y * z)
  have hax : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
  linarith

private lemma abs_mul_pow_le {a b C γ : ℝ} (k : ℕ) (ha : a = γ ^ k * b) (hb : |b| ≤ C) :
    |a| ≤ C * |γ| ^ k := by
  rw [ha, abs_mul, abs_pow, mul_comm C]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg γ) k)

/-- Uniform-in-time asymptotic ODE residual bounds $O(\gamma_0^4)$ and $O(\gamma_0^5)$ on any
bounded strain-amplitude interval $|\gamma_0| \le R$. -/
theorem maos_full_ode_residual_bound {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0) (α ω R : ℝ) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ γ₀ : ℝ, |γ₀| ≤ R → ∀ t : ℝ,
      |deriv (maosSigma11 G α lam ω γ₀) t + maosSigma11 G α lam ω γ₀ t / lam +
        α / (lam * G) * (maosSigma11 G α lam ω γ₀ t ^ 2 + maosSigma12 G α lam ω γ₀ t ^ 2) -
        2 * (γ₀ * ω * Real.cos (ω * t)) * maosSigma12 G α lam ω γ₀ t| ≤ C₁ * |γ₀| ^ 4 ∧
      |deriv (maosSigma22 G α lam ω γ₀) t + maosSigma22 G α lam ω γ₀ t / lam +
        α / (lam * G) * (maosSigma22 G α lam ω γ₀ t ^ 2 + maosSigma12 G α lam ω γ₀ t ^ 2)| ≤
          C₂ * |γ₀| ^ 4 ∧
      |deriv (maosSigma12 G α lam ω γ₀) t + maosSigma12 G α lam ω γ₀ t / lam +
        α / (lam * G) * (maosSigma11 G α lam ω γ₀ t + maosSigma22 G α lam ω γ₀ t) *
          maosSigma12 G α lam ω γ₀ t -
        maosSigma22 G α lam ω γ₀ t * (γ₀ * ω * Real.cos (ω * t)) -
        G * (γ₀ * ω * Real.cos (ω * t))| ≤ C₃ * |γ₀| ^ 5 := by
  let De := lam * ω; let M1 := |maosG11' G De| + |maosG11'' G De|
  let M11 := |maosP20'' G α De| + |maosP22' G α De| + |maosP22'' G α De|
  let M22 := |maosQ20'' G α De| + |maosQ22' G α De| + |maosQ22'' G α De|
  let M3 := |maosG31' G α De| + |maosG31'' G α De| + |maosG33' G α De| + |maosG33'' G α De|
  let K := |α / (lam * G)|
  refine ⟨K * (M11 ^ 2 + 2 * M1 * M3 + R ^ 2 * M3 ^ 2) + 2 * |ω| * M3,
    K * (M22 ^ 2 + 2 * M1 * M3 + R ^ 2 * M3 ^ 2), K * (M11 + M22) * M3,
    by positivity, by positivity, by positivity, fun γ₀ hγ₀ t ↦ ?_⟩
  have hM1 : 0 ≤ M1 := by positivity
  have hK : 0 ≤ K := by positivity
  have hb1 : |maosOrder1Sigma12 G lam ω t| ≤ M1 := by
    rw [maosOrder1Sigma12_def]; simpa [M1] using abs_trig_mode_le 0 _ _ ω t
  have hb11 : |maosOrder2Sigma11 G α lam ω t| ≤ M11 := by
    rw [maosOrder2Sigma11_def]; exact abs_trig_mode_le _ _ _ (2 * ω) t
  have hb22 : |maosOrder2Sigma22 G α lam ω t| ≤ M22 := by
    rw [maosOrder2Sigma22_def]; exact abs_trig_mode_le _ _ _ (2 * ω) t
  have hb3 : |maosOrder3Sigma12 G α lam ω t| ≤ M3 := by
    rw [maosOrder3Sigma12_def, add_assoc (maosG31' G α De * _ + maosG31'' G α De * _)]
    have h1 := abs_trig_mode_le 0 (maosG31' G α De) (maosG31'' G α De) ω t
    have h3 := abs_trig_mode_le 0 (maosG33' G α De) (maosG33'' G α De) (3 * ω) t
    simp only [zero_add, abs_zero] at h1 h3
    linarith [abs_add_le (maosG31' G α De * Real.sin (ω * t) + maosG31'' G α De *
      Real.cos (ω * t)) (maosG33' G α De * Real.sin (3 * ω * t) + maosG33'' G α De *
      Real.cos (3 * ω * t))]
  have hex := maos_full_ode_residual_exact hG hlam α ω γ₀ t
  have hq1 := abs_quad_combo_le hb11 hb1 hb3 hγ₀ hM1
  have hq2 := abs_quad_combo_le hb22 hb1 hb3 hγ₀ hM1
  refine ⟨abs_mul_pow_le 4 hex.1 ?_, abs_mul_pow_le 4 hex.2.1 ?_, abs_mul_pow_le 5 hex.2.2 ?_⟩
  · have hcos : |2 * ω * Real.cos (ω * t) * maosOrder3Sigma12 G α lam ω t| ≤ 2 * |ω| * M3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      linarith [mul_le_mul (mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_cos_le_one (ω * t)))
        hb3 (abs_nonneg _) (abs_nonneg ω)]
    have htri := abs_sub_le (α / (lam * G) * (maosOrder2Sigma11 G α lam ω t ^ 2 +
        2 * maosOrder1Sigma12 G lam ω t * maosOrder3Sigma12 G α lam ω t +
        γ₀ ^ 2 * maosOrder3Sigma12 G α lam ω t ^ 2)) (0 : ℝ)
      (2 * ω * Real.cos (ω * t) * maosOrder3Sigma12 G α lam ω t)
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hKt : |α / (lam * G) * (maosOrder2Sigma11 G α lam ω t ^ 2 +
        2 * maosOrder1Sigma12 G lam ω t * maosOrder3Sigma12 G α lam ω t +
        γ₀ ^ 2 * maosOrder3Sigma12 G α lam ω t ^ 2)| ≤
        K * (M11 ^ 2 + 2 * M1 * M3 + R ^ 2 * M3 ^ 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq1 hK
    linarith
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq2 hK
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb11 hb22))
      hK) hb3 (abs_nonneg _) (by positivity)

/-- Uniform-in-time asymptotic bounds $O(\gamma_0^4)$ and $O(\gamma_0^5)$ on the reduced Giesekus
componentwise ODE residuals (`giesekusResidual11`, `giesekusResidual22`, `giesekusResidual12`)
evaluated on the truncated MAOS waveforms for any oscillatory shear protocol with angular frequency
$\omega$ and $|\gamma_0| \le R$. -/
theorem maos_giesekusResiduals_bound {p : GiesekusParams}
    (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0) (ω R : ℝ) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ s : OscillatoryShear, s.angFreq = ω → |s.strainAmp| ≤ R → ∀ t : ℝ,
        |giesekusResidual11 p (s.shearRate t)
          (deriv (maosSigma11 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp) t)
          (maosSigma11 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)
          (maosSigma12 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)| ≤
            C₁ * |s.strainAmp| ^ 4 ∧
        |giesekusResidual22 p
          (deriv (maosSigma22 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp) t)
          (maosSigma22 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)
          (maosSigma12 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)| ≤
            C₂ * |s.strainAmp| ^ 4 ∧
        |giesekusResidual12 p (s.shearRate t)
          (deriv (maosSigma12 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp) t)
          (maosSigma11 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)
          (maosSigma22 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)
          (maosSigma12 p.modulus p.anisotropy p.relaxTime s.angFreq s.strainAmp t)| ≤
            C₃ * |s.strainAmp| ^ 5 := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ :=
    maos_full_ode_residual_bound hG hlam p.anisotropy ω R
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, fun s hω hγ t ↦ ?_⟩
  rw [giesekusResidual11_def, giesekusResidual22_def, giesekusResidual12_def,
    OscillatoryShear.shearRate_def, hω]; exact hbound s.strainAmp hγ t

/-- At $G = 1$, $\lambda = 1$, $\alpha = 3/10$, and $\omega = 2$, `maosG33'Printed` differs from
`maosG33'` and `maosOrder3Sigma12Printed` yields a nonzero third-order shear ODE residual at
$t = 0$. -/
theorem maosG33'_printed_counterexample :
    maosG33'Printed 1 (3 / 10) 2 ≠ maosG33' 1 (3 / 10) 2 ∧
      deriv (maosOrder3Sigma12Printed 1 (3 / 10) 1 2) 0 +
        maosOrder3Sigma12Printed 1 (3 / 10) 1 2 0 / 1 + (3 / 10) / (1 * 1) *
        (maosOrder2Sigma11 1 (3 / 10) 1 2 0 + maosOrder2Sigma22 1 (3 / 10) 1 2 0) *
        maosOrder1Sigma12 1 1 2 0 - 2 * Real.cos (2 * 0) * maosOrder2Sigma22 1 (3 / 10) 1 2 0 ≠
        0 := by
  have hd : HasDerivAt (maosOrder3Sigma12Printed 1 (3 / 10) 1 2)
      (2 * maosG31' 1 (3 / 10) (1 * 2) * Real.cos (2 * 0) - 2 * maosG31'' 1 (3 / 10) (1 * 2) *
        Real.sin (2 * 0) + (3 * 2 * maosG33'Printed 1 (3 / 10) (1 * 2) * Real.cos (3 * 2 * 0) -
        3 * 2 * maosG33'' 1 (3 / 10) (1 * 2) * Real.sin (3 * 2 * 0))) 0 := by
    rw [show maosOrder3Sigma12Printed 1 (3 / 10) 1 2 = fun x ↦ maosG31' 1 (3 / 10) (1 * 2) *
      Real.sin (2 * x) + maosG31'' 1 (3 / 10) (1 * 2) * Real.cos (2 * x) +
      maosG33'Printed 1 (3 / 10) (1 * 2) * Real.sin (3 * 2 * x) +
      maosG33'' 1 (3 / 10) (1 * 2) * Real.cos (3 * 2 * x) by
      ext x; rw [maosOrder3Sigma12Printed_def]]
    exact hasDerivAt_two_trig_modes _ _ _ _ 2 (3 * 2) 0
  refine ⟨by rw [maosG33'Printed_def, maosG33'_def]; norm_num, ?_⟩
  rw [hd.deriv, maosOrder3Sigma12Printed_def, maosOrder2Sigma11_def, maosOrder2Sigma22_def,
    maosOrder1Sigma12_def, maosG31'_def, maosG31''_def, maosG33'Printed_def, maosG33''_def,
    maosP20''_def, maosP22'_def, maosP22''_def, maosQ20''_def, maosQ22'_def, maosQ22''_def,
    maosG11'_def, maosG11''_def]; norm_num

/-! ### 4. Third-to-First Harmonic Intensity Ratio $I_{3/1}$ -/

/-- Harmonic intensity $I = \sqrt{(G')^2 + (G'')^2}$. -/
def harmonicIntensity (g' g'' : ℝ) : ℝ := Real.sqrt (g' ^ 2 + g'' ^ 2)
/-- Third-to-first harmonic intensity ratio $I_{3/1} = I_3 / I_1$. -/
def intensityRatio31 (g1' g1'' g3' g3'' : ℝ) : ℝ :=
  harmonicIntensity g3' g3'' / harmonicIntensity g1' g1''
/-- MAOS truncated first-harmonic storage coefficient $G_1'(\gamma_0) = G_{11}' + \gamma_0^2
G_{31}'$. -/
def maosFourierG1' (G α De γ₀ : ℝ) : ℝ := maosG11' G De + γ₀ ^ 2 * maosG31' G α De
/-- MAOS truncated first-harmonic loss coefficient $G_1''(\gamma_0) = G_{11}'' + \gamma_0^2
G_{31}''$. -/
def maosFourierG1'' (G α De γ₀ : ℝ) : ℝ := maosG11'' G De + γ₀ ^ 2 * maosG31'' G α De
/-- MAOS truncated third-harmonic storage coefficient $G_3'(\gamma_0) = \gamma_0^2 G_{33}'$. -/
def maosFourierG3' (G α De γ₀ : ℝ) : ℝ := γ₀ ^ 2 * maosG33' G α De
/-- MAOS truncated third-harmonic loss coefficient $G_3''(\gamma_0) = \gamma_0^2 G_{33}''$. -/
def maosFourierG3'' (G α De γ₀ : ℝ) : ℝ := γ₀ ^ 2 * maosG33'' G α De

theorem harmonicIntensity_def (g' g'' : ℝ) :
    harmonicIntensity g' g'' = Real.sqrt (g' ^ 2 + g'' ^ 2) := by rw [harmonicIntensity]
theorem intensityRatio31_def (g1' g1'' g3' g3'' : ℝ) : intensityRatio31 g1' g1'' g3' g3'' =
    harmonicIntensity g3' g3'' / harmonicIntensity g1' g1'' := by rw [intensityRatio31]
theorem maosFourierG1'_def (G α De γ₀ : ℝ) :
    maosFourierG1' G α De γ₀ = maosG11' G De + γ₀ ^ 2 * maosG31' G α De := by rw [maosFourierG1']
theorem maosFourierG1''_def (G α De γ₀ : ℝ) : maosFourierG1'' G α De γ₀ =
    maosG11'' G De + γ₀ ^ 2 * maosG31'' G α De := by rw [maosFourierG1'']
theorem maosFourierG3'_def (G α De γ₀ : ℝ) :
    maosFourierG3' G α De γ₀ = γ₀ ^ 2 * maosG33' G α De := by rw [maosFourierG3']
theorem maosFourierG3''_def (G α De γ₀ : ℝ) :
    maosFourierG3'' G α De γ₀ = γ₀ ^ 2 * maosG33'' G α De := by rw [maosFourierG3'']

@[simp] theorem harmonicIntensity_zero :
    harmonicIntensity 0 0 = 0 := by simp [harmonicIntensity_def]
@[simp] theorem maosFourierG1'_zero_amp (G α De : ℝ) :
    maosFourierG1' G α De 0 = maosG11' G De := by simp [maosFourierG1'_def]
@[simp] theorem maosFourierG1''_zero_amp (G α De : ℝ) :
    maosFourierG1'' G α De 0 = maosG11'' G De := by simp [maosFourierG1''_def]
@[simp] theorem maosFourierG3'_zero_amp (G α De : ℝ) :
    maosFourierG3' G α De 0 = 0 := by simp [maosFourierG3'_def]
@[simp] theorem maosFourierG3''_zero_amp (G α De : ℝ) :
    maosFourierG3'' G α De 0 = 0 := by simp [maosFourierG3''_def]

/-- Nonnegativity of `harmonicIntensity`. -/
theorem harmonicIntensity_nonneg (g' g'' : ℝ) : 0 ≤ harmonicIntensity g' g'' := by
  rw [harmonicIntensity_def]; positivity

/-- Positive homogeneity of `harmonicIntensity` for nonnegative scalar factors. -/
theorem harmonicIntensity_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (g' g'' : ℝ) :
    harmonicIntensity (c * g') (c * g'') = c * harmonicIntensity g' g'' := by
  rw [harmonicIntensity_def, harmonicIntensity_def, show (c * g') ^ 2 + (c * g'') ^ 2 =
    c ^ 2 * (g' ^ 2 + g'' ^ 2) by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Equivalence between the odd-harmonic Fourier-series grouping with amplitude-dependent moduli
`(maosFourierG1', maosFourierG1'', maosFourierG3', maosFourierG3'')` and `maosSigma12`. -/
theorem maosSigma12_eq_fourier (G α lam ω γ₀ t : ℝ) : maosSigma12 G α lam ω γ₀ t =
    γ₀ * (maosFourierG1' G α (lam * ω) γ₀ * Real.sin (ω * t) +
      maosFourierG1'' G α (lam * ω) γ₀ * Real.cos (ω * t) +
      maosFourierG3' G α (lam * ω) γ₀ * Real.sin (3 * ω * t) +
      maosFourierG3'' G α (lam * ω) γ₀ * Real.cos (3 * ω * t)) := by
  rw [maosSigma12_def, maosOrder1Sigma12_def, maosOrder3Sigma12_def,
    maosFourierG1'_def, maosFourierG1''_def, maosFourierG3'_def, maosFourierG3''_def]; ring

/-- Squared linear harmonic intensity $(G_{11}')^2 + (G_{11}'')^2 = G^2 \mathrm{De}^2 /
(1 + \mathrm{De}^2)$. -/
theorem maosG11_sq_add_sq (G De : ℝ) :
    maosG11' G De ^ 2 + maosG11'' G De ^ 2 = G ^ 2 * De ^ 2 / (1 + De ^ 2) := by
  rw [maosG11'_def, maosG11''_def]; field_simp [show 1 + De ^ 2 ≠ 0 by positivity]; ring

/-- Strict positivity of $\sqrt{(G_{11}')^2 + (G_{11}'')^2}$ for $G > 0$ and $\mathrm{De} \ne 0$.
-/
theorem harmonicIntensity_maosG11_pos {G De : ℝ} (hG : 0 < G) (hDe : De ≠ 0) :
    0 < harmonicIntensity (maosG11' G De) (maosG11'' G De) := by
  rw [harmonicIntensity_def, maosG11_sq_add_sq]
  have h1 := sq_pos_of_ne_zero hG.ne'; have h2 := sq_pos_of_ne_zero hDe
  exact Real.sqrt_pos.mpr (by positivity)

private lemma tendsto_add_sq_mul_const (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ a + x ^ 2 * b) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds ((0 : ℝ) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.add (hpow.mul_const b)

/-- Quadratic scaling of $I_{3/1}(\gamma_0) / \gamma_0^2 \to \sqrt{(G_{33}')^2 + (G_{33}'')^2} /
\sqrt{(G_{11}')^2 + (G_{11}'')^2}$ as $\gamma_0 \to 0$ ($\gamma_0 \ne 0$). -/
theorem maos_intensityRatio31_tendsto {G De : ℝ} (hG : 0 < G) (hDe : De ≠ 0) (α : ℝ) :
    Tendsto (fun γ₀ ↦ intensityRatio31 (maosFourierG1' G α De γ₀) (maosFourierG1'' G α De γ₀)
        (maosFourierG3' G α De γ₀) (maosFourierG3'' G α De γ₀) / γ₀ ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (harmonicIntensity (maosG33' G α De) (maosG33'' G α De) /
        harmonicIntensity (maosG11' G De) (maosG11'' G De))) := by
  have hg1' : Tendsto (maosFourierG1' G α De) (nhdsWithin 0 {0}ᶜ) (nhds (maosG11' G De)) := by
    rw [show maosFourierG1' G α De = fun γ₀ ↦ maosG11' G De + γ₀ ^ 2 * maosG31' G α De by
      ext γ₀; rw [maosFourierG1'_def]]; exact tendsto_add_sq_mul_const _ _
  have hg1'' : Tendsto (maosFourierG1'' G α De) (nhdsWithin 0 {0}ᶜ) (nhds (maosG11'' G De)) := by
    rw [show maosFourierG1'' G α De = fun γ₀ ↦ maosG11'' G De + γ₀ ^ 2 * maosG31'' G α De by
      ext γ₀; rw [maosFourierG1''_def]]; exact tendsto_add_sq_mul_const _ _
  have hI1 : Tendsto (fun γ₀ ↦ harmonicIntensity (maosFourierG1' G α De γ₀)
      (maosFourierG1'' G α De γ₀)) (nhdsWithin 0 {0}ᶜ)
      (nhds (harmonicIntensity (maosG11' G De) (maosG11'' G De))) := by
    rw [show (fun γ₀ ↦ harmonicIntensity (maosFourierG1' G α De γ₀) (maosFourierG1'' G α De γ₀)) =
      fun γ₀ ↦ Real.sqrt (maosFourierG1' G α De γ₀ ^ 2 + maosFourierG1'' G α De γ₀ ^ 2) by
      ext γ₀; rw [harmonicIntensity_def], harmonicIntensity_def]
    exact ((hg1'.pow 2).add (hg1''.pow 2)).sqrt
  refine (tendsto_const_nhds.div hI1 (harmonicIntensity_maosG11_pos hG hDe).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ₀ hγ₀
  rw [Pi.div_apply, intensityRatio31_def, maosFourierG3'_def, maosFourierG3''_def,
    harmonicIntensity_smul_of_nonneg (sq_nonneg γ₀), div_div, mul_comm (harmonicIntensity _ _)
    (γ₀ ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hγ₀)]

end Papers.arxiv_2301_11131
